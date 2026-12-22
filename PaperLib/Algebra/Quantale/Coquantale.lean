module

public import PaperLib.Algebra.Quantale.Basic
public import PaperLib.Algebra.Quantale.Nucleus
public import Mathlib.Algebra.Order.Monoid.OrderDual

import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Variable

/-!
# Co-quantales, Morphisms, Sub-coquantales, Nuclei, and Conuclei

This module develops foundational theory for **co-quantales**, the order-dual (contravariant)
counterpart of quantales in which multiplication distributes over arbitrary infima `sInf`:
- Typeclass mixin `Quantale.IsCoquantale` and `@[variable_alias]` structure `Quantale.Coquantale`,
  indexed/binary meet distributivity, monotonicity (`Quantale.Coquantale.instMulLeftMono`,
  `Quantale.Coquantale.instMulRightMono`), top absorption (`Quantale.Coquantale.top_mul`,
  `Quantale.Coquantale.mul_top`), and the cycle-free order-duality bridge
  (`OrderDual.isQuantaleOfIsCoquantale`, `OrderDual.isCoquantaleOfIsQuantale`,
  `Quantale.Coquantale.isCoquantale_iff_isQuantale_orderDual`);
- Predicate and `SetLike` bundled sub-coquantales (`Quantale.Coquantale.IsSubcoquantale`,
  `Quantale.Coquantale.Subcoquantale`) inheriting `CompleteLattice`, `Semigroup`, and
  `Quantale.IsCoquantale` with `sInf` coinciding with the ambient co-quantale, canonical inclusion
  `Quantale.Coquantale.Subcoquantale.subtype`, and complete lattice structure on
  `Quantale.Coquantale.Subcoquantale Q`;
- Co-quantale homomorphisms (`Quantale.Coquantale.Hom`), homomorphic ranges
  (`Quantale.Coquantale.Hom.range`, `Quantale.Coquantale.Hom.rangeRestrict`), isomorphisms
  (`Quantale.Coquantale.Iso`, `Quantale.Coquantale.Iso.ofBijective`), and duality equivalences
  `Quantale.Coquantale.Hom.dual` and `Quantale.Coquantale.Iso.dual`;
- Co-quantale quotient criteria on the canonical fixed-point carrier `Quantale.NucleusImage j`
  of a nucleus `j : Quantale.Nucleus Q` (`Quantale.NucleusImage.isCoquantale_of_closed`,
  `Quantale.NucleusImage.isCoquantale_of_map_sInf`), co-quantale conuclei
  (`Quantale.Coquantale.IsConucleus`, `Quantale.Coquantale.Conucleus`,
  `Quantale.Coquantale.ConucleusImage`) unconditionally carrying `Quantale.IsCoquantale`, and
  sharpness counterexample `Quantale.Coquantale.exists_nucleus_not_isCoquantale`.

## Main declarations

- `Quantale.IsCoquantale`, `Quantale.Coquantale`, `Quantale.Coquantale.mul_sInf_distrib`,
  `Quantale.Coquantale.sInf_mul_distrib`.
- `Quantale.Coquantale.mul_iInf_distrib`, `Quantale.Coquantale.iInf_mul_distrib`,
  `Quantale.Coquantale.mul_inf_distrib`, `Quantale.Coquantale.inf_mul_distrib`,
  `Quantale.Coquantale.instMulLeftMono`, `Quantale.Coquantale.instMulRightMono`,
  `Quantale.Coquantale.top_mul`, `Quantale.Coquantale.mul_top`.
- `OrderDual.isQuantaleOfIsCoquantale`, `OrderDual.isCoquantaleOfIsQuantale`,
  `Quantale.Coquantale.isCoquantale_iff_isQuantale_orderDual`.
- `Quantale.Coquantale.IsSubcoquantale`, `Quantale.Coquantale.Subcoquantale`,
  `Quantale.Coquantale.Subcoquantale.subtype`.
- `Quantale.Coquantale.Hom`, `Quantale.Coquantale.Hom.range`,
  `Quantale.Coquantale.Hom.rangeRestrict`, `Quantale.Coquantale.Hom.dual`.
- `Quantale.Coquantale.Iso`, `Quantale.Coquantale.Iso.toCoquantaleHom`,
  `Quantale.Coquantale.Iso.ofBijective`, `Quantale.Coquantale.Iso.dual`.
- `Quantale.NucleusImage.isCoquantale_of_closed`,
  `Quantale.NucleusImage.isCoquantale_of_map_sInf`.
- `Quantale.Coquantale.IsConucleus`, `Quantale.Coquantale.Conucleus`,
  `Quantale.Coquantale.ConucleusImage`, `Quantale.Coquantale.ConucleusImage.instIsCoquantale`.
- `Quantale.Coquantale.instIsCoquantalePUnit`,
  `Quantale.Coquantale.exists_nucleus_not_isCoquantale`.

## References

* Hongwei Wu, *The quantale of order-preserving maps*, arXiv:2202.08018 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Co-quantale class, calculus, and order duality -/

namespace Quantale

/-- A co-quantale is a semigroup distributing over arbitrary infima in a complete lattice. -/
class IsCoquantale (α : Type*) [Semigroup α] [CompleteLattice α] : Prop where
  /-- Multiplication distributes over arbitrary infima on the left in a co-quantale. -/
  protected mul_sInf_distrib (x : α) (s : Set α) : x * sInf s = ⨅ y ∈ s, x * y
  /-- Multiplication distributes over arbitrary infima on the right in a co-quantale. -/
  protected sInf_mul_distrib (s : Set α) (y : α) : sInf s * y = ⨅ x ∈ s, x * y

/-- A co-quantale is a semigroup distributing over arbitrary infima in a complete lattice. -/
@[variable_alias]
structure Coquantale (α : Type*) [Semigroup α] [CompleteLattice α] [IsCoquantale α]

namespace Coquantale
section Calculus
variable {α : Type*} [Semigroup α] [CompleteLattice α] [IsCoquantale α]

/-- Left multiplication distributes over arbitrary infima in a co-quantale. -/
theorem mul_sInf_distrib {x : α} {s : Set α} : x * sInf s = ⨅ y ∈ s, x * y :=
  IsCoquantale.mul_sInf_distrib _ _

/-- Right multiplication distributes over arbitrary infima in a co-quantale. -/
theorem sInf_mul_distrib {s : Set α} {x : α} : sInf s * x = ⨅ y ∈ s, y * x :=
  IsCoquantale.sInf_mul_distrib _ _

/-- Left multiplication distributes over indexed infima in a co-quantale. -/
theorem mul_iInf_distrib {ι : Sort*} (x : α) (f : ι → α) : x * ⨅ i, f i = ⨅ i, x * f i := by
  rw [iInf, mul_sInf_distrib, iInf_range]

/-- Right multiplication distributes over indexed infima in a co-quantale. -/
theorem iInf_mul_distrib {ι : Sort*} (f : ι → α) (x : α) : (⨅ i, f i) * x = ⨅ i, f i * x := by
  rw [iInf, sInf_mul_distrib, iInf_range]

/-- Left multiplication distributes over binary meets in a co-quantale. -/
theorem mul_inf_distrib (x y z : α) : x * (y ⊓ z) = (x * y) ⊓ (x * z) := by
  rw [← iInf_pair, ← sInf_pair, mul_sInf_distrib]

/-- Right multiplication distributes over binary meets in a co-quantale. -/
theorem inf_mul_distrib (x y z : α) : (x ⊓ y) * z = (x * z) ⊓ (y * z) := by
  rw [← (@iInf_pair _ _ _ (fun w ↦ w * z) _ _), ← sInf_pair, sInf_mul_distrib]

/-- Left multiplication in a co-quantale is monotone. -/
instance instMulLeftMono : MulLeftMono α where
  elim x y z _ := by change x * y ≤ x * z; rwa [← left_eq_inf, ← mul_inf_distrib, inf_of_le_left]

/-- Right multiplication in a co-quantale is monotone. -/
instance instMulRightMono : MulRightMono α where
  elim x y z _ := by change y * x ≤ z * x; rwa [← left_eq_inf, ← inf_mul_distrib, inf_of_le_left]

/-- Top element absorbs multiplication on the left in a co-quantale. -/
@[simp] theorem top_mul (x : α) : ⊤ * x = ⊤ := by
  rw [← sInf_empty, sInf_mul_distrib]
  simp only [Set.mem_empty_iff_false, not_false_eq_true, iInf_neg, iInf_top, sInf_empty]

/-- Top element absorbs multiplication on the right in a co-quantale. -/
@[simp] theorem mul_top (x : α) : x * ⊤ = ⊤ := by
  rw [← sInf_empty, mul_sInf_distrib]
  simp only [Set.mem_empty_iff_false, not_false_eq_true, iInf_neg, iInf_top, sInf_empty]

end Calculus
end Coquantale
end Quantale

namespace OrderDual

/-- The order dual of a co-quantale is a quantale. -/
theorem isQuantaleOfIsCoquantale {α : Type*} [Semigroup α] [CompleteLattice α]
    [Quantale.IsCoquantale α] : IsQuantale αᵒᵈ where
  mul_sSup_distrib x s := ofDual.injective <| by
    rw [ofDual_mul, ofDual_sSup, Quantale.Coquantale.mul_sInf_distrib]
    simp_rw [ofDual_iSup, ofDual_mul]
    exact le_antisymm (le_iInf₂ fun y hy ↦ iInf₂_le (ofDual y) hy)
      (le_iInf₂ fun y hy ↦ iInf₂_le (toDual y) hy)
  sSup_mul_distrib s y := ofDual.injective <| by
    rw [ofDual_mul, ofDual_sSup, Quantale.Coquantale.sInf_mul_distrib]
    simp_rw [ofDual_iSup, ofDual_mul]
    exact le_antisymm (le_iInf₂ fun x hx ↦ iInf₂_le (ofDual x) hx)
      (le_iInf₂ fun x hx ↦ iInf₂_le (toDual x) hx)

/-- The order dual of a quantale is a co-quantale. -/
theorem isCoquantaleOfIsQuantale {α : Type*} [Semigroup α] [CompleteLattice α]
    [IsQuantale α] : Quantale.IsCoquantale αᵒᵈ where
  mul_sInf_distrib x s := ofDual.injective <| by
    rw [ofDual_mul, ofDual_sInf, mul_sSup_distrib]; simp_rw [ofDual_iInf, ofDual_mul]
    exact le_antisymm
      (iSup₂_le fun y hy ↦ le_iSup₂ (f := fun z (_ : z ∈ s) ↦ ofDual x * ofDual z) (toDual y) hy)
      (iSup₂_le fun y hy ↦
        le_iSup₂ (f := fun z (_ : z ∈ toDual ⁻¹' s) ↦ ofDual x * z) (ofDual y) hy)
  sInf_mul_distrib s y := ofDual.injective <| by
    rw [ofDual_mul, ofDual_sInf, sSup_mul_distrib]; simp_rw [ofDual_iInf, ofDual_mul]
    exact le_antisymm
      (iSup₂_le fun x hx ↦ le_iSup₂ (f := fun z (_ : z ∈ s) ↦ ofDual z * ofDual y) (toDual x) hx)
      (iSup₂_le fun x hx ↦
        le_iSup₂ (f := fun z (_ : z ∈ toDual ⁻¹' s) ↦ z * ofDual y) (ofDual x) hx)

end OrderDual

namespace Quantale
namespace Coquantale

/-- A semigroup complete lattice `α` is a co-quantale if and only if `αᵒᵈ` is a quantale. -/
theorem isCoquantale_iff_isQuantale_orderDual {α : Type*} [Semigroup α] [CompleteLattice α] :
    IsCoquantale α ↔ IsQuantale αᵒᵈ where
  mp _ := OrderDual.isQuantaleOfIsCoquantale
  mpr h :=
    { mul_sInf_distrib := fun x s ↦ OrderDual.toDual.injective <| by
        rw [toDual_mul, toDual_sInf, h.mul_sSup_distrib]; simp_rw [toDual_iInf, toDual_mul]
        exact le_antisymm
          (iSup₂_le fun y hy ↦
            le_iSup₂ (f := fun z (_ : z ∈ s) ↦ OrderDual.toDual x * OrderDual.toDual z)
              (OrderDual.ofDual y) hy)
          (iSup₂_le fun y hy ↦
            le_iSup₂ (f := fun z (_ : z ∈ OrderDual.ofDual ⁻¹' s) ↦ OrderDual.toDual x * z)
              (OrderDual.toDual y) hy)
      sInf_mul_distrib := fun s y ↦ OrderDual.toDual.injective <| by
        rw [toDual_mul, toDual_sInf, h.sSup_mul_distrib]; simp_rw [toDual_iInf, toDual_mul]
        exact le_antisymm
          (iSup₂_le fun x hx ↦
            le_iSup₂ (f := fun z (_ : z ∈ s) ↦ OrderDual.toDual z * OrderDual.toDual y)
              (OrderDual.ofDual x) hx)
          (iSup₂_le fun x hx ↦
            le_iSup₂ (f := fun z (_ : z ∈ OrderDual.ofDual ⁻¹' s) ↦ z * OrderDual.toDual y)
              (OrderDual.toDual x) hx) }

/-! ### Sub-coquantale predicate -/

section IsSubcoquantale

/-- A subset `T` of a co-quantale `Q` is a **sub-coquantale** if it is nonempty and closed under
arbitrary infima `sInf` and multiplication `*`. -/
def IsSubcoquantale {Q : Type*} [InfSet Q] [Mul Q] (T : Set Q) : Prop :=
  T.Nonempty ∧ (∀ s : Set Q, s ⊆ T → sInf s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)

section IsSubcoquantaleDefs
variable {Q : Type*} [InfSet Q] [Mul Q]

/-- Definitional formula for `Coquantale.IsSubcoquantale`. -/
theorem isSubcoquantale_def (T : Set Q) :
    IsSubcoquantale T =
      (T.Nonempty ∧ (∀ s : Set Q, s ⊆ T → sInf s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)) := rfl

@[simp, grind =] theorem isSubcoquantale_iff {T : Set Q} :
    IsSubcoquantale T ↔
      T.Nonempty ∧ (∀ s : Set Q, s ⊆ T → sInf s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) := Iff.rfl

/-- Every sub-coquantale is nonempty. -/
theorem IsSubcoquantale.nonempty {T : Set Q} (hT : IsSubcoquantale T) : T.Nonempty := hT.1

/-- Every sub-coquantale is closed under arbitrary infima `sInf`. -/
theorem IsSubcoquantale.sInf_mem {T : Set Q} (hT : IsSubcoquantale T) {s : Set Q} (hs : s ⊆ T) :
    sInf s ∈ T := hT.2.1 s hs

/-- Every sub-coquantale is closed under multiplication `*`. -/
theorem IsSubcoquantale.mul_mem {T : Set Q} (hT : IsSubcoquantale T) {a b : Q} (ha : a ∈ T)
    (hb : b ∈ T) : a * b ∈ T := hT.2.2 a ha b hb
end IsSubcoquantaleDefs

section IsSubcoquantaleCompleteLattice
variable {Q : Type*} [CompleteLattice Q] [Mul Q]

/-- Every sub-coquantale contains `⊤ = sInf ∅`. -/
theorem IsSubcoquantale.top_mem {T : Set Q} (hT : IsSubcoquantale T) : (⊤ : Q) ∈ T := by
  simpa only [sInf_empty] using hT.sInf_mem (Set.empty_subset T)

/-- Every sub-coquantale is closed under binary meets `a ⊓ b = sInf {a, b}`. -/
theorem IsSubcoquantale.inf_mem {T : Set Q} (hT : IsSubcoquantale T) {a b : Q} (ha : a ∈ T)
    (hb : b ∈ T) : a ⊓ b ∈ T := by rw [← sInf_pair]; exact hT.sInf_mem (Set.pair_subset ha hb)

/-- Every sub-coquantale is closed under arbitrary indexed meets `⨅ i, f i`. -/
theorem IsSubcoquantale.iInf_mem {ι : Sort*} {T : Set Q} (hT : IsSubcoquantale T) {f : ι → Q}
    (hf : ∀ i, f i ∈ T) : ⨅ i, f i ∈ T := hT.sInf_mem (Set.range_subset_iff.mpr hf)

/-- Nonemptiness in `Coquantale.IsSubcoquantale` is automatic from `sInf ∅ = ⊤ ∈ T`. -/
theorem isSubcoquantale_iff_sInf_mul {T : Set Q} :
    IsSubcoquantale T ↔ (∀ s : Set Q, s ⊆ T → sInf s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) :=
  ⟨fun hT ↦ ⟨hT.2.1, hT.2.2⟩,
    fun ⟨hsInf, hmul⟩ ↦ ⟨⟨(⊤ : Q), (sInf_empty (α := Q)) ▸ hsInf ∅ (Set.empty_subset T)⟩,
      hsInf, hmul⟩⟩

/-- The full carrier `Set.univ` is a sub-coquantale of `Q`. -/
theorem isSubcoquantale_univ : IsSubcoquantale (Set.univ : Set Q) :=
  ⟨⟨⊤, trivial⟩, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
end IsSubcoquantaleCompleteLattice

section IsSubcoquantaleTop
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsCoquantale Q]

/-- The singleton `{⊤}` is a sub-coquantale of `Q`. -/
theorem isSubcoquantale_singleton_top : IsSubcoquantale ({⊤} : Set Q) := by
  refine isSubcoquantale_iff_sInf_mul.mpr ⟨fun s hs ↦ ?_, ?_⟩
  · rw [top_le_iff.mp (le_sInf fun x hx ↦ (Set.mem_singleton_iff.mp (hs hx)).ge)]; exact rfl
  · rintro _ rfl _ rfl; rw [top_mul]; exact rfl
end IsSubcoquantaleTop

end IsSubcoquantale

/-! ### Co-quantale homomorphisms -/

/-- Bundled homomorphism between types equipped with `sInf` and `*`, preserving arbitrary infima
`sInf` and multiplication `*`. -/
structure Hom (Q R : Type*) [InfSet Q] [Mul Q] [InfSet R] [Mul R] extends
    sInfHom Q R where
  /-- A co-quantale homomorphism preserves multiplication. -/
  map_mul' : ∀ a b : Q, toFun (a * b) = toFun a * toFun b

/-- Underlying `sInfHom` of a `Quantale.Coquantale.Hom`. -/
add_decl_doc Hom.tosInfHom

namespace Hom
section Basic
variable {Q R S T : Type*} [InfSet Q] [Mul Q] [InfSet R] [Mul R] [InfSet S] [Mul S]
  [InfSet T] [Mul T]

/-- `FunLike` instance for `Quantale.Coquantale.Hom`. -/
instance instFunLike : FunLike (Hom Q R) Q R where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨⟨_, _⟩, _⟩ := f; obtain ⟨⟨_, _⟩, _⟩ := g; congr

/-- `sInfHomClass` instance for `Quantale.Coquantale.Hom`. -/
instance instsInfHomClass : sInfHomClass (Hom Q R) Q R where map_sInf f := f.map_sInf'

/-- `MulHomClass` instance for `Quantale.Coquantale.Hom`. -/
instance instMulHomClass : MulHomClass (Hom Q R) Q R where map_mul f := f.map_mul'

/-- Underlying `toFun` field of `Quantale.Coquantale.Hom` agrees with coercion. -/
theorem toFun_eq_coe (f : Hom Q R) : f.toFun = f := rfl

@[simp, grind =] theorem coe_tosInfHom (f : Hom Q R) : ⇑f.tosInfHom = f := rfl

@[simp, grind =] theorem coe_mk (f : sInfHom Q R) (hmul : ∀ a b : Q, f (a * b) = f a * f b) :
    ⇑(mk f hmul) = f := rfl

/-- Reinterpret a `Quantale.Coquantale.Hom` as a semigroup homomorphism `Q →ₙ* R`. -/
def toMulHom (f : Hom Q R) : Q →ₙ* R := ⟨f, map_mul f⟩

@[simp, grind =] theorem coe_toMulHom (f : Hom Q R) : ⇑f.toMulHom = f := rfl

/-- Two co-quantale homomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : Hom Q R} (h : ∀ a : Q, f a = g a) : f = g := DFunLike.ext f g h

/-- Copy of a `Quantale.Coquantale.Hom` with a new `toFun` equal to the old one. -/
protected def copy (f : Hom Q R) (f' : Q → R) (h : f' = f) : Hom Q R :=
  { f.tosInfHom.copy f' h with map_mul' := h.symm ▸ f.map_mul' }

@[simp, grind =] theorem coe_copy (f : Hom Q R) (f' : Q → R) (h : f' = f) :
    ⇑(f.copy f' h) = f' := rfl

/-- `Quantale.Coquantale.Hom.copy` is equal to the original homomorphism `f`. -/
theorem copy_eq (f : Hom Q R) (f' : Q → R) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (Q) in
/-- Identity `Quantale.Coquantale.Hom` on `Q`. -/
protected def id : Hom Q Q := { sInfHom.id Q with map_mul' := fun _ _ ↦ rfl }

/-- `Quantale.Coquantale.Hom Q Q` is inhabited by `Quantale.Coquantale.Hom.id Q`. -/
instance instInhabited : Inhabited (Hom Q Q) := ⟨Hom.id Q⟩

@[norm_cast] theorem coe_id : ⇑(Hom.id Q) = _root_.id := rfl

@[simp, grind =] theorem id_apply (a : Q) : Hom.id Q a = a := rfl

/-- Composition of `Quantale.Coquantale.Hom`s. -/
def comp (g : Hom R S) (f : Hom Q R) : Hom Q S :=
  { g.tosInfHom.comp f.tosInfHom with
    map_mul' := fun a b ↦ (congrArg g (map_mul f a b)).trans (map_mul g (f a) (f b)) }

@[norm_cast] theorem coe_comp (g : Hom R S) (f : Hom Q R) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] theorem comp_apply (g : Hom R S) (f : Hom Q R) (a : Q) :
    g.comp f a = g (f a) := rfl

@[simp, grind =] theorem comp_assoc (h : Hom S T) (g : Hom R S)
    (f : Hom Q R) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =] theorem comp_id (f : Hom Q R) : f.comp (Hom.id Q) = f := rfl

@[simp, grind =] theorem id_comp (f : Hom Q R) : (Hom.id R).comp f = f := rfl

@[simp] theorem cancel_right {g₁ g₂ : Hom R S} {f : Hom Q R}
    (hf : Function.Surjective f) : g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h ↦ ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, fun h ↦ h ▸ rfl⟩

@[simp] theorem cancel_left {g : Hom R S} {f₁ f₂ : Hom Q R}
    (hg : Function.Injective g) : g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h ↦ ext fun a ↦ hg <| by rw [← comp_apply, h, comp_apply], fun h ↦ h ▸ rfl⟩

/-- Order-duality equivalence between `Quantale.Coquantale.Hom Q R` and `Quantale.Hom Qᵒᵈ Rᵒᵈ`. -/
def dual : Hom Q R ≃ Quantale.Hom Qᵒᵈ Rᵒᵈ where
  toFun f :=
    { sInfHom.dual f.tosInfHom with
      map_mul' := fun a b ↦
        congrArg OrderDual.toDual (map_mul f (OrderDual.ofDual a) (OrderDual.ofDual b)) }
  invFun f :=
    { sInfHom.dual.symm f.tosSupHom with
      map_mul' := fun a b ↦
        congrArg OrderDual.ofDual (map_mul f (OrderDual.toDual a) (OrderDual.toDual b)) }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem dual_apply (f : Hom Q R) (a : Qᵒᵈ) :
    Hom.dual f a = OrderDual.toDual (f (OrderDual.ofDual a)) := rfl

@[simp, grind =] theorem dual_symm_apply (f : Quantale.Hom Qᵒᵈ Rᵒᵈ) (a : Q) :
    Hom.dual.symm f a = OrderDual.ofDual (f (OrderDual.toDual a)) := rfl

@[simp] theorem dual_id : Hom.dual (Hom.id Q) = Quantale.Hom.id Qᵒᵈ := rfl

@[simp] theorem dual_comp (g : Hom R S) (f : Hom Q R) :
    Hom.dual (g.comp f) = (Hom.dual g).comp (Hom.dual f) := rfl

@[simp] theorem symm_dual_id :
    Hom.dual.symm (Quantale.Hom.id Qᵒᵈ) = Hom.id Q := rfl

@[simp] theorem symm_dual_comp (g : Quantale.Hom Rᵒᵈ Sᵒᵈ) (f : Quantale.Hom Qᵒᵈ Rᵒᵈ) :
    Hom.dual.symm (g.comp f) = (Hom.dual.symm g).comp (Hom.dual.symm f) := rfl
end Basic

section OrderReflection
variable {Q R : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice R] [Mul R]

/-- Every injective `Quantale.Coquantale.Hom` between complete lattices reflects and preserves
order. -/
theorem map_le_map_iff_of_injective (f : Hom Q R) (hinj : Function.Injective f)
    {a b : Q} : f a ≤ f b ↔ a ≤ b := by
  rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf]; exact hinj.eq_iff

/-- A `Quantale.Coquantale.Hom` between complete lattices is injective iff it is an order
embedding. -/
theorem injective_iff_forall_le_iff (f : Hom Q R) :
    Function.Injective f ↔ ∀ a b : Q, f a ≤ f b ↔ a ≤ b :=
  ⟨fun hinj _ _ ↦ map_le_map_iff_of_injective f hinj,
    fun h a b hab ↦ le_antisymm ((h a b).mp hab.le) ((h b a).mp hab.ge)⟩
end OrderReflection
end Hom

/-! ### Bundled sub-coquantales -/

/-- A bundled **sub-coquantale** of a co-quantale `Q`, consisting of a subset closed under
arbitrary infima `sInf` and multiplication `*`. -/
@[ext]
structure Subcoquantale (Q : Type*) [Semigroup Q] [CompleteLattice Q] [IsCoquantale Q] where
  /-- The underlying subset of `Q`. -/
  carrier : Set Q
  /-- Closure under arbitrary infima `sInf`. -/
  sInf_mem' : ∀ ⦃s : Set Q⦄, s ⊆ carrier → sInf s ∈ carrier
  /-- Closure under multiplication `*`. -/
  mul_mem' : ∀ ⦃a b : Q⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier

namespace Subcoquantale
section SubtypeStructure
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsCoquantale Q]

/-- Construct a `Subcoquantale Q` from a carrier set and a `Coquantale.IsSubcoquantale` proof. -/
def ofSet (T : Set Q) (hT : IsSubcoquantale T) : Subcoquantale Q :=
  ⟨T, fun _ hs ↦ hT.sInf_mem hs, fun _ _ ha hb ↦ hT.mul_mem ha hb⟩

/-- Definitional formula for `Coquantale.Subcoquantale.ofSet`. -/
theorem ofSet_def (T : Set Q) (hT : IsSubcoquantale T) :
    ofSet T hT = ⟨T, fun _ hs ↦ hT.sInf_mem hs, fun _ _ ha hb ↦ hT.mul_mem ha hb⟩ := rfl

/-- `SetLike` instance on `Coquantale.Subcoquantale Q`. -/
instance instSetLike : SetLike (Subcoquantale Q) Q where
  coe T := T.carrier
  coe_injective _ _ := Subcoquantale.ext

/-- Inclusion partial order on `Coquantale.Subcoquantale Q`. -/
instance instPartialOrder : PartialOrder (Subcoquantale Q) := .ofSetLike (Subcoquantale Q)

/-- Two sub-coquantales coincide if and only if they have the same elements. -/
@[ext] theorem ext' {S T : Subcoquantale Q} (h : ∀ a : Q, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

@[simp, norm_cast] theorem coe_mk (c : Set Q) (hs : ∀ ⦃s : Set Q⦄, s ⊆ c → sInf s ∈ c)
    (hm : ∀ ⦃a b : Q⦄, a ∈ c → b ∈ c → a * b ∈ c) :
    ((⟨c, hs, hm⟩ : Subcoquantale Q) : Set Q) = c := rfl

@[simp, grind =] theorem mem_mk {c : Set Q} {hs : ∀ ⦃s : Set Q⦄, s ⊆ c → sInf s ∈ c}
    {hm : ∀ ⦃a b : Q⦄, a ∈ c → b ∈ c → a * b ∈ c} {a : Q} :
    a ∈ (⟨c, hs, hm⟩ : Subcoquantale Q) ↔ a ∈ c := Iff.rfl

@[simp, norm_cast] theorem coe_ofSet (T : Set Q) (hT : IsSubcoquantale T) :
    (ofSet T hT : Set Q) = T := rfl

@[simp, grind =] theorem mem_ofSet {T : Set Q} (hT : IsSubcoquantale T) {a : Q} :
    a ∈ ofSet T hT ↔ a ∈ T := Iff.rfl

/-- Two sub-coquantales are equal if and only if their carrier sets are equal. -/
theorem coe_inj {S T : Subcoquantale Q} : (S : Set Q) = T ↔ S = T := SetLike.coe_set_eq

/-- Every bundled `Subcoquantale Q` satisfies `Coquantale.IsSubcoquantale`. -/
theorem isSubcoquantale (T : Subcoquantale Q) : IsSubcoquantale (T : Set Q) :=
  isSubcoquantale_iff_sInf_mul.mpr ⟨fun _ hs ↦ T.sInf_mem' hs, fun _ ha _ hb ↦ T.mul_mem' ha hb⟩

/-- Every bundled `Subcoquantale Q` has nonempty carrier. -/
theorem nonempty (T : Subcoquantale Q) : (T : Set Q).Nonempty := T.isSubcoquantale.nonempty

/-- Every bundled `Subcoquantale Q` is closed under arbitrary infima `sInf`. -/
theorem sInf_mem {T : Subcoquantale Q} {s : Set Q} (hs : s ⊆ T) : sInf s ∈ T := T.sInf_mem' hs

/-- Every bundled `Subcoquantale Q` is closed under multiplication `*`. -/
theorem mul_mem {T : Subcoquantale Q} {a b : Q} (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ T :=
  T.mul_mem' ha hb

@[simp] theorem top_mem (T : Subcoquantale Q) : (⊤ : Q) ∈ T := T.isSubcoquantale.top_mem

/-- Every bundled `Subcoquantale Q` is closed under binary meets `⊓`. -/
theorem inf_mem {T : Subcoquantale Q} {a b : Q} (ha : a ∈ T) (hb : b ∈ T) : a ⊓ b ∈ T :=
  T.isSubcoquantale.inf_mem ha hb

/-- Every bundled `Subcoquantale Q` is closed under indexed meets `⨅ i, f i`. -/
theorem iInf_mem {ι : Sort*} {T : Subcoquantale Q} {f : ι → Q} (hf : ∀ i, f i ∈ T) :
    ⨅ i, f i ∈ T := T.isSubcoquantale.iInf_mem hf

/-- Arbitrary infimum on the carrier subtype `T : Subcoquantale Q`, computed in `Q`. -/
instance instInfSetCoe (T : Subcoquantale Q) : InfSet T where
  sInf s := ⟨sInf ((↑) '' s), T.sInf_mem (Subtype.coe_image_subset (T : Set Q) s)⟩

@[simp, norm_cast] theorem val_sInf {T : Subcoquantale Q} (s : Set T) :
    ((sInf s : T) : Q) = sInf ((↑) '' s) := rfl

/-- Complete lattice structure on `T : Subcoquantale Q` whose `sInf`, `⊓`, and `⊤` coincide with
those of `Q`. -/
noncomputable instance instCompleteLatticeCoe (T : Subcoquantale Q) : CompleteLattice T where
  inf a b := ⟨(a : Q) ⊓ b, T.inf_mem a.property b.property⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ ha hb := Subtype.coe_le_coe.mp (le_inf ha hb)
  top := ⟨⊤, T.top_mem⟩
  le_top _ := Subtype.coe_le_coe.mp le_top
  __ := completeLatticeOfInf T fun s ↦ by
    refine ⟨fun x hx ↦ Subtype.coe_le_coe.mp (sInf_le (Set.mem_image_of_mem _ hx)),
      fun b hb ↦ Subtype.coe_le_coe.mp (le_sInf ?_)⟩
    rintro _ ⟨x, hx, rfl⟩; exact hb hx

@[simp, norm_cast] theorem val_top (T : Subcoquantale Q) : ((⊤ : T) : Q) = ⊤ := rfl

@[simp, norm_cast] theorem val_inf {T : Subcoquantale Q} (a b : T) :
    ((a ⊓ b : T) : Q) = (a : Q) ⊓ b := rfl

@[simp, norm_cast] theorem val_iInf {ι : Sort*} {T : Subcoquantale Q} (f : ι → T) :
    ((⨅ i, f i : T) : Q) = ⨅ i, (f i : Q) := by rw [iInf, val_sInf, sInf_image, iInf_range]

/-- Multiplication on `T : Subcoquantale Q` inherited from `Q`. -/
instance instMulCoe (T : Subcoquantale Q) : Mul T where mul a b :=
    ⟨(a : Q) * b, T.mul_mem a.property b.property⟩

@[simp, norm_cast] theorem val_mul {T : Subcoquantale Q} (a b : T) :
    ((a * b : T) : Q) = (a : Q) * b := rfl

/-- Semigroup structure on `T : Subcoquantale Q`. -/
instance instSemigroupCoe (T : Subcoquantale Q) : Semigroup T where
  mul_assoc a b c := Subtype.ext (mul_assoc (a : Q) b c)

/-- Co-quantale structure on `T : Subcoquantale Q`. -/
instance instIsCoquantaleCoe (T : Subcoquantale Q) : IsCoquantale T where
  mul_sInf_distrib a s := Subtype.ext <| by
    rw [val_mul, val_sInf, mul_sInf_distrib]; simp only [val_iInf, val_mul, iInf_image]
  sInf_mul_distrib s a := Subtype.ext <| by
    rw [val_mul, val_sInf, sInf_mul_distrib]; simp only [val_iInf, val_mul, iInf_image]

/-- Canonical subtype inclusion `Quantale.Coquantale.Hom T Q` of a sub-coquantale
`T : Subcoquantale Q`. -/
def subtype (T : Subcoquantale Q) : Hom T Q :=
  ⟨⟨((↑) : T → Q), fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, norm_cast] theorem coe_subtype (T : Subcoquantale Q) : ⇑T.subtype = ((↑) : T → Q) := rfl

@[simp, grind =] theorem subtype_apply (T : Subcoquantale Q) (x : T) : T.subtype x = (x : Q) := rfl

/-- The canonical inclusion `Subcoquantale.subtype : Quantale.Coquantale.Hom T Q` is injective. -/
theorem subtype_injective (T : Subcoquantale Q) : Function.Injective T.subtype :=
  Subtype.coe_injective
end SubtypeStructure

section LatticeOfSubcoquantales
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsCoquantale Q]

/-- The largest sub-coquantale `⊤` of `Q` with carrier `Set.univ`. -/
instance instTop : Top (Subcoquantale Q) := ⟨ofSet Set.univ isSubcoquantale_univ⟩

/-- The smallest sub-coquantale `⊥` of `Q` with carrier `{⊤}`. -/
instance instBot : Bot (Subcoquantale Q) := ⟨ofSet {⊤} isSubcoquantale_singleton_top⟩

/-- Binary intersection of sub-coquantales. -/
instance instInf : Min (Subcoquantale Q) where
  min S T :=
    { carrier := (S : Set Q) ∩ T
      sInf_mem' := fun _ hs ↦
        ⟨S.sInf_mem (hs.trans Set.inter_subset_left), T.sInf_mem (hs.trans Set.inter_subset_right)⟩
      mul_mem' := fun _ _ ha hb ↦ ⟨S.mul_mem ha.1 hb.1, T.mul_mem ha.2 hb.2⟩ }

/-- Arbitrary intersection of a family of sub-coquantales. -/
instance instInfSet : InfSet (Subcoquantale Q) where
  sInf 𝒯 :=
    { carrier := ⋂ T ∈ 𝒯, (T : Set Q)
      sInf_mem' := fun _ hs ↦ Set.mem_iInter₂.mpr fun T hT ↦
        T.sInf_mem fun _ hx ↦ Set.mem_iInter₂.mp (hs hx) T hT
      mul_mem' := fun _ _ ha hb ↦ Set.mem_iInter₂.mpr fun T hT ↦
        T.mul_mem (Set.mem_iInter₂.mp ha T hT) (Set.mem_iInter₂.mp hb T hT) }

/-- `Subcoquantale Q` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Subcoquantale Q) := ⟨⊥⟩

@[simp, norm_cast] theorem coe_top : ((⊤ : Subcoquantale Q) : Set Q) = Set.univ := rfl

@[simp, norm_cast] theorem coe_bot : ((⊥ : Subcoquantale Q) : Set Q) = {⊤} := rfl

@[simp, norm_cast] theorem coe_inf (S T : Subcoquantale Q) :
    ((S ⊓ T : Subcoquantale Q) : Set Q) = (S : Set Q) ∩ T := rfl

@[simp, norm_cast] theorem coe_sInf (𝒯 : Set (Subcoquantale Q)) :
    ((sInf 𝒯 : Subcoquantale Q) : Set Q) = ⋂ T ∈ 𝒯, (T : Set Q) := rfl

@[simp] theorem mem_top (a : Q) : a ∈ (⊤ : Subcoquantale Q) := trivial

@[simp] theorem mem_bot {a : Q} : a ∈ (⊥ : Subcoquantale Q) ↔ a = ⊤ := Iff.rfl

@[simp] theorem mem_inf {S T : Subcoquantale Q} {a : Q} : a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl

@[simp] theorem mem_sInf {𝒯 : Set (Subcoquantale Q)} {a : Q} :
    a ∈ sInf 𝒯 ↔ ∀ T ∈ 𝒯, a ∈ T := by rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Complete lattice structure on `Quantale.Coquantale.Subcoquantale Q` ordered by inclusion. -/
noncomputable instance instCompleteLattice : CompleteLattice (Subcoquantale Q) where
  bot := ⊥
  bot_le T _ ha := by rw [mem_bot.mp ha]; exact T.top_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (Subcoquantale Q)
    fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

@[simp] theorem eq_top_iff {T : Subcoquantale Q} : T = ⊤ ↔ ∀ a : Q, a ∈ T :=
  ⟨fun h a ↦ h ▸ mem_top a, fun h ↦ ext' fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ h a⟩⟩
end LatticeOfSubcoquantales
end Subcoquantale

/-! ### Homomorphic range and corestriction -/

namespace Hom
section Range
variable {Q R : Type*} [InfSet Q] [Mul Q] [Semigroup R] [CompleteLattice R] [IsCoquantale R]

/-- The image `Set.range f` of a `Quantale.Coquantale.Hom` bundled as a `Subcoquantale R`. -/
def range (f : Hom Q R) : Subcoquantale R where
  carrier := Set.range f
  sInf_mem' s hs := by
    let U : Set Q := f ⁻¹' s
    have hfU : f '' U = s := Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      (fun y hy ↦ by obtain ⟨x, rfl⟩ := hs hy; exact ⟨x, hy, rfl⟩)
    exact ⟨sInf U, by rw [map_sInf, hfU]⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul f a b⟩

/-- Definitional formula for `Quantale.Coquantale.Hom.range`. -/
theorem range_def (f : Hom Q R) :
    f.range = ⟨Set.range f, f.range.sInf_mem', f.range.mul_mem'⟩ := rfl

@[simp, norm_cast] theorem coe_range (f : Hom Q R) :
    (f.range : Set R) = Set.range f := rfl

@[simp, grind =] theorem mem_range {f : Hom Q R} {y : R} :
    y ∈ f.range ↔ ∃ x : Q, f x = y := Iff.rfl

/-- Corestriction of a `Quantale.Coquantale.Hom Q R` onto its range sub-coquantale `f.range`. -/
def rangeRestrict (f : Hom Q R) : Hom Q f.range where
  toFun x := ⟨f x, mem_range.mpr ⟨x, rfl⟩⟩
  map_sInf' U := Subtype.ext <| by
    change f (sInf U) =
      ((sInf ((fun x ↦ (⟨f x, mem_range.mpr ⟨x, rfl⟩⟩ : f.range)) '' U) : f.range) : R)
    rw [Subcoquantale.val_sInf, map_sInf, ← Set.image_comp]; rfl
  map_mul' a b := Subtype.ext (map_mul f a b)

@[simp, norm_cast, grind =] theorem coe_rangeRestrict (f : Hom Q R) (x : Q) :
    (f.rangeRestrict x : R) = f x := rfl

@[simp] theorem subtype_comp_rangeRestrict (f : Hom Q R) :
    f.range.subtype.comp f.rangeRestrict = f := rfl

/-- The corestriction `f.rangeRestrict : Quantale.Coquantale.Hom Q f.range` is surjective. -/
theorem rangeRestrict_surjective (f : Hom Q R) :
    Function.Surjective f.rangeRestrict := fun ⟨_, hy⟩ ↦
  let ⟨x, hx⟩ := mem_range.mp hy; ⟨x, Subtype.ext hx⟩

/-- `f.range = ⊤` if and only if `f` is surjective. -/
theorem range_eq_top_iff_surjective (f : Hom Q R) :
    f.range = ⊤ ↔ Function.Surjective f := by rw [Subcoquantale.eq_top_iff]; rfl
end Range
end Hom

/-! ### Co-quantale isomorphisms -/

/-- Bundled isomorphism between types with `≤` and `*`, consisting of an order isomorphism
`Q ≃o R` that preserves multiplication `*`. -/
structure Iso (Q R : Type*) [LE Q] [Mul Q] [LE R] [Mul R] extends Q ≃o R where
  /-- A co-quantale isomorphism preserves multiplication. -/
  map_mul' : ∀ a b : Q, toFun (a * b) = toFun a * toFun b

namespace Iso
section Basic
variable {Q R S T : Type*} [LE Q] [Mul Q] [LE R] [Mul R] [LE S] [Mul S] [LE T] [Mul T]

/-- `EquivLike` instance for `Quantale.Coquantale.Iso`. -/
instance instEquivLike : EquivLike (Iso Q R) Q R where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact RelIso.coe_fn_injective h₁

/-- `OrderIsoClass` instance for `Quantale.Coquantale.Iso`. -/
instance instOrderIsoClass : OrderIsoClass (Iso Q R) Q R where
  map_le_map_iff e := e.map_rel_iff'

/-- `MulEquivClass` instance for `Quantale.Coquantale.Iso`. -/
instance instMulEquivClass : MulEquivClass (Iso Q R) Q R where map_mul e := e.map_mul'

/-- Underlying `OrderIso` of a `Quantale.Coquantale.Iso`. -/
def toOrderIso (e : Iso Q R) : Q ≃o R := e.toRelIso

/-- Underlying `toFun` field of `Quantale.Coquantale.Iso` agrees with coercion. -/
theorem toFun_eq_coe (e : Iso Q R) : e.toFun = e := rfl

@[simp, grind =] theorem coe_toOrderIso (e : Iso Q R) : ⇑e.toOrderIso = e := rfl

/-- Reinterpret a `Quantale.Coquantale.Iso` as a multiplicative equivalence `Q ≃* R`. -/
def toMulEquiv (e : Iso Q R) : Q ≃* R := MulEquivClass.toMulEquiv e

@[simp, grind =] theorem coe_toMulEquiv (e : Iso Q R) : ⇑e.toMulEquiv = e := rfl

/-- Two co-quantale isomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Iso Q R} (h : ∀ a : Q, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A co-quantale isomorphism is bijective. -/
protected theorem bijective (e : Iso Q R) : Function.Bijective e := EquivLike.bijective e

/-- A co-quantale isomorphism is injective. -/
protected theorem injective (e : Iso Q R) : Function.Injective e := EquivLike.injective e

/-- A co-quantale isomorphism is surjective. -/
protected theorem surjective (e : Iso Q R) : Function.Surjective e :=
  EquivLike.surjective e

variable (Q) in
/-- Identity co-quantale isomorphism on `Q`. -/
def refl : Iso Q Q :=
  { RelIso.refl ((· ≤ ·) : Q → Q → Prop) with map_mul' := fun _ _ ↦ rfl }

/-- `Quantale.Coquantale.Iso Q Q` is inhabited by `Quantale.Coquantale.Iso.refl Q`. -/
instance instInhabited : Inhabited (Iso Q Q) := ⟨refl Q⟩

@[norm_cast] theorem coe_refl : ⇑(refl Q) = _root_.id := rfl

@[simp, grind =] theorem refl_apply (a : Q) : refl Q a = a := rfl

/-- Inverse co-quantale isomorphism `R ≃ Q`. -/
def symm (e : Iso Q R) : Iso R Q :=
  { e.toRelIso.symm with
    map_mul' := fun u v ↦ e.injective <| by
      change e (e.invFun (u * v)) = e (e.invFun u * e.invFun v); rw [map_mul]
      exact (e.right_inv (u * v)).trans
        (congrArg₂ (· * ·) (e.right_inv u).symm (e.right_inv v).symm) }

@[simp] theorem coe_toOrderIso_symm (e : Iso Q R) : ⇑e.toOrderIso.symm = e.symm := rfl

/-- Coercion of `e.invFun` agrees with `e.symm`. -/
theorem invFun_eq_symm (e : Iso Q R) : e.invFun = e.symm := rfl

@[simp, grind =] theorem symm_symm (e : Iso Q R) : e.symm.symm = e := rfl

@[simp, grind =] theorem symm_apply_apply (e : Iso Q R) (a : Q) :
    e.symm (e a) = a := e.toRelIso.symm_apply_apply a

@[simp, grind =] theorem apply_symm_apply (e : Iso Q R) (b : R) :
    e (e.symm b) = b := e.toRelIso.apply_symm_apply b

@[simp] theorem refl_symm : (refl Q).symm = refl Q := rfl

/-- Composition of co-quantale isomorphisms in diagram order: `(e₁.trans e₂) a = e₂ (e₁ a)`. -/
def trans (e₁ : Iso Q R) (e₂ : Iso R S) : Iso Q S :=
  { e₁.toRelIso.trans e₂.toRelIso with
    map_mul' := fun a b ↦ by change e₂ (e₁ (a * b)) = e₂ (e₁ a) * e₂ (e₁ b); rw [map_mul, map_mul] }

@[norm_cast] theorem coe_trans (e₁ : Iso Q R) (e₂ : Iso R S) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp, grind =] theorem trans_apply (e₁ : Iso Q R) (e₂ : Iso R S) (a : Q) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

@[simp, grind =] theorem trans_refl (e : Iso Q R) : e.trans (refl R) = e := by ext; rfl

@[simp, grind =] theorem refl_trans (e : Iso Q R) : (refl Q).trans e = e := by ext; rfl

/-- Associativity of `Quantale.Coquantale.Iso.trans`. -/
theorem trans_assoc (e₁ : Iso Q R) (e₂ : Iso R S) (e₃ : Iso S T) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext; rfl

@[simp, grind =] theorem symm_trans_self (e : Iso Q R) :
    e.symm.trans e = refl R := by ext; simp

@[simp, grind =] theorem self_trans_symm (e : Iso Q R) :
    e.trans e.symm = refl Q := by ext; simp

/-- Order-duality equivalence between `Quantale.Coquantale.Iso Q R` and `Quantale.Iso Qᵒᵈ Rᵒᵈ`. -/
def dual : Iso Q R ≃ Quantale.Iso Qᵒᵈ Rᵒᵈ where
  toFun e :=
    { e.toOrderIso.dual with
      map_mul' := fun a b ↦
        congrArg OrderDual.toDual (map_mul e (OrderDual.ofDual a) (OrderDual.ofDual b)) }
  invFun e :=
    { toFun := fun a ↦ OrderDual.ofDual (e (OrderDual.toDual a))
      invFun := fun b ↦ OrderDual.ofDual (e.symm (OrderDual.toDual b))
      left_inv := fun a ↦ congrArg OrderDual.ofDual (e.symm_apply_apply (OrderDual.toDual a))
      right_inv := fun b ↦ congrArg OrderDual.ofDual (e.apply_symm_apply (OrderDual.toDual b))
      map_rel_iff' := fun {a b} ↦
        map_le_map_iff e (a := OrderDual.toDual b) (b := OrderDual.toDual a)
      map_mul' := fun a b ↦
        congrArg OrderDual.ofDual (map_mul e (OrderDual.toDual a) (OrderDual.toDual b)) }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] theorem dual_apply (e : Iso Q R) (a : Qᵒᵈ) :
    Iso.dual e a = OrderDual.toDual (e (OrderDual.ofDual a)) := rfl

@[simp, grind =] theorem dual_symm_apply (e : Quantale.Iso Qᵒᵈ Rᵒᵈ) (a : Q) :
    Iso.dual.symm e a = OrderDual.ofDual (e (OrderDual.toDual a)) := rfl

@[simp] theorem dual_refl : Iso.dual (refl Q) = Quantale.Iso.refl Qᵒᵈ := rfl

@[simp] theorem dual_symm (e : Iso Q R) :
    Iso.dual e.symm = (Iso.dual e).symm := by ext; rfl

@[simp] theorem dual_trans (e₁ : Iso Q R) (e₂ : Iso R S) :
    Iso.dual (e₁.trans e₂) = (Iso.dual e₁).trans (Iso.dual e₂) := by ext; rfl
end Basic

section CompleteLattice
variable {Q R : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice R] [Mul R]

/-- Reinterpret a `Quantale.Coquantale.Iso` between complete lattices as a
`Quantale.Coquantale.Hom`. -/
def toCoquantaleHom (e : Iso Q R) : Hom Q R :=
  ⟨⟨e, sInfHomClass.map_sInf e⟩, e.map_mul'⟩

@[simp, grind =] theorem coe_toCoquantaleHom (e : Iso Q R) :
    ⇑e.toCoquantaleHom = e := rfl

/-- Every bijective `Quantale.Coquantale.Hom` between complete lattices upgrades to a
`Quantale.Coquantale.Iso` (reflecting order via `x ≤ y ↔ x ⊓ y = x`). -/
noncomputable def ofBijective (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) : Iso Q R :=
  ⟨⟨Equiv.ofBijective f ⟨hinj, hf⟩, Hom.map_le_map_iff_of_injective f hinj⟩, map_mul f⟩

@[simp, grind =] theorem ofBijective_apply (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) (a : Q) : ofBijective f hf hinj a = f a := rfl

@[simp, grind =] theorem apply_ofBijective_symm (f : Hom Q R)
    (hf : Function.Surjective f) (hinj : Function.Injective f) (b : R) :
    f ((ofBijective f hf hinj).symm b) = b := (ofBijective f hf hinj).apply_symm_apply b

@[simp, grind =] theorem ofBijective_symm_apply (f : Hom Q R)
    (hf : Function.Surjective f) (hinj : Function.Injective f) (a : Q) :
    (ofBijective f hf hinj).symm (f a) = a := (ofBijective f hf hinj).symm_apply_apply a

@[simp] theorem toCoquantaleHom_ofBijective (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) : (ofBijective f hf hinj).toCoquantaleHom = f :=
  Hom.ext fun _ ↦ rfl

@[simp] theorem toCoquantaleHom_refl : (refl Q).toCoquantaleHom = Hom.id Q := rfl

@[simp] theorem toCoquantaleHom_trans {S : Type*} [CompleteLattice S] [Mul S]
    (e₁ : Iso Q R) (e₂ : Iso R S) :
    (e₁.trans e₂).toCoquantaleHom = e₂.toCoquantaleHom.comp e₁.toCoquantaleHom := rfl
end CompleteLattice
end Iso

/-! ### Co-quantale criteria for nucleus images and co-quantale conuclei -/

end Coquantale

namespace NucleusImage
section CoquantaleCriteria
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsCoquantale Q]

/-- When the fixed-point image of `j : Quantale.Nucleus Q` is closed under `*` in `Q`,
`Quantale.NucleusImage j` is a co-quantale. -/
theorem isCoquantale_of_closed (j : Nucleus Q)
    (hclosed : ∀ a b : Q, j a = a → j b = b → j (a * b) = a * b) :
    IsCoquantale (NucleusImage j) where
  mul_sInf_distrib x s := NucleusImage.ext <| by
    have hs : j (sInf (NucleusImage.val '' s)) = sInf (NucleusImage.val '' s) := (sInf s).prop
    rw [val_mul, val_sInf, hclosed x.val _ x.prop hs, Coquantale.mul_sInf_distrib]
    simp only [val_iInf, val_mul, iInf_image]
    exact biInf_congr fun y _ ↦ (hclosed x.val y.val x.prop y.prop).symm
  sInf_mul_distrib s y := NucleusImage.ext <| by
    have hs : j (sInf (NucleusImage.val '' s)) = sInf (NucleusImage.val '' s) := (sInf s).prop
    rw [val_mul, val_sInf, hclosed _ y.val hs y.prop, Coquantale.sInf_mul_distrib]
    simp only [val_iInf, val_mul, iInf_image]
    exact biInf_congr fun x _ ↦ (hclosed x.val y.val x.prop y.prop).symm

/-- When a nucleus `j : Quantale.Nucleus Q` preserves arbitrary infima `sInf`,
`Quantale.NucleusImage j` is a co-quantale. -/
theorem isCoquantale_of_map_sInf (j : Nucleus Q)
    (hsInf : ∀ s : Set Q, j (sInf s) = sInf (j '' s)) :
    IsCoquantale (NucleusImage j) where
  mul_sInf_distrib x s := NucleusImage.ext <| by
    have hset : x.val * sInf (NucleusImage.val '' s) =
        sInf ((fun y : NucleusImage j ↦ x.val * y.val) '' s) := by
      rw [Coquantale.mul_sInf_distrib, iInf_image, ← sInf_image]
    rw [val_mul, val_sInf, hset, hsInf, ← Set.image_comp, sInf_image]
    simp only [Function.comp_def, val_iInf, val_mul]
  sInf_mul_distrib s y := NucleusImage.ext <| by
    have hset : sInf (NucleusImage.val '' s) * y.val =
        sInf ((fun x : NucleusImage j ↦ x.val * y.val) '' s) := by
      rw [Coquantale.sInf_mul_distrib, iInf_image, ← sInf_image]
    rw [val_mul, val_sInf, hset, hsInf, ← Set.image_comp, sInf_image]
    simp only [Function.comp_def, val_iInf, val_mul]
end CoquantaleCriteria
end NucleusImage

namespace Coquantale

section IsConucleus

/-- A map `σ : Q → Q` is a **co-quantale conucleus** if it is deflationary (`σ a ≤ a`),
monotone, idempotent (`σ (σ a) = σ a`), and colax-multiplicative (`σ (a * b) ≤ σ a * σ b`). -/
def IsConucleus {Q : Type*} [Preorder Q] [Mul Q] (σ : Q → Q) : Prop :=
  (∀ a : Q, σ a ≤ a) ∧ Monotone σ ∧ (∀ a : Q, σ (σ a) = σ a) ∧ (∀ a b : Q, σ (a * b) ≤ σ a * σ b)

section IsConucleusDefs
variable {Q : Type*} [Preorder Q] [Mul Q]

/-- Definitional formula for `Coquantale.IsConucleus`. -/
theorem isConucleus_def (σ : Q → Q) :
    IsConucleus σ =
      ((∀ a : Q, σ a ≤ a) ∧ Monotone σ ∧ (∀ a : Q, σ (σ a) = σ a) ∧
        (∀ a b : Q, σ (a * b) ≤ σ a * σ b)) := rfl

@[simp, grind =] theorem isConucleus_iff {σ : Q → Q} :
    IsConucleus σ ↔
      (∀ a : Q, σ a ≤ a) ∧ Monotone σ ∧ (∀ a : Q, σ (σ a) = σ a) ∧
        (∀ a b : Q, σ (a * b) ≤ σ a * σ b) := Iff.rfl

/-- Deflationary law for `Coquantale.IsConucleus`. -/
theorem IsConucleus.apply_le {σ : Q → Q} (hσ : IsConucleus σ) (a : Q) : σ a ≤ a := hσ.1 a

/-- Monotonicity for `Coquantale.IsConucleus`. -/
theorem IsConucleus.monotone {σ : Q → Q} (hσ : IsConucleus σ) : Monotone σ := hσ.2.1

/-- Idempotence for `Coquantale.IsConucleus`. -/
theorem IsConucleus.idempotent {σ : Q → Q} (hσ : IsConucleus σ) (a : Q) : σ (σ a) = σ a :=
  hσ.2.2.1 a

/-- Colax multiplicativity for `Coquantale.IsConucleus`. -/
theorem IsConucleus.map_mul_le {σ : Q → Q} (hσ : IsConucleus σ) (a b : Q) :
    σ (a * b) ≤ σ a * σ b := hσ.2.2.2 a b
end IsConucleusDefs

/-- Bundled **co-quantale conucleus** on a preordered magma `(Q, ≤, *)`. -/
structure Conucleus (Q : Type*) [Preorder Q] [Mul Q] extends Q →o Q where
  /-- A co-quantale conucleus is deflationary: `σ a ≤ a`. -/
  apply_le' : ∀ a : Q, toFun a ≤ a
  /-- A co-quantale conucleus is idempotent: `σ (σ a) = σ a`. -/
  idempotent' : ∀ a : Q, toFun (toFun a) = toFun a
  /-- A co-quantale conucleus is colax-multiplicative: `σ (a * b) ≤ σ a * σ b`. -/
  map_mul_le' : ∀ a b : Q, toFun (a * b) ≤ toFun a * toFun b

/-- Underlying `OrderHom` of a `Coquantale.Conucleus`. -/
add_decl_doc Conucleus.toOrderHom

namespace Conucleus
section Preorder
variable {Q : Type*} [Preorder Q] [Mul Q]

/-- `FunLike` instance for `Coquantale.Conucleus`. -/
instance instFunLike : FunLike (Conucleus Q) Q Q where
  coe σ := σ.toFun
  coe_injective σ₁ σ₂ h := by obtain ⟨⟨_, _⟩, _, _, _⟩ := σ₁; obtain ⟨⟨_, _⟩, _, _, _⟩ := σ₂; congr

/-- `OrderHomClass` instance for `Coquantale.Conucleus`. -/
instance instOrderHomClass : OrderHomClass (Conucleus Q) Q Q where map_rel σ _ _ h := σ.monotone' h

/-- Underlying `toFun` field of `Coquantale.Conucleus` agrees with coercion. -/
theorem toFun_eq_coe (σ : Conucleus Q) : σ.toFun = σ := rfl

@[simp, grind =] theorem coe_toOrderHom (σ : Conucleus Q) : ⇑σ.toOrderHom = σ := rfl

@[simp, grind =] theorem coe_mk (f : Q →o Q) (hle : ∀ a : Q, f a ≤ a)
    (hid : ∀ a : Q, f (f a) = f a) (hmul : ∀ a b : Q, f (a * b) ≤ f a * f b) :
    ⇑(mk f hle hid hmul) = f := rfl

/-- Two co-quantale conuclei are equal if and only if they agree pointwise. -/
@[ext] theorem ext {σ₁ σ₂ : Conucleus Q} (h : ∀ a : Q, σ₁ a = σ₂ a) : σ₁ = σ₂ :=
  DFunLike.ext σ₁ σ₂ h

/-- Every bundled `Coquantale.Conucleus` satisfies `Coquantale.IsConucleus`. -/
theorem isConucleus (σ : Conucleus Q) : IsConucleus σ :=
  ⟨σ.apply_le', σ.monotone', σ.idempotent', σ.map_mul_le'⟩

/-- Construct a bundled `Coquantale.Conucleus` from a function satisfying
`Coquantale.IsConucleus`. -/
def ofFun (σ : Q → Q) (hσ : IsConucleus σ) : Conucleus Q :=
  ⟨⟨σ, hσ.monotone⟩, hσ.apply_le, hσ.idempotent, hσ.map_mul_le⟩

@[simp, norm_cast] theorem coe_ofFun (σ : Q → Q) (hσ : IsConucleus σ) : ⇑(ofFun σ hσ) = σ := rfl

@[simp, grind =] theorem ofFun_apply (σ : Q → Q) (hσ : IsConucleus σ) (a : Q) :
    ofFun σ hσ a = σ a := rfl

/-- Deflationary law `σ a ≤ a` for `Coquantale.Conucleus`. -/
theorem apply_le (σ : Conucleus Q) (a : Q) : σ a ≤ a := σ.apply_le' a

/-- Monotonicity of a `Coquantale.Conucleus`. -/
theorem monotone (σ : Conucleus Q) : Monotone σ := σ.monotone'

@[simp] theorem idempotent (σ : Conucleus Q) (a : Q) : σ (σ a) = σ a := σ.idempotent' a

/-- Colax multiplicativity `σ (a * b) ≤ σ a * σ b` for `Coquantale.Conucleus`. -/
theorem map_mul_le (σ : Conucleus Q) (a b : Q) : σ (a * b) ≤ σ a * σ b := σ.map_mul_le' a b
end Preorder

section PartialOrder
variable {Q : Type*} [PartialOrder Q] [Mul Q]

/-- Pointwise partial order on `Coquantale.Conucleus Q`. -/
instance instPartialOrder : PartialOrder (Conucleus Q) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

@[simp, norm_cast] theorem coe_le_coe {σ₁ σ₂ : Conucleus Q} : ⇑σ₁ ≤ ⇑σ₂ ↔ σ₁ ≤ σ₂ := Iff.rfl

/-- Left-absorption law `σ (σ a * b) = σ (a * b)` when `σ b = b` and right multiplication is
monotone. -/
theorem map_mul_left_apply_of_fixed [MulRightMono Q] (σ : Conucleus Q)
    {a b : Q} (hb : σ b = b) : σ (σ a * b) = σ (a * b) :=
  le_antisymm (σ.monotone (mul_le_mul_left (σ.apply_le a) b)) <| by
    calc σ (a * b) = σ (σ (a * b)) := (σ.idempotent (a * b)).symm
      _ ≤ σ (σ a * σ b) := σ.monotone (σ.map_mul_le a b)
      _ = σ (σ a * b) := by rw [hb]

/-- Right-absorption law `σ (a * σ b) = σ (a * b)` when `σ a = a` and left multiplication is
monotone. -/
theorem map_mul_right_apply_of_fixed [MulLeftMono Q] (σ : Conucleus Q)
    {a b : Q} (ha : σ a = a) : σ (a * σ b) = σ (a * b) :=
  le_antisymm (σ.monotone (mul_le_mul_right (σ.apply_le b) a)) <| by
    calc σ (a * b) = σ (σ (a * b)) := (σ.idempotent (a * b)).symm
      _ ≤ σ (σ a * σ b) := σ.monotone (σ.map_mul_le a b)
      _ = σ (a * σ b) := by rw [ha]
end PartialOrder

section CompleteLattice
variable {Q : Type*} [CompleteLattice Q] [Mul Q]

@[simp] theorem map_bot (σ : Conucleus Q) : σ ⊥ = ⊥ := eq_bot_iff.mpr (σ.apply_le ⊥)

/-- The fixed-point set of a `Coquantale.Conucleus` is closed under arbitrary suprema `sSup`. -/
theorem sSup_mem_fixedPoints (σ : Conucleus Q) {s : Set Q} (hs : ∀ x ∈ s, σ x = x) :
    σ (sSup s) = sSup s :=
  le_antisymm (σ.apply_le (sSup s))
    (sSup_le fun x hx ↦ (hs x hx).symm.trans_le (σ.monotone (le_sSup hx)))
end CompleteLattice
end Conucleus

/-- The fixed-point image `{x : Q // σ x = x}` of a `Coquantale.Conucleus σ`. -/
@[ext]
structure ConucleusImage {Q : Type*} [Preorder Q] [Mul Q] (σ : Conucleus Q) where
  /-- Underlying element of `Q`. -/
  val : Q
  /-- Proof that `val` is fixed by `σ`. -/
  fixed : σ val = val

namespace ConucleusImage
section Order
variable {Q : Type*} [PartialOrder Q] [Mul Q] {σ : Conucleus Q}

/-- Injectivity of `ConucleusImage.val`. -/
theorem val_injective : Function.Injective (ConucleusImage.val (σ := σ)) :=
  fun _ _ h ↦ ConucleusImage.ext h

@[simp] theorem val_inj {a b : ConucleusImage σ} : a.val = b.val ↔ a = b := val_injective.eq_iff

/-- Partial order on `Coquantale.ConucleusImage σ` inherited from `Q`. -/
instance instPartialOrder (σ : Conucleus Q) : PartialOrder (ConucleusImage σ) :=
  PartialOrder.lift ConucleusImage.val fun _ _ h ↦ ConucleusImage.ext h

@[simp] theorem val_le_val {a b : ConucleusImage σ} : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

@[simp] theorem val_lt_val {a b : ConucleusImage σ} : a.val < b.val ↔ a < b := Iff.rfl
end Order

section Lattice
variable {Q : Type*} [CompleteLattice Q] [Mul Q]

/-- Arbitrary infimum on `Coquantale.ConucleusImage σ`, given by `σ (sInf (val '' s))`. -/
instance instInfSet (σ : Conucleus Q) : InfSet (ConucleusImage σ) where
  sInf s := ⟨σ (sInf (ConucleusImage.val '' s)), σ.idempotent _⟩

@[simp] theorem val_sInf {σ : Conucleus Q} (s : Set (ConucleusImage σ)) :
    (sInf s).val = σ (sInf (ConucleusImage.val '' s)) := rfl

/-- Complete lattice structure on `Coquantale.ConucleusImage σ`. -/
noncomputable instance instCompleteLattice (σ : Conucleus Q) :
    CompleteLattice (ConucleusImage σ) :=
  completeLatticeOfInf (ConucleusImage σ) fun s ↦ by
    refine ⟨fun x hx ↦ (σ.apply_le _).trans (sInf_le (Set.mem_image_of_mem _ hx)), fun b hb ↦ ?_⟩
    change b.val ≤ σ (sInf (ConucleusImage.val '' s))
    rw [← b.fixed]; exact σ.monotone (le_sInf <| by rintro _ ⟨x, hx, rfl⟩; exact hb hx)

@[simp] theorem val_iInf {ι : Sort*} {σ : Conucleus Q} (f : ι → ConucleusImage σ) :
    (⨅ i, f i).val = σ (⨅ i, (f i).val) := by rw [iInf, val_sInf, sInf_image, iInf_range]
end Lattice

section Mul
variable {Q : Type*} [Preorder Q] [Mul Q]

/-- Multiplication on `Coquantale.ConucleusImage σ` given by `a * b := σ (a.val * b.val)`. -/
instance instMul (σ : Conucleus Q) : Mul (ConucleusImage σ) :=
  ⟨fun a b ↦ ⟨σ (a.val * b.val), σ.idempotent _⟩⟩

@[simp] theorem val_mul {σ : Conucleus Q} (a b : ConucleusImage σ) :
    (a * b).val = σ (a.val * b.val) := rfl
end Mul

section Semigroup
variable {Q : Type*} [PartialOrder Q] [Semigroup Q] [MulLeftMono Q] [MulRightMono Q]

/-- Semigroup structure on `Coquantale.ConucleusImage σ` when multiplication on `Q` is monotone. -/
instance instSemigroup (σ : Conucleus Q) : Semigroup (ConucleusImage σ) where
  mul_assoc a b c := ConucleusImage.ext <| by
    change σ (σ (a.val * b.val) * c.val) = σ (a.val * σ (b.val * c.val))
    rw [σ.map_mul_left_apply_of_fixed c.fixed, σ.map_mul_right_apply_of_fixed a.fixed, mul_assoc]
end Semigroup

section IsCoquantale
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsCoquantale Q]

/-- Every `Coquantale.ConucleusImage σ` unconditionally forms a co-quantale. -/
instance instIsCoquantale (σ : Conucleus Q) : IsCoquantale (ConucleusImage σ) where
  mul_sInf_distrib x s := by
    refine le_antisymm (le_iInf₂ fun y hy ↦ ?_) ?_
    · exact val_le_val.mp (σ.monotone (mul_le_mul_right (val_le_val.mpr (sInf_le hy)) x.val))
    · let m : ConucleusImage σ := ⨅ y ∈ s, x * y
      have hm_le : m.val ≤ x.val * sInf (ConucleusImage.val '' s) := by
        rw [mul_sInf_distrib, iInf_image]
        exact le_iInf₂ fun y hy ↦ (val_le_val.mpr (iInf₂_le y hy)).trans (σ.apply_le _)
      change m.val ≤ σ (x.val * (sInf s).val)
      calc m.val = σ (σ m.val) := by rw [m.fixed, m.fixed]
        _ ≤ σ (σ (x.val * sInf (ConucleusImage.val '' s))) := σ.monotone (σ.monotone hm_le)
        _ ≤ σ (σ x.val * σ (sInf (ConucleusImage.val '' s))) :=
          σ.monotone (σ.map_mul_le x.val (sInf (ConucleusImage.val '' s)))
        _ = σ (x.val * (sInf s).val) := by rw [x.fixed, val_sInf]
  sInf_mul_distrib s y := by
    refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) ?_
    · exact val_le_val.mp (σ.monotone (mul_le_mul_left (val_le_val.mpr (sInf_le hx)) y.val))
    · let m : ConucleusImage σ := ⨅ x ∈ s, x * y
      have hm_le : m.val ≤ sInf (ConucleusImage.val '' s) * y.val := by
        rw [sInf_mul_distrib, iInf_image]
        exact le_iInf₂ fun x hx ↦ (val_le_val.mpr (iInf₂_le x hx)).trans (σ.apply_le _)
      change m.val ≤ σ ((sInf s).val * y.val)
      calc m.val = σ (σ m.val) := by rw [m.fixed, m.fixed]
        _ ≤ σ (σ (sInf (ConucleusImage.val '' s) * y.val)) := σ.monotone (σ.monotone hm_le)
        _ ≤ σ (σ (sInf (ConucleusImage.val '' s)) * σ y.val) :=
          σ.monotone (σ.map_mul_le (sInf (ConucleusImage.val '' s)) y.val)
        _ = σ ((sInf s).val * y.val) := by rw [y.fixed, val_sInf]
end IsCoquantale
end ConucleusImage
end IsConucleus

/-! ### Concrete co-quantales and nucleus sharpness counterexample -/

/-- The unique one-element co-quantale `PUnit` satisfies `Quantale.IsCoquantale`. -/
scoped instance instIsCoquantalePUnit : IsCoquantale PUnit where
  mul_sInf_distrib _ _ := rfl
  sInf_mul_distrib _ _ := rfl

section Counterexample

@[ext] private structure BoolCube where val : Fin 3 → Bool

private def boolCubeEquiv : BoolCube ≃ (Fin 3 → Bool) :=
  ⟨BoolCube.val, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable instance instCompletelyDistribLattice_BoolCube :
    CompletelyDistribLattice BoolCube := boolCubeEquiv.completelyDistribLattice

private noncomputable instance instMul_BoolCube : Mul BoolCube := ⟨(· ⊔ ·)⟩

private noncomputable instance instSemigroup_BoolCube : Semigroup BoolCube := ⟨sup_assoc⟩

private instance instIsCoquantale_BoolCube : IsCoquantale BoolCube where
  mul_sInf_distrib _ _ := sup_sInf_eq
  sInf_mul_distrib _ _ := sInf_sup_eq

private def boolCubeTrueCard (u : BoolCube) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 ↦ u.val i = true).card

private noncomputable def boolCubeNucleusFun (u : BoolCube) : BoolCube :=
  if 2 ≤ boolCubeTrueCard u then ⊤ else u

private lemma boolCube_val_le_val {u v : BoolCube} : u ≤ v ↔ ∀ i : Fin 3, u.val i ≤ v.val i :=
  Iff.rfl

private lemma boolCube_val_top (i : Fin 3) : (⊤ : BoolCube).val i = true := rfl

private lemma boolCube_val_sup (u v : BoolCube) (i : Fin 3) :
    (u ⊔ v).val i = (u.val i || v.val i) := rfl

private lemma boolCube_val_inf (u v : BoolCube) (i : Fin 3) :
    (u ⊓ v).val i = (u.val i && v.val i) := rfl

private lemma boolCube_trueCard_mono {u v : BoolCube} (h : u ≤ v) :
    boolCubeTrueCard u ≤ boolCubeTrueCard v := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Bool.le_iff_imp.mp (boolCube_val_le_val.mp h i) hi

private lemma boolCube_trueCard_top : boolCubeTrueCard (⊤ : BoolCube) = 3 := by
  have h : (Finset.univ.filter fun i : Fin 3 ↦ (⊤ : BoolCube).val i = true) = Finset.univ := by
    ext i; simp [boolCube_val_top]
  rw [boolCubeTrueCard, h, Finset.card_univ, Fintype.card_fin]

private lemma boolCubeNucleusFun_isNucleus : IsNucleus boolCubeNucleusFun := by
  refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
  · unfold boolCubeNucleusFun; split_ifs; exacts [le_top, le_rfl]
  · unfold boolCubeNucleusFun
    split_ifs with hu hv hv
    · exact le_rfl
    · exact absurd (hu.trans (boolCube_trueCard_mono huv)) hv
    · exact le_top
    · exact huv
  · unfold boolCubeNucleusFun
    split_ifs with hu htop
    · rfl
    · exfalso; apply htop; rw [boolCube_trueCard_top]; omega
    · rfl
  · change boolCubeNucleusFun u ⊔ boolCubeNucleusFun v ≤ boolCubeNucleusFun (u ⊔ v)
    by_cases huv : 2 ≤ boolCubeTrueCard (u ⊔ v)
    · rw [show boolCubeNucleusFun (u ⊔ v) = ⊤ from ite_eq_left_iff.mpr fun h ↦ absurd huv h]
      exact le_top
    · have hu : ¬ 2 ≤ boolCubeTrueCard u :=
        fun h ↦ huv (h.trans (boolCube_trueCard_mono le_sup_left))
      have hv : ¬ 2 ≤ boolCubeTrueCard v :=
        fun h ↦ huv (h.trans (boolCube_trueCard_mono le_sup_right))
      rw [show boolCubeNucleusFun u = u from ite_eq_right_iff.mpr fun h ↦ absurd h hu,
        show boolCubeNucleusFun v = v from ite_eq_right_iff.mpr fun h ↦ absurd h hv,
        show boolCubeNucleusFun (u ⊔ v) = u ⊔ v from ite_eq_right_iff.mpr fun h ↦ absurd h huv]

private noncomputable def boolCubeNucleus : Nucleus BoolCube :=
  Nucleus.ofIsNucleus boolCubeNucleusFun boolCubeNucleusFun_isNucleus

private def boolCubeBasis (k : Fin 3) : BoolCube := ⟨fun i ↦ decide (i = k)⟩

private lemma boolCube_trueCard_basis (k : Fin 3) : boolCubeTrueCard (boolCubeBasis k) = 1 := by
  have h : (Finset.univ.filter fun i : Fin 3 ↦ (boolCubeBasis k).val i = true) = {k} := by
    ext i; simp [boolCubeBasis]
  rw [boolCubeTrueCard, h, Finset.card_singleton]

private lemma boolCubeNucleus_basis (k : Fin 3) :
    boolCubeNucleus (boolCubeBasis k) = boolCubeBasis k := by
  have hk : ¬ 2 ≤ boolCubeTrueCard (boolCubeBasis k) := by rw [boolCube_trueCard_basis k]; omega
  simp only [boolCubeNucleus, Nucleus.ofIsNucleus_apply, boolCubeNucleusFun, ite_eq_right_iff]
  exact fun h ↦ absurd h hk

private lemma boolCubeNucleus_basis_sup {k₁ k₂ : Fin 3} (hne : k₁ ≠ k₂) :
    boolCubeNucleus (boolCubeBasis k₁ ⊔ boolCubeBasis k₂) = ⊤ := by
  have hsub : {k₁, k₂} ⊆
      Finset.univ.filter fun i : Fin 3 ↦ (boolCubeBasis k₁ ⊔ boolCubeBasis k₂).val i = true := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
    rw [boolCube_val_sup, Bool.or_eq_true]
    rcases hi with rfl | rfl <;> [exact Or.inl (decide_eq_true rfl);
      exact Or.inr (decide_eq_true rfl)]
  have hcard : 2 ≤ boolCubeTrueCard (boolCubeBasis k₁ ⊔ boolCubeBasis k₂) := by
    rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
  simp only [boolCubeNucleus, Nucleus.ofIsNucleus_apply, boolCubeNucleusFun, ite_eq_left_iff]
  exact fun h ↦ absurd hcard h

private lemma boolCube_basis_zero_inf_one_sup_two :
    boolCubeBasis 0 ⊓ boolCubeBasis 1 ⊔ boolCubeBasis 2 = boolCubeBasis 2 := by
  ext i; rw [boolCube_val_sup, boolCube_val_inf]
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · omega

/-- Sharpness counterexample: there exists a completely distributive co-quantale `Q` and a
nucleus `j : Quantale.Nucleus Q` such that `Quantale.NucleusImage j` fails to be a co-quantale. -/
theorem exists_nucleus_not_isCoquantale :
    ∃ (Q : Type) (_ : Semigroup Q) (_ : CompletelyDistribLattice Q) (_ : IsCoquantale Q)
      (j : Nucleus Q), ¬ IsCoquantale (NucleusImage j) := by
  refine ⟨BoolCube, inferInstance, inferInstance, inferInstance, boolCubeNucleus, fun hco ↦ ?_⟩
  let x₀ : NucleusImage boolCubeNucleus := ⟨boolCubeBasis 0, boolCubeNucleus_basis 0⟩
  let x₁ : NucleusImage boolCubeNucleus := ⟨boolCubeBasis 1, boolCubeNucleus_basis 1⟩
  let x₂ : NucleusImage boolCubeNucleus := ⟨boolCubeBasis 2, boolCubeNucleus_basis 2⟩
  have hdist : (x₀ ⊓ x₁) * x₂ = (x₀ * x₂) ⊓ (x₁ * x₂) :=
    @Coquantale.inf_mul_distrib _ _ _ hco x₀ x₁ x₂
  have hlhs : ((x₀ ⊓ x₁) * x₂).val = boolCubeBasis 2 := by
    rw [NucleusImage.val_mul, NucleusImage.val_inf]
    change boolCubeNucleus (boolCubeBasis 0 ⊓ boolCubeBasis 1 ⊔ boolCubeBasis 2) = boolCubeBasis 2
    rw [boolCube_basis_zero_inf_one_sup_two, boolCubeNucleus_basis 2]
  have hrhs : ((x₀ * x₂) ⊓ (x₁ * x₂)).val = ⊤ := by
    rw [NucleusImage.val_inf, NucleusImage.val_mul, NucleusImage.val_mul]
    change boolCubeNucleus (boolCubeBasis 0 ⊔ boolCubeBasis 2) ⊓
      boolCubeNucleus (boolCubeBasis 1 ⊔ boolCubeBasis 2) = ⊤
    rw [boolCubeNucleus_basis_sup (by decide), boolCubeNucleus_basis_sup (by decide), top_inf_eq]
  have heq : boolCubeBasis 2 = (⊤ : BoolCube) := by
    rw [← hlhs, ← hrhs]; exact congrArg NucleusImage.val hdist
  exact Bool.false_ne_true (congrArg (fun u : BoolCube ↦ u.val 0) heq)

end Counterexample
end Coquantale
end Quantale
