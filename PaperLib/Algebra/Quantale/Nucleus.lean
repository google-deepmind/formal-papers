module

public import PaperLib.Algebra.Quantale.Basic
public import PaperLib.Order.Frame.Subframe

/-!
# Quantale Nuclei, Fixed-Point Quotient Quantales, and Representation

This module develops nuclei on ordered multiplicative structures and quantales, their fixed-point
quotient quantales, and the representation theorem associating a quantale nucleus and quotient
isomorphism to every surjective quantale homomorphism:
- Predicate and bundled quantale nuclei (`Quantale.IsNucleus`, `Quantale.Nucleus`), coercion to
  `ClosureOperator`, multiplicative compatibility `Quantale.Nucleus.map_mul_apply_eq`, and
  identity nucleus `Quantale.Nucleus.id`;
- Fixed-point quotient carrier `Quantale.NucleusImage j` for `j : Quantale.Nucleus Q`, closure
  under arbitrary infima `sInf`, complete lattice structure (`val_sInf`, `val_iInf`, `val_inf`,
  `val_top`, `val_sSup`, `val_iSup`, `val_sup`, `val_bot`), quotient semigroup and quantale
  structure (`Quantale.NucleusImage.instIsQuantale`), and canonical surjective quotient homomorphism
  `Quantale.Nucleus.toQuantaleHom`;
- Quotient subset predicate `Quantale.IsQuotient` (`isQuotient_def`, `isQuotient_iff`,
  `range_eq_isQuotient`, `isQuotient_univ`) and closure under `sInf` and left/right residuation;
- Surjective homomorphism to nucleus representation theorem (`Quantale.Nucleus.ofSurjectiveHom`,
  `Quantale.Nucleus.quotientIsoOfSurjectiveHom`) factoring any surjective `Quantale.Hom Q R`
  through `Quantale.NucleusImage`;
- Concrete positive and negative witnesses (`Quantale.exists_nontrivial_quotient_nucleus`,
  `Quantale.exists_closureOperator_not_isNucleus`).

## Main declarations

- `Quantale.IsNucleus`, `Quantale.isNucleus_def`, `Quantale.isNucleus_iff`, `Quantale.isNucleus_id`.
- `Quantale.Nucleus`, `Quantale.Nucleus.toClosureOperator`, `Quantale.Nucleus.le_apply`,
  `Quantale.Nucleus.monotone`, `Quantale.Nucleus.idempotent`, `Quantale.Nucleus.mul_le`,
  `Quantale.Nucleus.map_mul_apply_eq`, `Quantale.Nucleus.id`.
- `Quantale.NucleusImage`, `Quantale.NucleusImage.coe_injective`,
  `Quantale.NucleusImage.instPartialOrder`, `Quantale.NucleusImage.instCompleteLattice`,
  `Quantale.NucleusImage.instSemigroup`, `Quantale.NucleusImage.instIsQuantale`,
  `Quantale.Nucleus.toQuantaleHom`, `Quantale.Nucleus.toQuantaleHom_surjective`.
- `Quantale.IsQuotient`, `Quantale.isQuotient_def`, `Quantale.isQuotient_iff`,
  `Quantale.range_eq_isQuotient`, `Quantale.isQuotient_univ`.
- `Quantale.Nucleus.ofSurjectiveHom`, `Quantale.Nucleus.quotientIsoOfSurjectiveHom`,
  `Quantale.Nucleus.quotientIsoOfSurjectiveHom_apply`,
  `Quantale.Nucleus.quotientIsoOfSurjectiveHom_symm_apply`.
- `Quantale.exists_nontrivial_quotient_nucleus`,
  `Quantale.exists_closureOperator_not_isNucleus`.

## References

* Hongwei Wu, *The quantale of order-preserving maps*, arXiv:2202.08018 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Quantale

/-! ### Quantale nucleus predicate and bundled `Quantale.Nucleus` -/

section IsNucleus

variable {Q : Type*} [Preorder Q] [Mul Q]

/-- A map `j : Q → Q` on an ordered multiplicative structure is a **quantale nucleus** if it is
extensive, monotone, idempotent, and satisfies `j a * j b ≤ j (a * b)` for all `a, b : Q`. -/
def IsNucleus (j : Q → Q) : Prop :=
  (∀ a : Q, a ≤ j a) ∧ Monotone j ∧ (∀ a : Q, j (j a) = j a) ∧
    (∀ a b : Q, j a * j b ≤ j (a * b))

/-- Definitional formula for `Quantale.IsNucleus`. -/
theorem isNucleus_def (j : Q → Q) :
    IsNucleus j =
      ((∀ a : Q, a ≤ j a) ∧ Monotone j ∧ (∀ a : Q, j (j a) = j a) ∧
        (∀ a b : Q, j a * j b ≤ j (a * b))) :=
  rfl

/-- Characterization of `Quantale.IsNucleus`. -/
@[simp, grind =]
theorem isNucleus_iff {j : Q → Q} :
    IsNucleus j ↔
      (∀ a : Q, a ≤ j a) ∧ Monotone j ∧ (∀ a : Q, j (j a) = j a) ∧
        (∀ a b : Q, j a * j b ≤ j (a * b)) :=
  Iff.rfl

/-- Every quantale nucleus is extensive: `a ≤ j a`. -/
theorem IsNucleus.le_apply {j : Q → Q} (hj : IsNucleus j) (a : Q) : a ≤ j a := hj.1 a

/-- Every quantale nucleus is monotone. -/
theorem IsNucleus.monotone {j : Q → Q} (hj : IsNucleus j) : Monotone j := hj.2.1

/-- Every quantale nucleus is idempotent: `j (j a) = j a`. -/
theorem IsNucleus.idempotent {j : Q → Q} (hj : IsNucleus j) (a : Q) : j (j a) = j a :=
  hj.2.2.1 a

/-- Every quantale nucleus satisfies `j a * j b ≤ j (a * b)`. -/
theorem IsNucleus.mul_le {j : Q → Q} (hj : IsNucleus j) (a b : Q) : j a * j b ≤ j (a * b) :=
  hj.2.2.2 a b

/-- The identity map on `Q` is a quantale nucleus. -/
theorem isNucleus_id : IsNucleus (_root_.id : Q → Q) :=
  ⟨fun _ ↦ le_rfl, monotone_id, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩

end IsNucleus

/-- A bundled **quantale nucleus** on an ordered multiplicative type `Q`, i.e., an extensive,
monotone, idempotent map `j : Q → Q` satisfying `j a * j b ≤ j (a * b)`. -/
structure Nucleus (Q : Type*) [Preorder Q] [Mul Q] where
  /-- The underlying function of a quantale nucleus. -/
  toFun : Q → Q
  /-- A nucleus is extensive: `a ≤ j a`. -/
  le_apply' : ∀ a : Q, a ≤ toFun a
  /-- A nucleus is monotone. -/
  monotone' : Monotone toFun
  /-- A nucleus is idempotent: `j (j a) = j a`. -/
  idempotent' : ∀ a : Q, toFun (toFun a) = toFun a
  /-- Multiplicative compatibility: `j a * j b ≤ j (a * b)`. -/
  mul_le' : ∀ a b : Q, toFun a * toFun b ≤ toFun (a * b)

namespace Nucleus

section Preorder

variable {Q : Type*} [Preorder Q] [Mul Q]

/-- `FunLike` instance for `Quantale.Nucleus`. -/
instance instFunLike : FunLike (Nucleus Q) Q Q where
  coe j := j.toFun
  coe_injective j₁ j₂ h := by
    cases j₁
    cases j₂
    congr

/-- `OrderHomClass` instance for `Quantale.Nucleus`. -/
instance instOrderHomClass : OrderHomClass (Nucleus Q) Q Q where
  map_rel j _ _ h := j.monotone' h

/-- Underlying `toFun` field of `Quantale.Nucleus` agrees with coercion. -/
theorem toFun_eq_coe (j : Nucleus Q) : j.toFun = j := rfl

/-- Coercion of `Nucleus.mk` to a function recovers `f`. -/
@[simp, grind =]
theorem coe_mk (f : Q → Q) (h1 : ∀ a : Q, a ≤ f a) (h2 : Monotone f)
    (h3 : ∀ a : Q, f (f a) = f a) (h4 : ∀ a b : Q, f a * f b ≤ f (a * b)) :
    ⇑(mk f h1 h2 h3 h4) = f :=
  rfl

/-- Two quantale nuclei are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {j₁ j₂ : Nucleus Q} (h : ∀ a : Q, j₁ a = j₂ a) : j₁ = j₂ :=
  DFunLike.ext j₁ j₂ h

/-- Reinterpret a quantale nucleus as a `ClosureOperator Q`. -/
def toClosureOperator (j : Nucleus Q) : ClosureOperator Q where
  toFun := j
  monotone' := j.monotone'
  le_closure' := j.le_apply'
  idempotent' := j.idempotent'

/-- Coercion of `j.toClosureOperator` agrees with `j`. -/
@[simp, grind =]
theorem coe_toClosureOperator (j : Nucleus Q) : ⇑j.toClosureOperator = j := rfl

/-- Reinterpret a quantale nucleus as an `OrderHom` (`Q →o Q`). -/
def toOrderHom (j : Nucleus Q) : Q →o Q :=
  ⟨j, j.monotone'⟩

/-- Coercion of `j.toOrderHom` agrees with `j`. -/
@[simp, grind =]
theorem coe_toOrderHom (j : Nucleus Q) : ⇑j.toOrderHom = j := rfl

/-- Every quantale nucleus is extensive: `a ≤ j a`. -/
theorem le_apply (j : Nucleus Q) (a : Q) : a ≤ j a := j.le_apply' a

/-- Every quantale nucleus is monotone. -/
theorem monotone (j : Nucleus Q) : Monotone j := j.monotone'

/-- Every quantale nucleus is idempotent: `j (j a) = j a`. -/
@[simp]
theorem idempotent (j : Nucleus Q) (a : Q) : j (j a) = j a := j.idempotent' a

/-- Every quantale nucleus satisfies `j a * j b ≤ j (a * b)`. -/
theorem mul_le (j : Nucleus Q) (a b : Q) : j a * j b ≤ j (a * b) := j.mul_le' a b

/-- Every bundled `Nucleus Q` satisfies `Quantale.IsNucleus`. -/
theorem isNucleus (j : Nucleus Q) : IsNucleus j :=
  ⟨j.le_apply, j.monotone, j.idempotent, j.mul_le⟩

/-- Bundle a map `j : Q → Q` with an `IsNucleus j` proof as a `Nucleus Q`. -/
def ofIsNucleus (j : Q → Q) (hj : IsNucleus j) : Nucleus Q :=
  ⟨j, hj.le_apply, hj.monotone, hj.idempotent, hj.mul_le⟩

/-- Definitional formula for `Quantale.Nucleus.ofIsNucleus`. -/
theorem ofIsNucleus_def (j : Q → Q) (hj : IsNucleus j) :
    ofIsNucleus j hj = ⟨j, hj.le_apply, hj.monotone, hj.idempotent, hj.mul_le⟩ :=
  rfl

/-- Coercion of `Quantale.Nucleus.ofIsNucleus j hj` recovers `j`. -/
@[simp, norm_cast, grind =]
theorem coe_ofIsNucleus (j : Q → Q) (hj : IsNucleus j) : ⇑(ofIsNucleus j hj) = j := rfl

/-- Pointwise evaluation of `Quantale.Nucleus.ofIsNucleus j hj`. -/
@[simp, grind =]
theorem ofIsNucleus_apply (j : Q → Q) (hj : IsNucleus j) (a : Q) :
    ofIsNucleus j hj a = j a := rfl

variable (Q) in
/-- The identity nucleus on `Q`. -/
protected def id : Nucleus Q :=
  ofIsNucleus _root_.id isNucleus_id

/-- `Nucleus Q` is inhabited by `Nucleus.id Q`. -/
instance instInhabited : Inhabited (Nucleus Q) := ⟨Nucleus.id Q⟩

/-- Coercion of `Nucleus.id Q` is the identity function. -/
@[norm_cast]
theorem coe_id : ⇑(Nucleus.id Q) = _root_.id := rfl

/-- Evaluation formula for `Nucleus.id Q`. -/
@[simp, grind =]
theorem id_apply (a : Q) : Nucleus.id Q a = a := rfl

end Preorder

section PartialOrder

variable {Q : Type*} [PartialOrder Q] [Mul Q]

/-- Pointwise partial order on `Quantale.Nucleus Q`. -/
instance instPartialOrder : PartialOrder (Nucleus Q) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Coercion of `Nucleus Q` reflects and preserves the partial order. -/
@[simp, norm_cast]
theorem coe_le_coe {j₁ j₂ : Nucleus Q} : ⇑j₁ ≤ ⇑j₂ ↔ j₁ ≤ j₂ := Iff.rfl

/-- Characterization of `j₁ ≤ j₂` via pointwise comparison. -/
theorem le_def {j₁ j₂ : Nucleus Q} : j₁ ≤ j₂ ↔ ∀ a : Q, j₁ a ≤ j₂ a := Iff.rfl

end PartialOrder

section CompleteLattice

variable {Q : Type*} [CompleteLattice Q] [Mul Q]

/-- Every nucleus fixes `⊤`. -/
@[simp]
theorem map_top (j : Nucleus Q) : j ⊤ = ⊤ :=
  le_top.antisymm (j.le_apply ⊤)

/-- Any set of fixed points of `j` is closed under arbitrary infima `sInf`. -/
theorem sInf_fixed (j : Nucleus Q) {S : Set Q} (hS : ∀ x ∈ S, j x = x) :
    j (sInf S) = sInf S := by
  refine le_antisymm (le_sInf fun x hx ↦ ?_) (j.le_apply (sInf S))
  exact (j.monotone (sInf_le hx)).trans_eq (hS x hx)

/-- Any pair of fixed points of `j` is closed under binary meets `⊓`. -/
theorem inf_fixed (j : Nucleus Q) {a b : Q} (ha : j a = a) (hb : j b = b) :
    j (a ⊓ b) = a ⊓ b :=
  le_antisymm
    (le_inf ((j.monotone inf_le_left).trans_eq ha) ((j.monotone inf_le_right).trans_eq hb))
    (j.le_apply (a ⊓ b))

/-- Arbitrary indexed joins of closures simplify under `j`: `j (⨆ i, j (f i)) = j (⨆ i, f i)`. -/
theorem map_iSup_apply {ι : Sort*} (j : Nucleus Q) (f : ι → Q) :
    j (⨆ i, j (f i)) = j (⨆ i, f i) :=
  j.toClosureOperator.closure_iSup_closure f

/-- Doubly-indexed joins of closures simplify under `j`. -/
theorem map_iSup₂_apply {ι : Sort*} {κ : ι → Sort*} (j : Nucleus Q) (f : ∀ i, κ i → Q) :
    j (⨆ (i) (k), j (f i k)) = j (⨆ (i) (k), f i k) :=
  j.toClosureOperator.closure_iSup₂_closure f

end CompleteLattice

section MulMono

variable {Q : Type*} [PartialOrder Q] [Mul Q] [MulLeftMono Q] [MulRightMono Q]

/-- Fundamental quotient multiplication identity for a nucleus on an ordered magma with monotone
multiplication: `j (j a * j b) = j (a * b)`. -/
theorem map_mul_apply_eq (j : Nucleus Q) (a b : Q) : j (j a * j b) = j (a * b) := by
  refine le_antisymm ?_ ?_
  · calc j (j a * j b)
      _ ≤ j (j (a * b)) := j.monotone (j.mul_le a b)
      _ = j (a * b) := j.idempotent (a * b)
  · exact j.monotone (mul_le_mul' (j.le_apply a) (j.le_apply b))

/-- Left nucleus absorption under monotone multiplication: `j (j a * b) = j (a * b)`. -/
@[simp]
theorem map_mul_apply_left (j : Nucleus Q) (a b : Q) : j (j a * b) = j (a * b) := by
  refine le_antisymm ?_ (j.monotone (mul_le_mul_left (j.le_apply a) b))
  calc j (j a * b)
    _ ≤ j (j a * j b) := j.monotone (mul_le_mul_right (j.le_apply b) (j a))
    _ = j (a * b) := j.map_mul_apply_eq a b

/-- Right nucleus absorption under monotone multiplication: `j (a * j b) = j (a * b)`. -/
@[simp]
theorem map_mul_apply_right (j : Nucleus Q) (a b : Q) : j (a * j b) = j (a * b) := by
  refine le_antisymm ?_ (j.monotone (mul_le_mul_right (j.le_apply b) a))
  calc j (a * j b)
    _ ≤ j (j a * j b) := j.monotone (mul_le_mul_left (j.le_apply a) (j b))
    _ = j (a * b) := j.map_mul_apply_eq a b

end MulMono

end Nucleus

/-! ### Fixed-point quotient quantales (`Quantale.NucleusImage`) -/

/-- The fixed-point quotient carrier `{x : Q | j x = x}` associated to a quantale nucleus
`j : Quantale.Nucleus Q`. -/
@[ext]
structure NucleusImage {Q : Type*} [Preorder Q] [Mul Q] (j : Nucleus Q) where
  /-- The underlying fixed-point element in `Q`. -/
  val : Q
  /-- Witness that `val` is fixed by the nucleus `j`. -/
  prop : j val = val

attribute [coe] NucleusImage.val

namespace NucleusImage

section Preorder

variable {Q : Type*} [Preorder Q] [Mul Q]

/-- Coercion from `NucleusImage j` to `Q`. -/
instance instCoeOut (j : Nucleus Q) : CoeOut (NucleusImage j) Q := ⟨NucleusImage.val⟩

/-- Coercion `(↑) : NucleusImage j → Q` is injective. -/
theorem coe_injective (j : Nucleus Q) : Function.Injective ((↑) : NucleusImage j → Q) :=
  fun _ _ h ↦ NucleusImage.ext h

/-- Equality in `NucleusImage j` reduces to equality of underlying values in `Q`. -/
@[simp]
theorem coe_inj {j : Nucleus Q} {a b : NucleusImage j} : (a : Q) = (b : Q) ↔ a = b :=
  (coe_injective j).eq_iff

/-- Coercion of `NucleusImage.mk x hx` recovers `x`. -/
@[simp, norm_cast]
theorem coe_mk {j : Nucleus Q} (x : Q) (hx : j x = x) :
    ((⟨x, hx⟩ : NucleusImage j) : Q) = x := rfl

/-- Inherited preorder on `NucleusImage j`. -/
instance instPreorder (j : Nucleus Q) : Preorder (NucleusImage j) where
  le a b := (a : Q) ≤ (b : Q)
  lt a b := (a : Q) < (b : Q)
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

/-- Coercion from `NucleusImage j` to `Q` reflects and preserves `≤`. -/
@[simp, norm_cast]
theorem coe_le_coe {j : Nucleus Q} {a b : NucleusImage j} : (a : Q) ≤ (b : Q) ↔ a ≤ b := Iff.rfl

/-- Coercion from `NucleusImage j` to `Q` reflects and preserves `<`. -/
@[simp, norm_cast]
theorem coe_lt_coe {j : Nucleus Q} {a b : NucleusImage j} : (a : Q) < (b : Q) ↔ a < b := Iff.rfl

/-- Quotient multiplication on `NucleusImage j`, defined by `a *_j b = j (a.val * b.val)`. -/
instance instMul (j : Nucleus Q) : Mul (NucleusImage j) where
  mul a b := ⟨j (a.val * b.val), j.idempotent _⟩

/-- Coercion of `a * b` in `NucleusImage j` equals `j ((a : Q) * b)` in `Q`. -/
@[simp]
theorem val_mul (j : Nucleus Q) (a b : NucleusImage j) :
    ((a * b : NucleusImage j) : Q) = j ((a : Q) * b) := rfl

end Preorder

section PartialOrder

variable {Q : Type*} [PartialOrder Q] [Mul Q]

/-- Partial order on `NucleusImage j` inherited from `Q`. -/
instance instPartialOrder (j : Nucleus Q) : PartialOrder (NucleusImage j) where
  le_antisymm _ _ hab hba := coe_injective j (le_antisymm hab hba)

end PartialOrder

section CompleteLattice

variable {Q : Type*} [CompleteLattice Q] [Mul Q]

/-- Arbitrary infima of subsets of `NucleusImage j` are fixed by `j`:
`j (sInf (val '' S)) = sInf (val '' S)`. -/
theorem sInf_val_image_eq (j : Nucleus Q) (S : Set (NucleusImage j)) :
    j (sInf (NucleusImage.val '' S)) = sInf (NucleusImage.val '' S) :=
  j.sInf_fixed fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.prop

/-- Arbitrary infima on `NucleusImage j`, computed directly in `Q`. -/
instance instInfSet (j : Nucleus Q) : InfSet (NucleusImage j) where
  sInf S := ⟨sInf (NucleusImage.val '' S), sInf_val_image_eq j S⟩

/-- Top element `⊤` of `NucleusImage j`, coinciding with `⊤ : Q`. -/
instance instTop (j : Nucleus Q) : Top (NucleusImage j) where
  top := ⟨⊤, j.map_top⟩

/-- Binary meet on `NucleusImage j`, coinciding with `⊓` in `Q`. -/
instance instMin (j : Nucleus Q) : Min (NucleusImage j) where
  min a b :=
    ⟨a.val ⊓ b.val,
      le_antisymm
        (le_inf ((j.monotone inf_le_left).trans_eq a.prop)
          ((j.monotone inf_le_right).trans_eq b.prop))
        (j.le_apply _)⟩

/-- Arbitrary suprema on `NucleusImage j`, given by `j (sSup (val '' S))`. -/
instance instSupSet (j : Nucleus Q) : SupSet (NucleusImage j) where
  sSup S := ⟨j (sSup (NucleusImage.val '' S)), j.idempotent _⟩

/-- Bottom element `⊥` of `NucleusImage j`, given by `j ⊥`. -/
instance instBot (j : Nucleus Q) : Bot (NucleusImage j) where
  bot := ⟨j ⊥, j.idempotent ⊥⟩

/-- Binary join on `NucleusImage j`, given by `j (a.val ⊔ b.val)`. -/
instance instMax (j : Nucleus Q) : Max (NucleusImage j) where
  max a b := ⟨j (a.val ⊔ b.val), j.idempotent _⟩

/-- `NucleusImage j` is inhabited by `⊥`. -/
instance instInhabited (j : Nucleus Q) : Inhabited (NucleusImage j) := ⟨⊥⟩

/-- Complete lattice structure on `NucleusImage j`, reusing `InfSet`, `Top`, `Min`, `SupSet`,
`Bot`, and `Max` definitionally so there are no typeclass diamonds. -/
instance instCompleteLattice (j : Nucleus Q) : CompleteLattice (NucleusImage j) where
  sup := (· ⊔ ·)
  le_sup_left a b := (le_sup_left : (a : Q) ≤ (a : Q) ⊔ b).trans (j.le_apply _)
  le_sup_right a b := (le_sup_right : (b : Q) ≤ (a : Q) ⊔ b).trans (j.le_apply _)
  sup_le a b c hac hbc := by
    change j (a.val ⊔ b.val) ≤ c.val
    rw [← c.prop]
    exact j.monotone (sup_le hac hbc)
  inf := (· ⊓ ·)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⊤
  le_top _ := le_top
  bot := ⊥
  bot_le a := by
    change j ⊥ ≤ a.val
    rw [← a.prop]
    exact j.monotone bot_le
  sSup := sSup
  isLUB_sSup S :=
    ⟨fun a ha ↦ (le_sSup (Set.mem_image_of_mem NucleusImage.val ha)).trans (j.le_apply _),
      fun a ha ↦ by
        change j (sSup (NucleusImage.val '' S)) ≤ a.val
        rw [← a.prop]
        exact j.monotone (sSup_le <| by rintro _ ⟨b, hb, rfl⟩; exact ha hb)⟩
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun a ha ↦ sInf_le (Set.mem_image_of_mem NucleusImage.val ha),
      fun a ha ↦ le_sInf <| by rintro _ ⟨b, hb, rfl⟩; exact ha hb⟩

/-- Coercion of `sInf S` in `NucleusImage j` equals `sInf ((↑) '' S)` in `Q`. -/
@[simp, norm_cast]
theorem val_sInf (j : Nucleus Q) (S : Set (NucleusImage j)) :
    ((sInf S : NucleusImage j) : Q) = sInf (((↑) : NucleusImage j → Q) '' S) := rfl

/-- Coercion of `⨅ i, f i` in `NucleusImage j` equals `⨅ i, (f i : Q)` in `Q`. -/
@[simp, norm_cast]
theorem val_iInf {ι : Sort*} (j : Nucleus Q) (f : ι → NucleusImage j) :
    ((⨅ i, f i : NucleusImage j) : Q) = ⨅ i, (f i : Q) := by
  rw [iInf, val_sInf, sInf_image, iInf_range]

/-- Coercion of `a ⊓ b` in `NucleusImage j` equals `(a : Q) ⊓ b` in `Q`. -/
@[simp, norm_cast]
theorem val_inf (j : Nucleus Q) (a b : NucleusImage j) :
    ((a ⊓ b : NucleusImage j) : Q) = (a : Q) ⊓ b := rfl

/-- Coercion of `⊤ : NucleusImage j` equals `⊤ : Q`. -/
@[simp, norm_cast]
theorem val_top (j : Nucleus Q) : ((⊤ : NucleusImage j) : Q) = ⊤ := rfl

/-- Coercion of `sSup S` in `NucleusImage j` equals `j (sSup ((↑) '' S))` in `Q`. -/
@[simp]
theorem val_sSup (j : Nucleus Q) (S : Set (NucleusImage j)) :
    ((sSup S : NucleusImage j) : Q) = j (sSup (((↑) : NucleusImage j → Q) '' S)) := rfl

/-- Coercion of `⨆ i, f i` in `NucleusImage j` equals `j (⨆ i, (f i : Q))` in `Q`. -/
@[simp]
theorem val_iSup {ι : Sort*} (j : Nucleus Q) (f : ι → NucleusImage j) :
    ((⨆ i, f i : NucleusImage j) : Q) = j (⨆ i, (f i : Q)) := by
  rw [iSup, val_sSup, sSup_image, iSup_range]

/-- Coercion of `a ⊔ b` in `NucleusImage j` equals `j ((a : Q) ⊔ b)` in `Q`. -/
@[simp]
theorem val_sup (j : Nucleus Q) (a b : NucleusImage j) :
    ((a ⊔ b : NucleusImage j) : Q) = j ((a : Q) ⊔ b) := rfl

/-- Coercion of `⊥ : NucleusImage j` equals `j ⊥` in `Q`. -/
@[simp]
theorem val_bot (j : Nucleus Q) : ((⊥ : NucleusImage j) : Q) = j ⊥ := rfl

end CompleteLattice

section Semigroup

variable {Q : Type*} [PartialOrder Q] [Semigroup Q] [MulLeftMono Q] [MulRightMono Q]

/-- Semigroup structure on `NucleusImage j` when multiplication on `Q` is monotone. -/
instance instSemigroup (j : Nucleus Q) : Semigroup (NucleusImage j) where
  mul_assoc a b c := coe_injective j <| by
    simp only [val_mul, Nucleus.map_mul_apply_left, Nucleus.map_mul_apply_right, mul_assoc]

end Semigroup

section Quantale

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- Quotient quantale theorem: `NucleusImage j` with quotient multiplication `a *_j b = j (a * b)`
is a quantale. -/
instance instIsQuantale (j : Nucleus Q) : IsQuantale (NucleusImage j) where
  mul_sSup_distrib a S := coe_injective j <| by
    rw [val_mul, val_sSup, Nucleus.map_mul_apply_right, mul_sSup_distrib, iSup_image]
    simp only [val_iSup, val_mul, Nucleus.map_iSup_apply]
  sSup_mul_distrib S a := coe_injective j <| by
    rw [val_mul, val_sSup, Nucleus.map_mul_apply_left, sSup_mul_distrib, iSup_image]
    simp only [val_iSup, val_mul, Nucleus.map_iSup_apply]

end Quantale

end NucleusImage

namespace Nucleus

section QuantaleHom

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- The canonical quotient quantale homomorphism `Q → NucleusImage j`, sending `q ↦ ⟨j q, ...⟩`. -/
def toQuantaleHom (j : Nucleus Q) : Hom Q (NucleusImage j) where
  toFun q := ⟨j q, j.idempotent q⟩
  map_sSup' S := NucleusImage.coe_injective j <| by
    change j (sSup S) = ((sSup ((fun q ↦ (⟨j q, j.idempotent q⟩ : NucleusImage j)) '' S) :
      NucleusImage j) : Q)
    rw [NucleusImage.val_sSup, ← Set.image_comp]
    change j (sSup S) = j (sSup (j '' S))
    rw [sSup_image, j.map_iSup₂_apply, ← sSup_eq_iSup]
  map_mul' a b := NucleusImage.coe_injective j (j.map_mul_apply_eq a b).symm

/-- Definitional formula for `Quantale.Nucleus.toQuantaleHom`. -/
theorem toQuantaleHom_def (j : Nucleus Q) :
    ⇑j.toQuantaleHom = fun q ↦ ⟨j q, j.idempotent q⟩ := rfl

/-- Evaluation formula for `Quantale.Nucleus.toQuantaleHom`. -/
@[simp, grind =]
theorem toQuantaleHom_apply (j : Nucleus Q) (q : Q) :
    j.toQuantaleHom q = ⟨j q, j.idempotent q⟩ := rfl

/-- Coercion of `j.toQuantaleHom q` to `Q` equals `j q`. -/
theorem coe_toQuantaleHom_apply (j : Nucleus Q) (q : Q) :
    (j.toQuantaleHom q : Q) = j q := rfl

/-- The canonical quotient homomorphism `j.toQuantaleHom : Quantale.Hom Q (NucleusImage j)` is
surjective. -/
theorem toQuantaleHom_surjective (j : Nucleus Q) : Function.Surjective j.toQuantaleHom :=
  fun x ↦ ⟨x.val, NucleusImage.ext x.prop⟩

end QuantaleHom

end Nucleus

/-! ### Quotient subsets of quantales (`Quantale.IsQuotient`) -/

section IsQuotient

section Preorder

variable {Q : Type*} [Preorder Q] [Mul Q]

/-- A subset `T : Set Q` is a **quantale quotient** if it is the fixed-point set `{x : Q | j x = x}`
of some nucleus `j : Quantale.Nucleus Q`. -/
def IsQuotient (T : Set Q) : Prop := ∃ j : Nucleus Q, T = {x : Q | j x = x}

/-- Definitional formula for `Quantale.IsQuotient`. -/
theorem isQuotient_def (T : Set Q) :
    IsQuotient T = (∃ j : Nucleus Q, T = {x : Q | j x = x}) := rfl

/-- Characterization of `Quantale.IsQuotient`. -/
@[simp, grind =]
theorem isQuotient_iff {T : Set Q} :
    IsQuotient T ↔ ∃ j : Nucleus Q, T = {x : Q | j x = x} := Iff.rfl

/-- The fixed-point set `{x : Q | j x = x}` of a nucleus `j` equals its range `Set.range j`. -/
theorem range_eq_isQuotient (j : Nucleus Q) : {x : Q | j x = x} = Set.range j := by
  ext x
  exact ⟨fun hx ↦ ⟨x, hx⟩, by rintro ⟨y, rfl⟩; exact j.idempotent y⟩

/-- The range of any quantale nucleus satisfies `Quantale.IsQuotient`. -/
theorem isQuotient_range (j : Nucleus Q) : IsQuotient (Set.range j) :=
  ⟨j, (range_eq_isQuotient j).symm⟩

/-- The full subset `Set.univ` is a quantale quotient (realized by `Nucleus.id Q`). -/
theorem isQuotient_univ : IsQuotient (Set.univ : Set Q) :=
  ⟨Nucleus.id Q, Set.ext fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩⟩

end Preorder

section CompleteLattice

variable {Q : Type*} [CompleteLattice Q] [Mul Q]

/-- Every quantale quotient is closed under arbitrary infima `sInf`. -/
theorem IsQuotient.sInf_mem {T : Set Q} (hT : IsQuotient T) {S : Set Q} (hS : S ⊆ T) :
    sInf S ∈ T := by
  obtain ⟨j, rfl⟩ := hT
  exact j.sInf_fixed fun x hx ↦ hS hx

/-- Every quantale quotient contains `⊤`. -/
theorem IsQuotient.top_mem {T : Set Q} (hT : IsQuotient T) : (⊤ : Q) ∈ T := by
  obtain ⟨j, rfl⟩ := hT
  exact j.map_top

end CompleteLattice

section Residuation

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- Every quantale quotient is closed under right residuation `a ⇨ᵣ t` for `a : Q` and `t ∈ T`. -/
theorem IsQuotient.rightMulResiduation_mem {T : Set Q} (hT : IsQuotient T) (a : Q) {t : Q}
    (ht : t ∈ T) : a ⇨ᵣ t ∈ T := by
  obtain ⟨j, rfl⟩ := hT
  refine le_antisymm ?_ (j.le_apply (a ⇨ᵣ t))
  rw [rightMulResiduation_le_iff_mul_le]
  calc a * j (a ⇨ᵣ t)
    _ ≤ j a * j (a ⇨ᵣ t) := mul_le_mul_left (j.le_apply a) _
    _ ≤ j (a * (a ⇨ᵣ t)) := j.mul_le a (a ⇨ᵣ t)
    _ ≤ j t := j.monotone (rightMulResiduation_le_iff_mul_le.mp le_rfl)
    _ = t := ht

/-- Every quantale quotient is closed under left residuation `a ⇨ₗ t` for `a : Q` and `t ∈ T`. -/
theorem IsQuotient.leftMulResiduation_mem {T : Set Q} (hT : IsQuotient T) (a : Q) {t : Q}
    (ht : t ∈ T) : a ⇨ₗ t ∈ T := by
  obtain ⟨j, rfl⟩ := hT
  refine le_antisymm ?_ (j.le_apply (a ⇨ₗ t))
  rw [leftMulResiduation_le_iff_mul_le]
  calc j (a ⇨ₗ t) * a
    _ ≤ j (a ⇨ₗ t) * j a := mul_le_mul_right (j.le_apply a) _
    _ ≤ j ((a ⇨ₗ t) * a) := j.mul_le (a ⇨ₗ t) a
    _ ≤ j t := j.monotone (leftMulResiduation_le_iff_mul_le.mp le_rfl)
    _ = t := ht

end Residuation

end IsQuotient

/-! ### Surjective homomorphism to nucleus representation theorem -/

namespace Nucleus

section Representation

variable {Q R : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice R] [Mul R]

/-- For any surjective quantale homomorphism `k : Quantale.Hom Q R`, the counit satisfies
`k (k.tosSupHom.rightAdjoint r) = r` for every `r : R`. -/
theorem apply_rightAdjoint_eq_of_surjective (k : Hom Q R)
    (hk : Function.Surjective k) (r : R) :
    k (k.tosSupHom.rightAdjoint r) = r := by
  obtain ⟨q, rfl⟩ := hk r
  exact le_antisymm (k.tosSupHom.apply_rightAdjoint_le (k q))
    (OrderHomClass.mono k.tosSupHom (k.tosSupHom.le_rightAdjoint_apply q))

/-- The quantale nucleus on `Q` induced by a surjective quantale homomorphism
`k : Quantale.Hom Q R`, defined by `q ↦ k.tosSupHom.rightAdjoint (k q)`. -/
def ofSurjectiveHom (k : Hom Q R) (hk : Function.Surjective k) : Nucleus Q where
  toFun q := k.tosSupHom.rightAdjoint (k q)
  le_apply' q := k.tosSupHom.le_rightAdjoint_apply q
  monotone' _ _ h := k.tosSupHom.gc.monotone_u (OrderHomClass.mono k.tosSupHom h)
  idempotent' q := by
    rw [apply_rightAdjoint_eq_of_surjective k hk (k q)]
  mul_le' a b := by
    rw [← Hom.coe_tosSupHom k, ← k.tosSupHom.gc, Hom.coe_tosSupHom]
    have hEq :
        k (k.tosSupHom.rightAdjoint (k a) * k.tosSupHom.rightAdjoint (k b)) = k (a * b) := by
      rw [map_mul k, apply_rightAdjoint_eq_of_surjective k hk (k a),
        apply_rightAdjoint_eq_of_surjective k hk (k b), ← map_mul k]
    exact hEq.le

/-- Definitional formula for `Quantale.Nucleus.ofSurjectiveHom`. -/
theorem ofSurjectiveHom_def (k : Hom Q R) (hk : Function.Surjective k) :
    ⇑(ofSurjectiveHom k hk) = fun q ↦ k.tosSupHom.rightAdjoint (k q) := rfl

/-- Evaluation formula for `Quantale.Nucleus.ofSurjectiveHom`. -/
@[simp, grind =]
theorem ofSurjectiveHom_apply (k : Hom Q R) (hk : Function.Surjective k) (q : Q) :
    ofSurjectiveHom k hk q = k.tosSupHom.rightAdjoint (k q) := rfl

/-- Every value `k.tosSupHom.rightAdjoint r` is fixed by `Nucleus.ofSurjectiveHom k hk`. -/
theorem ofSurjectiveHom_rightAdjoint (k : Hom Q R) (hk : Function.Surjective k)
    (r : R) :
    ofSurjectiveHom k hk (k.tosSupHom.rightAdjoint r) = k.tosSupHom.rightAdjoint r := by
  rw [ofSurjectiveHom_apply, apply_rightAdjoint_eq_of_surjective k hk r]

/-- **Surjective Homomorphism to Nucleus Representation Theorem**: every surjective quantale
homomorphism `k : Quantale.Hom Q R` induces a quantale isomorphism between `R` and the quotient
quantale `NucleusImage (Nucleus.ofSurjectiveHom k hk)`, sending
`r ↦ ⟨k.tosSupHom.rightAdjoint r, _⟩` with inverse `x ↦ k (x : Q)`. -/
def quotientIsoOfSurjectiveHom (k : Hom Q R) (hk : Function.Surjective k) :
    Iso R (NucleusImage (ofSurjectiveHom k hk)) where
  toFun r := ⟨k.tosSupHom.rightAdjoint r, ofSurjectiveHom_rightAdjoint k hk r⟩
  invFun x := k (x : Q)
  left_inv r := apply_rightAdjoint_eq_of_surjective k hk r
  right_inv x := NucleusImage.ext ((ofSurjectiveHom_apply k hk (x : Q)).symm.trans x.prop)
  map_rel_iff' {r₁ r₂} :=
    ⟨fun h ↦ by
      have hle : k (k.tosSupHom.rightAdjoint r₁) ≤ k (k.tosSupHom.rightAdjoint r₂) :=
        OrderHomClass.mono k.tosSupHom h
      rwa [apply_rightAdjoint_eq_of_surjective k hk r₁,
        apply_rightAdjoint_eq_of_surjective k hk r₂] at hle,
      fun h ↦ k.tosSupHom.gc.monotone_u h⟩
  map_mul' r₁ r₂ := NucleusImage.coe_injective _ <| by
    change k.tosSupHom.rightAdjoint (r₁ * r₂) =
      ofSurjectiveHom k hk (k.tosSupHom.rightAdjoint r₁ * k.tosSupHom.rightAdjoint r₂)
    rw [ofSurjectiveHom_apply, map_mul k,
      apply_rightAdjoint_eq_of_surjective k hk r₁,
      apply_rightAdjoint_eq_of_surjective k hk r₂]

/-- Definitional formula for `Quantale.Nucleus.quotientIsoOfSurjectiveHom`. -/
theorem quotientIsoOfSurjectiveHom_def (k : Hom Q R) (hk : Function.Surjective k) :
    ⇑(quotientIsoOfSurjectiveHom k hk) =
      fun r ↦ ⟨k.tosSupHom.rightAdjoint r, ofSurjectiveHom_rightAdjoint k hk r⟩ := rfl

/-- Evaluation formula for `Quantale.Nucleus.quotientIsoOfSurjectiveHom`. -/
@[simp, grind =]
theorem quotientIsoOfSurjectiveHom_apply (k : Hom Q R) (hk : Function.Surjective k)
    (r : R) :
    quotientIsoOfSurjectiveHom k hk r =
      ⟨k.tosSupHom.rightAdjoint r, ofSurjectiveHom_rightAdjoint k hk r⟩ := rfl

/-- Evaluation formula for `(Quantale.Nucleus.quotientIsoOfSurjectiveHom k hk).symm`. -/
@[simp, grind =]
theorem quotientIsoOfSurjectiveHom_symm_apply (k : Hom Q R) (hk : Function.Surjective k)
    (x : NucleusImage (ofSurjectiveHom k hk)) :
    (quotientIsoOfSurjectiveHom k hk).symm x = k (x : Q) := rfl

end Representation

section RepresentationFactor

variable {Q R : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice R] [Mul R]

/-- Factoring `k : Quantale.Hom Q R` through `quotientIsoOfSurjectiveHom k hk` recovers the
canonical quotient homomorphism `(ofSurjectiveHom k hk).toQuantaleHom`. -/
theorem quotientIsoOfSurjectiveHom_comp_eq (k : Hom Q R) (hk : Function.Surjective k) :
    (quotientIsoOfSurjectiveHom k hk).toQuantaleHom.comp k =
      (ofSurjectiveHom k hk).toQuantaleHom := by
  ext q
  simp

/-- Composing `(quotientIsoOfSurjectiveHom k hk).symm` with `(ofSurjectiveHom k hk).toQuantaleHom`
recovers `k`. -/
theorem quotientIsoOfSurjectiveHom_symm_comp_eq (k : Hom Q R)
    (hk : Function.Surjective k) :
    (quotientIsoOfSurjectiveHom k hk).symm.toQuantaleHom.comp
        (ofSurjectiveHom k hk).toQuantaleHom = k := by
  ext q
  change k (ofSurjectiveHom k hk q) = k q
  rw [ofSurjectiveHom_apply, apply_rightAdjoint_eq_of_surjective k hk (k q)]

end RepresentationFactor

section RoundTrip

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- Round-trip identity: the nucleus induced by `j.toQuantaleHom` recovers `j`. -/
@[simp]
theorem ofSurjectiveHom_toQuantaleHom (j : Nucleus Q) :
    ofSurjectiveHom j.toQuantaleHom j.toQuantaleHom_surjective = j := by
  ext q
  rw [ofSurjectiveHom_apply, sSupHom.rightAdjoint_apply]
  refine le_antisymm (sSup_le fun x hx ↦ ?_) (le_sSup ?_)
  · have hx' : j.toQuantaleHom x ≤ j.toQuantaleHom q := hx
    rw [← NucleusImage.coe_le_coe] at hx'
    exact (j.le_apply x).trans hx'
  · change j.toQuantaleHom (j q) ≤ j.toQuantaleHom q
    rw [← NucleusImage.coe_le_coe]
    change j (j q) ≤ j q
    exact (j.idempotent q).le

end RoundTrip

end Nucleus

/-! ### Concrete positive and negative witnesses -/

section ConcreteWitnesses

@[ext]
private structure ThreeChain where
  val : Fin 3

private def threeChainEquiv : ThreeChain ≃ Fin 3 where
  toFun := ThreeChain.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instCompleteDistribLattice_ThreeChain :
    CompleteDistribLattice ThreeChain :=
  threeChainEquiv.completeDistribLattice

private noncomputable instance instMul_ThreeChain : Mul ThreeChain := ⟨(· ⊓ ·)⟩

private noncomputable instance instSemigroup_ThreeChain : Semigroup ThreeChain where
  mul_assoc := inf_assoc

private instance instIsQuantale_ThreeChain : IsQuantale ThreeChain where
  mul_sSup_distrib _ _ := inf_sSup_eq
  sSup_mul_distrib _ _ := sSup_inf_eq

private noncomputable def threeChainOrderIso : ThreeChain ≃o Fin 3 where
  toEquiv := threeChainEquiv
  map_rel_iff' := Iff.rfl

private lemma threeChain_le_iff {a b : ThreeChain} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

private lemma threeChain_mul_val (a b : ThreeChain) :
    (a * b).val = a.val ⊓ b.val :=
  map_inf (α := ThreeChain) (β := Fin 3) threeChainOrderIso a b

private def threeChainCollapseFun (x : ThreeChain) : ThreeChain :=
  if x.val = 1 then ⟨2⟩ else x

private lemma fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private lemma threeChainCollapseFun_mono : Monotone threeChainCollapseFun := by
  intro a b hab
  rw [threeChain_le_iff] at hab ⊢
  rcases a with ⟨va⟩
  rcases b with ⟨vb⟩
  induction va using fin3_cases <;> induction vb using fin3_cases <;>
    simp_all [threeChainCollapseFun]

private noncomputable def threeChainCollapseNucleus : Nucleus ThreeChain where
  toFun := threeChainCollapseFun
  le_apply' a := by
    rw [threeChain_le_iff]
    rcases a with ⟨va⟩
    induction va using fin3_cases <;> simp [threeChainCollapseFun]
  monotone' := threeChainCollapseFun_mono
  idempotent' a := by
    rcases a with ⟨va⟩
    induction va using fin3_cases <;> simp [threeChainCollapseFun]
  mul_le' a b := by
    rw [threeChain_le_iff, threeChain_mul_val]
    have hmul : a * b = ⟨a.val ⊓ b.val⟩ := ThreeChain.ext (threeChain_mul_val a b)
    rw [hmul]
    rcases a with ⟨va⟩
    rcases b with ⟨vb⟩
    induction va using fin3_cases <;> induction vb using fin3_cases <;>
      simp [threeChainCollapseFun]

/-- Positive non-vacuity witness: there exists a 3-element quantale `Q` and a nontrivial nucleus
`j : Nucleus Q` such that `NucleusImage j` is nontrivial and strictly smaller than `Q`. -/
theorem exists_nontrivial_quotient_nucleus :
    ∃ (Q : Type) (_ : Semigroup Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (j : Nucleus Q),
      Nontrivial (NucleusImage j) ∧ (∃ q : Q, j q ≠ q) ∧
        Set.range ((↑) : NucleusImage j → Q) ⊂ Set.univ := by
  refine ⟨ThreeChain, inferInstance, inferInstance, inferInstance, threeChainCollapseNucleus,
    ?_, ?_, ?_⟩
  · refine ⟨⟨⟨⟨0⟩, rfl⟩, ⟨⟨2⟩, rfl⟩, fun h ↦ ?_⟩⟩
    exact absurd (congrArg (fun x : NucleusImage threeChainCollapseNucleus ↦ x.val.val) h)
      (by decide)
  · refine ⟨⟨1⟩, fun h ↦ ?_⟩
    exact absurd (congrArg ThreeChain.val h) (by decide)
  · rw [Set.ssubset_univ_iff]
    intro huniv
    have hmem : (⟨1⟩ : ThreeChain) ∈ Set.range ((↑) : NucleusImage threeChainCollapseNucleus →
        ThreeChain) := huniv ▸ trivial
    obtain ⟨⟨⟨vy⟩, hprop⟩, hy⟩ := hmem
    have h1 : vy = 1 := congrArg ThreeChain.val hy
    subst h1
    exact absurd (congrArg ThreeChain.val hprop) (by decide)

@[ext]
private structure BoolPair where
  fst : Bool
  snd : Bool

private def boolPairEquiv : BoolPair ≃ Bool × Bool where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instCompleteDistribLattice_BoolPair :
    CompleteDistribLattice BoolPair :=
  boolPairEquiv.completeDistribLattice

private noncomputable instance instMul_BoolPair : Mul BoolPair := ⟨(· ⊓ ·)⟩

private noncomputable instance instSemigroup_BoolPair : Semigroup BoolPair where
  mul_assoc := inf_assoc

private instance instIsQuantale_BoolPair : IsQuantale BoolPair where
  mul_sSup_distrib _ _ := inf_sSup_eq
  sSup_mul_distrib _ _ := sSup_inf_eq

private noncomputable def boolPairOrderIso : BoolPair ≃o Bool × Bool where
  toEquiv := boolPairEquiv
  map_rel_iff' := Iff.rfl

private lemma boolPair_le_iff {a b : BoolPair} :
    a ≤ b ↔ (a.fst ≤ b.fst ∧ a.snd ≤ b.snd) := Iff.rfl

private lemma boolPair_mul_eq (a b : BoolPair) :
    a * b = ⟨a.fst && b.fst, a.snd && b.snd⟩ := by
  have h := map_inf (α := BoolPair) (β := Bool × Bool) boolPairOrderIso a b
  exact boolPairEquiv.injective (h.trans rfl)

private def boolPairClosureFun (x : BoolPair) : BoolPair :=
  if !x.fst && x.snd then ⟨true, true⟩ else x

private lemma boolPairClosureFun_mono : Monotone boolPairClosureFun := by
  intro a b hab
  rw [boolPair_le_iff] at hab ⊢
  rcases a with ⟨fa, sa⟩
  rcases b with ⟨fb, sb⟩
  cases fa <;> cases sa <;> cases fb <;> cases sb <;>
    simp_all [boolPairClosureFun]

private noncomputable def boolPairNonNucleusClosure : ClosureOperator BoolPair where
  toFun := boolPairClosureFun
  monotone' := boolPairClosureFun_mono
  le_closure' a := by
    rw [boolPair_le_iff]
    rcases a with ⟨fa, sa⟩
    cases fa <;> cases sa <;> simp [boolPairClosureFun]
  idempotent' a := by
    rcases a with ⟨fa, sa⟩
    cases fa <;> cases sa <;> simp [boolPairClosureFun]

private lemma boolPairNonNucleusClosure_not_mul_le :
    ¬ boolPairNonNucleusClosure ⟨false, true⟩ * boolPairNonNucleusClosure ⟨true, false⟩ ≤
      boolPairNonNucleusClosure ((⟨false, true⟩ : BoolPair) * ⟨true, false⟩) := by
  intro hle
  have hc1 : boolPairNonNucleusClosure ⟨false, true⟩ = ⟨true, true⟩ := rfl
  have hc2 : boolPairNonNucleusClosure ⟨true, false⟩ = ⟨true, false⟩ := rfl
  have hmul : (⟨false, true⟩ : BoolPair) * ⟨true, false⟩ = ⟨false, false⟩ :=
    boolPair_mul_eq ⟨false, true⟩ ⟨true, false⟩
  have hc3 : boolPairNonNucleusClosure ⟨false, false⟩ = ⟨false, false⟩ := rfl
  rw [hc1, hc2, hmul, hc3, boolPair_mul_eq, boolPair_le_iff] at hle
  exact absurd hle.1 (by decide)

/-- Negative witness: there exists a quantale `Q` and a `ClosureOperator Q` that fails the
multiplicative inequality `c a * c b ≤ c (a * b)`, hence does not satisfy `Quantale.IsNucleus`. -/
theorem exists_closureOperator_not_isNucleus :
    ∃ (Q : Type) (_ : Semigroup Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (c : ClosureOperator Q),
      (∃ a b : Q, ¬ c a * c b ≤ c (a * b)) ∧ ¬ IsNucleus c :=
  ⟨BoolPair, inferInstance, inferInstance, inferInstance, boolPairNonNucleusClosure,
    ⟨⟨false, true⟩, ⟨true, false⟩, boolPairNonNucleusClosure_not_mul_le⟩,
    fun hnuc ↦ boolPairNonNucleusClosure_not_mul_le (hnuc.mul_le ⟨false, true⟩ ⟨true, false⟩)⟩

end ConcreteWitnesses

end Quantale
