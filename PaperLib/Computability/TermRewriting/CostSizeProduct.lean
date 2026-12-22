module

public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Basic

/-!
# Extended Well-Founded Sets, Monotonic Function Spaces, and Cost-Size Products

This module develops the order-theoretic semantic domains underlying cost-size tuple
interpretations of term rewriting systems under standard Lean axioms: nonempty quasi-ordered
sets (with optional minimum elements), extended well-founded sets pairing a terminating strict
order `>` with a compatible quasi-order `≥`, spaces of weakly monotonic functions ordered
pointwise, strongly monotonic maps, and Cartesian cost-size products.

Unlike standard posets where `<` is determined by `x ≤ y ∧ ¬ y ≤ x`, an extended well-founded
set carries independent strict (`gt`) and weak (`ge`) relations linked by `gt x y → ge x y` and
`gt x y → ge y z → gt x z`. In a cost-size product `C × S`, strict decrease `(x, y) ≻ (x', y')`
requires strict decrease `x > x'` in the cost component together with weak decrease `y ⊒ y'` in
the size component, while weak decrease `(x, y) ≽ (x', y')` requires `x ≥ x'` and `y ⊒ y'`.

## Main definitions

* `PaperLib.TermRewriting.QuasiOrderedSet` and
  `PaperLib.TermRewriting.QuasiOrderedSetWithMin`: nonempty reflexive-transitive ordered sets,
  optionally equipped with a minimum element `bot`.
* `PaperLib.TermRewriting.ExtendedWellFoundedSet`: nonempty set equipped with a quasi-order `ge`
  and a compatible transitive terminating order `gt`.
* `PaperLib.TermRewriting.WeaklyMonotonicFun`: bundled weakly monotonic maps `A ⇒ B` equipped
  with `DFunLike` coercion and pointwise `QuasiOrderedSet` structure.
* `PaperLib.TermRewriting.IsStronglyMonotonic` and
  `PaperLib.TermRewriting.IsStronglyMonotonic₂`: strong monotonicity in one and two arguments.
* `PaperLib.TermRewriting.CostSizeProduct`: Cartesian cost-size tuple product `C × S` with
  named `cost` and `size` fields and induced relations `gt` (`≻`) and `ge` (`≽`).

## Main results

* `PaperLib.TermRewriting.ExtendedWellFoundedSet.gt_irrefl` and
  `PaperLib.TermRewriting.ExtendedWellFoundedSet.gt_asymm`: irreflexivity and asymmetry of `gt`.
* `PaperLib.TermRewriting.WeaklyMonotonicFun.pointwiseQuasiOrderedSet` and
  `PaperLib.TermRewriting.WeaklyMonotonicFun.pointwiseQuasiOrderedSetWithMin`: weakly monotonic
  function spaces form quasi-ordered sets (inheriting a minimum from their codomain).
* `PaperLib.TermRewriting.CostSizeProduct.extendedWellFoundedSet` and
  `PaperLib.TermRewriting.CostSizeProduct.gt_of_ge_of_gt`: the Cartesian product of an extended
  well-founded cost set and a quasi-ordered size set is an extended well-founded set.

## References

* C. Kop and D. Vale, "Tuple Interpretations for Higher-Order Complexity", in *6th International
  Conference on Formal Structures for Computation and Deduction (FSCD 2021)*, LIPIcs 195,
  pp. 31:1–31:22, 2021, doi:10.4230/LIPIcs.FSCD.2021.31.
* A. Yamada, "Tuple Interpretations for Termination of Term Rewriting", *Journal of Automated
  Reasoning* 66, pp. 667–688, 2022, doi:10.1007/s10817-022-09640-4.
* P. Baillot and U. Dal Lago, "Higher-order interpretations and program complexity",
  *Information and Computation* 248, pp. 56–81, 2016, doi:10.1016/j.ic.2015.12.008.

## Tags

term rewriting, tuple interpretation, well-founded order, quasi-order, cost-size product
-/

public section

namespace PaperLib

namespace TermRewriting

universe u v w

/-- A nonempty set `α` equipped with a reflexive and transitive quasi-order `geRel` (`⊒`). -/
structure QuasiOrderedSet (α : Type u) : Type u where
  /-- The underlying quasi-order relation `{(x, y) | x ⊒ y}`. -/
  geRel : Set (α × α)
  /-- Nonemptiness of the underlying carrier `α`. -/
  nonempty : Nonempty α
  /-- Reflexivity of `geRel`. -/
  ge_refl' : ∀ x : α, (x, x) ∈ geRel
  /-- Transitivity of `geRel`. -/
  ge_trans' : ∀ {x y z : α}, (x, y) ∈ geRel → (y, z) ∈ geRel → (x, z) ∈ geRel

namespace QuasiOrderedSet

/-- Quasi-order comparison `A.ge x y` (`x ⊒ y`), meaning `(x, y) ∈ A.geRel`. -/
@[expose]
def ge {α : Type u} (A : QuasiOrderedSet α) (x y : α) : Prop :=
  (x, y) ∈ A.geRel

@[simp]
theorem ge_mk {α : Type u} (geRel : Set (α × α)) (nonempty : Nonempty α)
    (ge_refl' : ∀ x : α, (x, x) ∈ geRel)
    (ge_trans' : ∀ {x y z : α}, (x, y) ∈ geRel → (y, z) ∈ geRel → (x, z) ∈ geRel)
    (x y : α) :
    (QuasiOrderedSet.mk geRel nonempty ge_refl' ge_trans').ge x y ↔ (x, y) ∈ geRel :=
  Iff.rfl

/-- Reflexivity of `A.ge`. -/
theorem ge_refl {α : Type u} (A : QuasiOrderedSet α) (x : α) : A.ge x x :=
  A.ge_refl' x

/-- Transitivity of `A.ge`. -/
theorem ge_trans {α : Type u} (A : QuasiOrderedSet α) {x y z : α}
    (h₁ : A.ge x y) (h₂ : A.ge y z) : A.ge x z :=
  A.ge_trans' h₁ h₂

end QuasiOrderedSet

/-- A quasi-ordered set `(α, ⊒)` equipped with a minimum element `bot` satisfying `x ⊒ bot`
for all `x : α`. -/
structure QuasiOrderedSetWithMin (α : Type u) : Type u extends QuasiOrderedSet α where
  /-- Distinguished minimum element of `α`. -/
  bot : α
  /-- Every element of `α` dominates `bot` under `ge`. -/
  ge_bot : ∀ x : α, toQuasiOrderedSet.ge x bot

/-- Every `QuasiOrderedSetWithMin` can be constructed directly from `ge`, `bot`, reflexivity,
transitivity, and `ge_bot`. -/
@[expose]
def QuasiOrderedSetWithMin.mkOfBot {α : Type u} (ge : α → α → Prop) (bot : α)
    (hrefl : ∀ x, ge x x) (htrans : ∀ {x y z}, ge x y → ge y z → ge x z)
    (hbot : ∀ x, ge x bot) :
    QuasiOrderedSetWithMin α where
  geRel := { p | ge p.1 p.2 }
  nonempty := ⟨bot⟩
  ge_refl' := hrefl
  ge_trans' := htrans
  bot := bot
  ge_bot := hbot

@[simp]
theorem QuasiOrderedSetWithMin.mkOfBot_ge {α : Type u} (ge : α → α → Prop) (bot : α)
    (hrefl : ∀ x, ge x x) (htrans : ∀ {x y z}, ge x y → ge y z → ge x z)
    (hbot : ∀ x, ge x bot) (x y : α) :
    (QuasiOrderedSetWithMin.mkOfBot ge bot hrefl htrans hbot).ge x y ↔ ge x y :=
  Iff.rfl

@[simp]
theorem QuasiOrderedSetWithMin.mkOfBot_bot {α : Type u} (ge : α → α → Prop) (bot : α)
    (hrefl : ∀ x, ge x x) (htrans : ∀ {x y z}, ge x y → ge y z → ge x z)
    (hbot : ∀ x, ge x bot) :
    (QuasiOrderedSetWithMin.mkOfBot ge bot hrefl htrans hbot).bot = bot :=
  rfl

/-- The one-element type `PUnit` equipped with the trivial quasi-order and minimum `PUnit.unit`. -/
@[expose]
def unitQuasiOrderedSetWithMin : QuasiOrderedSetWithMin PUnit :=
  QuasiOrderedSetWithMin.mkOfBot (fun _ _ ↦ True) PUnit.unit (fun _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ ↦ trivial)

/-- An extended well-founded set `(α, >, ≥)`: a nonempty set `α` equipped with a quasi-order
`ge` and a transitive terminating order `gt` (`WellFounded (flip gt)`) compatible with `ge`
via `gt x y → ge x y` and `gt x y → ge y z → gt x z`. -/
structure ExtendedWellFoundedSet (α : Type u) : Type u extends QuasiOrderedSet α where
  /-- The underlying strict well-founded order relation `{(x, y) | x > y}`. -/
  gtRel : Set (α × α)
  /-- Transitivity of `gtRel`. -/
  gt_trans' : ∀ {x y z : α}, (x, y) ∈ gtRel → (y, z) ∈ gtRel → (x, z) ∈ gtRel
  /-- Well-foundedness of `gtRel` (absence of infinite descending chains `x₀ > x₁ > x₂ > ⋯`). -/
  gt_terminating' : WellFounded (fun y x ↦ (x, y) ∈ gtRel)
  /-- Compatibility (inclusion): `x > y` implies `x ≥ y`. -/
  ge_of_gt' : ∀ {x y : α}, (x, y) ∈ gtRel → (x, y) ∈ geRel
  /-- Right compatibility: `x > y` and `y ≥ z` imply `x > z`. -/
  gt_of_gt_of_ge' : ∀ {x y z : α}, (x, y) ∈ gtRel → (y, z) ∈ geRel → (x, z) ∈ gtRel

namespace ExtendedWellFoundedSet

variable {α : Type u} (A : ExtendedWellFoundedSet α)

/-- Strict order comparison `A.gt x y` (`x > y`), meaning `(x, y) ∈ A.gtRel`. -/
@[expose]
def gt (x y : α) : Prop :=
  (x, y) ∈ A.gtRel

@[simp]
theorem gt_mk (q : QuasiOrderedSet α) (gtRel : Set (α × α))
    (gt_trans' : ∀ {x y z : α}, (x, y) ∈ gtRel → (y, z) ∈ gtRel → (x, z) ∈ gtRel)
    (gt_terminating' : WellFounded (fun y x ↦ (x, y) ∈ gtRel))
    (ge_of_gt' : ∀ {x y : α}, (x, y) ∈ gtRel → (x, y) ∈ q.geRel)
    (gt_of_gt_of_ge' : ∀ {x y z : α}, (x, y) ∈ gtRel → (y, z) ∈ q.geRel → (x, z) ∈ gtRel)
    (x y : α) :
    (ExtendedWellFoundedSet.mk q gtRel gt_trans' gt_terminating' ge_of_gt'
      gt_of_gt_of_ge').gt x y ↔ (x, y) ∈ gtRel :=
  Iff.rfl

/-- Transitivity of `A.gt`. -/
theorem gt_trans {x y z : α} (h₁ : A.gt x y) (h₂ : A.gt y z) : A.gt x z :=
  A.gt_trans' h₁ h₂

/-- Well-foundedness (`WellFounded (flip A.gt)`) of `A.gt`. -/
theorem gt_terminating : WellFounded (fun y x ↦ A.gt x y) :=
  A.gt_terminating'

/-- Compatibility (inclusion): `A.gt x y` implies `A.ge x y`. -/
theorem ge_of_gt {x y : α} (h : A.gt x y) : A.ge x y :=
  A.ge_of_gt' h

/-- Right compatibility: `A.gt x y` and `A.ge y z` imply `A.gt x z`. -/
theorem gt_of_gt_of_ge {x y z : α} (h₁ : A.gt x y) (h₂ : A.ge y z) : A.gt x z :=
  A.gt_of_gt_of_ge' h₁ h₂

/-- Irreflexivity of `gt` in any `ExtendedWellFoundedSet`. -/
theorem gt_irrefl (x : α) : ¬ A.gt x x := by
  intro h
  have hacc : Acc (fun y x ↦ A.gt x y) x := A.gt_terminating.apply x
  induction hacc with
  | intro y _ ih => exact ih y h h

/-- Asymmetry of `gt` in any `ExtendedWellFoundedSet`. -/
theorem gt_asymm {x y : α} (hxy : A.gt x y) (hyx : A.gt y x) : False :=
  A.gt_irrefl x (A.gt_trans hxy hyx)

end ExtendedWellFoundedSet

/-- The natural numbers `(ℕ, >, ≥)` as a canonical `ExtendedWellFoundedSet`. -/
@[expose]
def natExtendedWellFoundedSet : ExtendedWellFoundedSet ℕ where
  geRel := { p | p.1 ≥ p.2 }
  nonempty := ⟨0⟩
  ge_refl' x := Nat.le_refl x
  ge_trans' {x _ z} h₁ h₂ := show z ≤ x from Nat.le_trans h₂ h₁
  gtRel := { p | p.1 > p.2 }
  gt_trans' {x _ z} h₁ h₂ := show z < x from Nat.lt_trans h₂ h₁
  gt_terminating' := Nat.lt_wfRel.wf
  ge_of_gt' {x y} h := show y ≤ x from Nat.le_of_lt h
  gt_of_gt_of_ge' {x _ z} h₁ h₂ := show z < x from Nat.lt_of_le_of_lt h₂ h₁

/-- A weakly monotonic function `f : α → β` between quasi-ordered sets `A` and `B`, satisfying
`A.ge x y → B.ge (f x) (f y)`. -/
@[ext]
structure WeaklyMonotonicFun {α : Type u} {β : Type v}
    (A : QuasiOrderedSet α) (B : QuasiOrderedSet β) : Type (max u v) where
  /-- Underlying function `α → β`. -/
  toFun : α → β
  /-- Preservation of the quasi-order `ge`. -/
  map_ge' : ∀ {x y : α}, A.ge x y → B.ge (toFun x) (toFun y)

namespace WeaklyMonotonicFun

variable {α : Type u} {β : Type v} {γ : Type w}

instance instFunLike (A : QuasiOrderedSet α) (B : QuasiOrderedSet β) :
    DFunLike (WeaklyMonotonicFun A B) α (fun _ ↦ β) where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp]
theorem coe_mk {A : QuasiOrderedSet α} {B : QuasiOrderedSet β} (f : α → β)
    (hf : ∀ {x y : α}, A.ge x y → B.ge (f x) (f y)) (x : α) :
    (⟨f, hf⟩ : WeaklyMonotonicFun A B) x = f x :=
  rfl

/-- Applying a `WeaklyMonotonicFun` preserves `ge`. -/
theorem map_ge {A : QuasiOrderedSet α} {B : QuasiOrderedSet β}
    (f : WeaklyMonotonicFun A B) {x y : α} (h : A.ge x y) :
    B.ge (f x) (f y) :=
  f.map_ge' h

/-- Constant function as a `WeaklyMonotonicFun`. -/
@[expose, simps]
def const (A : QuasiOrderedSet α) {B : QuasiOrderedSet β} (b : β) :
    WeaklyMonotonicFun A B where
  toFun _ := b
  map_ge' _ := B.ge_refl b

/-- Identity map as a `WeaklyMonotonicFun`. -/
@[expose, simps]
def id (A : QuasiOrderedSet α) : WeaklyMonotonicFun A A where
  toFun x := x
  map_ge' h := h

/-- Composition of `WeaklyMonotonicFun`s. -/
@[expose, simps]
def comp {A : QuasiOrderedSet α} {B : QuasiOrderedSet β} {C : QuasiOrderedSet γ}
    (g : WeaklyMonotonicFun B C) (f : WeaklyMonotonicFun A B) :
    WeaklyMonotonicFun A C where
  toFun x := g (f x)
  map_ge' h := g.map_ge (f.map_ge h)

/-- Pointwise comparison `f ⊒ g` on `WeaklyMonotonicFun A B`: `B.ge (f x) (g x)` for all `x`. -/
@[expose]
def PointwiseGe {A : QuasiOrderedSet α} {B : QuasiOrderedSet β}
    (f g : WeaklyMonotonicFun A B) : Prop :=
  ∀ x : α, B.ge (f x) (g x)

/-- Pointwise comparison equips `WeaklyMonotonicFun A B` with a `QuasiOrderedSet` structure. -/
@[expose]
def pointwiseQuasiOrderedSet (A : QuasiOrderedSet α) (B : QuasiOrderedSet β) :
    QuasiOrderedSet (WeaklyMonotonicFun A B) where
  geRel := { p | PointwiseGe p.1 p.2 }
  nonempty :=
    let ⟨b₀⟩ := B.nonempty
    ⟨const A b₀⟩
  ge_refl' f x := B.ge_refl (f x)
  ge_trans' h₁ h₂ x := B.ge_trans (h₁ x) (h₂ x)

/-- When the codomain `B` has a minimum element `B.bot`, the constant map `const A B.bot` is a
minimum of `WeaklyMonotonicFun A B.toQuasiOrderedSet`. -/
@[expose]
def pointwiseQuasiOrderedSetWithMin (A : QuasiOrderedSet α) (B : QuasiOrderedSetWithMin β) :
    QuasiOrderedSetWithMin (WeaklyMonotonicFun A B.toQuasiOrderedSet) where
  toQuasiOrderedSet := pointwiseQuasiOrderedSet A B.toQuasiOrderedSet
  bot := const A B.bot
  ge_bot f x := B.ge_bot (f x)

end WeaklyMonotonicFun

/-- Strong monotonicity of a map `f : α → β` between extended well-founded sets: `f` preserves
both strict decrease `gt` and weak decrease `ge`. -/
@[expose]
def IsStronglyMonotonic {α : Type u} {β : Type v}
    (A : ExtendedWellFoundedSet α) (B : ExtendedWellFoundedSet β) (f : α → β) : Prop :=
  (∀ {x y : α}, A.gt x y → B.gt (f x) (f y)) ∧
    (∀ {x y : α}, A.ge x y → B.ge (f x) (f y))

/-- Explicit characterization of `IsStronglyMonotonic`. -/
theorem isStronglyMonotonic_iff {α : Type u} {β : Type v}
    {A : ExtendedWellFoundedSet α} {B : ExtendedWellFoundedSet β} {f : α → β} :
    IsStronglyMonotonic A B f ↔
      (∀ {x y : α}, A.gt x y → B.gt (f x) (f y)) ∧
        (∀ {x y : α}, A.ge x y → B.ge (f x) (f y)) :=
  Iff.rfl

/-- Strong monotonicity of a binary operator `F : α → β → γ` in both arguments between extended
well-founded sets `A`, `B`, and `C`. -/
@[expose]
def IsStronglyMonotonic₂ {α : Type u} {β : Type v} {γ : Type w}
    (A : ExtendedWellFoundedSet α) (B : ExtendedWellFoundedSet β)
    (C : ExtendedWellFoundedSet γ) (F : α → β → γ) : Prop :=
  (∀ {f g : α} {x y : β}, A.gt f g → B.ge x y → C.gt (F f x) (F g y)) ∧
    (∀ {f g : α} {x y : β}, A.ge f g → B.gt x y → C.gt (F f x) (F g y)) ∧
    (∀ {f g : α} {x y : β}, A.ge f g → B.ge x y → C.ge (F f x) (F g y))

/-- If `F : α → β → γ` satisfies `IsStronglyMonotonic₂ A B C F`, then each partial application
`F a` (for fixed `a : α`) and `fun f ↦ F f b` (for fixed `b : β`) is strongly monotonic. -/
theorem IsStronglyMonotonic₂.left {α : Type u} {β : Type v} {γ : Type w}
    {A : ExtendedWellFoundedSet α} {B : ExtendedWellFoundedSet β}
    {C : ExtendedWellFoundedSet γ} {F : α → β → γ}
    (hF : IsStronglyMonotonic₂ A B C F) (b : β) :
    IsStronglyMonotonic A C (fun a ↦ F a b) :=
  ⟨fun hgt ↦ hF.1 hgt (B.ge_refl b), fun hge ↦ hF.2.2 hge (B.ge_refl b)⟩

/-- Right partial application of a strongly monotonic binary operator is strongly monotonic. -/
theorem IsStronglyMonotonic₂.right {α : Type u} {β : Type v} {γ : Type w}
    {A : ExtendedWellFoundedSet α} {B : ExtendedWellFoundedSet β}
    {C : ExtendedWellFoundedSet γ} {F : α → β → γ}
    (hF : IsStronglyMonotonic₂ A B C F) (a : α) :
    IsStronglyMonotonic B C (F a) :=
  ⟨fun hgt ↦ hF.2.1 (A.ge_refl a) hgt, fun hge ↦ hF.2.2 (A.ge_refl a) hge⟩

/-- The cost-size product `C × S` of an extended well-founded cost set `C` on `α` and a
quasi-ordered size set `S` on `β`, storing named `cost : α` and `size : β` components. -/
@[ext]
structure CostSizeProduct {α : Type u} {β : Type v}
    (C : ExtendedWellFoundedSet α) (S : QuasiOrderedSet β) : Type (max u v) where
  /-- The cost component in `α`. -/
  cost : α
  /-- The size component in `β`. -/
  size : β

namespace CostSizeProduct

variable {α : Type u} {β : Type v}
  (C : ExtendedWellFoundedSet α) (S : QuasiOrderedSet β)

instance instNonempty : Nonempty (CostSizeProduct C S) :=
  let ⟨c₀⟩ := C.nonempty
  let ⟨s₀⟩ := S.nonempty
  ⟨⟨c₀, s₀⟩⟩

/-- Strict product order `p ≻ q` on `CostSizeProduct C S`: `C.gt p.cost q.cost` and
`S.ge p.size q.size`. -/
@[expose]
def gt (p q : CostSizeProduct C S) : Prop :=
  C.gt p.cost q.cost ∧ S.ge p.size q.size

/-- Weak product quasi-order `p ≽ q` on `CostSizeProduct C S`: `C.ge p.cost q.cost` and
`S.ge p.size q.size`. -/
@[expose]
def ge (p q : CostSizeProduct C S) : Prop :=
  C.ge p.cost q.cost ∧ S.ge p.size q.size

variable {C S}

/-- Explicit characterization of `CostSizeProduct.gt`. -/
theorem gt_iff {p q : CostSizeProduct C S} :
    CostSizeProduct.gt C S p q ↔ C.gt p.cost q.cost ∧ S.ge p.size q.size :=
  Iff.rfl

/-- Explicit characterization of `CostSizeProduct.ge`. -/
theorem ge_iff {p q : CostSizeProduct C S} :
    CostSizeProduct.ge C S p q ↔ C.ge p.cost q.cost ∧ S.ge p.size q.size :=
  Iff.rfl

@[simp]
theorem gt_mk {c₁ c₂ : α} {s₁ s₂ : β} :
    CostSizeProduct.gt C S ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ ↔ C.gt c₁ c₂ ∧ S.ge s₁ s₂ :=
  Iff.rfl

@[simp]
theorem ge_mk {c₁ c₂ : α} {s₁ s₂ : β} :
    CostSizeProduct.ge C S ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ ↔ C.ge c₁ c₂ ∧ S.ge s₁ s₂ :=
  Iff.rfl

variable (C S)

/-- Every cost-size product `(C × S, ≻, ≽)` of an extended well-founded cost set `C` and a
quasi-ordered size set `S` is itself an extended well-founded set. -/
@[expose]
def extendedWellFoundedSet : ExtendedWellFoundedSet (CostSizeProduct C S) where
  geRel := { pq | CostSizeProduct.ge C S pq.1 pq.2 }
  nonempty := inferInstance
  ge_refl' p := ⟨C.ge_refl p.cost, S.ge_refl p.size⟩
  ge_trans' h₁ h₂ := ⟨C.ge_trans h₁.1 h₂.1, S.ge_trans h₁.2 h₂.2⟩
  gtRel := { pq | CostSizeProduct.gt C S pq.1 pq.2 }
  gt_trans' h₁ h₂ := ⟨C.gt_trans h₁.1 h₂.1, S.ge_trans h₁.2 h₂.2⟩
  gt_terminating' :=
    Subrelation.wf (fun {_ _} h ↦ h.1) (InvImage.wf CostSizeProduct.cost C.gt_terminating)
  ge_of_gt' h := ⟨C.ge_of_gt h.1, h.2⟩
  gt_of_gt_of_ge' h₁ h₂ := ⟨C.gt_of_gt_of_ge h₁.1 h₂.1, S.ge_trans h₁.2 h₂.2⟩

/-- Left compatibility `p ≽ q ≻ r → p ≻ r` holds on `CostSizeProduct C S` whenever the cost set
`C` satisfies `C.ge x y → C.gt y z → C.gt x z`. -/
theorem gt_of_ge_of_gt {C : ExtendedWellFoundedSet α} {S : QuasiOrderedSet β}
    (hleft : ∀ {x y z : α}, C.ge x y → C.gt y z → C.gt x z)
    {p q r : CostSizeProduct C S}
    (hpq : CostSizeProduct.ge C S p q) (hqr : CostSizeProduct.gt C S q r) :
    CostSizeProduct.gt C S p r :=
  ⟨hleft hpq.1 hqr.1, S.ge_trans hpq.2 hqr.2⟩

end CostSizeProduct

section Examples

/-- Private sharpness check: on `ℕ × ℕ`, `(1, 2) ≽ (1, 1)` and `¬ (1, 1) ≽ (1, 2)`, yet
`¬ (1, 2) ≻ (1, 1)` because the cost component does not strictly decrease. -/
private theorem costSizeProduct_gt_strictly_stronger_than_strict_ge :
    CostSizeProduct.ge natExtendedWellFoundedSet natExtendedWellFoundedSet.toQuasiOrderedSet
      ⟨1, 2⟩ ⟨1, 1⟩ ∧
    ¬ CostSizeProduct.ge natExtendedWellFoundedSet natExtendedWellFoundedSet.toQuasiOrderedSet
      ⟨1, 1⟩ ⟨1, 2⟩ ∧
    ¬ CostSizeProduct.gt natExtendedWellFoundedSet natExtendedWellFoundedSet.toQuasiOrderedSet
      ⟨1, 2⟩ ⟨1, 1⟩ :=
  ⟨⟨show 1 ≤ 1 from le_rfl, show 1 ≤ 2 from by decide⟩,
    fun h ↦ absurd (show 2 ≤ 1 from h.2) (by decide),
    fun h ↦ absurd (show 1 < 1 from h.1) (by decide)⟩

end Examples

end TermRewriting

end PaperLib
