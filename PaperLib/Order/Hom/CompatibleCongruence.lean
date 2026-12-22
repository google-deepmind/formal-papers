module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Comparable
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Setoid.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Minimal

/-!
# Quotient Orders and Compatible Congruences on Partially Ordered Sets

This module develops the theory of quotient orders and compatible congruences (order congruences)
on partially ordered sets, following Sturm (1972, 1973, 1977), Kolibiar–Rieger–Sturm (2005),
and Wille (2024):

1. **Quotient relation and compatible congruences (`Order.QuotientRel`,
   `Order.IsCompatibleCongruence`, `Order.CompatibleCongruence`)**: for an equivalence relation
   `θ : Setoid P` on a partial order `P`, defines `[p] ≤_θ [q] ↔ ∃ p' q', p' ∈ [p] ∧ q' ∈ [q] ∧
   p' ≤ q'`, proves reflexivity and minimality among relations making `Quotient.mk θ` monotone,
   defines compatible congruences via antisymmetry of the transitive closure
   `Relation.TransGen (Order.QuotientRel θ)`, equips `c.Quotient` with its canonical
   `PartialOrder`, and establishes the universal lifting map `c.lift` and quotient order
   isomorphism `c.quotientOrderIsoOfQuotient`.
2. **Convexity of classes and Sturm's kernel characterization**: proves that every equivalence class
   of a compatible congruence is order-convex (`Order.CompatibleCongruence.ordConnected_classOf`)
   and proves Sturm's theorem (`Order.isCompatibleCongruence_iff_exists_orderHom`) that an
   equivalence relation on `P` is a compatible congruence if and only if it is the kernel
   `Setoid.ker f` of an order-preserving map `f : P →o Q` into some partially ordered set `Q`.
3. **Single-convex-set congruences, atomic congruences, and finite decomposition**: constructs
   `Order.CompatibleCongruence.ofOrdConnected` collapsing an order-convex subset `S : Set P`,
   defines atomic compatible congruences (`Order.CompatibleCongruence.IsAtomic`) collapsing two
   elements related by `p ⋖ q` or `IncompRel (· ≤ ·) p q`, and proves that on a finite partial
   order, an equivalence relation is a compatible congruence if and only if its quotient map
   factors up to order isomorphism as a finite composition of atomic compatible congruence
   quotients (`Order.isCompatibleCongruence_iff_atomicQuotientChain`).
4. **Sharpness and non-vacuity witnesses**: explicit finite partial orders and equivalence
   relations illustrating non-antisymmetric quotient relations (`Fin 3`), non-transitive quotient
   relations (`Fin 4`), compatible congruences with transitive quotient relations (`Fin 4`),
   and equivalence relations with all classes order-convex that fail compatibility.

## Main declarations

- `Order.QuotientRel`, `Order.quotientRel_def`, `Order.quotientRel_mk_iff`,
  `Order.quotientRel_refl`, `Order.quotientRel_of_le`, `Order.quotientRel_le_of_monotone`,
  `Order.transGen_quotientRel_le_of_monotone`
- `Order.IsCompatibleCongruence`, `Order.isCompatibleCongruence_def`,
  `Order.isCompatibleCongruence_iff`, `Order.CompatibleCongruence`,
  `Order.CompatibleCongruence.ext`, `Order.CompatibleCongruence.ofIsCompatibleCongruence`
- `Order.CompatibleCongruence.Quotient`, `Order.CompatibleCongruence.mk`,
  `Order.CompatibleCongruence.mk_eq_mk_iff`, `Order.CompatibleCongruence.instPartialOrderQuotient`,
  `Order.CompatibleCongruence.mk_le_mk_iff`, `Order.CompatibleCongruence.quotientOrderHom`,
  `Order.CompatibleCongruence.quotientOrderHom_apply`, `Order.CompatibleCongruence.lift`,
  `Order.CompatibleCongruence.lift_mk`, `Order.CompatibleCongruence.quotientOrderIsoOfQuotient`,
  `Order.CompatibleCongruence.quotientOrderIsoOfQuotient_mk`
- `Order.CompatibleCongruence.classOf`, `Order.CompatibleCongruence.ordConnected_classOf`,
  `Order.CompatibleCongruence.ker`, `Order.CompatibleCongruence.ker_rel_iff`,
  `Order.isCompatibleCongruence_iff_exists_orderHom`
- `Order.collapseSetoid`, `Order.collapseSetoid_rel_iff`,
  `Order.CompatibleCongruence.ofOrdConnected`,
  `Order.CompatibleCongruence.ofOrdConnected_rel_iff`,
  `Order.ordConnected_pair_of_covBy`, `Order.ordConnected_pair_of_incomp`,
  `Order.ordConnected_pair_of_covBy_or_incomp`,
  `Order.CompatibleCongruence.IsAtomic`, `Order.CompatibleCongruence.isAtomic_def`,
  `Order.CompatibleCongruence.isAtomic_iff`
- `Order.AtomicQuotientChain`, `Order.AtomicQuotientChain.toOrderHom`,
  `Order.AtomicQuotientChain.toOrderHom_refl`, `Order.AtomicQuotientChain.toOrderHom_step`,
  `Order.AtomicQuotientChain.trans`,
  `Order.CompatibleCongruence.exists_atomicQuotientChain`,
  `Order.isCompatibleCongruence_of_atomicQuotientChain`,
  `Order.isCompatibleCongruence_iff_atomicQuotientChain`

## References

* Tein van der Lugt, *An order-theoretic circuit syntax and characterisation of the concept
  lattice*, arXiv:2507.05428 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace Order

/-! ### 1. Quotient relation and compatible congruences -/

section QuotientRelation

variable {P : Type*}

/-- The quotient relation `≤_θ` induced on `Quotient θ` by a relation `≤` on `P`: two equivalence
classes are related if and only if they contain representatives `a ≤ b`. -/
def QuotientRel [LE P] (θ : Setoid P) (x y : Quotient θ) : Prop :=
  ∃ a b : P, x = Quotient.mk θ a ∧ y = Quotient.mk θ b ∧ a ≤ b

/-- Definitional expansion of `Order.QuotientRel`. -/
theorem quotientRel_def [LE P] (θ : Setoid P) (x y : Quotient θ) :
    QuotientRel θ x y = ∃ a b : P, x = Quotient.mk θ a ∧ y = Quotient.mk θ b ∧ a ≤ b := rfl

@[simp, grind =]
theorem quotientRel_mk_iff [LE P] (θ : Setoid P) (a b : P) :
    QuotientRel θ (Quotient.mk θ a) (Quotient.mk θ b) ↔
      ∃ a' b' : P, θ a a' ∧ θ b b' ∧ a' ≤ b' := by
  refine ⟨fun ⟨a', b', ha, hb, hab⟩ ↦ ⟨a', b', Quotient.eq.1 ha, Quotient.eq.1 hb, hab⟩,
    fun ⟨a', b', ha, hb, hab⟩ ↦ ⟨a', b', Quotient.eq.2 ha, Quotient.eq.2 hb, hab⟩⟩

theorem quotientRel_of_le [LE P] (θ : Setoid P) {a b : P} (h : a ≤ b) :
    QuotientRel θ (Quotient.mk θ a) (Quotient.mk θ b) :=
  ⟨a, b, rfl, rfl, h⟩

theorem quotientRel_refl [Preorder P] (θ : Setoid P) (x : Quotient θ) :
    QuotientRel θ x x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  exact ⟨a, a, rfl, rfl, le_rfl⟩

/-- `QuotientRel θ` is the minimal relation making `Quotient.mk θ` monotone into any preorder. -/
theorem quotientRel_le_of_monotone [Preorder P] {Q : Type*} [Preorder Q] {θ : Setoid P}
    (f : Quotient θ → Q) (hf : Monotone (f ∘ Quotient.mk θ))
    {x y : Quotient θ} (h : QuotientRel θ x y) : f x ≤ f y := by
  rcases h with ⟨a, b, rfl, rfl, hab⟩
  exact hf hab

/-- The transitive closure `Relation.TransGen (QuotientRel θ)` is the minimal transitive relation
making `Quotient.mk θ` monotone into any preorder. -/
theorem transGen_quotientRel_le_of_monotone [Preorder P] {Q : Type*} [Preorder Q] {θ : Setoid P}
    (f : Quotient θ → Q) (hf : Monotone (f ∘ Quotient.mk θ))
    {x y : Quotient θ} (h : Relation.TransGen (QuotientRel θ) x y) : f x ≤ f y := by
  induction h with
  | single hxy => exact quotientRel_le_of_monotone f hf hxy
  | tail _ hyz ih => exact ih.trans (quotientRel_le_of_monotone f hf hyz)

end QuotientRelation

section IsCompatPred

variable {P : Type*} [PartialOrder P]

/-- An equivalence relation `θ` on a partial order `P` is a compatible congruence when the
transitive closure of `Order.QuotientRel θ` is antisymmetric. -/
def IsCompatibleCongruence (θ : Setoid P) : Prop :=
  ∀ ⦃x y : Quotient θ⦄,
    Relation.TransGen (QuotientRel θ) x y → Relation.TransGen (QuotientRel θ) y x → x = y

/-- Definitional expansion of `Order.IsCompatibleCongruence`. -/
theorem isCompatibleCongruence_def (θ : Setoid P) :
    IsCompatibleCongruence θ =
      ∀ ⦃x y : Quotient θ⦄,
        Relation.TransGen (QuotientRel θ) x y →
        Relation.TransGen (QuotientRel θ) y x → x = y := rfl

theorem isCompatibleCongruence_iff {θ : Setoid P} :
    IsCompatibleCongruence θ ↔
      ∀ ⦃x y : Quotient θ⦄,
        Relation.TransGen (QuotientRel θ) x y →
        Relation.TransGen (QuotientRel θ) y x → x = y := Iff.rfl

end IsCompatPred

/-- A bundled compatible congruence on a partial order `P`: an equivalence relation whose quotient
relation has antisymmetric transitive closure, equipping the quotient with a partial order. -/
structure CompatibleCongruence (P : Type*) [PartialOrder P] extends Setoid P where
  /-- Constructs a compatible congruence from a `Setoid` and antisymmetry of the transitive
  closure of its quotient relation. -/
  ofSetoid ::
  /-- Antisymmetry of the transitive closure of `Order.QuotientRel`. -/
  antisymm' : IsCompatibleCongruence toSetoid

section CompatibleCongruence

namespace CompatibleCongruence

variable {P : Type*} [PartialOrder P]

/-- Two compatible congruences on `P` are equal if and only if they relate the same pairs. -/
@[ext]
theorem ext {c₁ c₂ : CompatibleCongruence P} (h : ∀ x y : P, c₁.r x y ↔ c₂.r x y) : c₁ = c₂ := by
  cases c₁ with | ofSetoid s₁ _ =>
  cases c₂ with | ofSetoid s₂ _ =>
  congr
  exact Setoid.ext h

/-- Bundles a `Setoid P` satisfying `Order.IsCompatibleCongruence` into `CompatibleCongruence P`. -/
def ofIsCompatibleCongruence (θ : Setoid P) (h : IsCompatibleCongruence θ) :
    CompatibleCongruence P :=
  ⟨θ, h⟩

@[simp]
theorem ofIsCompatibleCongruence_rel_iff {θ : Setoid P} (h : IsCompatibleCongruence θ)
    {x y : P} : (ofIsCompatibleCongruence θ h).r x y ↔ θ.r x y := Iff.rfl

/-- The quotient set `P / c` of a partial order `P` by a compatible congruence `c`. -/
def Quotient (c : CompatibleCongruence P) : Type _ :=
  _root_.Quotient c.toSetoid

/-- Canonical projection `P → c.Quotient`. -/
def mk (c : CompatibleCongruence P) (x : P) : c.Quotient :=
  _root_.Quotient.mk c.toSetoid x

@[simp, grind =]
theorem mk_eq_mk_iff (c : CompatibleCongruence P) {x y : P} :
    c.mk x = c.mk y ↔ c.r x y :=
  _root_.Quotient.eq

theorem surjective_mk (c : CompatibleCongruence P) : Function.Surjective c.mk :=
  _root_.Quotient.mk_surjective

/-- Induction principle for `CompatibleCongruence.Quotient`. -/
@[elab_as_elim]
theorem ind {c : CompatibleCongruence P} {motive : c.Quotient → Prop}
    (h : ∀ x : P, motive (c.mk x)) (q : c.Quotient) : motive q :=
  _root_.Quotient.ind h q

/-- Binary induction principle for `CompatibleCongruence.Quotient`. -/
@[elab_as_elim]
theorem ind₂ {c : CompatibleCongruence P} {motive : c.Quotient → c.Quotient → Prop}
    (h : ∀ x y : P, motive (c.mk x) (c.mk y)) (q₁ q₂ : c.Quotient) : motive q₁ q₂ :=
  _root_.Quotient.ind₂ h q₁ q₂

/-- Quotient partial order on `c.Quotient` given by the transitive closure of `QuotientRel`. -/
instance instPartialOrderQuotient (c : CompatibleCongruence P) : PartialOrder c.Quotient where
  le := Relation.TransGen (QuotientRel c.toSetoid)
  le_refl x := Relation.TransGen.single (quotientRel_refl c.toSetoid x)
  le_trans _ _ _ := Relation.TransGen.trans
  le_antisymm _ _ h₁ h₂ := c.antisymm' h₁ h₂

theorem mk_le_mk_iff (c : CompatibleCongruence P) (x y : P) :
    c.mk x ≤ c.mk y ↔ Relation.TransGen (QuotientRel c.toSetoid) (c.mk x) (c.mk y) := Iff.rfl

theorem mk_le_mk_of_le (c : CompatibleCongruence P) {x y : P} (h : x ≤ y) :
    c.mk x ≤ c.mk y :=
  Relation.TransGen.single (quotientRel_of_le c.toSetoid h)

/-- The canonical quotient order homomorphism `P →o c.Quotient`. -/
def quotientOrderHom (c : CompatibleCongruence P) : P →o c.Quotient where
  toFun := c.mk
  monotone' _ _ h := c.mk_le_mk_of_le h

@[simp, grind =]
theorem quotientOrderHom_apply (c : CompatibleCongruence P) (x : P) :
    c.quotientOrderHom x = c.mk x := rfl

/-- Universal property of `c.Quotient`: any order-preserving map `f : P →o Q` constant on
`c`-equivalence classes factors uniquely through `c.quotientOrderHom`. -/
def lift {Q : Type*} [PartialOrder Q] (c : CompatibleCongruence P) (f : P →o Q)
    (hf : ∀ x y : P, c.r x y → f x = f y) : c.Quotient →o Q where
  toFun := _root_.Quotient.lift f hf
  monotone' _ _ h :=
    transGen_quotientRel_le_of_monotone (_root_.Quotient.lift f hf)
      (fun _ _ hab ↦ f.monotone hab) h

@[simp, grind =]
theorem lift_mk {Q : Type*} [PartialOrder Q] (c : CompatibleCongruence P) (f : P →o Q)
    (hf : ∀ x y : P, c.r x y → f x = f y) (x : P) :
    c.lift f hf (c.mk x) = f x := rfl

/-- Descent isomorphism for a surjective quotient order homomorphism `f : P →o Q` whose kernel
is `c` and which reflects the quotient order on `c.Quotient`. -/
noncomputable def quotientOrderIsoOfQuotient {Q : Type*} [PartialOrder Q]
    (c : CompatibleCongruence P) (f : P →o Q) (hsurj : Function.Surjective f)
    (hle : ∀ x y : P, f x ≤ f y ↔ c.mk x ≤ c.mk y) : c.Quotient ≃o Q where
  toFun := c.lift f fun x y h ↦
    le_antisymm ((hle x y).2 (by rw [c.mk_eq_mk_iff.2 h]))
      ((hle y x).2 (by rw [c.mk_eq_mk_iff.2 h]))
  invFun y := c.mk (Function.surjInv hsurj y)
  left_inv q := by
    obtain ⟨x, rfl⟩ := c.surjective_mk q
    have hfx : f (Function.surjInv hsurj (f x)) = f x := Function.surjInv_eq hsurj (f x)
    exact le_antisymm ((hle _ _).1 (le_of_eq hfx)) ((hle _ _).1 (le_of_eq hfx.symm))
  right_inv y := Function.surjInv_eq hsurj y
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨x, rfl⟩ := c.surjective_mk q₁
    obtain ⟨y, rfl⟩ := c.surjective_mk q₂
    exact hle x y

@[simp, grind =]
theorem quotientOrderIsoOfQuotient_mk {Q : Type*} [PartialOrder Q]
    (c : CompatibleCongruence P) (f : P →o Q) (hsurj : Function.Surjective f)
    (hle : ∀ x y : P, f x ≤ f y ↔ c.mk x ≤ c.mk y) (x : P) :
    c.quotientOrderIsoOfQuotient f hsurj hle (c.mk x) = f x := rfl

end CompatibleCongruence

end CompatibleCongruence

/-! ### 2. Convexity of classes and Sturm's kernel characterization -/

section SturmCharacterization

variable {P : Type*} [PartialOrder P]

namespace CompatibleCongruence

/-- The equivalence class `{y : P | c.r x y}` of `x : P` under a compatible congruence `c`. -/
def classOf (c : CompatibleCongruence P) (x : P) : Set P :=
  {y : P | c.r x y}

/-- Definitional expansion of `CompatibleCongruence.classOf`. -/
theorem classOf_def (c : CompatibleCongruence P) (x : P) :
    c.classOf x = {y : P | c.r x y} := rfl

@[simp, grind =]
theorem mem_classOf_iff (c : CompatibleCongruence P) {x y : P} :
    y ∈ c.classOf x ↔ c.r x y := Iff.rfl

/-- Every equivalence class of a compatible congruence on a partial order is order-convex. -/
theorem ordConnected_classOf (c : CompatibleCongruence P) (x : P) :
    Set.OrdConnected (c.classOf x) := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  have ha' : c.mk x = c.mk a := c.mk_eq_mk_iff.2 ha
  have hb' : c.mk b = c.mk x := c.mk_eq_mk_iff.2 (c.symm hb)
  have h1 : c.mk x ≤ c.mk z := by
    rw [ha']
    exact c.mk_le_mk_of_le hz.1
  have h2 : c.mk z ≤ c.mk x := by
    rw [← hb']
    exact c.mk_le_mk_of_le hz.2
  exact c.mk_eq_mk_iff.1 (le_antisymm h1 h2)

/-- The kernel `Setoid.ker f` of any order-preserving map `f : P →o Q` into a partial order `Q`
is a compatible congruence on `P`. -/
def ker {Q : Type*} [PartialOrder Q] (f : P →o Q) : CompatibleCongruence P where
  toSetoid := Setoid.ker f
  antisymm' x y hxy hyx := by
    let g : _root_.Quotient (Setoid.ker f) → Q := _root_.Quotient.lift f fun _ _ h ↦ h
    have hg : Monotone (g ∘ _root_.Quotient.mk (Setoid.ker f)) := fun _ _ hab ↦ f.monotone hab
    have hle₁ : g x ≤ g y := transGen_quotientRel_le_of_monotone g hg hxy
    have hle₂ : g y ≤ g x := transGen_quotientRel_le_of_monotone g hg hyx
    obtain ⟨a, rfl⟩ := _root_.Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := _root_.Quotient.exists_rep y
    exact _root_.Quotient.eq.2 (le_antisymm hle₁ hle₂)

theorem ker_rel_iff {Q : Type*} [PartialOrder Q] (f : P →o Q) {x y : P} :
    (ker f).r x y ↔ f x = f y := Iff.rfl

end CompatibleCongruence

end SturmCharacterization

/-- **Sturm's kernel characterization**: an equivalence relation `θ` on a partial order `P : Type u`
is a compatible congruence if and only if it is the kernel of an order-preserving map `f : P →o Q`
into some partially ordered set `Q : Type u`. -/
theorem isCompatibleCongruence_iff_exists_orderHom {P : Type u} [PartialOrder P]
    (θ : Setoid P) :
    IsCompatibleCongruence θ ↔
      ∃ (Q : Type u) (_ : PartialOrder Q) (f : P →o Q), Setoid.ker f = θ := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, _, f, hf⟩ ↦ ?_⟩
  · let c := CompatibleCongruence.ofIsCompatibleCongruence θ h
    refine ⟨c.Quotient, c.instPartialOrderQuotient, c.quotientOrderHom, ?_⟩
    ext x y
    exact c.mk_eq_mk_iff
  · subst hf
    exact (CompatibleCongruence.ker f).antisymm'

/-! ### 3. Single-convex-set congruences and atomic compatible congruences -/

section AtomicCongruences

variable {P : Type*}

/-- The equivalence relation on `P` collapsing a subset `S : Set P` to a single class and keeping
all points outside `S` in singleton classes. -/
def collapseSetoid (S : Set P) : Setoid P where
  r x y := x = y ∨ (x ∈ S ∧ y ∈ S)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩),
     fun hxy hyz ↦ by
       rcases hxy with rfl | ⟨hx, hy⟩
       · exact hyz
       · rcases hyz with rfl | ⟨_, hz⟩
         · exact Or.inr ⟨hx, hy⟩
         · exact Or.inr ⟨hx, hz⟩⟩

theorem collapseSetoid_rel_iff (S : Set P) (x y : P) :
    (collapseSetoid S).r x y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) := Iff.rfl

private def collapseReach [PartialOrder P] (S : Set P)
    (u v : Quotient (collapseSetoid S)) : Prop := by
  classical
  exact Quotient.lift₂
    (fun a b ↦
      if a ∈ S then
        if b ∈ S then True else ∃ s ∈ S, s ≤ b
      else
        if b ∈ S then ∃ t ∈ S, a ≤ t else a ≤ b ∨ ((∃ t ∈ S, a ≤ t) ∧ (∃ s ∈ S, s ≤ b)))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      rcases ha with rfl | ⟨ha₁, ha₂⟩ <;> rcases hb with rfl | ⟨hb₁, hb₂⟩
      · rfl
      · simp [hb₁, hb₂]
      · simp [ha₁, ha₂]
      · simp [ha₁, ha₂, hb₁, hb₂])
    u v

private lemma collapseReach_mk_iff [PartialOrder P] (S : Set P) (a b : P) :
    collapseReach S (Quotient.mk (collapseSetoid S) a) (Quotient.mk (collapseSetoid S) b) ↔
      (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ b ∉ S ∧ ∃ s ∈ S, s ≤ b) ∨
      (a ∉ S ∧ b ∈ S ∧ ∃ t ∈ S, a ≤ t) ∨
      (a ∉ S ∧ b ∉ S ∧ (a ≤ b ∨ ((∃ t ∈ S, a ≤ t) ∧ (∃ s ∈ S, s ≤ b)))) := by
  classical
  change
    (if a ∈ S then
      if b ∈ S then True else ∃ s ∈ S, s ≤ b
    else
      if b ∈ S then ∃ t ∈ S, a ≤ t else a ≤ b ∨ ((∃ t ∈ S, a ≤ t) ∧ (∃ s ∈ S, s ≤ b))) ↔ _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

private lemma quotientRel_collapseSetoid_le_collapseReach [PartialOrder P] (S : Set P)
    {u v : Quotient (collapseSetoid S)} (h : QuotientRel (collapseSetoid S) u v) :
    collapseReach S u v := by
  rcases h with ⟨a, b, rfl, rfl, hab⟩
  rw [collapseReach_mk_iff]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr (Or.inl ⟨ha, hb, a, ha, hab⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, b, hb, hab⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, Or.inl hab⟩))

private lemma collapseReach_trans [PartialOrder P] (S : Set P)
    {u v w : Quotient (collapseSetoid S)}
    (huv : collapseReach S u v) (hvw : collapseReach S v w) :
    collapseReach S u w := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep u
  obtain ⟨b, rfl⟩ := Quotient.exists_rep v
  obtain ⟨c, rfl⟩ := Quotient.exists_rep w
  rw [collapseReach_mk_iff] at huv hvw ⊢
  rcases huv with ⟨ha, hb⟩ | ⟨ha, hnb, s, hs, hsb⟩ | ⟨ha, hb, t, ht, hat⟩ | ⟨ha, hnb, hab⟩
  · rcases hvw with ⟨_, hc⟩ | ⟨_, hc, hsc⟩ | ⟨hb', _⟩ | ⟨hb', _⟩
    · exact Or.inl ⟨ha, hc⟩
    · exact Or.inr (Or.inl ⟨ha, hc, hsc⟩)
    · exact False.elim (hb' hb)
    · exact False.elim (hb' hb)
  · rcases hvw with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, hbc⟩
    · exact False.elim (hnb hb')
    · exact False.elim (hnb hb')
    · exact Or.inl ⟨ha, hc⟩
    · rcases hbc with _ | ⟨_, s', hs', hs'c⟩
      · exact Or.inr (Or.inl ⟨ha, hc, s, hs, hsb.trans ‹_›⟩)
      · exact Or.inr (Or.inl ⟨ha, hc, s', hs', hs'c⟩)
  · rcases hvw with ⟨_, hc⟩ | ⟨_, hc, _⟩ | ⟨hb', _⟩ | ⟨hb', _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hc, t, ht, hat⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hc, Or.inr ⟨⟨t, ht, hat⟩, ‹_›⟩⟩))
    · exact False.elim (hb' hb)
    · exact False.elim (hb' hb)
  · rcases hvw with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨_, hc, t', ht', hbt'⟩ | ⟨_, hc, hbc⟩
    · exact False.elim (hnb hb')
    · exact False.elim (hnb hb')
    · rcases hab with hab | ⟨⟨t, ht, hat⟩, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ha, hc, t', ht', hab.trans hbt'⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨ha, hc, t, ht, hat⟩))
    · rcases hab with hab | ⟨⟨t, ht, hat⟩, _⟩
      · rcases hbc with hbc | ⟨⟨t, ht, hbt⟩, hsc⟩
        · exact Or.inr (Or.inr (Or.inr ⟨ha, hc, Or.inl (hab.trans hbc)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨ha, hc, Or.inr ⟨⟨t, ht, hab.trans hbt⟩, hsc⟩⟩))
      · rcases hbc with hbc | ⟨_, hsc⟩
        · rcases ‹∃ s ∈ S, s ≤ b› with ⟨s, hs, hsb⟩
          exact Or.inr (Or.inr (Or.inr ⟨ha, hc, Or.inr ⟨⟨t, ht, hat⟩, ⟨s, hs, hsb.trans hbc⟩⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨ha, hc, Or.inr ⟨⟨t, ht, hat⟩, hsc⟩⟩))

private lemma transGen_quotientRel_collapseSetoid_le [PartialOrder P] (S : Set P)
    {u v : Quotient (collapseSetoid S)}
    (h : Relation.TransGen (QuotientRel (collapseSetoid S)) u v) :
    collapseReach S u v := by
  induction h with
  | single huv => exact quotientRel_collapseSetoid_le_collapseReach S huv
  | tail _ hvw ih =>
    exact collapseReach_trans S ih (quotientRel_collapseSetoid_le_collapseReach S hvw)

/-- **Sturm's single-convex-set congruence**: collapsing any order-convex subset `S : Set P` of a
partial order `P` produces a compatible congruence on `P`. -/
def CompatibleCongruence.ofOrdConnected [PartialOrder P] (S : Set P) (hS : S.OrdConnected) :
    CompatibleCongruence P where
  toSetoid := collapseSetoid S
  antisymm' u v huv hvu := by
    have h₁ := transGen_quotientRel_collapseSetoid_le S huv
    have h₂ := transGen_quotientRel_collapseSetoid_le S hvu
    obtain ⟨a, rfl⟩ := Quotient.exists_rep u
    obtain ⟨b, rfl⟩ := Quotient.exists_rep v
    rw [collapseReach_mk_iff] at h₁ h₂
    apply Quotient.eq.2
    rcases h₁ with ⟨ha, hb⟩ | ⟨ha, hb, s, hs, hsb⟩ | ⟨ha, hb, t, ht, hat⟩ | ⟨ha, hb, hab⟩
    · exact Or.inr ⟨ha, hb⟩
    · rcases h₂ with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨_, _, t, ht, hbt⟩ | ⟨_, ha', _⟩
      · exact False.elim (hb hb')
      · exact False.elim (hb hb')
      · exact False.elim (hb (hS.out' hs ht ⟨hsb, hbt⟩))
      · exact False.elim (ha' ha)
    · rcases h₂ with ⟨_, ha'⟩ | ⟨_, _, s, hs, hsa⟩ | ⟨hb', ha', _⟩ | ⟨hb', ha', _⟩
      · exact False.elim (ha ha')
      · exact False.elim (ha (hS.out' hs ht ⟨hsa, hat⟩))
      · exact False.elim (hb' hb)
      · exact False.elim (hb' hb)
    · rcases h₂ with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨_, ha', _⟩ | ⟨_, _, hba⟩
      · exact False.elim (hb hb')
      · exact False.elim (hb hb')
      · exact False.elim (ha ha')
      · rcases hab with hab | ⟨⟨t, ht, hat⟩, ⟨s, hs, hsb⟩⟩
        · rcases hba with hba | ⟨⟨t, ht, hbt⟩, ⟨s, hs, hsa⟩⟩
          · exact Or.inl (le_antisymm hab hba)
          · exact False.elim (ha (hS.out' hs ht ⟨hsa, hab.trans hbt⟩))
        · rcases hba with hba | ⟨⟨t', ht', hbt'⟩, _⟩
          · exact False.elim (hb (hS.out' hs ht ⟨hsb, hba.trans hat⟩))
          · exact False.elim (hb (hS.out' hs ht' ⟨hsb, hbt'⟩))

theorem CompatibleCongruence.ofOrdConnected_rel_iff [PartialOrder P] (S : Set P)
    (hS : S.OrdConnected) (x y : P) :
    (CompatibleCongruence.ofOrdConnected S hS).r x y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) := Iff.rfl

/-- Any covering pair `p ⋖ q` in a partial order spans an order-convex two-element set `{p, q}`. -/
theorem ordConnected_pair_of_covBy [PartialOrder P] {p q : P} (h : p ⋖ q) :
    Set.OrdConnected ({p, q} : Set P) := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [le_antisymm hz.1 hz.2]
  · by_cases hxp : x = z
    · exact Or.inl hxp.symm
    · by_cases hzq : z = y
      · exact Or.inr hzq
      · exact False.elim (h.2 (lt_of_le_of_ne hz.1 hxp) (lt_of_le_of_ne hz.2 hzq))
  · exact False.elim (not_le_of_gt h.1 (hz.1.trans hz.2))
  · simp [le_antisymm hz.1 hz.2]

/-- Any incomparable pair `IncompRel (· ≤ ·) p q` in a partial order spans an order-convex
two-element set `{p, q}`. -/
theorem ordConnected_pair_of_incomp [PartialOrder P] {p q : P} (h : IncompRel (· ≤ ·) p q) :
    Set.OrdConnected ({p, q} : Set P) := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [le_antisymm hz.1 hz.2]
  · exact False.elim (h.1 (hz.1.trans hz.2))
  · exact False.elim (h.2 (hz.1.trans hz.2))
  · simp [le_antisymm hz.1 hz.2]

/-- Any pair `p, q` with `p ⋖ q` or `IncompRel (· ≤ ·) p q` spans an order-convex set `{p, q}`. -/
theorem ordConnected_pair_of_covBy_or_incomp [PartialOrder P] {p q : P}
    (h : p ⋖ q ∨ IncompRel (· ≤ ·) p q) :
    Set.OrdConnected ({p, q} : Set P) :=
  h.elim ordConnected_pair_of_covBy ordConnected_pair_of_incomp

/-- A compatible congruence on a partial order `P` is *atomic* if it collapses a single pair of
elements `{p, q}` that either form a covering pair `p ⋖ q` or are incomparable `p ‖ q`. -/
def CompatibleCongruence.IsAtomic [PartialOrder P] (c : CompatibleCongruence P) : Prop :=
  ∃ (p q : P) (h : p ⋖ q ∨ IncompRel (· ≤ ·) p q),
    c = CompatibleCongruence.ofOrdConnected {p, q} (ordConnected_pair_of_covBy_or_incomp h)

/-- Definitional expansion of `CompatibleCongruence.IsAtomic`. -/
theorem CompatibleCongruence.isAtomic_def [PartialOrder P] (c : CompatibleCongruence P) :
    c.IsAtomic =
      ∃ (p q : P) (h : p ⋖ q ∨ IncompRel (· ≤ ·) p q),
        c = CompatibleCongruence.ofOrdConnected {p, q}
          (ordConnected_pair_of_covBy_or_incomp h) := rfl

theorem CompatibleCongruence.isAtomic_iff [PartialOrder P] {c : CompatibleCongruence P} :
    c.IsAtomic ↔
      ∃ (p q : P) (h : p ⋖ q ∨ IncompRel (· ≤ ·) p q),
        c = CompatibleCongruence.ofOrdConnected {p, q}
          (ordConnected_pair_of_covBy_or_incomp h) := Iff.rfl

end AtomicCongruences

/-! ### 4. Finite decomposition into atomic compatible congruences -/

section FiniteDecomposition

/-- A finite sequence of quotients of partial orders by atomic compatible congruences. -/
inductive AtomicQuotientChain : ∀ (P Q : Type u) [PartialOrder P] [PartialOrder Q], Type (u + 1)
  | refl (P : Type u) [PartialOrder P] : AtomicQuotientChain P P
  | step {P Q : Type u} [PartialOrder P] [PartialOrder Q]
      (c : CompatibleCongruence P) (hc : c.IsAtomic)
      (rest : AtomicQuotientChain c.Quotient Q) :
      AtomicQuotientChain P Q

namespace AtomicQuotientChain

/-- The composite order-preserving map `P →o Q` of an `AtomicQuotientChain P Q`. -/
noncomputable def toOrderHom {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (chain : AtomicQuotientChain P Q) : P →o Q :=
  @AtomicQuotientChain.rec
    (fun (A B : Type u) (_ : PartialOrder A) (_ : PartialOrder B) _ ↦ A →o B)
    (fun (A : Type u) [PartialOrder A] ↦ OrderHom.id)
    (fun {A B : Type u} [PartialOrder A] [PartialOrder B] (c : CompatibleCongruence A)
      (_ : c.IsAtomic) (_ : AtomicQuotientChain c.Quotient B) (ih : c.Quotient →o B) ↦
      ih.comp c.quotientOrderHom)
    P Q _ _ chain

@[simp, grind =]
theorem toOrderHom_refl (P : Type u) [PartialOrder P] :
    (AtomicQuotientChain.refl P).toOrderHom = OrderHom.id := rfl

@[simp, grind =]
theorem toOrderHom_step {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (c : CompatibleCongruence P) (hc : c.IsAtomic) (rest : AtomicQuotientChain c.Quotient Q) :
    (AtomicQuotientChain.step c hc rest).toOrderHom =
      rest.toOrderHom.comp c.quotientOrderHom := rfl

theorem surjective_toOrderHom {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (chain : AtomicQuotientChain P Q) : Function.Surjective chain.toOrderHom := by
  induction chain with
  | refl _ => exact Function.surjective_id
  | step c _ _ ih => exact ih.comp c.surjective_mk

/-- Concatenation of two `AtomicQuotientChain`s. -/
noncomputable def trans {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (chain₁ : AtomicQuotientChain P Q) (chain₂ : AtomicQuotientChain Q R) :
    AtomicQuotientChain P R :=
  (@AtomicQuotientChain.rec
    (fun (A B : Type u) (_ : PartialOrder A) (_ : PartialOrder B) _ ↦
      ∀ {C : Type u} [PartialOrder C], AtomicQuotientChain B C → AtomicQuotientChain A C)
    (fun (A : Type u) [PartialOrder A] {C : Type u} [PartialOrder C]
      (ch : AtomicQuotientChain A C) ↦ ch)
    (fun {A B : Type u} [PartialOrder A] [PartialOrder B] (c : CompatibleCongruence A)
      (hc : c.IsAtomic) (_ : AtomicQuotientChain c.Quotient B)
      (ih : ∀ {C : Type u} [PartialOrder C], AtomicQuotientChain B C →
        AtomicQuotientChain c.Quotient C)
      {C : Type u} [PartialOrder C] (ch : AtomicQuotientChain B C) ↦
      .step c hc (ih ch))
    P Q _ _ chain₁) chain₂

@[simp, grind =]
theorem trans_refl {P R : Type u} [PartialOrder P] [PartialOrder R]
    (chain₂ : AtomicQuotientChain P R) :
    (AtomicQuotientChain.refl P).trans chain₂ = chain₂ := rfl

@[simp, grind =]
theorem trans_step {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (c : CompatibleCongruence P) (hc : c.IsAtomic)
    (rest : AtomicQuotientChain c.Quotient Q) (chain₂ : AtomicQuotientChain Q R) :
    (AtomicQuotientChain.step c hc rest).trans chain₂ =
      AtomicQuotientChain.step c hc (rest.trans chain₂) := rfl

@[simp, grind =]
theorem toOrderHom_trans {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (chain₁ : AtomicQuotientChain P Q) (chain₂ : AtomicQuotientChain Q R) :
    (chain₁.trans chain₂).toOrderHom = chain₂.toOrderHom.comp chain₁.toOrderHom := by
  induction chain₁ with
  | refl _ =>
    ext a
    simp
  | step c hc rest ih =>
    ext a
    simp [ih]

end AtomicQuotientChain

private lemma exists_atomic_le_of_ne {P : Type*} [PartialOrder P] [Finite P]
    (c : CompatibleCongruence P) {x y : P} (hxy : c.r x y) (hne : x ≠ y) :
    ∃ a : CompatibleCongruence P, a.IsAtomic ∧ (∀ u v : P, a.r u v → c.r u v) ∧
      ¬ Function.Injective a.mk := by
  by_cases hincomp : IncompRel (· ≤ ·) x y
  · have hS := ordConnected_pair_of_covBy_or_incomp (Or.inr hincomp)
    refine ⟨CompatibleCongruence.ofOrdConnected {x, y} hS,
      ⟨x, y, Or.inr hincomp, rfl⟩, ?_, ?_⟩
    · intro u v huv
      rcases huv with rfl | ⟨hu, hv⟩
      · exact c.refl u
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact c.refl _
        · exact hxy
        · exact c.symm hxy
        · exact c.refl _
    · intro hinj
      exact hne (hinj ((CompatibleCongruence.mk_eq_mk_iff _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)))
  · rw [IncompRel, not_and_or, not_not, not_not] at hincomp
    have hlt : ∃ u v : P, c.r u v ∧ u < v := by
      rcases hincomp with hle | hle
      · exact ⟨x, y, hxy, lt_of_le_of_ne hle hne⟩
      · exact ⟨y, x, c.symm hxy, lt_of_le_of_ne hle hne.symm⟩
    rcases hlt with ⟨u, v, huv, huv_lt⟩
    obtain ⟨q, ⟨huq, hqv⟩, hmin⟩ :=
      exists_minimal_of_wellFoundedLT (fun z : P ↦ u < z ∧ z ≤ v) ⟨v, huv_lt, le_rfl⟩
    have hcov : u ⋖ q := by
      refine ⟨huq, fun r hur hrq ↦ ?_⟩
      exact not_le_of_gt hrq (hmin ⟨hur, hrq.le.trans hqv⟩ hrq.le)
    have hcuq : c.r u q :=
      (c.ordConnected_classOf u).out' (c.refl u) huv ⟨huq.le, hqv⟩
    have hS := ordConnected_pair_of_covBy_or_incomp (Or.inl hcov)
    refine ⟨CompatibleCongruence.ofOrdConnected {u, q} hS,
      ⟨u, q, Or.inl hcov, rfl⟩, ?_, ?_⟩
    · intro s t hst
      rcases hst with rfl | ⟨hs, ht⟩
      · exact c.refl s
      · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact c.refl _
        · exact hcuq
        · exact c.symm hcuq
        · exact c.refl _
    · intro hinj
      exact huq.ne (hinj ((CompatibleCongruence.mk_eq_mk_iff _).2
        (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)))

private lemma c_mk_le_of_a_mk_le {P : Type*} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y)
    {u v : a.Quotient} (h : u ≤ v) :
    ∀ x y : P, u = a.mk x → v = a.mk y → c.mk x ≤ c.mk y := by
  induction h with
  | single hstep =>
    intro x y hx hy
    rcases hstep with ⟨x', y', hx', hy', hxy⟩
    have hcx : c.mk x = c.mk x' :=
      c.mk_eq_mk_iff.2 (hac _ _ (a.mk_eq_mk_iff.1 (hx.symm.trans hx')))
    have hcy : c.mk y = c.mk y' :=
      c.mk_eq_mk_iff.2 (hac _ _ (a.mk_eq_mk_iff.1 (hy.symm.trans hy')))
    rw [hcx, hcy]
    exact c.mk_le_mk_of_le hxy
  | tail _ hstep ih =>
    intro x y hx hy
    rcases hstep with ⟨x', y', hx', hy', hxy⟩
    obtain ⟨m, hm⟩ := a.surjective_mk _
    have hprev : c.mk x ≤ c.mk m := ih x m hx hm.symm
    have hcx' : c.mk m = c.mk x' :=
      c.mk_eq_mk_iff.2 (hac _ _ (a.mk_eq_mk_iff.1 (hm.trans hx')))
    have hcy' : c.mk y = c.mk y' :=
      c.mk_eq_mk_iff.2 (hac _ _ (a.mk_eq_mk_iff.1 (hy.symm.trans hy')))
    refine hprev.trans ?_
    rw [hcx', hcy']
    exact c.mk_le_mk_of_le hxy

private lemma induced_le_of_c_mk_le {P : Type*} [PartialOrder P]
    (a c : CompatibleCongruence P) {u v : c.Quotient} (h : u ≤ v) :
    ∀ (s' : Setoid a.Quotient),
      (∀ x y : P, s'.r (a.mk x) (a.mk y) ↔ c.r x y) →
      ∀ x y : P, u = c.mk x → v = c.mk y →
        Relation.TransGen (QuotientRel s') (Quotient.mk s' (a.mk x)) (Quotient.mk s' (a.mk y)) := by
  induction h with
  | single hstep =>
    intro s' hs' x y hx hy
    rcases hstep with ⟨x', y', hx', hy', hxy⟩
    have hx_eq : Quotient.mk s' (a.mk x) = Quotient.mk s' (a.mk x') :=
      Quotient.eq.2 ((hs' x x').2 (c.mk_eq_mk_iff.1 (hx.symm.trans hx')))
    have hy_eq : Quotient.mk s' (a.mk y) = Quotient.mk s' (a.mk y') :=
      Quotient.eq.2 ((hs' y y').2 (c.mk_eq_mk_iff.1 (hy.symm.trans hy')))
    rw [hx_eq, hy_eq]
    exact Relation.TransGen.single (quotientRel_of_le s' (a.mk_le_mk_of_le hxy))
  | tail _ hstep ih =>
    intro s' hs' x y hx hy
    rcases hstep with ⟨x', y', hx', hy', hxy⟩
    obtain ⟨m, hm⟩ := c.surjective_mk _
    have hprev := ih s' hs' x m hx hm.symm
    have hx_eq : Quotient.mk s' (a.mk m) = Quotient.mk s' (a.mk x') :=
      Quotient.eq.2 ((hs' m x').2 (c.mk_eq_mk_iff.1 (hm.trans hx')))
    have hy_eq : Quotient.mk s' (a.mk y) = Quotient.mk s' (a.mk y') :=
      Quotient.eq.2 ((hs' y y').2 (c.mk_eq_mk_iff.1 (hy.symm.trans hy')))
    refine hprev.trans ?_
    rw [hx_eq, hy_eq]
    exact Relation.TransGen.single (quotientRel_of_le s' (a.mk_le_mk_of_le hxy))

private def inducedSetoid {P : Type u} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y) :
    Setoid a.Quotient where
  r u v := ∃ x y : P, u = a.mk x ∧ v = a.mk y ∧ c.r x y
  iseqv :=
    ⟨fun u ↦ by
       obtain ⟨x, rfl⟩ := a.surjective_mk u
       exact ⟨x, x, rfl, rfl, c.refl x⟩,
     fun ⟨x, y, hx, hy, hxy⟩ ↦ ⟨y, x, hy, hx, c.symm hxy⟩,
     fun ⟨x, y, hx, hy, hxy⟩ ⟨y', z, hy', hz, hyz⟩ ↦ by
       have hyy' : c.r y y' := hac y y' (a.mk_eq_mk_iff.1 (hy.symm.trans hy'))
       exact ⟨x, z, hx, hz, c.trans hxy (c.trans hyy' hyz)⟩⟩

private lemma inducedSetoid_mk_iff {P : Type u} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y) (x y : P) :
    (inducedSetoid a c hac).r (a.mk x) (a.mk y) ↔ c.r x y := by
  refine ⟨fun ⟨x', y', hx, hy, hxy⟩ ↦ ?_, fun hxy ↦ ⟨x, y, rfl, rfl, hxy⟩⟩
  have hxx' : c.r x x' := hac x x' (a.mk_eq_mk_iff.1 hx)
  have hyy' : c.r y' y := hac y' y (a.mk_eq_mk_iff.1 hy.symm)
  exact c.trans hxx' (c.trans hxy hyy')

private def inducedCompatibleCongruence {P : Type u} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y) :
    CompatibleCongruence a.Quotient where
  toSetoid := inducedSetoid a c hac
  antisymm' u v huv hvu := by
    let s' := inducedSetoid a c hac
    let φ : _root_.Quotient s' → c.Quotient :=
      _root_.Quotient.lift (a.lift c.quotientOrderHom fun x y h ↦ c.mk_eq_mk_iff.2 (hac x y h))
        fun q₁ q₂ hq ↦ by
          obtain ⟨x, rfl⟩ := a.surjective_mk q₁
          obtain ⟨y, rfl⟩ := a.surjective_mk q₂
          exact c.mk_eq_mk_iff.2 ((inducedSetoid_mk_iff a c hac x y).1 hq)
    have hφ_mono : Monotone (φ ∘ _root_.Quotient.mk s') := by
      intro q₁ q₂ hq
      obtain ⟨x, rfl⟩ := a.surjective_mk q₁
      obtain ⟨y, rfl⟩ := a.surjective_mk q₂
      exact c_mk_le_of_a_mk_le a c hac hq x y rfl rfl
    have hle₁ : φ u ≤ φ v := transGen_quotientRel_le_of_monotone φ hφ_mono huv
    have hle₂ : φ v ≤ φ u := transGen_quotientRel_le_of_monotone φ hφ_mono hvu
    obtain ⟨q₁, rfl⟩ := _root_.Quotient.exists_rep u
    obtain ⟨q₂, rfl⟩ := _root_.Quotient.exists_rep v
    obtain ⟨x, rfl⟩ := a.surjective_mk q₁
    obtain ⟨y, rfl⟩ := a.surjective_mk q₂
    exact _root_.Quotient.eq.2
      ((inducedSetoid_mk_iff a c hac x y).2 (c.mk_eq_mk_iff.1 (le_antisymm hle₁ hle₂)))

private lemma inducedCompatibleCongruence_mk_iff {P : Type u} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y) (x y : P) :
    (inducedCompatibleCongruence a c hac).r (a.mk x) (a.mk y) ↔ c.r x y :=
  inducedSetoid_mk_iff a c hac x y

private lemma le_of_induced_le {P : Type u} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y)
    {q₁ q₂ : (inducedCompatibleCongruence a c hac).Quotient}
    (h : q₁ ≤ q₂) :
    ∀ x y : P,
      q₁ = (inducedCompatibleCongruence a c hac).mk (a.mk x) →
      q₂ = (inducedCompatibleCongruence a c hac).mk (a.mk y) →
      c.mk x ≤ c.mk y := by
  let c' := inducedCompatibleCongruence a c hac
  induction h with
  | single hstep =>
    intro x y hx hy
    rcases hstep with ⟨q₁', q₂', hq₁, hq₂, hle⟩
    obtain ⟨x', rfl⟩ := a.surjective_mk q₁'
    obtain ⟨y', rfl⟩ := a.surjective_mk q₂'
    have hx' : c.r x x' :=
      (inducedCompatibleCongruence_mk_iff a c hac x x').1 (c'.mk_eq_mk_iff.1 (hx.symm.trans hq₁))
    have hy' : c.r y y' :=
      (inducedCompatibleCongruence_mk_iff a c hac y y').1 (c'.mk_eq_mk_iff.1 (hy.symm.trans hq₂))
    rw [c.mk_eq_mk_iff.2 hx', c.mk_eq_mk_iff.2 hy']
    exact c_mk_le_of_a_mk_le a c hac hle x' y' rfl rfl
  | tail _ hstep ih =>
    intro x y hx hy
    rcases hstep with ⟨q₁', q₂', hq₁, hq₂, hle⟩
    obtain ⟨x', rfl⟩ := a.surjective_mk q₁'
    obtain ⟨y', rfl⟩ := a.surjective_mk q₂'
    have hprev_le := ih x x' hx hq₁
    have hy' : c.r y y' :=
      (inducedCompatibleCongruence_mk_iff a c hac y y').1 (c'.mk_eq_mk_iff.1 (hy.symm.trans hq₂))
    refine hprev_le.trans ?_
    rw [c.mk_eq_mk_iff.2 hy']
    exact c_mk_le_of_a_mk_le a c hac hle x' y' rfl rfl

private noncomputable def quotientIsoInducedQuotient {P : Type u} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y) :
    c.Quotient ≃o (inducedCompatibleCongruence a c hac).Quotient :=
  let c' := inducedCompatibleCongruence a c hac
  let f : P →o c'.Quotient := c'.quotientOrderHom.comp a.quotientOrderHom
  c.quotientOrderIsoOfQuotient f
    (c'.surjective_mk.comp a.surjective_mk)
    (fun x y ↦ ⟨fun h ↦ le_of_induced_le a c hac h x y rfl rfl,
      fun h ↦ induced_le_of_c_mk_le a c h c'.toSetoid
        (inducedCompatibleCongruence_mk_iff a c hac) x y rfl rfl⟩)

private lemma quotientIsoInducedQuotient_mk {P : Type u} [PartialOrder P]
    (a c : CompatibleCongruence P) (hac : ∀ x y : P, a.r x y → c.r x y) (x : P) :
    quotientIsoInducedQuotient a c hac (c.mk x) =
      (inducedCompatibleCongruence a c hac).mk (a.mk x) := rfl

private theorem exists_atomicQuotientChain_aux :
    ∀ (n : ℕ) (P : Type u) [PartialOrder P] [Fintype P], Fintype.card P ≤ n →
      ∀ c : CompatibleCongruence P,
        ∃ (Q : Type u) (_ : PartialOrder Q) (chain : AtomicQuotientChain P Q)
          (e : c.Quotient ≃o Q), ∀ x : P, e (c.mk x) = chain.toOrderHom x
  | 0, P, _, _, hcard, c => by
    have hempty : IsEmpty P := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 hcard)
    refine ⟨P, inferInstance, .refl P, ?_, fun x ↦ IsEmpty.elim hempty x⟩
    exact
      { toFun := fun q ↦ IsEmpty.elim hempty (Quotient.out q)
        invFun := c.mk
        left_inv := c.ind fun x ↦ IsEmpty.elim hempty x
        right_inv := fun x ↦ IsEmpty.elim hempty x
        map_rel_iff' := by
          intro q₁ q₂
          obtain ⟨x, _⟩ := c.surjective_mk q₁
          exact IsEmpty.elim hempty x }
  | n + 1, P, _, _, hcard, c => by
    classical
    by_cases hdisc : ∀ x y : P, c.r x y → x = y
    · let e : c.Quotient ≃o P :=
        { toFun := _root_.Quotient.lift id hdisc
          invFun := c.mk
          left_inv := c.ind fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro q₁ q₂
            obtain ⟨x, rfl⟩ := c.surjective_mk q₁
            obtain ⟨y, rfl⟩ := c.surjective_mk q₂
            change x ≤ y ↔ c.mk x ≤ c.mk y
            refine ⟨fun h ↦ c.mk_le_mk_of_le h, fun h ↦ ?_⟩
            exact transGen_quotientRel_le_of_monotone (_root_.Quotient.lift id hdisc)
              (fun _ _ hxy ↦ hxy) h }
      exact ⟨P, inferInstance, .refl P, e, fun _ ↦ rfl⟩
    · push Not at hdisc
      rcases hdisc with ⟨x, y, hxy, hne⟩
      obtain ⟨a, ha, hac, hnotinj⟩ := exists_atomic_le_of_ne c hxy hne
      have hfin : Finite a.Quotient := Finite.of_surjective a.mk a.surjective_mk
      let _ : Fintype a.Quotient := Fintype.ofFinite a.Quotient
      have hcard_lt : Fintype.card a.Quotient < Fintype.card P :=
        Fintype.card_lt_of_surjective_not_injective a.mk a.surjective_mk hnotinj
      have hcard_le : Fintype.card a.Quotient ≤ n :=
        Nat.lt_succ_iff.1 (lt_of_lt_of_le hcard_lt hcard)
      let c' := inducedCompatibleCongruence a c hac
      obtain ⟨Q, hQ, rest, e', he'⟩ :=
        exists_atomicQuotientChain_aux n a.Quotient hcard_le c'
      refine ⟨Q, hQ, .step a ha rest, (quotientIsoInducedQuotient a c hac).trans e', fun z ↦ ?_⟩
      change e' (quotientIsoInducedQuotient a c hac (c.mk z)) = rest.toOrderHom (a.mk z)
      rw [quotientIsoInducedQuotient_mk]
      exact he' (a.mk z)

/-- **Finite atomic decomposition (forward direction)**: on a finite partial order `P`, the
quotient map of any compatible congruence factors up to order isomorphism as a finite composition
of quotients by atomic compatible congruences. -/
theorem CompatibleCongruence.exists_atomicQuotientChain {P : Type u} [PartialOrder P] [Finite P]
    (c : CompatibleCongruence P) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (chain : AtomicQuotientChain P Q)
      (e : c.Quotient ≃o Q), ∀ x : P, e (c.mk x) = chain.toOrderHom x := by
  let _ : Fintype P := Fintype.ofFinite P
  exact exists_atomicQuotientChain_aux (Fintype.card P) P le_rfl c

/-- **Finite atomic decomposition (converse direction)**: any equivalence relation `θ` on a
partial order `P` whose quotient map factors (up to bijection with the target poset of an
`AtomicQuotientChain`) through a finite composition of atomic compatible congruence quotients
is a compatible congruence on `P`. -/
theorem isCompatibleCongruence_of_atomicQuotientChain {P : Type u} [PartialOrder P]
    (θ : Setoid P) {Q : Type u} [PartialOrder Q] (chain : AtomicQuotientChain P Q)
    (e : Quotient θ ≃ Q) (he : ∀ x : P, e (Quotient.mk θ x) = chain.toOrderHom x) :
    IsCompatibleCongruence θ := by
  rw [isCompatibleCongruence_iff_exists_orderHom]
  refine ⟨Q, inferInstance, chain.toOrderHom, ?_⟩
  ext x y
  simp [← he, e.injective.eq_iff, Quotient.eq]

/-- **Sturm–Wille atomic decomposition characterization**: on a finite partial order `P`, an
equivalence relation `θ` is a compatible congruence if and only if its quotient map factors
up to order isomorphism (`Relation.TransGen (QuotientRel θ) x y ↔ e x ≤ e y`) as a finite
composition of quotients by atomic compatible congruences. -/
theorem isCompatibleCongruence_iff_atomicQuotientChain {P : Type u} [PartialOrder P] [Finite P]
    (θ : Setoid P) :
    IsCompatibleCongruence θ ↔
      ∃ (Q : Type u) (_ : PartialOrder Q) (chain : AtomicQuotientChain P Q)
        (e : Quotient θ ≃ Q),
        (∀ x : P, e (Quotient.mk θ x) = chain.toOrderHom x) ∧
        (∀ x y : Quotient θ, Relation.TransGen (QuotientRel θ) x y ↔ e x ≤ e y) := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, _, chain, e, he, _⟩ ↦
    isCompatibleCongruence_of_atomicQuotientChain θ chain e he⟩
  let c := CompatibleCongruence.ofIsCompatibleCongruence θ h
  obtain ⟨Q, hQ, chain, e, he⟩ := c.exists_atomicQuotientChain
  exact ⟨Q, hQ, chain, e.toEquiv, he, fun _ _ ↦ e.le_iff_le.symm⟩

end FiniteDecomposition

/-! ### 5. Sharpness and non-vacuity witnesses -/

section Witnesses

private inductive ThreeChainPoset : Type
  | p₀ | p₁ | p₂
  deriving DecidableEq

private def ThreeChainPoset.toFin : ThreeChainPoset → Fin 3
  | .p₀ => 0
  | .p₁ => 1
  | .p₂ => 2

private theorem ThreeChainPoset.toFin_injective : Function.Injective ThreeChainPoset.toFin
  | .p₀, .p₀, _ => rfl
  | .p₁, .p₁, _ => rfl
  | .p₂, .p₂, _ => rfl

private instance instPartialOrderThreeChainPoset : PartialOrder ThreeChainPoset where
  le x y := (ThreeChainPoset.toFin x).val ≤ (ThreeChainPoset.toFin y).val
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h₁ h₂ :=
    ThreeChainPoset.toFin_injective (Fin.ext (Nat.le_antisymm h₁ h₂))

private def threeChainCycleClass : ThreeChainPoset → Fin 2
  | .p₀ => 0
  | .p₁ => 1
  | .p₂ => 0

private def threeChainCycleSetoid : Setoid ThreeChainPoset :=
  Setoid.ker threeChainCycleClass

/-- Sharpness witness: there exists a finite partial order and an equivalence relation whose
quotient relation fails antisymmetry (and is therefore not a compatible congruence). -/
theorem exists_not_isCompatibleCongruence_quotientRel_refl :
    ∃ (P : Type) (_ : PartialOrder P) (θ : Setoid P), ¬ IsCompatibleCongruence θ := by
  refine ⟨ThreeChainPoset, instPartialOrderThreeChainPoset, threeChainCycleSetoid, fun h ↦ ?_⟩
  have h02 : threeChainCycleSetoid .p₀ .p₂ := rfl
  have h01_le : (ThreeChainPoset.p₀ : ThreeChainPoset) ≤ .p₁ := by decide
  have h12_le : (ThreeChainPoset.p₁ : ThreeChainPoset) ≤ .p₂ := by decide
  have h01 : Relation.TransGen (QuotientRel threeChainCycleSetoid)
      (Quotient.mk threeChainCycleSetoid .p₀) (Quotient.mk threeChainCycleSetoid .p₁) :=
    Relation.TransGen.single (quotientRel_of_le threeChainCycleSetoid h01_le)
  have h10 : Relation.TransGen (QuotientRel threeChainCycleSetoid)
      (Quotient.mk threeChainCycleSetoid .p₁) (Quotient.mk threeChainCycleSetoid .p₀) :=
    Relation.TransGen.single ⟨.p₁, .p₂, rfl, Quotient.eq.2 h02, h12_le⟩
  have heq : Quotient.mk threeChainCycleSetoid .p₀ = Quotient.mk threeChainCycleSetoid .p₁ :=
    h h01 h10
  have h01_cls : threeChainCycleClass .p₀ = threeChainCycleClass .p₁ := Quotient.eq.1 heq
  exact absurd h01_cls (by decide)

private inductive TwoChainPoset : Type
  | a₀ | a₁ | b₀ | b₁
  deriving DecidableEq

private def twoChainLE : TwoChainPoset → TwoChainPoset → Bool
  | .a₀, .a₀ => true
  | .a₀, .a₁ => true
  | .a₁, .a₁ => true
  | .b₀, .b₀ => true
  | .b₀, .b₁ => true
  | .b₁, .b₁ => true
  | _, _ => false

private instance instPartialOrderTwoChainPoset : PartialOrder TwoChainPoset where
  le x y := twoChainLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

private def mergeMiddleClass : TwoChainPoset → Fin 3
  | .a₀ => 0
  | .a₁ => 1
  | .b₀ => 1
  | .b₁ => 2

private def mergeMiddleSetoid : Setoid TwoChainPoset :=
  Setoid.ker mergeMiddleClass

/-- Witness of non-transitivity of `QuotientRel` before taking transitive closure: there exists a
finite partial order and an equivalence relation `θ` for which `QuotientRel θ` is not transitive. -/
theorem exists_not_transitive_quotientRel :
    ∃ (P : Type) (_ : PartialOrder P) (θ : Setoid P),
      ¬ ∀ x y z : Quotient θ,
        QuotientRel θ x y → QuotientRel θ y z → QuotientRel θ x z := by
  refine ⟨TwoChainPoset, instPartialOrderTwoChainPoset, mergeMiddleSetoid, fun htrans ↦ ?_⟩
  have h12 : mergeMiddleSetoid .a₁ .b₀ := rfl
  have ha01 : (TwoChainPoset.a₀ : TwoChainPoset) ≤ .a₁ := rfl
  have hb01 : (TwoChainPoset.b₀ : TwoChainPoset) ≤ .b₁ := rfl
  have h01 : QuotientRel mergeMiddleSetoid
      (Quotient.mk mergeMiddleSetoid .a₀) (Quotient.mk mergeMiddleSetoid .a₁) :=
    quotientRel_of_le mergeMiddleSetoid ha01
  have h13 : QuotientRel mergeMiddleSetoid
      (Quotient.mk mergeMiddleSetoid .a₁) (Quotient.mk mergeMiddleSetoid .b₁) :=
    ⟨.b₀, .b₁, Quotient.eq.2 h12, rfl, hb01⟩
  rcases htrans _ _ _ h01 h13 with ⟨u, v, ha, hb, hab⟩
  have ha' : mergeMiddleClass .a₀ = mergeMiddleClass u := Quotient.eq.1 ha
  have hb' : mergeMiddleClass .b₁ = mergeMiddleClass v := Quotient.eq.1 hb
  have hab' : twoChainLE u v = true := hab
  cases u <;> cases v <;> simp [mergeMiddleClass, twoChainLE] at ha' hb' hab'

private inductive BipartitePoset : Type
  | a₀ | a₁ | b₀ | b₁
  deriving DecidableEq

private def bipartiteLE : BipartitePoset → BipartitePoset → Bool
  | .a₀, .a₀ => true
  | .a₁, .a₁ => true
  | .b₀, .b₀ => true
  | .b₁, .b₁ => true
  | .a₀, .b₀ => true
  | .a₀, .b₁ => true
  | .a₁, .b₀ => true
  | .a₁, .b₁ => true
  | _, _ => false

private instance instPartialOrderBipartitePoset : PartialOrder BipartitePoset where
  le x y := bipartiteLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

private def convexCycleClass : BipartitePoset → Fin 2
  | .a₀ => 0
  | .b₁ => 0
  | .a₁ => 1
  | .b₀ => 1

private def convexCycleSetoid : Setoid BipartitePoset :=
  Setoid.ker convexCycleClass

/-- Sharpness witness: order-convexity (`Set.OrdConnected`) of all equivalence classes is
necessary but not sufficient for an equivalence relation on a finite partial order to be a
compatible congruence. -/
theorem exists_ordConnected_classes_not_isCompatibleCongruence :
    ∃ (P : Type) (_ : PartialOrder P) (θ : Setoid P),
      (∀ x : P, Set.OrdConnected {y : P | θ x y}) ∧
      ¬ IsCompatibleCongruence θ := by
  refine ⟨BipartitePoset, instPartialOrderBipartitePoset, convexCycleSetoid, ?_, ?_⟩
  · intro x
    refine ⟨fun a ha b hb z hz ↦ ?_⟩
    have ha' : convexCycleClass x = convexCycleClass a := ha
    have hb' : convexCycleClass x = convexCycleClass b := hb
    have haz : bipartiteLE a z = true := hz.1
    have hzb : bipartiteLE z b = true := hz.2
    change convexCycleClass x = convexCycleClass z
    cases x <;> cases a <;> cases b <;> cases z <;>
      simp [convexCycleClass, bipartiteLE] at ha' hb' haz hzb ⊢
  · intro hcompat
    have h21 : convexCycleSetoid .b₀ .a₁ := rfl
    have h30 : convexCycleSetoid .b₁ .a₀ := rfl
    have hab0 : (BipartitePoset.a₀ : BipartitePoset) ≤ .b₀ := rfl
    have hab1 : (BipartitePoset.a₁ : BipartitePoset) ≤ .b₁ := rfl
    have h01 : Relation.TransGen (QuotientRel convexCycleSetoid)
        (Quotient.mk convexCycleSetoid .a₀) (Quotient.mk convexCycleSetoid .a₁) :=
      Relation.TransGen.single ⟨.a₀, .b₀, rfl, Quotient.eq.2 h21, hab0⟩
    have h10 : Relation.TransGen (QuotientRel convexCycleSetoid)
        (Quotient.mk convexCycleSetoid .a₁) (Quotient.mk convexCycleSetoid .a₀) :=
      Relation.TransGen.single ⟨.a₁, .b₁, rfl, Quotient.eq.2 h30, hab1⟩
    have heq := hcompat h01 h10
    have h01_cls : convexCycleClass .a₀ = convexCycleClass .a₁ := Quotient.eq.1 heq
    exact absurd h01_cls (by decide)

end Witnesses

end Order
