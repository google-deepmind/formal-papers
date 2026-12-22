module

public import PaperLib.Order.BooleanAlgebra.Atomic
public import PaperLib.Order.BooleanAlgebra.Sikorski
public import Mathlib.Topology.Sets.Closeds

import PaperLib.Logic.NonClassical.EsakiaDuality
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Atoms.Finite

/-!
# Free Boolean Algebras, Cantor Cubes, and Cantor–Huntington Atomless Categoricity

This module constructs free Boolean algebras modulo truth-table equivalence, establishes their
universal property and Cantor-cube clopen realization `κ → Bool`, and proves Sikorski–Huntington
one-step finite extension and Cantor–Huntington countable atomless categoricity (`A ≃o B`).
For the exact bridge relating order-theoretic atomlessness `BooleanAlgebra.IsAtomless` on a measure
algebra to intrinsic measure-theoretic atomlessness `MeasureTheory.IsAtomless`, see
`MeasureTheory.isAtomless_iff_isSemifinite_and_measureAlgebra` in
`PaperLib.MeasureTheory.Measure.MeasureAlgebra`.

## Main declarations

- `FreeBooleanAlgebra.Term`, `FreeBooleanAlgebra.termSetoid`, `FreeBooleanAlgebra`,
  `FreeBooleanAlgebra.of`, `BooleanAlgebra.IsAtomless`: propositional Boolean terms, truth-table
  congruence, the free Boolean algebra quotient, its generator map, and atomless Boolean algebras.
- `FreeBooleanAlgebra.lift`, `FreeBooleanAlgebra.hom_ext`, `FreeBooleanAlgebra.map`: universal
  mapping equivalence `(κ → B) ≃ BoundedLatticeHom (FreeBooleanAlgebra κ) B` and functoriality.
- `FreeBooleanAlgebra.truthSetHom`, `FreeBooleanAlgebra.clopensOrderIso`,
  `FreeBooleanAlgebra.isIndepFamily_of`, `FreeBooleanAlgebra.setOrderIso`,
  `FreeBooleanAlgebra.natCard_eq`, `FreeBooleanAlgebra.instIsAtomless`: Cantor-cube clopen
  isomorphism, generator independence, `2 ^ (2 ^ |κ|)` finite size, and infinite atomlessness.
- `BooleanAlgebra.isAtomless_iff_isEmpty_atom`, `BooleanAlgebra.isAtomless_iff_exists_disjoint_sup`,
  `BooleanAlgebra.exists_adjoin_orderIso_extension`, `BooleanAlgebra.cantorHuntingtonOrderIso`,
  `BooleanAlgebra.orderIsoFreeNat`: atomless characterizations, Sikorski–Huntington one-step finite
  extension, and Cantor–Huntington countable categoricity.

## References

* Tommaso Flaminio, Angelo Gilio, Lluis Godo, Giuseppe Sanfilippo, *Compound conditionals as
  random quantities and Boolean algebras*, arXiv:2204.14131 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### Atomless Boolean algebras and basic characterizations -/

namespace BooleanAlgebra
/-- A Boolean algebra `B` is **atomless** if every nonzero element `⊥ < a` strictly bounds another
nonzero element `⊥ < b < a`. -/
class IsAtomless (B : Type*) [BooleanAlgebra B] : Prop where
  /-- Every positive element strictly dominates a smaller positive element. -/
  exists_lt_lt : ∀ a : B, ⊥ < a → ∃ b : B, ⊥ < b ∧ b < a

/-- Definitional characterization of `BooleanAlgebra.IsAtomless`. -/
@[simp, grind =] theorem isAtomless_iff {B : Type*} [BooleanAlgebra B] :
    IsAtomless B ↔ ∀ a : B, ⊥ < a → ∃ b : B, ⊥ < b ∧ b < a :=
  ⟨fun h ↦ h.exists_lt_lt, fun h ↦ ⟨h⟩⟩

section AtomlessCharacterizations
variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- In an atomless Boolean algebra, no element is an atom. -/
theorem IsAtomless.not_isAtom [IsAtomless B] {a : B} (ha : IsAtom a) : False := by
  obtain ⟨b, hb0, hba⟩ := IsAtomless.exists_lt_lt a ha.bot_lt; exact hb0.ne' (ha.2 b hba)

/-- A Boolean algebra `B` is atomless iff its subtype `{a : B // IsAtom a}` of atoms is empty. -/
theorem isAtomless_iff_isEmpty_atom : IsAtomless B ↔ IsEmpty {a : B // IsAtom a} := by
  refine ⟨fun _ ↦ ⟨fun a ↦ IsAtomless.not_isAtom a.property⟩, fun h ↦ ⟨fun a ha ↦ ?_⟩⟩
  by_contra hno
  exact h.false ⟨a, ha.ne', fun b hba ↦ by_contra fun hb0 ↦ hno ⟨b, bot_lt_iff_ne_bot.mpr hb0, hba⟩⟩

/-- A Boolean algebra `B` is atomless if and only if `{a : B | IsAtom a} = ∅`. -/
theorem isAtomless_iff_setOf_isAtom_eq_empty : IsAtomless B ↔ {a : B | IsAtom a} = ∅ := by
  rw [isAtomless_iff_isEmpty_atom, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h a ha ↦ h.false ⟨a, ha⟩, fun h ↦ ⟨fun a ↦ h a.val a.property⟩⟩

/-- **Atomless splitting characterization**: `B` is atomless if and only if every `a > ⊥` splits
as `b ⊔ c = a` for disjoint elements `b, c > ⊥`. -/
theorem isAtomless_iff_exists_disjoint_sup :
    IsAtomless B ↔ ∀ a : B, ⊥ < a → ∃ b c : B, Disjoint b c ∧ ⊥ < b ∧ ⊥ < c ∧ b ⊔ c = a := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ ⟨fun a ha ↦ ?_⟩⟩
  · obtain ⟨b, hb0, hba⟩ := h.exists_lt_lt a ha
    exact ⟨b, a \ b, disjoint_sdiff_self_right, hb0,
      bot_lt_iff_ne_bot.mpr fun hbot ↦ hba.not_ge (sdiff_eq_bot_iff.mp hbot),
      sup_sdiff_cancel_right hba.le⟩
  · obtain ⟨b, c, hbc, hb0, hc0, rfl⟩ := h a ha
    exact ⟨b, hb0, lt_of_le_of_ne le_sup_left fun hba ↦
      hc0.ne' (hbc.symm.eq_bot_of_le (le_sup_right.trans hba.symm.le))⟩

/-- Atomlessness is invariant across order isomorphisms `e : A ≃o B`. -/
theorem _root_.OrderIso.isAtomless_iff (e : A ≃o B) : IsAtomless A ↔ IsAtomless B := by
  rw [isAtomless_iff_isEmpty_atom, isAtomless_iff_isEmpty_atom]
  exact (orderIsoAtomEquiv e).isEmpty_congr

/-- Every nontrivial atomless Boolean algebra is infinite. -/
instance IsAtomless.instInfinite [IsAtomless B] [Nontrivial B] : Infinite B := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  obtain ⟨a, ha⟩ := IsAtomic.exists_atom (α := B); exact IsAtomless.not_isAtom ha

/-- The two-element Boolean algebra `Bool` is not atomless (`true` is an atom). -/
theorem not_isAtomless_bool : ¬ IsAtomless Bool := fun h ↦ by
  obtain ⟨b, hb0, hbt⟩ := h.exists_lt_lt true (by decide)
  cases b; exacts [hb0.ne rfl, hbt.ne rfl]
end AtomlessCharacterizations
end BooleanAlgebra

/-! ### Propositional Boolean terms and the free Boolean algebra -/

namespace FreeBooleanAlgebra
/-- Inductive syntax `Term κ` of propositional Boolean formulas over generator variables `κ`. -/
inductive Term (κ : Type*) where
  /-- Generator variable `var i`. -/
  | var : κ → Term κ
  /-- Propositional bottom constant `⊥`. -/
  | bot : Term κ
  /-- Propositional top constant `⊤`. -/
  | top : Term κ
  /-- Binary conjunction / meet. -/
  | inf : Term κ → Term κ → Term κ
  /-- Binary disjunction / join. -/
  | sup : Term κ → Term κ → Term κ
  /-- Unary Boolean negation / complement. -/
  | compl : Term κ → Term κ

namespace Term
section EvalAndVars
variable {κ : Type*}

/-- Recursive truth-table evaluation of `Term κ` in `Bool` under an assignment `σ : κ → Bool`. -/
def eval (σ : κ → Bool) : Term κ → Bool
  | .var i => σ i | .bot => false | .top => true
  | .inf t₁ t₂ => eval σ t₁ && eval σ t₂ | .sup t₁ t₂ => eval σ t₁ || eval σ t₂
  | .compl t => !(eval σ t)

lemma eval_def (σ : κ → Bool) (t : Term κ) :
    t.eval σ = Term.casesOn t σ false true (fun a b ↦ a.eval σ && b.eval σ)
      (fun a b ↦ a.eval σ || b.eval σ) (fun a ↦ !(a.eval σ)) := by cases t <;> rfl

@[simp, grind =] theorem eval_var (σ : κ → Bool) (i : κ) : (Term.var i).eval σ = σ i := rfl

@[simp, grind =] theorem eval_bot (σ : κ → Bool) : (Term.bot : Term κ).eval σ = false := rfl

@[simp, grind =] theorem eval_top (σ : κ → Bool) : (Term.top : Term κ).eval σ = true := rfl

@[simp, grind =] theorem eval_inf (σ : κ → Bool) (t₁ t₂ : Term κ) :
    (Term.inf t₁ t₂).eval σ = (t₁.eval σ && t₂.eval σ) := rfl

@[simp, grind =] theorem eval_sup (σ : κ → Bool) (t₁ t₂ : Term κ) :
    (Term.sup t₁ t₂).eval σ = (t₁.eval σ || t₂.eval σ) := rfl

@[simp, grind =] theorem eval_compl (σ : κ → Bool) (t : Term κ) :
    (Term.compl t).eval σ = !(t.eval σ) := rfl

/-- Recursive evaluation of `Term κ` in an arbitrary Boolean algebra `B` along `v : κ → B`. -/
def evalBA {B : Type*} [BooleanAlgebra B] (v : κ → B) : Term κ → B
  | .var i => v i | .bot => ⊥ | .top => ⊤
  | .inf t₁ t₂ => evalBA v t₁ ⊓ evalBA v t₂ | .sup t₁ t₂ => evalBA v t₁ ⊔ evalBA v t₂
  | .compl t => (evalBA v t)ᶜ

lemma evalBA_def {B : Type*} [BooleanAlgebra B] (v : κ → B) (t : Term κ) :
    t.evalBA v = Term.casesOn t v ⊥ ⊤ (fun a b ↦ a.evalBA v ⊓ b.evalBA v)
      (fun a b ↦ a.evalBA v ⊔ b.evalBA v) (fun a ↦ (a.evalBA v)ᶜ) := by cases t <;> rfl

@[simp, grind =] theorem evalBA_var {B : Type*} [BooleanAlgebra B] (v : κ → B) (i : κ) :
    (Term.var i).evalBA v = v i := rfl

@[simp, grind =] theorem evalBA_bot {B : Type*} [BooleanAlgebra B] (v : κ → B) :
    (Term.bot : Term κ).evalBA v = ⊥ := rfl

@[simp, grind =] theorem evalBA_top {B : Type*} [BooleanAlgebra B] (v : κ → B) :
    (Term.top : Term κ).evalBA v = ⊤ := rfl

@[simp, grind =] theorem evalBA_inf {B : Type*} [BooleanAlgebra B] (v : κ → B) (t₁ t₂ : Term κ) :
    (Term.inf t₁ t₂).evalBA v = t₁.evalBA v ⊓ t₂.evalBA v := rfl

@[simp, grind =] theorem evalBA_sup {B : Type*} [BooleanAlgebra B] (v : κ → B) (t₁ t₂ : Term κ) :
    (Term.sup t₁ t₂).evalBA v = t₁.evalBA v ⊔ t₂.evalBA v := rfl

@[simp, grind =] theorem evalBA_compl {B : Type*} [BooleanAlgebra B] (v : κ → B) (t : Term κ) :
    (Term.compl t).evalBA v = (t.evalBA v)ᶜ := rfl

/-- Bounded lattice homomorphisms commute with `Term.evalBA`. -/
theorem map_evalBA {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) (v : κ → A) (t : Term κ) : f (t.evalBA v) = t.evalBA (f ∘ v) := by
  induction t with
  | var _ => rfl | bot => exact map_bot f | top => exact map_top f
  | inf _ _ ih₁ ih₂ => rw [evalBA_inf, evalBA_inf, map_inf, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => rw [evalBA_sup, evalBA_sup, map_sup, ih₁, ih₂]
  | compl _ ih => rw [evalBA_compl, evalBA_compl, map_compl', ih]

/-- Finite set of generator variables occurring syntactically in a Boolean term `t : Term κ`. -/
noncomputable def vars : Term κ → Finset κ
  | .var i => {i} | .bot | .top => ∅
  | .inf t₁ t₂ | .sup t₁ t₂ => by classical exact vars t₁ ∪ vars t₂
  | .compl t => vars t

@[simp, grind =] theorem vars_var (i : κ) : (Term.var i).vars = {i} := rfl

@[simp, grind =] theorem vars_bot : (Term.bot : Term κ).vars = ∅ := rfl

@[simp, grind =] theorem vars_top : (Term.top : Term κ).vars = ∅ := rfl

@[simp, grind =] theorem vars_compl (t : Term κ) : (Term.compl t).vars = t.vars := rfl

/-- A variable occurs in `Term.inf t₁ t₂` if and only if it occurs in `t₁` or `t₂`. -/
lemma mem_vars_inf {t₁ t₂ : Term κ} {i : κ} :
    i ∈ (Term.inf t₁ t₂).vars ↔ i ∈ t₁.vars ∨ i ∈ t₂.vars := by
  classical change i ∈ t₁.vars ∪ t₂.vars ↔ _; exact Finset.mem_union

/-- A variable occurs in `Term.sup t₁ t₂` if and only if it occurs in `t₁` or `t₂`. -/
lemma mem_vars_sup {t₁ t₂ : Term κ} {i : κ} :
    i ∈ (Term.sup t₁ t₂).vars ↔ i ∈ t₁.vars ∨ i ∈ t₂.vars := by
  classical change i ∈ t₁.vars ∪ t₂.vars ↔ _; exact Finset.mem_union

/-- **Coincidence lemma**: `t.eval σ` depends only on the restriction of `σ` to `t.vars`. -/
theorem eval_congr {t : Term κ} {σ₁ σ₂ : κ → Bool} (h : ∀ i ∈ t.vars, σ₁ i = σ₂ i) :
    t.eval σ₁ = t.eval σ₂ := by
  induction t with
  | var i => exact h i (Finset.mem_singleton_self i) | bot | top => rfl
  | inf _ _ ih₁ ih₂ =>
    rw [eval_inf, eval_inf, ih₁ fun i hi ↦ h i (mem_vars_inf.mpr (Or.inl hi)),
      ih₂ fun i hi ↦ h i (mem_vars_inf.mpr (Or.inr hi))]
  | sup _ _ ih₁ ih₂ =>
    rw [eval_sup, eval_sup, ih₁ fun i hi ↦ h i (mem_vars_sup.mpr (Or.inl hi)),
      ih₂ fun i hi ↦ h i (mem_vars_sup.mpr (Or.inr hi))]
  | compl _ ih => rw [eval_compl, eval_compl, ih h]
end EvalAndVars

section Countable
private def encodeList {κ : Type*} : Term κ → List (κ ⊕ Fin 5)
  | .var i => [.inl i] | .bot => [.inr 0] | .top => [.inr 1]
  | .inf t₁ t₂ => .inr 2 :: (encodeList t₁ ++ encodeList t₂)
  | .sup t₁ t₂ => .inr 3 :: (encodeList t₁ ++ encodeList t₂)
  | .compl t => .inr 4 :: encodeList t

private lemma encodeList_append_inj {κ : Type*} (t₁ : Term κ) :
    ∀ (t₂ : Term κ) (r₁ r₂ : List (κ ⊕ Fin 5)),
      encodeList t₁ ++ r₁ = encodeList t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  induction t₁ with
  | var _ | bot | top => intro t₂ _ _ h; cases t₂ <;> simp only [encodeList, List.cons_append,
      List.nil_append, List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.isValue, Fin.reduceEq,
      reduceCtorEq, false_and, true_and, var.injEq] at h ⊢; exact h
  | inf a₁ b₁ iha ihb =>
    rintro (_ | _ | _ | ⟨a₂, b₂⟩ | _ | _) r₁ r₂ h <;> try (simp [encodeList] at h; done)
    have h' : encodeList a₁ ++ (encodeList b₁ ++ r₁) = encodeList a₂ ++ (encodeList b₂ ++ r₂) := by
      simpa [encodeList, List.append_assoc] using h
    obtain ⟨rfl, h''⟩ := iha _ _ _ h'; obtain ⟨rfl, rfl⟩ := ihb _ _ _ h''; exact ⟨rfl, rfl⟩
  | sup a₁ b₁ iha ihb =>
    rintro (_ | _ | _ | _ | ⟨a₂, b₂⟩ | _) r₁ r₂ h <;> try (simp [encodeList] at h; done)
    have h' : encodeList a₁ ++ (encodeList b₁ ++ r₁) = encodeList a₂ ++ (encodeList b₂ ++ r₂) := by
      simpa [encodeList, List.append_assoc] using h
    obtain ⟨rfl, h''⟩ := iha _ _ _ h'; obtain ⟨rfl, rfl⟩ := ihb _ _ _ h''; exact ⟨rfl, rfl⟩
  | compl a₁ ih =>
    rintro (_ | _ | _ | _ | _ | a₂) r₁ r₂ h <;> try (simp [encodeList] at h; done)
    obtain ⟨rfl, rfl⟩ := ih a₂ r₁ r₂ (by simpa [encodeList] using h); exact ⟨rfl, rfl⟩

/-- Over a countable generator type `κ`, the inductive algebra `Term κ` is countable. -/
instance instCountable (κ : Type*) [Countable κ] : Countable (Term κ) :=
  Function.Injective.countable (f := encodeList (κ := κ)) fun t₁ t₂ h ↦
    (encodeList_append_inj t₁ t₂ [] [] (by simpa using h)).1
end Countable
end Term

/-- Semantic truth-table equivalence on `Term κ`: `t₁ ≈ t₂` when `t₁.eval σ = t₂.eval σ` for all
`σ : κ → Bool`. -/
def termSetoid (κ : Type*) : Setoid (Term κ) where
  r t₁ t₂ := ∀ σ : κ → Bool, t₁.eval σ = t₂.eval σ
  iseqv := ⟨fun _ _ ↦ rfl, fun h σ ↦ (h σ).symm, fun h₁ h₂ σ ↦ (h₁ σ).trans (h₂ σ)⟩

lemma termSetoid_def (κ : Type*) :
    termSetoid κ = ⟨fun t₁ t₂ ↦ ∀ σ : κ → Bool, t₁.eval σ = t₂.eval σ,
      ⟨fun _ _ ↦ rfl, fun h σ ↦ (h σ).symm, fun h₁ h₂ σ ↦ (h₁ σ).trans (h₂ σ)⟩⟩ := rfl

@[simp, grind =] theorem termSetoid_rel {κ : Type*} {t₁ t₂ : Term κ} :
    (termSetoid κ).r t₁ t₂ ↔ ∀ σ : κ → Bool, t₁.eval σ = t₂.eval σ := Iff.rfl
end FreeBooleanAlgebra

/-- The **free Boolean algebra** `FreeBooleanAlgebra κ` on a generator type `κ`, constructed as the
quotient of propositional Boolean terms `FreeBooleanAlgebra.Term κ` modulo semantic truth-table
equivalence `FreeBooleanAlgebra.termSetoid κ`. -/
def FreeBooleanAlgebra (κ : Type*) : Type _ := Quotient (FreeBooleanAlgebra.termSetoid κ)

namespace FreeBooleanAlgebra
section StructureAndGenerators
variable {κ : Type*}

/-- Projection of a Boolean term `t : Term κ` to its equivalence class in `FreeBooleanAlgebra κ`. -/
def mk (t : Term κ) : FreeBooleanAlgebra κ := Quotient.mk (termSetoid κ) t

lemma mk_def (t : Term κ) : mk t = Quotient.mk (termSetoid κ) t := rfl

/-- The quotient projection `FreeBooleanAlgebra.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (κ := κ)) := Quotient.mk_surjective

/-- Two Boolean terms represent the same element of `FreeBooleanAlgebra κ` iff they have equal
truth tables. -/
theorem mk_eq_mk {t₁ t₂ : Term κ} : mk t₁ = mk t₂ ↔ ∀ σ : κ → Bool, t₁.eval σ = t₂.eval σ :=
  Quotient.eq (r := termSetoid κ)

/-- Canonical generator map `of : κ → FreeBooleanAlgebra κ` sending `i ↦ [var i]`. -/
def of (i : κ) : FreeBooleanAlgebra κ := mk (.var i)

lemma of_def (i : κ) : of i = mk (.var i) := rfl

/-- Truth-table evaluation of an element of `FreeBooleanAlgebra κ` at `σ : κ → Bool`. -/
def eval (σ : κ → Bool) : FreeBooleanAlgebra κ → Bool :=
  Quotient.lift (s := termSetoid κ) (fun t : Term κ ↦ t.eval σ) (fun _ _ h ↦ h σ)

lemma eval_def (σ : κ → Bool) (x : FreeBooleanAlgebra κ) :
    eval σ x = Quotient.lift (s := termSetoid κ) (fun t : Term κ ↦ t.eval σ) (fun _ _ h ↦ h σ) x :=
  rfl

@[simp, grind =] theorem eval_mk (σ : κ → Bool) (t : Term κ) : eval σ (mk t) = t.eval σ := rfl

@[simp, grind =] theorem eval_of (σ : κ → Bool) (i : κ) : eval σ (of i) = σ i := rfl

/-- Truth-table extensionality for elements of `FreeBooleanAlgebra κ`. -/
@[ext] theorem ext {x y : FreeBooleanAlgebra κ} (h : ∀ σ : κ → Bool, eval σ x = eval σ y) :
    x = y := by
  obtain ⟨t₁, rfl⟩ := mk_surjective x; obtain ⟨t₂, rfl⟩ := mk_surjective y; exact mk_eq_mk.mpr h

/-- Pointwise partial order on `FreeBooleanAlgebra κ` induced by truth-table evaluation. -/
instance instPartialOrder : PartialOrder (FreeBooleanAlgebra κ) :=
  PartialOrder.lift (fun x (σ : κ → Bool) ↦ eval σ x) (fun _ _ h ↦ ext (congrFun h))

@[simp, grind =] theorem le_iff_forall_eval {x y : FreeBooleanAlgebra κ} :
    x ≤ y ↔ ∀ σ : κ → Bool, eval σ x ≤ eval σ y := Iff.rfl

/-- Bottom element `[bot]` of `FreeBooleanAlgebra κ`. -/
instance instBot : Bot (FreeBooleanAlgebra κ) where bot := mk .bot

/-- Top element `[top]` of `FreeBooleanAlgebra κ`. -/
instance instTop : Top (FreeBooleanAlgebra κ) where top := mk .top

/-- Binary join on `FreeBooleanAlgebra κ`. -/
instance instSup : Max (FreeBooleanAlgebra κ) where
  max := Quotient.map₂ (sa := termSetoid κ) (sb := termSetoid κ) (sc := termSetoid κ) Term.sup
    fun _ _ h₁ _ _ h₂ σ ↦ by simp [h₁ σ, h₂ σ]

/-- Binary meet on `FreeBooleanAlgebra κ`. -/
instance instInf : Min (FreeBooleanAlgebra κ) where
  min := Quotient.map₂ (sa := termSetoid κ) (sb := termSetoid κ) (sc := termSetoid κ) Term.inf
    fun _ _ h₁ _ _ h₂ σ ↦ by simp [h₁ σ, h₂ σ]

/-- Unary complement on `FreeBooleanAlgebra κ`. -/
instance instCompl : Compl (FreeBooleanAlgebra κ) where
  compl := Quotient.map (sa := termSetoid κ) (sb := termSetoid κ) Term.compl
    fun _ _ h σ ↦ by simp [h σ]

/-- Relative difference `x ⊓ yᶜ` on `FreeBooleanAlgebra κ`. -/
instance instSDiff : SDiff (FreeBooleanAlgebra κ) where sdiff x y := x ⊓ yᶜ

/-- Heyting implication `y ⊔ xᶜ` on `FreeBooleanAlgebra κ`. -/
instance instHImp : HImp (FreeBooleanAlgebra κ) where himp x y := y ⊔ xᶜ

@[simp, grind =] theorem mk_bot : mk (Term.bot : Term κ) = ⊥ := rfl

@[simp, grind =] theorem mk_top : mk (Term.top : Term κ) = ⊤ := rfl

@[simp, grind =] theorem mk_sup (t₁ t₂ : Term κ) : mk (.sup t₁ t₂) = mk t₁ ⊔ mk t₂ := rfl

@[simp, grind =] theorem mk_inf (t₁ t₂ : Term κ) : mk (.inf t₁ t₂) = mk t₁ ⊓ mk t₂ := rfl

@[simp, grind =] theorem mk_compl (t : Term κ) : mk (.compl t) = (mk t)ᶜ := rfl

/-- Canonical `BooleanAlgebra` structure on `FreeBooleanAlgebra κ`, transferred along injective
pointwise truth-table evaluation into `κ → Bool`. -/
instance instBooleanAlgebra : BooleanAlgebra (FreeBooleanAlgebra κ) :=
  Function.Injective.booleanAlgebra (fun x (σ : κ → Bool) ↦ eval σ x)
    (fun _ _ h ↦ ext (congrFun h)) Iff.rfl Iff.rfl
    (fun x y ↦ funext fun σ ↦ by
      obtain ⟨t₁, rfl⟩ := mk_surjective x; obtain ⟨t₂, rfl⟩ := mk_surjective y
      change (t₁.eval σ || t₂.eval σ) = max (t₁.eval σ) (t₂.eval σ)
      cases t₁.eval σ <;> cases t₂.eval σ <;> rfl)
    (fun x y ↦ funext fun σ ↦ by
      obtain ⟨t₁, rfl⟩ := mk_surjective x; obtain ⟨t₂, rfl⟩ := mk_surjective y
      change (t₁.eval σ && t₂.eval σ) = min (t₁.eval σ) (t₂.eval σ)
      cases t₁.eval σ <;> cases t₂.eval σ <;> rfl)
    (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
    (fun x ↦ funext fun σ ↦ by
      obtain ⟨t, rfl⟩ := mk_surjective x
      rw [Pi.compl_apply, ← mk_compl, eval_mk, eval_mk, Term.eval_compl]; cases t.eval σ <;> rfl)
    (fun x y ↦ funext fun σ ↦ by
      obtain ⟨t₁, rfl⟩ := mk_surjective x; obtain ⟨t₂, rfl⟩ := mk_surjective y
      change (t₁.eval σ && !(t₂.eval σ)) = t₁.eval σ \ t₂.eval σ
      cases t₁.eval σ <;> cases t₂.eval σ <;> rfl)
    (fun x y ↦ funext fun σ ↦ by
      obtain ⟨t₁, rfl⟩ := mk_surjective x; obtain ⟨t₂, rfl⟩ := mk_surjective y
      change (t₂.eval σ || !(t₁.eval σ)) = t₁.eval σ ⇨ t₂.eval σ
      cases t₁.eval σ <;> cases t₂.eval σ <;> rfl)

@[simp, grind =] theorem eval_bot (σ : κ → Bool) : eval σ (⊥ : FreeBooleanAlgebra κ) = false := rfl

@[simp, grind =] theorem eval_top (σ : κ → Bool) : eval σ (⊤ : FreeBooleanAlgebra κ) = true := rfl

@[simp, grind =] theorem eval_sup (σ : κ → Bool) (x y : FreeBooleanAlgebra κ) :
    eval σ (x ⊔ y) = (eval σ x || eval σ y) := by induction x, y using Quotient.ind₂; rfl

@[simp, grind =] theorem eval_inf (σ : κ → Bool) (x y : FreeBooleanAlgebra κ) :
    eval σ (x ⊓ y) = (eval σ x && eval σ y) := by induction x, y using Quotient.ind₂; rfl

@[simp, grind =] theorem eval_compl (σ : κ → Bool) (x : FreeBooleanAlgebra κ) :
    eval σ xᶜ = !(eval σ x) := by obtain ⟨t, rfl⟩ := mk_surjective x; rfl

/-- `FreeBooleanAlgebra κ` is nontrivial (`⊥ ≠ ⊤`) for every generator type `κ`, witnessed by the
constant-`false` assignment. -/
instance instNontrivial : Nontrivial (FreeBooleanAlgebra κ) :=
  ⟨⟨⊥, ⊤, fun h ↦ Bool.false_ne_true (congrArg (eval fun _ ↦ false) h)⟩⟩

/-- Inhabited instance on `FreeBooleanAlgebra κ` via `⊥`. -/
instance instInhabited : Inhabited (FreeBooleanAlgebra κ) := ⟨⊥⟩

/-- Over a countable generator type `κ`, `FreeBooleanAlgebra κ` is countable. -/
instance instCountable [Countable κ] : Countable (FreeBooleanAlgebra κ) := mk_surjective.countable

@[simp, grind =] theorem evalBA_of_eq_mk (t : Term κ) : t.evalBA of = mk t := by
  induction t with
  | var _ => rfl | bot => exact mk_bot.symm | top => exact mk_top.symm
  | inf _ _ ih₁ ih₂ => exact (congrArg₂ (· ⊓ ·) ih₁ ih₂).trans (mk_inf _ _).symm
  | sup _ _ ih₁ ih₂ => exact (congrArg₂ (· ⊔ ·) ih₁ ih₂).trans (mk_sup _ _).symm
  | compl _ ih => exact (congrArg Compl.compl ih).trans (mk_compl _).symm
end StructureAndGenerators

/-! ### Universal mapping property and covariant functoriality -/

section UniversalAndFunctorial
variable {κ κ' κ'' B : Type*} [BooleanAlgebra B]
private lemma mem_prime_evalBA_iff (v : κ → B) (P : Order.PFilter B) [P.IsPrime] (t : Term κ) :
    t.evalBA v ∈ P ↔
      t.eval (fun i ↦ @decide (v i ∈ P) (Classical.propDecidable (v i ∈ P))) = true := by
  induction t with
  | var i =>
    change v i ∈ P ↔ @decide (v i ∈ P) (Classical.propDecidable (v i ∈ P)) = true
    exact (@decide_eq_true_iff (v i ∈ P) (Classical.propDecidable _)).symm
  | bot => simp [P.bot_notMem] | top => simp [P.top_mem]
  | inf _ _ ih₁ ih₂ => simp [P.inf_mem_iff, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => simp [Order.PFilter.sup_mem_iff, ih₁, ih₂]
  | compl _ ih =>
    rw [Term.evalBA_compl, Order.PFilter.compl_mem_iff_notMem, ih, Term.eval_compl,
      Bool.not_eq_true', Bool.not_eq_true]

private lemma evalBA_congr_of_termSetoid (v : κ → B) {t₁ t₂ : Term κ}
    (h : ∀ σ : κ → Bool, t₁.eval σ = t₂.eval σ) : t₁.evalBA v = t₂.evalBA v :=
  le_antisymm
    (Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P _ hp ↦ by
      rw [mem_prime_evalBA_iff v P] at hp ⊢; rwa [← h])
    (Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P _ hp ↦ by
      rw [mem_prime_evalBA_iff v P] at hp ⊢; rwa [h])

/-- Uniqueness / extensionality of bounded lattice homomorphisms out of `FreeBooleanAlgebra κ`:
two homomorphisms agreeing on all generators `of i` are equal. -/
theorem hom_ext {f g : BoundedLatticeHom (FreeBooleanAlgebra κ) B}
    (h : ∀ i : κ, f (of i) = g (of i)) : f = g := by
  ext x; obtain ⟨t, rfl⟩ := mk_surjective x
  rw [← evalBA_of_eq_mk, Term.map_evalBA, Term.map_evalBA]; congr 1; exact funext h

/-- **Universal mapping property of `FreeBooleanAlgebra κ`**: precomposition with `of` is an
explicit equivalence `(κ → B) ≃ BoundedLatticeHom (FreeBooleanAlgebra κ) B`. -/
def lift : (κ → B) ≃ BoundedLatticeHom (FreeBooleanAlgebra κ) B where
  toFun v :=
    { toFun := Quotient.lift (s := termSetoid κ) (Term.evalBA v)
        (by intro _ _ h; exact evalBA_congr_of_termSetoid v h)
      map_sup' := fun x y ↦ by
        obtain ⟨t₁, rfl⟩ := mk_surjective x; obtain ⟨t₂, rfl⟩ := mk_surjective y; rfl
      map_inf' := fun x y ↦ by
        obtain ⟨t₁, rfl⟩ := mk_surjective x; obtain ⟨t₂, rfl⟩ := mk_surjective y; rfl
      map_top' := rfl
      map_bot' := rfl }
  invFun := (· ∘ of)
  left_inv _ := rfl
  right_inv _ := hom_ext fun _ ↦ rfl

@[simp, grind =] theorem lift_mk (v : κ → B) (t : Term κ) : lift v (mk t) = t.evalBA v := rfl

/-- Universal evaluation law: `lift v` sends each generator `of i` to `v i`. -/
@[simp, grind =] theorem lift_of (v : κ → B) (i : κ) : lift v (of i) = v i := rfl

/-- Inverse of `FreeBooleanAlgebra.lift` precomposes with `FreeBooleanAlgebra.of`. -/
@[simp, grind =] theorem lift_symm_apply (f : BoundedLatticeHom (FreeBooleanAlgebra κ) B) (i : κ) :
    lift.symm f i = f (of i) := rfl

/-- Every bounded lattice homomorphism out of `FreeBooleanAlgebra κ` equals the lift of its
restriction to `of`. -/
@[simp, grind =] theorem lift_comp_of (f : BoundedLatticeHom (FreeBooleanAlgebra κ) B) :
    lift (f ∘ of) = f := lift.apply_symm_apply f

/-- Evaluation at `σ : κ → Bool` coincides with the universal lift `lift σ`. -/
theorem lift_bool_apply (σ : κ → Bool) (x : FreeBooleanAlgebra κ) : lift σ x = eval σ x := by
  let evalHom : BoundedLatticeHom (FreeBooleanAlgebra κ) Bool :=
    { toFun := eval σ
      map_sup' := fun a b ↦ by
        obtain ⟨t₁, rfl⟩ := mk_surjective a; obtain ⟨t₂, rfl⟩ := mk_surjective b
        change (t₁.eval σ || t₂.eval σ) = max (t₁.eval σ) (t₂.eval σ)
        cases t₁.eval σ <;> cases t₂.eval σ <;> rfl
      map_inf' := fun a b ↦ by
        obtain ⟨t₁, rfl⟩ := mk_surjective a; obtain ⟨t₂, rfl⟩ := mk_surjective b
        change (t₁.eval σ && t₂.eval σ) = min (t₁.eval σ) (t₂.eval σ)
        cases t₁.eval σ <;> cases t₂.eval σ <;> rfl
      map_top' := rfl, map_bot' := rfl }
  exact DFunLike.congr_fun (hom_ext (f := lift σ) (g := evalHom) fun _ ↦ rfl) x

/-- Covariant functorial action of `FreeBooleanAlgebra` on index maps `u : κ → κ'`. -/
def map (u : κ → κ') : BoundedLatticeHom (FreeBooleanAlgebra κ) (FreeBooleanAlgebra κ') :=
  lift (of ∘ u)

lemma map_def (u : κ → κ') : map u = lift (of ∘ u) := rfl

/-- `FreeBooleanAlgebra.map u` sends each generator `of i` to `of (u i)`. -/
@[simp, grind =] theorem map_of (u : κ → κ') (i : κ) : map u (of i) = of (u i) := rfl

@[simp, grind =] theorem eval_map (u : κ → κ') (σ : κ' → Bool) (x : FreeBooleanAlgebra κ) :
    eval σ (map u x) = eval (σ ∘ u) x := by
  rw [← lift_bool_apply, ← lift_bool_apply]
  change (lift σ).comp (map u) x = lift (σ ∘ u) x; congr 1; exact hom_ext fun i ↦ by simp

/-- Identity functoriality of `FreeBooleanAlgebra.map`. -/
@[simp, grind =] theorem map_id :
    map (id : κ → κ) = BoundedLatticeHom.id (FreeBooleanAlgebra κ) := hom_ext fun _ ↦ rfl

/-- Composition functoriality of `FreeBooleanAlgebra.map`. -/
@[simp, grind =] theorem map_comp (u₂ : κ' → κ'') (u₁ : κ → κ') :
    map (u₂ ∘ u₁) = (map u₂).comp (map u₁) := hom_ext fun _ ↦ rfl
end UniversalAndFunctorial

/-! ### Cantor-cube clopen realization, generator independence, and finite cardinality -/

section CantorCubeAndIndependence
variable {κ : Type*}
variable (κ) in
/-- Truth-set bounded lattice homomorphism `FreeBooleanAlgebra κ → Set (κ → Bool)` sending
`x ↦ {σ | eval σ x = true}`. -/
def truthSetHom : BoundedLatticeHom (FreeBooleanAlgebra κ) (Set (κ → Bool)) where
  toFun x := {σ | eval σ x = true}
  map_sup' x y := Set.ext fun σ ↦ by
    change eval σ (x ⊔ y) = true ↔ eval σ x = true ∨ eval σ y = true; rw [eval_sup, Bool.or_eq_true]
  map_inf' x y := Set.ext fun σ ↦ by
    change eval σ (x ⊓ y) = true ↔ _; rw [eval_inf, Bool.and_eq_true]; rfl
  map_top' := Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  map_bot' := Set.ext fun _ ↦ ⟨Bool.false_ne_true, False.elim⟩

lemma truthSetHom_def (x : FreeBooleanAlgebra κ) :
    truthSetHom κ x = {σ : κ → Bool | eval σ x = true} := rfl

@[simp, grind =] theorem mem_truthSetHom_iff {x : FreeBooleanAlgebra κ} {σ : κ → Bool} :
    σ ∈ truthSetHom κ x ↔ eval σ x = true := Iff.rfl

@[simp, grind =] theorem truthSetHom_le_iff {x y : FreeBooleanAlgebra κ} :
    truthSetHom κ x ≤ truthSetHom κ y ↔ x ≤ y := by
  refine ⟨fun h ↦ le_iff_forall_eval.mpr fun σ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · cases hx : eval σ x; exacts [bot_le, by rw [show eval σ y = true from h hx]]
  · have hle : eval σ x ≤ eval σ y := le_iff_forall_eval.mp h σ
    rw [mem_truthSetHom_iff] at hσ ⊢; rw [hσ] at hle; exact eq_top_iff.mpr hle

variable (κ) in
/-- Truth-set evaluation `truthSetHom κ` is injective. -/
theorem truthSetHom_injective : Function.Injective (truthSetHom κ) :=
  fun _ _ h ↦ le_antisymm (truthSetHom_le_iff.mp h.le) (truthSetHom_le_iff.mp h.ge)

/-- Every truth set `truthSetHom κ x` is clopen in the Cantor cube `κ → Bool`. -/
theorem isClopen_truthSetHom (x : FreeBooleanAlgebra κ) : IsClopen (truthSetHom κ x) := by
  obtain ⟨t, rfl⟩ := mk_surjective x
  induction t with
  | var i =>
    change IsClopen ((fun σ : κ → Bool ↦ σ i) ⁻¹' {true})
    exact (isClopen_discrete {true}).preimage (continuous_apply i)
  | bot => exact (map_bot (truthSetHom κ)).symm ▸ isClopen_empty
  | top => exact (map_top (truthSetHom κ)).symm ▸ isClopen_univ
  | inf t₁ t₂ ih₁ ih₂ =>
    exact (show truthSetHom κ (mk (.inf t₁ t₂)) = truthSetHom κ (mk t₁) ∩ truthSetHom κ (mk t₂) by
      ext σ; simp) ▸ ih₁.inter ih₂
  | sup t₁ t₂ ih₁ ih₂ =>
    exact (show truthSetHom κ (mk (.sup t₁ t₂)) = truthSetHom κ (mk t₁) ∪ truthSetHom κ (mk t₂) by
      ext σ; simp) ▸ ih₁.union ih₂
  | compl t ih =>
    exact (show truthSetHom κ (mk (.compl t)) = (truthSetHom κ (mk t))ᶜ by ext σ; simp) ▸ ih.compl

private lemma mem_range_truthSetHom_cylinder (F : Finset κ) (U : κ → Set Bool)
    (hU : ∀ i ∈ F, U i ∈ ({s : Set Bool | ∃ b : Bool, s = {b}})) :
    (F : Set κ).pi U ∈ Set.range (truthSetHom κ) := by
  classical
  choose b hb_eq using fun i : F ↦ hU i.val i.property
  refine ⟨F.attach.inf fun i ↦ BooleanAlgebra.polarize (of i.val) (b i), Set.ext fun σ ↦ ?_⟩
  rw [mem_truthSetHom_iff, Set.mem_pi, ← lift_bool_apply, map_finset_inf]
  change F.attach.inf _ = (⊤ : Bool) ↔ _; rw [Finset.inf_eq_top_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi' := h ⟨i, hi⟩ (Finset.mem_attach F ⟨i, hi⟩)
    change lift σ (BooleanAlgebra.polarize (of i) (b ⟨i, hi⟩)) = true at hi'
    rw [lift_bool_apply] at hi'; rw [hb_eq ⟨i, hi⟩, Set.mem_singleton_iff]
    cases hbi : b ⟨i, hi⟩ <;> simpa [hbi] using hi'
  · change lift σ (BooleanAlgebra.polarize (of i.val) (b i)) = true; rw [lift_bool_apply]
    have hi' : σ i.val = b i := Set.mem_singleton_iff.mp (hb_eq i ▸ h i.val i.property)
    cases hbi : b i <;> simp [hi', hbi]

private lemma surjective_toClopens :
    Function.Surjective (fun x : FreeBooleanAlgebra κ ↦
      (⟨truthSetHom κ x, isClopen_truthSetHom x⟩ : TopologicalSpace.Clopens (κ → Bool))) := by
  intro K
  have hbasis := isTopologicalBasis_pi (X := fun _ : κ ↦ Bool)
    (fun _ ↦ isTopologicalBasis_singletons Bool)
  have hcov : ∀ σ : K, ∃ a : FreeBooleanAlgebra κ,
      σ.val ∈ truthSetHom κ a ∧ truthSetHom κ a ⊆ K := fun σ ↦ by
    obtain ⟨_, ⟨U, F, hU, rfl⟩, hσS, hSK⟩ := hbasis.exists_subset_of_mem_open σ.property K.isOpen
    obtain ⟨a, ha⟩ := mem_range_truthSetHom_cylinder F U hU
    exact ⟨a, ha.symm ▸ hσS, ha.symm ▸ hSK⟩
  choose a ha_mem ha_sub using hcov
  obtain ⟨t, ht⟩ := K.isClosed.isCompact.elim_finite_subcover
    (fun σ : K ↦ truthSetHom κ (a σ)) (fun σ ↦ (isClopen_truthSetHom (a σ)).isOpen)
    (fun σ hσ ↦ Set.mem_iUnion.mpr ⟨⟨σ, hσ⟩, ha_mem ⟨σ, hσ⟩⟩)
  have hsup : ∀ s : Finset K, s.sup (⇑(truthSetHom κ) ∘ a) = ⋃ i ∈ s, truthSetHom κ (a i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp | insert i s _ ih => rw [Finset.sup_insert, ih]; ext σ; simp
  refine ⟨t.sup a, TopologicalSpace.Clopens.ext ?_⟩
  change truthSetHom κ (t.sup a) = (K : Set (κ → Bool)); rw [map_finset_sup, hsup t]
  exact Set.Subset.antisymm (Set.iUnion₂_subset fun σ _ ↦ ha_sub σ) ht

variable (κ) in
/-- **Cantor-cube clopen realization**: for any generator type `κ`, truth-set evaluation defines an
order isomorphism `FreeBooleanAlgebra κ ≃o TopologicalSpace.Clopens (κ → Bool)`. -/
noncomputable def clopensOrderIso :
    FreeBooleanAlgebra κ ≃o TopologicalSpace.Clopens (κ → Bool) where
  toEquiv := Equiv.ofBijective (fun x ↦ ⟨truthSetHom κ x, isClopen_truthSetHom x⟩)
    (by exact ⟨fun _ _ h ↦ truthSetHom_injective κ (congrArg SetLike.coe h), surjective_toClopens⟩)
  map_rel_iff' := truthSetHom_le_iff

@[simp, grind =] theorem coe_clopensOrderIso_apply (x : FreeBooleanAlgebra κ) :
    (clopensOrderIso κ x : Set (κ → Bool)) = truthSetHom κ x := rfl

/-- Membership in the clopen truth set `clopensOrderIso κ x` iff `eval σ x = true`. -/
@[simp, grind =] theorem mem_clopensOrderIso_iff {x : FreeBooleanAlgebra κ} {σ : κ → Bool} :
    σ ∈ clopensOrderIso κ x ↔ eval σ x = true := Iff.rfl

@[simp, grind =] theorem eval_clopensOrderIso_symm (K : TopologicalSpace.Clopens (κ → Bool))
    (σ : κ → Bool) : eval σ ((clopensOrderIso κ).symm K) = true ↔ σ ∈ K := by
  rw [← mem_clopensOrderIso_iff, OrderIso.apply_symm_apply]

variable (κ) in
/-- The canonical generators `of : κ → FreeBooleanAlgebra κ` form a Boolean-independent family. -/
theorem isIndepFamily_of : BooleanAlgebra.IsIndepFamily (of (κ := κ)) := by
  classical
  intro F τ hbot
  let σ : κ → Bool := fun i ↦ if hi : i ∈ F then τ ⟨i, hi⟩ else false
  have hev : eval σ (F.attach.inf fun i ↦ BooleanAlgebra.polarize (of i.val) (τ i)) = true := by
    rw [← lift_bool_apply, map_finset_inf]
    refine eq_top_iff.mpr (Finset.le_inf fun i _ ↦ ?_)
    change true ≤ lift σ (BooleanAlgebra.polarize (of i.val) (τ i))
    rw [lift_bool_apply]; cases hτ : τ i <;> simp [σ, i.property, hτ]
  rw [hbot, eval_bot] at hev; exact Bool.false_ne_true hev

variable (κ) in
/-- The canonical generator map `FreeBooleanAlgebra.of` is injective. -/
theorem of_injective : Function.Injective (of (κ := κ)) := (isIndepFamily_of κ).injective

variable (κ) in
/-- When `κ` is finite, `κ → Bool` is discrete, so `FreeBooleanAlgebra κ` is order-isomorphic to
the full power-set Boolean algebra `Set (κ → Bool)`. -/
noncomputable def setOrderIso [Finite κ] : FreeBooleanAlgebra κ ≃o Set (κ → Bool) :=
  (clopensOrderIso κ).trans
    ⟨⟨fun K ↦ (K : Set (κ → Bool)), fun S ↦ ⟨S, isClopen_discrete S⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Iff.rfl⟩

/-- Forward evaluation of `FreeBooleanAlgebra.setOrderIso` recovers `truthSetHom`. -/
lemma setOrderIso_apply [Finite κ] (x : FreeBooleanAlgebra κ) :
    setOrderIso κ x = truthSetHom κ x := rfl

@[simp, grind =] theorem mem_setOrderIso_iff [Finite κ] {x : FreeBooleanAlgebra κ}
    {σ : κ → Bool} : σ ∈ setOrderIso κ x ↔ eval σ x = true := Iff.rfl

@[simp, grind =] theorem eval_setOrderIso_symm [Finite κ] (S : Set (κ → Bool)) (σ : κ → Bool) :
    eval σ ((setOrderIso κ).symm S) = true ↔ σ ∈ S := by
  rw [← mem_setOrderIso_iff, OrderIso.apply_symm_apply]

/-- When `κ` is finite, `FreeBooleanAlgebra κ` is finite. -/
instance instFinite [Finite κ] : Finite (FreeBooleanAlgebra κ) :=
  Finite.of_equiv (Set (κ → Bool)) (setOrderIso κ).symm.toEquiv

/-- When `κ` is finite, `FreeBooleanAlgebra κ` is atomic. -/
instance instIsAtomic [Finite κ] : IsAtomic (FreeBooleanAlgebra κ) :=
  IsStronglyAtomic.isAtomic _

variable (κ) in
/-- When `κ` is finite, `Nat.card (FreeBooleanAlgebra κ) = 2 ^ (2 ^ Nat.card κ)`. -/
theorem natCard_eq [Finite κ] : Nat.card (FreeBooleanAlgebra κ) = 2 ^ (2 ^ Nat.card κ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [Nat.card_congr (setOrderIso κ).toEquiv]; simp [Nat.card_eq_fintype_card]

variable (κ) in
/-- When `κ` carries `Fintype κ`, every `Fintype` structure on `FreeBooleanAlgebra κ` has
cardinality `2 ^ (2 ^ Fintype.card κ)`. -/
theorem card_eq [Fintype κ] [Fintype (FreeBooleanAlgebra κ)] :
    Fintype.card (FreeBooleanAlgebra κ) = 2 ^ (2 ^ Fintype.card κ) := by
  rw [← Nat.card_eq_fintype_card, natCard_eq κ, Nat.card_eq_fintype_card]

variable (κ) in
/-- Over any finite generator type `κ`, `FreeBooleanAlgebra κ` is not atomless. -/
theorem not_isAtomless_of_finite [Finite κ] :
    ¬ BooleanAlgebra.IsAtomless (FreeBooleanAlgebra κ) := fun _ ↦ not_finite (FreeBooleanAlgebra κ)

/-- Over any infinite generator type `κ`, `FreeBooleanAlgebra κ` is atomless. -/
instance instIsAtomless [Infinite κ] : BooleanAlgebra.IsAtomless (FreeBooleanAlgebra κ) where
  exists_lt_lt a ha := by
    classical
    obtain ⟨t, rfl⟩ := mk_surjective a
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ : κ → Bool, t.eval σ = true := by
      by_contra hall; push Not at hall
      exact ha.ne' (ext fun σ ↦ Bool.eq_false_iff.mpr (hall σ))
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset t.vars
    have hev : ∀ b : Bool, t.eval (Function.update σ₀ j b) = true := fun b ↦
      (t.eval_congr fun i hi ↦ Function.update_of_ne (fun h : i = j ↦ hj (h ▸ hi)) b σ₀).trans hσ₀
    refine ⟨mk t ⊓ of j, bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_,
      lt_of_le_of_ne inf_le_left fun heq ↦ ?_⟩
    · have h1 : eval (Function.update σ₀ j true) (mk t ⊓ of j) = true := by simp [hev true]
      rw [hbot, eval_bot] at h1; exact Bool.false_ne_true h1
    · have h2 : eval (Function.update σ₀ j false) (mk t ⊓ of j) = false := by simp
      rw [heq, eval_mk, hev false] at h2; exact Bool.false_ne_true h2.symm
end CantorCubeAndIndependence
end FreeBooleanAlgebra

/-! ### Sikorski–Huntington one-step extension and Cantor–Huntington countable categoricity -/

namespace BooleanAlgebra
section OneStepExtension
variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [IsAtomless B]
private lemma eq_id_of_adjoin {D : Type*} [BooleanAlgebra D] {M : BooleanSubalgebra D} {z : D}
    {h : BoundedLatticeHom (M.adjoin z) (M.adjoin z)}
    (hM : ∀ m : M, h (BooleanSubalgebra.inclusion (M.le_adjoin z) m) =
      BooleanSubalgebra.inclusion (M.le_adjoin z) m)
    (hz : h ⟨z, M.mem_adjoin_self z⟩ = ⟨z, M.mem_adjoin_self z⟩) :
    h = BoundedLatticeHom.id (M.adjoin z) := by
  ext w; obtain ⟨m₁, hm₁, m₂, hm₂, hw⟩ := BooleanSubalgebra.mem_adjoin_iff.mp w.property
  have hw' : w = (BooleanSubalgebra.inclusion (M.le_adjoin z) ⟨m₁, hm₁⟩ ⊓
      ⟨z, M.mem_adjoin_self z⟩) ⊔
      (BooleanSubalgebra.inclusion (M.le_adjoin z) ⟨m₂, hm₂⟩ ⊓ ⟨z, M.mem_adjoin_self z⟩ᶜ) :=
    Subtype.ext hw
  rw [hw', map_sup, map_inf, map_inf, map_compl', hM, hM, hz]; rfl

private lemma finite_adjoin {D : Type*} [BooleanAlgebra D] (M : BooleanSubalgebra D)
    [Finite M] (z : D) : Finite ↥(M.adjoin z) := by
  rw [BooleanSubalgebra.adjoin_def]; exact BooleanSubalgebra.finite_closure_insert M z

/-- **Sikorski–Huntington one-step finite extension**: if `B` is atomless, `A₀ ≤ A` and `B₀ ≤ B`
are finite Boolean subalgebras, `φ : A₀ ≃o B₀` is an order isomorphism, and `x : A`, then there
exist `y : B` and an order isomorphism `φ' : A₀.adjoin x ≃o B₀.adjoin y` extending `φ` and sending
`x` to `y`. -/
theorem exists_adjoin_orderIso_extension (A₀ : BooleanSubalgebra A) [Finite A₀]
    (B₀ : BooleanSubalgebra B) [Finite B₀] (φ : A₀ ≃o B₀) (x : A) :
    ∃ (y : B) (φ' : A₀.adjoin x ≃o B₀.adjoin y),
      (∀ a : A₀, φ' (BooleanSubalgebra.inclusion (A₀.le_adjoin x) a) =
        BooleanSubalgebra.inclusion (B₀.le_adjoin y) (φ a)) ∧
      φ' ⟨x, A₀.mem_adjoin_self x⟩ = ⟨y, B₀.mem_adjoin_self y⟩ := by
  classical
  let _ : Fintype {u : A₀ // IsAtom u} := Fintype.ofFinite {u : A₀ // IsAtom u}
  have hw_ex : ∀ u : {u : A₀ // IsAtom u}, ∃ w : B,
      w ≤ (φ u.val).val ∧ (w = ⊥ ↔ u.val.val ≤ xᶜ) ∧ (w = (φ u.val).val ↔ u.val.val ≤ x) :=
          fun u ↦ by
    have hφu_pos : ⊥ < (φ u.val).val :=
      bot_lt_iff_ne_bot.mpr (Subtype.coe_ne_coe.mpr ((φ.isAtom_iff u.val).mpr u.property).ne_bot)
    by_cases hxc : u.val.val ≤ xᶜ
    · exact ⟨⊥, _root_.bot_le, ⟨fun _ ↦ hxc, fun _ ↦ rfl⟩,
        ⟨fun hbot ↦ False.elim (hφu_pos.ne hbot), fun hx ↦ False.elim <| u.property.ne_bot <|
          Subtype.ext (le_bot_iff.mp ((le_inf hx hxc).trans inf_compl_eq_bot.le))⟩⟩
    · by_cases hx : u.val.val ≤ x
      · exact ⟨(φ u.val).val, le_rfl,
          ⟨fun hbot ↦ False.elim (hφu_pos.ne hbot.symm), fun h ↦ False.elim (hxc h)⟩,
          ⟨fun _ ↦ hx, fun _ ↦ rfl⟩⟩
      · obtain ⟨w, hw0, hwu⟩ := IsAtomless.exists_lt_lt (φ u.val).val hφu_pos
        exact ⟨w, hwu.le, ⟨fun hbot ↦ False.elim (hw0.ne' hbot), fun h ↦ False.elim (hxc h)⟩,
          ⟨fun heq ↦ False.elim (hwu.ne heq), fun h ↦ False.elim (hx h)⟩⟩
  choose w hw_le hw_bot hw_full using hw_ex
  let y : B := Finset.univ.sup w
  have hφu_inf_y : ∀ u : {u : A₀ // IsAtom u}, (φ u.val).val ⊓ y = w u := fun u ↦ by
    change (φ u.val).val ⊓ Finset.univ.sup w = w u; rw [Finset.sup_inf_distrib_left]
    refine le_antisymm (Finset.sup_le fun v _ ↦ ?_)
      ((inf_eq_right.mpr (hw_le u)).symm.trans_le
        (Finset.le_sup (f := fun v ↦ (φ u.val).val ⊓ w v) (Finset.mem_univ u)))
    by_cases huv : u = v
    · subst huv; exact inf_le_right
    · have hd : u.val ⊓ v.val = ⊥ :=
        disjoint_iff.mp (u.property.disjoint_of_ne v.property (Subtype.coe_ne_coe.mpr huv))
      have hdB : Disjoint (φ u.val).val (φ v.val).val :=
        disjoint_iff.mpr (congrArg Subtype.val (by rw [← map_inf, hd, map_bot] :
          φ u.val ⊓ φ v.val = ⊥))
      exact (hdB.mono_right (hw_le v)).eq_bot.trans_le _root_.bot_le
  let φHom : BoundedLatticeHom A₀ B₀ :=
    { toFun := φ, map_sup' := map_sup φ, map_inf' := map_inf φ
      map_top' := map_top φ, map_bot' := map_bot φ }
  let ψHom : BoundedLatticeHom B₀ A₀ :=
    { toFun := φ.symm, map_sup' := map_sup φ.symm, map_inf' := map_inf φ.symm
      map_top' := map_top φ.symm, map_bot' := map_bot φ.symm }
  have hsupB : ∀ a : A₀, (φ a).val = (atomsBelow a).sup (fun u ↦ (φ u.val).val) := fun a ↦ by
    conv_lhs => rw [← sup_atomsBelow a]
    exact map_finset_sup (B₀.subtype.comp φHom) (atomsBelow a) Subtype.val
  have hsupA : ∀ a : A₀, a.val = (atomsBelow a).sup (fun u ↦ u.val.val) := fun a ↦ by
    conv_lhs => rw [← sup_atomsBelow a]
    exact map_finset_sup A₀.subtype (atomsBelow a) Subtype.val
  have hle_y_iff : ∀ a : A₀, (φ a).val ≤ y ↔ a.val ≤ x := fun a ↦ by
    rw [hsupB a, hsupA a, Finset.sup_le_iff, Finset.sup_le_iff]
    exact forall₂_congr fun u _ ↦ by rw [← inf_eq_left, hφu_inf_y u, hw_full u]
  have hy_le_iff : ∀ a : A₀, y ≤ (φ a).val ↔ x ≤ a.val := fun a ↦ by
    have hcB : y ≤ (φ a).val ↔ Disjoint (φ aᶜ).val y := by
      have hc : (φ aᶜ).val = (φ a).valᶜ := congrArg Subtype.val (map_compl' φ a)
      rw [hc, disjoint_compl_left_iff]
    have hcA : x ≤ a.val ↔ (aᶜ : A₀).val ≤ xᶜ := compl_le_compl_iff_le.symm
    rw [hcB, hcA, hsupB aᶜ, hsupA aᶜ, Finset.disjoint_sup_left, Finset.sup_le_iff]
    exact forall₂_congr fun u _ ↦ by rw [disjoint_iff, hφu_inf_y u, hw_bot u]
  let _ : Finite ↥(A₀.adjoin x) := finite_adjoin A₀ x
  let _ : Finite ↥(B₀.adjoin y) := finite_adjoin B₀ y
  let _ : CompleteBooleanAlgebra ↥(A₀.adjoin x) :=
    @Fintype.toCompleteBooleanAlgebra _ (Fintype.ofFinite _) inferInstance
  let _ : CompleteBooleanAlgebra ↥(B₀.adjoin y) :=
    @Fintype.toCompleteBooleanAlgebra _ (Fintype.ofFinite _) inferInstance
  obtain ⟨f, hf_ext, hf_x⟩ := (BooleanSubalgebra.exists_adjoin_extension_iff
    ((BooleanSubalgebra.inclusion (B₀.le_adjoin y)).comp φHom) x
    ⟨y, B₀.mem_adjoin_self y⟩).mpr ⟨iSup_le fun m ↦ Subtype.mk_le_mk.mpr
        ((hle_y_iff m.val).mpr m.property),
      le_iInf fun u ↦ Subtype.mk_le_mk.mpr ((hy_le_iff u.val).mpr u.property)⟩
  obtain ⟨g, hg_ext, hg_y⟩ := (BooleanSubalgebra.exists_adjoin_extension_iff
    ((BooleanSubalgebra.inclusion (A₀.le_adjoin x)).comp ψHom) y
    ⟨x, A₀.mem_adjoin_self x⟩).mpr
    ⟨iSup_le fun m ↦ Subtype.mk_le_mk.mpr ((hle_y_iff (φ.symm m.val)).mp
        (by simpa using m.property)),
      le_iInf fun u ↦ Subtype.mk_le_mk.mpr ((hy_le_iff (φ.symm u.val)).mp
          (by simpa using u.property))⟩
  have hgf : g.comp f = BoundedLatticeHom.id (A₀.adjoin x) :=
    eq_id_of_adjoin (fun a ↦ by
      rw [BoundedLatticeHom.comp_apply, hf_ext a, BoundedLatticeHom.comp_apply, hg_ext (φHom a)]
      simp [φHom, ψHom]) (by rw [BoundedLatticeHom.comp_apply, hf_x, hg_y])
  have hfg : f.comp g = BoundedLatticeHom.id (B₀.adjoin y) :=
    eq_id_of_adjoin (fun b ↦ by
      rw [BoundedLatticeHom.comp_apply, hg_ext b, BoundedLatticeHom.comp_apply, hf_ext (ψHom b)]
      simp [φHom, ψHom]) (by rw [BoundedLatticeHom.comp_apply, hg_y, hf_x])
  exact ⟨y,
    { toEquiv := ⟨f, g, DFunLike.congr_fun hgf, DFunLike.congr_fun hfg⟩
      map_rel_iff' := fun {z₁ z₂} ↦ ⟨fun (h : f z₁ ≤ f z₂) ↦ by
        have h' : (g.comp f) z₁ ≤ (g.comp f) z₂ := OrderHomClass.mono g h
        rwa [hgf] at h', fun h ↦ OrderHomClass.mono f h⟩ },
    hf_ext, hf_x⟩
end OneStepExtension

section CantorHuntington
private structure BackAndForthStep (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] where
  (subA : BooleanSubalgebra A) (subB : BooleanSubalgebra B)
  (finA : Finite subA) (finB : Finite subB) (iso : subA ≃o subB)

private noncomputable def botOrderIsoBool (A : Type*) [BooleanAlgebra A] [Nontrivial A] :
    (⊥ : BooleanSubalgebra A) ≃o Bool :=
  have := Classical.decEq (⊥ : BooleanSubalgebra A)
  have : IsSimpleOrder (⊥ : BooleanSubalgebra A) :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subtype.val h)⟩
      eq_bot_or_eq_top :=
          fun x ↦ (BooleanSubalgebra.mem_bot.mp x.property).imp Subtype.ext Subtype.ext }
  IsSimpleOrder.orderIsoBool

private noncomputable def bfForth {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [IsAtomless B] (prev : BackAndForthStep A B) (x : A) : BackAndForthStep A B :=
  let _ : Finite prev.subA := prev.finA; let _ : Finite prev.subB := prev.finB
  let step := exists_adjoin_orderIso_extension prev.subA prev.subB prev.iso x
  let y := Classical.choose step
  ⟨prev.subA.adjoin x, prev.subB.adjoin y, finite_adjoin prev.subA x, finite_adjoin prev.subB y,
    Classical.choose (Classical.choose_spec step)⟩

private noncomputable def bfBack {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [IsAtomless A] (prev : BackAndForthStep A B) (y : B) : BackAndForthStep A B :=
  let _ : Finite prev.subA := prev.finA; let _ : Finite prev.subB := prev.finB
  let step := exists_adjoin_orderIso_extension prev.subB prev.subA prev.iso.symm y
  let x := Classical.choose step
  ⟨prev.subA.adjoin x, prev.subB.adjoin y, finite_adjoin prev.subA x, finite_adjoin prev.subB y,
    (Classical.choose (Classical.choose_spec step)).symm⟩

private noncomputable def bfNext {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [IsAtomless A] [IsAtomless B] (enumA : ℕ → A) (enumB : ℕ → B) (n : ℕ)
    (prev : BackAndForthStep A B) : BackAndForthStep A B :=
  if n % 2 = 0 then bfForth prev (enumA (n / 2)) else bfBack prev (enumB (n / 2))

private lemma bfNext_spec {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [IsAtomless A] [IsAtomless B] (enumA : ℕ → A) (enumB : ℕ → B) (n : ℕ)
    (prev : BackAndForthStep A B) :
    ∃ (hA : prev.subA ≤ (bfNext enumA enumB n prev).subA)
      (hB : prev.subB ≤ (bfNext enumA enumB n prev).subB),
      (∀ a : prev.subA, (bfNext enumA enumB n prev).iso (BooleanSubalgebra.inclusion hA a) =
        BooleanSubalgebra.inclusion hB (prev.iso a)) ∧
      (n % 2 = 0 → enumA (n / 2) ∈ (bfNext enumA enumB n prev).subA) ∧
      (n % 2 ≠ 0 → enumB (n / 2) ∈ (bfNext enumA enumB n prev).subB) := by
  let _ : Finite prev.subA := prev.finA; let _ : Finite prev.subB := prev.finB
  by_cases hpar : n % 2 = 0
  · rw [show bfNext enumA enumB n prev = bfForth prev (enumA (n / 2)) by simp [bfNext, hpar]]
    let step := exists_adjoin_orderIso_extension prev.subA prev.subB prev.iso (enumA (n / 2))
    exact ⟨prev.subA.le_adjoin _, prev.subB.le_adjoin (Classical.choose step),
      (Classical.choose_spec (Classical.choose_spec step)).1,
      fun _ ↦ prev.subA.mem_adjoin_self _, fun hne ↦ False.elim (hne hpar)⟩
  · rw [show bfNext enumA enumB n prev = bfBack prev (enumB (n / 2)) by simp [bfNext, hpar]]
    let step := exists_adjoin_orderIso_extension prev.subB prev.subA prev.iso.symm (enumB (n / 2))
    let ψ' := Classical.choose (Classical.choose_spec step)
    have hψ' := Classical.choose_spec (Classical.choose_spec step)
    refine ⟨prev.subA.le_adjoin (Classical.choose step), prev.subB.le_adjoin _, fun a ↦ ?_,
      fun heq ↦ False.elim (hpar heq), fun _ ↦ prev.subB.mem_adjoin_self _⟩
    apply ψ'.injective; change ψ' (ψ'.symm (BooleanSubalgebra.inclusion _ a)) = _
    rw [OrderIso.apply_symm_apply]
    have hb := hψ'.1 (prev.iso a); rw [OrderIso.symm_apply_apply] at hb; exact hb.symm

private noncomputable def bfChain (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] [IsAtomless A] [IsAtomless B]
    (enumA : ℕ → A) (enumB : ℕ → B) : ℕ → BackAndForthStep A B
  | 0 => ⟨⊥, ⊥, Finite.of_equiv Bool (botOrderIsoBool A).symm.toEquiv,
      Finite.of_equiv Bool (botOrderIsoBool B).symm.toEquiv,
      (botOrderIsoBool A).trans (botOrderIsoBool B).symm⟩
  | n + 1 => bfNext enumA enumB n (bfChain A B enumA enumB n)

private lemma bfChain_le_and_comm {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] [IsAtomless A] [IsAtomless B]
    (enumA : ℕ → A) (enumB : ℕ → B) {m n : ℕ} (hmn : m ≤ n) :
    ∃ (hA : (bfChain A B enumA enumB m).subA ≤ (bfChain A B enumA enumB n).subA)
      (hB : (bfChain A B enumA enumB m).subB ≤ (bfChain A B enumA enumB n).subB),
      ∀ a : (bfChain A B enumA enumB m).subA,
        (bfChain A B enumA enumB n).iso (BooleanSubalgebra.inclusion hA a) =
          BooleanSubalgebra.inclusion hB ((bfChain A B enumA enumB m).iso a) := by
  induction hmn with
  | refl => exact ⟨le_rfl, le_rfl, fun _ ↦ rfl⟩
  | @step k _ ih =>
    obtain ⟨hA₁, hB₁, hcomm₁⟩ := ih
    obtain ⟨hA₂, hB₂, hcomm₂, -, -⟩ := bfNext_spec enumA enumB k (bfChain A B enumA enumB k)
    refine ⟨hA₁.trans hA₂, hB₁.trans hB₂, fun a ↦ ?_⟩
    change (bfNext enumA enumB k (bfChain A B enumA enumB k)).iso
      (BooleanSubalgebra.inclusion hA₂ (BooleanSubalgebra.inclusion hA₁ a)) = _
    rw [hcomm₂, hcomm₁]; rfl

/-- **Cantor–Huntington countable categoricity**: any two countable nontrivial atomless Boolean
algebras `A` and `B` are order-isomorphic (`Nonempty (A ≃o B)`), proved via a back-and-forth chain
of finite Boolean subalgebras. -/
theorem nonempty_orderIso_of_countable_isAtomless (A B : Type*) [BooleanAlgebra A] [Countable A]
    [Nontrivial A] [IsAtomless A] [BooleanAlgebra B] [Countable B] [Nontrivial B] [IsAtomless B] :
    Nonempty (A ≃o B) := by
  classical
  obtain ⟨enumA, henumA⟩ := exists_surjective_nat A
  obtain ⟨enumB, henumB⟩ := exists_surjective_nat B
  have hmemA : ∀ a : A, ∃ n : ℕ, a ∈ (bfChain A B enumA enumB n).subA := fun a ↦ by
    obtain ⟨k, rfl⟩ := henumA a
    obtain ⟨-, -, -, h0, -⟩ := bfNext_spec enumA enumB (2 * k) (bfChain A B enumA enumB (2 * k))
    have hmem := h0 (Nat.mul_mod_right 2 k)
    rw [Nat.mul_div_right k (by omega : 0 < 2)] at hmem; exact ⟨2 * k + 1, hmem⟩
  have hmemB : ∀ b : B, ∃ n : ℕ, b ∈ (bfChain A B enumA enumB n).subB := fun b ↦ by
    obtain ⟨k, rfl⟩ := henumB b
    obtain ⟨-, -, -, -, h1⟩ :=
      bfNext_spec enumA enumB (2 * k + 1) (bfChain A B enumA enumB (2 * k + 1))
    have hmem := h1 (by omega); have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv] at hmem; exact ⟨2 * k + 2, hmem⟩
  choose nA hnA using hmemA; choose nB hnB using hmemB
  let toFun : A → B := fun a ↦ ((bfChain A B enumA enumB (nA a)).iso ⟨a, hnA a⟩).val
  let invFun : B → A := fun b ↦ ((bfChain A B enumA enumB (nB b)).iso.symm ⟨b, hnB b⟩).val
  have toFun_eq : ∀ (a : A) (n : ℕ) (ha : a ∈ (bfChain A B enumA enumB n).subA),
      toFun a = ((bfChain A B enumA enumB n).iso ⟨a, ha⟩).val := fun a n ha ↦ by
    let m := nA a; have hm := hnA a
    rcases bfChain_le_and_comm enumA enumB (Nat.le_max_left m n) with ⟨_, _, hcm⟩
    rcases bfChain_le_and_comm enumA enumB (Nat.le_max_right m n) with ⟨_, _, hcn⟩
    exact (congrArg Subtype.val (hcm ⟨a, hm⟩)).symm.trans (congrArg Subtype.val (hcn ⟨a, ha⟩))
  have invFun_eq : ∀ (b : B) (n : ℕ) (hb : b ∈ (bfChain A B enumA enumB n).subB),
      invFun b = ((bfChain A B enumA enumB n).iso.symm ⟨b, hb⟩).val := fun b n hb ↦ by
    let m := nB b; have hm := hnB b
    rcases bfChain_le_and_comm enumA enumB (Nat.le_max_left m n) with ⟨hAm, hBm, hcm⟩
    rcases bfChain_le_and_comm enumA enumB (Nat.le_max_right m n) with ⟨hAn, hBn, hcn⟩
    let am := (bfChain A B enumA enumB m).iso.symm ⟨b, hm⟩
    let an := (bfChain A B enumA enumB n).iso.symm ⟨b, hb⟩
    have h1 : (bfChain A B enumA enumB (max m n)).iso (BooleanSubalgebra.inclusion hAm am) =
        ⟨b, hBm hm⟩ := (hcm am).trans <| congrArg (BooleanSubalgebra.inclusion hBm)
          (OrderIso.apply_symm_apply (bfChain A B enumA enumB m).iso ⟨b, hm⟩)
    have h2 : (bfChain A B enumA enumB (max m n)).iso (BooleanSubalgebra.inclusion hAn an) =
        ⟨b, hBn hb⟩ := (hcn an).trans <| congrArg (BooleanSubalgebra.inclusion hBn)
          (OrderIso.apply_symm_apply (bfChain A B enumA enumB n).iso ⟨b, hb⟩)
    exact congrArg Subtype.val ((bfChain A B enumA enumB (max m n)).iso.injective
      (Subtype.ext ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)))
  exact ⟨
    { toFun := toFun, invFun := invFun
      left_inv := fun a ↦ by
        rw [toFun_eq a (nA a) (hnA a),
          invFun_eq _ (nA a) ((bfChain A B enumA enumB (nA a)).iso ⟨a, hnA a⟩).property]; simp
      right_inv := fun b ↦ by
        rw [invFun_eq b (nB b) (hnB b),
          toFun_eq _ (nB b) ((bfChain A B enumA enumB (nB b)).iso.symm ⟨b, hnB b⟩).property]; simp
      map_rel_iff' := fun {a₁ a₂} ↦ by
        change toFun a₁ ≤ toFun a₂ ↔ a₁ ≤ a₂
        rcases bfChain_le_and_comm enumA enumB (Nat.le_max_left (nA a₁) (nA a₂)) with ⟨hA₁, _, _⟩
        rcases bfChain_le_and_comm enumA enumB (Nat.le_max_right (nA a₁) (nA a₂)) with ⟨hA₂, _, _⟩
        rw [toFun_eq a₁ _ (hA₁ (hnA a₁)), toFun_eq a₂ _ (hA₂ (hnA a₂))]
        exact (bfChain A B enumA enumB (max (nA a₁) (nA a₂))).iso.le_iff_le
          (x := ⟨a₁, hA₁ (hnA a₁)⟩) (y := ⟨a₂, hA₂ (hnA a₂)⟩) }⟩

/-- **Cantor–Huntington order isomorphism**: chosen order isomorphism `A ≃o B` between any two
countable nontrivial atomless Boolean algebras `A` and `B`. -/
noncomputable def cantorHuntingtonOrderIso (A B : Type*) [BooleanAlgebra A] [Countable A]
    [Nontrivial A] [IsAtomless A] [BooleanAlgebra B] [Countable B] [Nontrivial B] [IsAtomless B] :
    A ≃o B := Classical.choice (nonempty_orderIso_of_countable_isAtomless A B)

lemma cantorHuntingtonOrderIso_def (A B : Type*) [BooleanAlgebra A] [Countable A]
    [Nontrivial A] [IsAtomless A] [BooleanAlgebra B] [Countable B] [Nontrivial B] [IsAtomless B] :
    cantorHuntingtonOrderIso A B =
      Classical.choice (nonempty_orderIso_of_countable_isAtomless A B) := rfl

/-- Every countable nontrivial atomless Boolean algebra is order-isomorphic to
`FreeBooleanAlgebra ℕ` (equivalently, to `TopologicalSpace.Clopens (ℕ → Bool)`). -/
noncomputable def orderIsoFreeNat (A : Type*) [BooleanAlgebra A] [Countable A] [Nontrivial A]
    [IsAtomless A] : A ≃o FreeBooleanAlgebra ℕ := cantorHuntingtonOrderIso A (FreeBooleanAlgebra ℕ)

lemma orderIsoFreeNat_def (A : Type*) [BooleanAlgebra A] [Countable A] [Nontrivial A]
    [IsAtomless A] : orderIsoFreeNat A = cantorHuntingtonOrderIso A (FreeBooleanAlgebra ℕ) := rfl
end CantorHuntington

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses
/-- Positive non-vacuity witness on a nontrivial domain-authentic carrier: `FreeBooleanAlgebra ℕ`
(order-isomorphic to the clopen algebra of the Cantor space `ℕ → Bool`) is a countable nontrivial
atomless Boolean algebra. -/
theorem exists_nontrivial_isAtomless :
    ∃ (B : Type) (_ : BooleanAlgebra B), Nontrivial B ∧ Countable B ∧ IsAtomless B :=
  ⟨FreeBooleanAlgebra ℕ, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative non-tautology witness on a nontrivial domain-authentic carrier: `Set ℕ` is an infinite
nontrivial Boolean algebra that is atomic (`{0}` is an atom) and therefore not atomless. -/
theorem not_isAtomless_set_nat : ¬ IsAtomless (Set ℕ) :=
  fun _ ↦ IsAtomless.not_isAtom (Set.isAtom_singleton (0 : ℕ))

/-- Existential separation witness: there exists an infinite nontrivial Boolean algebra (`Set ℕ`)
that is not atomless, demonstrating that `[Infinite B]` and `[Nontrivial B]` do not imply
`IsAtomless B`. -/
theorem exists_nontrivial_not_isAtomless :
    ∃ (B : Type) (_ : BooleanAlgebra B), Nontrivial B ∧ Infinite B ∧ ¬ IsAtomless B :=
  ⟨Set ℕ, inferInstance, inferInstance, inferInstance, not_isAtomless_set_nat⟩
end Witnesses
end BooleanAlgebra
