module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Bunches, Contextual Bunches, Coherent Equivalence, and Bunch Extension

This module develops the syntactic and algebraic foundations of bunches for the Logic of Bunched
Implications (`BI`) over an arbitrary universe-polymorphic carrier `α : Type u`:

1. **Bunches (`Bunch`)**: tree-structured contexts generated from atomic leaves (`Bunch.leaf`),
   additive and multiplicative units (`Bunch.addUnit`, `Bunch.mulUnit`), and additive and
   multiplicative binary combinations (`Bunch.add`, `Bunch.mul`), together with functorial mapping
   (`Bunch.map`), monadic leaf substitution (`Bunch.bind`), finite leaf support
   (`Bunch.leafFinset`), hole counting (`Bunch.holeCount`), single-hole substitution
   (`Bunch.substHole`), and the multiplicative-unit disposability predicate (`Bunch.hasMulUnit`).
2. **Contextual bunches (`BunchContext`)**: one-hole contexts `C(·)` with hole-filling
   (`BunchContext.fill`), context composition (`BunchContext.comp`), functorial mapping
   (`BunchContext.map`), and an explicit equivalence `bunchContextEquivSingleHole` identifying
   `BunchContext α` with single-hole bunches `{ b : Bunch (Option α) // b.holeCount = 1 }`.
3. **Coherent equivalence (`BunchEquiv`, `Γ ≡ Γ'`)**: the least congruence relation on `Bunch α`
   making `(Bunch.add, Bunch.addUnit)` and `(Bunch.mul, Bunch.mulUnit)` commutative monoids,
   bundled as `Setoid (Bunch α)` and shown to preserve `BunchContext.fill`, `Bunch.map`,
   `Bunch.leafFinset`, and `Bunch.hasMulUnit`.
4. **Bunch extension (`BunchExt`, `Γ ⪰ Γ'`)**: the least transitive relation closed under
   context-respecting additive weakening (`BunchExt.weakening`), proving reflexivity, inclusion
   of `BunchEquiv`, left/right equivalence congruence, context/operator monotonicity, functorial
   mapping, and the characterization `Bunch.bunchExt_mulUnit_iff : (Γ ⪰ .mulUnit) ↔ Γ.hasMulUnit`.

## Main declarations

- `PaperLib.BunchedLogic.Bunch`, `PaperLib.BunchedLogic.Bunch.map`,
  `PaperLib.BunchedLogic.Bunch.bind`, `PaperLib.BunchedLogic.Bunch.leafFinset`,
  `PaperLib.BunchedLogic.Bunch.hasMulUnit`, `PaperLib.BunchedLogic.Bunch.holeCount`,
  `PaperLib.BunchedLogic.Bunch.substHole`, `PaperLib.BunchedLogic.Bunch.eraseHole`,
  `PaperLib.BunchedLogic.Bunch.bunchExt_mulUnit_iff`.
- `PaperLib.BunchedLogic.BunchContext`, `PaperLib.BunchedLogic.BunchContext.fill`,
  `PaperLib.BunchedLogic.BunchContext.comp`, `PaperLib.BunchedLogic.BunchContext.map`,
  `PaperLib.BunchedLogic.BunchContext.ofSingleHole`,
  `PaperLib.BunchedLogic.bunchContextEquivSingleHole`.
- `PaperLib.BunchedLogic.BunchEquiv`, `PaperLib.BunchedLogic.BunchEquiv.instSetoid`,
  `PaperLib.BunchedLogic.BunchEquiv.add_unit_right`,
  `PaperLib.BunchedLogic.BunchEquiv.mul_unit_right`,
  `PaperLib.BunchedLogic.BunchEquiv.fill_congr`, `PaperLib.BunchedLogic.BunchEquiv.map`,
  `PaperLib.BunchedLogic.BunchEquiv.hasMulUnit_iff`.
- `PaperLib.BunchedLogic.BunchExt`, `PaperLib.BunchedLogic.BunchExt.refl`,
  `PaperLib.BunchedLogic.BunchExt.of_equiv`, `PaperLib.BunchedLogic.BunchExt.congr_left`,
  `PaperLib.BunchedLogic.BunchExt.congr_right`, `PaperLib.BunchedLogic.BunchExt.context_mono`,
  `PaperLib.BunchedLogic.BunchExt.add_left`, `PaperLib.BunchedLogic.BunchExt.add_right`,
  `PaperLib.BunchedLogic.BunchExt.add_mono`, `PaperLib.BunchedLogic.BunchExt.mul_mono`,
  `PaperLib.BunchedLogic.BunchExt.map`.

## References

- Read, *Relevant Logic: A Philosophical Examination of Inference*, Basil Blackwell, 1988.
- O'Hearn and Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. 5(2):215–244, 1999.
- Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series
  26, Springer, 2002.
- Brünnler, *Deep Sequent Systems for Modal Logic*, Arch. Math. Logic 48:551–577, 2009.
* Dan Frumin, *Semantic Cut Elimination for the Logic of Bunched Implications, Formalized in
  Coq*, CPP 2022, doi:10.1145/3497775.3503690 (arXiv:2112.05515; CC BY 4.0; Coq mechanization:
  https://github.com/co-dan/BI-cutelim).
* Alexander V. Gheorghiu, Tao Gu, David J. Pym, *Inferentialist Resource Semantics*,
  arXiv:2402.09217 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PaperLib.BunchedLogic

/-! ### Bunches -/

/-- A syntactic bunch over `α : Type u`, freely combining additive (`add`, unit `addUnit`) and
multiplicative (`mul`, unit `mulUnit`) tree constructors over leaves `leaf a`. -/
inductive Bunch (α : Type u) : Type u where
  /-- Atomic leaf `a : α`. -/
  | leaf (a : α) : Bunch α
  /-- Additive context unit `∅₊`. -/
  | addUnit : Bunch α
  /-- Multiplicative context unit `∅ₓ`. -/
  | mulUnit : Bunch α
  /-- Additive (sharing) combination `Γ ; Δ`. -/
  | add (Γ Δ : Bunch α) : Bunch α
  /-- Multiplicative (separating) combination `Γ , Δ`. -/
  | mul (Γ Δ : Bunch α) : Bunch α
  deriving DecidableEq

namespace Bunch

section Basic

variable {α : Type u} {β : Type v} {γ : Type w}

/-- `Bunch α` is canonically inhabited by `Bunch.addUnit`. -/
instance instInhabited : Inhabited (Bunch α) := ⟨.addUnit⟩

/-- Distinctness of `Bunch.addUnit` and `Bunch.mulUnit`. -/
theorem addUnit_ne_mulUnit : (addUnit : Bunch α) ≠ mulUnit := nofun

/-- `Bunch α` has at least two distinct elements (`addUnit` and `mulUnit`). -/
instance instNontrivial : Nontrivial (Bunch α) := ⟨⟨addUnit, mulUnit, addUnit_ne_mulUnit⟩⟩

/-- Structural node count of a bunch `Γ : Bunch α`. -/
@[expose] def size : Bunch α → ℕ
  | leaf _ | addUnit | mulUnit => 1
  | add Γ Δ | mul Γ Δ => Γ.size + Δ.size + 1

@[simp, grind =] theorem size_leaf (a : α) : (leaf a).size = 1 := rfl

@[simp, grind =] theorem size_addUnit : (addUnit : Bunch α).size = 1 := rfl

@[simp, grind =] theorem size_mulUnit : (mulUnit : Bunch α).size = 1 := rfl

@[simp, grind =] theorem size_add (Γ Δ : Bunch α) :
    (add Γ Δ).size = Γ.size + Δ.size + 1 := rfl

@[simp, grind =] theorem size_mul (Γ Δ : Bunch α) :
    (mul Γ Δ).size = Γ.size + Δ.size + 1 := rfl

/-- Every bunch has strictly positive structural size. -/
theorem size_pos (Γ : Bunch α) : 0 < Γ.size := by
  cases Γ <;> simp

/-- Functorial action of `f : α → β` on `Bunch α`, relabelling each `leaf a` to `leaf (f a)`. -/
@[expose] def map (f : α → β) : Bunch α → Bunch β
  | leaf a => leaf (f a)
  | addUnit => addUnit
  | mulUnit => mulUnit
  | add Γ Δ => add (Γ.map f) (Δ.map f)
  | mul Γ Δ => mul (Γ.map f) (Δ.map f)

@[simp, grind =] theorem map_leaf (f : α → β) (a : α) :
    (leaf a).map f = leaf (f a) := rfl

@[simp, grind =] theorem map_addUnit (f : α → β) :
    (addUnit : Bunch α).map f = addUnit := rfl

@[simp, grind =] theorem map_mulUnit (f : α → β) :
    (mulUnit : Bunch α).map f = mulUnit := rfl

@[simp, grind =] theorem map_add (f : α → β) (Γ Δ : Bunch α) :
    (add Γ Δ).map f = add (Γ.map f) (Δ.map f) := rfl

@[simp, grind =] theorem map_mul (f : α → β) (Γ Δ : Bunch α) :
    (mul Γ Δ).map f = mul (Γ.map f) (Δ.map f) := rfl

/-- Mapping the identity function `id` fixes every bunch. -/
@[simp] theorem map_id (Γ : Bunch α) : Γ.map id = Γ := by
  induction Γ <;> simp [*]

/-- Composition of `Bunch.map` along `g ∘ f`. -/
theorem map_comp (g : β → γ) (f : α → β) (Γ : Bunch α) :
    Γ.map (g ∘ f) = (Γ.map f).map g := by
  induction Γ <;> simp [*]

/-- Reassociated composition law `(Γ.map f).map g = Γ.map (g ∘ f)` for `simp`. -/
@[simp] theorem map_map (g : β → γ) (f : α → β) (Γ : Bunch α) :
    (Γ.map f).map g = Γ.map (g ∘ f) :=
  (map_comp g f Γ).symm

/-- Injectivity of `Bunch.map f` when `f` is injective. -/
theorem map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Bunch.map f) := by
  intro Γ Δ h
  induction Γ generalizing Δ with
  | leaf a =>
    cases Δ <;> simp only [map_leaf, map_addUnit, map_mulUnit, map_add, map_mul,
      reduceCtorEq] at h
    exact congrArg leaf (hf (leaf.inj h))
  | addUnit => cases Δ <;> simp_all
  | mulUnit => cases Δ <;> simp_all
  | add Γ₁ Γ₂ ih₁ ih₂ =>
    cases Δ with
    | add Δ₁ Δ₂ =>
      simp only [map_add, add.injEq] at h
      exact congrArg₂ add (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | mul Γ₁ Γ₂ ih₁ ih₂ =>
    cases Δ with
    | mul Δ₁ Δ₂ =>
      simp only [map_mul, mul.injEq] at h
      exact congrArg₂ mul (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h

/-- Monadic leaf substitution `Γ.bind f`, replacing each `leaf a` with `f a : Bunch β`. -/
@[expose] def bind (f : α → Bunch β) : Bunch α → Bunch β
  | leaf a => f a
  | addUnit => addUnit
  | mulUnit => mulUnit
  | add Γ Δ => add (Γ.bind f) (Δ.bind f)
  | mul Γ Δ => mul (Γ.bind f) (Δ.bind f)

@[simp, grind =] theorem bind_leaf (f : α → Bunch β) (a : α) :
    (leaf a).bind f = f a := rfl

@[simp, grind =] theorem bind_addUnit (f : α → Bunch β) :
    (addUnit : Bunch α).bind f = addUnit := rfl

@[simp, grind =] theorem bind_mulUnit (f : α → Bunch β) :
    (mulUnit : Bunch α).bind f = mulUnit := rfl

@[simp, grind =] theorem bind_add (f : α → Bunch β) (Γ Δ : Bunch α) :
    (add Γ Δ).bind f = add (Γ.bind f) (Δ.bind f) := rfl

@[simp, grind =] theorem bind_mul (f : α → Bunch β) (Γ Δ : Bunch α) :
    (mul Γ Δ).bind f = mul (Γ.bind f) (Δ.bind f) := rfl

/-- Binding `leaf` fixes every bunch. -/
@[simp] theorem bind_leaf_self (Γ : Bunch α) : Γ.bind leaf = Γ := by
  induction Γ <;> simp [*]

/-- Expressing `Bunch.map f` via `Bunch.bind`. -/
theorem map_eq_bind (f : α → β) (Γ : Bunch α) : Γ.map f = Γ.bind (leaf ∘ f) := by
  induction Γ <;> simp [*]

/-- Finite set of leaf elements occurring in `Γ : Bunch α`. -/
@[expose] def leafFinset [DecidableEq α] : Bunch α → Finset α
  | leaf a => {a}
  | addUnit | mulUnit => ∅
  | add Γ Δ | mul Γ Δ => Γ.leafFinset ∪ Δ.leafFinset

@[simp, grind =] theorem leafFinset_leaf [DecidableEq α] (a : α) :
    (leaf a).leafFinset = {a} := rfl

@[simp, grind =] theorem leafFinset_addUnit [DecidableEq α] :
    (addUnit : Bunch α).leafFinset = ∅ := rfl

@[simp, grind =] theorem leafFinset_mulUnit [DecidableEq α] :
    (mulUnit : Bunch α).leafFinset = ∅ := rfl

@[simp, grind =] theorem leafFinset_add [DecidableEq α] (Γ Δ : Bunch α) :
    (add Γ Δ).leafFinset = Γ.leafFinset ∪ Δ.leafFinset := rfl

@[simp, grind =] theorem leafFinset_mul [DecidableEq α] (Γ Δ : Bunch α) :
    (mul Γ Δ).leafFinset = Γ.leafFinset ∪ Δ.leafFinset := rfl

/-- Characterization of membership in `(Γ.map f).leafFinset`. -/
@[simp, grind =] theorem mem_leafFinset_map [DecidableEq α] [DecidableEq β]
    (f : α → β) (Γ : Bunch α) (b : β) :
    b ∈ (Γ.map f).leafFinset ↔ ∃ a ∈ Γ.leafFinset, f a = b := by
  induction Γ with
  | leaf a => simp [eq_comm]
  | addUnit | mulUnit => simp
  | add Γ Δ ihΓ ihΔ =>
    simp only [map_add, leafFinset_add, Finset.mem_union, ihΓ, ihΔ]
    grind
  | mul Γ Δ ihΓ ihΔ =>
    simp only [map_mul, leafFinset_mul, Finset.mem_union, ihΓ, ihΔ]
    grind

/-- Predicate expressing that `Γ : Bunch α` contains an accessible multiplicative unit `mulUnit`
(disjunctively across `add` and conjunctively across `mul`), matching `Γ ⪰ .mulUnit`. -/
@[expose] def hasMulUnit : Bunch α → Prop
  | leaf _ | addUnit => False
  | mulUnit => True
  | add Γ Δ => Γ.hasMulUnit ∨ Δ.hasMulUnit
  | mul Γ Δ => Γ.hasMulUnit ∧ Δ.hasMulUnit

@[simp, grind =] theorem hasMulUnit_leaf (a : α) : (leaf a).hasMulUnit ↔ False := Iff.rfl

@[simp, grind =] theorem hasMulUnit_addUnit : (addUnit : Bunch α).hasMulUnit ↔ False := Iff.rfl

@[simp, grind =] theorem hasMulUnit_mulUnit : (mulUnit : Bunch α).hasMulUnit ↔ True := Iff.rfl

@[simp, grind =] theorem hasMulUnit_add (Γ Δ : Bunch α) :
    (add Γ Δ).hasMulUnit ↔ Γ.hasMulUnit ∨ Δ.hasMulUnit := Iff.rfl

@[simp, grind =] theorem hasMulUnit_mul (Γ Δ : Bunch α) :
    (mul Γ Δ).hasMulUnit ↔ Γ.hasMulUnit ∧ Δ.hasMulUnit := Iff.rfl

/-- Decidability of `Bunch.hasMulUnit` by structural recursion. -/
instance instDecidableHasMulUnit (Γ : Bunch α) : Decidable Γ.hasMulUnit :=
  match Γ with
  | leaf _ => isFalse id
  | addUnit => isFalse id
  | mulUnit => isTrue trivial
  | add Γ Δ =>
    let _ := instDecidableHasMulUnit Γ
    let _ := instDecidableHasMulUnit Δ
    inferInstanceAs (Decidable (Γ.hasMulUnit ∨ Δ.hasMulUnit))
  | mul Γ Δ =>
    let _ := instDecidableHasMulUnit Γ
    let _ := instDecidableHasMulUnit Δ
    inferInstanceAs (Decidable (Γ.hasMulUnit ∧ Δ.hasMulUnit))

/-- Functorial renaming `Bunch.map f` preserves `Bunch.hasMulUnit`. -/
@[simp, grind =] theorem hasMulUnit_map (f : α → β) (Γ : Bunch α) :
    (Γ.map f).hasMulUnit ↔ Γ.hasMulUnit := by
  induction Γ <;> simp [*]

end Basic

/-! ### Hole Counting, Erasure, and Single-Hole Substitution -/

section HoleOps

variable {α : Type u}

/-- Number of hole occurrences (`leaf none`) in a bunch `b : Bunch (Option α)`. -/
@[expose] def holeCount : Bunch (Option α) → ℕ
  | leaf none => 1
  | leaf (some _) => 0
  | addUnit | mulUnit => 0
  | add Γ Δ | mul Γ Δ => Γ.holeCount + Δ.holeCount

@[simp, grind =] theorem holeCount_leaf_none :
    (leaf (none : Option α)).holeCount = 1 := rfl

@[simp, grind =] theorem holeCount_leaf_some (a : α) :
    (leaf (some a)).holeCount = 0 := rfl

@[simp, grind =] theorem holeCount_addUnit :
    (addUnit : Bunch (Option α)).holeCount = 0 := rfl

@[simp, grind =] theorem holeCount_mulUnit :
    (mulUnit : Bunch (Option α)).holeCount = 0 := rfl

@[simp, grind =] theorem holeCount_add (Γ Δ : Bunch (Option α)) :
    (add Γ Δ).holeCount = Γ.holeCount + Δ.holeCount := rfl

@[simp, grind =] theorem holeCount_mul (Γ Δ : Bunch (Option α)) :
    (mul Γ Δ).holeCount = Γ.holeCount + Δ.holeCount := rfl

/-- Lifting `Γ : Bunch α` via `some` produces a bunch with zero holes. -/
@[simp, grind =] theorem holeCount_map_some (Γ : Bunch α) :
    (Γ.map some).holeCount = 0 := by
  induction Γ <;> simp [*]

/-- Erasure of holes in `b : Bunch (Option α)`, mapping `leaf none` to `addUnit` and
`leaf (some a)` to `leaf a`. -/
@[expose] def eraseHole : Bunch (Option α) → Bunch α
  | leaf none => addUnit
  | leaf (some a) => leaf a
  | addUnit => addUnit
  | mulUnit => mulUnit
  | add Γ Δ => add Γ.eraseHole Δ.eraseHole
  | mul Γ Δ => mul Γ.eraseHole Δ.eraseHole

@[simp, grind =] theorem eraseHole_leaf_none :
    (leaf (none : Option α)).eraseHole = addUnit := rfl

@[simp, grind =] theorem eraseHole_leaf_some (a : α) :
    (leaf (some a)).eraseHole = leaf a := rfl

@[simp, grind =] theorem eraseHole_addUnit :
    (addUnit : Bunch (Option α)).eraseHole = addUnit := rfl

@[simp, grind =] theorem eraseHole_mulUnit :
    (mulUnit : Bunch (Option α)).eraseHole = mulUnit := rfl

@[simp, grind =] theorem eraseHole_add (Γ Δ : Bunch (Option α)) :
    (add Γ Δ).eraseHole = add Γ.eraseHole Δ.eraseHole := rfl

@[simp, grind =] theorem eraseHole_mul (Γ Δ : Bunch (Option α)) :
    (mul Γ Δ).eraseHole = mul Γ.eraseHole Δ.eraseHole := rfl

/-- Erasing holes after `Bunch.map some` recovers the original bunch. -/
@[simp, grind =] theorem eraseHole_map_some (Γ : Bunch α) :
    (Γ.map some).eraseHole = Γ := by
  induction Γ <;> simp [*]

/-- Lifting `b.eraseHole` via `some` recovers `b` whenever `b.holeCount = 0`. -/
theorem map_some_eraseHole {b : Bunch (Option α)} (hb : b.holeCount = 0) :
    b.eraseHole.map some = b := by
  induction b with
  | leaf x =>
    cases x with
    | none => simp at hb
    | some a => rfl
  | addUnit | mulUnit => rfl
  | add Γ Δ ihΓ ihΔ =>
    simp only [holeCount_add, Nat.add_eq_zero_iff] at hb
    simp [ihΓ hb.1, ihΔ hb.2]
  | mul Γ Δ ihΓ ihΔ =>
    simp only [holeCount_mul, Nat.add_eq_zero_iff] at hb
    simp [ihΓ hb.1, ihΔ hb.2]

/-- Simultaneous replacement of every hole (`leaf none`) in `b : Bunch (Option α)` by `Θ : Bunch α`,
unwrapping `leaf (some a)` to `leaf a`. -/
@[expose] def substHole (b : Bunch (Option α)) (Θ : Bunch α) : Bunch α :=
  match b with
  | leaf none => Θ
  | leaf (some a) => leaf a
  | addUnit => addUnit
  | mulUnit => mulUnit
  | add Γ Δ => add (Γ.substHole Θ) (Δ.substHole Θ)
  | mul Γ Δ => mul (Γ.substHole Θ) (Δ.substHole Θ)

@[simp, grind =] theorem substHole_leaf_none (Θ : Bunch α) :
    (leaf (none : Option α)).substHole Θ = Θ := rfl

@[simp, grind =] theorem substHole_leaf_some (a : α) (Θ : Bunch α) :
    (leaf (some a)).substHole Θ = leaf a := rfl

@[simp, grind =] theorem substHole_addUnit (Θ : Bunch α) :
    (addUnit : Bunch (Option α)).substHole Θ = addUnit := rfl

@[simp, grind =] theorem substHole_mulUnit (Θ : Bunch α) :
    (mulUnit : Bunch (Option α)).substHole Θ = mulUnit := rfl

@[simp, grind =] theorem substHole_add (Γ Δ : Bunch (Option α)) (Θ : Bunch α) :
    (add Γ Δ).substHole Θ = add (Γ.substHole Θ) (Δ.substHole Θ) := rfl

@[simp, grind =] theorem substHole_mul (Γ Δ : Bunch (Option α)) (Θ : Bunch α) :
    (mul Γ Δ).substHole Θ = mul (Γ.substHole Θ) (Δ.substHole Θ) := rfl

/-- Substituting any `Θ` into `Γ.map some` returns `Γ`. -/
@[simp, grind =] theorem substHole_map_some (Γ Θ : Bunch α) :
    (Γ.map some).substHole Θ = Γ := by
  induction Γ <;> simp [*]

/-- When `b.holeCount = 0`, `b.substHole Θ` equals `b.eraseHole`. -/
theorem substHole_eraseHole {b : Bunch (Option α)} (hb : b.holeCount = 0) (Θ : Bunch α) :
    b.substHole Θ = b.eraseHole := by
  rw [← map_some_eraseHole hb, substHole_map_some, eraseHole_map_some]

end HoleOps

end Bunch

/-! ### Contextual Bunches (Bunches with a Hole) -/

/-- A one-hole contextual bunch `C(·)` over `α : Type u`. -/
inductive BunchContext (α : Type u) : Type u where
  /-- The empty context hole `(·)`. -/
  | hole : BunchContext α
  /-- Left additive context `C(·) ; Δ`. -/
  | addLeft (C : BunchContext α) (Δ : Bunch α) : BunchContext α
  /-- Right additive context `Γ ; C(·)`. -/
  | addRight (Γ : Bunch α) (C : BunchContext α) : BunchContext α
  /-- Left multiplicative context `C(·) , Δ`. -/
  | mulLeft (C : BunchContext α) (Δ : Bunch α) : BunchContext α
  /-- Right multiplicative context `Γ , C(·)`. -/
  | mulRight (Γ : Bunch α) (C : BunchContext α) : BunchContext α
  deriving DecidableEq

namespace BunchContext

section Basic

variable {α : Type u} {β : Type v} {γ : Type w}

/-- `BunchContext α` is canonically inhabited by `BunchContext.hole`. -/
instance instInhabited : Inhabited (BunchContext α) := ⟨.hole⟩

/-- Plugging a bunch `Θ : Bunch α` into the hole of `C : BunchContext α`. -/
@[expose] def fill : BunchContext α → Bunch α → Bunch α
  | hole, Θ => Θ
  | addLeft C Δ, Θ => .add (C.fill Θ) Δ
  | addRight Γ C, Θ => .add Γ (C.fill Θ)
  | mulLeft C Δ, Θ => .mul (C.fill Θ) Δ
  | mulRight Γ C, Θ => .mul Γ (C.fill Θ)

@[simp, grind =] theorem fill_hole (Θ : Bunch α) :
    (hole : BunchContext α).fill Θ = Θ := rfl

@[simp, grind =] theorem fill_addLeft (C : BunchContext α) (Δ Θ : Bunch α) :
    (addLeft C Δ).fill Θ = .add (C.fill Θ) Δ := rfl

@[simp, grind =] theorem fill_addRight (Γ : Bunch α) (C : BunchContext α) (Θ : Bunch α) :
    (addRight Γ C).fill Θ = .add Γ (C.fill Θ) := rfl

@[simp, grind =] theorem fill_mulLeft (C : BunchContext α) (Δ Θ : Bunch α) :
    (mulLeft C Δ).fill Θ = .mul (C.fill Θ) Δ := rfl

@[simp, grind =] theorem fill_mulRight (Γ : Bunch α) (C : BunchContext α) (Θ : Bunch α) :
    (mulRight Γ C).fill Θ = .mul Γ (C.fill Θ) := rfl

/-- Injectivity of `C.fill` in the plugged bunch. -/
@[simp] theorem fill_inj (C : BunchContext α) {Θ₁ Θ₂ : Bunch α} :
    C.fill Θ₁ = C.fill Θ₂ ↔ Θ₁ = Θ₂ := by
  induction C with
  | hole => rfl
  | addLeft C _ ih | addRight _ C ih | mulLeft C _ ih | mulRight _ C ih =>
    simp [ih]

/-- Composition of contextual bunches `C₁.comp C₂`, plugging `C₂` into the hole of `C₁`. -/
@[expose] def comp : BunchContext α → BunchContext α → BunchContext α
  | hole, C₂ => C₂
  | addLeft C₁ Δ, C₂ => addLeft (C₁.comp C₂) Δ
  | addRight Γ C₁, C₂ => addRight Γ (C₁.comp C₂)
  | mulLeft C₁ Δ, C₂ => mulLeft (C₁.comp C₂) Δ
  | mulRight Γ C₁, C₂ => mulRight Γ (C₁.comp C₂)

@[simp, grind =] theorem hole_comp (C : BunchContext α) : hole.comp C = C := rfl

@[simp, grind =] theorem comp_addLeft (C₁ : BunchContext α) (Δ : Bunch α) (C₂ : BunchContext α) :
    (addLeft C₁ Δ).comp C₂ = addLeft (C₁.comp C₂) Δ := rfl

@[simp, grind =] theorem comp_addRight (Γ : Bunch α) (C₁ C₂ : BunchContext α) :
    (addRight Γ C₁).comp C₂ = addRight Γ (C₁.comp C₂) := rfl

@[simp, grind =] theorem comp_mulLeft (C₁ : BunchContext α) (Δ : Bunch α) (C₂ : BunchContext α) :
    (mulLeft C₁ Δ).comp C₂ = mulLeft (C₁.comp C₂) Δ := rfl

@[simp, grind =] theorem comp_mulRight (Γ : Bunch α) (C₁ C₂ : BunchContext α) :
    (mulRight Γ C₁).comp C₂ = mulRight Γ (C₁.comp C₂) := rfl

/-- Right identity `C.comp hole = C` for context composition. -/
@[simp, grind =] theorem comp_hole (C : BunchContext α) : C.comp hole = C := by
  induction C <;> simp [*]

/-- Filling a composed context `(C₁.comp C₂).fill Θ` equals `C₁.fill (C₂.fill Θ)`. -/
@[simp, grind =] theorem fill_comp (C₁ C₂ : BunchContext α) (Θ : Bunch α) :
    (C₁.comp C₂).fill Θ = C₁.fill (C₂.fill Θ) := by
  induction C₁ <;> simp [*]

/-- Associativity of context composition `(C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃)`. -/
theorem comp_assoc (C₁ C₂ C₃ : BunchContext α) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ <;> simp [*]

/-- Functorial action of `f : α → β` on contextual bunches `BunchContext α`. -/
@[expose] def map (f : α → β) : BunchContext α → BunchContext β
  | hole => hole
  | addLeft C Δ => addLeft (C.map f) (Δ.map f)
  | addRight Γ C => addRight (Γ.map f) (C.map f)
  | mulLeft C Δ => mulLeft (C.map f) (Δ.map f)
  | mulRight Γ C => mulRight (Γ.map f) (C.map f)

@[simp, grind =] theorem map_hole (f : α → β) :
    (hole : BunchContext α).map f = hole := rfl

@[simp, grind =] theorem map_addLeft (f : α → β) (C : BunchContext α) (Δ : Bunch α) :
    (addLeft C Δ).map f = addLeft (C.map f) (Δ.map f) := rfl

@[simp, grind =] theorem map_addRight (f : α → β) (Γ : Bunch α) (C : BunchContext α) :
    (addRight Γ C).map f = addRight (Γ.map f) (C.map f) := rfl

@[simp, grind =] theorem map_mulLeft (f : α → β) (C : BunchContext α) (Δ : Bunch α) :
    (mulLeft C Δ).map f = mulLeft (C.map f) (Δ.map f) := rfl

@[simp, grind =] theorem map_mulRight (f : α → β) (Γ : Bunch α) (C : BunchContext α) :
    (mulRight Γ C).map f = mulRight (Γ.map f) (C.map f) := rfl

/-- Naturality of `BunchContext.fill` with respect to `BunchContext.map` and `Bunch.map`. -/
@[simp, grind =] theorem map_fill (f : α → β) (C : BunchContext α) (Θ : Bunch α) :
    (C.map f).fill (Θ.map f) = (C.fill Θ).map f := by
  induction C <;> simp [*]

/-- Mapping the identity function `id` fixes every contextual bunch. -/
@[simp] theorem map_id (C : BunchContext α) : C.map id = C := by
  induction C <;> simp [*]

/-- Composition of `BunchContext.map` along `g ∘ f`. -/
theorem map_comp (g : β → γ) (f : α → β) (C : BunchContext α) :
    C.map (g ∘ f) = (C.map f).map g := by
  induction C <;> simp [*]

/-- Functoriality of `BunchContext.map` with respect to `BunchContext.comp`. -/
theorem map_comp_context (f : α → β) (C₁ C₂ : BunchContext α) :
    (C₁.comp C₂).map f = (C₁.map f).comp (C₂.map f) := by
  induction C₁ <;> simp [*]

/-- Finite set of leaf elements occurring in `C : BunchContext α`. -/
@[expose] def leafFinset [DecidableEq α] : BunchContext α → Finset α
  | hole => ∅
  | addLeft C Δ | mulLeft C Δ => C.leafFinset ∪ Δ.leafFinset
  | addRight Γ C | mulRight Γ C => Γ.leafFinset ∪ C.leafFinset

@[simp, grind =] theorem leafFinset_hole [DecidableEq α] :
    (hole : BunchContext α).leafFinset = ∅ := rfl

@[simp, grind =] theorem leafFinset_addLeft [DecidableEq α] (C : BunchContext α) (Δ : Bunch α) :
    (addLeft C Δ).leafFinset = C.leafFinset ∪ Δ.leafFinset := rfl

@[simp, grind =] theorem leafFinset_addRight [DecidableEq α] (Γ : Bunch α) (C : BunchContext α) :
    (addRight Γ C).leafFinset = Γ.leafFinset ∪ C.leafFinset := rfl

@[simp, grind =] theorem leafFinset_mulLeft [DecidableEq α] (C : BunchContext α) (Δ : Bunch α) :
    (mulLeft C Δ).leafFinset = C.leafFinset ∪ Δ.leafFinset := rfl

@[simp, grind =] theorem leafFinset_mulRight [DecidableEq α] (Γ : Bunch α) (C : BunchContext α) :
    (mulRight Γ C).leafFinset = Γ.leafFinset ∪ C.leafFinset := rfl

/-- `leafFinset` of `C.fill Θ` is `C.leafFinset ∪ Θ.leafFinset`. -/
@[simp, grind =] theorem leafFinset_fill [DecidableEq α] (C : BunchContext α) (Θ : Bunch α) :
    (C.fill Θ).leafFinset = C.leafFinset ∪ Θ.leafFinset := by
  induction C with
  | hole => simp
  | addLeft C Δ ih | mulLeft C Δ ih =>
    simp only [fill_addLeft, fill_mulLeft, Bunch.leafFinset_add, Bunch.leafFinset_mul, ih,
      leafFinset_addLeft, leafFinset_mulLeft, Finset.union_right_comm]
  | addRight Γ C ih | mulRight Γ C ih =>
    simp only [fill_addRight, fill_mulRight, Bunch.leafFinset_add, Bunch.leafFinset_mul, ih,
      leafFinset_addRight, leafFinset_mulRight, Finset.union_assoc]

/-- Filling `C` with `add Δ Δ'` preserves `hasMulUnit` whenever `C.fill Δ` has it. -/
theorem hasMulUnit_fill_add (C : BunchContext α) (Δ Δ' : Bunch α) :
    (C.fill Δ).hasMulUnit → (C.fill (.add Δ Δ')).hasMulUnit := by
  induction C with
  | hole => exact Or.inl
  | addLeft C Θ ih => exact fun h ↦ Or.imp ih id h
  | addRight Γ C ih => exact fun h ↦ Or.imp id ih h
  | mulLeft C Θ ih => exact fun h ↦ And.imp ih id h
  | mulRight Γ C ih => exact fun h ↦ And.imp id ih h

/-- Hole count of `(C.map some).fill Θ` equals `Θ.holeCount`. -/
@[simp, grind =] theorem holeCount_fill_map_some (C : BunchContext α) (Θ : Bunch (Option α)) :
    ((C.map some).fill Θ).holeCount = Θ.holeCount := by
  induction C <;> simp [*]

/-- Recovering a contextual bunch `BunchContext α` from a single-hole bunch
`b : Bunch (Option α)` satisfying `b.holeCount = 1`. -/
@[expose] def ofSingleHole : (b : Bunch (Option α)) → b.holeCount = 1 → BunchContext α
  | .leaf none, _ => .hole
  | .leaf (some _), h => False.elim (by simp at h)
  | .addUnit, h => False.elim (by simp at h)
  | .mulUnit, h => False.elim (by simp at h)
  | .add Γ Δ, h =>
    if hΓ : Γ.holeCount = 1 then
      .addLeft (ofSingleHole Γ hΓ) Δ.eraseHole
    else
      .addRight Γ.eraseHole (ofSingleHole Δ (by simp at h; omega))
  | .mul Γ Δ, h =>
    if hΓ : Γ.holeCount = 1 then
      .mulLeft (ofSingleHole Γ hΓ) Δ.eraseHole
    else
      .mulRight Γ.eraseHole (ofSingleHole Δ (by simp at h; omega))

/-- Left inverse law for `ofSingleHole`: decoding `(C.map some).fill (.leaf none)` recovers `C`. -/
theorem ofSingleHole_fill_map_some (C : BunchContext α)
    (h : ((C.map some).fill (.leaf none)).holeCount = 1) :
    ofSingleHole ((C.map some).fill (.leaf none)) h = C := by
  induction C with
  | hole => rfl
  | addLeft C Δ ih =>
    simp only [map_addLeft, fill_addLeft, ofSingleHole]
    split_ifs with hΓ
    · exact congrArg₂ addLeft (ih hΓ) (Bunch.eraseHole_map_some Δ)
    · exfalso; apply hΓ; simp
  | addRight Γ C ih =>
    simp only [map_addRight, fill_addRight, ofSingleHole]
    split_ifs with hΓ
    · exfalso; simp at hΓ
    · exact congrArg₂ addRight (Bunch.eraseHole_map_some Γ) (ih _)
  | mulLeft C Δ ih =>
    simp only [map_mulLeft, fill_mulLeft, ofSingleHole]
    split_ifs with hΓ
    · exact congrArg₂ mulLeft (ih hΓ) (Bunch.eraseHole_map_some Δ)
    · exfalso; apply hΓ; simp
  | mulRight Γ C ih =>
    simp only [map_mulRight, fill_mulRight, ofSingleHole]
    split_ifs with hΓ
    · exfalso; simp at hΓ
    · exact congrArg₂ mulRight (Bunch.eraseHole_map_some Γ) (ih _)

/-- Right inverse law for `ofSingleHole`: encoding `ofSingleHole b hb` recovers `b`. -/
theorem fill_map_some_ofSingleHole (b : Bunch (Option α)) (hb : b.holeCount = 1) :
    ((ofSingleHole b hb).map some).fill (.leaf none) = b := by
  induction b with
  | leaf x => cases x with | none => rfl | some _ => simp at hb
  | addUnit | mulUnit => simp at hb
  | add Γ Δ ihΓ ihΔ | mul Γ Δ ihΓ ihΔ =>
    simp only [ofSingleHole]
    split_ifs with hΓ
    · have hΔ : Δ.holeCount = 0 := by simp at hb; omega
      simp [ihΓ hΓ, Bunch.map_some_eraseHole hΔ]
    · have hΓ0 : Γ.holeCount = 0 := by simp at hb; omega
      simp [Bunch.map_some_eraseHole hΓ0, ihΔ _]

/-- Filling `ofSingleHole b hb` with `Θ` equals `b.substHole Θ`. -/
@[simp, grind =] theorem fill_ofSingleHole (b : Bunch (Option α)) (hb : b.holeCount = 1)
    (Θ : Bunch α) : (ofSingleHole b hb).fill Θ = b.substHole Θ := by
  induction b with
  | leaf x => cases x with | none => rfl | some _ => simp at hb
  | addUnit | mulUnit => simp at hb
  | add Γ Δ ihΓ ihΔ | mul Γ Δ ihΓ ihΔ =>
    simp only [ofSingleHole]
    split_ifs with hΓ
    · have hΔ : Δ.holeCount = 0 := by simp at hb; omega
      simp [ihΓ hΓ, Bunch.substHole_eraseHole hΔ]
    · have hΓ0 : Γ.holeCount = 0 := by simp at hb; omega
      simp [Bunch.substHole_eraseHole hΓ0, ihΔ _]

end Basic

end BunchContext

/-! ### Equivalence Between Contextual Bunches and Single-Hole Bunches -/

section SingleHoleEquiv

variable {α : Type u}

/-- Canonical equivalence between contextual bunches `BunchContext α` and single-hole bunches
`{ b : Bunch (Option α) // b.holeCount = 1 }`, identifying the hole `(·)` with `leaf none`. -/
@[expose] def bunchContextEquivSingleHole :
    BunchContext α ≃ { b : Bunch (Option α) // b.holeCount = 1 } where
  toFun C := ⟨(C.map some).fill (.leaf none), by simp⟩
  invFun b := BunchContext.ofSingleHole b.val b.property
  left_inv C := BunchContext.ofSingleHole_fill_map_some C _
  right_inv b := Subtype.ext (BunchContext.fill_map_some_ofSingleHole b.val b.property)

/-- Underlying `Bunch (Option α)` of `bunchContextEquivSingleHole C`. -/
@[simp, grind =] theorem bunchContextEquivSingleHole_apply (C : BunchContext α) :
    (bunchContextEquivSingleHole C).val = (C.map some).fill (.leaf none) := rfl

/-- Inverse application `bunchContextEquivSingleHole.symm b` equals
`BunchContext.ofSingleHole b.1 b.2`. -/
@[simp, grind =] theorem bunchContextEquivSingleHole_symm_apply
    (b : { b : Bunch (Option α) // b.holeCount = 1 }) :
    bunchContextEquivSingleHole.symm b = BunchContext.ofSingleHole b.val b.property := rfl

/-- Substituting `Θ` into `(C.map some).fill (.leaf none)` equals `C.fill Θ`. -/
@[simp, grind =] theorem substHole_fill_map_some (C : BunchContext α) (Θ : Bunch α) :
    ((C.map some).fill (.leaf none)).substHole Θ = C.fill Θ := by
  induction C <;> simp [*]

/-- Substituting `Θ` into the single-hole bunch corresponding to `C` equals `C.fill Θ`. -/
theorem substHole_bunchContextEquivSingleHole
    (C : BunchContext α) (Θ : Bunch α) :
    (bunchContextEquivSingleHole C).val.substHole Θ = C.fill Θ :=
  substHole_fill_map_some C Θ

/-- Filling `bunchContextEquivSingleHole.symm b` with `Θ` equals `b.1.substHole Θ`. -/
theorem fill_bunchContextEquivSingleHole_symm
    (b : { b : Bunch (Option α) // b.holeCount = 1 }) (Θ : Bunch α) :
    (bunchContextEquivSingleHole.symm b).fill Θ = b.val.substHole Θ := by
  simp

private lemma bind_map_some (Γ : Bunch α) (b : Bunch (Option α)) :
    (Γ.map some).bind (fun x ↦ Option.elim x b (Bunch.leaf ∘ some)) = Γ.map some := by
  induction Γ <;> simp [*]

private lemma fill_map_some_comp (C₁ C₂ : BunchContext α) :
    ((C₁.comp C₂).map some).fill (.leaf none) =
      ((C₁.map some).fill (.leaf none)).bind
        (fun x ↦ Option.elim x ((C₂.map some).fill (.leaf none)) (Bunch.leaf ∘ some)) := by
  induction C₁ <;> simp [bind_map_some, *]

/-- Context composition corresponds to hole substitution on single-hole bunches. -/
theorem bunchContextEquivSingleHole_comp (C₁ C₂ : BunchContext α) :
    (bunchContextEquivSingleHole (C₁.comp C₂)).val =
      (bunchContextEquivSingleHole C₁).val.bind
        (fun x ↦ Option.elim x (bunchContextEquivSingleHole C₂).val (Bunch.leaf ∘ some)) :=
  fill_map_some_comp C₁ C₂

end SingleHoleEquiv

/-! ### Coherent Equivalence on Bunches -/

/-- Coherent equivalence `Γ ≡ Γ'` on `Bunch α`: the least congruence relation satisfying the
commutative monoid equations for `(Bunch.add, Bunch.addUnit)` and `(Bunch.mul, Bunch.mulUnit)`. -/
inductive BunchEquiv {α : Type u} : Bunch α → Bunch α → Prop where
  /-- Reflexivity of coherent equivalence. -/
  | refl (Γ : Bunch α) : BunchEquiv Γ Γ
  /-- Symmetry of coherent equivalence. -/
  | symm {Γ Γ' : Bunch α} : BunchEquiv Γ Γ' → BunchEquiv Γ' Γ
  /-- Transitivity of coherent equivalence. -/
  | trans {Γ Γ' Γ'' : Bunch α} : BunchEquiv Γ Γ' → BunchEquiv Γ' Γ'' → BunchEquiv Γ Γ''
  /-- Commutativity of additive combination `Γ ; Δ ≡ Δ ; Γ`. -/
  | add_comm (Γ Δ : Bunch α) : BunchEquiv (.add Γ Δ) (.add Δ Γ)
  /-- Associativity of additive combination `(Γ ; Δ) ; Θ ≡ Γ ; (Δ ; Θ)`. -/
  | add_assoc (Γ Δ Θ : Bunch α) : BunchEquiv (.add (.add Γ Δ) Θ) (.add Γ (.add Δ Θ))
  /-- Left unit law for additive combination `∅₊ ; Γ ≡ Γ`. -/
  | add_unit_left (Γ : Bunch α) : BunchEquiv (.add .addUnit Γ) Γ
  /-- Commutativity of multiplicative combination `Γ , Δ ≡ Δ , Γ`. -/
  | mul_comm (Γ Δ : Bunch α) : BunchEquiv (.mul Γ Δ) (.mul Δ Γ)
  /-- Associativity of multiplicative combination `(Γ , Δ) , Θ ≡ Γ , (Δ , Θ)`. -/
  | mul_assoc (Γ Δ Θ : Bunch α) : BunchEquiv (.mul (.mul Γ Δ) Θ) (.mul Γ (.mul Δ Θ))
  /-- Left unit law for multiplicative combination `∅ₓ , Γ ≡ Γ`. -/
  | mul_unit_left (Γ : Bunch α) : BunchEquiv (.mul .mulUnit Γ) Γ
  /-- Congruence of additive combination. -/
  | add_congr {Γ Γ' Δ Δ' : Bunch α} :
      BunchEquiv Γ Γ' → BunchEquiv Δ Δ' → BunchEquiv (.add Γ Δ) (.add Γ' Δ')
  /-- Congruence of multiplicative combination. -/
  | mul_congr {Γ Γ' Δ Δ' : Bunch α} :
      BunchEquiv Γ Γ' → BunchEquiv Δ Δ' → BunchEquiv (.mul Γ Δ) (.mul Γ' Δ')

/-- Scoped infix notation `≡` for `BunchEquiv`. -/
scoped infix:50 " ≡ " => BunchEquiv

attribute [refl] BunchEquiv.refl
attribute [symm] BunchEquiv.symm
attribute [trans] BunchEquiv.trans

namespace BunchEquiv

section Basic

variable {α : Type u} {β : Type v}

/-- `BunchEquiv` is an equivalence relation on `Bunch α`. -/
theorem equivalence (α : Type u) : Equivalence (@BunchEquiv α) :=
  ⟨BunchEquiv.refl, BunchEquiv.symm, BunchEquiv.trans⟩

/-- Canonical `Setoid (Bunch α)` induced by coherent equivalence `BunchEquiv`. -/
instance instSetoid (α : Type u) : Setoid (Bunch α) where
  r := BunchEquiv
  iseqv := equivalence α

/-- `Trans` instance enabling `calc` chains over `≡`. -/
instance instTrans : Trans (@BunchEquiv α) BunchEquiv BunchEquiv where
  trans := BunchEquiv.trans

/-- Right unit law for additive combination `Γ ; ∅₊ ≡ Γ`. -/
theorem add_unit_right (Γ : Bunch α) : .add Γ .addUnit ≡ Γ :=
  (add_comm Γ .addUnit).trans (add_unit_left Γ)

/-- Right unit law for multiplicative combination `Γ , ∅ₓ ≡ Γ`. -/
theorem mul_unit_right (Γ : Bunch α) : .mul Γ .mulUnit ≡ Γ :=
  (mul_comm Γ .mulUnit).trans (mul_unit_left Γ)

/-- Left congruence of additive combination. -/
theorem add_congr_left {Γ Γ' : Bunch α} (Δ : Bunch α) (h : Γ ≡ Γ') :
    .add Γ Δ ≡ .add Γ' Δ :=
  h.add_congr (refl Δ)

/-- Right congruence of additive combination. -/
theorem add_congr_right (Γ : Bunch α) {Δ Δ' : Bunch α} (h : Δ ≡ Δ') :
    .add Γ Δ ≡ .add Γ Δ' :=
  (refl Γ).add_congr h

/-- Left congruence of multiplicative combination. -/
theorem mul_congr_left {Γ Γ' : Bunch α} (Δ : Bunch α) (h : Γ ≡ Γ') :
    .mul Γ Δ ≡ .mul Γ' Δ :=
  h.mul_congr (refl Δ)

/-- Right congruence of multiplicative combination. -/
theorem mul_congr_right (Γ : Bunch α) {Δ Δ' : Bunch α} (h : Δ ≡ Δ') :
    .mul Γ Δ ≡ .mul Γ Δ' :=
  (refl Γ).mul_congr h

/-- Contextual congruence: coherent equivalence is preserved under filling
any `C : BunchContext α`. -/
theorem fill_congr {C : BunchContext α} {Δ Δ' : Bunch α} (h : Δ ≡ Δ') :
    C.fill Δ ≡ C.fill Δ' := by
  induction C with
  | hole => exact h
  | addLeft C Θ ih => exact ih.add_congr_left Θ
  | addRight Γ C ih => exact add_congr_right Γ ih
  | mulLeft C Θ ih => exact ih.mul_congr_left Θ
  | mulRight Γ C ih => exact mul_congr_right Γ ih

/-- Functoriality of coherent equivalence under `Bunch.map f`. -/
theorem map {f : α → β} {Γ Γ' : Bunch α} (h : Γ ≡ Γ') :
    Γ.map f ≡ Γ'.map f := by
  induction h with
  | refl Γ => exact refl (Γ.map f)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_comm Γ Δ => exact add_comm (Γ.map f) (Δ.map f)
  | add_assoc Γ Δ Θ => exact add_assoc (Γ.map f) (Δ.map f) (Θ.map f)
  | add_unit_left Γ => exact add_unit_left (Γ.map f)
  | mul_comm Γ Δ => exact mul_comm (Γ.map f) (Δ.map f)
  | mul_assoc Γ Δ Θ => exact mul_assoc (Γ.map f) (Δ.map f) (Θ.map f)
  | mul_unit_left Γ => exact mul_unit_left (Γ.map f)
  | add_congr _ _ ih₁ ih₂ => exact ih₁.add_congr ih₂
  | mul_congr _ _ ih₁ ih₂ => exact ih₁.mul_congr ih₂

/-- Coherent equivalence preserves `Bunch.hasMulUnit`. -/
theorem hasMulUnit_iff {Γ Γ' : Bunch α} (h : Γ ≡ Γ') :
    Γ.hasMulUnit ↔ Γ'.hasMulUnit := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_comm => simp [or_comm]
  | add_assoc => simp [or_assoc]
  | add_unit_left => simp
  | mul_comm => simp [and_comm]
  | mul_assoc => simp [and_assoc]
  | mul_unit_left => simp
  | add_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Coherent equivalence preserves `Bunch.leafFinset`. -/
theorem leafFinset_eq [DecidableEq α] {Γ Γ' : Bunch α} (h : Γ ≡ Γ') :
    Γ.leafFinset = Γ'.leafFinset := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_comm | mul_comm => simp [Finset.union_comm]
  | add_assoc | mul_assoc => simp [Finset.union_assoc]
  | add_unit_left | mul_unit_left => simp
  | add_congr _ _ ih₁ ih₂ | mul_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end Basic

end BunchEquiv

/-! ### Bunch-Extension Relation -/

/-- Bunch-extension relation `Γ ⪰ Γ'` on `Bunch α`: the least transitive relation closed under
context-respecting additive weakening (`Γ ≡ C(Δ ; Δ')` and `Γ' ≡ C(Δ)`). -/
inductive BunchExt {α : Type u} : Bunch α → Bunch α → Prop where
  /-- Context-respecting additive weakening: if `Γ ≡ C(Δ ; Δ')` and `Γ' ≡ C(Δ)`,
  then `Γ ⪰ Γ'`. -/
  | weakening {Γ Γ' : Bunch α} (C : BunchContext α) (Δ Δ' : Bunch α)
      (h : Γ ≡ C.fill (.add Δ Δ')) (h' : Γ' ≡ C.fill Δ) : BunchExt Γ Γ'
  /-- Transitivity of bunch extension. -/
  | trans {Γ Γ' Γ'' : Bunch α} : BunchExt Γ Γ' → BunchExt Γ' Γ'' → BunchExt Γ Γ''

/-- Scoped infix notation `⪰` for `BunchExt`. -/
scoped infix:50 " ⪰ " => BunchExt

namespace BunchExt

section Basic

variable {α : Type u} {β : Type v}

/-- `Trans` instance enabling `calc` chains over `⪰`. -/
instance instTrans : Trans (@BunchExt α) BunchExt BunchExt where
  trans := BunchExt.trans

/-- Reflexivity `Γ ⪰ Γ` derived via `BunchExt.weakening .hole Γ .addUnit`. -/
@[refl] theorem refl (Γ : Bunch α) : Γ ⪰ Γ :=
  weakening .hole Γ .addUnit (BunchEquiv.add_unit_right Γ).symm (BunchEquiv.refl Γ)

/-- Every coherent equivalence `Γ ≡ Γ'` induces a bunch extension `Γ ⪰ Γ'`. -/
theorem of_equiv {Γ Γ' : Bunch α} (h : Γ ≡ Γ') : Γ ⪰ Γ' :=
  weakening .hole Γ' .addUnit
    (h.trans (BunchEquiv.add_unit_right Γ').symm) (BunchEquiv.refl Γ')

/-- Mixed `Trans` instance allowing `≡` followed by `⪰` in `calc`. -/
instance instTransEquivExt : Trans (@BunchEquiv α) BunchExt BunchExt where
  trans h₁ h₂ := (of_equiv h₁).trans h₂

/-- Mixed `Trans` instance allowing `⪰` followed by `≡` in `calc`. -/
instance instTransExtEquiv : Trans (@BunchExt α) BunchEquiv BunchExt where
  trans h₁ h₂ := h₁.trans (of_equiv h₂)

/-- Left congruence of `BunchExt` with respect to `BunchEquiv`. -/
theorem congr_left {Γ₁ Γ₂ Δ : Bunch α} (h : Γ₁ ⪰ Δ) (heq : Γ₁ ≡ Γ₂) : Γ₂ ⪰ Δ :=
  (of_equiv heq.symm).trans h

/-- Right congruence of `BunchExt` with respect to `BunchEquiv`. -/
theorem congr_right {Γ Δ₁ Δ₂ : Bunch α} (h : Γ ⪰ Δ₁) (heq : Δ₁ ≡ Δ₂) : Γ ⪰ Δ₂ :=
  h.trans (of_equiv heq)

/-- Context monotonicity: `Γ ⪰ Γ'` implies `C.fill Γ ⪰ C.fill Γ'` for any `C : BunchContext α`. -/
theorem context_mono {C : BunchContext α} {Γ Γ' : Bunch α} (h : Γ ⪰ Γ') :
    C.fill Γ ⪰ C.fill Γ' := by
  induction h with
  | weakening C₀ Δ Δ' h₁ h₂ =>
    refine weakening (C.comp C₀) Δ Δ' ?_ ?_
    · rw [BunchContext.fill_comp]
      exact BunchEquiv.fill_congr h₁
    · rw [BunchContext.fill_comp]
      exact BunchEquiv.fill_congr h₂
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Left additive projection `Γ ; Δ ⪰ Γ`. -/
theorem add_left (Γ Δ : Bunch α) : .add Γ Δ ⪰ Γ :=
  weakening .hole Γ Δ (BunchEquiv.refl (.add Γ Δ)) (BunchEquiv.refl Γ)

/-- Right additive projection `Γ ; Δ ⪰ Δ`. -/
theorem add_right (Γ Δ : Bunch α) : .add Γ Δ ⪰ Δ :=
  weakening .hole Δ Γ (BunchEquiv.add_comm Γ Δ) (BunchEquiv.refl Δ)

/-- Every bunch `Γ` extends the additive unit `addUnit`. -/
theorem addUnit_le (Γ : Bunch α) : Γ ⪰ .addUnit :=
  weakening .hole .addUnit Γ (BunchEquiv.add_unit_left Γ).symm (BunchEquiv.refl .addUnit)

/-- Monotonicity of `Bunch.add` in both arguments with respect to `BunchExt`. -/
theorem add_mono {Γ₁ Γ₂ Δ₁ Δ₂ : Bunch α} (hΓ : Γ₁ ⪰ Γ₂) (hΔ : Δ₁ ⪰ Δ₂) :
    .add Γ₁ Δ₁ ⪰ .add Γ₂ Δ₂ :=
  (context_mono (C := .addLeft .hole Δ₁) hΓ).trans
    (context_mono (C := .addRight Γ₂ .hole) hΔ)

/-- Monotonicity of `Bunch.mul` in both arguments with respect to `BunchExt`. -/
theorem mul_mono {Γ₁ Γ₂ Δ₁ Δ₂ : Bunch α} (hΓ : Γ₁ ⪰ Γ₂) (hΔ : Δ₁ ⪰ Δ₂) :
    .mul Γ₁ Δ₁ ⪰ .mul Γ₂ Δ₂ :=
  (context_mono (C := .mulLeft .hole Δ₁) hΓ).trans
    (context_mono (C := .mulRight Γ₂ .hole) hΔ)

/-- Functoriality of bunch extension under `Bunch.map f`. -/
theorem map {f : α → β} {Γ Γ' : Bunch α} (h : Γ ⪰ Γ') :
    Γ.map f ⪰ Γ'.map f := by
  induction h with
  | weakening C Δ Δ' h₁ h₂ =>
    refine weakening (C.map f) (Δ.map f) (Δ'.map f) ?_ ?_
    · rw [← Bunch.map_add, BunchContext.map_fill]
      exact BunchEquiv.map h₁
    · rw [BunchContext.map_fill]
      exact BunchEquiv.map h₂
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Monotonicity of `Bunch.hasMulUnit` along `BunchExt`: if `Γ ⪰ Γ'` and `Γ'.hasMulUnit`, then
`Γ.hasMulUnit`. -/
theorem hasMulUnit_of_hasMulUnit {Γ Γ' : Bunch α} (h : Γ ⪰ Γ') (h' : Γ'.hasMulUnit) :
    Γ.hasMulUnit := by
  induction h with
  | weakening C Δ Δ' h₁ h₂ =>
    rw [BunchEquiv.hasMulUnit_iff h₁]
    exact C.hasMulUnit_fill_add Δ Δ' ((BunchEquiv.hasMulUnit_iff h₂).mp h')
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ h')

/-- Leaf support inclusion along `BunchExt`: if `Γ ⪰ Γ'`, then `Γ'.leafFinset ⊆ Γ.leafFinset`. -/
theorem leafFinset_subset [DecidableEq α] {Γ Γ' : Bunch α} (h : Γ ⪰ Γ') :
    Γ'.leafFinset ⊆ Γ.leafFinset := by
  induction h with
  | weakening C Δ Δ' h₁ h₂ =>
    rw [BunchEquiv.leafFinset_eq h₁, BunchEquiv.leafFinset_eq h₂]
    simp only [BunchContext.leafFinset_fill, Bunch.leafFinset_add]
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- Left `BunchEquiv` congruence for `BunchExt` as a bi-implication. -/
theorem bunchExt_congr_left {Γ₁ Γ₂ Δ : Bunch α} (heq : Γ₁ ≡ Γ₂) :
    (Γ₁ ⪰ Δ) ↔ (Γ₂ ⪰ Δ) :=
  ⟨fun h ↦ h.congr_left heq, fun h ↦ h.congr_left heq.symm⟩

/-- Right `BunchEquiv` congruence for `BunchExt` as a bi-implication. -/
theorem bunchExt_congr_right (Γ : Bunch α) {Δ₁ Δ₂ : Bunch α} (heq : Δ₁ ≡ Δ₂) :
    (Γ ⪰ Δ₁) ↔ (Γ ⪰ Δ₂) :=
  ⟨fun h ↦ h.congr_right heq, fun h ↦ h.congr_right heq.symm⟩

end Basic

end BunchExt

namespace Bunch

section MulUnitCharacterization

variable {α : Type u}

/-- Characterization of bunch extension to the multiplicative unit: `Γ ⪰ .mulUnit` holds if and
only if `Γ.hasMulUnit` holds. -/
theorem bunchExt_mulUnit_iff {Γ : Bunch α} : (Γ ⪰ .mulUnit) ↔ Γ.hasMulUnit := by
  refine ⟨fun h ↦ h.hasMulUnit_of_hasMulUnit trivial, fun h ↦ ?_⟩
  induction Γ with
  | leaf _ | addUnit => exact False.elim h
  | mulUnit => exact BunchExt.refl .mulUnit
  | add Γ Δ ihΓ ihΔ =>
    rcases h with hΓ | hΔ
    · exact (BunchExt.add_left Γ Δ).trans (ihΓ hΓ)
    · exact (BunchExt.add_right Γ Δ).trans (ihΔ hΔ)
  | mul Γ Δ ihΓ ihΔ =>
    exact (BunchExt.mul_mono (ihΓ h.1) (ihΔ h.2)).congr_right (BunchEquiv.mul_unit_left .mulUnit)

/-- Non-vacuity witness: `addUnit` does not extend `mulUnit`. -/
theorem not_addUnit_bunchExt_mulUnit : ¬ BunchExt (addUnit : Bunch α) mulUnit :=
  fun h ↦ bunchExt_mulUnit_iff.mp h

/-- Non-vacuity witness: a composite bunch with accessible multiplicative units in both
multiplicative factors extends `mulUnit`. -/
theorem mul_add_mulUnit_bunchExt_mulUnit (a b : α) :
    BunchExt (mul (add (leaf a) mulUnit) (add mulUnit (leaf b))) mulUnit :=
  bunchExt_mulUnit_iff.mpr ⟨Or.inr trivial, Or.inl trivial⟩

end MulUnitCharacterization

end Bunch

end PaperLib.BunchedLogic
