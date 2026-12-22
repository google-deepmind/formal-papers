module

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Generalized Effect Algebras and Effect Algebras

This module develops the foundational axiomatic and order-theoretic calculus of Foulis–Bennett
generalized effect algebras (`Order.GeneralizedEffectAlgebra`) and effect algebras
(`Order.EffectAlgebra`) under standard Lean axioms:

- **Generalized effect algebras (`Order.GeneralizedEffectAlgebra`)**: partial commutative
  associative monoids with zero `(E, ⊕, 0)` satisfying left cancellation and positivity,
  orthogonality (`Ortho`), totalized partial addition (`oadd`), the induced natural partial order
  (`PartialOrder E`, `OrderBot E` with `⊥ = 0`), order monotonicity, partial subtraction (`osub`),
  and the cancellation-subtraction identity
  `osub (oadd a b) (oadd c d) = oadd (osub a c) (osub b d)`.
- **Effect algebras (`Order.EffectAlgebra`)**: generalized effect algebras equipped with a top unit
  `1` and orthocomplementation `compl`, inducing `BoundedOrder E` (`⊤ = 1`), order antitonicity,
  subsingleton and nontriviality characterizations (`0 = 1` vs `0 ≠ 1`), the minimal 4-axiom
  Foulis–Bennett constructor (`Order.EffectAlgebra.ofAxioms`), principal lower interval effect
  algebras (`Order.GeneralizedEffectAlgebra.Interval a` for `[0, a]`), and scoped
  universe-polymorphic instances (`Order.EffectAlgebra.Instances`) on `Bool`, `ULift Bool`,
  `PUnit`, and Cartesian products `E₁ × E₂`.

## Main declarations

- `Order.GeneralizedEffectAlgebra`, `Order.GeneralizedEffectAlgebra.ext`,
  `Order.GeneralizedEffectAlgebra.Ortho`, `Order.GeneralizedEffectAlgebra.oadd`,
  `Order.GeneralizedEffectAlgebra.osub`, `Order.GeneralizedEffectAlgebra.osub_oadd_osub`.
- `Order.EffectAlgebra`, `Order.EffectAlgebra.ext`, `Order.EffectAlgebra.compl`,
  `Order.EffectAlgebra.subsingleton_iff_zero_eq_one`,
  `Order.EffectAlgebra.nontrivial_iff_zero_ne_one`, `Order.EffectAlgebra.ofAxioms`.
- `Order.GeneralizedEffectAlgebra.Interval`,
  `Order.GeneralizedEffectAlgebra.Interval.instEffectAlgebra`,
  `Order.GeneralizedEffectAlgebra.Interval.oadd?_eq_some_iff`,
  `Order.GeneralizedEffectAlgebra.Interval.ortho_iff`,
  `Order.GeneralizedEffectAlgebra.Interval.coe_oadd`,
  `Order.GeneralizedEffectAlgebra.Interval.coe_osub`,
  `Order.GeneralizedEffectAlgebra.Interval.le_iff`.
- Scoped canonical instances (`open scoped Order.EffectAlgebra.Instances`):
  `Order.instEffectAlgebraBool`, `Order.instEffectAlgebraULiftBool`,
  `Order.instEffectAlgebraPUnit`, `Order.instGeneralizedEffectAlgebraProd`,
  `Order.instEffectAlgebraProd`.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Order

/-! ### Generalized Effect Algebras -/

/-- A *generalized effect algebra* `(E, ⊕, 0)` in the sense of Foulis and Bennett: a partial
commutative associative monoid with identity `0`, left cancellation, and positivity
(`a ⊕ b = 0 → a = 0`). -/
class GeneralizedEffectAlgebra (E : Type u) extends Zero E where
  /-- Partial binary addition `a ⊕ b`, returning `some s` when `a` and `b` are orthogonal. -/
  oadd? : E → E → Option E
  /-- Commutativity of partial addition: `a ⊕ b = b ⊕ a`. -/
  oadd?_comm : ∀ a b : E, oadd? a b = oadd? b a
  /-- Associativity of partial addition: `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)`. -/
  oadd?_assoc : ∀ a b c : E,
    (oadd? a b).bind (fun ab ↦ oadd? ab c) = (oadd? b c).bind (fun bc ↦ oadd? a bc)
  /-- Left identity law for `0`: `0 ⊕ a = some a`. -/
  zero_oadd? : ∀ a : E, oadd? 0 a = some a
  /-- Left cancellation for defined partial sums: `a ⊕ b = some s → a ⊕ c = some s → b = c`. -/
  oadd?_cancel : ∀ ⦃a b c s : E⦄, oadd? a b = some s → oadd? a c = some s → b = c
  /-- Positivity: if `a ⊕ b = some 0`, then `a = 0`. -/
  eq_zero_of_oadd?_eq_zero : ∀ ⦃a b : E⦄, oadd? a b = some 0 → a = 0

attribute [simp, grind =] GeneralizedEffectAlgebra.zero_oadd?

namespace GeneralizedEffectAlgebra

/-- Extensionality for `GeneralizedEffectAlgebra` instances on the same carrier `E`. -/
@[ext]
theorem ext {E : Type u} {G₁ G₂ : GeneralizedEffectAlgebra E}
    (h : ∀ a b : E, @oadd? E G₁ a b = @oadd? E G₂ a b) : G₁ = G₂ := by
  have hz : @Zero.zero E G₁.toZero = @Zero.zero E G₂.toZero := by
    have h1 := (@oadd?_comm E G₁ (@Zero.zero E G₂.toZero) (@Zero.zero E G₁.toZero)).trans
      (@zero_oadd? E G₁ _)
    have h2 := (h (@Zero.zero E G₂.toZero) (@Zero.zero E G₁.toZero)).trans (@zero_oadd? E G₂ _)
    exact Option.some.inj (h2.symm.trans h1)
  cases G₁ with
  | @mk z₁ f₁ _ _ _ _ _ =>
    cases G₂ with
    | @mk z₂ f₂ _ _ _ _ _ =>
      cases z₁; cases z₂; subst hz
      have hf : f₁ = f₂ := funext fun a ↦ funext fun b ↦ h a b
      subst hf; rfl

section CoreOps

variable {E : Type*} [GeneralizedEffectAlgebra E]

/-- Orthogonality relation `Ortho a b` (`a ⊥ b`): `oadd? a b` is defined (`some _`). -/
def Ortho (a b : E) : Prop := (oadd? a b).isSome

/-- Definitional characterization of `Order.GeneralizedEffectAlgebra.Ortho`. -/
theorem ortho_def (a b : E) : Ortho a b ↔ (oadd? a b).isSome := by rfl

/-- Totalized partial sum `oadd a b` (`a ⊕ b`), returning `0` when undefined. -/
def oadd (a b : E) : E := (oadd? a b).getD 0

/-- Definitional characterization of `Order.GeneralizedEffectAlgebra.oadd`. -/
theorem oadd_def (a b : E) : oadd a b = (oadd? a b).getD 0 := by rfl

/-- Right identity law for `0` in `oadd?`: `a ⊕ 0 = some a`. -/
@[simp, grind =] theorem oadd?_zero (a : E) : oadd? a 0 = some a := by rw [oadd?_comm, zero_oadd?]

/-- When `Ortho a b`, `oadd? a b` equals `some (oadd a b)`. -/
theorem oadd?_eq_some {a b : E} (h : Ortho a b) : oadd? a b = some (oadd a b) := by
  rcases hopt : oadd? a b with _ | s
  · simp [Ortho, hopt] at h
  · simp [oadd, hopt]

/-- When `¬ Ortho a b`, `oadd? a b = none`. -/
theorem oadd?_eq_none {a b : E} (h : ¬ Ortho a b) : oadd? a b = none :=
  Option.not_isSome_iff_eq_none.mp h

/-- When `¬ Ortho a b`, totalized `oadd a b` defaults to `0`. -/
theorem oadd_of_not_ortho {a b : E} (h : ¬ Ortho a b) : oadd a b = 0 := by
  simp [oadd, oadd?_eq_none h]

/-- Characterization of `oadd? a b = some c` as `Ortho a b ∧ oadd a b = c`. -/
theorem oadd?_eq_some_iff {a b c : E} : oadd? a b = some c ↔ Ortho a b ∧ oadd a b = c :=
  ⟨fun h ↦ ⟨by simp [Ortho, h], by simp [oadd, h]⟩, fun ⟨h, hc⟩ ↦ hc ▸ oadd?_eq_some h⟩

/-- Commutativity of `oadd`: `oadd a b = oadd b a`. -/
@[grind =] theorem oadd_comm (a b : E) : oadd a b = oadd b a := by simp [oadd, oadd?_comm]

/-- Symmetry of `Ortho`: `Ortho a b ↔ Ortho b a`. -/
@[grind =] theorem ortho_comm (a b : E) : Ortho a b ↔ Ortho b a := by simp [Ortho, oadd?_comm]

/-- Symmetry of `Ortho` in implication form. -/
theorem Ortho.symm {a b : E} (h : Ortho a b) : Ortho b a := (ortho_comm a b).mp h

/-- `0` is orthogonal to every element on the left. -/
@[simp] theorem ortho_zero_left (a : E) : Ortho 0 a := by simp [Ortho]

/-- `0` is a left identity for `oadd`. -/
@[simp, grind =] theorem oadd_zero_left (a : E) : oadd 0 a = a := by simp [oadd]

/-- `0` is orthogonal to every element on the right. -/
@[simp] theorem ortho_zero_right (a : E) : Ortho a 0 := by simp [Ortho]

/-- `0` is a right identity for `oadd`. -/
@[simp, grind =] theorem oadd_zero_right (a : E) : oadd a 0 = a := by simp [oadd]

/-- Option-level associativity when `Ortho a b` and `Ortho b c`. -/
theorem oadd?_assoc_of_ortho {a b c : E} (hab : Ortho a b) (hbc : Ortho b c) :
    oadd? (oadd a b) c = oadd? a (oadd b c) := by
  have h := oadd?_assoc a b c
  rwa [oadd?_eq_some hab, oadd?_eq_some hbc, Option.bind_some, Option.bind_some] at h

/-- If `a ⊥ b` and `(a ⊕ b) ⊥ c`, then `b ⊥ c`. -/
theorem ortho_right_of_ortho_oadd_left {a b c : E} (hab : Ortho a b)
    (hc : Ortho (oadd a b) c) : Ortho b c := by
  by_contra hbc; have hassoc := oadd?_assoc a b c
  rw [oadd?_eq_some hab, oadd?_eq_none hbc, Option.bind_some, Option.bind_none] at hassoc
  simp [Ortho, hassoc] at hc

/-- If `b ⊥ c` and `a ⊥ (b ⊕ c)`, then `a ⊥ b`. -/
theorem ortho_left_of_ortho_oadd_right {a b c : E} (hbc : Ortho b c)
    (ha : Ortho a (oadd b c)) : Ortho a b := by
  rw [ortho_comm] at hbc ha ⊢; rw [oadd_comm] at ha; exact ortho_right_of_ortho_oadd_left hbc ha

/-- Associativity of orthogonality when `a ⊥ b` and `b ⊥ c`. -/
theorem ortho_assoc_iff {a b c : E} (hab : Ortho a b) (hbc : Ortho b c) :
    Ortho (oadd a b) c ↔ Ortho a (oadd b c) := by
  rw [ortho_def, ortho_def, oadd?_assoc_of_ortho hab hbc]

/-- Associativity of `oadd` when `a ⊥ b` and `b ⊥ c`. -/
theorem oadd_assoc {a b c : E} (hab : Ortho a b) (hbc : Ortho b c) :
    oadd (oadd a b) c = oadd a (oadd b c) := by
  rw [oadd_def (oadd a b) c, oadd_def a (oadd b c), oadd?_assoc_of_ortho hab hbc]

/-- Positivity on the left: if `Ortho a b` and `oadd a b = 0`, then `a = 0`. -/
theorem eq_zero_of_oadd_eq_zero {a b : E} (h : Ortho a b) (h0 : oadd a b = 0) : a = 0 :=
  eq_zero_of_oadd?_eq_zero (by rw [oadd?_eq_some h, h0])

/-- Positivity on the right: if `Ortho a b` and `oadd a b = 0`, then `b = 0`. -/
theorem eq_zero_right_of_oadd_eq_zero {a b : E} (h : Ortho a b) (h0 : oadd a b = 0) : b = 0 :=
  eq_zero_of_oadd_eq_zero h.symm (by rwa [oadd_comm])

/-- Left cancellation for `oadd`. -/
theorem oadd_left_cancel {a b c : E} (hab : Ortho a b) (hac : Ortho a c)
    (h : oadd a b = oadd a c) : b = c :=
  oadd?_cancel (oadd?_eq_some hab) (by rw [oadd?_eq_some hac, h])

/-- Right cancellation for `oadd`. -/
theorem oadd_right_cancel {a b c : E} (hac : Ortho a c) (hbc : Ortho b c)
    (h : oadd a c = oadd b c) : a = b := by
  rw [oadd_comm a c, oadd_comm b c] at h; exact oadd_left_cancel hac.symm hbc.symm h

/-- When `Ortho a b`, `oadd a b = a ↔ b = 0`. -/
theorem oadd_eq_self_iff_right {a b : E} (hab : Ortho a b) : oadd a b = a ↔ b = 0 :=
  ⟨fun h ↦ oadd_left_cancel hab (ortho_zero_right a) (by rw [oadd_zero_right]; exact h),
   fun h ↦ by subst h; exact oadd_zero_right a⟩

/-- When `Ortho a b`, `oadd a b = b ↔ a = 0`. -/
theorem oadd_eq_self_iff_left {a b : E} (hab : Ortho a b) : oadd a b = b ↔ a = 0 := by
  rw [oadd_comm]; exact oadd_eq_self_iff_right hab.symm

end CoreOps

/-! ### Natural Partial Order and Bottom Element -/

section PartialOrder

variable {E : Type*} [GeneralizedEffectAlgebra E]

/-- Natural partial order on a generalized effect algebra: `a ≤ b ↔ ∃ c, oadd? a c = some b`. -/
instance (priority := 100) instPartialOrder : PartialOrder E where
  le a b := ∃ c, oadd? a c = some b
  le_refl a := ⟨0, oadd?_zero a⟩
  le_trans a b c := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩; have hassoc := oadd?_assoc a u v
    rw [hu, Option.bind_some] at hassoc
    rcases huv : oadd? u v with _ | w
    · rw [huv, Option.bind_none, hv] at hassoc; cases hassoc
    · rw [huv, Option.bind_some, hv] at hassoc; exact ⟨w, hassoc.symm⟩
  le_antisymm a b := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩; have hassoc := oadd?_assoc a u v
    rw [hu, Option.bind_some] at hassoc
    rcases huv : oadd? u v with _ | w
    · rw [huv, Option.bind_none, hv] at hassoc; cases hassoc
    · rw [huv, Option.bind_some, hv] at hassoc
      obtain rfl : w = 0 := oadd?_cancel hassoc.symm (oadd?_zero a)
      obtain rfl : u = 0 := eq_zero_of_oadd?_eq_zero huv
      rw [oadd?_zero] at hu; exact Option.some.inj hu

/-- Bottom-element instance on a generalized effect algebra, with `⊥ = 0`. -/
instance (priority := 100) instOrderBot : OrderBot E where
  bot := 0
  bot_le a := ⟨a, zero_oadd? a⟩

/-- In any generalized effect algebra, `⊥ = 0`. -/
@[simp, grind =] theorem bot_eq_zero : (⊥ : E) = 0 := by rfl

/-- Every element in a generalized effect algebra satisfies `0 ≤ a`. -/
@[simp] theorem zero_le (a : E) : (0 : E) ≤ a := bot_le (a := a)

/-- An element satisfies `a ≤ 0` if and only if `a = 0`. -/
@[simp, grind =] theorem le_zero_iff {a : E} : a ≤ 0 ↔ a = 0 := le_bot_iff

/-- Definitional characterization of `a ≤ b` via `oadd?`. -/
theorem le_def {a b : E} : a ≤ b ↔ ∃ c, oadd? a c = some b := by rfl

/-- Alias for `Order.GeneralizedEffectAlgebra.le_def`. -/
theorem le_iff_exists_oadd? {a b : E} : a ≤ b ↔ ∃ c, oadd? a c = some b := by rfl

/-- Characterization of `a ≤ b` via `Ortho` and `oadd`. -/
theorem le_iff_exists_oadd {a b : E} : a ≤ b ↔ ∃ c, Ortho a c ∧ oadd a c = b := by
  simp only [le_def, oadd?_eq_some_iff]

/-- If `Ortho a b`, then `a ≤ oadd a b`. -/
theorem le_oadd_left {a b : E} (h : Ortho a b) : a ≤ oadd a b := ⟨b, oadd?_eq_some h⟩

/-- If `Ortho a b`, then `b ≤ oadd a b`. -/
theorem le_oadd_right {a b : E} (h : Ortho a b) : b ≤ oadd a b :=
  oadd_comm a b ▸ le_oadd_left h.symm

/-- Downward closure of orthogonality on the right. -/
theorem ortho_of_le_right {a b c : E} (hbc : b ≤ c) (hac : Ortho a c) : Ortho a b := by
  rcases hbc with ⟨d, hd⟩; have hassoc := oadd?_assoc a b d
  rw [hd, Option.bind_some, oadd?_eq_some hac] at hassoc
  by_contra hab; rw [oadd?_eq_none hab, Option.bind_none] at hassoc; cases hassoc

/-- Downward closure of orthogonality on the left. -/
theorem ortho_of_le_left {a b c : E} (hab : a ≤ b) (hbc : Ortho b c) : Ortho a c :=
  (ortho_of_le_right hab hbc.symm).symm

/-- Left monotonicity of `oadd`: if `b ≤ c` and `Ortho a c`, then `oadd a b ≤ oadd a c`. -/
theorem oadd_le_oadd_left {a b c : E} (hbc : b ≤ c) (hac : Ortho a c) :
    oadd a b ≤ oadd a c := by
  rcases hbc with ⟨d, hd⟩; have hab : Ortho a b := ortho_of_le_right ⟨d, hd⟩ hac
  have hassoc := oadd?_assoc a b d
  rw [hd, oadd?_eq_some hab, Option.bind_some, Option.bind_some, oadd?_eq_some hac] at hassoc
  exact ⟨d, hassoc⟩

/-- Right monotonicity of `oadd`: if `a ≤ b` and `Ortho b c`, then `oadd a c ≤ oadd b c`. -/
theorem oadd_le_oadd_right {a b c : E} (hab : a ≤ b) (hbc : Ortho b c) :
    oadd a c ≤ oadd b c := by
  rw [oadd_comm a c, oadd_comm b c]; exact oadd_le_oadd_left hab hbc.symm

/-- Two-sided monotonicity of `oadd`: if `a ≤ b`, `c ≤ d`, and `Ortho b d`, then
`oadd a c ≤ oadd b d`. -/
theorem oadd_le_oadd {a b c d : E} (hab : a ≤ b) (hcd : c ≤ d) (hbd : Ortho b d) :
    oadd a c ≤ oadd b d :=
  (oadd_le_oadd_left hcd (ortho_of_le_left hab hbd)).trans (oadd_le_oadd_right hab hbd)

end PartialOrder

/-! ### Partial Subtraction and Cancellation-Subtraction Identity -/

section PartialSubtraction

variable {E : Type*} [GeneralizedEffectAlgebra E]

/-- Partial subtraction `osub a b` (`a ⊖ b`): the unique element `c` such that
`oadd? b c = some a` when `b ≤ a`, and `0` otherwise. -/
noncomputable def osub (a b : E) : E :=
  @dite E (b ≤ a) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional characterization of `Order.GeneralizedEffectAlgebra.osub`. -/
theorem osub_def (a b : E) :
    osub a b =
      @dite E (b ≤ a) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  rfl

/-- Defining specification of `osub a b` when `b ≤ a`: `oadd? b (osub a b) = some a`. -/
theorem osub_spec {a b : E} (h : b ≤ a) : oadd? b (osub a b) = some a := by
  rw [osub_def]; split_ifs; exact Classical.choose_spec h

/-- Outside `b ≤ a`, partial subtraction `osub a b` defaults to `0`. -/
theorem osub_of_not_le {a b : E} (h : ¬ b ≤ a) : osub a b = 0 := by rw [osub_def]; split_ifs; rfl

/-- When `b ≤ a`, `b` is orthogonal to `osub a b`. -/
theorem ortho_osub_of_le {a b : E} (h : b ≤ a) : Ortho b (osub a b) := by simp [Ortho, osub_spec h]

/-- Fundamental cancellation identity: when `b ≤ a`, `oadd b (osub a b) = a`. -/
@[simp, grind =] theorem oadd_osub_of_le {a b : E} (h : b ≤ a) : oadd b (osub a b) = a := by
  simp [oadd, osub_spec h]

/-- Commuted cancellation identity: when `b ≤ a`, `oadd (osub a b) b = a`. -/
@[simp, grind =] theorem osub_oadd_of_le {a b : E} (h : b ≤ a) : oadd (osub a b) b = a := by
  rw [oadd_comm, oadd_osub_of_le h]

/-- Uniqueness characterization of `osub`: if `oadd? b c = some a`, then `osub a b = c`. -/
theorem osub_eq_of_oadd {a b c : E} (h : oadd? b c = some a) : osub a b = c :=
  oadd?_cancel (osub_spec ⟨c, h⟩) h

/-- Uniqueness characterization of `osub` via `Ortho` and `oadd`. -/
theorem osub_eq_of_oadd' {a b c : E} (ho : Ortho b c) (h : oadd b c = a) : osub a b = c :=
  osub_eq_of_oadd (by rw [oadd?_eq_some ho, h])

/-- Self-subtraction vanishes: `osub a a = 0`. -/
@[simp, grind =] theorem osub_self (a : E) : osub a a = 0 := osub_eq_of_oadd (oadd?_zero a)

/-- Subtracting `0` is the identity: `osub a 0 = a`. -/
@[simp, grind =] theorem osub_zero (a : E) : osub a 0 = a := osub_eq_of_oadd (zero_oadd? a)

/-- Subtracting from `0` vanishes: `osub 0 a = 0`. -/
@[simp, grind =] theorem zero_osub (a : E) : osub 0 a = 0 := by
  by_cases h : a ≤ 0
  · obtain rfl := le_zero_iff.mp h; exact osub_self 0
  · exact osub_of_not_le h

/-- Partial subtraction is bounded above by the minuend: `osub a b ≤ a`. -/
theorem osub_le (a b : E) : osub a b ≤ a := by
  by_cases h : b ≤ a
  · exact ⟨b, by rw [oadd?_comm]; exact osub_spec h⟩
  · rw [osub_of_not_le h]; exact zero_le a

/-- Double-subtraction involution below `a`: when `b ≤ a`, `osub a (osub a b) = b`. -/
@[simp, grind =] theorem osub_osub_self {a b : E} (h : b ≤ a) : osub a (osub a b) = b :=
  osub_eq_of_oadd (by rw [oadd?_comm]; exact osub_spec h)

/-- Left cancellation of `oadd` by `osub`: when `Ortho a b`, `osub (oadd a b) a = b`. -/
@[simp, grind =] theorem osub_oadd_cancel_left {a b : E} (h : Ortho a b) :
    osub (oadd a b) a = b := osub_eq_of_oadd (oadd?_eq_some h)

/-- Right cancellation of `oadd` by `osub`: when `Ortho a b`, `osub (oadd a b) b = a`. -/
@[simp, grind =] theorem osub_oadd_cancel_right {a b : E} (h : Ortho a b) :
    osub (oadd a b) b = a := oadd_comm a b ▸ osub_oadd_cancel_left h.symm

/-- Order characterization of iterated subtraction: when `a ≤ c`,
`b ≤ osub c a ↔ Ortho a b ∧ oadd a b ≤ c`. -/
theorem le_osub_iff {a b c : E} (hac : a ≤ c) :
    b ≤ osub c a ↔ Ortho a b ∧ oadd a b ≤ c := by
  have ha_sub := ortho_osub_of_le hac
  constructor
  · intro hb; have hle := oadd_le_oadd_left hb ha_sub
    rw [oadd_osub_of_le hac] at hle; exact ⟨ortho_of_le_right hb ha_sub, hle⟩
  · rintro ⟨hab, ⟨d, hd⟩⟩; have hassoc := oadd?_assoc a b d
    rw [oadd?_eq_some hab, Option.bind_some, hd] at hassoc
    rcases hbd : oadd? b d with _ | w
    · rw [hbd, Option.bind_none] at hassoc; cases hassoc
    · rw [hbd, Option.bind_some] at hassoc
      obtain rfl : w = osub c a := oadd?_cancel hassoc.symm (osub_spec hac)
      exact ⟨d, hbd⟩

/-- Iterated subtraction identity: when `a ≤ c` and `b ≤ osub c a`,
`osub (osub c a) b = osub c (oadd a b)`. -/
theorem osub_osub {a b c : E} (hac : a ≤ c) (hb : b ≤ osub c a) :
    osub (osub c a) b = osub c (oadd a b) := by
  have hab := ((le_osub_iff hac).mp hb).1
  have hassoc := oadd?_assoc a b (osub (osub c a) b)
  rw [oadd?_eq_some hab, osub_spec hb, Option.bind_some, Option.bind_some, osub_spec hac] at hassoc
  exact (osub_eq_of_oadd hassoc).symm

/-- Subtraction of an orthogonal sum: when `Ortho a b` and `oadd a b ≤ c`,
`osub c (oadd a b) = osub (osub c a) b`. -/
theorem osub_oadd {a b c : E} (hab : Ortho a b) (h : oadd a b ≤ c) :
    osub c (oadd a b) = osub (osub c a) b := by
  have hac := (le_oadd_left hab).trans h
  exact (osub_osub hac ((le_osub_iff hac).mpr ⟨hab, h⟩)).symm

/-- When `b ≤ a`, `osub a b = 0 ↔ a = b`. -/
theorem osub_eq_zero_iff_of_le {a b : E} (hba : b ≤ a) : osub a b = 0 ↔ a = b :=
  ⟨fun h ↦ by have h1 := oadd_osub_of_le hba; rw [h, oadd_zero_right] at h1; exact h1.symm,
   fun h ↦ by subst h; exact osub_self a⟩

private lemma oadd_decompose_four_aux {a b c d : E} (hab : Ortho a b) (hca : c ≤ a)
    (hdb : d ≤ b) :
    oadd? (osub a c) (osub b d) = some (oadd (osub a c) (osub b d)) ∧
      oadd? d (oadd (osub a c) (osub b d)) =
        some (oadd d (oadd (osub a c) (osub b d))) ∧
      oadd? c (oadd d (oadd (osub a c) (osub b d))) = some (oadd a b) := by
  have h1 := osub_spec hca; have h2 := osub_spec hdb
  have hstep1 : (oadd? (osub a c) b).bind (fun y ↦ oadd? c y) = some (oadd a b) := by
    have ha := oadd?_assoc c (osub a c) b
    rw [h1, Option.bind_some, oadd?_eq_some hab] at ha; exact ha.symm
  rcases hy : oadd? (osub a c) b with _ | y
  · rw [hy, Option.bind_none] at hstep1; cases hstep1
  · rw [hy, Option.bind_some] at hstep1
    have hstep2 : (oadd? (osub b d) (osub a c)).bind (fun w ↦ oadd? d w) = some y := by
      have hb := oadd?_assoc d (osub b d) (osub a c)
      rw [h2, Option.bind_some, oadd?_comm b (osub a c), hy] at hb; exact hb.symm
    rcases hw : oadd? (osub b d) (osub a c) with _ | w
    · rw [hw, Option.bind_none] at hstep2; cases hstep2
    · rw [hw, Option.bind_some] at hstep2
      have hw_comm : oadd? (osub a c) (osub b d) = some w := by rwa [oadd?_comm]
      obtain rfl : w = oadd (osub a c) (osub b d) := by
        simpa [oadd] using congrArg (Option.getD · 0) hw_comm.symm
      obtain rfl : y = oadd d (oadd (osub a c) (osub b d)) := by
        simpa [oadd] using congrArg (Option.getD · 0) hstep2.symm
      exact ⟨hw_comm, hstep2, hstep1⟩

/-- Orthogonality of differences: when `Ortho a b`, `c ≤ a`, and `d ≤ b`,
`Ortho (osub a c) (osub b d)`. -/
theorem ortho_osub_of_ortho {a b c d : E} (hab : Ortho a b) (hca : c ≤ a) (hdb : d ≤ b) :
    Ortho (osub a c) (osub b d) := by
  simp [Ortho, (oadd_decompose_four_aux hab hca hdb).1]

/-- Orthogonality of sub-elements: when `Ortho a b`, `c ≤ a`, and `d ≤ b`, `Ortho c d`. -/
theorem ortho_of_ortho_of_le {a b c d : E} (hab : Ortho a b) (hca : c ≤ a) (hdb : d ≤ b) :
    Ortho c d := ortho_of_le_right hdb (ortho_of_le_left hca hab)

/-- Cancellation-subtraction identity: when `Ortho a b`, `c ≤ a`, and `d ≤ b`,
`osub (oadd a b) (oadd c d) = oadd (osub a c) (osub b d)`. -/
theorem osub_oadd_osub {a b c d : E} (hab : Ortho a b) (hca : c ≤ a) (hdb : d ≤ b) :
    osub (oadd a b) (oadd c d) = oadd (osub a c) (osub b d) := by
  rcases oadd_decompose_four_aux hab hca hdb with ⟨_, h2, h3⟩
  have hdw : Ortho d (oadd (osub a c) (osub b d)) := by simp [Ortho, h2]
  have hcdw : Ortho c (oadd d (oadd (osub a c) (osub b d))) := by simp [Ortho, h3]
  have hassoc := oadd?_assoc_of_ortho (ortho_left_of_ortho_oadd_right hdw hcdw) hdw
  rw [h3] at hassoc; exact osub_eq_of_oadd hassoc

end PartialSubtraction

end GeneralizedEffectAlgebra

/-! ### Effect Algebras and Foulis–Bennett Minimal Axioms -/

/-- An *effect algebra* `(E, ⊕, 0, 1)` in the sense of Foulis and Bennett: a generalized
effect algebra equipped with a top unit `1` and an orthocomplement `compl` such that
`oadd? a b = some 1 ↔ b = compl a` and `(oadd? a 1).isSome ↔ a = 0`. -/
class EffectAlgebra (E : Type u) extends GeneralizedEffectAlgebra E, One E where
  /-- Orthocomplement operation `a'`. -/
  compl : E → E
  /-- Characterization of sums equal to `1`: `oadd? a b = some 1 ↔ b = compl a`. -/
  oadd?_eq_one_iff : ∀ a b : E, oadd? a b = some 1 ↔ b = compl a
  /-- Zero-one law: `a` is orthogonal to `1` if and only if `a = 0`. -/
  ortho_one_iff : ∀ a : E, (oadd? a 1).isSome ↔ a = 0

namespace EffectAlgebra

open GeneralizedEffectAlgebra

/-- Extensionality for `EffectAlgebra` instances on the same carrier `E`. -/
@[ext]
theorem ext {E : Type u} {E₁ E₂ : EffectAlgebra E}
    (h : ∀ a b : E,
      @oadd? E E₁.toGeneralizedEffectAlgebra a b =
        @oadd? E E₂.toGeneralizedEffectAlgebra a b) : E₁ = E₂ := by
  have hg := GeneralizedEffectAlgebra.ext h
  have ho : @One.one E E₁.toOne = @One.one E E₂.toOne := by
    have h21 : @oadd? E E₁.toGeneralizedEffectAlgebra
        (@One.one E E₂.toOne) (@compl E E₁ (@One.one E E₂.toOne)) =
        some (@One.one E E₁.toOne) := (@oadd?_eq_one_iff E E₁ _ _).mpr rfl
    have h12 : @oadd? E E₁.toGeneralizedEffectAlgebra
        (@One.one E E₁.toOne) (@compl E E₂ (@One.one E E₁.toOne)) =
        some (@One.one E E₂.toOne) := (h _ _).trans ((@oadd?_eq_one_iff E E₂ _ _).mpr rfl)
    exact @le_antisymm E
      (@GeneralizedEffectAlgebra.instPartialOrder E E₁.toGeneralizedEffectAlgebra)
      _ _ ⟨_, h12⟩ ⟨_, h21⟩
  have hc : @compl E E₁ = @compl E E₂ := funext fun a ↦ by
    have ha : @oadd? E E₂.toGeneralizedEffectAlgebra a (@compl E E₁ a) =
        some (@One.one E E₂.toOne) := by
      rw [← h, ← ho]; exact (@oadd?_eq_one_iff E E₁ a (@compl E E₁ a)).mpr rfl
    exact (@oadd?_eq_one_iff E E₂ a (@compl E E₁ a)).mp ha
  cases E₁ with
  | @mk g₁ o₁ c₁ _ _ =>
    cases E₂ with
    | @mk g₂ o₂ c₂ _ _ =>
      cases o₁; cases o₂; dsimp only at hg ho hc; subst hg ho hc; rfl

section Calculus

variable {E : Type*} [EffectAlgebra E]

/-- Bounded-order instance on an effect algebra, with `⊤ = 1`. -/
instance (priority := 100) instBoundedOrder : BoundedOrder E where
  top := 1
  le_top a := ⟨compl a, (oadd?_eq_one_iff a (compl a)).mpr rfl⟩

/-- In any effect algebra, `⊤ = 1`. -/
@[simp, grind =] theorem top_eq_one : (⊤ : E) = 1 := by rfl

/-- Every element in an effect algebra satisfies `a ≤ 1`. -/
@[simp] theorem le_one (a : E) : a ≤ 1 := le_top (a := a)

/-- An element satisfies `1 ≤ a` if and only if `a = 1`. -/
@[simp, grind =] theorem one_le_iff {a : E} : (1 : E) ≤ a ↔ a = 1 := top_le_iff

/-- Characterization of subsingleton effect algebras via `0 = 1`. -/
theorem subsingleton_iff_zero_eq_one : Subsingleton E ↔ (0 : E) = 1 :=
  ⟨fun _ ↦ Subsingleton.elim 0 1, fun h01 ↦
    ⟨fun x y ↦ (GeneralizedEffectAlgebra.le_zero_iff.mp (h01 ▸ le_one x)).trans
      (GeneralizedEffectAlgebra.le_zero_iff.mp (h01 ▸ le_one y)).symm⟩⟩

/-- Characterization of nontrivial effect algebras via `0 ≠ 1`. -/
theorem nontrivial_iff_zero_ne_one : Nontrivial E ↔ (0 : E) ≠ 1 := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff_zero_eq_one]

/-- In any nontrivial effect algebra, `1 ≠ 0`. -/
theorem one_ne_zero [Nontrivial E] : (1 : E) ≠ 0 :=
  (nontrivial_iff_zero_ne_one.mp ‹Nontrivial E›).symm

/-- Partial sum of `a` and `compl a` equals `some 1`. -/
@[simp, grind =] theorem oadd?_compl_self (a : E) : oadd? a (compl a) = some 1 :=
  (oadd?_eq_one_iff a (compl a)).mpr rfl

/-- Every element `a` is orthogonal to `compl a`. -/
@[simp] theorem ortho_compl_self (a : E) : Ortho a (compl a) := by simp [Ortho]

/-- The partial sum `oadd a (compl a)` equals `1`. -/
@[simp, grind =] theorem oadd_compl_self (a : E) : oadd a (compl a) = 1 := by simp [oadd]

/-- Partial sum of `compl a` and `a` equals `some 1`. -/
@[simp, grind =] theorem compl_oadd?_self (a : E) : oadd? (compl a) a = some 1 := by
  rw [oadd?_comm, oadd?_compl_self]

/-- `compl a` is orthogonal to `a`. -/
@[simp] theorem compl_ortho_self (a : E) : Ortho (compl a) a := by simp [Ortho]

/-- The partial sum `oadd (compl a) a` equals `1`. -/
@[simp, grind =] theorem compl_oadd_self (a : E) : oadd (compl a) a = 1 := by simp [oadd]

/-- Involution law for orthocomplementation: `compl (compl a) = a`. -/
@[simp, grind =] theorem compl_compl (a : E) : compl (compl a) = a :=
  ((oadd?_eq_one_iff (compl a) a).mp (compl_oadd?_self a)).symm

/-- Orthocomplement of `0` is `1`. -/
@[simp, grind =] theorem compl_zero : compl (0 : E) = 1 :=
  ((oadd?_eq_one_iff 0 1).mp (zero_oadd? 1)).symm

/-- Orthocomplement of `1` is `0`. -/
@[simp, grind =] theorem compl_one : compl (1 : E) = 0 := by
  have h : compl (compl (0 : E)) = 0 := compl_compl 0; rwa [compl_zero] at h

/-- Injectivity of orthocomplementation: `compl a = compl b ↔ a = b`. -/
@[simp, grind =] theorem compl_inj {a b : E} : compl a = compl b ↔ a = b :=
  ⟨fun h ↦ by simpa using congrArg compl h, congrArg compl⟩

/-- `compl a = 0 ↔ a = 1`. -/
@[simp, grind =] theorem compl_eq_zero_iff {a : E} : compl a = 0 ↔ a = 1 := by
  rw [← compl_one, compl_inj]

/-- `compl a = 1 ↔ a = 0`. -/
@[simp, grind =] theorem compl_eq_one_iff {a : E} : compl a = 1 ↔ a = 0 := by
  rw [← compl_zero, compl_inj]

/-- Antitonicity of orthocomplementation: if `a ≤ b`, then `compl b ≤ compl a`. -/
theorem compl_le_compl {a b : E} (h : a ≤ b) : compl b ≤ compl a := by
  rcases h with ⟨c, hc⟩; have hassoc := oadd?_assoc a c (compl b)
  rw [hc, Option.bind_some, oadd?_compl_self] at hassoc
  rcases hcb : oadd? c (compl b) with _ | w
  · rw [hcb, Option.bind_none] at hassoc; cases hassoc
  · rw [hcb, Option.bind_some] at hassoc
    obtain rfl : w = compl a := (oadd?_eq_one_iff a w).mp hassoc.symm
    rw [oadd?_comm] at hcb; exact ⟨c, hcb⟩

/-- Order-reversing equivalence for orthocomplementation: `compl a ≤ compl b ↔ b ≤ a`. -/
@[simp, grind =] theorem compl_le_compl_iff {a b : E} : compl a ≤ compl b ↔ b ≤ a :=
  ⟨fun h ↦ by simpa using compl_le_compl h, compl_le_compl⟩

/-- Order comparison with a complement on the right: `a ≤ compl b ↔ b ≤ compl a`. -/
theorem le_compl_iff_le_compl {a b : E} : a ≤ compl b ↔ b ≤ compl a := by
  rw [← compl_le_compl_iff, compl_compl]

/-- Order comparison with a complement on the left: `compl a ≤ b ↔ compl b ≤ a`. -/
theorem compl_le_iff_compl_le {a b : E} : compl a ≤ b ↔ compl b ≤ a := by
  rw [← compl_le_compl_iff, compl_compl]

/-- Orthogonality characterized via order and complement: `Ortho a b ↔ a ≤ compl b`. -/
@[grind =] theorem ortho_iff_le_compl {a b : E} : Ortho a b ↔ a ≤ compl b := by
  constructor
  · intro hab; have hassoc := oadd?_assoc a b (compl (oadd a b))
    rw [oadd?_eq_some hab, Option.bind_some, oadd?_compl_self] at hassoc
    rcases hbs : oadd? b (compl (oadd a b)) with _ | w
    · rw [hbs, Option.bind_none] at hassoc; cases hassoc
    · rw [hbs, Option.bind_some] at hassoc
      obtain rfl : w = compl a := (oadd?_eq_one_iff a w).mp hassoc.symm
      exact le_compl_iff_le_compl.mpr ⟨compl (oadd a b), hbs⟩
  · intro h; exact ortho_of_le_left h (compl_ortho_self b)

/-- Orthogonality with a complement on the left: `Ortho (compl a) b ↔ b ≤ a`. -/
theorem ortho_compl_left_iff {a b : E} : Ortho (compl a) b ↔ b ≤ a := by
  rw [ortho_comm, ortho_iff_le_compl, compl_compl]

/-- Subtraction formula in an effect algebra: when `b ≤ a`,
`osub a b = compl (oadd b (compl a))`. -/
@[grind =] theorem osub_eq_compl_oadd_compl {a b : E} (h : b ≤ a) :
    osub a b = compl (oadd b (compl a)) := by
  have hba : Ortho b (compl a) := ortho_iff_le_compl.mpr (by simpa using h)
  have hassoc := oadd?_assoc (compl a) b (compl (oadd b (compl a)))
  rw [oadd?_comm (compl a) b, oadd?_eq_some hba, Option.bind_some, oadd?_compl_self] at hassoc
  rcases hbc : oadd? b (compl (oadd b (compl a))) with _ | y
  · rw [hbc, Option.bind_none] at hassoc; cases hassoc
  · rw [hbc, Option.bind_some] at hassoc
    have hy : y = a := by simpa using (oadd?_eq_one_iff (compl a) y).mp hassoc.symm
    subst hy; exact osub_eq_of_oadd hbc

/-- Subtracting from `1` yields the orthocomplement: `osub 1 a = compl a`. -/
@[simp, grind =] theorem one_osub (a : E) : osub 1 a = compl a := by
  simpa using osub_eq_compl_oadd_compl (le_one a)

/-- Expression of `compl a` as `osub 1 a`. -/
theorem compl_eq_osub_one (a : E) : compl a = osub 1 a := (one_osub a).symm

/-- Complement of a partial difference: when `b ≤ a`, `compl (osub a b) = oadd b (compl a)`. -/
@[grind =] theorem compl_osub_eq {a b : E} (h : b ≤ a) : compl (osub a b) = oadd b (compl a) := by
  rw [osub_eq_compl_oadd_compl h, compl_compl]

/-- Complement invariance of partial subtraction: when `b ≤ a`,
`osub (compl b) (compl a) = osub a b`. -/
theorem osub_compl_compl {a b : E} (h : b ≤ a) : osub (compl b) (compl a) = osub a b := by
  rw [osub_eq_compl_oadd_compl (compl_le_compl h), compl_compl, oadd_comm,
    ← osub_eq_compl_oadd_compl h]

end Calculus

section OfAxioms

private lemma ofAxioms_compl_compl {E : Type u} (oadd? : E → E → Option E) (compl : E → E)
    (one : E) (comm : ∀ a b : E, oadd? a b = oadd? b a)
    (eq_one_iff : ∀ a b : E, oadd? a b = some one ↔ b = compl a) (a : E) :
    compl (compl a) = a :=
  ((eq_one_iff (compl a) a).mp (by rw [comm]; exact (eq_one_iff a (compl a)).mpr rfl)).symm

private lemma ofAxioms_zero_oadd? {E : Type u} [Zero E] [One E] (oadd? : E → E → Option E)
    (compl : E → E) (comm : ∀ a b : E, oadd? a b = oadd? b a)
    (assoc : ∀ a b c : E,
      (oadd? a b).bind (fun ab ↦ oadd? ab c) = (oadd? b c).bind (fun bc ↦ oadd? a bc))
    (eq_one_iff : ∀ a b : E, oadd? a b = some 1 ↔ b = compl a)
    (ortho_one_iff : ∀ a : E, (oadd? a 1).isSome ↔ a = 0) (a : E) :
    oadd? 0 a = some a := by
  have hc1 : compl (1 : E) = 0 :=
    (ortho_one_iff (compl 1)).mp (by rw [comm, (eq_one_iff 1 (compl 1)).mpr rfl]; rfl)
  have hassoc := assoc (compl a) a 0
  have hca : oadd? (compl a) a = some 1 := by rw [comm]; exact (eq_one_iff a _).mpr rfl
  rw [hca, Option.bind_some, (eq_one_iff 1 0).mpr hc1.symm] at hassoc
  rcases ha0 : oadd? a 0 with _ | y
  · rw [ha0, Option.bind_none] at hassoc; cases hassoc
  · rw [ha0, Option.bind_some] at hassoc
    have hy : y = compl (compl a) := (eq_one_iff (compl a) y).mp hassoc.symm
    rw [ofAxioms_compl_compl oadd? compl 1 comm eq_one_iff] at hy; subst hy; rwa [comm]

private lemma ofAxioms_rotate {E : Type u} (oadd? : E → E → Option E) (compl : E → E) (one : E)
    (assoc : ∀ a b c : E,
      (oadd? a b).bind (fun ab ↦ oadd? ab c) = (oadd? b c).bind (fun bc ↦ oadd? a bc))
    (eq_one_iff : ∀ a b : E, oadd? a b = some one ↔ b = compl a)
    {x y z : E} (h : oadd? x y = some z) : oadd? y (compl z) = some (compl x) := by
  have hassoc := assoc x y (compl z)
  rw [h, Option.bind_some, (eq_one_iff z (compl z)).mpr rfl] at hassoc
  rcases hyz : oadd? y (compl z) with _ | w
  · rw [hyz, Option.bind_none] at hassoc; cases hassoc
  · rw [hyz, Option.bind_some] at hassoc
    obtain rfl : w = compl x := (eq_one_iff x w).mp hassoc.symm; rfl

/-- Minimal 4-axiom Foulis–Bennett constructor for `EffectAlgebra`: given `0`, `1`, partial
addition `oadd?`, and `compl` satisfying commutativity, associativity,
`oadd? a b = some 1 ↔ b = compl a`, and `(oadd? a 1).isSome ↔ a = 0`, the remaining generalized
effect algebra axioms follow automatically. -/
@[expose, instance_reducible]
def ofAxioms {E : Type u} [Zero E] [One E] (oadd? : E → E → Option E) (compl : E → E)
    (comm : ∀ a b : E, oadd? a b = oadd? b a)
    (assoc : ∀ a b c : E,
      (oadd? a b).bind (fun ab ↦ oadd? ab c) = (oadd? b c).bind (fun bc ↦ oadd? a bc))
    (eq_one_iff : ∀ a b : E, oadd? a b = some 1 ↔ b = compl a)
    (ortho_one_iff : ∀ a : E, (oadd? a 1).isSome ↔ a = 0) : EffectAlgebra E where
  oadd? := oadd?
  compl := compl
  oadd?_comm := comm
  oadd?_assoc := assoc
  zero_oadd? := by exact ofAxioms_zero_oadd? oadd? compl comm assoc eq_one_iff ortho_one_iff
  oadd?_cancel {a b c s} hab hac := by
    have hb1 := ofAxioms_rotate oadd? compl 1 assoc eq_one_iff hab
    have hc1 := ofAxioms_rotate oadd? compl 1 assoc eq_one_iff hac
    have hb2 := ofAxioms_rotate oadd? compl 1 assoc eq_one_iff hb1
    have hc2 := ofAxioms_rotate oadd? compl 1 assoc eq_one_iff hc1
    have hcc := congrArg compl (Option.some.inj (hb2.symm.trans hc2))
    rwa [ofAxioms_compl_compl oadd? compl 1 comm eq_one_iff,
      ofAxioms_compl_compl oadd? compl 1 comm eq_one_iff] at hcc
  eq_zero_of_oadd?_eq_zero {a b} hab := by
    have h01 := ofAxioms_zero_oadd? oadd? compl comm assoc eq_one_iff ortho_one_iff 1
    have hassoc := assoc a b 1; rw [hab, Option.bind_some, h01] at hassoc
    have hb0 : b = 0 := (ortho_one_iff b).mp <| by
      by_contra hnone; rw [Option.not_isSome_iff_eq_none.mp hnone, Option.bind_none] at hassoc
      cases hassoc
    subst hb0
    have ha0 := ofAxioms_zero_oadd? oadd? compl comm assoc eq_one_iff ortho_one_iff a
    rw [comm] at ha0; exact Option.some.inj (ha0.symm.trans hab)
  oadd?_eq_one_iff := eq_one_iff
  ortho_one_iff := ortho_one_iff

section OfAxiomsSimp

variable {E : Type u} [Zero E] [One E] (oadd? : E → E → Option E) (compl : E → E)
  (comm : ∀ a b : E, oadd? a b = oadd? b a)
  (assoc : ∀ a b c : E,
    (oadd? a b).bind (fun ab ↦ oadd? ab c) = (oadd? b c).bind (fun bc ↦ oadd? a bc))
  (eq_one_iff : ∀ a b : E, oadd? a b = some 1 ↔ b = compl a)
  (ortho_one_iff : ∀ a : E, (oadd? a 1).isSome ↔ a = 0)

theorem ofAxioms_oadd? :
    (ofAxioms oadd? compl comm assoc eq_one_iff ortho_one_iff).oadd? = oadd? := by rfl

theorem ofAxioms_compl :
    (ofAxioms oadd? compl comm assoc eq_one_iff ortho_one_iff).compl = compl := by rfl

theorem ofAxioms_zero :
    (ofAxioms oadd? compl comm assoc eq_one_iff ortho_one_iff).zero = (0 : E) := by rfl

theorem ofAxioms_one :
    (ofAxioms oadd? compl comm assoc eq_one_iff ortho_one_iff).one = (1 : E) := by rfl

end OfAxiomsSimp

end OfAxioms

end EffectAlgebra

namespace GeneralizedEffectAlgebra

/-! ### Principal Lower Interval Effect Algebras -/

section Interval

variable {E : Type u} [GeneralizedEffectAlgebra E]

/-- Principal lower interval `[0, a] = {x : E // x ≤ a}` in a generalized effect algebra `E`,
carrying a canonical `EffectAlgebra` structure with top element `a` and complement
`x ↦ osub a x`. -/
@[ext]
structure Interval (a : E) : Type u where
  /-- Underlying element in `E`. -/
  val : E
  /-- Proof that `val ≤ a`. -/
  le_top : val ≤ a

namespace Interval

variable {a : E}

/-- Coercion from `Interval a` to the ambient generalized effect algebra `E`. -/
instance instCoeOut : CoeOut (Interval a) E where coe := val

/-- Coercion of `s : E` into `Option (Interval a)` when `s ≤ a`. -/
protected noncomputable def toInterval? (a s : E) : Option (Interval a) :=
  @dite (Option (Interval a)) (s ≤ a) (Classical.propDecidable _)
    (fun hs ↦ some ⟨s, hs⟩) (fun _ ↦ none)

private lemma toInterval?_some {a s : E} (hs : s ≤ a) :
    Interval.toInterval? a s = some ⟨s, hs⟩ := by
  dsimp [Interval.toInterval?]; split_ifs; rfl

private lemma toInterval?_none {a s : E} (hs : ¬ s ≤ a) :
    Interval.toInterval? a s = none := by
  dsimp [Interval.toInterval?]; split_ifs; rfl

/-- Zero element `0` of `Interval a`. -/
instance instZero : Zero (Interval a) where zero := ⟨0, zero_le a⟩

/-- Top unit `a` of `Interval a`. -/
instance instOne : One (Interval a) where one := ⟨a, le_rfl⟩

/-- Canonical `EffectAlgebra` instance on the principal lower interval `Interval a` (`[0, a]`). -/
noncomputable instance instEffectAlgebra : EffectAlgebra (Interval a) :=
  EffectAlgebra.ofAxioms
    (fun x y ↦ (oadd? x.val y.val).bind (Interval.toInterval? a))
    (fun x ↦ ⟨osub a x.val, osub_le a x.val⟩)
    (fun x y ↦ by rw [oadd?_comm x.val y.val])
    (fun x y z ↦ by
      have hL : ∀ s : E,
          ((Interval.toInterval? a s).bind
            fun ab ↦ (oadd? ab.val z.val).bind (Interval.toInterval? a)) =
            (oadd? s z.val).bind (Interval.toInterval? a) := fun s ↦ by
        by_cases hs : s ≤ a
        · rw [toInterval?_some hs, Option.bind_some]
        · rw [toInterval?_none hs, Option.bind_none]
          rcases hsz : oadd? s z.val with _ | t
          · rfl
          · rw [Option.bind_some, toInterval?_none (fun ht ↦ hs (le_trans ⟨z.val, hsz⟩ ht))]
      have hR : ∀ u : E,
          ((Interval.toInterval? a u).bind
            fun bc ↦ (oadd? x.val bc.val).bind (Interval.toInterval? a)) =
            (oadd? x.val u).bind (Interval.toInterval? a) := fun u ↦ by
        by_cases hu : u ≤ a
        · rw [toInterval?_some hu, Option.bind_some]
        · rw [toInterval?_none hu, Option.bind_none]
          rcases hxu : oadd? x.val u with _ | t
          · rfl
          · rw [Option.bind_some,
              toInterval?_none (fun ht ↦ hu (le_trans ⟨x.val, by rw [oadd?_comm]; exact hxu⟩ ht))]
      rw [Option.bind_assoc, congrArg (Option.bind (oadd? x.val y.val)) (funext hL),
        ← Option.bind_assoc, oadd?_assoc x.val y.val z.val, Option.bind_assoc,
        congrArg (Option.bind (oadd? y.val z.val)) (funext fun u ↦ (hR u).symm),
        ← Option.bind_assoc])
    (fun x y ↦ by
      constructor
      · intro h
        rcases h1 : oadd? x.val y.val with _ | s
        · rw [h1, Option.bind_none] at h; cases h
        · rw [h1, Option.bind_some] at h
          by_cases hs : s ≤ a
          · rw [toInterval?_some hs] at h
            obtain rfl : s = a := congrArg val (Option.some.inj h)
            exact Interval.ext (osub_eq_of_oadd h1).symm
          · rw [toInterval?_none hs] at h; cases h
      · rintro rfl
        change (oadd? x.val (osub a x.val)).bind (Interval.toInterval? a) = some ⟨a, le_rfl⟩
        rw [osub_spec x.le_top, Option.bind_some, toInterval?_some le_rfl])
    (fun x ↦ by
      change ((oadd? x.val a).bind (Interval.toInterval? a)).isSome = true ↔ x = ⟨0, zero_le a⟩
      constructor
      · intro h
        rcases h1 : oadd? x.val a with _ | s
        · rw [h1, Option.bind_none] at h; cases h
        · rw [h1, Option.bind_some] at h
          by_cases hs : s ≤ a
          · rw [toInterval?_some hs] at h
            have hsa : s = a := le_antisymm hs ⟨x.val, by rw [oadd?_comm]; exact h1⟩
            subst hsa
            exact Interval.ext (oadd?_cancel (by rw [oadd?_comm]; exact h1) (oadd?_zero s))
          · rw [toInterval?_none hs] at h; cases h
      · rintro rfl; rw [zero_oadd?, Option.bind_some, toInterval?_some le_rfl]; rfl)

/-- Every element of `Interval a` lies below `a` in `E`. -/
@[simp] theorem coe_le (x : Interval a) : (x : E) ≤ a := x.le_top

/-- Coercion of `0 : Interval a` to `E`. -/
@[simp, grind =] theorem coe_zero : ((0 : Interval a) : E) = 0 := by rfl

/-- Coercion of `1 : Interval a` to `E`. -/
@[simp, grind =] theorem coe_one : ((1 : Interval a) : E) = a := by rfl

/-- Coercion of `EffectAlgebra.compl x` on `Interval a` to `E`. -/
@[simp, grind =] theorem coe_compl (x : Interval a) :
    ((EffectAlgebra.compl x : Interval a) : E) = osub a x := by rfl

/-- Characterization of `oadd? x y = some z` in `Interval a` via ambient `oadd?`. -/
@[simp, grind =] theorem oadd?_eq_some_iff {x y z : Interval a} :
    oadd? x y = some z ↔ oadd? (x : E) y = some (z : E) := by
  change (oadd? x.val y.val).bind (Interval.toInterval? a) = some z ↔
    oadd? x.val y.val = some z.val
  rcases hxy : oadd? x.val y.val with _ | s
  · simp
  · by_cases hs : s ≤ a
    · simp [toInterval?_some hs, Interval.ext_iff]
    · simp only [Option.bind_some, toInterval?_none hs, reduceCtorEq, Option.some.injEq, false_iff]
      rintro rfl; exact hs z.le_top

/-- Orthogonality in `Interval a` in terms of ambient orthogonality and upper bound `a`. -/
@[simp, grind =] theorem ortho_iff {x y : Interval a} :
    Ortho x y ↔ Ortho (x : E) y ∧ oadd (x : E) y ≤ a := by
  change ((oadd? x.val y.val).bind (Interval.toInterval? a)).isSome = true ↔ _
  rcases hxy : oadd? x.val y.val with _ | s
  · simp [Ortho, hxy]
  · by_cases hs : s ≤ a
    · simp [Ortho, oadd, hxy, hs, toInterval?_some hs]
    · simp [Ortho, oadd, hxy, hs, toInterval?_none hs]

/-- Coercion of `oadd x y` on `Interval a` to `E` when `Ortho x y`. -/
@[simp, grind =] theorem coe_oadd {x y : Interval a} (h : Ortho x y) :
    ((oadd x y : Interval a) : E) = oadd (x : E) y := by
  rcases ortho_iff.mp h with ⟨hxy, hsa⟩
  have hopt : oadd? x y = some ⟨oadd x.val y.val, hsa⟩ :=
    oadd?_eq_some_iff.mpr (oadd?_eq_some hxy)
  rw [oadd_def x y, hopt, Option.getD_some]

/-- Order comparison on `Interval a` coincides with order comparison in `E`. -/
@[simp, grind =] theorem le_iff {x y : Interval a} : x ≤ y ↔ (x : E) ≤ y := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.val, oadd?_eq_some_iff.mp hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hca : c ≤ a := le_trans ⟨x.val, by rw [oadd?_comm]; exact hc⟩ y.le_top
  exact ⟨⟨c, hca⟩, oadd?_eq_some_iff.mpr hc⟩

/-- Coercion of `osub x y` on `Interval a` to `E`. -/
@[simp, grind =] theorem coe_osub (x y : Interval a) :
    ((osub x y : Interval a) : E) = osub (x : E) y := by
  by_cases hyx : y ≤ x
  · have hyxE : (y : E) ≤ x := le_iff.mp hyx
    have hd_le : osub (x : E) y ≤ a := (osub_le (x : E) y).trans x.le_top
    exact congrArg val (osub_eq_of_oadd (b := y) (c := ⟨osub (x : E) y, hd_le⟩)
      (oadd?_eq_some_iff.mpr (osub_spec hyxE)))
  · have hyxE : ¬ (y : E) ≤ x := fun h ↦ hyx (le_iff.mpr h)
    rw [osub_of_not_le hyx, coe_zero, osub_of_not_le hyxE]

end Interval

end Interval

end GeneralizedEffectAlgebra

/-! ### Scoped Canonical Instances on `Bool`, `ULift Bool`, `PUnit`, and `Prod` -/

section CanonicalInstances

open GeneralizedEffectAlgebra EffectAlgebra

/-- Two-element initial effect algebra `{false, true}` on `Bool`. -/
@[expose, instance_reducible] def instEffectAlgebraBool : EffectAlgebra Bool where
  zero := false
  one := true
  oadd? a b := if a && b then none else some (a || b)
  compl := Bool.not
  oadd?_comm a b := by cases a <;> cases b <;> rfl
  oadd?_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_oadd? _ := rfl
  oadd?_cancel {a b c s} hab hac := by
    cases a <;> cases b <;> cases c <;> cases hab <;> cases hac <;> rfl
  eq_zero_of_oadd?_eq_zero {a b} hab := by cases a <;> cases b <;> cases hab; rfl
  oadd?_eq_one_iff a b := by cases a <;> cases b <;> decide
  ortho_one_iff a := by cases a <;> decide

namespace EffectAlgebra.Instances
attribute [scoped instance] instEffectAlgebraBool
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

theorem EffectAlgebra.bool_zero : (0 : Bool) = false := by rfl

theorem EffectAlgebra.bool_one : (1 : Bool) = true := by rfl

theorem EffectAlgebra.bool_compl (a : Bool) : compl a = !a := by rfl

theorem GeneralizedEffectAlgebra.bool_oadd? (a b : Bool) :
    oadd? a b = if a && b then none else some (a || b) := by rfl

theorem GeneralizedEffectAlgebra.bool_ortho_iff {a b : Bool} :
    Ortho a b ↔ (a = false ∨ b = false) := by cases a <;> cases b <;> simp [Ortho, bool_oadd?]

theorem GeneralizedEffectAlgebra.bool_oadd (a b : Bool) :
    oadd a b = bne a b := by cases a <;> cases b <;> rfl

theorem GeneralizedEffectAlgebra.bool_le_iff {a b : Bool} :
    @LE.le Bool GeneralizedEffectAlgebra.instPartialOrder.toLE a b ↔ a ≤ b := by
  constructor
  · rintro ⟨c, hc⟩; cases a <;> cases b <;> cases c <;> simp [bool_oadd?] at hc ⊢
  · intro h; cases a <;> cases b
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact absurd (h rfl) Bool.false_ne_true
    · exact ⟨false, rfl⟩

namespace EffectAlgebra.Instances
attribute [scoped simp]
  Order.EffectAlgebra.bool_zero Order.EffectAlgebra.bool_one Order.EffectAlgebra.bool_compl
  Order.GeneralizedEffectAlgebra.bool_oadd? Order.GeneralizedEffectAlgebra.bool_ortho_iff
  Order.GeneralizedEffectAlgebra.bool_oadd Order.GeneralizedEffectAlgebra.bool_le_iff
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

/-- Universe-lifted two-element initial effect algebra on `ULift.{u} Bool`. -/
@[expose, instance_reducible] def instEffectAlgebraULiftBool : EffectAlgebra (ULift.{u} Bool) where
  zero := ⟨false⟩
  one := ⟨true⟩
  oadd? a b := if a.down && b.down then none else some ⟨a.down || b.down⟩
  compl a := ⟨!a.down⟩
  oadd?_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl
  oadd?_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_oadd? a := by rcases a with ⟨_ | _⟩ <;> rfl
  oadd?_cancel {a b c s} hab hac := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
      cases hab <;> cases hac <;> rfl
  eq_zero_of_oadd?_eq_zero {a b} hab := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> cases hab; rfl
  oadd?_eq_one_iff a b :=
    ⟨fun h ↦ by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> cases h <;> rfl,
     fun h ↦ by subst h; rcases a with ⟨_ | _⟩ <;> rfl⟩
  ortho_one_iff a :=
    ⟨fun h ↦ by rcases a with ⟨_ | _⟩ <;> cases h; rfl, fun h ↦ by subst h; rfl⟩

namespace EffectAlgebra.Instances
attribute [scoped instance] instEffectAlgebraULiftBool
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

theorem EffectAlgebra.uliftBool_zero : (0 : ULift.{u} Bool) = ⟨false⟩ := by rfl

theorem EffectAlgebra.uliftBool_one : (1 : ULift.{u} Bool) = ⟨true⟩ := by rfl

theorem EffectAlgebra.uliftBool_compl (a : ULift.{u} Bool) :
    compl a = ⟨!a.down⟩ := by rfl

theorem GeneralizedEffectAlgebra.uliftBool_oadd? (a b : ULift.{u} Bool) :
    oadd? a b = if a.down && b.down then none else some ⟨a.down || b.down⟩ := by rfl

theorem GeneralizedEffectAlgebra.uliftBool_ortho_iff {a b : ULift.{u} Bool} :
    Ortho a b ↔ (a.down = false ∨ b.down = false) := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp [Ortho, uliftBool_oadd?]

theorem GeneralizedEffectAlgebra.uliftBool_oadd (a b : ULift.{u} Bool) :
    oadd a b = ⟨bne a.down b.down⟩ := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

theorem GeneralizedEffectAlgebra.uliftBool_le_iff {a b : ULift.{u} Bool} :
    @LE.le (ULift.{u} Bool) GeneralizedEffectAlgebra.instPartialOrder.toLE a b ↔
      a.down ≤ b.down := by
  constructor
  · rintro ⟨⟨c⟩, hc⟩
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> cases c <;> simp [uliftBool_oadd?] at hc ⊢
  · intro h; rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · exact ⟨⟨false⟩, rfl⟩
    · exact ⟨⟨true⟩, rfl⟩
    · exact absurd (h rfl) Bool.false_ne_true
    · exact ⟨⟨false⟩, rfl⟩

namespace EffectAlgebra.Instances
attribute [scoped simp]
  Order.EffectAlgebra.uliftBool_zero Order.EffectAlgebra.uliftBool_one
  Order.EffectAlgebra.uliftBool_compl Order.GeneralizedEffectAlgebra.uliftBool_oadd?
  Order.GeneralizedEffectAlgebra.uliftBool_ortho_iff Order.GeneralizedEffectAlgebra.uliftBool_oadd
  Order.GeneralizedEffectAlgebra.uliftBool_le_iff
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

/-- Universe-polymorphic one-element terminal effect algebra on `PUnit`. -/
@[expose, instance_reducible] def instEffectAlgebraPUnit : EffectAlgebra PUnit.{u + 1} where
  zero := PUnit.unit
  one := PUnit.unit
  oadd? _ _ := some PUnit.unit
  compl _ := PUnit.unit
  oadd?_comm _ _ := rfl
  oadd?_assoc _ _ _ := rfl
  zero_oadd? a := by cases a; rfl
  oadd?_cancel {a b c s} _ _ := Subsingleton.elim b c
  eq_zero_of_oadd?_eq_zero {a b} _ := Subsingleton.elim a PUnit.unit
  oadd?_eq_one_iff _ b := ⟨fun _ ↦ Subsingleton.elim b PUnit.unit, fun _ ↦ rfl⟩
  ortho_one_iff a := ⟨fun _ ↦ Subsingleton.elim a PUnit.unit, fun _ ↦ rfl⟩

namespace EffectAlgebra.Instances
attribute [scoped instance] instEffectAlgebraPUnit
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

theorem GeneralizedEffectAlgebra.punit_oadd? (a b : PUnit.{u + 1}) :
    oadd? a b = some PUnit.unit := by rfl

theorem GeneralizedEffectAlgebra.punit_ortho (a b : PUnit.{u + 1}) : Ortho a b := by
  simp [Ortho, punit_oadd?]

theorem GeneralizedEffectAlgebra.punit_le (a b : PUnit.{u + 1}) :
    @LE.le PUnit.{u + 1} GeneralizedEffectAlgebra.instPartialOrder.toLE a b :=
  ⟨PUnit.unit, by cases b; rfl⟩

namespace EffectAlgebra.Instances
attribute [scoped simp]
  Order.GeneralizedEffectAlgebra.punit_oadd? Order.GeneralizedEffectAlgebra.punit_ortho
  Order.GeneralizedEffectAlgebra.punit_le
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

private lemma option_bind_map_prod_eq_some {α : Type u} {β : Type v}
    (o₁ : Option α) (o₂ : Option β) (x : α × β) :
    (o₁.bind fun c₁ ↦ o₂.map fun c₂ ↦ (c₁, c₂)) = some x ↔ o₁ = some x.1 ∧ o₂ = some x.2 := by
  cases o₁ <;> cases o₂ <;> simp [Prod.ext_iff, eq_comm]

private lemma option_bind_map_prod_interchange {α : Type u} {β : Type v}
    (o₁ : Option α) (o₂ : Option β) (g₁ : α → Option α) (g₂ : β → Option β) :
    ((o₁.bind fun x₁ ↦ o₂.map fun x₂ ↦ (x₁, x₂)).bind fun p ↦
      (g₁ p.1).bind fun y₁ ↦ (g₂ p.2).map fun y₂ ↦ (y₁, y₂)) =
    (o₁.bind g₁).bind fun y₁ ↦ (o₂.bind g₂).map fun y₂ ↦ (y₁, y₂) := by
  cases o₁ <;> cases o₂ <;> simp

/-- Componentwise `GeneralizedEffectAlgebra` instance on `E₁ × E₂`. -/
@[expose, instance_reducible] def instGeneralizedEffectAlgebraProd {E₁ : Type u} {E₂ : Type v}
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] :
    GeneralizedEffectAlgebra (E₁ × E₂) where
  zero := (0, 0)
  oadd? a b := (oadd? a.1 b.1).bind fun c₁ ↦ (oadd? a.2 b.2).map fun c₂ ↦ (c₁, c₂)
  oadd?_comm a b := by rw [oadd?_comm a.1 b.1, oadd?_comm a.2 b.2]
  oadd?_assoc a b c := by
    rw [option_bind_map_prod_interchange (oadd? a.1 b.1) (oadd? a.2 b.2) (oadd? · c.1)
        (oadd? · c.2), option_bind_map_prod_interchange (oadd? b.1 c.1) (oadd? b.2 c.2)
        (oadd? a.1) (oadd? a.2), oadd?_assoc a.1 b.1 c.1, oadd?_assoc a.2 b.2 c.2]
  zero_oadd? a := by
    change ((oadd? (0 : E₁) a.1).bind fun c₁ ↦ (oadd? (0 : E₂) a.2).map fun c₂ ↦ (c₁, c₂)) = _
    rw [zero_oadd?, zero_oadd?]; rfl
  oadd?_cancel {a b c s} hab hac := by
    rw [option_bind_map_prod_eq_some] at hab hac
    exact Prod.ext (oadd?_cancel hab.1 hac.1) (oadd?_cancel hab.2 hac.2)
  eq_zero_of_oadd?_eq_zero {a b} hab := by
    have h' : oadd? a.1 b.1 = some 0 ∧ oadd? a.2 b.2 = some 0 :=
      (option_bind_map_prod_eq_some _ _ (0, 0)).mp hab
    exact Prod.ext (eq_zero_of_oadd?_eq_zero h'.1) (eq_zero_of_oadd?_eq_zero h'.2)

namespace EffectAlgebra.Instances
attribute [scoped instance] instGeneralizedEffectAlgebraProd
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

/-- Componentwise `EffectAlgebra` instance on `E₁ × E₂`. -/
@[expose, instance_reducible] def instEffectAlgebraProd {E₁ : Type u} {E₂ : Type v}
    [EffectAlgebra E₁] [EffectAlgebra E₂] :
    EffectAlgebra (E₁ × E₂) where
  one := (1, 1)
  compl a := (compl a.1, compl a.2)
  oadd?_eq_one_iff a b := by
    change ((oadd? a.1 b.1).bind fun c₁ ↦ (oadd? a.2 b.2).map fun c₂ ↦ (c₁, c₂)) =
      some (1, 1) ↔ b = (compl a.1, compl a.2)
    rw [option_bind_map_prod_eq_some, oadd?_eq_one_iff, oadd?_eq_one_iff, Prod.ext_iff]
  ortho_one_iff a := by
    change (((oadd? a.1 1).bind fun c₁ ↦ (oadd? a.2 1).map fun c₂ ↦ (c₁, c₂))).isSome = true ↔
      a = (0, 0)
    rw [Option.isSome_iff_exists]
    simp only [option_bind_map_prod_eq_some, Prod.exists, exists_and_left, exists_and_right,
      ← Option.isSome_iff_exists, ortho_one_iff, Prod.ext_iff]

namespace EffectAlgebra.Instances
attribute [scoped instance] instEffectAlgebraProd
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

section ProdSimp

variable {E₁ : Type u} {E₂ : Type v}

/-- Definitional characterization of `0` on `E₁ × E₂`. -/
theorem GeneralizedEffectAlgebra.prod_zero_def
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] :
    (0 : E₁ × E₂) = (0, 0) := by rfl

theorem GeneralizedEffectAlgebra.prod_zero_fst
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] : (0 : E₁ × E₂).1 = 0 := by rfl

theorem GeneralizedEffectAlgebra.prod_zero_snd
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] : (0 : E₁ × E₂).2 = 0 := by rfl

/-- Definitional characterization of `1` on `E₁ × E₂`. -/
theorem EffectAlgebra.prod_one_def [EffectAlgebra E₁] [EffectAlgebra E₂] :
    (1 : E₁ × E₂) = (1, 1) := by rfl

theorem EffectAlgebra.prod_one_fst [EffectAlgebra E₁] [EffectAlgebra E₂] :
    (1 : E₁ × E₂).1 = 1 := by rfl

theorem EffectAlgebra.prod_one_snd [EffectAlgebra E₁] [EffectAlgebra E₂] :
    (1 : E₁ × E₂).2 = 1 := by rfl

theorem EffectAlgebra.prod_compl [EffectAlgebra E₁] [EffectAlgebra E₂]
    (a : E₁ × E₂) : compl a = (compl a.1, compl a.2) := by rfl

theorem GeneralizedEffectAlgebra.prod_oadd?_eq_some_iff
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] {a b c : E₁ × E₂} :
    oadd? a b = some c ↔ oadd? a.1 b.1 = some c.1 ∧ oadd? a.2 b.2 = some c.2 := by
  exact option_bind_map_prod_eq_some (oadd? a.1 b.1) (oadd? a.2 b.2) c

theorem GeneralizedEffectAlgebra.prod_ortho_iff
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] {a b : E₁ × E₂} :
    Ortho a b ↔ Ortho a.1 b.1 ∧ Ortho a.2 b.2 := by
  simp only [Ortho, Option.isSome_iff_exists, prod_oadd?_eq_some_iff, Prod.exists,
    exists_and_left, exists_and_right]

theorem GeneralizedEffectAlgebra.prod_oadd
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] {a b : E₁ × E₂} (h : Ortho a b) :
    oadd a b = (oadd a.1 b.1, oadd a.2 b.2) := by
  rcases prod_ortho_iff.mp h with ⟨h1, h2⟩
  have hs : oadd? a b = some (oadd a.1 b.1, oadd a.2 b.2) :=
    prod_oadd?_eq_some_iff.mpr ⟨oadd?_eq_some h1, oadd?_eq_some h2⟩
  rw [oadd_def, hs, Option.getD_some]

theorem GeneralizedEffectAlgebra.prod_le_iff
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] {a b : E₁ × E₂} :
    @LE.le (E₁ × E₂) GeneralizedEffectAlgebra.instPartialOrder.toLE a b ↔
      a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  simp only [le_def, prod_oadd?_eq_some_iff, Prod.exists, exists_and_left, exists_and_right]

namespace EffectAlgebra.Instances
attribute [scoped simp]
  Order.GeneralizedEffectAlgebra.prod_zero_fst Order.GeneralizedEffectAlgebra.prod_zero_snd
  Order.EffectAlgebra.prod_one_fst Order.EffectAlgebra.prod_one_snd
  Order.EffectAlgebra.prod_compl Order.GeneralizedEffectAlgebra.prod_oadd?_eq_some_iff
  Order.GeneralizedEffectAlgebra.prod_ortho_iff Order.GeneralizedEffectAlgebra.prod_oadd
  Order.GeneralizedEffectAlgebra.prod_le_iff
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

/-- Componentwise partial subtraction on `E₁ × E₂` when `b.1 ≤ a.1` and `b.2 ≤ a.2`. -/
theorem GeneralizedEffectAlgebra.prod_osub_of_le
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂] {a b : E₁ × E₂}
    (h1 : b.1 ≤ a.1) (h2 : b.2 ≤ a.2) :
    osub a b = (osub a.1 b.1, osub a.2 b.2) :=
  osub_eq_of_oadd (prod_oadd?_eq_some_iff.mpr ⟨osub_spec h1, osub_spec h2⟩)

end ProdSimp

section ULiftModel

/-- Universe-lifted `GeneralizedEffectAlgebra` structure on `ULift.{v} E` (provided as an explicit
definition rather than a global instance to avoid diamonds with `instEffectAlgebraULiftBool`). -/
@[expose, instance_reducible]
def GeneralizedEffectAlgebra.ulift {E : Type u} [GeneralizedEffectAlgebra E] :
    GeneralizedEffectAlgebra (ULift.{v} E) where
  zero := ULift.up 0
  oadd? a b := (oadd? a.down b.down).map ULift.up
  oadd?_comm a b := by rw [oadd?_comm a.down b.down]
  oadd?_assoc a b c := by
    have hL : ((oadd? a.down b.down).map ULift.up).bind
          (fun ab ↦ (oadd? ab.down c.down).map ULift.up) =
        ((oadd? a.down b.down).bind (fun ab ↦ oadd? ab c.down)).map ULift.up := by
      cases oadd? a.down b.down <;> rfl
    have hR : ((oadd? b.down c.down).map ULift.up).bind
          (fun bc ↦ (oadd? a.down bc.down).map ULift.up) =
        ((oadd? b.down c.down).bind (fun bc ↦ oadd? a.down bc)).map ULift.up := by
      cases oadd? b.down c.down <;> rfl
    rw [hL, hR, oadd?_assoc]
  zero_oadd? a := by
    change (oadd? (0 : E) a.down).map ULift.up = some a
    rw [zero_oadd?]; rfl
  oadd?_cancel {a b c s} hab hac := by
    rcases Option.map_eq_some_iff.mp hab with ⟨u, hu, hus⟩
    rcases Option.map_eq_some_iff.mp hac with ⟨v, hv, hvs⟩
    have huv : u = v := ULift.up.inj (hus.trans hvs.symm)
    subst huv
    exact ULift.ext (oadd?_cancel hu hv)
  eq_zero_of_oadd?_eq_zero {a b} hab := by
    rcases Option.map_eq_some_iff.mp hab with ⟨u, hu, hu0⟩
    have h0 : u = 0 := ULift.up.inj hu0
    exact ULift.ext (eq_zero_of_oadd?_eq_zero (h0 ▸ hu))

/-- Universe-lifted `EffectAlgebra` structure on `ULift.{v} E` (provided as an explicit definition
rather than a global instance to avoid diamonds with `instEffectAlgebraULiftBool`). -/
@[expose, instance_reducible]
def EffectAlgebra.ulift {E : Type u} [EffectAlgebra E] : EffectAlgebra (ULift.{v} E) where
  toGeneralizedEffectAlgebra := GeneralizedEffectAlgebra.ulift
  one := ULift.up 1
  compl a := ULift.up (compl a.down)
  oadd?_eq_one_iff a b := by
    change (oadd? a.down b.down).map ULift.up = some (ULift.up 1) ↔ b = ULift.up (compl a.down)
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, hw, hw1⟩
      have h1 : w = 1 := ULift.up.inj hw1
      exact ULift.ext ((oadd?_eq_one_iff a.down b.down).mp (h1 ▸ hw))
    · rintro rfl
      exact ⟨1, (oadd?_eq_one_iff a.down (compl a.down)).mpr rfl, rfl⟩
  ortho_one_iff a := by
    change ((oadd? a.down 1).map ULift.up).isSome = true ↔ a = ULift.up 0
    rw [Option.isSome_map, ortho_one_iff]
    exact ⟨fun h ↦ ULift.ext h, fun h ↦ congrArg ULift.down h⟩

theorem GeneralizedEffectAlgebra.ulift_oadd?_eq_some_iff {E : Type u} [GeneralizedEffectAlgebra E]
    {a b c : ULift.{v} E} :
    @oadd? (ULift.{v} E) GeneralizedEffectAlgebra.ulift a b = some c ↔
      oadd? a.down b.down = some c.down := by
  change (oadd? a.down b.down).map ULift.up = some c ↔ _
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨w, hw, hwc⟩ ↦ hwc ▸ hw, fun h ↦ ⟨c.down, h, rfl⟩⟩

theorem GeneralizedEffectAlgebra.ulift_le_iff {E : Type u} [GeneralizedEffectAlgebra E]
    {a b : ULift.{v} E} :
    @LE.le (ULift.{v} E) (@GeneralizedEffectAlgebra.instPartialOrder _
      GeneralizedEffectAlgebra.ulift).toLE a b ↔ a.down ≤ b.down := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.down, ulift_oadd?_eq_some_iff.mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨ULift.up c, ulift_oadd?_eq_some_iff.mpr hc⟩

end ULiftModel

end CanonicalInstances

end Order
