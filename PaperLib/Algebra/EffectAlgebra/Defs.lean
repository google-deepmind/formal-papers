module

public import PaperLib.Algebra.EffectAlgebra.Category
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Foulis–Bennett Effect Algebras and Sharp Elements

This module re-exports the canonical Foulis–Bennett effect algebra hierarchy (`Order.EffectAlgebra`
and `Order.EffectAlgebraHom`) inside `namespace QuantumLogic` (`QuantumLogic.EffectAlgebra` and
`QuantumLogic.EffectHom`), and develops **sharp elements** in the sense of Gudder
(*Tatra Mt. Math. Publ.* 15 (1998), 23–30), orthoalgebras, ortho-difference calculus, and the
canonical Boolean, ordered-ring unit-interval (`Set.Icc (0 : R) 1`), and direct-product models.

`QuantumLogic.EffectAlgebra` is an abbreviation for `Order.EffectAlgebra`, and
`QuantumLogic.EffectHom` is an abbreviation for `Order.EffectAlgebraHom`. Where nontriviality
(`0 ≠ 1`) is needed, it is expressed via `[Nontrivial E]` rather than a class axiom, so both
subsingleton and nontrivial effect algebras share a single unified hierarchy.

## Main declarations

- `QuantumLogic.EffectAlgebra`: canonical abbreviation for `Order.EffectAlgebra`.
- `QuantumLogic.EffectAlgebra.ofCore`, `QuantumLogic.EffectAlgebra.ofCoreWithOrder`: smart
  constructors factoring through `Order.EffectAlgebra.ofAxioms`.
- `QuantumLogic.EffectAlgebra.Orth`, `QuantumLogic.EffectAlgebra.osum`,
  `QuantumLogic.EffectAlgebra.twoSum`, `QuantumLogic.EffectAlgebra.odiff`: orthogonality
  predicate, totalized orthogonal sum (with `0` fallback outside `Orth`), doubling `2a`, and
  partial ortho-difference `b ⊖ a = (a ⊕ b')'`.
- `QuantumLogic.EffectAlgebra.oadd_left_cancel`, `QuantumLogic.EffectAlgebra.oadd_right_cancel`,
  `QuantumLogic.EffectAlgebra.eq_zero_of_oadd_eq_zero`, `QuantumLogic.EffectAlgebra.orth_assoc_iff`,
  `QuantumLogic.EffectAlgebra.osum_assoc`, `QuantumLogic.EffectAlgebra.orth_iff_le_ocompl`,
  `QuantumLogic.EffectAlgebra.ocompl_le_ocompl_iff`, `QuantumLogic.EffectAlgebra.osum_le_osum`,
  `QuantumLogic.EffectAlgebra.oadd_odiff`: cancellation, positivity, associativity, De Morgan order
  duality, monotonicity of `Orth` and `osum`, and unique ortho-difference witnesses.
- `QuantumLogic.EffectAlgebra.IsSharp`, `QuantumLogic.EffectAlgebra.isSharp_iff_isGLB`,
  `QuantumLogic.EffectAlgebra.sharpSet`,
  `QuantumLogic.EffectAlgebra.eq_zero_of_isSharp_of_orth_self`,
  `QuantumLogic.EffectAlgebra.eq_osum_of_isSharp_of_le`,
  `QuantumLogic.EffectAlgebra.IsOrthoalgebra`,
  `QuantumLogic.EffectAlgebra.isOrthoalgebra_iff_forall_orth_self_eq_zero`: Gudder's sharp elements
  (`a ∧ a' = 0`), minimal-upper-bound property, and orthoalgebras.
- `QuantumLogic.EffectHom`, `QuantumLogic.EffectHom.id`, `QuantumLogic.EffectHom.comp`: canonical
  abbreviation for `Order.EffectAlgebraHom` with compatibility API.
- `QuantumLogic.EffectAlgebra.instEffectAlgebraBool`,
  `QuantumLogic.EffectAlgebra.instEffectAlgebraIcc`,
  `QuantumLogic.EffectAlgebra.instEffectAlgebraProd`,
  `QuantumLogic.EffectAlgebra.isSharp_prod_iff`, `QuantumLogic.EffectAlgebra.isSharp_icc_int`,
  `QuantumLogic.EffectAlgebra.not_isSharp_half_icc_rat`: canonical Boolean, ordered-ring
  unit-interval, and direct-product effect algebras, with sharp (`Set.Icc (0 : ℤ) 1`) and unsharp
  (`Set.Icc (0 : ℚ) 1`) benchmarks.

## References

* Shen Jun, Wu Junde, *The average value inequality in sequential effect algebras*,
  arXiv:0903.5115 (2009) (source licensed under CC BY 3.0).
-/

public section

universe u v w

namespace QuantumLogic

/-- Canonical Foulis–Bennett effect algebra typeclass, unified with `Order.EffectAlgebra`. -/
abbrev EffectAlgebra := Order.EffectAlgebra

namespace EffectAlgebra

/-! ### 1. Core Operations, Axiom Compatibility, and Smart Constructors -/

section CoreAliases

variable {E : Type u} [EffectAlgebra E]

/-- The partial orthogonal sum `a ⊕ b`, unified with `Order.GeneralizedEffectAlgebra.oadd?`. -/
abbrev oadd : E → E → Option E :=
  Order.GeneralizedEffectAlgebra.oadd?

/-- The orthosupplement `a'` of `a`, unified with `Order.EffectAlgebra.compl`. -/
abbrev ocompl : E → E :=
  Order.EffectAlgebra.compl

/-- In any nontrivial effect algebra, `0 ≠ 1`. -/
theorem zero_ne_one [Nontrivial E] : (0 : E) ≠ 1 :=
  Order.EffectAlgebra.nontrivial_iff_zero_ne_one.mp ‹Nontrivial E›

/-- In any nontrivial effect algebra, `1 ≠ 0`. -/
theorem one_ne_zero [Nontrivial E] : (1 : E) ≠ 0 :=
  Order.EffectAlgebra.one_ne_zero

/-- `(EA1)` Partial commutativity: `a ⊕ b = b ⊕ a` as `Option E` values. -/
theorem oadd_comm (a b : E) : oadd a b = oadd b a :=
  Order.GeneralizedEffectAlgebra.oadd?_comm a b

/-- `(EA2)` Partial associativity: `(a ⊕ b) >>= (· ⊕ c) = (b ⊕ c) >>= oadd a`. -/
theorem oadd_bind_assoc (a b c : E) :
    (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a) :=
  Order.GeneralizedEffectAlgebra.oadd?_assoc a b c

/-- `(EA3)` Existence part: `a ⊕ a' = some 1`. -/
theorem oadd_ocompl (a : E) : oadd a (ocompl a) = some 1 :=
  Order.EffectAlgebra.oadd?_compl_self a

/-- `(EA3)` Uniqueness part: if `a ⊕ b = some 1`, then `b = a'`. -/
theorem eq_ocompl_of_oadd_eq_one {a b : E} (h : oadd a b = some 1) : b = ocompl a :=
  (Order.EffectAlgebra.oadd?_eq_one_iff a b).mp h

/-- `(EA4)` Zero-one law: if `a ⊕ 1` is defined, then `a = 0`. -/
theorem eq_zero_of_oadd_one_isSome {a : E} (h : (oadd a 1).isSome) : a = 0 :=
  (Order.EffectAlgebra.ortho_one_iff a).mp h

/-- Compatibility of the natural partial order with `oadd`: `a ≤ b` iff `∃ c, oadd a c = some b`. -/
theorem le_iff_exists_oadd (a b : E) : a ≤ b ↔ ∃ c, oadd a c = some b :=
  Order.GeneralizedEffectAlgebra.le_def

end CoreAliases

section Constructors

private lemma core_ortho_one_iff {E : Type u} (z o : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some o)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a o).isSome → a = z) (a : E) :
    (oadd a o).isSome ↔ a = z := by
  refine ⟨eq_zero_of_oadd_one_isSome, fun ha ↦ ?_⟩
  rw [ha]
  have ho : ocompl o = z := eq_zero_of_oadd_one_isSome (by rw [oadd_comm, oadd_ocompl]; rfl)
  rw [← ho, oadd_comm, oadd_ocompl]
  rfl

/-- Construct an `EffectAlgebra E` directly from the Foulis–Bennett axioms `(EA1)`–`(EA4)` via
`Order.EffectAlgebra.ofAxioms`. -/
@[expose, instance_reducible]
def ofCore {E : Type u}
    (z o : E)
    (oadd : E → E → Option E)
    (ocompl : E → E)
    (zero_ne_one : z ≠ o)
    (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some o)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some o → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a o).isSome → a = z) :
    EffectAlgebra E :=
  let _ : Zero E := ⟨z⟩
  let _ : One E := ⟨o⟩
  let _ := zero_ne_one
  Order.EffectAlgebra.ofAxioms oadd ocompl oadd_comm oadd_bind_assoc
    (fun a b ↦ ⟨eq_ocompl_of_oadd_eq_one, fun h ↦ h ▸ oadd_ocompl a⟩)
    (by exact core_ortho_one_iff z o oadd ocompl oadd_comm oadd_ocompl eq_zero_of_oadd_one_isSome)

/-- Construct an `EffectAlgebra E` on a carrier that already carries `Zero E`, `One E`, and
`PartialOrder E` instances via `Order.EffectAlgebra.ofAxioms`, reusing `[Zero E]` and `[One E]`
without diamonds (with the induced order agreeing propositionally with `PartialOrder E` via
`le_iff`). -/
@[expose, instance_reducible]
def ofCoreWithOrder {E : Type u} [Zero E] [One E] [PartialOrder E]
    (oadd : E → E → Option E)
    (ocompl : E → E)
    (zero_ne_one : (0 : E) ≠ 1)
    (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some 1)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some 1 → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a 1).isSome → a = 0)
    (le_iff : ∀ a b : E, a ≤ b ↔ ∃ c, oadd a c = some b) :
    EffectAlgebra E :=
  let _ := zero_ne_one
  let _ := le_iff
  Order.EffectAlgebra.ofAxioms oadd ocompl oadd_comm oadd_bind_assoc
    (fun a b ↦ ⟨eq_ocompl_of_oadd_eq_one, fun h ↦ h ▸ oadd_ocompl a⟩)
    (by exact core_ortho_one_iff 0 1 oadd ocompl oadd_comm oadd_ocompl eq_zero_of_oadd_one_isSome)

end Constructors

/-! ### 2. Orthogonality, Totalized Orthogonal Sum, and Doubling -/

section CoreAPI

variable {E : Type u} [EffectAlgebra E]

/-- Orthogonality predicate `a ⊥ b`, unified with `Order.GeneralizedEffectAlgebra.Ortho`. -/
abbrev Orth : E → E → Prop :=
  Order.GeneralizedEffectAlgebra.Ortho

/-- Definitional unfolding of `EffectAlgebra.Orth`. -/
theorem orth_def (a b : E) : Orth a b ↔ (oadd a b).isSome :=
  Order.GeneralizedEffectAlgebra.ortho_def a b

/-- `a` and `b` are orthogonal iff `oadd a b = some c` for some `c : E`. -/
theorem orth_iff_exists {a b : E} : Orth a b ↔ ∃ c, oadd a b = some c :=
  (orth_def a b).trans Option.isSome_iff_exists

theorem isSome_oadd_iff {a b : E} : (oadd a b).isSome ↔ Orth a b :=
  (orth_def a b).symm

@[grind =]
theorem oadd_eq_none_iff {a b : E} : oadd a b = none ↔ ¬ Orth a b := by
  rw [orth_def, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- Totalized orthogonal sum `a ⊕ b`, unified with `Order.GeneralizedEffectAlgebra.oadd`. -/
abbrev osum : E → E → E :=
  Order.GeneralizedEffectAlgebra.oadd

/-- Definitional unfolding of `EffectAlgebra.osum`. -/
theorem osum_def (a b : E) : osum a b = (oadd a b).getD 0 :=
  Order.GeneralizedEffectAlgebra.oadd_def a b

/-- When `oadd a b = some c`, the totalized orthogonal sum `osum a b` equals `c`. -/
@[simp low, grind →]
theorem osum_of_oadd_eq_some {a b c : E} (h : oadd a b = some c) : osum a b = c :=
  (Order.GeneralizedEffectAlgebra.oadd?_eq_some_iff.mp h).2

/-- When `Orth a b` holds, `oadd a b` evaluates to `some (osum a b)`. -/
theorem oadd_eq_some_osum {a b : E} (h : Orth a b) : oadd a b = some (osum a b) :=
  Order.GeneralizedEffectAlgebra.oadd?_eq_some h

/-- `oadd a b = some c` iff `Orth a b` holds and `osum a b = c`. -/
theorem oadd_eq_some_iff {a b c : E} : oadd a b = some c ↔ Orth a b ∧ osum a b = c :=
  Order.GeneralizedEffectAlgebra.oadd?_eq_some_iff

/-- Outside the orthogonality domain `¬ Orth a b`, `osum a b` defaults to `0`. -/
theorem osum_eq_zero_of_not_orth {a b : E} (h : ¬ Orth a b) : osum a b = 0 :=
  Order.GeneralizedEffectAlgebra.oadd_of_not_ortho h

/-- Doubling `2a = a ⊕ a` of an effect `a` via the totalized orthogonal sum. -/
@[expose] def twoSum (a : E) : E :=
  osum a a

/-- Definitional unfolding of `EffectAlgebra.twoSum`. -/
theorem twoSum_def (a : E) : twoSum a = osum a a :=
  rfl

/-- When `a` is orthogonal to itself (`Orth a a`), `oadd a a = some (twoSum a)`. -/
theorem oadd_self_eq_some_twoSum {a : E} (h : Orth a a) : oadd a a = some (twoSum a) :=
  oadd_eq_some_osum h

/-- When `oadd a a = some c`, `twoSum a = c`. -/
theorem twoSum_of_oadd_self_eq_some {a c : E} (h : oadd a a = some c) : twoSum a = c :=
  osum_of_oadd_eq_some h

/-! ### 3. Fundamental Foulis–Bennett Algebraic Laws -/

/-- Orthosupplementation is an involution: `a'' = a`. -/
theorem ocompl_ocompl (a : E) : ocompl (ocompl a) = a :=
  Order.EffectAlgebra.compl_compl a

/-- The orthosupplement of `1` is `0`. -/
theorem ocompl_one : ocompl (1 : E) = 0 :=
  Order.EffectAlgebra.compl_one

/-- The orthosupplement of `0` is `1`. -/
theorem ocompl_zero : ocompl (0 : E) = 1 :=
  Order.EffectAlgebra.compl_zero

/-- Right neutral law for `oadd`: `a ⊕ 0 = some a`. -/
theorem oadd_zero (a : E) : oadd a 0 = some a :=
  Order.GeneralizedEffectAlgebra.oadd?_zero a

/-- Left neutral law for `oadd`: `0 ⊕ a = some a`. -/
theorem zero_oadd (a : E) : oadd 0 a = some a :=
  Order.GeneralizedEffectAlgebra.zero_oadd? a

/-- Right neutral law for `osum`: `osum a 0 = a`. -/
theorem osum_zero (a : E) : osum a 0 = a :=
  Order.GeneralizedEffectAlgebra.oadd_zero_right a

/-- Left neutral law for `osum`: `osum 0 a = a`. -/
theorem zero_osum (a : E) : osum 0 a = a :=
  Order.GeneralizedEffectAlgebra.oadd_zero_left a

@[simp, grind =]
theorem twoSum_zero : twoSum (0 : E) = 0 :=
  osum_zero 0

theorem orth_zero_right (a : E) : Orth a 0 :=
  Order.GeneralizedEffectAlgebra.ortho_zero_right a

theorem orth_zero_left (a : E) : Orth 0 a :=
  Order.GeneralizedEffectAlgebra.ortho_zero_left a

@[simp]
theorem orth_one_right_iff {a : E} : Orth a 1 ↔ a = 0 :=
  (orth_def a 1).trans (Order.EffectAlgebra.ortho_one_iff a)

@[simp]
theorem orth_one_left_iff {a : E} : Orth 1 a ↔ a = 0 := by
  rw [orth_def, oadd_comm, ← orth_def, orth_one_right_iff]

@[simp]
theorem oadd_one_eq_some_iff {a c : E} : oadd a 1 = some c ↔ a = 0 ∧ c = 1 := by
  constructor
  · intro h
    have ha : a = 0 := eq_zero_of_oadd_one_isSome (Option.isSome_iff_exists.mpr ⟨c, h⟩)
    subst ha
    exact ⟨rfl, (Option.some.inj ((zero_oadd (1 : E)).symm.trans h)).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_oadd 1

@[simp]
theorem one_oadd_eq_some_iff {a c : E} : oadd 1 a = some c ↔ a = 0 ∧ c = 1 := by
  rw [oadd_comm, oadd_one_eq_some_iff]

theorem oadd_ocompl_self (a : E) : oadd a (ocompl a) = some 1 :=
  Order.EffectAlgebra.oadd?_compl_self a

theorem ocompl_oadd_self (a : E) : oadd (ocompl a) a = some 1 :=
  Order.EffectAlgebra.compl_oadd?_self a

theorem osum_ocompl_self (a : E) : osum a (ocompl a) = 1 :=
  Order.EffectAlgebra.oadd_compl_self a

theorem ocompl_osum_self (a : E) : osum (ocompl a) a = 1 :=
  Order.EffectAlgebra.compl_oadd_self a

theorem orth_ocompl_right (a : E) : Orth a (ocompl a) :=
  Order.EffectAlgebra.ortho_compl_self a

theorem orth_ocompl_left (a : E) : Orth (ocompl a) a :=
  Order.EffectAlgebra.compl_ortho_self a

/-- Symmetry of orthogonality `Orth`. -/
theorem orth_symm {a b : E} (h : Orth a b) : Orth b a :=
  Order.GeneralizedEffectAlgebra.Ortho.symm h

/-- Commutativity of orthogonality `Orth`. -/
theorem orth_comm {a b : E} : Orth a b ↔ Orth b a :=
  Order.GeneralizedEffectAlgebra.ortho_comm a b

/-- Commutativity of the totalized orthogonal sum `osum`. -/
theorem osum_comm (a b : E) : osum a b = osum b a :=
  Order.GeneralizedEffectAlgebra.oadd_comm a b

/-! ### 4. Cancellation, Positivity, and Partial Associativity -/

/-- Left cancellation for `oadd`: if `oadd a b = some d` and `oadd a c = some d`, then `b = c`. -/
theorem oadd_left_cancel {a b c d : E} (hab : oadd a b = some d) (hac : oadd a c = some d) :
    b = c :=
  Order.GeneralizedEffectAlgebra.oadd?_cancel hab hac

/-- Right cancellation for `oadd`: if `oadd a c = some d` and `oadd b c = some d`, then `a = b`. -/
theorem oadd_right_cancel {a b c d : E} (hac : oadd a c = some d) (hbc : oadd b c = some d) :
    a = b :=
  oadd_left_cancel ((oadd_comm c a).trans hac) ((oadd_comm c b).trans hbc)

/-- Left cancellation for `osum` on orthogonal pairs. -/
theorem osum_left_cancel {a b c : E} (hab : Orth a b) (hac : Orth a c)
    (h : osum a b = osum a c) : b = c :=
  Order.GeneralizedEffectAlgebra.oadd_left_cancel hab hac h

/-- Right cancellation for `osum` on orthogonal pairs. -/
theorem osum_right_cancel {a b c : E} (hac : Orth a c) (hbc : Orth b c)
    (h : osum a c = osum b c) : a = b :=
  Order.GeneralizedEffectAlgebra.oadd_right_cancel hac hbc h

/-- Positivity law for `oadd`: if `oadd a b = some 0`, then both `a = 0` and `b = 0`. -/
theorem eq_zero_of_oadd_eq_zero {a b : E} (h : oadd a b = some 0) : a = 0 ∧ b = 0 :=
  ⟨Order.GeneralizedEffectAlgebra.eq_zero_of_oadd?_eq_zero h,
    Order.GeneralizedEffectAlgebra.eq_zero_of_oadd?_eq_zero ((oadd_comm b a).trans h)⟩

@[simp]
theorem oadd_eq_some_zero_iff {a b : E} : oadd a b = some 0 ↔ a = 0 ∧ b = 0 :=
  ⟨eq_zero_of_oadd_eq_zero, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact zero_oadd 0⟩

/-- Positivity law for `osum` on orthogonal pairs: `osum a b = 0 ↔ a = 0 ∧ b = 0`. -/
theorem osum_eq_zero_iff {a b : E} (h : Orth a b) : osum a b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h0 ↦ ⟨Order.GeneralizedEffectAlgebra.eq_zero_of_oadd_eq_zero h h0,
      Order.GeneralizedEffectAlgebra.eq_zero_right_of_oadd_eq_zero h h0⟩,
    fun ⟨ha, hb⟩ ↦ by subst ha hb; exact osum_zero 0⟩

/-- Forward partial associativity for `oadd`: if `a ⊕ b = some ab` and `ab ⊕ c = some abc`, then
there exists `bc` such that `b ⊕ c = some bc` and `a ⊕ bc = some abc`. -/
theorem oadd_assoc_exists {a b c ab abc : E} (hab : oadd a b = some ab)
    (habc : oadd ab c = some abc) : ∃ bc, oadd b c = some bc ∧ oadd a bc = some abc := by
  have h := oadd_bind_assoc a b c
  rw [hab, Option.bind_some, habc] at h
  cases hbc : oadd b c with
  | none => rw [hbc, Option.bind_none] at h; cases h
  | some bc =>
    rw [hbc, Option.bind_some] at h
    exact ⟨bc, rfl, h.symm⟩

/-- Reverse partial associativity for `oadd`: if `b ⊕ c = some bc` and `a ⊕ bc = some abc`, then
there exists `ab` such that `a ⊕ b = some ab` and `ab ⊕ c = some abc`. -/
theorem oadd_assoc_exists' {a b c bc abc : E} (hbc : oadd b c = some bc)
    (habc : oadd a bc = some abc) : ∃ ab, oadd a b = some ab ∧ oadd ab c = some abc := by
  have h := oadd_bind_assoc a b c
  rw [hbc, Option.bind_some, habc] at h
  cases hab : oadd a b with
  | none => rw [hab, Option.bind_none] at h; cases h
  | some ab =>
    rw [hab, Option.bind_some] at h
    exact ⟨ab, rfl, h⟩

/-- Associativity of definedness (`Orth`): `(a ⊥ b ∧ (a ⊕ b) ⊥ c) ↔ (b ⊥ c ∧ a ⊥ (b ⊕ c))`. -/
theorem orth_assoc_iff {a b c : E} :
    (Orth a b ∧ Orth (osum a b) c) ↔ (Orth b c ∧ Orth a (osum b c)) := by
  constructor
  · rintro ⟨hab, habc⟩
    have hbc := Order.GeneralizedEffectAlgebra.ortho_right_of_ortho_oadd_left hab habc
    exact ⟨hbc, (Order.GeneralizedEffectAlgebra.ortho_assoc_iff hab hbc).mp habc⟩
  · rintro ⟨hbc, habc⟩
    have hab := Order.GeneralizedEffectAlgebra.ortho_left_of_ortho_oadd_right hbc habc
    exact ⟨hab, (Order.GeneralizedEffectAlgebra.ortho_assoc_iff hab hbc).mpr habc⟩

/-- Associativity of `osum` whenever `(a ⊕ b) ⊕ c` is defined. -/
theorem osum_assoc {a b c : E} (hab : Orth a b) (habc : Orth (osum a b) c) :
    osum (osum a b) c = osum a (osum b c) :=
  Order.GeneralizedEffectAlgebra.oadd_assoc hab
    (Order.GeneralizedEffectAlgebra.ortho_right_of_ortho_oadd_left hab habc)

/-! ### 5. Order, Orthogonality Characterization, Monotonicity, and Ortho-Difference -/

theorem zero_le (a : E) : (0 : E) ≤ a :=
  Order.GeneralizedEffectAlgebra.zero_le a

theorem le_one (a : E) : a ≤ 1 :=
  Order.EffectAlgebra.le_one a

theorem le_zero_iff {a : E} : a ≤ (0 : E) ↔ a = 0 :=
  Order.GeneralizedEffectAlgebra.le_zero_iff

theorem one_le_iff {a : E} : (1 : E) ≤ a ↔ a = 1 :=
  Order.EffectAlgebra.one_le_iff

variable (E) in
/-- Induced `BoundedOrder` structure on an effect algebra with `⊥ = 0` and `⊤ = 1`, unified with
`Order.EffectAlgebra.instBoundedOrder`. -/
@[expose, instance_reducible]
def toBoundedOrder : BoundedOrder E :=
  Order.EffectAlgebra.instBoundedOrder

/-- Fundamental order characterization of orthogonality: `Orth a b ↔ a ≤ ocompl b`. -/
theorem orth_iff_le_ocompl {a b : E} : Orth a b ↔ a ≤ ocompl b :=
  Order.EffectAlgebra.ortho_iff_le_compl

/-- Symmetric order characterization of orthogonality: `Orth a b ↔ b ≤ ocompl a`. -/
theorem orth_iff_le_ocompl_left {a b : E} : Orth a b ↔ b ≤ ocompl a := by
  rw [orth_comm, orth_iff_le_ocompl]

/-- Order-reversing involution law: `ocompl a ≤ ocompl b ↔ b ≤ a`. -/
theorem ocompl_le_ocompl_iff {a b : E} : ocompl a ≤ ocompl b ↔ b ≤ a :=
  Order.EffectAlgebra.compl_le_compl_iff

/-- Orthosupplementation is antitone (`a ≤ b → ocompl b ≤ ocompl a`). -/
theorem ocompl_antitone : Antitone (ocompl : E → E) :=
  fun _ _ h ↦ Order.EffectAlgebra.compl_le_compl h

/-- Orthosupplementation is injective. -/
theorem ocompl_injective : Function.Injective (ocompl : E → E) :=
  Function.Involutive.injective ocompl_ocompl

theorem ocompl_inj {a b : E} : ocompl a = ocompl b ↔ a = b :=
  Order.EffectAlgebra.compl_inj

theorem ocompl_eq_zero_iff {a : E} : ocompl a = 0 ↔ a = 1 :=
  Order.EffectAlgebra.compl_eq_zero_iff

theorem ocompl_eq_one_iff {a : E} : ocompl a = 1 ↔ a = 0 :=
  Order.EffectAlgebra.compl_eq_one_iff

/-- If `Orth a b`, then `a ≤ osum a b`. -/
theorem le_osum_left {a b : E} (h : Orth a b) : a ≤ osum a b :=
  Order.GeneralizedEffectAlgebra.le_oadd_left h

/-- If `Orth a b`, then `b ≤ osum a b`. -/
theorem le_osum_right {a b : E} (h : Orth a b) : b ≤ osum a b :=
  Order.GeneralizedEffectAlgebra.le_oadd_right h

/-- Left downward closure of `Orth`: if `a₁ ≤ a₂` and `Orth a₂ b`, then `Orth a₁ b`. -/
theorem orth_mono_left {a₁ a₂ b : E} (ha : a₁ ≤ a₂) (h : Orth a₂ b) : Orth a₁ b :=
  Order.GeneralizedEffectAlgebra.ortho_of_le_left ha h

/-- Right downward closure of `Orth`: if `b₁ ≤ b₂` and `Orth a b₂`, then `Orth a b₁`. -/
theorem orth_mono_right {a b₁ b₂ : E} (hb : b₁ ≤ b₂) (h : Orth a b₂) : Orth a b₁ :=
  Order.GeneralizedEffectAlgebra.ortho_of_le_right hb h

/-- Two-sided downward closure of `Orth`. -/
theorem orth_mono {a₁ a₂ b₁ b₂ : E} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h : Orth a₂ b₂) :
    Orth a₁ b₁ :=
  Order.GeneralizedEffectAlgebra.ortho_of_ortho_of_le h ha hb

/-- Left monotonicity of `osum`: if `a₁ ≤ a₂` and `Orth a₂ b`, then `osum a₁ b ≤ osum a₂ b`. -/
theorem osum_le_osum_left {a₁ a₂ b : E} (ha : a₁ ≤ a₂) (h : Orth a₂ b) :
    osum a₁ b ≤ osum a₂ b :=
  Order.GeneralizedEffectAlgebra.oadd_le_oadd_right ha h

/-- Right monotonicity of `osum`: if `b₁ ≤ b₂` and `Orth a b₂`, then `osum a b₁ ≤ osum a b₂`. -/
theorem osum_le_osum_right {a b₁ b₂ : E} (hb : b₁ ≤ b₂) (h : Orth a b₂) :
    osum a b₁ ≤ osum a b₂ :=
  Order.GeneralizedEffectAlgebra.oadd_le_oadd_left hb h

/-- Two-sided monotonicity of `osum`: if `a₁ ≤ a₂`, `b₁ ≤ b₂`, and `Orth a₂ b₂`, then
`osum a₁ b₁ ≤ osum a₂ b₂`. -/
theorem osum_le_osum {a₁ a₂ b₁ b₂ : E} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h₂ : Orth a₂ b₂) :
    osum a₁ b₁ ≤ osum a₂ b₂ :=
  Order.GeneralizedEffectAlgebra.oadd_le_oadd ha hb h₂

/-- Ortho-difference `b ⊖ a := (a ⊕ b')'` in an effect algebra; when `a ≤ b`, this agrees with
`Order.GeneralizedEffectAlgebra.osub b a`, the unique element `c` satisfying `oadd a c = some b`.
-/
@[expose] def odiff (b a : E) : E :=
  ocompl (osum a (ocompl b))

/-- Definitional unfolding of `EffectAlgebra.odiff`. -/
theorem odiff_def (b a : E) : odiff b a = ocompl (osum a (ocompl b)) :=
  rfl

/-- Agreement between `odiff b a` and `Order.GeneralizedEffectAlgebra.osub b a` when `a ≤ b`. -/
theorem odiff_eq_osub {a b : E} (h : a ≤ b) :
    odiff b a = Order.GeneralizedEffectAlgebra.osub b a :=
  (Order.EffectAlgebra.osub_eq_compl_oadd_compl h).symm

/-- When `a ≤ b`, `oadd a (odiff b a) = some b`. -/
theorem oadd_odiff {a b : E} (h : a ≤ b) : oadd a (odiff b a) = some b := by
  rw [odiff_eq_osub h]
  exact Order.GeneralizedEffectAlgebra.osub_spec h

/-- When `a ≤ b`, `a` and `odiff b a` are orthogonal. -/
theorem orth_odiff {a b : E} (h : a ≤ b) : Orth a (odiff b a) :=
  orth_iff_exists.mpr ⟨b, oadd_odiff h⟩

@[simp]
theorem osum_odiff {a b : E} (h : a ≤ b) : osum a (odiff b a) = b :=
  osum_of_oadd_eq_some (oadd_odiff h)

/-- Uniqueness of the ortho-difference: if `oadd a c = some b`, then `c = odiff b a`. -/
theorem eq_odiff_of_oadd_eq {a b c : E} (h : oadd a c = some b) : c = odiff b a := by
  rw [odiff_eq_osub ⟨c, h⟩]
  exact (Order.GeneralizedEffectAlgebra.osub_eq_of_oadd h).symm

/-- When `a ≤ b`, `odiff b a ≤ b`. -/
theorem odiff_le {a b : E} (h : a ≤ b) : odiff b a ≤ b := by
  rw [odiff_eq_osub h]
  exact Order.GeneralizedEffectAlgebra.osub_le b a

@[simp, grind =]
theorem odiff_zero (b : E) : odiff b 0 = b := by
  rw [odiff_def, zero_osum, ocompl_ocompl]

@[simp, grind =]
theorem odiff_self (a : E) : odiff a a = 0 := by
  rw [odiff_def, osum_ocompl_self, ocompl_one]

@[simp, grind =]
theorem one_odiff (a : E) : odiff 1 a = ocompl a := by
  rw [odiff_def, ocompl_one, osum_zero]

/-- Double ortho-difference involution: when `a ≤ b`, `odiff b (odiff b a) = a`. -/
@[simp]
theorem odiff_odiff_self {a b : E} (h : a ≤ b) : odiff b (odiff b a) = a :=
  (eq_odiff_of_oadd_eq ((oadd_comm (odiff b a) a).trans (oadd_odiff h))).symm

/-- Cancellation of `osum` on the left by `odiff`: when `Orth a b`, `odiff (osum a b) a = b`. -/
@[simp]
theorem odiff_osum_left {a b : E} (h : Orth a b) : odiff (osum a b) a = b :=
  (eq_odiff_of_oadd_eq (oadd_eq_some_osum h)).symm

/-- Cancellation of `osum` on the right by `odiff`: when `Orth a b`, `odiff (osum a b) b = a`. -/
@[simp]
theorem odiff_osum_right_self {a b : E} (h : Orth a b) : odiff (osum a b) b = a := by
  rw [osum_comm, odiff_osum_left (orth_symm h)]

/-- Telescopic orthogonality of successive ortho-differences: if `a ≤ b` and `b ≤ c`, then
`Orth (odiff c b) (odiff b a)`. -/
theorem orth_odiff_odiff {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    Orth (odiff c b) (odiff b a) := by
  obtain ⟨w, hw, _⟩ := oadd_assoc_exists (oadd_odiff hab) (oadd_odiff hbc)
  exact orth_symm (orth_iff_exists.mpr ⟨w, hw⟩)

/-- Telescopic sum of successive ortho-differences: if `a ≤ b` and `b ≤ c`, then
`osum (odiff c b) (odiff b a) = odiff c a`. -/
theorem osum_odiff_odiff {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    osum (odiff c b) (odiff b a) = odiff c a := by
  obtain ⟨w, hw, haw⟩ := oadd_assoc_exists (oadd_odiff hab) (oadd_odiff hbc)
  rw [osum_comm, osum_of_oadd_eq_some hw]
  exact eq_odiff_of_oadd_eq haw

/-- If `a ≤ b` and `b ≤ c`, then `odiff c b ≤ odiff c a`. -/
theorem odiff_le_odiff_left {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    odiff c b ≤ odiff c a :=
  (le_osum_left (orth_odiff_odiff hab hbc)).trans_eq (osum_odiff_odiff hab hbc)

/-- If `a ≤ b` and `b ≤ c`, then `odiff (odiff c a) (odiff c b) = odiff b a`. -/
theorem odiff_odiff_right {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    odiff (odiff c a) (odiff c b) = odiff b a := by
  rw [← osum_odiff_odiff hab hbc, odiff_osum_left (orth_odiff_odiff hab hbc)]

/-- Translation invariance of `odiff`: if `a₁ ≤ a₂` and `Orth a₂ b`, then
`odiff (osum a₂ b) (osum a₁ b) = odiff a₂ a₁`. -/
theorem odiff_osum_right {a₁ a₂ b : E} (ha : a₁ ≤ a₂) (hb : Orth a₂ b) :
    odiff (osum a₂ b) (osum a₁ b) = odiff a₂ a₁ := by
  rw [odiff_eq_osub (osum_le_osum_left ha hb), odiff_eq_osub ha,
    Order.GeneralizedEffectAlgebra.osub_oadd_osub hb ha le_rfl,
    Order.GeneralizedEffectAlgebra.osub_self, Order.GeneralizedEffectAlgebra.oadd_zero_right]

/-! ### 6. Sharp Elements (Gudder 1998) -/

/-- An element `a` of an effect algebra is *sharp* (Gudder 1998) if the greatest lower bound of
`a` and `a'` is `0`, i.e., every `x ≤ a` with `x ≤ ocompl a` satisfies `x = 0`. -/
@[expose] def IsSharp (a : E) : Prop :=
  ∀ ⦃x : E⦄, x ≤ a → x ≤ ocompl a → x = 0

/-- Definitional unfolding of `EffectAlgebra.IsSharp`. -/
theorem isSharp_def (a : E) : IsSharp a ↔ ∀ ⦃x : E⦄, x ≤ a → x ≤ ocompl a → x = 0 :=
  Iff.rfl

/-- `IsSharp a` holds iff `0` is the greatest lower bound of `{a, ocompl a}`. -/
theorem isSharp_iff_isGLB {a : E} : IsSharp a ↔ IsGLB {a, ocompl a} (0 : E) := by
  constructor
  · intro hs
    refine ⟨fun y _ ↦ zero_le y, fun x hx ↦ le_zero_iff.mpr ?_⟩
    exact hs (hx (Set.mem_insert a _)) (hx (Set.mem_insert_of_mem a rfl))
  · rintro ⟨_, hglb⟩ x hxa hxa'
    refine le_zero_iff.mp (hglb ?_)
    rintro y (rfl | rfl)
    · exact hxa
    · exact hxa'

@[simp]
theorem isSharp_zero : IsSharp (0 : E) :=
  fun _ hx _ ↦ le_zero_iff.mp hx

@[simp]
theorem isSharp_one : IsSharp (1 : E) :=
  fun _ _ hx ↦ le_zero_iff.mp (ocompl_one (E := E) ▸ hx)

@[simp]
theorem isSharp_ocompl_iff {a : E} : IsSharp (ocompl a) ↔ IsSharp a := by
  constructor
  · intro h x hxa hxa'
    exact h hxa' ((ocompl_ocompl a).symm ▸ hxa)
  · intro h x hxa' hxa
    exact h ((ocompl_ocompl a) ▸ hxa) hxa'

/-- If `a` is sharp and orthogonal to itself (`Orth a a`), then `a = 0`. -/
theorem eq_zero_of_isSharp_of_orth_self {a : E} (hs : IsSharp a) (ho : Orth a a) : a = 0 :=
  hs le_rfl (orth_iff_le_ocompl.mp ho)

/-- Minimal-upper-bound property for sharp orthosums: if `IsSharp a`, `Orth a b`, `a ≤ u`,
`b ≤ u`, and `u ≤ osum a b`, then `u = osum a b`. -/
theorem eq_osum_of_isSharp_of_le {a b u : E} (ha : IsSharp a) (hab : Orth a b)
    (hau : a ≤ u) (hbu : b ≤ u) (hu : u ≤ osum a b) : u = osum a b := by
  let d := odiff (osum a b) u
  have hud : oadd u d = some (osum a b) := oadd_odiff hu
  have had : Orth a d := orth_mono_left hau (orth_odiff hu)
  have hd_le_a' : d ≤ ocompl a := orth_iff_le_ocompl_left.mp had
  obtain ⟨w, hbw, hbw_eq⟩ := oadd_assoc_exists (oadd_odiff hbu) hud
  have hw_eq_a : w = a :=
    oadd_left_cancel hbw_eq ((oadd_comm b a).trans (oadd_eq_some_osum hab))
  have hd_le_a : d ≤ a :=
    (le_iff_exists_oadd d a).mpr ⟨odiff u b, (oadd_comm d (odiff u b)).trans (hw_eq_a ▸ hbw)⟩
  have hd0 : d = 0 := ha hd_le_a hd_le_a'
  have hud0 : oadd u 0 = some (osum a b) := hd0 ▸ hud
  exact Option.some.inj ((oadd_zero u).symm.trans hud0)

variable (E) in
/-- The subset `{a : E | IsSharp a}` of sharp elements of an effect algebra `E`. -/
@[expose] def sharpSet : Set E :=
  {a : E | IsSharp a}

variable (E) in
/-- Definitional unfolding of `EffectAlgebra.sharpSet`. -/
theorem sharpSet_def : sharpSet E = {a : E | IsSharp a} :=
  rfl

@[simp, grind =]
theorem mem_sharpSet_iff {a : E} : a ∈ sharpSet E ↔ IsSharp a :=
  Iff.rfl

variable (E) in
/-- An effect algebra `E` is an *orthoalgebra* if every element of `E` is sharp. -/
@[expose] def IsOrthoalgebra : Prop :=
  ∀ a : E, IsSharp a

variable (E) in
/-- Definitional unfolding of `EffectAlgebra.IsOrthoalgebra`. -/
theorem isOrthoalgebra_def : IsOrthoalgebra E ↔ ∀ a : E, IsSharp a :=
  Iff.rfl

/-- An effect algebra is an orthoalgebra if and only if `0` is its unique isotropic element
(`∀ x : E, Orth x x → x = 0`). -/
theorem isOrthoalgebra_iff_forall_orth_self_eq_zero :
    IsOrthoalgebra E ↔ ∀ x : E, Orth x x → x = 0 := by
  constructor
  · exact fun h x hx ↦ eq_zero_of_isSharp_of_orth_self (h x) hx
  · intro h a x hxa hxa'
    exact h x (orth_mono_right hxa (orth_iff_le_ocompl.mpr hxa'))

end CoreAPI

end EffectAlgebra

/-! ### 7. Effect Algebra Morphisms -/

section Morphisms

/-- Bundled morphisms of effect algebras, unified with `Order.EffectAlgebraHom`. -/
abbrev EffectHom := Order.EffectAlgebraHom

namespace EffectHom

variable {E : Type u} {F : Type v} {G : Type w} {H : Type*}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G] [EffectAlgebra H]

@[simp, grind =]
theorem toFun_eq_coe (f : EffectHom E F) : f.toFun = f :=
  rfl

theorem coe_mk (f : Order.GEAHom E F) (h1 : f 1 = 1) :
    ⇑(Order.EffectAlgebraHom.mk f h1) = ⇑f :=
  rfl

/-- Extensionality for effect algebra morphisms. -/
theorem ext {f g : EffectHom E F} (h : ∀ a : E, f a = g a) : f = g :=
  Order.EffectAlgebraHom.ext h

/-- Effect algebra morphisms preserve `1`. -/
theorem map_one (f : EffectHom E F) : f 1 = 1 :=
  Order.EffectAlgebraHom.map_one f

/-- Effect algebra morphisms preserve defined orthogonal sums. -/
theorem map_oadd (f : EffectHom E F) {a b c : E} (h : EffectAlgebra.oadd a b = some c) :
    EffectAlgebra.oadd (f a) (f b) = some (f c) :=
  Order.EffectAlgebraHom.map_oadd?_eq_some f h

/-- Effect algebra morphisms preserve `0`. -/
theorem map_zero (f : EffectHom E F) : f 0 = 0 :=
  Order.EffectAlgebraHom.map_zero f

/-- Effect algebra morphisms preserve orthosupplements. -/
theorem map_ocompl (f : EffectHom E F) (a : E) :
    f (EffectAlgebra.ocompl a) = EffectAlgebra.ocompl (f a) :=
  Order.EffectAlgebraHom.map_compl f a

/-- Effect algebra morphisms preserve orthogonality (`Orth`). -/
theorem map_orth (f : EffectHom E F) {a b : E} (h : EffectAlgebra.Orth a b) :
    EffectAlgebra.Orth (f a) (f b) :=
  Order.EffectAlgebraHom.map_ortho f h

/-- Effect algebra morphisms preserve orthogonal sums `osum` on orthogonal pairs. -/
theorem map_osum (f : EffectHom E F) {a b : E} (h : EffectAlgebra.Orth a b) :
    f (EffectAlgebra.osum a b) = EffectAlgebra.osum (f a) (f b) :=
  Order.EffectAlgebraHom.map_oadd f h

/-- Effect algebra morphisms preserve ortho-differences `odiff` when `a ≤ b`. -/
theorem map_odiff (f : EffectHom E F) {a b : E} (h : a ≤ b) :
    f (EffectAlgebra.odiff b a) = EffectAlgebra.odiff (f b) (f a) :=
  EffectAlgebra.eq_odiff_of_oadd_eq (f.map_oadd?_eq_some (EffectAlgebra.oadd_odiff h))

/-- Every effect algebra morphism is monotone. -/
theorem mono (f : EffectHom E F) : Monotone f :=
  Order.EffectAlgebraHom.monotone f

variable (E) in
/-- Identity morphism on an effect algebra `E`, unified with `Order.EffectAlgebraHom.id`. -/
@[expose] def id : EffectHom E E :=
  Order.EffectAlgebraHom.id

variable (E) in
/-- Definitional unfolding of `EffectHom.id`. -/
theorem id_def : EffectHom.id E = Order.EffectAlgebraHom.id :=
  rfl

@[simp, grind =]
theorem coe_id : ⇑(EffectHom.id E) = _root_.id :=
  funext Order.EffectAlgebraHom.id_apply

@[simp, grind =]
theorem id_apply (a : E) : EffectHom.id E a = a :=
  Order.EffectAlgebraHom.id_apply a

/-- Composition of effect algebra morphisms, unified with `Order.EffectAlgebraHom.comp`. -/
@[expose] def comp (g : EffectHom F G) (f : EffectHom E F) : EffectHom E G :=
  Order.EffectAlgebraHom.comp g f

/-- Definitional unfolding of `EffectHom.comp`. -/
theorem comp_def (g : EffectHom F G) (f : EffectHom E F) :
    g.comp f = Order.EffectAlgebraHom.comp g f :=
  rfl

@[simp, grind =]
theorem coe_comp (g : EffectHom F G) (f : EffectHom E F) : ⇑(g.comp f) = g ∘ f :=
  funext (Order.EffectAlgebraHom.comp_apply g f)

@[simp, grind =]
theorem comp_apply (g : EffectHom F G) (f : EffectHom E F) (a : E) : g.comp f a = g (f a) :=
  Order.EffectAlgebraHom.comp_apply g f a

@[simp, grind =]
theorem comp_id (f : EffectHom E F) : f.comp (EffectHom.id E) = f :=
  Order.EffectAlgebraHom.comp_id f

@[simp, grind =]
theorem id_comp (f : EffectHom E F) : (EffectHom.id F).comp f = f :=
  Order.EffectAlgebraHom.id_comp f

/-- Associativity of composition of effect algebra morphisms. -/
theorem comp_assoc (h : EffectHom G H) (g : EffectHom F G) (f : EffectHom E F) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Order.EffectAlgebraHom.comp_assoc h g f

end EffectHom

end Morphisms

/-! ### 8. Canonical Models: `Bool`, Ordered-Ring Unit Intervals `Set.Icc (0 : R) 1`, and `E × F` -/

namespace EffectAlgebra

section BoolModel

/-- Canonical two-element Boolean effect algebra structure on `Bool`, unified definitionally with
`Order.instEffectAlgebraBool`. -/
@[instance_reducible]
instance instEffectAlgebraBool : EffectAlgebra Bool :=
  Order.instEffectAlgebraBool

@[simp, grind =]
theorem ocompl_bool (a : Bool) : ocompl a = !a :=
  rfl

@[simp, grind =]
theorem orth_bool_iff {a b : Bool} : Orth a b ↔ (a && b) = false := by
  rw [orth_def]
  cases a <;> cases b <;> decide

@[simp, grind =]
theorem osum_bool (a b : Bool) : osum a b = (a ^^ b) := by
  rw [osum_def]
  cases a <;> cases b <;> rfl

/-- Every element of the two-element Boolean effect algebra `Bool` is sharp. -/
@[simp]
theorem isSharp_bool (a : Bool) : IsSharp a := by
  cases a
  · exact isSharp_zero
  · exact isSharp_one

end BoolModel

section UnitIntervalModel

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma icc_dite_pos {a b : Set.Icc (0 : R) 1} {hdec : Decidable ((a : R) + b ≤ 1)}
    (h : (a : R) + b ≤ 1) :
    @dite (Option (Set.Icc (0 : R) 1)) ((a : R) + b ≤ 1) hdec
      (fun hp ↦ some ⟨(a : R) + b, ⟨add_nonneg a.property.1 b.property.1, hp⟩⟩) (fun _ ↦ none) =
      some ⟨(a : R) + b, ⟨add_nonneg a.property.1 b.property.1, h⟩⟩ := by
  cases hdec with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private lemma icc_dite_neg {a b : Set.Icc (0 : R) 1} {hdec : Decidable ((a : R) + b ≤ 1)}
    (h : ¬ ((a : R) + b ≤ 1)) :
    @dite (Option (Set.Icc (0 : R) 1)) ((a : R) + b ≤ 1) hdec
      (fun hp ↦ some ⟨(a : R) + b, ⟨add_nonneg a.property.1 b.property.1, hp⟩⟩) (fun _ ↦ none) =
          none := by
  cases hdec with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

/-- Standard Foulis–Bennett interval effect algebra structure on `Set.Icc (0 : R) 1` over any
linearly ordered unital ring `R` (specializing simultaneously to `Set.Icc (0 : ℤ) 1`,
`Set.Icc (0 : ℚ) 1`, and `unitInterval = Set.Icc (0 : ℝ) 1`), constructed via
`Order.EffectAlgebra.ofAxioms` reusing Mathlib's `Zero` and `One` instances without diamonds. -/
@[instance_reducible]
noncomputable instance instEffectAlgebraIcc : EffectAlgebra (Set.Icc (0 : R) 1) :=
  Order.EffectAlgebra.ofAxioms
    (fun a b ↦
      @dite (Option (Set.Icc (0 : R) 1)) ((a : R) + b ≤ 1) (Classical.propDecidable _)
        (fun h ↦ some ⟨(a : R) + b, ⟨add_nonneg a.property.1 b.property.1, h⟩⟩)
        (fun _ ↦ none))
    (fun a ↦ ⟨1 - a, Set.Icc.one_sub_mem a.property⟩)
    (fun a b ↦ by
      by_cases h : (a : R) + b ≤ 1
      · have h' : (b : R) + a ≤ 1 := by rwa [add_comm]
        rw [icc_dite_pos h, icc_dite_pos h']
        congr 1; ext; exact add_comm _ _
      · have h' : ¬ ((b : R) + a ≤ 1) := by rwa [add_comm]
        rw [icc_dite_neg h, icc_dite_neg h'])
    (fun a b c ↦ by
      by_cases hab : (a : R) + b ≤ 1
      · rw [icc_dite_pos hab, Option.bind_some]
        by_cases habc : ((a : R) + b) + c ≤ 1
        · have hbc : (b : R) + c ≤ 1 :=
            (le_add_of_nonneg_left a.property.1).trans (by rwa [← add_assoc])
          have habc' : (a : R) + (b + c) ≤ 1 := by rwa [← add_assoc]
          rw [icc_dite_pos habc, icc_dite_pos hbc, Option.bind_some, icc_dite_pos habc']
          congr 1; ext; exact add_assoc _ _ _
        · rw [icc_dite_neg habc]
          by_cases hbc : (b : R) + c ≤ 1
          · have habc' : ¬ ((a : R) + (b + c) ≤ 1) := by rwa [← add_assoc]
            rw [icc_dite_pos hbc, Option.bind_some, icc_dite_neg habc']
          · rw [icc_dite_neg hbc, Option.bind_none]
      · rw [icc_dite_neg hab, Option.bind_none]
        by_cases hbc : (b : R) + c ≤ 1
        · have habc' : ¬ ((a : R) + (b + c) ≤ 1) := by
            intro h
            apply hab
            exact (le_add_of_nonneg_right c.property.1).trans (by rwa [add_assoc])
          rw [icc_dite_pos hbc, Option.bind_some, icc_dite_neg habc']
        · rw [icc_dite_neg hbc, Option.bind_none])
    (fun a b ↦ by
      constructor
      · intro h
        by_cases hab : (a : R) + b ≤ 1
        · rw [icc_dite_pos hab] at h
          have hv : (a : R) + b = 1 := congrArg Subtype.val (Option.some.inj h)
          ext; exact eq_sub_of_add_eq' hv
        · rw [icc_dite_neg hab] at h; cases h
      · rintro rfl
        have h : (a : R) + (1 - a) ≤ 1 := by rw [add_sub_cancel]
        rw [icc_dite_pos h]
        congr 1; ext; exact add_sub_cancel (a : R) 1)
    (fun a ↦ by
      constructor
      · intro h
        by_cases ha : (a : R) + (1 : Set.Icc (0 : R) 1) ≤ 1
        · ext
          have ha1 : (a : R) + 1 ≤ 1 := by simpa only [Set.Icc.coe_one] using ha
          have ha0 : (a : R) ≤ 0 := add_le_iff_nonpos_left.mp ha1
          exact le_antisymm ha0 a.property.1
        · rw [icc_dite_neg ha] at h; cases h
      · rintro rfl
        have h0 : ((0 : Set.Icc (0 : R) 1) : R) + (1 : Set.Icc (0 : R) 1) ≤ 1 := by
          simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_add, le_refl]
        rw [icc_dite_pos h0]
        rfl)

/-- The unit-interval effect algebra `Set.Icc (0 : R) 1` is nontrivial (`0 ≠ 1`). -/
theorem nontrivial_icc : Nontrivial (Set.Icc (0 : R) 1) :=
  ⟨⟨0, 1, fun h ↦ _root_.zero_ne_one (α := R) (congrArg Subtype.val h)⟩⟩

@[simp, grind =]
theorem coe_ocompl_icc (a : Set.Icc (0 : R) 1) :
    ((ocompl a : Set.Icc (0 : R) 1) : R) = 1 - a :=
  rfl

/-- When `(a : R) + b ≤ 1`, `oadd a b` in `Set.Icc (0 : R) 1` equals `some ⟨a + b, _⟩`. -/
theorem oadd_icc_of_add_le_one {a b : Set.Icc (0 : R) 1} (h : (a : R) + b ≤ 1) :
    oadd a b = some ⟨(a : R) + b, ⟨add_nonneg a.property.1 b.property.1, h⟩⟩ :=
  icc_dite_pos h

/-- When `1 < (a : R) + b`, `oadd a b` in `Set.Icc (0 : R) 1` equals `none`. -/
theorem oadd_icc_of_one_lt_add {a b : Set.Icc (0 : R) 1} (h : 1 < (a : R) + b) :
    oadd a b = none :=
  icc_dite_neg (not_le.mpr h)

/-- Compatibility between the effect-algebra partial order and the subtype order on
`Set.Icc (0 : R) 1`. -/
theorem icc_le_iff {a b : Set.Icc (0 : R) 1} :
    @LE.le (Set.Icc (0 : R) 1) Order.GeneralizedEffectAlgebra.instPartialOrder.toLE a b ↔
      a ≤ b := by
  constructor
  · rintro ⟨c, hc⟩
    change oadd a c = some b at hc
    by_cases hac : (a : R) + c ≤ 1
    · rw [oadd_icc_of_add_le_one hac] at hc
      have hv : (a : R) + c = b := congrArg Subtype.val (Option.some.inj hc)
      change (a : R) ≤ b
      rw [← hv]
      exact le_add_of_nonneg_right c.property.1
    · rw [oadd_icc_of_one_lt_add (not_le.mp hac)] at hc
      cases hc
  · intro hab
    have hle : (a : R) ≤ b := hab
    refine ⟨⟨(b : R) -
        a, ⟨sub_nonneg.mpr hle, (sub_le_self (b : R) a.property.1).trans b.property.2⟩⟩, ?_⟩
    have hsum : (a : R) + ((b : R) - a) ≤ 1 := by rw [add_sub_cancel]; exact b.property.2
    change oadd a ⟨(b : R) - a, _⟩ = some b
    rw [oadd_icc_of_add_le_one hsum]
    congr 1; ext; exact add_sub_cancel (a : R) b

@[simp, grind =]
theorem orth_icc_iff {a b : Set.Icc (0 : R) 1} :
    Orth a b ↔ (a : R) + b ≤ 1 := by
  constructor
  · intro h
    by_contra hlt
    rw [orth_def, oadd_icc_of_one_lt_add (not_le.mp hlt)] at h
    cases h
  · intro h
    rw [orth_def, oadd_icc_of_add_le_one h]
    rfl

@[simp, grind =]
theorem coe_osum_icc_of_add_le_one {a b : Set.Icc (0 : R) 1} (h : (a : R) + b ≤ 1) :
    ((osum a b : Set.Icc (0 : R) 1) : R) = a + b := by
  rw [osum_of_oadd_eq_some (oadd_icc_of_add_le_one h)]

/-- When `Orth a b` holds in `Set.Icc (0 : R) 1`, `(osum a b : R) = a + b`. -/
theorem coe_osum_icc_of_orth {a b : Set.Icc (0 : R) 1} (h : Orth a b) :
    ((osum a b : Set.Icc (0 : R) 1) : R) = a + b :=
  coe_osum_icc_of_add_le_one (orth_icc_iff.mp h)

@[simp, grind =]
theorem coe_odiff_icc {a b : Set.Icc (0 : R) 1} (h : a ≤ b) :
    ((odiff b a : Set.Icc (0 : R) 1) : R) = b - a := by
  have hab : (a : R) + (1 - b) ≤ 1 :=
    (add_le_add_left (show (a : R) ≤ b from h) _).trans_eq (add_sub_cancel _ _)
  rw [odiff_def, coe_ocompl_icc, coe_osum_icc_of_add_le_one (by simpa using hab),
    coe_ocompl_icc, add_comm (a : R) (1 - b), ← sub_sub, sub_sub_cancel]

/-- In the interval effect algebra `Set.Icc (0 : R) 1` over any linearly ordered unital ring `R`,
an element is sharp if and only if it equals `0` or `1`. -/
theorem isSharp_icc_iff {x : Set.Icc (0 : R) 1} : IsSharp x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hs
    rcases le_total x (ocompl x) with h | h
    · exact Or.inl (hs (icc_le_iff.mpr le_rfl) (icc_le_iff.mpr h))
    · exact Or.inr (ocompl_eq_zero_iff.mp (hs (icc_le_iff.mpr h) (icc_le_iff.mpr le_rfl)))
  · rintro (rfl | rfl)
    · exact isSharp_zero
    · exact isSharp_one

end UnitIntervalModel

section ProdModel

variable {E F : Type*} [EffectAlgebra E] [EffectAlgebra F]

/-- Direct product `E × F` of two effect algebras, unified definitionally with
`Order.instEffectAlgebraProd`. -/
@[instance_reducible]
instance instEffectAlgebraProd : EffectAlgebra (E × F) :=
  Order.instEffectAlgebraProd

@[simp, grind =]
theorem ocompl_prod (a : E × F) : ocompl a = (ocompl a.1, ocompl a.2) :=
  rfl

@[simp, grind =]
theorem orth_prod_iff {a b : E × F} : Orth a b ↔ Orth a.1 b.1 ∧ Orth a.2 b.2 :=
  Order.GeneralizedEffectAlgebra.prod_ortho_iff

@[simp, grind =]
theorem oadd_prod_eq_some_iff {a b c : E × F} :
    oadd a b = some c ↔ oadd a.1 b.1 = some c.1 ∧ oadd a.2 b.2 = some c.2 :=
  Order.GeneralizedEffectAlgebra.prod_oadd?_eq_some_iff

/-- On orthogonal pairs in `E × F`, `osum` computes componentwise. -/
theorem osum_prod_of_orth {a b : E × F} (h : Orth a b) :
    osum a b = (osum a.1 b.1, osum a.2 b.2) :=
  Order.GeneralizedEffectAlgebra.prod_oadd h

@[simp, grind =]
theorem isSharp_prod_iff {a : E × F} : IsSharp a ↔ IsSharp a.1 ∧ IsSharp a.2 := by
  constructor
  · intro hs
    refine ⟨fun x hx₁ hx₁' ↦ ?_, fun y hy₂ hy₂' ↦ ?_⟩
    · have h0 := hs (x := (x, 0))
        (Order.GeneralizedEffectAlgebra.prod_le_iff.mpr ⟨hx₁, zero_le a.2⟩)
        (Order.GeneralizedEffectAlgebra.prod_le_iff.mpr ⟨hx₁', zero_le (ocompl a.2)⟩)
      exact congrArg Prod.fst h0
    · have h0 := hs (x := (0, y))
        (Order.GeneralizedEffectAlgebra.prod_le_iff.mpr ⟨zero_le a.1, hy₂⟩)
        (Order.GeneralizedEffectAlgebra.prod_le_iff.mpr ⟨zero_le (ocompl a.1), hy₂'⟩)
      exact congrArg Prod.snd h0
  · rintro ⟨hs₁, hs₂⟩ ⟨x₁, x₂⟩ hx hx'
    obtain ⟨hx₁, hx₂⟩ := Order.GeneralizedEffectAlgebra.prod_le_iff.mp hx
    obtain ⟨hx₁', hx₂'⟩ := Order.GeneralizedEffectAlgebra.prod_le_iff.mp hx'
    exact Prod.ext (hs₁ hx₁ hx₁') (hs₂ hx₂ hx₂')

end ProdModel

section Benchmarks

/-- Every element of `Set.Icc (0 : ℤ) 1` is either `0` or `1`. -/
theorem eq_zero_or_eq_one_icc_int (x : Set.Icc (0 : ℤ) 1) : x = 0 ∨ x = 1 := by
  have hx0 : 0 ≤ (x : ℤ) := x.property.1
  have hx1 : (x : ℤ) ≤ 1 := x.property.2
  rcases (by omega : (x : ℤ) = 0 ∨ (x : ℤ) = 1) with h0 | h1
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext h1)

/-- Positive sharp benchmark: in the discrete interval effect algebra `Set.Icc (0 : ℤ) 1`, every
element is sharp. -/
theorem isSharp_icc_int (x : Set.Icc (0 : ℤ) 1) : IsSharp x :=
  isSharp_icc_iff.mpr (eq_zero_or_eq_one_icc_int x)

/-- `0` is sharp in `Set.Icc (0 : ℚ) 1`. -/
theorem isSharp_zero_icc_rat : IsSharp (0 : Set.Icc (0 : ℚ) 1) :=
  isSharp_zero

/-- `1` is sharp in `Set.Icc (0 : ℚ) 1`. -/
theorem isSharp_one_icc_rat : IsSharp (1 : Set.Icc (0 : ℚ) 1) :=
  isSharp_one

/-- Negative unsharp benchmark: the midpoint `1 / 2` in the rational interval effect algebra
`Set.Icc (0 : ℚ) 1` is not sharp (`1 / 2 ⊥ 1 / 2` while `1 / 2 ≠ 0`). -/
theorem not_isSharp_half_icc_rat :
    ¬ IsSharp (⟨1 / 2, ⟨div_nonneg zero_le_one zero_le_two,
      div_le_one_of_le₀ one_le_two zero_le_two⟩⟩ : Set.Icc (0 : ℚ) 1) := by
  intro hs
  let half : Set.Icc (0 : ℚ) 1 :=
    ⟨1 / 2, ⟨div_nonneg zero_le_one zero_le_two, div_le_one_of_le₀ one_le_two zero_le_two⟩⟩
  have horth : Orth half half := by
    rw [orth_icc_iff]
    change (1 / 2 : ℚ) + 1 / 2 ≤ 1
    rw [add_halves]
  have hzero : half = 0 := eq_zero_of_isSharp_of_orth_self hs horth
  have hval : (half : ℚ) = 0 := congrArg Subtype.val hzero
  have hpos : (0 : ℚ) < 1 / 2 := div_pos zero_lt_one zero_lt_two
  exact ne_of_gt hpos hval

end Benchmarks

end EffectAlgebra

end QuantumLogic
