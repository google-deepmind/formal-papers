module

public import PaperLib.Algebra.EffectAlgebra.Defs

import Mathlib.Tactic.NormNum

/-!
# Gudder–Greechie Sequential Effect Algebras

This module develops **sequential effect algebras** introduced by Gudder and Greechie
(*Rep. Math. Phys.* 49 (2002), 87–111) to model sequential quantum measurement composition via
a total sequential product `sprod : E → E → E` satisfying `(SEA1)`–`(SEA5)`.

We establish the calculus of sequential products and sequential independence (`SeqIndep`), prove
the Gudder–Greechie equivalence between Gudder's order-theoretic sharpness (`IsSharp a`,
`a ∧ a' = 0`) and algebraic idempotence (`sq a = a`), characterize orthogonality and order relative
to sharp elements, construct bundled `SequentialHom` morphisms, prove the commutative-associative
simplification criterion `(SEA1) + (SEA2) ⇒ (SEA3)–(SEA5)`, and equip `Bool` and unit intervals
`Set.Icc (0 : R) 1` over arbitrary linearly ordered unital rings with their canonical sequential
effect algebra structures.

## Main declarations

- `QuantumLogic.SequentialEffectAlgebra`: typeclass extending `QuantumLogic.EffectAlgebra` with
  `sprod` and `(SEA1)`–`(SEA5)`.
- `QuantumLogic.SequentialEffectAlgebra.SeqIndep`,
  `QuantumLogic.SequentialEffectAlgebra.sq`,
  `QuantumLogic.SequentialEffectAlgebra.IsCommutative`,
  `QuantumLogic.SequentialEffectAlgebra.ofOrth`,
  `QuantumLogic.SequentialEffectAlgebra.ofCommAssoc`: sequential independence (`a ∘ b = b ∘ a`),
  squares, commutativity predicate, and smart constructors.
- `QuantumLogic.SequentialEffectAlgebra.sprod_zero`,
  `QuantumLogic.SequentialEffectAlgebra.zero_sprod`,
  `QuantumLogic.SequentialEffectAlgebra.sprod_one`,
  `QuantumLogic.SequentialEffectAlgebra.osum_sprod_ocompl`,
  `QuantumLogic.SequentialEffectAlgebra.sprod_le_left`,
  `QuantumLogic.SequentialEffectAlgebra.sprod_le_sprod_right`,
  `QuantumLogic.SequentialEffectAlgebra.odiff_sprod_right`,
  `QuantumLogic.SequentialEffectAlgebra.orth_sprod_right`,
  `QuantumLogic.SequentialEffectAlgebra.seqIndep_right_of_oadd`,
  `QuantumLogic.SequentialEffectAlgebra.seqIndep_odiff_of_le`: basic sequential product and
  independence laws.
- `QuantumLogic.SequentialEffectAlgebra.orth_of_sprod_eq_zero`,
  `QuantumLogic.SequentialEffectAlgebra.isSharp_iff_sq_eq_self`,
  `QuantumLogic.SequentialEffectAlgebra.isSharp_iff_sprod_ocompl_eq_zero`,
  `QuantumLogic.SequentialEffectAlgebra.orth_iff_sprod_eq_zero_of_isSharp`,
  `QuantumLogic.SequentialEffectAlgebra.le_iff_sprod_eq_of_isSharp_left`: equational sharpness
  and sharp orthogonality/order criteria.
- `QuantumLogic.SequentialHom`, `QuantumLogic.SequentialHom.id`,
  `QuantumLogic.SequentialHom.comp`: bundled morphisms of sequential effect algebras.
- `QuantumLogic.SequentialEffectAlgebra.instSequentialEffectAlgebraBool`,
  `QuantumLogic.SequentialEffectAlgebra.instSequentialEffectAlgebraIcc`,
  `QuantumLogic.SequentialEffectAlgebra.instSequentialEffectAlgebraProd`,
  `QuantumLogic.SequentialEffectAlgebra.isCommutative_icc`,
  `QuantumLogic.SequentialEffectAlgebra.isCommutative_prod_iff`,
  `QuantumLogic.SequentialEffectAlgebra.sq_icc_int`,
  `QuantumLogic.SequentialEffectAlgebra.not_isSharp_half_icc_rat_via_sq`: canonical Boolean,
  ordered-ring unit-interval, and direct-product sequential effect algebras with sharp/unsharp
  witnesses.

## References

* Shen Jun, Wu Junde, *The average value inequality in sequential effect algebras*,
  arXiv:0903.5115 (2009) (source licensed under CC BY 3.0).
-/

public section

universe u v w

namespace QuantumLogic

/-- A *sequential effect algebra* (Gudder–Greechie 2002) is an effect algebra `E` equipped with
a total binary sequential product `sprod : E → E → E` satisfying right orthoadditivity `(SEA1)`,
left unit law `(SEA2)`, zero-product symmetry `(SEA3)`, local associativity and complement closure
of sequential independence `(SEA4)`, and closure of sequential independence under products and
orthogonal sums `(SEA5)`. -/
class SequentialEffectAlgebra (E : Type u) extends EffectAlgebra E where
  /-- The sequential product `a ∘ b`. -/
  sprod : E → E → E
  /-- `(SEA1)` Right orthoadditivity: if `b ⊕ c = some d`, then
  `(a ∘ b) ⊕ (a ∘ c) = some (a ∘ d)`. -/
  oadd_sprod {a b c d : E} :
    EffectAlgebra.oadd b c = some d →
      EffectAlgebra.oadd (sprod a b) (sprod a c) = some (sprod a d)
  /-- `(SEA2)` Left unit law: `1 ∘ a = a`. -/
  one_sprod (a : E) : sprod 1 a = a
  /-- `(SEA3)` Zero-product symmetry: if `a ∘ b = 0`, then `b ∘ a = 0`. -/
  sprod_comm_of_eq_zero {a b : E} : sprod a b = 0 → sprod b a = 0
  /-- `(SEA4)` Complement closure: if `a ∘ b = b ∘ a`, then `a ∘ b' = b' ∘ a`. -/
  seqIndep_ocompl {a b : E} :
    sprod a b = sprod b a → sprod a (EffectAlgebra.ocompl b) = sprod (EffectAlgebra.ocompl b) a
  /-- `(SEA4)` Local associativity: if `a ∘ b = b ∘ a`, then `a ∘ (b ∘ c) = (a ∘ b) ∘ c`. -/
  sprod_assoc_of_seqIndep {a b : E} (c : E) :
    sprod a b = sprod b a → sprod a (sprod b c) = sprod (sprod a b) c
  /-- `(SEA5)` Product closure of independence: if `c ∘ a = a ∘ c` and `c ∘ b = b ∘ c`, then
  `c ∘ (a ∘ b) = (a ∘ b) ∘ c`. -/
  seqIndep_sprod {a b c : E} :
    sprod c a = sprod a c → sprod c b = sprod b c →
      sprod c (sprod a b) = sprod (sprod a b) c
  /-- `(SEA5)` Orthosum closure of independence: if `Orth a b`, `c ∘ a = a ∘ c`, and
  `c ∘ b = b ∘ c`, then `c ∘ (a ⊕ b) = (a ⊕ b) ∘ c`. -/
  seqIndep_osum {a b c : E} :
    EffectAlgebra.Orth a b → sprod c a = sprod a c → sprod c b = sprod b c →
      sprod c (EffectAlgebra.osum a b) = sprod (EffectAlgebra.osum a b) c

namespace SequentialEffectAlgebra

/-! ### 1. Sequential Independence, Squares, and Smart Constructors -/

section Constructors

/-- Construct a `SequentialEffectAlgebra E` on an existing `EffectAlgebra E` from separate
orthogonality preservation and `osum` additivity laws. -/
@[expose, instance_reducible]
def ofOrth {E : Type u} [EffectAlgebra E]
    (sprod : E → E → E)
    (sprod_orth : ∀ {a b c : E}, EffectAlgebra.Orth b c →
      EffectAlgebra.Orth (sprod a b) (sprod a c))
    (sprod_osum : ∀ {a b c : E}, EffectAlgebra.Orth b c →
      sprod a (EffectAlgebra.osum b c) = EffectAlgebra.osum (sprod a b) (sprod a c))
    (one_sprod : ∀ a : E, sprod 1 a = a)
    (sprod_comm_of_eq_zero : ∀ {a b : E}, sprod a b = 0 → sprod b a = 0)
    (seqIndep_ocompl : ∀ {a b : E},
      sprod a b = sprod b a → sprod a (EffectAlgebra.ocompl b) = sprod (EffectAlgebra.ocompl b) a)
    (sprod_assoc_of_seqIndep : ∀ {a b : E} (c : E),
      sprod a b = sprod b a → sprod a (sprod b c) = sprod (sprod a b) c)
    (seqIndep_sprod : ∀ {a b c : E},
      sprod c a = sprod a c → sprod c b = sprod b c → sprod c (sprod a b) = sprod (sprod a b) c)
    (seqIndep_osum : ∀ {a b c : E},
      EffectAlgebra.Orth a b → sprod c a = sprod a c → sprod c b = sprod b c →
        sprod c (EffectAlgebra.osum a b) = sprod (EffectAlgebra.osum a b) c) :
    SequentialEffectAlgebra E where
  sprod := sprod
  oadd_sprod h := by
    obtain ⟨hbc, rfl⟩ := EffectAlgebra.oadd_eq_some_iff.mp h
    exact EffectAlgebra.oadd_eq_some_iff.mpr ⟨sprod_orth hbc, (sprod_osum hbc).symm⟩
  one_sprod := one_sprod
  sprod_comm_of_eq_zero := sprod_comm_of_eq_zero
  seqIndep_ocompl := seqIndep_ocompl
  sprod_assoc_of_seqIndep := sprod_assoc_of_seqIndep
  seqIndep_sprod := seqIndep_sprod
  seqIndep_osum := seqIndep_osum

/-- Commutative-associative simplification: any commutative, associative binary operation on an
`EffectAlgebra` satisfying `(SEA1)` and `(SEA2)` automatically satisfies `(SEA3)`–`(SEA5)` and hence
defines a `SequentialEffectAlgebra`. -/
@[expose, instance_reducible]
def ofCommAssoc {E : Type u} [EffectAlgebra E]
    (sprod : E → E → E)
    (oadd_sprod : ∀ {a b c d : E},
      EffectAlgebra.oadd b c = some d →
        EffectAlgebra.oadd (sprod a b) (sprod a c) = some (sprod a d))
    (one_sprod : ∀ a : E, sprod 1 a = a)
    (sprod_comm : ∀ a b : E, sprod a b = sprod b a)
    (sprod_assoc : ∀ a b c : E, sprod (sprod a b) c = sprod a (sprod b c)) :
    SequentialEffectAlgebra E where
  sprod := sprod
  oadd_sprod := oadd_sprod
  one_sprod := one_sprod
  sprod_comm_of_eq_zero {a b} h := by rw [sprod_comm]; exact h
  seqIndep_ocompl {a b} _ := sprod_comm a (EffectAlgebra.ocompl b)
  sprod_assoc_of_seqIndep {a b} c _ := (sprod_assoc a b c).symm
  seqIndep_sprod {a b c} _ _ := sprod_comm c (sprod a b)
  seqIndep_osum {a b c} _ _ _ := sprod_comm c (EffectAlgebra.osum a b)

end Constructors

section CoreAPI

variable {E : Type u} [SequentialEffectAlgebra E]

/-- Sequential independence `a ∣ b` in a sequential effect algebra: `sprod a b = sprod b a`. -/
@[expose] def SeqIndep (a b : E) : Prop :=
  sprod a b = sprod b a

/-- Definitional unfolding of `SequentialEffectAlgebra.SeqIndep`. -/
theorem seqIndep_def (a b : E) : SeqIndep a b ↔ sprod a b = sprod b a :=
  Iff.rfl

/-- Characterization of sequential independence as commutativity under `sprod`. -/
theorem seqIndep_iff {a b : E} : SeqIndep a b ↔ sprod a b = sprod b a :=
  Iff.rfl

/-- Sequential square `a ^ 2 := sprod a a`. -/
@[expose] def sq (a : E) : E :=
  sprod a a

/-- Definitional unfolding of `SequentialEffectAlgebra.sq`. -/
theorem sq_def (a : E) : sq a = sprod a a :=
  rfl

variable (E) in
/-- A sequential effect algebra is *commutative* if every pair of elements is sequentially
independent (`∀ a b : E, sprod a b = sprod b a`). -/
@[expose] def IsCommutative : Prop :=
  ∀ a b : E, sprod a b = sprod b a

variable (E) in
/-- Definitional unfolding of `SequentialEffectAlgebra.IsCommutative`. -/
theorem isCommutative_def : IsCommutative E ↔ ∀ a b : E, sprod a b = sprod b a :=
  Iff.rfl

/-- Commutativity of `sprod` in a commutative sequential effect algebra. -/
theorem sprod_comm_of_isCommutative (hc : IsCommutative E) (a b : E) :
    sprod a b = sprod b a :=
  hc a b

/-- Every element in a commutative sequential effect algebra is sequentially independent of
every other element. -/
theorem seqIndep_of_isCommutative (hc : IsCommutative E) (a b : E) : SeqIndep a b :=
  hc a b

@[refl]
theorem seqIndep_refl (a : E) : SeqIndep a a :=
  rfl

theorem seqIndep_symm {a b : E} (h : SeqIndep a b) : SeqIndep b a :=
  h.symm

theorem seqIndep_comm {a b : E} : SeqIndep a b ↔ SeqIndep b a :=
  ⟨seqIndep_symm, seqIndep_symm⟩

/-- `(SEA1)` Right orthoadditivity on `Orth`: if `Orth b c`, then `Orth (a ∘ b) (a ∘ c)`. -/
theorem orth_sprod_of_orth (a : E) {b c : E} (h : EffectAlgebra.Orth b c) :
    EffectAlgebra.Orth (sprod a b) (sprod a c) :=
  EffectAlgebra.orth_iff_exists.mpr
    ⟨sprod a (EffectAlgebra.osum b c), oadd_sprod (EffectAlgebra.oadd_eq_some_osum h)⟩

/-- `(SEA1)` Right orthoadditivity on `osum`: if `Orth b c`, then
`a ∘ (b ⊕ c) = (a ∘ b) ⊕ (a ∘ c)`. -/
theorem sprod_osum (a : E) {b c : E} (h : EffectAlgebra.Orth b c) :
    sprod a (EffectAlgebra.osum b c) = EffectAlgebra.osum (sprod a b) (sprod a c) :=
  (EffectAlgebra.osum_of_oadd_eq_some (oadd_sprod (EffectAlgebra.oadd_eq_some_osum h))).symm

@[simp, grind =]
theorem one_sprod_eq (a : E) : sprod (1 : E) a = a :=
  SequentialEffectAlgebra.one_sprod a

/-! ### 2. Basic Sequential Product and Independence Calculus -/

/-- Right zero absorption: `a ∘ 0 = 0`. -/
@[simp, grind =]
theorem sprod_zero (a : E) : sprod a 0 = 0 := by
  have h := sprod_osum a (EffectAlgebra.orth_zero_right (0 : E))
  rw [EffectAlgebra.osum_zero] at h
  have h' : EffectAlgebra.osum (sprod a 0) (sprod a 0) = EffectAlgebra.osum (sprod a 0) 0 := by
    rw [EffectAlgebra.osum_zero, ← h]
  exact EffectAlgebra.osum_left_cancel
    (orth_sprod_of_orth a (EffectAlgebra.orth_zero_right 0))
    (EffectAlgebra.orth_zero_right (sprod a 0)) h'

/-- Left zero absorption: `0 ∘ a = 0`. -/
@[simp, grind =]
theorem zero_sprod (a : E) : sprod 0 a = 0 :=
  sprod_comm_of_eq_zero (sprod_zero a)

@[simp]
theorem sq_zero : sq (0 : E) = 0 :=
  sprod_zero 0

/-- Every element is sequentially independent of `0`. -/
@[simp]
theorem seqIndep_zero_right (a : E) : SeqIndep a 0 := by
  rw [seqIndep_iff, sprod_zero, zero_sprod]

/-- `0` is sequentially independent of every element. -/
@[simp]
theorem seqIndep_zero_left (a : E) : SeqIndep 0 a :=
  seqIndep_symm (seqIndep_zero_right a)

/-- `(SEA4)` Closure of sequential independence under right orthosupplementation. -/
theorem seqIndep_ocompl_right {a b : E} (h : SeqIndep a b) :
    SeqIndep a (EffectAlgebra.ocompl b) :=
  SequentialEffectAlgebra.seqIndep_ocompl h

/-- Closure of sequential independence under left orthosupplementation. -/
theorem seqIndep_ocompl_left {a b : E} (h : SeqIndep a b) :
    SeqIndep (EffectAlgebra.ocompl a) b :=
  seqIndep_symm (seqIndep_ocompl_right (seqIndep_symm h))

/-- Symmetry form of `(SEA4)` orthosupplement closure: `a ∣ b ↔ a ∣ b'`. -/
@[simp]
theorem seqIndep_ocompl_right_iff {a b : E} :
    SeqIndep a (EffectAlgebra.ocompl b) ↔ SeqIndep a b :=
  ⟨fun h ↦ by simpa only [EffectAlgebra.ocompl_ocompl] using seqIndep_ocompl_right h,
    seqIndep_ocompl_right⟩

/-- Symmetry form of `(SEA4)` left orthosupplement closure: `a' ∣ b ↔ a ∣ b`. -/
@[simp]
theorem seqIndep_ocompl_left_iff {a b : E} :
    SeqIndep (EffectAlgebra.ocompl a) b ↔ SeqIndep a b := by
  rw [seqIndep_comm, seqIndep_ocompl_right_iff, seqIndep_comm]

/-- Every element is sequentially independent of its own orthosupplement. -/
theorem seqIndep_ocompl_self (a : E) : SeqIndep a (EffectAlgebra.ocompl a) :=
  seqIndep_ocompl_right (seqIndep_refl a)

/-- `a ∘ a' = a' ∘ a` in any sequential effect algebra. -/
theorem sprod_ocompl_comm (a : E) :
    sprod a (EffectAlgebra.ocompl a) = sprod (EffectAlgebra.ocompl a) a :=
  seqIndep_ocompl_self a

/-- Right unit law: `a ∘ 1 = a`. -/
@[simp, grind =]
theorem sprod_one (a : E) : sprod a 1 = a := by
  have h1 : SeqIndep a 1 := by
    rw [← EffectAlgebra.ocompl_zero]
    exact seqIndep_ocompl_right (seqIndep_zero_right a)
  rw [h1, one_sprod_eq]

@[simp]
theorem sq_one : sq (1 : E) = 1 :=
  sprod_one 1

/-- Every element is sequentially independent of `1`. -/
@[simp]
theorem seqIndep_one_right (a : E) : SeqIndep a 1 := by
  rw [seqIndep_iff, sprod_one, one_sprod_eq]

/-- `1` is sequentially independent of every element. -/
@[simp]
theorem seqIndep_one_left (a : E) : SeqIndep 1 a :=
  seqIndep_symm (seqIndep_one_right a)

/-- `(SEA4)` Local associativity when `a` and `b` are sequentially independent. -/
theorem sprod_assoc {a b : E} (c : E) (h : SeqIndep a b) :
    sprod a (sprod b c) = sprod (sprod a b) c :=
  sprod_assoc_of_seqIndep c h

/-- Left commutation under sequential independence: if `a ∣ b`, then
`a ∘ (b ∘ c) = b ∘ (a ∘ c)`. -/
theorem sprod_left_comm {a b : E} (c : E) (h : SeqIndep a b) :
    sprod a (sprod b c) = sprod b (sprod a c) := by
  rw [sprod_assoc c h, h, ← sprod_assoc c (seqIndep_symm h)]

/-- `(SEA5)` Closure of sequential independence under sequential product. -/
theorem seqIndep_sprod_right {a b c : E} (ha : SeqIndep c a) (hb : SeqIndep c b) :
    SeqIndep c (sprod a b) :=
  SequentialEffectAlgebra.seqIndep_sprod ha hb

/-- `(SEA5)` Closure of sequential independence under orthogonal sum. -/
theorem seqIndep_osum_right {a b c : E} (hab : EffectAlgebra.Orth a b)
    (ha : SeqIndep c a) (hb : SeqIndep c b) :
    SeqIndep c (EffectAlgebra.osum a b) :=
  SequentialEffectAlgebra.seqIndep_osum hab ha hb

/-- Complement product orthogonality: `(a ∘ b) ⊥ (a ∘ b')`. -/
@[simp]
theorem orth_sprod_sprod_ocompl (a b : E) :
    EffectAlgebra.Orth (sprod a b) (sprod a (EffectAlgebra.ocompl b)) :=
  orth_sprod_of_orth a (EffectAlgebra.orth_ocompl_right b)

/-- Complement product decomposition: `(a ∘ b) ⊕ (a ∘ b') = a`. -/
@[simp, grind =]
theorem osum_sprod_ocompl (a b : E) :
    EffectAlgebra.osum (sprod a b) (sprod a (EffectAlgebra.ocompl b)) = a := by
  rw [← sprod_osum a (EffectAlgebra.orth_ocompl_right b), EffectAlgebra.osum_ocompl_self,
    sprod_one]

/-- Left-factor upper bound: `a ∘ b ≤ a`. -/
@[simp]
theorem sprod_le_left (a b : E) : sprod a b ≤ a :=
  (EffectAlgebra.le_osum_left (orth_sprod_sprod_ocompl a b)).trans_eq (osum_sprod_ocompl a b)

/-- A square is always below the base element: `a ^ 2 ≤ a`. -/
@[simp]
theorem sq_le_self (a : E) : sq a ≤ a :=
  sprod_le_left a a

/-- Right monotonicity of `sprod`: if `b ≤ c`, then `a ∘ b ≤ a ∘ c`. -/
theorem sprod_le_sprod_right (a : E) {b c : E} (h : b ≤ c) :
    sprod a b ≤ sprod a c := by
  have hsum : sprod a c = EffectAlgebra.osum (sprod a b) (sprod a (EffectAlgebra.odiff c b)) := by
    conv_lhs => rw [← EffectAlgebra.osum_odiff h]
    exact sprod_osum a (EffectAlgebra.orth_odiff h)
  rw [hsum]
  exact EffectAlgebra.le_osum_left (orth_sprod_of_orth a (EffectAlgebra.orth_odiff h))

/-- Right ortho-difference compatibility: if `b ≤ c`, then
`(a ∘ c) ⊖ (a ∘ b) = a ∘ (c ⊖ b)`. -/
theorem odiff_sprod_right (a : E) {b c : E} (h : b ≤ c) :
    EffectAlgebra.odiff (sprod a c) (sprod a b) = sprod a (EffectAlgebra.odiff c b) := by
  have hoadd := oadd_sprod (a := a) (EffectAlgebra.oadd_odiff h)
  exact (EffectAlgebra.eq_odiff_of_oadd_eq hoadd).symm

/-- If `a ⊥ b`, then `a ∘ b ≤ b'`. -/
theorem sprod_le_ocompl_right {a b : E} (h : EffectAlgebra.Orth a b) :
    sprod a b ≤ EffectAlgebra.ocompl b :=
  le_trans (sprod_le_left a b) (EffectAlgebra.orth_iff_le_ocompl.mp h)

/-- Orthogonality bound: if `a ⊥ b`, then `(a ∘ b) ⊥ b`. -/
theorem orth_sprod_right {a b : E} (h : EffectAlgebra.Orth a b) :
    EffectAlgebra.Orth (sprod a b) b :=
  EffectAlgebra.orth_iff_le_ocompl.mpr (sprod_le_ocompl_right h)

/-- Symmetric bound: if `a ⊥ b`, then `b ∘ a ≤ a'`. -/
theorem sprod_le_ocompl_left {a b : E} (h : EffectAlgebra.Orth a b) :
    sprod b a ≤ EffectAlgebra.ocompl a :=
  sprod_le_ocompl_right (EffectAlgebra.orth_symm h)

/-- Symmetric orthogonality bound: if `a ⊥ b`, then `(b ∘ a) ⊥ a`. -/
theorem orth_sprod_left {a b : E} (h : EffectAlgebra.Orth a b) :
    EffectAlgebra.Orth (sprod b a) a :=
  orth_sprod_right (EffectAlgebra.orth_symm h)

/-- Difference invariance of sequential independence (Gudder–Greechie Lemma 3.1(v)):
if `a ⊕ c = b` with `a ⊥ c` and `a ∣ b`, then `c ∣ b`. -/
theorem seqIndep_right_of_oadd {a b c : E} (hac : EffectAlgebra.oadd a c = some b)
    (hab : SeqIndep a b) : SeqIndep c b := by
  have hc : c = EffectAlgebra.odiff b a := EffectAlgebra.eq_odiff_of_oadd_eq hac
  have hle : a ≤ b := (EffectAlgebra.le_iff_exists_oadd a b).mpr ⟨c, hac⟩
  have ha_le_b' : a ≤ EffectAlgebra.ocompl (EffectAlgebra.ocompl b) := by
    simpa only [EffectAlgebra.ocompl_ocompl] using hle
  have horth : EffectAlgebra.Orth a (EffectAlgebra.ocompl b) :=
    EffectAlgebra.orth_iff_le_ocompl.mpr ha_le_b'
  have hba : SeqIndep b a := seqIndep_symm hab
  have hbb' : SeqIndep b (EffectAlgebra.ocompl b) := seqIndep_ocompl_self b
  have hsum : SeqIndep b (EffectAlgebra.osum a (EffectAlgebra.ocompl b)) :=
    seqIndep_osum_right horth hba hbb'
  have hdiff : SeqIndep b c := by
    rw [hc, EffectAlgebra.odiff_def]
    exact seqIndep_ocompl_right hsum
  exact seqIndep_symm hdiff

/-- `osum` form of Gudder–Greechie Lemma 3.1(v): if `a ⊥ c` and `a ∣ (a ⊕ c)`, then
`c ∣ (a ⊕ c)`. -/
theorem seqIndep_right_of_osum {a c : E} (hac : EffectAlgebra.Orth a c)
    (hab : SeqIndep a (EffectAlgebra.osum a c)) : SeqIndep c (EffectAlgebra.osum a c) :=
  seqIndep_right_of_oadd (EffectAlgebra.oadd_eq_some_osum hac) hab

/-- Under `a ≤ b` and `a ∣ b`, `a` is sequentially independent of `b ⊖ a` (and `b ⊖ a` is
sequentially independent of `b`). -/
theorem seqIndep_odiff_of_le {a b : E} (hle : a ≤ b) (hab : SeqIndep a b) :
    SeqIndep a (EffectAlgebra.odiff b a) := by
  have horth : EffectAlgebra.Orth a (EffectAlgebra.ocompl b) :=
    EffectAlgebra.orth_iff_le_ocompl.mpr (by simpa only [EffectAlgebra.ocompl_ocompl] using hle)
  have hsum : SeqIndep a (EffectAlgebra.osum a (EffectAlgebra.ocompl b)) :=
    seqIndep_osum_right horth (seqIndep_refl a) (seqIndep_ocompl_right hab)
  rw [EffectAlgebra.odiff_def]
  exact seqIndep_ocompl_right hsum

/-! ### 3. Sharpness, Idempotence, Orthogonality, and Order -/

/-- Vanishing symmetry equivalence: `a ∘ b = 0 ↔ b ∘ a = 0`. -/
theorem sprod_eq_zero_symm {a b : E} : sprod a b = 0 ↔ sprod b a = 0 :=
  ⟨sprod_comm_of_eq_zero, sprod_comm_of_eq_zero⟩

/-- If `a ∘ b = 0`, then `b ∘ a' = b` and `a' ∘ b = b`. -/
theorem sprod_ocompl_eq_self_of_sprod_eq_zero {a b : E} (h : sprod a b = 0) :
    sprod b (EffectAlgebra.ocompl a) = b ∧ sprod (EffectAlgebra.ocompl a) b = b := by
  have hba : sprod b a = 0 := sprod_comm_of_eq_zero h
  have hind : SeqIndep b (EffectAlgebra.ocompl a) :=
    seqIndep_ocompl_right (show SeqIndep b a by rw [seqIndep_iff, hba, h])
  have hsum := osum_sprod_ocompl b a
  rw [hba, EffectAlgebra.zero_osum] at hsum
  exact ⟨hsum, hind.symm.trans hsum⟩

/-- Gudder–Greechie Lemma 3.3(i): vanishing sequential product implies orthogonality:
if `a ∘ b = 0`, then `a ⊥ b`. -/
theorem orth_of_sprod_eq_zero {a b : E} (h : sprod a b = 0) : EffectAlgebra.Orth a b := by
  have hba' : sprod (EffectAlgebra.ocompl a) b = b :=
    (sprod_ocompl_eq_self_of_sprod_eq_zero h).2
  have hle : b ≤ EffectAlgebra.ocompl a := by
    rw [← hba']
    exact sprod_le_left (EffectAlgebra.ocompl a) b
  exact EffectAlgebra.orth_iff_le_ocompl_left.mpr hle

/-- Idempotence is equivalent to vanishing of `a ∘ a'`: `a ^ 2 = a ↔ a ∘ a' = 0`. -/
theorem sq_eq_self_iff_sprod_ocompl_eq_zero {a : E} :
    sq a = a ↔ sprod a (EffectAlgebra.ocompl a) = 0 := by
  have hsum : EffectAlgebra.osum (sq a) (sprod a (EffectAlgebra.ocompl a)) = a :=
    osum_sprod_ocompl a a
  have horth : EffectAlgebra.Orth (sq a) (sprod a (EffectAlgebra.ocompl a)) :=
    orth_sprod_sprod_ocompl a a
  constructor
  · intro hsq
    have heq : EffectAlgebra.osum (sq a) (sprod a (EffectAlgebra.ocompl a)) =
        EffectAlgebra.osum (sq a) 0 := by
      rw [EffectAlgebra.osum_zero, hsum, hsq]
    exact EffectAlgebra.osum_left_cancel horth (EffectAlgebra.orth_zero_right (sq a)) heq
  · intro h0
    rw [h0, EffectAlgebra.osum_zero] at hsum
    exact hsum

/-- Sharpness characterization via orthosupplement product: `IsSharp a ↔ a ∘ a' = 0`. -/
theorem isSharp_iff_sprod_ocompl_eq_zero {a : E} :
    EffectAlgebra.IsSharp a ↔ sprod a (EffectAlgebra.ocompl a) = 0 := by
  constructor
  · intro hs
    let w := sprod a (EffectAlgebra.ocompl a)
    have hw_a : w ≤ a := sprod_le_left a (EffectAlgebra.ocompl a)
    have hw_a' : w ≤ EffectAlgebra.ocompl a := by
      dsimp [w]
      rw [sprod_ocompl_comm]
      exact sprod_le_left (EffectAlgebra.ocompl a) a
    exact hs hw_a hw_a'
  · intro h0 w hwa hwa'
    have h0' : sprod (EffectAlgebra.ocompl a) a = 0 := sprod_comm_of_eq_zero h0
    have hwa0 : sprod a w = 0 :=
      EffectAlgebra.le_zero_iff.mp ((sprod_le_sprod_right a hwa').trans_eq h0)
    have hwa'0 : sprod (EffectAlgebra.ocompl a) w = 0 :=
      EffectAlgebra.le_zero_iff.mp
        ((sprod_le_sprod_right (EffectAlgebra.ocompl a) hwa).trans_eq h0')
    have hwa_sym : sprod w a = 0 := sprod_comm_of_eq_zero hwa0
    have hwa'_sym : sprod w (EffectAlgebra.ocompl a) = 0 := sprod_comm_of_eq_zero hwa'0
    have hsum := osum_sprod_ocompl w a
    rw [hwa_sym, hwa'_sym, EffectAlgebra.osum_zero] at hsum
    exact hsum.symm

/-- Gudder–Greechie Lemma 3.2: an element of a sequential effect algebra is sharp if and only if
it is idempotent under the sequential product (`IsSharp a ↔ a ^ 2 = a`). -/
theorem isSharp_iff_sq_eq_self {a : E} : EffectAlgebra.IsSharp a ↔ sq a = a :=
  isSharp_iff_sprod_ocompl_eq_zero.trans sq_eq_self_iff_sprod_ocompl_eq_zero.symm

/-- Idempotence of sharp elements: `IsSharp a → a ^ 2 = a`. -/
theorem sq_eq_self_of_isSharp {a : E} (hs : EffectAlgebra.IsSharp a) : sq a = a :=
  isSharp_iff_sq_eq_self.mp hs

/-- Gudder–Greechie Lemma 3.3(ii): if `a` is sharp and `a ⊥ b`, then `a ∘ b = 0`. -/
theorem sprod_eq_zero_of_isSharp_of_orth {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hab : EffectAlgebra.Orth a b) : sprod a b = 0 := by
  have hle : b ≤ EffectAlgebra.ocompl a := EffectAlgebra.orth_iff_le_ocompl_left.mp hab
  have hmono : sprod a b ≤ sprod a (EffectAlgebra.ocompl a) := sprod_le_sprod_right a hle
  rw [isSharp_iff_sprod_ocompl_eq_zero.mp ha, EffectAlgebra.le_zero_iff] at hmono
  exact hmono

/-- Symmetric form of Gudder–Greechie Lemma 3.3(ii): if `a` is sharp and `a ⊥ b`, then
`b ∘ a = 0`. -/
theorem sprod_eq_zero_right_of_isSharp_of_orth {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hab : EffectAlgebra.Orth a b) : sprod b a = 0 :=
  sprod_comm_of_eq_zero (sprod_eq_zero_of_isSharp_of_orth ha hab)

/-- Sharp orthogonality criterion: for `a ∈ E_s`, `a ⊥ b ↔ a ∘ b = 0`. -/
theorem orth_iff_sprod_eq_zero_of_isSharp {a b : E} (ha : EffectAlgebra.IsSharp a) :
    EffectAlgebra.Orth a b ↔ sprod a b = 0 :=
  ⟨sprod_eq_zero_of_isSharp_of_orth ha, orth_of_sprod_eq_zero⟩

/-- Right-factor sharp orthogonality criterion: for `a ∈ E_s`, `a ⊥ b ↔ b ∘ a = 0`. -/
theorem orth_iff_sprod_eq_zero_right_of_isSharp {a b : E} (ha : EffectAlgebra.IsSharp a) :
    EffectAlgebra.Orth a b ↔ sprod b a = 0 :=
  (orth_iff_sprod_eq_zero_of_isSharp ha).trans sprod_eq_zero_symm

/-- Converse sharpness criterion: if `a ⊥ b → a ∘ b = 0` for all `b`, then `a` is sharp. -/
theorem isSharp_of_forall_orth_sprod_eq_zero {a : E}
    (h : ∀ b : E, EffectAlgebra.Orth a b → sprod a b = 0) : EffectAlgebra.IsSharp a :=
  isSharp_iff_sprod_ocompl_eq_zero.mpr
    (h (EffectAlgebra.ocompl a) (EffectAlgebra.orth_ocompl_right a))

/-- Sharp order criterion (left factor): if `a ∈ E_s`, then `b ≤ a ↔ a ∘ b = b`. -/
theorem le_iff_sprod_eq_of_isSharp_left {a b : E} (ha : EffectAlgebra.IsSharp a) :
    b ≤ a ↔ sprod a b = b := by
  constructor
  · intro hba
    have hba' : b ≤ EffectAlgebra.ocompl (EffectAlgebra.ocompl a) := by
      simpa only [EffectAlgebra.ocompl_ocompl] using hba
    have horth : EffectAlgebra.Orth (EffectAlgebra.ocompl a) b :=
      EffectAlgebra.orth_iff_le_ocompl_left.mpr hba'
    have h0 : sprod (EffectAlgebra.ocompl a) b = 0 :=
      sprod_eq_zero_of_isSharp_of_orth (EffectAlgebra.isSharp_ocompl_iff.mpr ha) horth
    have h0' : sprod b (EffectAlgebra.ocompl a) = 0 := sprod_comm_of_eq_zero h0
    have hind : SeqIndep b a := by
      simpa only [EffectAlgebra.ocompl_ocompl] using
        seqIndep_ocompl_right (show SeqIndep b (EffectAlgebra.ocompl a) from
          by rw [seqIndep_iff, h0, h0'])
    have hsum := osum_sprod_ocompl b a
    rw [h0', EffectAlgebra.osum_zero] at hsum
    exact hind.symm.trans hsum
  · intro h
    rw [← h]
    exact sprod_le_left a b

/-- Sharp order criterion (right factor): if `a ∈ E_s`, then `b ≤ a ↔ b ∘ a = b`. -/
theorem le_iff_sprod_eq_right_of_isSharp {a b : E} (ha : EffectAlgebra.IsSharp a) :
    b ≤ a ↔ sprod b a = b := by
  constructor
  · intro hba
    have hba' : sprod a b = b := (le_iff_sprod_eq_of_isSharp_left ha).mp hba
    have hba'' : b ≤ EffectAlgebra.ocompl (EffectAlgebra.ocompl a) := by
      simpa only [EffectAlgebra.ocompl_ocompl] using hba
    have horth : EffectAlgebra.Orth (EffectAlgebra.ocompl a) b :=
      EffectAlgebra.orth_iff_le_ocompl_left.mpr hba''
    have h0 : sprod b (EffectAlgebra.ocompl a) = 0 :=
      sprod_eq_zero_right_of_isSharp_of_orth (EffectAlgebra.isSharp_ocompl_iff.mpr ha) horth
    have hsum := osum_sprod_ocompl b a
    rwa [h0, EffectAlgebra.osum_zero] at hsum
  · intro h
    have hsum := osum_sprod_ocompl b a
    have horth_self : EffectAlgebra.Orth b (sprod b (EffectAlgebra.ocompl a)) := by
      have horth0 := orth_sprod_sprod_ocompl b a
      rwa [h] at horth0
    rw [h] at hsum
    have hba0 : sprod b (EffectAlgebra.ocompl a) = 0 := by
      have heq : EffectAlgebra.osum b (sprod b (EffectAlgebra.ocompl a)) =
          EffectAlgebra.osum b 0 := by
        rw [EffectAlgebra.osum_zero, hsum]
      exact EffectAlgebra.osum_left_cancel horth_self (EffectAlgebra.orth_zero_right b) heq
    have horth := orth_of_sprod_eq_zero hba0
    simpa only [EffectAlgebra.ocompl_ocompl] using
      EffectAlgebra.orth_iff_le_ocompl.mp horth

end CoreAPI

end SequentialEffectAlgebra

/-! ### 4. Sequential Effect Algebra Morphisms -/

/-- A morphism of sequential effect algebras (Gudder–Greechie 2002) is a map `E → F` preserving
`1`, all defined orthogonal sums, and the sequential product `sprod`. -/
structure SequentialHom (E : Type u) (F : Type v)
    [SequentialEffectAlgebra E] [SequentialEffectAlgebra F] where
  /-- The underlying function of a sequential effect algebra morphism. -/
  toFun : E → F
  /-- Preservation of the unit element `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of defined orthogonal sums. -/
  map_oadd' : ∀ {a b c : E},
    EffectAlgebra.oadd a b = some c → EffectAlgebra.oadd (toFun a) (toFun b) = some (toFun c)
  /-- Preservation of the sequential product. -/
  map_sprod' : ∀ a b : E,
    toFun (SequentialEffectAlgebra.sprod a b) =
      SequentialEffectAlgebra.sprod (toFun a) (toFun b)

namespace SequentialHom

variable {E : Type u} {F : Type v} {G : Type w} {H : Type*}
  [SequentialEffectAlgebra E] [SequentialEffectAlgebra F]
  [SequentialEffectAlgebra G] [SequentialEffectAlgebra H]

/-- Underlying effect algebra morphism of a `SequentialHom`. -/
@[expose] def toEffectHom (f : SequentialHom E F) : EffectHom E F where
  toFun := f.toFun
  map_one' := f.map_one'
  map_oadd?_some' := fun _ _ _ h ↦ f.map_oadd' h

/-- `FunLike` coercion for bundled sequential effect algebra morphisms. -/
instance instFunLike : FunLike (SequentialHom E F) E F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `SequentialHom` is a `OneHomClass` morphism. -/
instance instOneHomClass : OneHomClass (SequentialHom E F) E F where
  map_one f := f.map_one'

/-- Every `SequentialHom` preserves `0` (`ZeroHomClass`). -/
instance instZeroHomClass : ZeroHomClass (SequentialHom E F) E F where
  map_zero f := f.toEffectHom.map_zero

/-- Every `SequentialHom` is monotone (`OrderHomClass`). -/
instance instOrderHomClass : OrderHomClass (SequentialHom E F) E F where
  map_rel f _ _ hab := f.toEffectHom.mono hab

@[simp, grind =]
theorem toFun_eq_coe (f : SequentialHom E F) : f.toFun = f :=
  rfl

@[simp, grind =]
theorem coe_toEffectHom (f : SequentialHom E F) : ⇑f.toEffectHom = f :=
  rfl

@[simp, grind =]
theorem coe_mk (f : E → F)
    (h1 : f 1 = 1)
    (hoadd : ∀ {a b c : E},
      EffectAlgebra.oadd a b = some c → EffectAlgebra.oadd (f a) (f b) = some (f c))
    (hsprod : ∀ a b : E,
      f (SequentialEffectAlgebra.sprod a b) = SequentialEffectAlgebra.sprod (f a) (f b)) :
    ⇑(SequentialHom.mk f h1 hoadd hsprod) = f :=
  rfl

/-- Extensionality for sequential effect algebra morphisms. -/
@[ext]
theorem ext {f g : SequentialHom E F} (h : ∀ a : E, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Sequential effect algebra morphisms preserve `1`. -/
theorem map_one (f : SequentialHom E F) : f 1 = 1 :=
  f.map_one'

/-- Sequential effect algebra morphisms preserve `0`. -/
theorem map_zero (f : SequentialHom E F) : f 0 = 0 :=
  ZeroHomClass.map_zero f

/-- Sequential effect algebra morphisms preserve defined orthogonal sums. -/
theorem map_oadd (f : SequentialHom E F) {a b c : E} (h : EffectAlgebra.oadd a b = some c) :
    EffectAlgebra.oadd (f a) (f b) = some (f c) :=
  f.map_oadd' h

/-- Sequential effect algebra morphisms preserve the sequential product. -/
@[simp, grind =]
theorem map_sprod (f : SequentialHom E F) (a b : E) :
    f (SequentialEffectAlgebra.sprod a b) = SequentialEffectAlgebra.sprod (f a) (f b) :=
  f.map_sprod' a b

/-- Sequential effect algebra morphisms preserve squares. -/
@[simp, grind =]
theorem map_sq (f : SequentialHom E F) (a : E) :
    f (SequentialEffectAlgebra.sq a) = SequentialEffectAlgebra.sq (f a) := by
  rw [SequentialEffectAlgebra.sq_def, SequentialEffectAlgebra.sq_def, f.map_sprod]

/-- Sequential effect algebra morphisms preserve orthosupplements. -/
@[simp, grind =]
theorem map_ocompl (f : SequentialHom E F) (a : E) :
    f (EffectAlgebra.ocompl a) = EffectAlgebra.ocompl (f a) :=
  f.toEffectHom.map_ocompl a

/-- Sequential effect algebra morphisms preserve orthogonality. -/
theorem map_orth (f : SequentialHom E F) {a b : E} (h : EffectAlgebra.Orth a b) :
    EffectAlgebra.Orth (f a) (f b) :=
  f.toEffectHom.map_orth h

/-- Sequential effect algebra morphisms preserve `osum` on orthogonal pairs. -/
theorem map_osum (f : SequentialHom E F) {a b : E} (h : EffectAlgebra.Orth a b) :
    f (EffectAlgebra.osum a b) = EffectAlgebra.osum (f a) (f b) :=
  f.toEffectHom.map_osum h

/-- Sequential effect algebra morphisms preserve `odiff` when `a ≤ b`. -/
theorem map_odiff (f : SequentialHom E F) {a b : E} (h : a ≤ b) :
    f (EffectAlgebra.odiff b a) = EffectAlgebra.odiff (f b) (f a) :=
  f.toEffectHom.map_odiff h

/-- Sequential effect algebra morphisms preserve sequential independence. -/
theorem map_seqIndep (f : SequentialHom E F) {a b : E}
    (h : SequentialEffectAlgebra.SeqIndep a b) :
    SequentialEffectAlgebra.SeqIndep (f a) (f b) := by
  rw [SequentialEffectAlgebra.seqIndep_iff] at h ⊢
  rw [← f.map_sprod, h, f.map_sprod]

/-- Every `SequentialHom` is monotone. -/
theorem mono (f : SequentialHom E F) : Monotone f :=
  OrderHomClass.mono f

variable (E) in
/-- Identity sequential effect algebra morphism on `E`. -/
@[expose] def id : SequentialHom E E where
  toFun := _root_.id
  map_one' := rfl
  map_oadd' h := h
  map_sprod' _ _ := rfl

variable (E) in
/-- Definitional unfolding of `SequentialHom.id`. -/
theorem id_def : SequentialHom.id E = ⟨_root_.id, rfl, fun h ↦ h, fun _ _ ↦ rfl⟩ :=
  rfl

/-- `SequentialHom E E` is inhabited by `SequentialHom.id E`. -/
instance instInhabited : Inhabited (SequentialHom E E) :=
  ⟨SequentialHom.id E⟩

@[simp, grind =]
theorem coe_id : ⇑(SequentialHom.id E) = _root_.id :=
  rfl

@[simp, grind =]
theorem id_apply (a : E) : SequentialHom.id E a = a :=
  rfl

/-- Composition of sequential effect algebra morphisms. -/
@[expose] def comp (g : SequentialHom F G) (f : SequentialHom E F) : SequentialHom E G where
  toFun a := g (f a)
  map_one' := (congrArg g f.map_one).trans g.map_one
  map_oadd' h := g.map_oadd (f.map_oadd h)
  map_sprod' a b := (congrArg g (f.map_sprod a b)).trans (g.map_sprod (f a) (f b))

/-- Definitional unfolding of `SequentialHom.comp`. -/
theorem comp_def (g : SequentialHom F G) (f : SequentialHom E F) :
    g.comp f =
      ⟨fun a ↦ g (f a), (congrArg g f.map_one).trans g.map_one,
        fun h ↦ g.map_oadd (f.map_oadd h),
        fun a b ↦ (congrArg g (f.map_sprod a b)).trans (g.map_sprod (f a) (f b))⟩ :=
  rfl

@[simp, grind =]
theorem coe_comp (g : SequentialHom F G) (f : SequentialHom E F) : ⇑(g.comp f) = g ∘ f :=
  rfl

@[simp, grind =]
theorem comp_apply (g : SequentialHom F G) (f : SequentialHom E F) (a : E) :
    g.comp f a = g (f a) :=
  rfl

@[simp, grind =]
theorem comp_id (f : SequentialHom E F) : f.comp (SequentialHom.id E) = f := by
  ext; rfl

@[simp, grind =]
theorem id_comp (f : SequentialHom E F) : (SequentialHom.id F).comp f = f := by
  ext; rfl

/-- Associativity of composition of sequential effect algebra morphisms. -/
theorem comp_assoc (h : SequentialHom G H) (g : SequentialHom F G) (f : SequentialHom E F) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

end SequentialHom

/-! ### 5. Canonical Sequential Models: `Bool` and Ordered-Ring Unit Intervals -/

namespace SequentialEffectAlgebra

section BoolModel

/-- Canonical commutative sequential effect algebra structure on `Bool` with `sprod := (· && ·)`. -/
instance instSequentialEffectAlgebraBool : SequentialEffectAlgebra Bool :=
  ofCommAssoc
    (· && ·)
    (fun {a b c d} h ↦ by
      rw [EffectAlgebra.oadd_eq_some_iff, EffectAlgebra.orth_bool_iff,
        EffectAlgebra.osum_bool] at h ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all)
    (fun a ↦ by cases a <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl)

@[simp, grind =]
theorem sprod_bool (a b : Bool) : sprod a b = (a && b) :=
  rfl

@[simp, grind =]
theorem sq_bool (a : Bool) : sq a = a := by
  cases a <;> rfl

/-- `Bool` is a commutative sequential effect algebra. -/
theorem isCommutative_bool : IsCommutative Bool :=
  fun a b ↦ Bool.and_comm a b

end BoolModel

section UnitIntervalModel

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Canonical sequential effect algebra structure on `Set.Icc (0 : R) 1` over any linearly
ordered unital ring `R`, given by ring multiplication `a * b`. -/
noncomputable instance instSequentialEffectAlgebraIcc :
    SequentialEffectAlgebra (Set.Icc (0 : R) 1) where
  sprod a b :=
    ⟨(a : R) * b,
      ⟨mul_nonneg a.property.1 b.property.1,
        (mul_le_mul_of_nonneg_left b.property.2 a.property.1).trans ((mul_one
            (a : R)).trans_le a.property.2)⟩⟩
  oadd_sprod {a b c d} h := by
    obtain ⟨hbc, hsum⟩ := EffectAlgebra.oadd_eq_some_iff.mp h
    have hbc' : (b : R) + c ≤ 1 := EffectAlgebra.orth_icc_iff.mp hbc
    have hadd : ((a : R) * b) + ((a : R) * c) ≤ 1 := by
      calc
        (a : R) * b + (a : R) * c = (a : R) * (b + c) := (mul_add _ _ _).symm
        _ ≤ (a : R) * 1 := mul_le_mul_of_nonneg_left hbc' a.property.1
        _ = a := mul_one _
        _ ≤ 1 := a.property.2
    have hprod_sum : (a : R) * d = (a : R) * b + (a : R) * c := by
      have hd : (d : R) = b + c := by
        rw [← hsum, EffectAlgebra.coe_osum_icc_of_add_le_one hbc']
      rw [hd, mul_add]
    rw [EffectAlgebra.oadd_icc_of_add_le_one hadd]
    congr 1
    exact Subtype.ext hprod_sum.symm
  one_sprod a := by ext; exact one_mul _
  sprod_comm_of_eq_zero {a b} h := by
    have hv : (a : R) * b = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.mp hv with ha | hb
    · ext; change (b : R) * a = 0; rw [ha, mul_zero]
    · ext; change (b : R) * a = 0; rw [hb, zero_mul]
  seqIndep_ocompl {a b} h := by
    have hv : (a : R) * b = (b : R) * a := congrArg Subtype.val h
    ext
    simp only [EffectAlgebra.coe_ocompl_icc, mul_sub, sub_mul, mul_one, one_mul, hv]
  sprod_assoc_of_seqIndep {a b} c _ := by
    ext
    exact (mul_assoc (a : R) b c).symm
  seqIndep_sprod {a b c} hca hcb := by
    have hva : (c : R) * a = (a : R) * c := congrArg Subtype.val hca
    have hvb : (c : R) * b = (b : R) * c := congrArg Subtype.val hcb
    ext
    calc
      (c : R) * ((a : R) * b) = ((c : R) * a) * b := (mul_assoc _ _ _).symm
      _ = ((a : R) * c) * b := by rw [hva]
      _ = (a : R) * ((c : R) * b) := mul_assoc _ _ _
      _ = (a : R) * ((b : R) * c) := by rw [hvb]
      _ = ((a : R) * b) * c := (mul_assoc _ _ _).symm
  seqIndep_osum {a b c} hab hca hcb := by
    have hca' : (c : R) * a = (a : R) * c := congrArg Subtype.val hca
    have hcb' : (c : R) * b = (b : R) * c := congrArg Subtype.val hcb
    have hab' : (a : R) + b ≤ 1 := EffectAlgebra.orth_icc_iff.mp hab
    ext
    simp only [EffectAlgebra.coe_osum_icc_of_add_le_one hab', mul_add, add_mul, hca', hcb']

@[simp, grind =]
theorem coe_sprod_icc (a b : Set.Icc (0 : R) 1) :
    ((sprod a b : Set.Icc (0 : R) 1) : R) = a * b :=
  rfl

@[simp, grind =]
theorem coe_sq_icc (a : Set.Icc (0 : R) 1) :
    ((sq a : Set.Icc (0 : R) 1) : R) = (a : R) * a :=
  rfl

/-- Whenever the underlying linearly ordered ring `R` is commutative, the sequential effect
algebra `Set.Icc (0 : R) 1` is commutative. -/
theorem isCommutative_icc {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] :
    IsCommutative (Set.Icc (0 : S) 1) := by
  intro a b
  ext
  exact mul_comm (a : S) b

end UnitIntervalModel

section ProdModel

variable {E F : Type*} [SequentialEffectAlgebra E] [SequentialEffectAlgebra F]

/-- Direct product `E × F` of two sequential effect algebras, with componentwise sequential
product `sprod (a₁, a₂) (b₁, b₂) = (a₁ ∘ b₁, a₂ ∘ b₂)`. -/
instance instSequentialEffectAlgebraProd : SequentialEffectAlgebra (E × F) where
  sprod a b := (sprod a.1 b.1, sprod a.2 b.2)
  oadd_sprod {a b c d} h := by
    obtain ⟨h₁, h₂⟩ := EffectAlgebra.oadd_prod_eq_some_iff.mp h
    exact EffectAlgebra.oadd_prod_eq_some_iff.mpr ⟨oadd_sprod h₁, oadd_sprod h₂⟩
  one_sprod a := Prod.ext (one_sprod a.1) (one_sprod a.2)
  sprod_comm_of_eq_zero {a b} h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    exact Prod.ext (sprod_comm_of_eq_zero h₁) (sprod_comm_of_eq_zero h₂)
  seqIndep_ocompl {a b} h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    exact Prod.ext (seqIndep_ocompl h₁) (seqIndep_ocompl h₂)
  sprod_assoc_of_seqIndep {a b} c h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    exact Prod.ext (sprod_assoc_of_seqIndep c.1 h₁) (sprod_assoc_of_seqIndep c.2 h₂)
  seqIndep_sprod {a b c} hca hcb := by
    obtain ⟨hca₁, hca₂⟩ := Prod.ext_iff.mp hca
    obtain ⟨hcb₁, hcb₂⟩ := Prod.ext_iff.mp hcb
    exact Prod.ext (seqIndep_sprod hca₁ hcb₁) (seqIndep_sprod hca₂ hcb₂)
  seqIndep_osum {a b c} hab hca hcb := by
    obtain ⟨hab₁, hab₂⟩ := EffectAlgebra.orth_prod_iff.mp hab
    obtain ⟨hca₁, hca₂⟩ := Prod.ext_iff.mp hca
    obtain ⟨hcb₁, hcb₂⟩ := Prod.ext_iff.mp hcb
    rw [EffectAlgebra.osum_prod_of_orth hab]
    exact Prod.ext (seqIndep_osum hab₁ hca₁ hcb₁) (seqIndep_osum hab₂ hca₂ hcb₂)

@[simp, grind =]
theorem sprod_prod (a b : E × F) : sprod a b = (sprod a.1 b.1, sprod a.2 b.2) :=
  rfl

@[simp, grind =]
theorem sq_prod (a : E × F) : sq a = (sq a.1, sq a.2) :=
  rfl

@[simp, grind =]
theorem seqIndep_prod_iff {a b : E × F} : SeqIndep a b ↔ SeqIndep a.1 b.1 ∧ SeqIndep a.2 b.2 := by
  rw [seqIndep_iff, sprod_prod, sprod_prod, Prod.ext_iff, seqIndep_iff, seqIndep_iff]

/-- A direct product `E × F` of sequential effect algebras is commutative if and only if both
factors `E` and `F` are commutative. -/
theorem isCommutative_prod_iff : IsCommutative (E × F) ↔ IsCommutative E ∧ IsCommutative F := by
  constructor
  · intro hc
    exact ⟨fun a₁ b₁ ↦ congrArg Prod.fst (hc (a₁, 0) (b₁, 0)),
      fun a₂ b₂ ↦ congrArg Prod.snd (hc (0, a₂) (0, b₂))⟩
  · rintro ⟨hc₁, hc₂⟩ a b
    exact Prod.ext (hc₁ a.1 b.1) (hc₂ a.2 b.2)

end ProdModel

section Benchmarks

/-- Positive sharp benchmark in `Set.Icc (0 : ℤ) 1`: every element satisfies `x ^ 2 = x`. -/
theorem sq_icc_int (x : Set.Icc (0 : ℤ) 1) : sq x = x :=
  sq_eq_self_of_isSharp (EffectAlgebra.isSharp_icc_int x)

/-- Product of `1 / 2` with its orthosupplement in `Set.Icc (0 : ℚ) 1` equals `1 / 4 ≠ 0`. -/
theorem sprod_half_ocompl_icc_rat :
    sprod (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℚ) 1)
      (EffectAlgebra.ocompl ⟨1 / 2, by norm_num⟩) = ⟨1 / 4, by norm_num⟩ := by
  ext
  norm_num

/-- Negative non-idempotence witness in `Set.Icc (0 : ℚ) 1`: `(1 / 2) ^ 2 = 1 / 4 ≠ 1 / 2`,
re-establishing unsharpness via `isSharp_iff_sq_eq_self`. -/
theorem not_isSharp_half_icc_rat_via_sq :
    ¬ EffectAlgebra.IsSharp (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℚ) 1) := by
  rw [isSharp_iff_sq_eq_self]
  intro h
  have hval := congrArg Subtype.val h
  norm_num at hval

end Benchmarks

end SequentialEffectAlgebra

end QuantumLogic
