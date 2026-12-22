module

public import PaperLib.Algebra.EffectAlgebra.Sequential

import Mathlib.Tactic.NormNum

/-!
# Partial Natural-Number Multiples in Effect and Sequential Effect Algebras

This module defines iterated partial natural-number multiples $n \cdot a$ in an effect algebra
(`QuantumLogic.EffectAlgebra.nsmulOpt`, `IsNSMulDefined`, `nsmul`), establishes their recursion,
definedness, monotonicity, and cancellation properties, and proves left distributivity of the
sequential product over defined partial multiples in a sequential effect algebra.

## Main declarations

- `QuantumLogic.EffectAlgebra.nsmulOpt`: partial `n`-fold orthogonal sum `Option E`.
- `QuantumLogic.EffectAlgebra.IsNSMulDefined`: predicate asserting that `nsmulOpt n a` is defined.
- `QuantumLogic.EffectAlgebra.nsmul`: defined `n`-fold orthogonal sum guarded by `IsNSMulDefined`.
- `QuantumLogic.EffectAlgebra.IsNSMulDefined.pred`, `QuantumLogic.EffectAlgebra.oadd_nsmul`,
  `QuantumLogic.EffectAlgebra.le_of_nsmulOpt_eq_some`, `QuantumLogic.EffectAlgebra.le_of_nsmul_eq`,
  `QuantumLogic.EffectAlgebra.isNSMulDefined_mono`, `QuantumLogic.EffectAlgebra.nsmul_le_nsmul`,
  `QuantumLogic.EffectAlgebra.nsmulOpt_add`: structural, order, and additive laws.
- `QuantumLogic.SequentialEffectAlgebra.nsmulOpt_eq_some_sprod`,
  `QuantumLogic.SequentialEffectAlgebra.isNSMulDefined_sprod`,
  `QuantumLogic.SequentialEffectAlgebra.sprod_nsmul`: left distributivity of `sprod` over defined
  partial multiples.
- `QuantumLogic.EffectAlgebra.nsmulOpt_two_true_bool`,
  `QuantumLogic.EffectAlgebra.nsmulOpt_two_half_icc_rat`,
  `QuantumLogic.SequentialEffectAlgebra.sprod_nsmul_icc_rat`: Boolean and rational unit-interval
  witnesses.

## References

* Shen Jun, Wu Junde, *Remarks on the sequential effect algebras*, arXiv:0903.5116 (2009)
  (source licensed under CC BY 3.0).
-/

public section

universe u

namespace QuantumLogic

namespace EffectAlgebra

section Core

variable {E : Type u} [EffectAlgebra E]

/-- Partial `n`-fold orthogonal sum `n • a` in an effect algebra, returning `none` when any
intermediate sum fails to be orthogonal. -/
@[expose] def nsmulOpt : ℕ → E → Option E
  | 0, _ => some 0
  | n + 1, a => (nsmulOpt n a).bind fun s ↦ oadd s a

/-- Definitional unfolding of `nsmulOpt` at `0`. -/
@[simp, grind =]
theorem nsmulOpt_zero (a : E) : nsmulOpt 0 a = some 0 :=
  rfl

/-- Definitional unfolding of `nsmulOpt` at `n + 1`. -/
theorem nsmulOpt_succ (n : ℕ) (a : E) :
    nsmulOpt (n + 1) a = (nsmulOpt n a).bind fun s ↦ oadd s a :=
  rfl

/-- `1`-fold partial multiple equals `some a`. -/
@[simp, grind =]
theorem nsmulOpt_one (a : E) : nsmulOpt 1 a = some a := by
  change (some (0 : E)).bind (fun s ↦ oadd s a) = some a
  rw [Option.bind_some, zero_oadd]

/-- Every `n`-fold partial multiple of `0` equals `some 0`. -/
@[simp, grind =]
theorem nsmulOpt_zero_right (n : ℕ) : nsmulOpt n (0 : E) = some 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [nsmulOpt_succ, ih, Option.bind_some, oadd_zero]

/-- Predicate asserting that the `n`-fold partial multiple `nsmulOpt n a` is defined. -/
def IsNSMulDefined (n : ℕ) (a : E) : Prop :=
  (nsmulOpt n a).isSome

/-- Definitional unfolding of `IsNSMulDefined`. -/
theorem isNSMulDefined_def (n : ℕ) (a : E) :
    IsNSMulDefined n a ↔ (nsmulOpt n a).isSome :=
  Iff.rfl

/-- Existential characterization of `IsNSMulDefined n a`. -/
theorem isNSMulDefined_iff_exists {n : ℕ} {a : E} :
    IsNSMulDefined n a ↔ ∃ s : E, nsmulOpt n a = some s :=
  Option.isSome_iff_exists

/-- Defined `n`-fold partial multiple `n • a` guarded by `h : IsNSMulDefined n a`. -/
@[expose] def nsmul (n : ℕ) (a : E) (h : IsNSMulDefined n a) : E :=
  (nsmulOpt n a).get ((isNSMulDefined_def n a).mp h)

/-- Definitional unfolding of `nsmul`. -/
theorem nsmul_def (n : ℕ) (a : E) (h : IsNSMulDefined n a) :
    nsmul n a h = (nsmulOpt n a).get ((isNSMulDefined_def n a).mp h) :=
  rfl

/-- Rewriting `nsmulOpt n a` as `some (nsmul n a h)`. -/
theorem nsmulOpt_eq_some {n : ℕ} {a : E} (h : IsNSMulDefined n a) :
    nsmulOpt n a = some (nsmul n a h) :=
  (Option.some_get ((isNSMulDefined_def n a).mp h)).symm

/-- Identification of `nsmul n a h = c` with `nsmulOpt n a = some c`. -/
theorem nsmul_eq_iff {n : ℕ} {a c : E} (h : IsNSMulDefined n a) :
    nsmul n a h = c ↔ nsmulOpt n a = some c := by
  rw [nsmulOpt_eq_some h, Option.some.injEq]

/-- If `(n + 1) • a` is defined, then `n • a` is defined. -/
theorem IsNSMulDefined.pred {n : ℕ} {a : E} (h : IsNSMulDefined (n + 1) a) :
    IsNSMulDefined n a := by
  cases hn : nsmulOpt n a with
  | none =>
    have h' : (nsmulOpt (n + 1) a).isSome = true := (isNSMulDefined_def _ _).mp h
    rw [nsmulOpt_succ, hn, Option.bind_none] at h'
    cases h'
  | some _ => rw [isNSMulDefined_def, hn]; rfl

/-- Recursive addition identity for `nsmul`: `oadd (nsmul n a h.pred) a = some (nsmul (n + 1) a h)`.
-/
@[simp]
theorem oadd_nsmul {n : ℕ} {a : E} (h : IsNSMulDefined (n + 1) a) :
    oadd (nsmul n a h.pred) a = some (nsmul (n + 1) a h) := by
  have h1 : nsmulOpt n a = some (nsmul n a h.pred) := nsmulOpt_eq_some h.pred
  have h2 : nsmulOpt (n + 1) a = some (nsmul (n + 1) a h) := nsmulOpt_eq_some h
  rw [nsmulOpt_succ, h1, Option.bind_some] at h2
  exact h2

/-- `0 • a` is always defined. -/
@[simp]
theorem isNSMulDefined_zero (a : E) : IsNSMulDefined 0 a := by
  rw [isNSMulDefined_def, nsmulOpt_zero]
  rfl

/-- `1 • a` is always defined. -/
@[simp]
theorem isNSMulDefined_one (a : E) : IsNSMulDefined 1 a := by
  rw [isNSMulDefined_def, nsmulOpt_one]
  rfl

/-- `0 • a = 0`. -/
@[simp]
theorem nsmul_zero (a : E) (h : IsNSMulDefined 0 a) : nsmul 0 a h = 0 :=
  (nsmul_eq_iff h).mpr (nsmulOpt_zero a)

/-- `1 • a = a`. -/
@[simp]
theorem nsmul_one (a : E) (h : IsNSMulDefined 1 a) : nsmul 1 a h = a :=
  (nsmul_eq_iff h).mpr (nsmulOpt_one a)

/-- Proof irrelevance for `nsmul` with respect to definedness witnesses. -/
theorem nsmul_proof_irrel {n : ℕ} {a : E} (h₁ h₂ : IsNSMulDefined n a) :
    nsmul n a h₁ = nsmul n a h₂ :=
  rfl

/-- Downward monotonicity of definedness: if `m ≤ n` and `IsNSMulDefined n a`, then
`IsNSMulDefined m a`. -/
theorem isNSMulDefined_mono {m n : ℕ} {a : E} (hmn : m ≤ n) (h : IsNSMulDefined n a) :
    IsNSMulDefined m a := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact h
    · exact ih (Nat.lt_succ_iff.mp hlt) h.pred

/-- Monotonicity of `nsmul` in the multiplicity index `m ≤ n`. -/
theorem nsmul_le_nsmul {m n : ℕ} {a : E} (hmn : m ≤ n) (hn : IsNSMulDefined n a) :
    nsmul m a (isNSMulDefined_mono hmn hn) ≤ nsmul n a hn := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have hk : IsNSMulDefined k a := hn.pred
      exact (ih (Nat.lt_succ_iff.mp hlt) hk).trans
        ((le_iff_exists_oadd _ _).mpr ⟨a, oadd_nsmul hn⟩)

/-- Every positive defined partial multiple `nsmulOpt n a = some c` satisfies `a ≤ c`. -/
theorem le_of_nsmulOpt_eq_some {n : ℕ} {a c : E} (hn : 1 ≤ n) (h : nsmulOpt n a = some c) :
    a ≤ c := by
  have hdef : IsNSMulDefined n a := isNSMulDefined_iff_exists.mpr ⟨c, h⟩
  have h1le := nsmul_le_nsmul hn hdef
  rw [nsmul_one, (nsmul_eq_iff hdef).mpr h] at h1le
  exact h1le

/-- Every positive defined partial multiple `nsmul n a h = c` satisfies `a ≤ c`. -/
theorem le_of_nsmul_eq {n : ℕ} {a c : E} (hn : 1 ≤ n) (h : IsNSMulDefined n a)
    (heq : nsmul n a h = c) : a ≤ c :=
  le_of_nsmulOpt_eq_some hn ((nsmul_eq_iff h).mp heq)

private lemma optOAdd_assoc (x y z : Option E) :
    (x.bind fun a ↦ y.bind (oadd a)).bind (fun ab ↦ z.bind (oadd ab)) =
      x.bind fun a ↦ (y.bind fun b ↦ z.bind (oadd b)).bind (oadd a) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none =>
        simp only [Option.bind_some, Option.bind_none]
        cases oadd a b <;> rfl
      | some c =>
        simp only [Option.bind_some]
        exact oadd_bind_assoc a b c

/-- Index additivity for `nsmulOpt`: `(m + n) • a` equals the `Option` orthogonal sum of `m • a`
and `n • a`. -/
theorem nsmulOpt_add (m n : ℕ) (a : E) :
    nsmulOpt (m + n) a = (nsmulOpt m a).bind fun s ↦ (nsmulOpt n a).bind (oadd s) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, nsmulOpt_zero]
    cases hm : nsmulOpt m a with
    | none => rfl
    | some s => simp only [Option.bind_some, oadd_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, nsmulOpt_succ, ih, nsmulOpt_succ]
    have h := optOAdd_assoc (nsmulOpt m a) (nsmulOpt k a) (some a)
    simpa only [Option.bind_some] using h

end Core

section Benchmarks

/-- Negative definedness benchmark in `Bool`: `2 • true` is undefined (`none`). -/
theorem nsmulOpt_two_true_bool : nsmulOpt 2 true = none :=
  rfl

/-- Positive definedness benchmark in `Set.Icc (0 : ℚ) 1`: `2 • (1 / 2) = 1`. -/
theorem nsmulOpt_two_half_icc_rat :
    nsmulOpt 2 (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℚ) 1) = some 1 := by
  rw [nsmulOpt_succ, nsmulOpt_one, Option.bind_some,
    oadd_icc_of_add_le_one (by norm_num)]
  congr 1
  ext
  norm_num

end Benchmarks

end EffectAlgebra

namespace SequentialEffectAlgebra

section Core

variable {E : Type u} [SequentialEffectAlgebra E]

/-- Left distributivity of the sequential product over `nsmulOpt`:
if `n • b = some c`, then `n • (a ∘ b) = some (a ∘ c)`. -/
theorem nsmulOpt_eq_some_sprod {a b c : E} {n : ℕ}
    (h : EffectAlgebra.nsmulOpt n b = some c) :
    EffectAlgebra.nsmulOpt n (sprod a b) = some (sprod a c) := by
  induction n generalizing c with
  | zero =>
    rw [EffectAlgebra.nsmulOpt_zero] at h ⊢
    obtain rfl := Option.some.inj h
    rw [sprod_zero]
  | succ k ih =>
    rw [EffectAlgebra.nsmulOpt_succ] at h ⊢
    cases hk : EffectAlgebra.nsmulOpt k b with
    | none => rw [hk] at h; cases h
    | some s =>
      rw [hk, Option.bind_some] at h
      rw [ih hk, Option.bind_some]
      exact oadd_sprod h

/-- If `n • b` is defined, then `n • (a ∘ b)` is defined. -/
theorem isNSMulDefined_sprod {a b : E} {n : ℕ} (h : EffectAlgebra.IsNSMulDefined n b) :
    EffectAlgebra.IsNSMulDefined n (sprod a b) := by
  have hb := EffectAlgebra.nsmulOpt_eq_some h
  exact EffectAlgebra.isNSMulDefined_iff_exists.mpr ⟨_, nsmulOpt_eq_some_sprod hb⟩

/-- Left distributivity of `sprod` over defined partial natural-number multiples:
`a ∘ (n • b) = n • (a ∘ b)`. -/
theorem sprod_nsmul {a b : E} {n : ℕ} (h : EffectAlgebra.IsNSMulDefined n b) :
    sprod a (EffectAlgebra.nsmul n b h) =
      EffectAlgebra.nsmul n (sprod a b) (isNSMulDefined_sprod h) :=
  ((EffectAlgebra.nsmul_eq_iff (isNSMulDefined_sprod h)).mpr
    (nsmulOpt_eq_some_sprod (EffectAlgebra.nsmulOpt_eq_some h))).symm

end Core

section Benchmarks

/-- Concrete rational interval witness for `sprod_nsmul`: `(1 / 3) ∘ (2 • (1 / 2)) = 2 • (1 / 6)`.
-/
theorem sprod_nsmul_icc_rat :
    let a : Set.Icc (0 : ℚ) 1 := ⟨1 / 3, by norm_num⟩
    let b : Set.Icc (0 : ℚ) 1 := ⟨1 / 2, by norm_num⟩
    have hb : EffectAlgebra.IsNSMulDefined 2 b := by
      rw [EffectAlgebra.isNSMulDefined_iff_exists]
      refine ⟨1, ?_⟩
      rw [EffectAlgebra.nsmulOpt_succ, EffectAlgebra.nsmulOpt_one, Option.bind_some,
        EffectAlgebra.oadd_icc_of_add_le_one (by norm_num)]
      congr 1; ext; norm_num
    sprod a (EffectAlgebra.nsmul 2 b hb) =
      EffectAlgebra.nsmul 2 (sprod a b) (isNSMulDefined_sprod hb) :=
  by intro a b hb; exact sprod_nsmul hb

end Benchmarks

end SequentialEffectAlgebra

end QuantumLogic
