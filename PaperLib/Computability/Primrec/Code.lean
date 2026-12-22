module

public import Mathlib.Computability.PartrecCode

/-!
# Primitive Recursive Program Codes, Universal Evaluation, and Diagonalization

This module develops the syntactic program-code calculus `Nat.Primrec.Code` for unary primitive
recursive functions on `ℕ`, equipping it with total denotational semantics, primitive recursive
syntax compilers, an explicit Gödel bijection with `ℕ`, the embedding onto the `μ`-free fragment of
`Nat.Partrec.Code`, total computability of universal evaluation, and fixed-point-free
diagonalization establishing `{f : ℕ → ℕ | Primrec f} ⊂ {f : ℕ → ℕ | Computable f}`.

## Main declarations

- `Nat.Primrec.Code`, `Nat.Primrec.Code.instInhabited`, `Nat.Primrec.Code.instNontrivial`:
  inductive syntax of primitive recursive program codes (`zero`, `succ`, `left`, `right`, `pair`,
  `comp`, `prec`).
- `Nat.Primrec.Code.eval`, `Nat.Primrec.Code.eval_zero`, `Nat.Primrec.Code.eval_succ`,
  `Nat.Primrec.Code.eval_left`, `Nat.Primrec.Code.eval_right`, `Nat.Primrec.Code.eval_pair`,
  `Nat.Primrec.Code.eval_comp`, `Nat.Primrec.Code.eval_prec`,
  `Nat.Primrec.Code.eval_prec_pair_zero`, `Nat.Primrec.Code.eval_prec_pair_succ`: total
  denotational semantics on `ℕ`.
- `Nat.Primrec.Code.const`, `Nat.Primrec.Code.const_zero`, `Nat.Primrec.Code.const_succ`,
  `Nat.Primrec.Code.eval_const`, `Nat.Primrec.Code.const_injective`, `Nat.Primrec.Code.const_inj`,
  `Nat.Primrec.Code.id`, `Nat.Primrec.Code.id_def`, `Nat.Primrec.Code.eval_id`,
  `Nat.Primrec.Code.curry`, `Nat.Primrec.Code.curry_def`, `Nat.Primrec.Code.eval_curry`,
  `Nat.Primrec.Code.curry_injective`, `Nat.Primrec.Code.curry_inj`: constant, identity, and
  currying syntax compilers with injectivity and semantic laws.
- `Nat.Primrec.Code.toPartrecCode`, `Nat.Primrec.Code.toPartrecCode_zero`,
  `Nat.Primrec.Code.toPartrecCode_succ`, `Nat.Primrec.Code.toPartrecCode_left`,
  `Nat.Primrec.Code.toPartrecCode_right`, `Nat.Primrec.Code.toPartrecCode_pair`,
  `Nat.Primrec.Code.toPartrecCode_comp`, `Nat.Primrec.Code.toPartrecCode_prec`,
  `Nat.Partrec.Code.IsMuFree`, `Nat.Partrec.Code.isMuFree_zero`, `Nat.Partrec.Code.isMuFree_succ`,
  `Nat.Partrec.Code.isMuFree_left`, `Nat.Partrec.Code.isMuFree_right`,
  `Nat.Partrec.Code.isMuFree_pair_iff`, `Nat.Partrec.Code.isMuFree_comp_iff`,
  `Nat.Partrec.Code.isMuFree_prec_iff`, `Nat.Partrec.Code.not_isMuFree_rfind'`,
  `Nat.Partrec.Code.instDecidablePredIsMuFree`, `Nat.Primrec.Code.isMuFree_toPartrecCode`,
  `Nat.Primrec.Code.toPartrecCode_injective`, `Nat.Primrec.Code.toPartrecCode_inj`,
  `Nat.Primrec.Code.range_toPartrecCode_eq_setOf_isMuFree`, `Nat.Partrec.Code.exists_isMuFree`,
  `Nat.Partrec.Code.exists_not_isMuFree`, `Nat.Primrec.Code.eval_toPartrecCode`: canonical
  embedding into `Nat.Partrec.Code`, characterization of its range as the `μ`-free codes,
  non-vacuity witnesses, and semantic agreement with `Nat.Partrec.Code.eval`.
- `Nat.Primrec.Code.encodeCode`, `Nat.Primrec.Code.encodeCode_zero`,
  `Nat.Primrec.Code.encodeCode_succ`, `Nat.Primrec.Code.encodeCode_left`,
  `Nat.Primrec.Code.encodeCode_right`, `Nat.Primrec.Code.encodeCode_pair`,
  `Nat.Primrec.Code.encodeCode_comp`, `Nat.Primrec.Code.encodeCode_prec`,
  `Nat.Primrec.Code.ofNatCode`,
  `Nat.Primrec.Code.ofNatCode_encodeCode`, `Nat.Primrec.Code.encodeCode_ofNatCode`,
  `Nat.Primrec.Code.equivNat`, `Nat.Primrec.Code.equivNat_apply`,
  `Nat.Primrec.Code.equivNat_symm_apply`, `Nat.Primrec.Code.instDenumerable`,
  `Nat.Primrec.Code.encode_eq_encodeCode`, `Nat.Primrec.Code.ofNat_eq_ofNatCode`,
  `Nat.Primrec.Code.encode_lt_pair`, `Nat.Primrec.Code.encode_lt_comp`,
  `Nat.Primrec.Code.encode_lt_prec`: explicit Gödel bijection `Code ≃ ℕ`, `Denumerable` instance,
  and strict subcode Gödel number bounds.
- `Nat.Primrec.Code.primrec₂_pair`, `Nat.Primrec.Code.primrec₂_comp`,
  `Nat.Primrec.Code.primrec₂_prec`, `Nat.Primrec.Code.primrec_recOn`,
  `Nat.Primrec.Code.primrec_const`, `Nat.Primrec.Code.primrec₂_curry`,
  `Nat.Primrec.Code.primrec_toPartrecCode`, `Nat.Partrec.Code.primrecPred_isMuFree`: primitive
  recursiveness of constructors, structural recursion on `Code`, syntax compilers, embedding, and
  `IsMuFree`.
- `Nat.Primrec.Code.nat_primrec_eval`, `Nat.Primrec.Code.primrec_eval`,
  `Nat.Primrec.Code.exists_code`, `Nat.Primrec.Code.exists_code_primrec`,
  `Nat.Primrec.Code.smn`: adequacy of `Nat.Primrec.Code` for `Nat.Primrec` and `Primrec`, and the
  primitive recursive $s$-$m$-$n$ theorem.
- `Nat.Primrec.Code.evalNat`, `Nat.Primrec.Code.evalNat_apply`,
  `Nat.Primrec.Code.diagSucc`, `Nat.Primrec.Code.diagSucc_def`, `Nat.Primrec.Code.diagSucc_apply`,
  `Nat.Primrec.Code.computable₂_eval`, `Nat.Primrec.Code.computable₂_evalNat`,
  `Nat.Primrec.Code.computable_diagSucc`, `Nat.Primrec.Code.not_primrec_diag_comp`,
  `Nat.Primrec.Code.not_primrec_diagSucc`, `Nat.Primrec.Code.not_nat_primrec_diagSucc`,
  `Nat.Primrec.Code.not_primrec₂_evalNat`, `Nat.Primrec.Code.not_primrec₂_eval`,
  `Nat.Primrec.Code.exists_computable_and_not_primrec`,
  `Nat.Primrec.Code.ssubset_computable_of_primrec`: total computability of universal evaluation,
  fixed-point-free diagonalization, non-primitive-recursiveness of the diagonal and universal
  evaluators, and strictness of `{f : ℕ → ℕ | Primrec f} ⊂ {f : ℕ → ℕ | Computable f}`.

## References

* Andrei Zabolotskii, *Additive systems for $\mathbb{Z}$ are undecidable*, arXiv:2508.17285
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Encodable Denumerable

namespace Nat.Primrec

/-- Inductive syntax of unary primitive recursive program codes on `ℕ`, generated by constant zero,
successor, left and right pairing projections, pairing, composition, and paired primitive
recursion. -/
inductive Code : Type
  /-- Constant zero program `n ↦ 0`. -/
  | zero : Code
  /-- Successor program `n ↦ n + 1`. -/
  | succ : Code
  /-- Left projection program `n ↦ n.unpair.1`. -/
  | left : Code
  /-- Right projection program `n ↦ n.unpair.2`. -/
  | right : Code
  /-- Pairing program `n ↦ Nat.pair (cf.eval n) (cg.eval n)`. -/
  | pair (cf cg : Code) : Code
  /-- Composition program `n ↦ cf.eval (cg.eval n)`. -/
  | comp (cf cg : Code) : Code
  /-- Paired primitive recursion program iterating `cg` from base `cf`. -/
  | prec (cf cg : Code) : Code
  deriving DecidableEq, Repr

namespace Code

/-- Default inhabited witness `Code.zero` for primitive recursive program codes. -/
instance instInhabited : Inhabited Code := ⟨.zero⟩

/-- Primitive recursive program codes form a nontrivial type (`Code.zero ≠ Code.succ`). -/
instance instNontrivial : Nontrivial Code := ⟨⟨.zero, .succ, by decide⟩⟩

/-! ### Total denotational semantics -/

/-- Total denotational semantics `c.eval : ℕ → ℕ` of a primitive recursive program code `c`. -/
def eval : Code → ℕ → ℕ
  | .zero, _ => 0
  | .succ, n => n + 1
  | .left, n => n.unpair.1
  | .right, n => n.unpair.2
  | .pair cf cg, n => Nat.pair (cf.eval n) (cg.eval n)
  | .comp cf cg, n => cf.eval (cg.eval n)
  | .prec cf cg, n =>
    n.unpair.2.rec (cf.eval n.unpair.1) fun y IH ↦
      cg.eval (Nat.pair n.unpair.1 (Nat.pair y IH))

/-- Evaluating `Code.zero` on any input returns `0`. -/
@[simp, grind =]
theorem eval_zero (n : ℕ) : Code.zero.eval n = 0 := by simp [eval]

/-- Evaluating `Code.succ` on `n` returns `n + 1`. -/
@[simp, grind =]
theorem eval_succ (n : ℕ) : Code.succ.eval n = n + 1 := by simp [eval]

/-- Evaluating `Code.left` on `n` returns its left unpairing projection `n.unpair.1`. -/
@[simp, grind =]
theorem eval_left (n : ℕ) : Code.left.eval n = n.unpair.1 := by simp [eval]

/-- Evaluating `Code.right` on `n` returns its right unpairing projection `n.unpair.2`. -/
@[simp, grind =]
theorem eval_right (n : ℕ) : Code.right.eval n = n.unpair.2 := by simp [eval]

/-- Evaluating `Code.pair cf cg` on `n` pairs the evaluations of `cf` and `cg` on `n`. -/
@[simp, grind =]
theorem eval_pair (cf cg : Code) (n : ℕ) :
    (Code.pair cf cg).eval n = Nat.pair (cf.eval n) (cg.eval n) := by simp [eval]

/-- Evaluating `Code.comp cf cg` on `n` evaluates `cf` on the result of evaluating `cg` on `n`. -/
@[simp, grind =]
theorem eval_comp (cf cg : Code) (n : ℕ) :
    (Code.comp cf cg).eval n = cf.eval (cg.eval n) := by simp [eval]

/-- Evaluating `Code.prec cf cg` on `n` performs primitive recursion on `n.unpair.2` with
parameter `n.unpair.1`. -/
@[grind =]
theorem «eval_prec» (cf cg : Code) (n : ℕ) :
    (Code.prec cf cg).eval n =
      n.unpair.2.rec (cf.eval n.unpair.1) fun y IH ↦
        cg.eval (Nat.pair n.unpair.1 (Nat.pair y IH)) := by simp [eval]

/-- Base-case evaluation of `Code.prec cf cg` on `Nat.pair z 0` yields `cf.eval z`. -/
@[simp, grind =]
theorem eval_prec_pair_zero (cf cg : Code) (z : ℕ) :
    (Code.prec cf cg).eval (Nat.pair z 0) = cf.eval z := by simp [eval]

/-- Successor-step evaluation of `Code.prec cf cg` on `Nat.pair z (k + 1)`. -/
@[simp, grind =]
theorem eval_prec_pair_succ (cf cg : Code) (z k : ℕ) :
    (Code.prec cf cg).eval (Nat.pair z (k + 1)) =
      cg.eval (Nat.pair z (Nat.pair k ((Code.prec cf cg).eval (Nat.pair z k)))) := by simp [eval]

/-! ### Syntactic compilers -/

/-- Syntactic constant compiler sending `k : ℕ` to the program code iterating `succ` `k` times on
`zero`. -/
protected def const : ℕ → Code
  | 0 => .zero
  | k + 1 => .comp .succ (Code.const k)

/-- The constant code for `0` is `Code.zero`. -/
@[simp, grind =]
theorem const_zero : Code.const 0 = .zero := by simp [Code.const]

/-- The constant code for `k + 1` composes `Code.succ` with `Code.const k`. -/
@[simp, grind =]
theorem const_succ (k : ℕ) : Code.const (k + 1) = .comp .succ (Code.const k) := by
  simp [Code.const]

/-- Evaluating `Code.const k` on any input `x` yields `k`. -/
@[simp, grind =]
theorem eval_const (k x : ℕ) : (Code.const k).eval x = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- The constant-code compiler `Code.const` is injective. -/
theorem const_injective : Function.Injective Code.const := by
  intro k₁ k₂ h
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => rfl
    | succ _ => simp at h
  | succ k₁ ih =>
    cases k₂ with
    | zero => simp at h
    | succ _ =>
      simp only [const_succ, comp.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

/-- Equality of constant codes `Code.const k₁ = Code.const k₂` reduces to `k₁ = k₂`. -/
@[simp, grind =]
theorem const_inj {k₁ k₂ : ℕ} : Code.const k₁ = Code.const k₂ ↔ k₁ = k₂ :=
  const_injective.eq_iff

/-- Syntactic identity program `.pair .left .right`. -/
protected def id : Code := .pair .left .right

/-- Definitional unfolding of `Code.id`. -/
theorem id_def : Code.id = .pair .left .right := by rfl

/-- Evaluating `Code.id` on `x` returns `x`. -/
@[simp, grind =]
theorem eval_id (x : ℕ) : Code.id.eval x = x := by simp [id_def]

/-- Currying compiler fixing the first paired argument of `c` to `a`. -/
def curry (c : Code) (a : ℕ) : Code := .comp c (.pair (Code.const a) Code.id)

/-- Definitional unfolding of `Code.curry`. -/
theorem curry_def (c : Code) (a : ℕ) : c.curry a = .comp c (.pair (Code.const a) Code.id) := by
  rfl

/-- Evaluating `c.curry a` at `x` equals evaluating `c` at `Nat.pair a x`. -/
@[simp, grind =]
theorem eval_curry (c : Code) (a x : ℕ) : (c.curry a).eval x = c.eval (Nat.pair a x) := by
  simp [curry_def]

/-- The currying compiler `Code.curry` is jointly injective in both arguments. -/
theorem curry_injective : Function.Injective2 Code.curry := by
  intro c₁ c₂ a₁ a₂ h
  simp only [curry_def, comp.injEq, pair.injEq, const_inj, and_true] at h
  exact h

/-- Equality of curried codes `c₁.curry a₁ = c₂.curry a₂` reduces to `c₁ = c₂ ∧ a₁ = a₂`. -/
@[simp, grind =]
theorem curry_inj {c₁ c₂ : Code} {a₁ a₂ : ℕ} :
    c₁.curry a₁ = c₂.curry a₂ ↔ c₁ = c₂ ∧ a₁ = a₂ :=
  curry_injective.eq_iff

/-! ### Canonical syntactic embedding into partial recursive codes and `μ`-freeness -/

/-- Canonical syntactic embedding mapping each constructor of `Nat.Primrec.Code` to the matching
`μ`-free constructor of `Nat.Partrec.Code`. -/
def toPartrecCode : Code → Nat.Partrec.Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair cf cg => .pair cf.toPartrecCode cg.toPartrecCode
  | .comp cf cg => .comp cf.toPartrecCode cg.toPartrecCode
  | .prec cf cg => .prec cf.toPartrecCode cg.toPartrecCode

/-- Embedding `Code.zero` into `Nat.Partrec.Code` yields `Nat.Partrec.Code.zero`. -/
@[simp, grind =]
theorem toPartrecCode_zero : Code.zero.toPartrecCode = .zero := by
  simp [toPartrecCode]

/-- Embedding `Code.succ` into `Nat.Partrec.Code` yields `Nat.Partrec.Code.succ`. -/
@[simp, grind =]
theorem toPartrecCode_succ : Code.succ.toPartrecCode = .succ := by
  simp [toPartrecCode]

/-- Embedding `Code.left` into `Nat.Partrec.Code` yields `Nat.Partrec.Code.left`. -/
@[simp, grind =]
theorem toPartrecCode_left : Code.left.toPartrecCode = .left := by
  simp [toPartrecCode]

/-- Embedding `Code.right` into `Nat.Partrec.Code` yields `Nat.Partrec.Code.right`. -/
@[simp, grind =]
theorem toPartrecCode_right : Code.right.toPartrecCode = .right := by
  simp [toPartrecCode]

/-- Embedding `Code.pair cf cg` commutes with `.pair` in `Nat.Partrec.Code`. -/
@[simp, grind =]
theorem toPartrecCode_pair (cf cg : Code) :
    (Code.pair cf cg).toPartrecCode = .pair cf.toPartrecCode cg.toPartrecCode := by
  simp [toPartrecCode]

/-- Embedding `Code.comp cf cg` commutes with `.comp` in `Nat.Partrec.Code`. -/
@[simp, grind =]
theorem toPartrecCode_comp (cf cg : Code) :
    (Code.comp cf cg).toPartrecCode = .comp cf.toPartrecCode cg.toPartrecCode := by
  simp [toPartrecCode]

/-- Embedding `Code.prec cf cg` commutes with `.prec` in `Nat.Partrec.Code`. -/
@[simp, grind =]
theorem toPartrecCode_prec (cf cg : Code) :
    (Code.prec cf cg).toPartrecCode = .prec cf.toPartrecCode cg.toPartrecCode := by
  simp [toPartrecCode]

/-- The syntactic embedding `Code.toPartrecCode` is injective. -/
theorem toPartrecCode_injective : Function.Injective toPartrecCode := by
  intro c₁
  induction c₁ with
  | zero | succ | left | right => intro c₂ h; cases c₂ <;> first | rfl | cases h
  | pair _ _ ihf ihg =>
    rintro (_ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) h <;> try cases h
    injection h with h₁ h₂
    exact congrArg₂ Code.pair (ihf h₁) (ihg h₂)
  | comp _ _ ihf ihg =>
    rintro (_ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) h <;> try cases h
    injection h with h₁ h₂
    exact congrArg₂ Code.comp (ihf h₁) (ihg h₂)
  | prec _ _ ihf ihg =>
    rintro (_ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) h <;> try cases h
    injection h with h₁ h₂
    exact congrArg₂ Code.prec (ihf h₁) (ihg h₂)

/-- Equality of embedded codes `c₁.toPartrecCode = c₂.toPartrecCode` reduces to `c₁ = c₂`. -/
@[simp, grind =]
theorem toPartrecCode_inj {c₁ c₂ : Code} : c₁.toPartrecCode = c₂.toPartrecCode ↔ c₁ = c₂ :=
  toPartrecCode_injective.eq_iff

/-- Partial recursive evaluation of `c.toPartrecCode` on `n` halts with value `c.eval n`. -/
@[simp, grind =]
theorem eval_toPartrecCode (c : Code) (n : ℕ) :
    c.toPartrecCode.eval n = Part.some (c.eval n) := by
  induction c generalizing n with
  | zero =>
    ext x
    simp [toPartrecCode, eval, Nat.Partrec.Code.eval, pure, PFun.pure]
  | succ | left | right =>
    ext x
    simp [toPartrecCode, eval, Nat.Partrec.Code.eval]
  | pair cf cg ihf ihg =>
    ext x
    simp [toPartrecCode, eval, Nat.Partrec.Code.eval, Seq.seq, ihf, ihg]
  | comp cf cg ihf ihg =>
    rw [toPartrecCode, Nat.Partrec.Code.eval, eval]
    ext x
    change x ∈ (cg.toPartrecCode.eval n).bind (fun b ↦ cf.toPartrecCode.eval b) ↔
      x ∈ Part.some (cf.eval (cg.eval n))
    simp [ihg, ihf]
  | prec cf cg ihf ihg =>
    rw [← Nat.pair_unpair n]
    generalize n.unpair.1 = a, n.unpair.2 = k
    induction k with
    | zero =>
      rw [toPartrecCode_prec, Nat.Partrec.Code.eval_prec_zero, ihf, eval_prec_pair_zero]
    | succ y ih =>
      rw [toPartrecCode_prec, Nat.Partrec.Code.eval_prec_succ, ← toPartrecCode_prec, ih,
        eval_prec_pair_succ]
      ext x
      simp [Part.bind_eq_bind, ihg]

end Code

end Nat.Primrec

namespace Nat.Partrec.Code

/-- Predicate asserting that a partial recursive program code `d : Nat.Partrec.Code` contains no
occurrence of the unbounded minimization constructor `rfind'`. -/
def IsMuFree : Nat.Partrec.Code → Prop
  | .zero | .succ | .left | .right => True
  | .pair cf cg | .comp cf cg | .prec cf cg => cf.IsMuFree ∧ cg.IsMuFree
  | .rfind' _ => False

/-- The constant-zero partial recursive code is `μ`-free. -/
@[simp, grind .]
theorem isMuFree_zero : Nat.Partrec.Code.zero.IsMuFree := by simp [IsMuFree]

/-- The successor partial recursive code is `μ`-free. -/
@[simp, grind .]
theorem isMuFree_succ : Nat.Partrec.Code.succ.IsMuFree := by simp [IsMuFree]

/-- The left-projection partial recursive code is `μ`-free. -/
@[simp, grind .]
theorem isMuFree_left : Nat.Partrec.Code.left.IsMuFree := by simp [IsMuFree]

/-- The right-projection partial recursive code is `μ`-free. -/
@[simp, grind .]
theorem isMuFree_right : Nat.Partrec.Code.right.IsMuFree := by simp [IsMuFree]

/-- A paired partial recursive code is `μ`-free iff both component codes are `μ`-free. -/
@[simp, grind =]
theorem isMuFree_pair_iff {cf cg : Nat.Partrec.Code} :
    (Nat.Partrec.Code.pair cf cg).IsMuFree ↔ cf.IsMuFree ∧ cg.IsMuFree := by simp [IsMuFree]

/-- A composed partial recursive code is `μ`-free iff both component codes are `μ`-free. -/
@[simp, grind =]
theorem isMuFree_comp_iff {cf cg : Nat.Partrec.Code} :
    (Nat.Partrec.Code.comp cf cg).IsMuFree ↔ cf.IsMuFree ∧ cg.IsMuFree := by simp [IsMuFree]

/-- A primitive-recursion partial recursive code is `μ`-free iff both subcodes are `μ`-free. -/
@[simp, grind =]
theorem isMuFree_prec_iff {cf cg : Nat.Partrec.Code} :
    (Nat.Partrec.Code.prec cf cg).IsMuFree ↔ cf.IsMuFree ∧ cg.IsMuFree := by simp [IsMuFree]

/-- No unbounded minimization code `Nat.Partrec.Code.rfind' cf` is `μ`-free. -/
@[simp, grind .]
theorem not_isMuFree_rfind' (cf : Nat.Partrec.Code) : ¬ (Nat.Partrec.Code.rfind' cf).IsMuFree := by
  simp [IsMuFree]

/-- Structural decidability of `Nat.Partrec.Code.IsMuFree`. -/
instance instDecidablePredIsMuFree : DecidablePred IsMuFree := fun d ↦ by
  induction d with
  | zero => exact isTrue isMuFree_zero
  | succ => exact isTrue isMuFree_succ
  | left => exact isTrue isMuFree_left
  | right => exact isTrue isMuFree_right
  | pair _ _ ih₁ ih₂ => rw [isMuFree_pair_iff]; exact @instDecidableAnd _ _ ih₁ ih₂
  | comp _ _ ih₁ ih₂ => rw [isMuFree_comp_iff]; exact @instDecidableAnd _ _ ih₁ ih₂
  | prec _ _ ih₁ ih₂ => rw [isMuFree_prec_iff]; exact @instDecidableAnd _ _ ih₁ ih₂
  | rfind' cf => exact isFalse (not_isMuFree_rfind' cf)

/-- Non-vacuity witness: there exists a partial recursive code that is `μ`-free. -/
theorem exists_isMuFree : ∃ d : Nat.Partrec.Code, d.IsMuFree := ⟨.zero, isMuFree_zero⟩

/-- Non-tautology witness: there exists a partial recursive code that is not `μ`-free. -/
theorem exists_not_isMuFree : ∃ d : Nat.Partrec.Code, ¬ d.IsMuFree :=
  ⟨.rfind' .zero, not_isMuFree_rfind' .zero⟩

end Nat.Partrec.Code

namespace Nat.Primrec.Code

/-- Every embedded primitive recursive code is `μ`-free. -/
@[simp, grind .]
theorem isMuFree_toPartrecCode (c : Code) : c.toPartrecCode.IsMuFree := by
  induction c <;> simp [*]

/-- The range of `Code.toPartrecCode` is precisely the set of `μ`-free codes in
`Nat.Partrec.Code`. -/
theorem range_toPartrecCode_eq_setOf_isMuFree :
    Set.range toPartrecCode = {d : Nat.Partrec.Code | d.IsMuFree} := by
  ext d
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ isMuFree_toPartrecCode c, fun hd ↦ ?_⟩
  induction d with
  | zero => exact ⟨.zero, toPartrecCode_zero⟩
  | succ => exact ⟨.succ, toPartrecCode_succ⟩
  | left => exact ⟨.left, toPartrecCode_left⟩
  | right => exact ⟨.right, toPartrecCode_right⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨c₁, rfl⟩ := ih₁ hd.1; obtain ⟨c₂, rfl⟩ := ih₂ hd.2
    exact ⟨.pair c₁ c₂, toPartrecCode_pair c₁ c₂⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨c₁, rfl⟩ := ih₁ hd.1; obtain ⟨c₂, rfl⟩ := ih₂ hd.2
    exact ⟨.comp c₁ c₂, toPartrecCode_comp c₁ c₂⟩
  | prec _ _ ih₁ ih₂ =>
    obtain ⟨c₁, rfl⟩ := ih₁ hd.1; obtain ⟨c₂, rfl⟩ := ih₂ hd.2
    exact ⟨.prec c₁ c₂, toPartrecCode_prec c₁ c₂⟩
  | rfind' cf => exact False.elim (Nat.Partrec.Code.not_isMuFree_rfind' cf hd)

/-! ### Explicit Gödel bijection and subcode bounds -/

/-- Explicit Gödel numbering `Code → ℕ` sending `zero, succ, left, right` to `0, 1, 2, 3` and
`pair c₁ c₂`, `comp c₁ c₂`, `prec c₁ c₂` to `3 * p + 4`, `3 * p + 5`, `3 * p + 6` where
`p = Nat.pair (encodeCode c₁) (encodeCode c₂)`. -/
def encodeCode : Code → ℕ
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .pair c₁ c₂ => 3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 4
  | .comp c₁ c₂ => 3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 5
  | .prec c₁ c₂ => 3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 6

/-- The Gödel number of `Code.zero` is `0`. -/
@[simp, grind =]
theorem encodeCode_zero : encodeCode .zero = 0 := by simp [encodeCode]

/-- The Gödel number of `Code.succ` is `1`. -/
@[simp, grind =]
theorem encodeCode_succ : encodeCode .succ = 1 := by simp [encodeCode]

/-- The Gödel number of `Code.left` is `2`. -/
@[simp, grind =]
theorem encodeCode_left : encodeCode .left = 2 := by simp [encodeCode]

/-- The Gödel number of `Code.right` is `3`. -/
@[simp, grind =]
theorem encodeCode_right : encodeCode .right = 3 := by simp [encodeCode]

/-- The Gödel number of `Code.pair c₁ c₂` is `3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 4`. -/
@[simp, grind =]
theorem encodeCode_pair (c₁ c₂ : Code) :
    encodeCode (.pair c₁ c₂) = 3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 4 := by
  simp [encodeCode]

/-- The Gödel number of `Code.comp c₁ c₂` is `3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 5`. -/
@[simp, grind =]
theorem encodeCode_comp (c₁ c₂ : Code) :
    encodeCode (.comp c₁ c₂) = 3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 5 := by
  simp [encodeCode]

/-- The Gödel number of `Code.prec c₁ c₂` is `3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 6`. -/
@[simp, grind =]
theorem encodeCode_prec (c₁ c₂ : Code) :
    encodeCode (.prec c₁ c₂) = 3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 6 := by
  simp [encodeCode]

/-- Explicit inverse Gödel decoder `ℕ → Code` for `Code.encodeCode`. -/
def ofNatCode : ℕ → Code
  | 0 => .zero
  | 1 => .succ
  | 2 => .left
  | 3 => .right
  | m + 4 =>
    let q := m / 3
    have hq : q < m + 4 := by omega
    have _hq1 : q.unpair.1 < m + 4 := (Nat.unpair_left_le q).trans_lt hq
    have _hq2 : q.unpair.2 < m + 4 := (Nat.unpair_right_le q).trans_lt hq
    match m % 3 with
    | 0 => .pair (ofNatCode q.unpair.1) (ofNatCode q.unpair.2)
    | 1 => .comp (ofNatCode q.unpair.1) (ofNatCode q.unpair.2)
    | _ => .prec (ofNatCode q.unpair.1) (ofNatCode q.unpair.2)

/-- Decoding the Gödel number of any primitive recursive code `c` recovers `c`. -/
@[simp, grind =]
theorem ofNatCode_encodeCode (c : Code) : ofNatCode (encodeCode c) = c := by
  induction c with
  | zero | succ | left | right => simp [ofNatCode]
  | pair _ _ ih₁ ih₂ => simp [ofNatCode, ih₁, ih₂]
  | comp c₁ c₂ ih₁ ih₂ =>
    rw [encodeCode_comp]
    change ofNatCode ((3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 1) + 4) = .comp c₁ c₂
    rw [ofNatCode]
    have hdiv : (3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 1) / 3 =
        Nat.pair (encodeCode c₁) (encodeCode c₂) := by omega
    have hmod : (3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 1) % 3 = 1 := by omega
    simp [hmod, hdiv, ih₁, ih₂]
  | prec c₁ c₂ ih₁ ih₂ =>
    rw [encodeCode_prec]
    change ofNatCode ((3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 2) + 4) = .prec c₁ c₂
    rw [ofNatCode]
    have hdiv : (3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 2) / 3 =
        Nat.pair (encodeCode c₁) (encodeCode c₂) := by omega
    have hmod : (3 * Nat.pair (encodeCode c₁) (encodeCode c₂) + 2) % 3 = 2 := by omega
    simp [hmod, hdiv, ih₁, ih₂]

/-- Encoding the decoded primitive recursive code `ofNatCode e` recovers `e`. -/
@[simp, grind =]
theorem encodeCode_ofNatCode : ∀ e, encodeCode (ofNatCode e) = e
  | 0 | 1 | 2 | 3 => by simp [ofNatCode]
  | m + 4 => by
    have hq : m / 3 < m + 4 := by omega
    have _hq1 : (m / 3).unpair.1 < m + 4 := (Nat.unpair_left_le _).trans_lt hq
    have _hq2 : (m / 3).unpair.2 < m + 4 := (Nat.unpair_right_le _).trans_lt hq
    have ih₁ := encodeCode_ofNatCode (m / 3).unpair.1
    have ih₂ := encodeCode_ofNatCode (m / 3).unpair.2
    rw [ofNatCode]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;>
      simp only [h, encodeCode, ih₁, ih₂, Nat.pair_unpair] <;> omega

/-- Explicit Gödel equivalence `Code ≃ ℕ` formed by `encodeCode` and `ofNatCode`. -/
def equivNat : Code ≃ ℕ where
  toFun := encodeCode
  invFun := ofNatCode
  left_inv := ofNatCode_encodeCode
  right_inv := encodeCode_ofNatCode

/-- The forward map of `Code.equivNat` is `Code.encodeCode`. -/
@[simp, grind =]
theorem equivNat_apply (c : Code) : equivNat c = encodeCode c := by rfl

/-- The inverse map of `Code.equivNat` is `Code.ofNatCode`. -/
@[simp, grind =]
theorem equivNat_symm_apply (e : ℕ) : equivNat.symm e = ofNatCode e := by rfl

/-- Effective denumerability of `Nat.Primrec.Code` via `Code.equivNat`. -/
instance instDenumerable : Denumerable Code := Denumerable.mk' equivNat

/-- The `Encodable.encode` map on `Nat.Primrec.Code` equals `Code.encodeCode`. -/
theorem encode_eq_encodeCode : (encode : Code → ℕ) = encodeCode := by rfl

/-- The `Denumerable.ofNat` decoder on `Nat.Primrec.Code` equals `Code.ofNatCode`. -/
theorem ofNat_eq_ofNatCode : ofNat Code = ofNatCode := by rfl

/-- Both subcodes of `Code.pair cf cg` have strictly smaller Gödel numbers. -/
theorem encode_lt_pair (cf cg : Code) :
    encode cf < encode (pair cf cg) ∧ encode cg < encode (pair cf cg) := by
  have h₁ := Nat.left_le_pair (encodeCode cf) (encodeCode cg)
  have h₂ := Nat.right_le_pair (encodeCode cf) (encodeCode cg)
  simp only [encode_eq_encodeCode, encodeCode_pair]
  omega

/-- Both subcodes of `Code.comp cf cg` have strictly smaller Gödel numbers. -/
theorem encode_lt_comp (cf cg : Code) :
    encode cf < encode (comp cf cg) ∧ encode cg < encode (comp cf cg) := by
  have h₁ := Nat.left_le_pair (encodeCode cf) (encodeCode cg)
  have h₂ := Nat.right_le_pair (encodeCode cf) (encodeCode cg)
  simp only [encode_eq_encodeCode, encodeCode_comp]
  omega

/-- Both subcodes of `Code.prec cf cg` have strictly smaller Gödel numbers. -/
theorem encode_lt_prec (cf cg : Code) :
    encode cf < encode (prec cf cg) ∧ encode cg < encode (prec cf cg) := by
  have h₁ := Nat.left_le_pair (encodeCode cf) (encodeCode cg)
  have h₂ := Nat.right_le_pair (encodeCode cf) (encodeCode cg)
  simp only [encode_eq_encodeCode, encodeCode_prec]
  omega

end Nat.Primrec.Code

/-! ### Primitive recursiveness of syntax operations and structural recursion -/

section

open _root_.Primrec

namespace Nat.Primrec.Code

private theorem primrec_three_mul_pair :
    Primrec fun p : ℕ × ℕ ↦ 3 * Nat.pair (encode (ofNat Code p.1)) (encode (ofNat Code p.2)) :=
  nat_mul.comp (_root_.Primrec.const 3) <|
    Primrec₂.natPair.comp
      (encode_iff.2 <| (_root_.Primrec.ofNat Code).comp fst)
      (encode_iff.2 <| (_root_.Primrec.ofNat Code).comp snd)

/-- The pairing constructor `Code.pair` is binary primitive recursive. -/
theorem primrec₂_pair : Primrec₂ Code.pair :=
  Primrec₂.ofNat_iff.2 <| Primrec₂.encode_iff.1 <|
    nat_add.comp primrec_three_mul_pair (_root_.Primrec.const 4)

/-- The composition constructor `Code.comp` is binary primitive recursive. -/
theorem primrec₂_comp : Primrec₂ Code.comp :=
  Primrec₂.ofNat_iff.2 <| Primrec₂.encode_iff.1 <|
    nat_add.comp primrec_three_mul_pair (_root_.Primrec.const 5)

/-- The primitive recursion constructor `Code.prec` is binary primitive recursive. -/
theorem primrec₂_prec : Primrec₂ Code.prec :=
  Primrec₂.ofNat_iff.2 <| Primrec₂.encode_iff.1 <|
    nat_add.comp primrec_three_mul_pair (_root_.Primrec.const 6)

private theorem primrec_recOn' {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Code} (hc : Primrec c) {z s l r : α → σ}
    (hz : Primrec z) (hs : Primrec s) (hl : Primrec l) (hr : Primrec r)
    {pr co pc : α → Code × Code × σ × σ → σ}
    (hpr : Primrec₂ pr) (hco : Primrec₂ co) (hpc : Primrec₂ pc) :
    let PR (a) cf cg hf hg := pr a (cf, cg, hf, hg)
    let CO (a) cf cg hf hg := co a (cf, cg, hf, hg)
    let PC (a) cf cg hf hg := pc a (cf, cg, hf, hg)
    let F (a : α) (c : Code) : σ :=
      Code.recOn c (z a) (s a) (l a) (r a) (PR a) (CO a) (PC a)
    Primrec fun a ↦ F a (c a) := by
  intro PR CO PC F
  let G₁ : (α × List σ) × ℕ × ℕ → Option σ := fun p ↦
    let a := p.1.1; let IH := p.1.2; let m := p.2.1; let q := p.2.2
    IH[q.unpair.1]?.bind fun s₁ ↦
    IH[q.unpair.2]?.map fun s₂ ↦
    let args := (ofNat Code q.unpair.1, ofNat Code q.unpair.2, s₁, s₂)
    if m % 3 = 0 then pr a args else if m % 3 = 1 then co a args else pc a args
  have hG₁ : Primrec G₁ :=
    option_bind
      (list_getElem?.comp (snd.comp fst) (fst.comp <| _root_.Primrec.unpair.comp (snd.comp snd))) <|
      .mk <|
    option_map
      ((list_getElem?.comp (snd.comp fst)
        (snd.comp <| _root_.Primrec.unpair.comp (snd.comp snd))).comp fst) <| .mk <|
    have ha : Primrec fun p : (((α × List σ) × ℕ × ℕ) × σ) × σ ↦ p.1.1.1.1 :=
      fst.comp (fst.comp <| fst.comp fst)
    have hm : Primrec fun p : (((α × List σ) × ℕ × ℕ) × σ) × σ ↦ p.1.1.2.1 :=
      fst.comp (snd.comp <| fst.comp fst)
    have hq : Primrec fun p : (((α × List σ) × ℕ × ℕ) × σ) × σ ↦ p.1.1.2.2 :=
      snd.comp (snd.comp <| fst.comp fst)
    have hq₁ := fst.comp (_root_.Primrec.unpair.comp hq)
    have hq₂ := snd.comp (_root_.Primrec.unpair.comp hq)
    have hs₁ : Primrec fun p : (((α × List σ) × ℕ × ℕ) × σ) × σ ↦ p.1.2 := snd.comp fst
    have hs₂ : Primrec fun p : (((α × List σ) × ℕ × ℕ) × σ) × σ ↦ p.2 := snd
    have hargs := ((_root_.Primrec.ofNat Code).comp hq₁).pair <|
      ((_root_.Primrec.ofNat Code).comp hq₂).pair <| hs₁.pair hs₂
    have hmod := nat_mod.comp hm (_root_.Primrec.const 3)
    _root_.Primrec.ite (_root_.Primrec.eq.comp hmod (_root_.Primrec.const 0)) (hpr.comp ha hargs)
      (_root_.Primrec.ite (_root_.Primrec.eq.comp hmod (_root_.Primrec.const 1))
        (hco.comp ha hargs) (hpc.comp ha hargs))
  let G : α → List σ → Option σ := fun a IH ↦
    IH.length.casesOn (some (z a)) fun m ↦
    m.casesOn (some (s a)) fun m ↦
    m.casesOn (some (l a)) fun m ↦
    m.casesOn (some (r a)) fun m ↦
    G₁ ((a, IH), m, m / 3)
  have hG : Primrec₂ G := .mk <|
    nat_casesOn (list_length.comp snd) (option_some_iff.2 (hz.comp fst)) <| .mk <|
    nat_casesOn snd (option_some_iff.2 (hs.comp (fst.comp fst))) <| .mk <|
    nat_casesOn snd (option_some_iff.2 (hl.comp (fst.comp <| fst.comp fst))) <| .mk <|
    nat_casesOn snd (option_some_iff.2 (hr.comp (fst.comp <| fst.comp <| fst.comp fst))) <| .mk <|
    hG₁.comp <|
      ((fst.pair snd).comp <| fst.comp <| fst.comp <| fst.comp fst).pair <|
      snd.pair <| nat_div.comp snd (_root_.Primrec.const 3)
  refine (nat_strong_rec (fun a e ↦ F a (ofNat Code e)) hG fun a e ↦ ?_)
    |>.comp .id (encode_iff.2 hc) |>.of_eq fun a ↦ by simp
  iterate 4 rcases e with - | e; · simp [ofNat_eq_ofNatCode, ofNatCode]; rfl
  simp only [G, List.length_map, List.length_range]
  let q := e / 3
  change G₁ ((a, (List.range (e + 4)).map fun n ↦ F a (ofNat Code n)), e, q) =
    some (F a (ofNat Code (e + 4)))
  have hq : q < e + 4 := by omega
  have hq1 : q.unpair.1 < e + 4 := (Nat.unpair_left_le q).trans_lt hq
  have hq2 : q.unpair.2 < e + 4 := (Nat.unpair_right_le q).trans_lt hq
  simp only [G₁, List.getElem?_map, List.getElem?_range hq1, List.getElem?_range hq2,
    Option.map_some, Option.bind_some]
  rw [ofNat_eq_ofNatCode, ofNatCode]
  rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with h | h | h <;>
    simp [q, h] <;> rfl

/-- Structural recursion on `Nat.Primrec.Code` is primitive recursive uniformly in a
`Primcodable` parameter `a : α`. -/
theorem primrec_recOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Code} (hc : Primrec c) {z s l r : α → σ}
    (hz : Primrec z) (hs : Primrec s) (hl : Primrec l) (hr : Primrec r)
    {pr co pc : α → Code → Code → σ → σ → σ}
    (hpr : Primrec fun a : α × Code × Code × σ × σ ↦ pr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    (hco : Primrec fun a : α × Code × Code × σ × σ ↦ co a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    (hpc : Primrec fun a : α × Code × Code × σ × σ ↦ pc a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :
    let F (a : α) (c : Code) : σ :=
      Code.recOn c (z a) (s a) (l a) (r a) (pr a) (co a) (pc a)
    Primrec fun a ↦ F a (c a) :=
  primrec_recOn' hc hz hs hl hr
    (pr := fun a b ↦ pr a b.1 b.2.1 b.2.2.1 b.2.2.2) (.mk hpr)
    (co := fun a b ↦ co a b.1 b.2.1 b.2.2.1 b.2.2.2) (.mk hco)
    (pc := fun a b ↦ pc a b.1 b.2.1 b.2.2.1 b.2.2.2) (.mk hpc)

/-- The constant-code compiler `Code.const` is primitive recursive. -/
theorem primrec_const : Primrec Code.const :=
  (_root_.Primrec.id.nat_iterate (_root_.Primrec.const .zero)
    (primrec₂_comp.comp (_root_.Primrec.const .succ) snd).to₂).of_eq fun k ↦ by
    simp only [id_eq]
    induction k with
    | zero => rfl
    | succ k ih => simp [Code.const, Function.iterate_succ', -Function.iterate_succ, ih]

/-- The currying compiler `Code.curry` is binary primitive recursive. -/
theorem primrec₂_curry : Primrec₂ Code.curry :=
  primrec₂_comp.comp fst <|
    primrec₂_pair.comp (primrec_const.comp snd) (_root_.Primrec.const Code.id)

/-- The syntactic embedding `Code.toPartrecCode` is primitive recursive. -/
theorem primrec_toPartrecCode : Primrec toPartrecCode := by
  have hbin {f : Nat.Partrec.Code → Nat.Partrec.Code → Nat.Partrec.Code} (hf : Primrec₂ f) :
      Primrec fun a : Code × Code × Code × Nat.Partrec.Code × Nat.Partrec.Code ↦
        f a.2.2.2.1 a.2.2.2.2 :=
    hf.comp (fst.comp <| snd.comp <| snd.comp snd) (snd.comp <| snd.comp <| snd.comp snd)
  refine (primrec_recOn (c := _root_.id) _root_.Primrec.id
    (_root_.Primrec.const Nat.Partrec.Code.zero)
    (_root_.Primrec.const Nat.Partrec.Code.succ)
    (_root_.Primrec.const Nat.Partrec.Code.left)
    (_root_.Primrec.const Nat.Partrec.Code.right)
    (pr := fun _ _ _ ↦ .pair) (hbin Nat.Partrec.Code.primrec₂_pair)
    (co := fun _ _ _ ↦ .comp) (hbin Nat.Partrec.Code.primrec₂_comp)
    (pc := fun _ _ _ ↦ .prec) (hbin Nat.Partrec.Code.primrec₂_prec)).of_eq fun c ↦ ?_
  induction c <;> simp_all

end Nat.Primrec.Code

namespace Nat.Partrec.Code

/-- The `μ`-free syntactic predicate `Nat.Partrec.Code.IsMuFree` is primitive recursive. -/
theorem primrecPred_isMuFree : PrimrecPred IsMuFree := by
  have hbin :
      Primrec fun a : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × Bool × Bool ↦
        (a.2.2.2.1 && a.2.2.2.2) :=
    _root_.Primrec.and.comp (fst.comp <| snd.comp <| snd.comp snd)
      (snd.comp <| snd.comp <| snd.comp snd)
  refine _root_.Primrec.primrecPred ?_
  refine (Nat.Partrec.Code.primrec_recOn (c := _root_.id) _root_.Primrec.id
    (_root_.Primrec.const true)
    (_root_.Primrec.const true)
    (_root_.Primrec.const true)
    (_root_.Primrec.const true)
    (pr := fun _ _ _ b₁ b₂ ↦ b₁ && b₂) hbin
    (co := fun _ _ _ b₁ b₂ ↦ b₁ && b₂) hbin
    (pc := fun _ _ _ b₁ b₂ ↦ b₁ && b₂) hbin
    (rf := fun _ _ _ ↦ false) (_root_.Primrec.const false)).of_eq fun d ↦ ?_
  induction d <;> simp_all

end Nat.Partrec.Code

end

/-! ### Adequacy and the primitive recursive `s`-`m`-`n` theorem -/

namespace Nat.Primrec.Code

/-- For every code `c : Nat.Primrec.Code`, its total semantics `c.eval` satisfies `Nat.Primrec`. -/
theorem nat_primrec_eval (c : Code) : Nat.Primrec c.eval := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | pair _ _ ihf ihg => exact ihf.pair ihg
  | comp _ _ ihf ihg => exact ihf.comp ihg
  | prec _ _ ihf ihg => exact ihf.prec ihg

/-- For every code `c : Nat.Primrec.Code`, its total semantics `c.eval` is primitive recursive. -/
theorem primrec_eval (c : Code) : Primrec c.eval :=
  _root_.Primrec.nat_iff.2 (nat_primrec_eval c)

/-- **Adequacy for `Nat.Primrec`**: a unary function `f : ℕ → ℕ` satisfies `Nat.Primrec f` if and
only if it is the total evaluation `c.eval` of some code `c : Nat.Primrec.Code`. -/
theorem exists_code {f : ℕ → ℕ} : Nat.Primrec f ↔ ∃ c : Code, c.eval = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · induction hf with
    | zero => exact ⟨.zero, funext eval_zero⟩
    | succ => exact ⟨.succ, funext eval_succ⟩
    | left => exact ⟨.left, funext eval_left⟩
    | right => exact ⟨.right, funext eval_right⟩
    | pair _ _ ihf ihg =>
      obtain ⟨cf, rfl⟩ := ihf; obtain ⟨cg, rfl⟩ := ihg
      exact ⟨.pair cf cg, funext (eval_pair cf cg)⟩
    | comp _ _ ihf ihg =>
      obtain ⟨cf, rfl⟩ := ihf; obtain ⟨cg, rfl⟩ := ihg
      exact ⟨.comp cf cg, funext (eval_comp cf cg)⟩
    | prec _ _ ihf ihg =>
      obtain ⟨cf, rfl⟩ := ihf; obtain ⟨cg, rfl⟩ := ihg
      exact ⟨.prec cf cg, funext («eval_prec» cf cg)⟩
  · rintro ⟨c, rfl⟩
    exact nat_primrec_eval c

/-- **Adequacy for `Primrec`**: a unary function `f : ℕ → ℕ` is primitive recursive if and only if
it is the total evaluation `c.eval` of some code `c : Nat.Primrec.Code`. -/
theorem exists_code_primrec {f : ℕ → ℕ} : Primrec f ↔ ∃ c : Code, c.eval = f :=
  _root_.Primrec.nat_iff.trans exists_code

/-- **Primitive recursive $s$-$m$-$n$ theorem**: there exists a jointly injective binary primitive
recursive compiler `s : Code → ℕ → Code` such that `(s c a).eval x = c.eval (Nat.pair a x)` for
all `c`, `a`, and `x`. -/
theorem smn :
    ∃ s : Code → ℕ → Code,
      Primrec₂ s ∧ Function.Injective2 s ∧ ∀ c a x, (s c a).eval x = c.eval (Nat.pair a x) :=
  ⟨curry, primrec₂_curry, curry_injective, eval_curry⟩

/-! ### Universal primitive recursive evaluation and diagonalization -/

/-- Numerically indexed universal primitive recursive evaluator `(ofNatCode e).eval n`. -/
def evalNat (e n : ℕ) : ℕ := (ofNatCode e).eval n

/-- Pointwise evaluation equation for `Code.evalNat`: `evalNat e n = (ofNatCode e).eval n`. -/
@[simp, grind =]
theorem evalNat_apply (e n : ℕ) : evalNat e n = (ofNatCode e).eval n := by rfl

/-- Diagonal successor function `n ↦ evalNat n n + 1` escaping `Primrec`. -/
def diagSucc (n : ℕ) : ℕ := evalNat n n + 1

/-- Definitional unfolding of `Code.diagSucc` in terms of `Code.evalNat`. -/
theorem diagSucc_def (n : ℕ) : diagSucc n = evalNat n n + 1 := by rfl

/-- Pointwise evaluation equation for `Code.diagSucc`: `diagSucc n = (ofNatCode n).eval n + 1`. -/
@[simp, grind =]
theorem diagSucc_apply (n : ℕ) : diagSucc n = (ofNatCode n).eval n + 1 := by rfl

/-- The universal primitive recursive evaluator `Code.eval` is binary total computable. -/
theorem computable₂_eval : Computable₂ eval :=
  Computable₂.mk <|
    _root_.Partrec.of_eq_tot
      (Nat.Partrec.Code.eval_part.comp (primrec_toPartrecCode.to_comp.comp Computable.fst)
        Computable.snd)
      fun p ↦ by simp [Part.mem_some_iff]

/-- The numerically indexed universal evaluator `Code.evalNat` is binary total computable. -/
theorem computable₂_evalNat : Computable₂ evalNat :=
  computable₂_eval.comp₂
    ((_root_.Primrec.ofNat Code).to_comp.comp Computable.fst)
    Computable.snd

/-- The diagonal function `Code.diagSucc` is unary total computable. -/
theorem computable_diagSucc : Computable diagSucc :=
  Computable.succ.comp (computable₂_evalNat.comp Computable.id Computable.id)

/-- **Fixed-point-free diagonalization**: for every function `g : ℕ → ℕ` without fixed points
(`∀ y, g y ≠ y`), the diagonalized map `n ↦ g (evalNat n n)` is not primitive recursive. -/
theorem not_primrec_diag_comp {g : ℕ → ℕ} (hg : ∀ y, g y ≠ y) :
    ¬ Primrec fun n ↦ g (evalNat n n) := by
  intro hprim
  obtain ⟨c, hc⟩ := exists_code_primrec.1 hprim
  let e := encodeCode c
  have hfix : g (evalNat e e) = evalNat e e := by
    simpa [e, evalNat_apply] using (congrFun hc e).symm
  exact hg (evalNat e e) hfix

/-- The diagonal successor function `Code.diagSucc` is not primitive recursive. -/
theorem not_primrec_diagSucc : ¬ Primrec diagSucc :=
  not_primrec_diag_comp (g := Nat.succ) Nat.succ_ne_self

/-- The diagonal successor function `Code.diagSucc` does not satisfy `Nat.Primrec`. -/
theorem not_nat_primrec_diagSucc : ¬ Nat.Primrec diagSucc := fun h ↦
  not_primrec_diagSucc (_root_.Primrec.nat_iff.2 h)

/-- The numerically indexed universal evaluator `Code.evalNat` is not binary primitive recursive. -/
theorem not_primrec₂_evalNat : ¬ Primrec₂ evalNat := fun h ↦
  not_primrec_diagSucc (_root_.Primrec.succ.comp (h.comp _root_.Primrec.id _root_.Primrec.id))

/-- The universal primitive recursive evaluator `Code.eval` is not binary primitive recursive. -/
theorem not_primrec₂_eval : ¬ Primrec₂ eval := fun h ↦
  not_primrec₂_evalNat <|
    h.comp₂ ((_root_.Primrec.ofNat Code).comp _root_.Primrec.fst) _root_.Primrec.snd

/-- There exists a unary total computable function `ℕ → ℕ` that is not primitive recursive. -/
theorem exists_computable_and_not_primrec : ∃ f : ℕ → ℕ, Computable f ∧ ¬ Primrec f :=
  ⟨diagSucc, computable_diagSucc, not_primrec_diagSucc⟩

/-- The class of unary primitive recursive functions is strictly contained in the class of unary
total computable functions on `ℕ`. -/
theorem ssubset_computable_of_primrec :
    {f : ℕ → ℕ | Primrec f} ⊂ {f : ℕ → ℕ | Computable f} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun f hf ↦ hf.to_comp, ?_⟩
  intro heq
  have hmem : diagSucc ∈ {f : ℕ → ℕ | Computable f} := computable_diagSucc
  rw [← heq] at hmem
  exact not_primrec_diagSucc hmem

end Nat.Primrec.Code
