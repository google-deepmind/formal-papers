/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Int.Interval
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cooper Quantifier Elimination and Discrete Multivariate Summation

Formalizes integer linear arithmetic syntax and semantics over `ℤ`, Cooper's 1D and full
quantifier elimination (`FirstOrder.Presburger.IntQFFormula.elimLast`,
`FirstOrder.Presburger.IntPresFormula.elimQuantifiers`) preserving `ℕ`-semantics for
`FirstOrder.Language.presburger`, and discrete polynomial antiderivatives via descending
Pochhammer polynomials (`FirstOrder.Presburger.discreteAntiDeriv`,
`FirstOrder.Presburger.mvPolyToPolyLast`, `FirstOrder.Presburger.sumPolyLast`). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `FirstOrder.Presburger.IntAffExpr`, `FirstOrder.Presburger.IntAffAtom`,
  `FirstOrder.Presburger.IntQFFormula`, `FirstOrder.Presburger.IntPresFormula`: integer affine
  expressions, divisibility and inequality atoms, quantifier-free NNF formulas, and full Presburger
  formulas with `FirstOrder.Presburger.IntPresFormula.ofPresburgerBoundedFormula` and
  `FirstOrder.Presburger.IntPresFormula.ofPresburgerFormula`.
* `FirstOrder.Presburger.IntQFFormula.lcmPos`, `FirstOrder.Presburger.IntQFFormula.scaleVar`,
  `FirstOrder.Presburger.IntQFFormula.isUnitLastCoeff`,
  `FirstOrder.Presburger.IntQFFormula.elimLastUnit`,
  `FirstOrder.Presburger.IntQFFormula.elimLast`,
  `FirstOrder.Presburger.IntPresFormula.elimQuantifiers`: variable scaling, unit-coefficient
  normalization, and Cooper's quantifier elimination procedure.
* `FirstOrder.Presburger.discreteAntiDeriv`, `FirstOrder.Presburger.mvPolyToPolyLast`,
  `FirstOrder.Presburger.sumPolyLast`: discrete antiderivatives via descending Pochhammer
  polynomials and `MvPolynomial` summation over affine integer intervals.

## Main results

* `FirstOrder.Presburger.IntQFFormula.isUnitLastCoeff_scaleFormula`,
  `FirstOrder.Presburger.IntQFFormula.isUnitLastCoeff_scaleVar`,
  `FirstOrder.Presburger.IntQFFormula.scaleFormula_eval`,
  `FirstOrder.Presburger.IntQFFormula.dvdModuli_pos`: scaling correctness and modulus positivity.
* `FirstOrder.Presburger.IntQFFormula.eval_elimLast`,
  `FirstOrder.Presburger.eval_elimQuantifiers`,
  `FirstOrder.Presburger.eval_elimQuantifiers_ofPresburgerBoundedFormula`,
  `FirstOrder.Presburger.eval_elimQuantifiers_ofPresburgerFormula`,
  `FirstOrder.Presburger.IntQFFormula.decideEval_eq_true`: soundness of Cooper quantifier
  elimination over `ℤ` and `ℕ` and decidability of quantifier-free formulas.
* `FirstOrder.Presburger.discreteAntiDeriv_comp_X_add_one_sub`,
  `FirstOrder.Presburger.discreteAntiDeriv_eval_sub_eq_sum`,
  `FirstOrder.Presburger.eval_sumPolyLast`: discrete telescoping and affine interval summation for
  multivariate polynomials.

## References

* D. C. Cooper, *Theorem proving in arithmetic without multiplication*, Machine Intelligence 7
  (1972), 91–99.
* K. Woods, *Presburger arithmetic, rational generating functions, and quasi-polynomials*, Journal
  of Symbolic Logic 80 (2015), no. 2, 433–449, `doi:10.1017/jsl.2015.4`.
* D. Marker, *Model Theory: An Introduction*, Springer, 2002, ISBN `9780387989600`.
* H. B. Enderton, *A Mathematical Introduction to Logic*, Elsevier, 2001,
  `doi:10.1016/c2009-0-22107-6`.
* Christoph Haase, Jakub Różycki, *On the Expressiveness of Büchi Arithmetic*, arXiv:2010.12892
  (2020) (source licensed under CC BY 4.0).

## Tags

Presburger arithmetic, Cooper quantifier elimination, integer linear arithmetic,
discrete antiderivatives, Pochhammer polynomials
-/

public section

open Finset Polynomial

namespace FirstOrder.Presburger

/-! ### 1. Integer Affine Expressions, Atoms, and Quantifier-Free Formulas -/

/-- An integer affine expression in `n` variables, representing `const + ∑ i, coeff i * x i`. -/
@[ext]
structure IntAffExpr (n : ℕ) where
  /-- Constant integer term. -/
  const : ℤ
  /-- Vector of integer coefficients. -/
  coeff : Fin n → ℤ

@[expose] section
deriving instance DecidableEq for IntAffExpr
end

namespace IntAffExpr

variable {m n : ℕ}

/-- Evaluation of an `IntAffExpr n` at an integer vector `x : Fin n → ℤ`. -/
@[expose] def eval (e : IntAffExpr n) (x : Fin n → ℤ) : ℤ :=
  e.const + ∑ i : Fin n, e.coeff i * x i

/-- Unfolding definition of `IntAffExpr.eval`. -/
theorem eval_def (e : IntAffExpr n) (x : Fin n → ℤ) :
    e.eval x = e.const + ∑ i : Fin n, e.coeff i * x i := rfl

/-- Constant integer affine expression `c`. -/
@[expose] def constExpr (c : ℤ) : IntAffExpr n := ⟨c, 0⟩

/-- Unfolding definition of `IntAffExpr.constExpr`. -/
theorem constExpr_def (c : ℤ) : (constExpr c : IntAffExpr n) = ⟨c, 0⟩ := rfl

/-- Coordinate variable expression `x_i`. -/
@[expose] def var (i : Fin n) : IntAffExpr n := ⟨0, Pi.single i 1⟩

/-- Unfolding definition of `IntAffExpr.var`. -/
theorem var_def (i : Fin n) : (var i : IntAffExpr n) = ⟨0, Pi.single i 1⟩ := rfl

instance : Zero (IntAffExpr n) := ⟨⟨0, 0⟩⟩

instance : Add (IntAffExpr n) := ⟨fun e₁ e₂ ↦ ⟨e₁.const + e₂.const, e₁.coeff + e₂.coeff⟩⟩

instance : Neg (IntAffExpr n) := ⟨fun e ↦ ⟨-e.const, -e.coeff⟩⟩

instance : Sub (IntAffExpr n) := ⟨fun e₁ e₂ ↦ ⟨e₁.const - e₂.const, e₁.coeff - e₂.coeff⟩⟩

instance : SMul ℤ (IntAffExpr n) := ⟨fun c e ↦ ⟨c * e.const, fun i ↦ c * e.coeff i⟩⟩

/-- Coefficient vector of a sum of integer affine expressions. -/
@[simp] theorem add_coeff (e₁ e₂ : IntAffExpr n) : (e₁ + e₂).coeff = e₁.coeff + e₂.coeff := rfl

/-- Coefficient vector of a scalar multiple of an integer affine expression. -/
@[simp] theorem smul_coeff (c : ℤ) (e : IntAffExpr n) : (c • e).coeff = fun i ↦ c * e.coeff i := rfl

/-- Evaluation of the zero affine expression. -/
@[simp] theorem eval_zero (x : Fin n → ℤ) : (0 : IntAffExpr n).eval x = 0 := by
  change 0 + ∑ i : Fin n, (0 : ℤ) * x i = 0; simp

/-- Evaluation of a constant affine expression. -/
@[simp] theorem eval_constExpr (c : ℤ) (x : Fin n → ℤ) :
    (constExpr c : IntAffExpr n).eval x = c := by simp [eval_def, constExpr_def]

/-- Evaluation of a coordinate variable expression. -/
@[simp] theorem eval_var (i : Fin n) (x : Fin n → ℤ) : (var i).eval x = x i := by
  rw [eval_def, var_def, zero_add, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (mem_univ i) hi

/-- Additivity of `IntAffExpr.eval`. -/
@[simp] theorem eval_add (e₁ e₂ : IntAffExpr n) (x : Fin n → ℤ) :
    (e₁ + e₂).eval x = e₁.eval x + e₂.eval x := by
  change (e₁.const + e₂.const) + ∑ i, (e₁.coeff i + e₂.coeff i) * x i = _
  simp only [eval_def, add_mul, sum_add_distrib]; ring

/-- Negation compatibility of `IntAffExpr.eval`. -/
@[simp] theorem eval_neg (e : IntAffExpr n) (x : Fin n → ℤ) : (-e).eval x = -e.eval x := by
  change -e.const + ∑ i, (-e.coeff i) * x i = _
  simp only [eval_def, neg_mul, sum_neg_distrib]; ring

/-- Subtraction compatibility of `IntAffExpr.eval`. -/
@[simp] theorem eval_sub (e₁ e₂ : IntAffExpr n) (x : Fin n → ℤ) :
    (e₁ - e₂).eval x = e₁.eval x - e₂.eval x := by
  change (e₁.const - e₂.const) + ∑ i, (e₁.coeff i - e₂.coeff i) * x i = _
  simp only [eval_def, sub_mul, sum_sub_distrib]; ring

/-- Scalar multiplication compatibility of `IntAffExpr.eval`. -/
@[simp] theorem eval_smul (c : ℤ) (e : IntAffExpr n) (x : Fin n → ℤ) :
    (c • e).eval x = c * e.eval x := by
  change c * e.const + ∑ i, (c * e.coeff i) * x i = _
  simp only [eval_def, mul_add, mul_sum]; congr 1
  exact sum_congr rfl fun i _ ↦ by ring

/-- Simultaneous substitution of `IntAffExpr n` expressions into an `IntAffExpr m`. -/
@[expose] def subst (e : IntAffExpr m) (f : Fin m → IntAffExpr n) : IntAffExpr n where
  const := e.const + ∑ i : Fin m, e.coeff i * (f i).const
  coeff j := ∑ i : Fin m, e.coeff i * (f i).coeff j

/-- Unfolding definition of `IntAffExpr.subst`. -/
theorem subst_def (e : IntAffExpr m) (f : Fin m → IntAffExpr n) :
    e.subst f = ⟨e.const + ∑ i : Fin m, e.coeff i * (f i).const,
      fun j ↦ ∑ i : Fin m, e.coeff i * (f i).coeff j⟩ := rfl

/-- Evaluation law for simultaneous affine substitution. -/
@[simp] theorem eval_subst (e : IntAffExpr m) (f : Fin m → IntAffExpr n) (x : Fin n → ℤ) :
    (e.subst f).eval x = e.eval (fun i ↦ (f i).eval x) := by
  simp only [eval_def, subst_def, sum_mul, mul_add, sum_add_distrib]
  rw [add_assoc]; congr 2; rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

/-- Drops the last variable coordinate from an `IntAffExpr (n + 1)`. -/
@[expose] def dropLast (e : IntAffExpr (n + 1)) : IntAffExpr n :=
  ⟨e.const, fun i ↦ e.coeff i.castSucc⟩

/-- Unfolding definition of `IntAffExpr.dropLast`. -/
theorem dropLast_def (e : IntAffExpr (n + 1)) :
    e.dropLast = ⟨e.const, fun i ↦ e.coeff i.castSucc⟩ := rfl

/-- Coefficient of the last variable in `IntAffExpr (n + 1)`. -/
@[expose] def lastCoeff (e : IntAffExpr (n + 1)) : ℤ := e.coeff (Fin.last n)

/-- Unfolding definition of `IntAffExpr.lastCoeff`. -/
theorem lastCoeff_def (e : IntAffExpr (n + 1)) : e.lastCoeff = e.coeff (Fin.last n) := rfl

/-- Splitting evaluation of `IntAffExpr (n + 1)` on `Fin.snoc xs y`. -/
@[simp] theorem eval_snoc (e : IntAffExpr (n + 1)) (xs : Fin n → ℤ) (y : ℤ) :
    e.eval (Fin.snoc xs y) = e.dropLast.eval xs + e.lastCoeff * y := by
  simp only [eval_def, dropLast_def, lastCoeff_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]; ring

/-- Weakens an `IntAffExpr n` to `IntAffExpr (n + 1)` by adding a zero last coefficient. -/
@[expose] def weakenLast (e : IntAffExpr n) : IntAffExpr (n + 1) := ⟨e.const, Fin.snoc e.coeff 0⟩

/-- Unfolding definition of `IntAffExpr.weakenLast`. -/
theorem weakenLast_def (e : IntAffExpr n) : e.weakenLast = ⟨e.const, Fin.snoc e.coeff 0⟩ := rfl

/-- The last coefficient of a weakened affine expression is zero. -/
@[simp] theorem weakenLast_lastCoeff (e : IntAffExpr n) : e.weakenLast.lastCoeff = 0 := by
  simp [weakenLast_def, lastCoeff_def]

/-- Dropping the last coordinate of a weakened affine expression recovers the original. -/
@[simp] theorem weakenLast_dropLast (e : IntAffExpr n) : e.weakenLast.dropLast = e := by
  ext <;> simp [weakenLast_def, dropLast_def]

/-- Evaluation of `weakenLast e` ignores the appended coordinate. -/
theorem eval_weakenLast (e : IntAffExpr n) (xs : Fin n → ℤ) (y : ℤ) :
    e.weakenLast.eval (Fin.snoc xs y) = e.eval xs := by simp

/-- Substitutes `s : IntAffExpr n` for the last variable in `e : IntAffExpr (n + 1)`. -/
@[expose] def substLast (e : IntAffExpr (n + 1)) (s : IntAffExpr n) : IntAffExpr n :=
  e.dropLast + e.lastCoeff • s

/-- Unfolding definition of `IntAffExpr.substLast`. -/
theorem substLast_def (e : IntAffExpr (n + 1)) (s : IntAffExpr n) :
    e.substLast s = e.dropLast + e.lastCoeff • s := rfl

/-- Evaluation law for substituting the last coordinate in `IntAffExpr (n + 1)`. -/
@[simp] theorem eval_substLast (e : IntAffExpr (n + 1)) (s : IntAffExpr n) (xs : Fin n → ℤ) :
    (e.substLast s).eval xs = e.eval (Fin.snoc xs (s.eval xs)) := by simp [substLast_def]

/-- Casts an `IntAffExpr m` along an equality `m = n`. -/
@[expose] def castFin (h : m = n) (e : IntAffExpr m) : IntAffExpr n :=
  ⟨e.const, fun i ↦ e.coeff (i.cast h.symm)⟩

/-- Unfolding definition of `IntAffExpr.castFin`. -/
theorem castFin_def (h : m = n) (e : IntAffExpr m) :
    e.castFin h = ⟨e.const, fun i ↦ e.coeff (i.cast h.symm)⟩ := rfl

/-- Evaluation law for `IntAffExpr.castFin`. -/
@[simp] theorem eval_castFin (h : m = n) (e : IntAffExpr m) (x : Fin n → ℤ) :
    (e.castFin h).eval x = e.eval (fun i ↦ x (i.cast h)) := by subst h; rfl

end IntAffExpr

/-- Atomic formulas of integer linear arithmetic: `0 ≤ e` and `m ∣ e` (`0 < m`). -/
inductive IntAffAtom (n : ℕ) where
  | nonneg (e : IntAffExpr n)
  | dvd (m : ℤ) (hm : 0 < m) (e : IntAffExpr n)

@[expose] section
deriving instance DecidableEq for IntAffAtom
end

namespace IntAffAtom

variable {m n : ℕ}

/-- Semantics of an `IntAffAtom n` at an integer vector `x : Fin n → ℤ`. -/
@[expose] def eval : IntAffAtom n → (Fin n → ℤ) → Prop
  | .nonneg e, x => 0 ≤ e.eval x | .dvd d _ e, x => d ∣ e.eval x

/-- Evaluation of an inequality atom `0 ≤ e`. -/
@[simp] theorem eval_nonneg (e : IntAffExpr n) (x : Fin n → ℤ) :
    (nonneg e).eval x ↔ 0 ≤ e.eval x := Iff.rfl

/-- Evaluation of a divisibility atom `d ∣ e`. -/
@[simp] theorem eval_dvd (d : ℤ) (hd : 0 < d) (e : IntAffExpr n) (x : Fin n → ℤ) :
    (dvd d hd e).eval x ↔ d ∣ e.eval x := Iff.rfl

/-- Substitutes `s : IntAffExpr n` for the last variable in an `IntAffAtom (n + 1)`. -/
@[expose] def substLast (s : IntAffExpr n) : IntAffAtom (n + 1) → IntAffAtom n
  | .nonneg e => .nonneg (e.substLast s) | .dvd d hd e => .dvd d hd (e.substLast s)

/-- Evaluation law for `IntAffAtom.substLast`. -/
@[simp] theorem eval_substLast (s : IntAffExpr n) (a : IntAffAtom (n + 1)) (xs : Fin n → ℤ) :
    (a.substLast s).eval xs ↔ a.eval (Fin.snoc xs (s.eval xs)) := by cases a <;> simp [substLast]

/-- Weakens an `IntAffAtom n` to `IntAffAtom (n + 1)`. -/
@[expose] def weakenLast : IntAffAtom n → IntAffAtom (n + 1)
  | .nonneg e => .nonneg e.weakenLast | .dvd d hd e => .dvd d hd e.weakenLast

/-- Evaluation law for `IntAffAtom.weakenLast`. -/
@[simp] theorem eval_weakenLast (a : IntAffAtom n) (xs : Fin n → ℤ) (y : ℤ) :
    a.weakenLast.eval (Fin.snoc xs y) ↔ a.eval xs := by cases a <;> simp [weakenLast]

/-- Casts an `IntAffAtom m` along an equality `m = n`. -/
@[expose] def castFin (h : m = n) : IntAffAtom m → IntAffAtom n
  | .nonneg e => .nonneg (e.castFin h) | .dvd d hd e => .dvd d hd (e.castFin h)

/-- Evaluation law for `IntAffAtom.castFin`. -/
@[simp] theorem eval_castFin (h : m = n) (a : IntAffAtom m) (x : Fin n → ℤ) :
    (a.castFin h).eval x ↔ a.eval (fun i ↦ x (i.cast h)) := by cases a <;> simp [castFin]

end IntAffAtom

/-- Quantifier-free integer linear arithmetic formulas in negation normal form. -/
inductive IntQFFormula (n : ℕ) where
  | top | bot | atom (a : IntAffAtom n) | and (φ ψ : IntQFFormula n) | or (φ ψ : IntQFFormula n)

namespace IntQFFormula

variable {m n : ℕ}

/-- Semantics of an `IntQFFormula n` at an integer vector `x : Fin n → ℤ`. -/
@[expose] def eval : IntQFFormula n → (Fin n → ℤ) → Prop
  | .top, _ => True | .bot, _ => False | .atom a, x => a.eval x
  | .and φ ψ, x => φ.eval x ∧ ψ.eval x | .or φ ψ, x => φ.eval x ∨ ψ.eval x

/-- Evaluation of `IntQFFormula.top`. -/
@[simp] theorem eval_top (x : Fin n → ℤ) : (top : IntQFFormula n).eval x ↔ True := Iff.rfl

/-- Evaluation of `IntQFFormula.bot`. -/
@[simp] theorem eval_bot (x : Fin n → ℤ) : (bot : IntQFFormula n).eval x ↔ False := Iff.rfl

/-- Evaluation of `IntQFFormula.atom`. -/
@[simp] theorem eval_atom (a : IntAffAtom n) (x : Fin n → ℤ) :
    (atom a).eval x ↔ a.eval x := Iff.rfl

/-- Evaluation of `IntQFFormula.and`. -/
@[simp] theorem eval_and (φ ψ : IntQFFormula n) (x : Fin n → ℤ) :
    (and φ ψ).eval x ↔ φ.eval x ∧ ψ.eval x := Iff.rfl

/-- Evaluation of `IntQFFormula.or`. -/
@[simp] theorem eval_or (φ ψ : IntQFFormula n) (x : Fin n → ℤ) :
    (or φ ψ).eval x ↔ φ.eval x ∨ ψ.eval x := Iff.rfl

/-- Finite disjunction of a list of `IntQFFormula n` formulas. -/
@[expose] def disj (l : List (IntQFFormula n)) : IntQFFormula n := l.foldr .or .bot

/-- Unfolding definition of `IntQFFormula.disj`. -/
theorem disj_def (l : List (IntQFFormula n)) : disj l = l.foldr .or .bot := rfl

/-- Evaluation law for finite disjunction `IntQFFormula.disj`. -/
@[simp] theorem eval_disj (l : List (IntQFFormula n)) (x : Fin n → ℤ) :
    (disj l).eval x ↔ ∃ φ ∈ l, φ.eval x := by
  induction l with
  | nil => simp [disj_def]
  | cons _ _ ih => dsimp only [disj] at ih ⊢; simp [ih]

/-- Finite conjunction of a list of `IntQFFormula n` formulas. -/
@[expose] def conj (l : List (IntQFFormula n)) : IntQFFormula n := l.foldr .and .top

/-- Unfolding definition of `IntQFFormula.conj`. -/
theorem conj_def (l : List (IntQFFormula n)) : conj l = l.foldr .and .top := rfl

/-- Evaluation law for finite conjunction `IntQFFormula.conj`. -/
@[simp] theorem eval_conj (l : List (IntQFFormula n)) (x : Fin n → ℤ) :
    (conj l).eval x ↔ ∀ φ ∈ l, φ.eval x := by
  induction l with
  | nil => simp [conj_def]
  | cons _ _ ih => dsimp only [conj] at ih ⊢; simp [ih]

/-- Substitutes `s : IntAffExpr n` for the last variable in an `IntQFFormula (n + 1)`. -/
@[expose] def substLast (s : IntAffExpr n) : IntQFFormula (n + 1) → IntQFFormula n
  | .top => .top | .bot => .bot | .atom a => .atom (a.substLast s)
  | .and φ ψ => .and (φ.substLast s) (ψ.substLast s)
  | .or φ ψ => .or (φ.substLast s) (ψ.substLast s)

/-- Evaluation law for `IntQFFormula.substLast`. -/
@[simp] theorem eval_substLast (s : IntAffExpr n) (φ : IntQFFormula (n + 1)) (xs : Fin n → ℤ) :
    (φ.substLast s).eval xs ↔ φ.eval (Fin.snoc xs (s.eval xs)) := by
  induction φ with
  | top | bot | atom => simp [substLast]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => dsimp only [substLast]; simp [ih₁, ih₂]

/-- Casts an `IntQFFormula m` along an equality `m = n`. -/
@[expose] def castFin (h : m = n) : IntQFFormula m → IntQFFormula n
  | .top => .top | .bot => .bot | .atom a => .atom (a.castFin h)
  | .and φ ψ => .and (φ.castFin h) (ψ.castFin h) | .or φ ψ => .or (φ.castFin h) (ψ.castFin h)

/-- Evaluation law for `IntQFFormula.castFin`. -/
@[simp] theorem eval_castFin (h : m = n) (φ : IntQFFormula m) (x : Fin n → ℤ) :
    (φ.castFin h).eval x ↔ φ.eval (fun i ↦ x (i.cast h)) := by
  induction φ with
  | top | bot | atom => simp [castFin]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => dsimp only [castFin]; simp [ih₁, ih₂]

end IntQFFormula

/-- Negation of an `IntAffAtom n` as an `IntQFFormula n`. -/
@[expose] def IntAffAtom.not {n : ℕ} : IntAffAtom n → IntQFFormula n
  | .nonneg e => .atom (.nonneg (-e - .constExpr 1))
  | .dvd m hm e => IntQFFormula.disj
      ((List.range (m.toNat - 1)).map fun k ↦
        .atom (.dvd m hm (e - .constExpr ((k + 1 : ℕ) : ℤ))))

/-- Unfolding definition of `IntAffAtom.not`. -/
theorem IntAffAtom.not_def {n : ℕ} (a : IntAffAtom n) :
    a.not = match a with
      | .nonneg e => .atom (.nonneg (-e - .constExpr 1))
      | .dvd m hm e => IntQFFormula.disj ((List.range (m.toNat - 1)).map fun k ↦
          .atom (.dvd m hm (e - .constExpr ((k + 1 : ℕ) : ℤ)))) := by cases a <;> rfl

private lemma int_not_dvd_iff_exists_range {m z : ℤ} (hm : 0 < m) :
    ¬ (m ∣ z) ↔ ∃ k ∈ List.range (m.toNat - 1), m ∣ (z - ((k + 1 : ℕ) : ℤ)) := by
  constructor
  · intro hndvd
    have hmod_nn : 0 ≤ z % m := Int.emod_nonneg z hm.ne'
    have hmod_lt : z % m < m := Int.emod_lt_of_pos z hm
    have hmod_ne : z % m ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    refine ⟨(z % m).toNat - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show (((z % m).toNat - 1 + 1 : ℕ) : ℤ) = z % m by
      rw [Nat.sub_add_cancel (by omega), Int.toNat_of_nonneg hmod_nn], Int.emod_def]
    exact ⟨z / m, by ring⟩
  · rintro ⟨k, hk, q, hq⟩ hdvd
    rw [List.mem_range] at hk
    have hdr : m ∣ ((k + 1 : ℕ) : ℤ) := by
      rw [show ((k + 1 : ℕ) : ℤ) = z - m * q by linarith]; exact dvd_sub hdvd (dvd_mul_right m q)
    exact (Int.not_le.mpr (by omega : ((k + 1 : ℕ) : ℤ) < m)) (Int.le_of_dvd (by omega) hdr)

/-- Semantic soundness of `IntAffAtom.not`. -/
@[simp] theorem IntAffAtom.eval_not {n : ℕ} (a : IntAffAtom n) (x : Fin n → ℤ) :
    a.not.eval x ↔ ¬ a.eval x := by
  cases a with
  | nonneg e => simp [IntAffAtom.not_def]; omega
  | dvd m hm e =>
    dsimp only [IntAffAtom.not]; simp only [IntQFFormula.eval_disj, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
      simp only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
        IntAffExpr.eval_constExpr] at h
      exact (int_not_dvd_iff_exists_range hm).mpr ⟨k, List.mem_range.mpr hk, h⟩
    · intro h; obtain ⟨k, hk, hdiv⟩ := (int_not_dvd_iff_exists_range hm).mp h
      refine ⟨_, ⟨k, List.mem_range.mp hk, rfl⟩, ?_⟩
      simpa only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
        IntAffExpr.eval_constExpr] using hdiv

namespace IntQFFormula

variable {n : ℕ}

/-- Recursive negation of an `IntQFFormula n` preserving NNF. -/
@[expose] def not : IntQFFormula n → IntQFFormula n
  | .top => .bot | .bot => .top | .atom a => a.not
  | .and φ ψ => .or φ.not ψ.not | .or φ ψ => .and φ.not ψ.not

/-- Semantic soundness of `IntQFFormula.not`. -/
@[simp] theorem eval_not (φ : IntQFFormula n) (x : Fin n → ℤ) : φ.not.eval x ↔ ¬ φ.eval x := by
  induction φ with
  | top | bot | atom => simp [not]
  | and _ _ ih₁ ih₂ => dsimp only [not]; simp only [eval_or, eval_and, ih₁, ih₂]; tauto
  | or _ _ ih₁ ih₂ => dsimp only [not]; simp only [eval_and, eval_or, ih₁, ih₂]; tauto

/-! ### 2. Cooper's 1D Quantifier Elimination on `ℤ` -/

/-- Positive least common multiple of nonzero entries in a list of natural numbers. -/
@[expose] def lcmPos (l : List ℕ) : ℕ := l.foldr (fun a b ↦ if a = 0 then b else Nat.lcm a b) 1

/-- `lcmPos l` is strictly positive for every list `l`. -/
theorem lcmPos_pos (l : List ℕ) : 0 < lcmPos l := by
  induction l with
  | nil => simp [lcmPos]
  | cons a l ih =>
    dsimp only [lcmPos, List.foldr_cons]; split_ifs with h0
    · exact ih
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero h0 ih.ne')

/-- Every nonzero element of `l` divides `lcmPos l`. -/
theorem dvd_lcmPos {l : List ℕ} {a : ℕ} (ha : a ∈ l) (ha0 : a ≠ 0) : a ∣ lcmPos l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    dsimp only [lcmPos, List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hal
    · simp only [ha0, ↓reduceIte]; exact Nat.dvd_lcm_left a (lcmPos l)
    · split_ifs
      · exact ih hal
      · exact (ih hal).trans (Nat.dvd_lcm_right b (lcmPos l))

/-- Absolute values of the last-variable coefficients appearing in `φ`. -/
@[expose] def lastCoeffs : IntQFFormula (n + 1) → List ℕ
  | .atom (.nonneg e) | .atom (.dvd _ _ e) => [e.lastCoeff.natAbs]
  | .and φ ψ | .or φ ψ => φ.lastCoeffs ++ ψ.lastCoeffs
  | _ => []

/-- Scales an affine expression in `n + 1` variables to have last coefficient `0`, `1`, or `-1`. -/
@[expose] def scaleExpr (L : ℤ) (e : IntAffExpr (n + 1)) : IntAffExpr (n + 1) :=
  if e.lastCoeff = 0 then e
  else (L / e.lastCoeff.natAbs) • e.dropLast.weakenLast + e.lastCoeff.sign • .var (Fin.last n)

/-- Scales an integer linear atom in `n + 1` variables by `L`. -/
@[expose] def scaleAtom (L : ℤ) : IntAffAtom (n + 1) → IntAffAtom (n + 1)
  | .nonneg e => .nonneg (scaleExpr L e)
  | .dvd m hm e =>
    if e.lastCoeff = 0 then .dvd m hm e
    else .dvd (m * max 1 (L / e.lastCoeff.natAbs))
      (Int.mul_pos hm (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (scaleExpr L e)

/-- Scales all atoms in an `IntQFFormula (n + 1)` by `L`. -/
@[expose] def scaleFormula (L : ℤ) : IntQFFormula (n + 1) → IntQFFormula (n + 1)
  | .top => .top | .bot => .bot | .atom a => .atom (scaleAtom L a)
  | .and φ ψ => .and (scaleFormula L φ) (scaleFormula L ψ)
  | .or φ ψ => .or (scaleFormula L φ) (scaleFormula L ψ)

/-- Scales the last variable of `φ : IntQFFormula (n + 1)` by `L` and conjoins `L ∣ x_last`. -/
@[expose] def scaleVar (L : ℤ) (hL : 0 < L) (φ : IntQFFormula (n + 1)) : IntQFFormula (n + 1) :=
  .and (.atom (.dvd L hL (.var (Fin.last n)))) (scaleFormula L φ)

/-- Predicate stating every atom of `φ` has last-variable coefficient in `{0, 1, -1}`. -/
@[expose] def isUnitLastCoeff : IntQFFormula (n + 1) → Prop
  | .top | .bot => True
  | .atom (.nonneg e) | .atom (.dvd _ _ e) => e.lastCoeff = 0 ∨ e.lastCoeff = 1 ∨ e.lastCoeff = -1
  | .and φ ψ | .or φ ψ => isUnitLastCoeff φ ∧ isUnitLastCoeff ψ

private lemma scaleExpr_lastCoeff {L : ℤ} (e : IntAffExpr (n + 1)) :
    (scaleExpr L e).lastCoeff = 0 ∨
      (scaleExpr L e).lastCoeff = 1 ∨ (scaleExpr L e).lastCoeff = -1 := by
  dsimp only [scaleExpr]; split_ifs with h0
  · exact Or.inl h0
  · simp only [IntAffExpr.lastCoeff_def, IntAffExpr.add_coeff, Pi.add_apply,
      IntAffExpr.smul_coeff, IntAffExpr.weakenLast_def, Fin.snoc_last, mul_zero, zero_add,
      IntAffExpr.var_def, Pi.single_eq_same, mul_one]
    rcases Int.sign_trichotomy e.lastCoeff with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- `scaleFormula L φ` has unit (`0`, `1`, or `-1`) last-variable coefficients. -/
theorem isUnitLastCoeff_scaleFormula (L : ℤ) (φ : IntQFFormula (n + 1)) :
    isUnitLastCoeff (scaleFormula L φ) := by
  induction φ with
  | top | bot => trivial
  | atom a => cases a with
    | nonneg e => exact scaleExpr_lastCoeff e
    | dvd m hm e =>
      dsimp only [isUnitLastCoeff, scaleFormula, scaleAtom]; split_ifs with h0
      · exact Or.inl h0
      · exact scaleExpr_lastCoeff e
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

private lemma scaleExpr_eval {L : ℤ} {e : IntAffExpr (n + 1)}
    (hdvd : e.lastCoeff ≠ 0 → (e.lastCoeff.natAbs : ℤ) ∣ L) (xs : Fin n → ℤ) (x : ℤ) :
    (scaleExpr L e).eval (Fin.snoc xs (L * x)) =
      (if e.lastCoeff = 0 then 1 else L / e.lastCoeff.natAbs) * e.eval (Fin.snoc xs x) := by
  dsimp only [scaleExpr]; split_ifs with h0
  · simp [IntAffExpr.eval_snoc, h0]
  · have hq_mul_c : (L / e.lastCoeff.natAbs) * e.lastCoeff = e.lastCoeff.sign * L := by
      calc (L / e.lastCoeff.natAbs) * e.lastCoeff
          = (L / e.lastCoeff.natAbs) * (e.lastCoeff.sign * (e.lastCoeff.natAbs : ℤ)) := by
            rw [Int.sign_mul_natAbs]
        _ = e.lastCoeff.sign * ((L / e.lastCoeff.natAbs) * (e.lastCoeff.natAbs : ℤ)) := by ring
        _ = e.lastCoeff.sign * L := by rw [Int.ediv_mul_cancel (hdvd h0)]
    simp only [IntAffExpr.eval_add, IntAffExpr.eval_smul, IntAffExpr.eval_weakenLast,
      IntAffExpr.eval_var, Fin.snoc_last]
    rw [IntAffExpr.eval_snoc, mul_add, ← mul_assoc _ e.lastCoeff x, hq_mul_c, mul_assoc]

/-- Scaling the last variable by `L` preserves satisfaction of `φ`. -/
theorem scaleFormula_eval {L : ℤ} (hL : 0 < L) {φ : IntQFFormula (n + 1)}
    (hdvd : ∀ c ∈ φ.lastCoeffs, c ≠ 0 → (c : ℤ) ∣ L) (xs : Fin n → ℤ) (x : ℤ) :
    (scaleFormula L φ).eval (Fin.snoc xs (L * x)) ↔ φ.eval (Fin.snoc xs x) := by
  induction φ with
  | top | bot => simp [scaleFormula]
  | atom a =>
    cases a with
    | nonneg e =>
      have hc : e.lastCoeff ≠ 0 → (e.lastCoeff.natAbs : ℤ) ∣ L := fun h0 ↦
        hdvd e.lastCoeff.natAbs (by simp [lastCoeffs]) (Int.natAbs_ne_zero.mpr h0)
      simp only [scaleFormula, scaleAtom, eval_atom, IntAffAtom.eval_nonneg, scaleExpr_eval hc]
      split_ifs with h0
      · simp
      · exact mul_nonneg_iff_of_pos_left
          (Int.ediv_pos_of_pos_of_dvd hL (Int.natCast_nonneg _) (hc h0))
    | dvd m hm e =>
      have hc : e.lastCoeff ≠ 0 → (e.lastCoeff.natAbs : ℤ) ∣ L := fun h0 ↦
        hdvd e.lastCoeff.natAbs (by simp [lastCoeffs]) (Int.natAbs_ne_zero.mpr h0)
      dsimp only [scaleFormula, scaleAtom]; split_ifs with h0
      · simp [IntAffExpr.eval_snoc, h0]
      · have hq : 0 < L / e.lastCoeff.natAbs :=
          Int.ediv_pos_of_pos_of_dvd hL (Int.natCast_nonneg _) (hc h0)
        simp only [eval_atom, IntAffAtom.eval_dvd, scaleExpr_eval hc, h0, ↓reduceIte,
          max_eq_right (by omega : 1 ≤ L / e.lastCoeff.natAbs)]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ hq.ne' (hk.trans (by ring))⟩,
          fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [scaleFormula, ih₁ fun c hc ↦ hdvd c (by simp [lastCoeffs, hc]),
      ih₂ fun c hc ↦ hdvd c (by simp [lastCoeffs, hc])]

/-- Minus-infinity projection of a unit-coefficient `IntQFFormula (n + 1)`. -/
@[expose] def negInfFormula : IntQFFormula (n + 1) → IntQFFormula (n + 1)
  | .top => .top | .bot => .bot
  | .atom (.nonneg e) =>
    if e.lastCoeff = 1 then .bot else if e.lastCoeff = -1 then .top else .atom (.nonneg e)
  | .atom (.dvd m hm e) => .atom (.dvd m hm e)
  | .and φ ψ => .and φ.negInfFormula ψ.negInfFormula
  | .or φ ψ => .or φ.negInfFormula ψ.negInfFormula

/-- Lower-bound expressions `-e.dropLast` for `e.lastCoeff = 1` atoms in `φ`. -/
@[expose] def lowerBounds : IntQFFormula (n + 1) → List (IntAffExpr n)
  | .atom (.nonneg e) => if e.lastCoeff = 1 then [-e.dropLast] else []
  | .and φ ψ | .or φ ψ => φ.lowerBounds ++ ψ.lowerBounds
  | _ => []

private def upperBounds : IntQFFormula (n + 1) → List (IntAffExpr n)
  | .atom (.nonneg e) => if e.lastCoeff = -1 then [e.dropLast] else []
  | .and φ ψ | .or φ ψ => φ.upperBounds ++ ψ.upperBounds
  | _ => []

/-- Divisibility moduli appearing with nonzero last-variable coefficient in `φ`. -/
@[expose] def dvdModuli : IntQFFormula (n + 1) → List ℕ
  | .atom (.dvd m _ e) => if e.lastCoeff = 0 then [] else [m.toNat]
  | .and φ ψ | .or φ ψ => φ.dvdModuli ++ ψ.dvdModuli
  | _ => []

/-- Definitional unfolding of `IntQFFormula.dvdModuli`. -/
theorem dvdModuli_def (φ : IntQFFormula (n + 1)) :
    φ.dvdModuli = match φ with
      | .atom (.dvd m _ e) => if e.lastCoeff = 0 then [] else [m.toNat]
      | .and φ ψ | .or φ ψ => φ.dvdModuli ++ ψ.dvdModuli
      | _ => [] := by cases φ with | atom a => cases a <;> rfl | _ => rfl

/-- Divisibility moduli list for a single divisibility atom. -/
@[simp] theorem dvdModuli_atom_dvd (m : ℤ) (hm : 0 < m) (e : IntAffExpr (n + 1)) :
    (IntQFFormula.atom (.dvd m hm e)).dvdModuli = if e.lastCoeff = 0 then [] else [m.toNat] := rfl

/-- Every modulus in `φ.dvdModuli` is strictly positive. -/
theorem dvdModuli_pos {φ : IntQFFormula (n + 1)} {m : ℕ} (hm : m ∈ φ.dvdModuli) : 0 < m := by
  induction φ with
  | top | bot => simp [dvdModuli] at hm
  | atom a => cases a with
    | nonneg _ => simp [dvdModuli] at hm
    | dvd d hd e =>
      dsimp only [dvdModuli] at hm; split_ifs at hm
      · simp at hm
      · rcases List.mem_singleton.mp hm with rfl; exact Int.lt_toNat.mpr hd
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    rcases List.mem_append.mp hm with hm₁ | hm₂
    · exact ih₁ hm₁
    · exact ih₂ hm₂

private lemma negInfFormula_shift_dvd {φ : IntQFFormula (n + 1)} (hunit : isUnitLastCoeff φ)
    {D : ℤ} (hD : ∀ m ∈ φ.dvdModuli, (m : ℤ) ∣ D) (xs : Fin n → ℤ) {u u' : ℤ}
    (hu : D ∣ u' - u) :
    φ.negInfFormula.eval (Fin.snoc xs u') ↔ φ.negInfFormula.eval (Fin.snoc xs u) := by
  induction φ with
  | top | bot => simp [negInfFormula]
  | atom a => cases a with
    | nonneg e =>
      dsimp only [isUnitLastCoeff] at hunit; dsimp only [negInfFormula]; split_ifs with h1 hm1
      · simp
      · simp
      · have h0 : e.lastCoeff = 0 := by
          rcases hunit with h | h | h
          · exact h
          · exact absurd h h1
          · exact absurd h hm1
        simp [IntAffExpr.eval_snoc, h0]
    | dvd m hm e =>
      dsimp only [negInfFormula, eval_atom, IntAffAtom.eval_dvd]; by_cases h0 : e.lastCoeff = 0
      · simp [IntAffExpr.eval_snoc, h0]
      · have hmD : m ∣ D := by
          have hm' := hD m.toNat (by simp [dvdModuli, h0]); rwa [Int.toNat_of_nonneg hm.le] at hm'
        refine Int.dvd_iff_dvd_of_dvd_sub ?_
        rw [IntAffExpr.eval_snoc, IntAffExpr.eval_snoc, show e.dropLast.eval xs + e.lastCoeff * u' -
          (e.dropLast.eval xs + e.lastCoeff * u) = e.lastCoeff * (u' - u) by ring]
        exact dvd_mul_of_dvd_right (hmD.trans hu) _
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [negInfFormula, ih₁ hunit.1 (fun m hm ↦ hD m (by simp [dvdModuli, hm])),
      ih₂ hunit.2 (fun m hm ↦ hD m (by simp [dvdModuli, hm]))]

private lemma eval_iff_negInfFormula_of_lt_bounds {φ : IntQFFormula (n + 1)}
    (hunit : isUnitLastCoeff φ) (xs : Fin n → ℤ) {u : ℤ}
    (hlb : ∀ b ∈ φ.lowerBounds, u < b.eval xs) (hub : ∀ a ∈ φ.upperBounds, u ≤ a.eval xs) :
    φ.eval (Fin.snoc xs u) ↔ φ.negInfFormula.eval (Fin.snoc xs u) := by
  induction φ with
  | top | bot => simp [negInfFormula]
  | atom a => cases a with
    | nonneg e =>
      dsimp only [isUnitLastCoeff] at hunit; dsimp only [negInfFormula]; split_ifs with h1 hm1
      · have hlt := hlb (-e.dropLast) (by simp [lowerBounds, h1])
        simp only [eval_atom, IntAffAtom.eval_nonneg, IntAffExpr.eval_snoc, h1, one_mul, eval_bot,
          iff_false, not_le]; simp only [IntAffExpr.eval_neg] at hlt; linarith
      · have hle := hub e.dropLast (by simp [upperBounds, hm1])
        simp only [eval_atom, IntAffAtom.eval_nonneg, IntAffExpr.eval_snoc, hm1, neg_mul, one_mul,
          eval_top, iff_true]; linarith
      · rfl
    | dvd _ _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [negInfFormula, ih₁ hunit.1 (fun b hb ↦ hlb b (by simp [lowerBounds, hb]))
      (fun a ha ↦ hub a (by simp [upperBounds, ha])),
      ih₂ hunit.2 (fun b hb ↦ hlb b (by simp [lowerBounds, hb]))
      (fun a ha ↦ hub a (by simp [upperBounds, ha]))]

private lemma exists_lowerBound_of_eval_sub_not_eval {φ : IntQFFormula (n + 1)}
    (hunit : isUnitLastCoeff φ) {D : ℤ} (_hDpos : 0 < D)
    (hD : ∀ m ∈ φ.dvdModuli, (m : ℤ) ∣ D) (xs : Fin n → ℤ) {u : ℤ}
    (hu : φ.eval (Fin.snoc xs u)) (hu' : ¬ φ.eval (Fin.snoc xs (u - D))) :
    ∃ b ∈ φ.lowerBounds, b.eval xs ≤ u ∧ ¬ b.eval xs ≤ u - D := by
  induction φ with
  | top => simp only [eval_top, not_true_eq_false] at hu'
  | bot => simp only [eval_bot] at hu
  | atom a => cases a with
    | nonneg e =>
      dsimp only [isUnitLastCoeff] at hunit
      simp only [eval_atom, IntAffAtom.eval_nonneg, IntAffExpr.eval_snoc] at hu hu'
      rcases hunit with h0 | h1 | hm1
      · simp only [h0, zero_mul, add_zero] at hu hu'; exact absurd hu hu'
      · rw [h1] at hu hu'; refine ⟨-e.dropLast, by simp [lowerBounds, h1], ?_, ?_⟩ <;>
          simp only [IntAffExpr.eval_neg] <;> linarith
      · exfalso; apply hu'; rw [hm1] at hu ⊢; linarith
    | dvd m hm e =>
      exfalso; apply hu'; simp only [eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_snoc] at hu ⊢
      by_cases h0 : e.lastCoeff = 0
      · simpa [h0] using hu
      · have hmD : m ∣ D := by
          have hm' := hD m.toNat (by simp [dvdModuli, h0]); rwa [Int.toNat_of_nonneg hm.le] at hm'
        rw [show e.dropLast.eval xs + e.lastCoeff * (u - D) =
          (e.dropLast.eval xs + e.lastCoeff * u) - e.lastCoeff * D by ring]
        exact dvd_sub hu (dvd_mul_of_dvd_right hmD _)
  | and _ _ ih₁ ih₂ =>
    simp only [eval_and, not_and_or] at hu hu'; rcases hu' with h1 | h2
    · obtain ⟨b, hb, h⟩ := ih₁ hunit.1 (fun m hm ↦ hD m (by simp [dvdModuli, hm])) hu.1 h1
      exact ⟨b, by simp [lowerBounds, hb], h⟩
    · obtain ⟨b, hb, h⟩ := ih₂ hunit.2 (fun m hm ↦ hD m (by simp [dvdModuli, hm])) hu.2 h2
      exact ⟨b, by simp [lowerBounds, hb], h⟩
  | or _ _ ih₁ ih₂ =>
    simp only [eval_or, not_or] at hu hu'; rcases hu with h1 | h2
    · obtain ⟨b, hb, h⟩ := ih₁ hunit.1 (fun m hm ↦ hD m (by simp [dvdModuli, hm])) h1 hu'.1
      exact ⟨b, by simp [lowerBounds, hb], h⟩
    · obtain ⟨b, hb, h⟩ := ih₂ hunit.2 (fun m hm ↦ hD m (by simp [dvdModuli, hm])) h2 hu'.2
      exact ⟨b, by simp [lowerBounds, hb], h⟩

private lemma foldr_min_le_of_mem (l : List ℤ) (a y : ℤ) (hy : y ∈ l) : l.foldr min a ≤ y := by
  induction l with
  | nil => simp at hy
  | cons z l ih =>
    rcases List.mem_cons.mp hy with rfl | hyl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hyl)

/-- Cooper's 1D quantifier elimination for a unit-coefficient formula `ψ : IntQFFormula (n + 1)`. -/
@[expose] def elimLastUnit (ψ : IntQFFormula (n + 1)) : IntQFFormula n :=
  let D : ℕ := lcmPos ψ.dvdModuli
  or (disj ((List.range D).map fun (j : ℕ) ↦ ψ.negInfFormula.substLast (.constExpr (Int.ofNat j))))
    (disj (ψ.lowerBounds.flatMap fun b ↦
      (List.range D).map fun (j : ℕ) ↦ ψ.substLast (b + .constExpr (Int.ofNat j))))

private lemma eval_elimLastUnit {ψ : IntQFFormula (n + 1)} (hunit : isUnitLastCoeff ψ)
    (xs : Fin n → ℤ) : (elimLastUnit ψ).eval xs ↔ ∃ u : ℤ, ψ.eval (Fin.snoc xs u) := by
  classical
  set D : ℕ := lcmPos ψ.dvdModuli
  have hDpos : (0 : ℤ) < D := Int.natCast_pos.mpr (lcmPos_pos ψ.dvdModuli)
  have hD : ∀ m ∈ ψ.dvdModuli, (m : ℤ) ∣ (D : ℤ) := fun m hm ↦
    Int.natCast_dvd_natCast.mpr (dvd_lcmPos hm (dvdModuli_pos hm).ne')
  let vals := ψ.lowerBounds.map (·.eval xs) ++ ψ.upperBounds.map (·.eval xs)
  let M₀ : ℤ := vals.foldr min 0
  have hM₀_lb : ∀ b ∈ ψ.lowerBounds, M₀ ≤ b.eval xs := fun b hb ↦
    foldr_min_le_of_mem vals 0 _ (List.mem_append_left _ (List.mem_map_of_mem hb))
  have hM₀_ub : ∀ a ∈ ψ.upperBounds, M₀ ≤ a.eval xs := fun a ha ↦
    foldr_min_le_of_mem vals 0 _ (List.mem_append_right _ (List.mem_map_of_mem ha))
  constructor
  · -- Step 1: Forward soundness from minus-infinity or lower-bound residue witnesses.
    intro h; simp only [elimLastUnit, eval_or, eval_disj] at h
    rcases h with ⟨_, hmem, hev⟩ | ⟨_, hmem, hev⟩
    · rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
      simp only [eval_substLast, IntAffExpr.eval_constExpr, Int.ofNat_eq_natCast] at hev
      set k : ℕ := ((j : ℤ) - M₀ + 1).toNat; set u' : ℤ := (j : ℤ) - (k : ℤ) * (D : ℤ)
      have hk_ge : (j : ℤ) - M₀ + 1 ≤ (k : ℤ) := Int.self_le_toNat _
      have hu'_lt : u' < M₀ := by nlinarith
      exact ⟨u', (eval_iff_negInfFormula_of_lt_bounds hunit xs
        (fun b hb ↦ lt_of_lt_of_le hu'_lt (hM₀_lb b hb))
        (fun a ha ↦ le_of_lt (lt_of_lt_of_le hu'_lt (hM₀_ub a ha)))).mpr
        ((negInfFormula_shift_dvd hunit hD xs ⟨-(k : ℤ), by simp only [u']; ring⟩).mpr hev)⟩
    · rcases List.mem_flatMap.mp hmem with ⟨b, _, hmem2⟩
      rcases List.mem_map.mp hmem2 with ⟨j, _, rfl⟩
      simp only [eval_substLast, IntAffExpr.eval_add, IntAffExpr.eval_constExpr,
        Int.ofNat_eq_natCast] at hev
      exact ⟨b.eval xs + (j : ℤ), hev⟩
  · -- Step 2: Completeness by descending `D`-steps below all bounds or hitting a lower bound.
    rintro ⟨u, hu⟩; simp only [elimLastUnit, eval_or, eval_disj]
    by_cases hall : ∀ k : ℕ, ψ.eval (Fin.snoc xs (u - (k : ℤ) * (D : ℤ)))
    · left; set k : ℕ := (u - M₀ + 1).toNat; set u' : ℤ := u - (k : ℤ) * (D : ℤ)
      have hk_ge : u - M₀ + 1 ≤ (k : ℤ) := Int.self_le_toNat _
      have hu'_lt : u' < M₀ := by nlinarith
      have hneg' := (eval_iff_negInfFormula_of_lt_bounds hunit xs
        (fun b hb ↦ lt_of_lt_of_le hu'_lt (hM₀_lb b hb))
        (fun a ha ↦ le_of_lt (lt_of_lt_of_le hu'_lt (hM₀_ub a ha)))).mp (hall k)
      have hrem_nn : 0 ≤ u % (D : ℤ) := Int.emod_nonneg u hDpos.ne'
      have hrem_lt : u % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos u hDpos
      refine ⟨_, List.mem_map_of_mem
        (f := fun j : ℕ ↦ ψ.negInfFormula.substLast (.constExpr (Int.ofNat j)))
        (List.mem_range.mpr ((Int.toNat_lt hrem_nn).mpr hrem_lt)), ?_⟩
      simp only [eval_substLast, IntAffExpr.eval_constExpr, Int.ofNat_eq_natCast,
        Int.toNat_of_nonneg hrem_nn]
      exact (negInfFormula_shift_dvd hunit hD xs
        ⟨u / (D : ℤ) - (k : ℤ), by simp only [u']; rw [Int.emod_def]; ring⟩).mp hneg'
    · right; push Not at hall; set k₀ : ℕ := Nat.find hall
      have hk₀_not : ¬ ψ.eval (Fin.snoc xs (u - (k₀ : ℤ) * (D : ℤ))) := Nat.find_spec hall
      have hk₀_pos : 0 < k₀ := by
        by_contra hk0
        rw [Nat.eq_zero_of_not_pos hk0, Nat.cast_zero, zero_mul, sub_zero] at hk₀_not
        exact hk₀_not hu
      let k : ℕ := k₀ - 1
      have hk_eval : ψ.eval (Fin.snoc xs (u - (k : ℤ) * (D : ℤ))) := by
        by_contra hnot; exact Nat.find_min hall (Nat.sub_lt hk₀_pos Nat.zero_lt_one) hnot
      have hk_sub : ¬ ψ.eval (Fin.snoc xs ((u - (k : ℤ) * (D : ℤ)) - (D : ℤ))) := by
        have hk0 : (k₀ : ℤ) = (k : ℤ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk₀_pos).symm
        rwa [show (u - (k : ℤ) * (D : ℤ)) - (D : ℤ) = u - (k₀ : ℤ) * (D : ℤ) by rw [hk0]; ring]
      obtain ⟨b, hb, hle, hgt⟩ :=
        exists_lowerBound_of_eval_sub_not_eval hunit hDpos hD xs hk_eval hk_sub
      set u₁ : ℤ := u - (k : ℤ) * (D : ℤ)
      have hdiff_nn : 0 ≤ u₁ - b.eval xs := by omega
      have hdiff_lt : u₁ - b.eval xs < (D : ℤ) := by omega
      refine ⟨_, List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem
        (f := fun j : ℕ ↦ ψ.substLast (b + .constExpr (Int.ofNat j)))
        (List.mem_range.mpr ((Int.toNat_lt hdiff_nn).mpr hdiff_lt))⟩, ?_⟩
      simpa only [eval_substLast, IntAffExpr.eval_add, IntAffExpr.eval_constExpr,
        Int.ofNat_eq_natCast, Int.toNat_of_nonneg hdiff_nn, add_sub_cancel] using hk_eval

/-- Cooper's 1D quantifier elimination for `IntQFFormula (n + 1)` over `ℤ`. -/
@[expose] def elimLast (φ : IntQFFormula (n + 1)) : IntQFFormula n :=
  let L : ℤ := (lcmPos φ.lastCoeffs : ℤ)
  elimLastUnit (scaleVar L (Int.natCast_pos.mpr (lcmPos_pos φ.lastCoeffs)) φ)

/-- Semantic soundness of Cooper's 1D quantifier elimination `IntQFFormula.elimLast`. -/
@[simp] theorem eval_elimLast (φ : IntQFFormula (n + 1)) (xs : Fin n → ℤ) :
    φ.elimLast.eval xs ↔ ∃ x : ℤ, φ.eval (Fin.snoc xs x) := by
  dsimp only [elimLast]; set L : ℤ := (lcmPos φ.lastCoeffs : ℤ)
  have hL : 0 < L := Int.natCast_pos.mpr (lcmPos_pos φ.lastCoeffs)
  have hunit : isUnitLastCoeff (scaleVar L hL φ) :=
    ⟨by dsimp only [isUnitLastCoeff]; simp [IntAffExpr.lastCoeff_def, IntAffExpr.var_def],
      isUnitLastCoeff_scaleFormula L φ⟩
  rw [eval_elimLastUnit hunit xs]
  have hdvd : ∀ c ∈ φ.lastCoeffs, c ≠ 0 → (c : ℤ) ∣ L := fun c hc hc0 ↦
    Int.natCast_dvd_natCast.mpr (dvd_lcmPos hc hc0)
  simp only [scaleVar, eval_and, eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_var,
    Fin.snoc_last]
  exact ⟨fun ⟨u, ⟨x, hx⟩, hψ⟩ ↦ ⟨x, (scaleFormula_eval hL hdvd xs x).mp (by rwa [← hx])⟩,
    fun ⟨x, hx⟩ ↦ ⟨L * x, dvd_mul_right L x, (scaleFormula_eval hL hdvd xs x).mpr hx⟩⟩

/-- Semantics of scaling the last variable in `scaleVar L hL φ`. -/
@[simp] theorem eval_scaleVar (L : ℤ) (hL : 0 < L) (φ : IntQFFormula (n + 1)) (xs : Fin n → ℤ)
    (u : ℤ) :
    (scaleVar L hL φ).eval (Fin.snoc xs u) ↔
      L ∣ u ∧ (scaleFormula L φ).eval (Fin.snoc xs u) := by
  simp only [scaleVar, eval_and, eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_var,
    Fin.snoc_last]

/-- `scaleVar L hL φ` has unit (`0`, `1`, or `-1`) last-variable coefficients. -/
theorem isUnitLastCoeff_scaleVar (L : ℤ) (hL : 0 < L) (φ : IntQFFormula (n + 1)) :
    isUnitLastCoeff (scaleVar L hL φ) :=
  ⟨by dsimp only [isUnitLastCoeff]; simp [IntAffExpr.lastCoeff_def, IntAffExpr.var_def],
    isUnitLastCoeff_scaleFormula L φ⟩

/-- Unit-coefficient predicate on `top`. -/
@[simp] theorem isUnitLastCoeff_top : isUnitLastCoeff (top : IntQFFormula (n + 1)) ↔ True := Iff.rfl

/-- Unit-coefficient predicate on `bot`. -/
@[simp] theorem isUnitLastCoeff_bot : isUnitLastCoeff (bot : IntQFFormula (n + 1)) ↔ True := Iff.rfl

/-- Unit-coefficient predicate on an inequality atom. -/
@[simp] theorem isUnitLastCoeff_nonneg (e : IntAffExpr (n + 1)) :
    isUnitLastCoeff (.atom (.nonneg e)) ↔ e.lastCoeff = 0 ∨ e.lastCoeff = 1 ∨ e.lastCoeff = -1 :=
  Iff.rfl

/-- Unit-coefficient predicate on a divisibility atom. -/
@[simp] theorem isUnitLastCoeff_dvd (m : ℤ) (hm : 0 < m) (e : IntAffExpr (n + 1)) :
    isUnitLastCoeff (.atom (.dvd m hm e)) ↔ e.lastCoeff = 0 ∨ e.lastCoeff = 1 ∨ e.lastCoeff = -1 :=
  Iff.rfl

/-- Unit-coefficient predicate on a conjunction. -/
@[simp] theorem isUnitLastCoeff_and (φ ψ : IntQFFormula (n + 1)) :
    isUnitLastCoeff (.and φ ψ) ↔ isUnitLastCoeff φ ∧ isUnitLastCoeff ψ := Iff.rfl

/-- Unit-coefficient predicate on a disjunction. -/
@[simp] theorem isUnitLastCoeff_or (φ ψ : IntQFFormula (n + 1)) :
    isUnitLastCoeff (.or φ ψ) ↔ isUnitLastCoeff φ ∧ isUnitLastCoeff ψ := Iff.rfl

/-- Divisibility moduli list of `top`. -/
@[simp] theorem dvdModuli_top : (top : IntQFFormula (n + 1)).dvdModuli = [] := rfl

/-- Divisibility moduli list of `bot`. -/
@[simp] theorem dvdModuli_bot : (bot : IntQFFormula (n + 1)).dvdModuli = [] := rfl

/-- Divisibility moduli list of an inequality atom. -/
@[simp] theorem dvdModuli_nonneg (e : IntAffExpr (n + 1)) :
    (atom (.nonneg e)).dvdModuli = [] := rfl

/-- Divisibility moduli list of a divisibility atom. -/
@[simp] theorem dvdModuli_dvd (m : ℤ) (hm : 0 < m) (e : IntAffExpr (n + 1)) :
    (atom (.dvd m hm e)).dvdModuli = if e.lastCoeff = 0 then [] else [m.toNat] := rfl

/-- Divisibility moduli list of a conjunction. -/
@[simp] theorem dvdModuli_and (φ ψ : IntQFFormula (n + 1)) :
    (and φ ψ).dvdModuli = φ.dvdModuli ++ ψ.dvdModuli := rfl

/-- Divisibility moduli list of a disjunction. -/
@[simp] theorem dvdModuli_or (φ ψ : IntQFFormula (n + 1)) :
    (or φ ψ).dvdModuli = φ.dvdModuli ++ ψ.dvdModuli := rfl

end IntQFFormula

/-- Full first-order Presburger arithmetic formulas over `ℤ` (`⊥`, `=`, `≤`, `→`, `∀`). -/
inductive IntPresFormula : ℕ → Type where
  | falsum {n : ℕ} : IntPresFormula n
  | eq {n : ℕ} (e₁ e₂ : IntAffExpr n) : IntPresFormula n
  | le {n : ℕ} (e₁ e₂ : IntAffExpr n) : IntPresFormula n
  | imp {n : ℕ} (φ ψ : IntPresFormula n) : IntPresFormula n
  | all {n : ℕ} (φ : IntPresFormula (n + 1)) : IntPresFormula n

namespace IntPresFormula

/-- Semantics of `IntPresFormula n` at an integer vector `x : Fin n → ℤ`. -/
@[expose] def eval : ∀ {n : ℕ}, IntPresFormula n → (Fin n → ℤ) → Prop
  | _, .falsum, _ => False | _, .eq e₁ e₂, x => e₁.eval x = e₂.eval x
  | _, .le e₁ e₂, x => e₁.eval x ≤ e₂.eval x | _, .imp φ ψ, x => φ.eval x → ψ.eval x
  | _, .all φ, x => ∀ z : ℤ, φ.eval (Fin.snoc x z)

/-- Evaluation of `IntPresFormula.falsum`. -/
@[simp] theorem eval_falsum {n : ℕ} (x : Fin n → ℤ) :
    (falsum : IntPresFormula n).eval x ↔ False := Iff.rfl

/-- Evaluation of `IntPresFormula.eq`. -/
@[simp] theorem eval_eq {n : ℕ} (e₁ e₂ : IntAffExpr n) (x : Fin n → ℤ) :
    (eq e₁ e₂).eval x ↔ e₁.eval x = e₂.eval x := Iff.rfl

/-- Evaluation of `IntPresFormula.le`. -/
@[simp] theorem eval_le {n : ℕ} (e₁ e₂ : IntAffExpr n) (x : Fin n → ℤ) :
    (le e₁ e₂).eval x ↔ e₁.eval x ≤ e₂.eval x := Iff.rfl

/-- Evaluation of `IntPresFormula.imp`. -/
@[simp] theorem eval_imp {n : ℕ} (φ ψ : IntPresFormula n) (x : Fin n → ℤ) :
    (imp φ ψ).eval x ↔ (φ.eval x → ψ.eval x) := Iff.rfl

/-- Evaluation of `IntPresFormula.all`. -/
@[simp] theorem eval_all {n : ℕ} (φ : IntPresFormula (n + 1)) (x : Fin n → ℤ) :
    (all φ).eval x ↔ ∀ z : ℤ, φ.eval (Fin.snoc x z) := Iff.rfl

/-- Translates a `Language.presburger.Term (Fin f ⊕ Fin b)` into `IntAffExpr (f + b)`. -/
@[expose] def ofPresburgerTermGen {f b : ℕ} :
    Language.presburger.Term (Fin f ⊕ Fin b) → IntAffExpr (f + b)
  | .var (.inl i) => .var (Fin.castAdd b i)
  | .var (.inr j) => .var (Fin.natAdd f j)
  | .func .zero _ => 0
  | .func .one _ => .constExpr 1
  | .func .add ts => ofPresburgerTermGen (ts 0) + ofPresburgerTermGen (ts 1)

/-- Soundness of `ofPresburgerTermGen` with respect to `ℕ`-realization. -/
@[simp] theorem eval_ofPresburgerTermGen {f b : ℕ}
    (t : Language.presburger.Term (Fin f ⊕ Fin b)) (vf : Fin f → ℕ) (vb : Fin b → ℕ) :
    (ofPresburgerTermGen t).eval (Nat.cast ∘ Fin.append vf vb) =
      ((t.realize (Sum.elim vf vb) : ℕ) : ℤ) := by
  induction t with
  | var v =>
    rcases v with i | j <;> simp [ofPresburgerTermGen, Fin.append_left, Fin.append_right]
  | func fn ts ih =>
    cases fn
    · dsimp only [ofPresburgerTermGen, Language.Term.realize]
      simp [Language.presburger.funMap_zero]
    · dsimp only [ofPresburgerTermGen, Language.Term.realize]
      simp [Language.presburger.funMap_one]
    · dsimp only [ofPresburgerTermGen, Language.Term.realize]
      simp [Language.presburger.funMap_add, ih]

/-- Translates a `Language.presburger.BoundedFormula (Fin f) b` into `IntPresFormula (f + b)` by
guarding all universal quantifiers with `0 ≤ x_last`. -/
@[expose] def ofPresburgerBoundedFormulaGen (f : ℕ) :
    ∀ {b : ℕ}, Language.presburger.BoundedFormula (Fin f) b → IntPresFormula (f + b)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .eq (ofPresburgerTermGen t₁) (ofPresburgerTermGen t₂)
  | _, .rel r _ => isEmptyElim r
  | _, .imp φ ψ => .imp (ofPresburgerBoundedFormulaGen f φ) (ofPresburgerBoundedFormulaGen f ψ)
  | b, .all φ => .all (.imp (.le 0 (.var (Fin.last (f + b)))) (ofPresburgerBoundedFormulaGen f φ))

/-- Soundness of `ofPresburgerBoundedFormulaGen` with respect to `ℕ`-realization. -/
@[simp] theorem eval_ofPresburgerBoundedFormulaGen (f : ℕ) {b : ℕ}
    (φ : Language.presburger.BoundedFormula (Fin f) b) (vf : Fin f → ℕ) (vb : Fin b → ℕ) :
    (ofPresburgerBoundedFormulaGen f φ).eval (Nat.cast ∘ Fin.append vf vb) ↔ φ.Realize vf vb := by
  induction φ with
  | falsum => dsimp only [ofPresburgerBoundedFormulaGen, Language.BoundedFormula.Realize]; simp
  | equal t₁ t₂ =>
    dsimp only [ofPresburgerBoundedFormulaGen]
    rw [eval_eq, Language.BoundedFormula.Realize, eval_ofPresburgerTermGen,
      eval_ofPresburgerTermGen, Int.natCast_inj]
  | rel r _ => exact isEmptyElim r
  | imp _ _ ih₁ ih₂ =>
    dsimp only [ofPresburgerBoundedFormulaGen]
    simp [Language.BoundedFormula.realize_imp, ih₁, ih₂]
  | @all _ φ₁ ih =>
    dsimp only [ofPresburgerBoundedFormulaGen]
    simp only [eval_all, eval_imp, eval_le, IntAffExpr.eval_zero, IntAffExpr.eval_var,
      Fin.snoc_last, Language.BoundedFormula.realize_all]
    constructor
    · intro h a
      have ha := h (a : ℤ) (Int.natCast_nonneg a)
      rwa [show Fin.snoc (Nat.cast ∘ Fin.append vf vb) (a : ℤ) =
          Nat.cast ∘ Fin.append vf (Fin.snoc vb a) by
        rw [Fin.append_snoc, Fin.comp_snoc], ih] at ha
    · intro h z hz
      have h' := h z.toNat
      have hsnoc : Nat.cast ∘ Fin.append vf (Fin.snoc vb z.toNat) =
          Fin.snoc (Nat.cast ∘ Fin.append vf vb) z := by
        rw [Fin.append_snoc, Fin.comp_snoc, Int.toNat_of_nonneg hz]
      rwa [← ih, hsnoc] at h'

/-- Translates a `Language.presburger.Term (Empty ⊕ Fin n)` into `IntAffExpr n`. -/
@[expose] def ofPresburgerTerm {n : ℕ} : Language.presburger.Term (Empty ⊕ Fin n) → IntAffExpr n
  | .var (.inl e) => isEmptyElim e
  | .var (.inr i) => .var i
  | .func .zero _ => 0
  | .func .one _ => .constExpr 1
  | .func .add ts => ofPresburgerTerm (ts 0) + ofPresburgerTerm (ts 1)

/-- Soundness of `ofPresburgerTerm` with respect to `ℕ`-realization. -/
@[simp] theorem eval_ofPresburgerTerm {n : ℕ} (t : Language.presburger.Term (Empty ⊕ Fin n))
    (xs : Fin n → ℕ) :
    (ofPresburgerTerm t).eval (Nat.cast ∘ xs) =
      ((t.realize (Sum.elim (isEmptyElim : Empty → ℕ) xs) : ℕ) : ℤ) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact isEmptyElim e
    · simp [ofPresburgerTerm]
  | func fn ts ih =>
    cases fn
    · dsimp only [ofPresburgerTerm, Language.Term.realize]; simp [Language.presburger.funMap_zero]
    · dsimp only [ofPresburgerTerm, Language.Term.realize]; simp [Language.presburger.funMap_one]
    · dsimp only [ofPresburgerTerm, Language.Term.realize]
      simp [Language.presburger.funMap_add, ih]

/-- Translates a `Language.presburger.BoundedFormula Empty n` into `IntPresFormula n`. -/
@[expose] def ofPresburgerBoundedFormula :
    ∀ {n : ℕ}, Language.presburger.BoundedFormula Empty n → IntPresFormula n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .eq (ofPresburgerTerm t₁) (ofPresburgerTerm t₂)
  | _, .rel r _ => isEmptyElim r
  | _, .imp φ ψ => .imp (ofPresburgerBoundedFormula φ) (ofPresburgerBoundedFormula ψ)
  | n, .all φ => .all (.imp (.le 0 (.var (Fin.last n))) (ofPresburgerBoundedFormula φ))

/-- Soundness of `ofPresburgerBoundedFormula` with respect to `ℕ`-realization. -/
@[simp] theorem eval_ofPresburgerBoundedFormula {n : ℕ}
    (φ : Language.presburger.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    (ofPresburgerBoundedFormula φ).eval (Nat.cast ∘ xs) ↔ φ.Realize isEmptyElim xs := by
  induction φ with
  | falsum => dsimp only [ofPresburgerBoundedFormula, Language.BoundedFormula.Realize]; simp
  | equal t₁ t₂ =>
    dsimp only [ofPresburgerBoundedFormula]
    rw [eval_eq, Language.BoundedFormula.Realize]
    have h1 := eval_ofPresburgerTerm t₁ xs; have h2 := eval_ofPresburgerTerm t₂ xs
    have helim : (Sum.elim (isEmptyElim : Empty → ℕ) xs) = Sum.elim isEmptyElim xs := rfl
    rw [helim] at h1 h2; rw [h1, h2, Int.natCast_inj]
  | rel r _ => exact isEmptyElim r
  | imp _ _ ih₁ ih₂ =>
    dsimp only [ofPresburgerBoundedFormula]; simp [Language.BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    dsimp only [ofPresburgerBoundedFormula]
    simp only [eval_all, eval_imp, eval_le, IntAffExpr.eval_zero, IntAffExpr.eval_var,
      Fin.snoc_last, Language.BoundedFormula.realize_all]
    constructor
    · intro h a
      have ha := h (a : ℤ) (Int.natCast_nonneg a)
      rwa [(show Fin.snoc (Nat.cast ∘ xs) (a : ℤ) = Nat.cast ∘ Fin.snoc xs a by
        rw [Fin.comp_snoc]), ih] at ha
    · intro h z hz
      have h' := h z.toNat
      rwa [← ih, (show Nat.cast ∘ Fin.snoc xs z.toNat = Fin.snoc (Nat.cast ∘ xs) z by
        rw [Fin.comp_snoc, Int.toNat_of_nonneg hz])] at h'

/-- Translates a `Language.presburger.Formula (Fin n)` into `IntPresFormula n`. -/
@[expose] def ofPresburgerFormula {n : ℕ} (φ : Language.presburger.Formula (Fin n)) :
    IntPresFormula n :=
  ofPresburgerBoundedFormulaGen n (b := 0) φ

/-- Soundness of `ofPresburgerFormula` with respect to `ℕ`-realization. -/
@[simp] theorem eval_ofPresburgerFormula {n : ℕ} (φ : Language.presburger.Formula (Fin n))
    (xs : Fin n → ℕ) : (ofPresburgerFormula φ).eval (Nat.cast ∘ xs) ↔ φ.Realize xs := by
  have happ : Fin.append (n := 0) xs Fin.elim0 = xs := by rw [Fin.append_elim0]; rfl
  have hdef : @default (Fin 0 → ℕ) Unique.instInhabited = Fin.elim0 :=
    Subsingleton.elim _ _
  simpa only [ofPresburgerFormula, happ, Language.Formula.Realize, hdef] using
    eval_ofPresburgerBoundedFormulaGen n φ xs Fin.elim0

/-- Full Cooper quantifier elimination `IntPresFormula n → IntQFFormula n`. -/
@[expose] def elimQuantifiers : ∀ {n : ℕ}, IntPresFormula n → IntQFFormula n
  | _, .falsum => .bot
  | _, .eq e₁ e₂ => .and (.atom (.nonneg (e₁ - e₂))) (.atom (.nonneg (e₂ - e₁)))
  | _, .le e₁ e₂ => .atom (.nonneg (e₂ - e₁))
  | _, .imp φ ψ => .or (elimQuantifiers φ).not (elimQuantifiers ψ)
  | _, .all φ => (elimQuantifiers φ).not.elimLast.not

end IntPresFormula

/-- Semantic soundness of `IntPresFormula.elimQuantifiers` on all `ℤ`-vectors. -/
@[simp] theorem eval_elimQuantifiers {n : ℕ} (φ : IntPresFormula n) (x : Fin n → ℤ) :
    φ.elimQuantifiers.eval x ↔ φ.eval x := by
  induction φ with
  | falsum => dsimp only [IntPresFormula.elimQuantifiers]; simp
  | eq => dsimp only [IntPresFormula.elimQuantifiers]; simp; omega
  | le => dsimp only [IntPresFormula.elimQuantifiers]; simp
  | imp _ _ ih₁ ih₂ => dsimp only [IntPresFormula.elimQuantifiers]; simp [ih₁, ih₂, imp_iff_not_or]
  | all _ ih => dsimp only [IntPresFormula.elimQuantifiers]; simp [ih]

/-- Semantic soundness of Cooper quantifier elimination on `Language.presburger.BoundedFormula`. -/
theorem eval_elimQuantifiers_ofPresburgerBoundedFormula {n : ℕ}
    (φ : Language.presburger.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    (IntPresFormula.ofPresburgerBoundedFormula φ).elimQuantifiers.eval (Nat.cast ∘ xs) ↔
      φ.Realize isEmptyElim xs := by
  rw [eval_elimQuantifiers, IntPresFormula.eval_ofPresburgerBoundedFormula]

/-- Semantic soundness of Cooper quantifier elimination on `Language.presburger.Formula`. -/
theorem eval_elimQuantifiers_ofPresburgerFormula {n : ℕ}
    (φ : Language.presburger.Formula (Fin n)) (xs : Fin n → ℕ) :
    (IntPresFormula.ofPresburgerFormula φ).elimQuantifiers.eval (Nat.cast ∘ xs) ↔
      φ.Realize xs := by
  rw [eval_elimQuantifiers, IntPresFormula.eval_ofPresburgerFormula]

/-! ### 3. Discrete Antiderivatives and Multivariate Polynomial Summation -/

/-- Recursive helper for `discreteAntiDeriv` using descending Pochhammer polynomials. -/
@[expose] noncomputable def discreteAntiDerivAux {S : Type*} [CommRing S] [Algebra ℚ S] :
    ℕ → S[X] → S[X]
  | 0, _ => 0
  | d + 1, Q =>
    let c := Q.coeff d
    Polynomial.C ((((d + 1 : ℕ) : ℚ)⁻¹) • c) * descPochhammer S (d + 1) +
      discreteAntiDerivAux d (Q - Polynomial.C c * descPochhammer S d)

/-- Discrete polynomial antiderivative `Δ⁻¹ Q` satisfying `(Δ⁻¹ Q)(X + 1) - (Δ⁻¹ Q)(X) = Q(X)`. -/
@[expose] noncomputable def discreteAntiDeriv {S : Type*} [CommRing S] [Algebra ℚ S] (Q : S[X]) :
    S[X] :=
  discreteAntiDerivAux (Q.natDegree + 1) Q

/-- Unfolding definition of `discreteAntiDeriv`. -/
theorem discreteAntiDeriv_def {S : Type*} [CommRing S] [Algebra ℚ S] (Q : S[X]) :
    discreteAntiDeriv Q = discreteAntiDerivAux (Q.natDegree + 1) Q := rfl

private lemma discreteAntiDerivAux_spec {S : Type*} [CommRing S] [Nontrivial S]
    [NoZeroDivisors S] [Algebra ℚ S] :
    ∀ (d : ℕ) (Q : S[X]), Q.degree < (d : WithBot ℕ) →
      (discreteAntiDerivAux d Q).comp (Polynomial.X + 1) - discreteAntiDerivAux d Q = Q := by
  intro d; induction d with
  | zero =>
    intro Q hQ; have h0 : Q = 0 := by
      by_contra hne; rw [Polynomial.degree_eq_natDegree hne] at hQ
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hQ)
    simp [discreteAntiDerivAux, h0]
  | succ d ih =>
    intro Q hQ; set c := Q.coeff d
    set P₀ := Polynomial.C ((((d + 1 : ℕ) : ℚ)⁻¹) • c) * descPochhammer S (d + 1)
    -- Step 1: Forward-difference identity for the leading Pochhammer term.
    have hpoch : (descPochhammer S (d + 1)).comp (Polynomial.X + 1) - descPochhammer S (d + 1) =
        Polynomial.C ((d + 1 : ℕ) : S) * descPochhammer S d := by
      conv_lhs =>
        arg 1; rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp,
          Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
          add_sub_cancel_right, Polynomial.comp_X]
      rw [descPochhammer_succ_right, Polynomial.C_eq_natCast]; push_cast; ring
    have hP₀ : P₀.comp (Polynomial.X + 1) - P₀ = Polynomial.C c * descPochhammer S d := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, hpoch, ← mul_assoc, ← Polynomial.C_mul]
      congr 2; have hdne : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      calc ((((d + 1 : ℕ) : ℚ)⁻¹) • c) * ((d + 1 : ℕ) : S)
          = ((((d + 1 : ℕ) : ℚ)⁻¹) • c) * (((d + 1 : ℕ) : ℚ) • (1 : S)) := by
            simp [Algebra.smul_def]
        _ = ((((d + 1 : ℕ) : ℚ)⁻¹ * ((d + 1 : ℕ) : ℚ)) • c) := by
            rw [smul_mul_smul_comm, mul_one]
        _ = c := by rw [inv_mul_cancel₀ hdne, one_smul]
    -- Step 2: Subtracting `C c * descPochhammer S d` strictly lowers the degree bound below `d`.
    have hsub_deg : (Q - Polynomial.C c * descPochhammer S d).degree < (d : WithBot ℕ) := by
      by_cases hlt : Q.degree < (d : WithBot ℕ)
      · have hc0 : c = 0 := Polynomial.coeff_eq_zero_of_degree_lt hlt
        simp only [c, hc0, Polynomial.C_0, zero_mul, sub_zero]; exact hlt
      · have hne : Q ≠ 0 := fun h0 ↦ hlt (by simp [h0])
        have hdeg : Q.natDegree = d := by
          rw [Polynomial.degree_eq_natDegree hne] at hQ hlt
          exact le_antisymm (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hQ))
            (not_lt.mp fun h ↦ hlt (WithBot.coe_lt_coe.mpr h))
        have hmon : (descPochhammer S d).Monic := monic_descPochhammer S d
        have hc0 : c ≠ 0 := by
          change Q.coeff d ≠ 0; rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
        have hcd : (Polynomial.C c * descPochhammer S d).degree = (d : WithBot ℕ) := by
          rw [Polynomial.degree_C_mul hc0, Polynomial.degree_eq_natDegree hmon.ne_zero,
            descPochhammer_natDegree S d]
        have hlc : Q.leadingCoeff = (Polynomial.C c * descPochhammer S d).leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one,
            Polynomial.leadingCoeff, hdeg]
        have hlt' := Polynomial.degree_sub_lt_left
          (by rw [Polynomial.degree_eq_natDegree hne, hdeg, hcd]) hne hlc
        rwa [Polynomial.degree_eq_natDegree hne, hdeg] at hlt'
    dsimp only [discreteAntiDerivAux]
    rw [Polynomial.add_comp, add_sub_add_comm, hP₀,
      ih (Q - Polynomial.C c * descPochhammer S d) hsub_deg]; ring

/-- Fundamental difference equation `(Δ⁻¹ Q)(X + 1) - (Δ⁻¹ Q)(X) = Q(X)`. -/
@[simp] theorem discreteAntiDeriv_comp_X_add_one_sub {S : Type*} [CommRing S] [Nontrivial S]
    [NoZeroDivisors S] [Algebra ℚ S] (Q : S[X]) :
    (discreteAntiDeriv Q).comp (Polynomial.X + 1) - discreteAntiDeriv Q = Q := by
  rw [discreteAntiDeriv_def]
  exact discreteAntiDerivAux_spec (Q.natDegree + 1) Q
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))

private lemma eval_sub_eq_sum_Ico_of_comp_X_add_one_sub {R Q : ℚ[X]}
    (h : R.comp (Polynomial.X + 1) - R = Q) {A B : ℤ} (hAB : A ≤ B) :
    R.eval (B : ℚ) - R.eval (A : ℚ) = ∑ t ∈ Ico A B, Q.eval (t : ℚ) := by
  obtain ⟨k, rfl⟩ := Int.le.dest hAB
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    show (A + (k : ℤ) - A).toNat = k by omega]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc, ← ih (by omega)]
    have hev := congrArg (Polynomial.eval ((A + (k : ℤ) : ℤ) : ℚ)) h
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at hev
    push_cast at hev ⊢; linarith

/-- Discrete telescoping summation over integer half-open intervals `[A, B)`:
`(Δ⁻¹ Q)(B) - (Δ⁻¹ Q)(A) = ∑ t ∈ Ico A B, Q(t)` whenever `A ≤ B`. -/
theorem discreteAntiDeriv_eval_sub_eq_sum (Q : ℚ[X]) {A B : ℤ} (hAB : A ≤ B) :
    (discreteAntiDeriv Q).eval (B : ℚ) - (discreteAntiDeriv Q).eval (A : ℚ) =
      ∑ t ∈ Ico A B, Q.eval (t : ℚ) :=
  eval_sub_eq_sum_Ico_of_comp_X_add_one_sub (discreteAntiDeriv_comp_X_add_one_sub Q) hAB

/-- Algebra equivalence isolating `Fin.last m` of `MvPolynomial (Fin (m + 1)) ℚ`. -/
@[expose] noncomputable def mvPolyToPolyLast (m : ℕ) :
    MvPolynomial (Fin (m + 1)) ℚ ≃ₐ[ℚ] (MvPolynomial (Fin m) ℚ)[X] :=
  let e : Fin (m + 1) ≃ Option (Fin m) :=
    { toFun := Fin.lastCases none some
      invFun := fun o ↦ Option.elim o (Fin.last m) Fin.castSucc
      left_inv := fun i ↦ by cases i using Fin.lastCases <;> simp
      right_inv := fun o ↦ by cases o <;> simp }
  (MvPolynomial.renameEquiv ℚ e).trans (MvPolynomial.optionEquivLeft ℚ (Fin m))

/-- Evaluation compatibility for `mvPolyToPolyLast` on `Fin.snoc xs y`. -/
@[simp] theorem eval_mvPolyToPolyLast {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ)
    (xs : Fin m → ℚ) (y : ℚ) :
    Polynomial.eval y (Polynomial.map (MvPolynomial.eval xs) (mvPolyToPolyLast m P)) =
      P.eval (Fin.snoc xs y) := by
  dsimp only [mvPolyToPolyLast]
  rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    ← MvPolynomial.optionEquivLeft_elim_eval (R := ℚ) (S₁ := Fin m) xs y, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ ?_)
  cases i using Fin.lastCases <;> simp

/-- Multivariate polynomial over `Fin m` computing the affine interval sum
`∑ t ∈ Ico a b, P (Fin.snoc xs (α * t + β))` whenever `A.eval xs = a ≤ b = B.eval xs`. -/
@[expose] noncomputable def sumPolyLast {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ) (α β : ℚ)
    (A B : MvPolynomial (Fin m) ℚ) : MvPolynomial (Fin m) ℚ :=
  let Q₁ := (mvPolyToPolyLast m P).comp
    (Polynomial.C (MvPolynomial.C α) * Polynomial.X + Polynomial.C (MvPolynomial.C β))
  (discreteAntiDeriv Q₁).eval B - (discreteAntiDeriv Q₁).eval A

/-- Unfolding definition of `sumPolyLast`. -/
theorem sumPolyLast_def {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ) (α β : ℚ)
    (A B : MvPolynomial (Fin m) ℚ) :
    sumPolyLast P α β A B =
      (discreteAntiDeriv ((mvPolyToPolyLast m P).comp
        (Polynomial.C (MvPolynomial.C α) * Polynomial.X +
          Polynomial.C (MvPolynomial.C β)))).eval B -
      (discreteAntiDeriv ((mvPolyToPolyLast m P).comp
        (Polynomial.C (MvPolynomial.C α) * Polynomial.X +
          Polynomial.C (MvPolynomial.C β)))).eval A := rfl

/-- Soundness of `sumPolyLast`: when `A.eval xs = (a : ℚ)` and `B.eval xs = (b : ℚ)` with `a ≤ b`,
`(sumPolyLast P α β A B).eval xs = ∑ t ∈ Ico a b, P.eval (Fin.snoc xs (α * t + β))`. -/
theorem eval_sumPolyLast {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ) (α β : ℚ)
    (A B : MvPolynomial (Fin m) ℚ) (xs : Fin m → ℚ) {a b : ℤ}
    (hA : A.eval xs = (a : ℚ)) (hB : B.eval xs = (b : ℚ)) (hab : a ≤ b) :
    (sumPolyLast P α β A B).eval xs =
      ∑ t ∈ Ico a b, P.eval (Fin.snoc xs (α * (t : ℚ) + β)) := by
  let ev : MvPolynomial (Fin m) ℚ →+* ℚ := MvPolynomial.eval xs
  let Q₁ := (mvPolyToPolyLast m P).comp
    (Polynomial.C (MvPolynomial.C α) * Polynomial.X + Polynomial.C (MvPolynomial.C β))
  let R₁ := discreteAntiDeriv Q₁
  have hcomp : (R₁.map ev).comp (Polynomial.X + 1) - R₁.map ev = Q₁.map ev := by
    rw [← Polynomial.map_X (f := ev), ← Polynomial.map_one ev, ← Polynomial.map_add,
      ← Polynomial.map_comp, ← Polynomial.map_sub, discreteAntiDeriv_comp_X_add_one_sub]
  have hL : (sumPolyLast P α β A B).eval xs =
      (R₁.map ev).eval (b : ℚ) - (R₁.map ev).eval (a : ℚ) := by
    change ev (R₁.eval B - R₁.eval A) = _
    rw [map_sub, ← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.eval_map, hA, hB]
  rw [hL, eval_sub_eq_sum_Ico_of_comp_X_add_one_sub hcomp hab]
  refine sum_congr rfl fun t _ ↦ ?_
  dsimp only [Q₁]
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]
  simp only [ev, MvPolynomial.eval_C, eval_mvPolyToPolyLast]

/-- Lifts an `IntAffExpr m` to a linear polynomial in `MvPolynomial (Fin m) ℚ`. -/
@[expose] noncomputable def IntAffExpr.toMvPolyRat {m : ℕ} (e : IntAffExpr m) :
    MvPolynomial (Fin m) ℚ :=
  MvPolynomial.C (e.const : ℚ) + ∑ i : Fin m, MvPolynomial.C (e.coeff i : ℚ) * MvPolynomial.X i

/-- Unfolding definition of `IntAffExpr.toMvPolyRat`. -/
theorem IntAffExpr.toMvPolyRat_def {m : ℕ} (e : IntAffExpr m) :
    e.toMvPolyRat = MvPolynomial.C (e.const : ℚ) +
      ∑ i : Fin m, MvPolynomial.C (e.coeff i : ℚ) * MvPolynomial.X i := rfl

/-- Evaluation of `IntAffExpr.toMvPolyRat` agrees with `IntAffExpr.eval` cast to `ℚ`. -/
@[simp] theorem IntAffExpr.eval_toMvPolyRat {m : ℕ} (e : IntAffExpr m) (xs : Fin m → ℤ) :
    e.toMvPolyRat.eval (fun i ↦ (xs i : ℚ)) = (e.eval xs : ℚ) := by
  simp [IntAffExpr.toMvPolyRat_def, IntAffExpr.eval_def]

/-- Computable Boolean evaluator for `IntQFFormula n`. -/
@[expose] def IntQFFormula.decideEval {n : ℕ} : IntQFFormula n → (Fin n → ℤ) → Bool
  | .top, _ => true | .bot, _ => false
  | .atom (.nonneg e), x => decide (0 ≤ e.eval x)
  | .atom (.dvd d _ e), x => decide (d ∣ e.eval x)
  | .and φ ψ, x => φ.decideEval x && ψ.decideEval x
  | .or φ ψ, x => φ.decideEval x || ψ.decideEval x

/-- Equivalence between `IntQFFormula.decideEval` and `IntQFFormula.eval`. -/
theorem IntQFFormula.decideEval_eq_true {n : ℕ} (φ : IntQFFormula n) (x : Fin n → ℤ) :
    φ.decideEval x = true ↔ φ.eval x := by
  induction φ with
  | top | bot => simp [decideEval]
  | atom a => cases a <;> simp [decideEval]
  | and _ _ ih₁ ih₂ => simp [decideEval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [decideEval, ih₁, ih₂]

instance {n : ℕ} (a : IntAffAtom n) (x : Fin n → ℤ) : Decidable (a.eval x) :=
  match a with
  | .nonneg e => inferInstanceAs (Decidable (0 ≤ e.eval x))
  | .dvd d _ e => inferInstanceAs (Decidable (d ∣ e.eval x))

instance {n : ℕ} (φ : IntQFFormula n) (x : Fin n → ℤ) : Decidable (φ.eval x) :=
  decidable_of_iff (φ.decideEval x = true) (φ.decideEval_eq_true x)

end FirstOrder.Presburger
