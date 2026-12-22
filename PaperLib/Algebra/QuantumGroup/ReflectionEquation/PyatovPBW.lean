/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pyatov's PBW Presentation for Two- and Three-Dimensional Reflection Matrices

This module develops a reflection-verified noncommutative polynomial straightening engine over
canonical Laurent polynomials in $\mathbb{Z}[q, q^{-1}]$ and establishes Pyatov's
Poincaré–Birkhoff–Witt (PBW) presentations for $2 \times 2$ and $3 \times 3$ reflection matrices
over an arbitrary commutative ring $R_0$ and associative $R_0$-algebra $A$ at $q \in R_0^\times$.

## Main declarations

* `ReflectionEquation.LPoly`, `ReflectionEquation.NCPoly`, `ReflectionEquation.pbwRule9`,
  `ReflectionEquation.NCPoly9`, `ReflectionEquation.pbwRule4`, `ReflectionEquation.NCPoly4`:
  canonical Laurent polynomials and noncommutative PBW normal-form engines.
* `ReflectionEquation.idx3`, `ReflectionEquation.vars3`, `ReflectionEquation.vars3_idx3`,
  `ReflectionEquation.idx2`, `ReflectionEquation.vars2`, `ReflectionEquation.vars2_idx2`:
  PBW generator indexings and variable assignments for $3 \times 3$ and $2 \times 2$ matrices.
* `Matrix.IsPyatovPBW3`, `Matrix.isPyatovPBW3_def`,
  `ReflectionEquation.pbw3_rules_of_isPyatovPBW3`,
  `Matrix.isReflectionMatrix_fin_three_iff_pbw`: Pyatov's $3 \times 3$ PBW presentation and
  equivalence with `Matrix.IsReflectionMatrix`.
* `Matrix.IsPyatovPBW2`, `Matrix.isPyatovPBW2_def`,
  `ReflectionEquation.pbw2_rules_of_isPyatovPBW2`,
  `Matrix.isReflectionMatrix_fin_two_iff_pbw`: Pyatov's $2 \times 2$ PBW presentation and
  equivalence with `Matrix.IsReflectionMatrix`.

## References

* Dmitry V. Talalaev, *RE-algebras, quasi-determinants and the full Toda system*,
  arXiv:2406.07434 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ReflectionEquation

/-! ### 1. Canonical Laurent Polynomials in `ℤ[q, q⁻¹]` -/

/-- Canonical Laurent polynomial in `ℤ[q, q⁻¹]` as an exponent-sorted association list. -/
abbrev LPoly : Type := List (ℤ × ℤ)

namespace LPoly
/-- Zero Laurent polynomial `0`. -/
def zero : LPoly := []

theorem zero_def : zero = [] := rfl

/-- Unit Laurent polynomial `1`. -/
def one : LPoly := [(0, 1)]

theorem one_def : one = [(0, 1)] := rfl

/-- Monomial Laurent polynomial `q^k`. -/
def qPow (k : ℤ) : LPoly := [(k, 1)]

theorem qPow_def (k : ℤ) : qPow k = [(k, 1)] := rfl

/-- Hecke parameter Laurent polynomial `q - q⁻¹`. -/
def lam : LPoly := [(-1, -1), (1, 1)]

theorem lam_def : lam = [(-1, -1), (1, 1)] := rfl

/-- Insert the Laurent term `c · q^k` into an exponent-sorted association list. -/
def insertTerm (k c : ℤ) : LPoly → LPoly
  | [] => if c = 0 then [] else [(k, c)]
  | (k', c') :: rest =>
      if k < k' then if c = 0 then (k', c') :: rest else (k, c) :: (k', c') :: rest
      else if k = k' then if c + c' = 0 then rest else (k, c + c') :: rest
      else (k', c') :: insertTerm k c rest

theorem insertTerm_def (k c : ℤ) (p : LPoly) : insertTerm k c p = match p with
    | [] => if c = 0 then [] else [(k, c)]
    | (k', c') :: rest =>
        if k < k' then if c = 0 then (k', c') :: rest else (k, c) :: (k', c') :: rest
        else if k = k' then if c + c' = 0 then rest else (k, c + c') :: rest
        else (k', c') :: insertTerm k c rest := by cases p <;> rfl

/-- Sum of two canonical Laurent polynomials. -/
def add (p₁ p₂ : LPoly) : LPoly := p₁.foldl (fun acc t ↦ insertTerm t.1 t.2 acc) p₂

theorem add_def (p₁ p₂ : LPoly) :
    add p₁ p₂ = p₁.foldl (fun acc t ↦ insertTerm t.1 t.2 acc) p₂ := rfl

/-- Negation of a canonical Laurent polynomial. -/
def neg (p : LPoly) : LPoly := p.map fun t ↦ (t.1, -t.2)

theorem neg_def (p : LPoly) : neg p = p.map fun t ↦ (t.1, -t.2) := rfl

/-- Difference of two canonical Laurent polynomials. -/
def sub (p₁ p₂ : LPoly) : LPoly := add p₁ (neg p₂)

theorem sub_def (p₁ p₂ : LPoly) : sub p₁ p₂ = add p₁ (neg p₂) := rfl

/-- Multiply a canonical Laurent polynomial by a single term `c · q^k`. -/
def mulTerm (k c : ℤ) (p : LPoly) : LPoly :=
  p.foldl (fun acc t ↦ insertTerm (k + t.1) (c * t.2) acc) []

theorem mulTerm_def (k c : ℤ) (p : LPoly) :
    mulTerm k c p = p.foldl (fun acc t ↦ insertTerm (k + t.1) (c * t.2) acc) [] := rfl

/-- Product of two canonical Laurent polynomials. -/
def mul (p₁ p₂ : LPoly) : LPoly := p₁.foldl (fun acc t ↦ add acc (mulTerm t.1 t.2 p₂)) []

theorem mul_def (p₁ p₂ : LPoly) :
    mul p₁ p₂ = p₁.foldl (fun acc t ↦ add acc (mulTerm t.1 t.2 p₂)) [] := rfl

section Eval
variable {R₀ : Type*} [CommRing R₀]
/-- Evaluate a canonical Laurent polynomial at a unit `q : R₀ˣ` in a commutative ring `R₀`. -/
def eval (q : R₀ˣ) (p : LPoly) : R₀ :=
  p.foldr (fun t acc ↦ (t.2 : R₀) * ((q ^ t.1 : R₀ˣ) : R₀) + acc) 0

theorem eval_def (q : R₀ˣ) (p : LPoly) :
    eval q p = p.foldr (fun t acc ↦ (t.2 : R₀) * ((q ^ t.1 : R₀ˣ) : R₀) + acc) 0 := rfl

@[simp] theorem eval_nil (q : R₀ˣ) : eval q [] = 0 := rfl

@[simp] theorem eval_cons (q : R₀ˣ) (t : ℤ × ℤ) (rest : LPoly) :
    eval q (t :: rest) = (t.2 : R₀) * ((q ^ t.1 : R₀ˣ) : R₀) + eval q rest := rfl

@[simp, grind =] theorem eval_zero (q : R₀ˣ) : eval q zero = 0 := rfl

@[simp, grind =] theorem eval_one (q : R₀ˣ) : eval q one = 1 := by simp [one]

@[simp, grind =] theorem eval_qPow (q : R₀ˣ) (k : ℤ) :
    eval q (qPow k) = ((q ^ k : R₀ˣ) : R₀) := by simp [qPow]

theorem eval_qPow_neg_nat (q : R₀ˣ) (k : ℕ) :
    eval q (qPow (-(k : ℤ))) = ((q⁻¹ : R₀ˣ) : R₀) ^ k := by
  rw [eval_qPow, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

theorem eval_qPow_nat (q : R₀ˣ) (k : ℕ) : eval q (qPow (k : ℤ)) = (q : R₀) ^ k := by
  rw [eval_qPow, zpow_natCast, Units.val_pow_eq_pow_val]

theorem eval_qPow_neg_five (q : R₀ˣ) : eval q (qPow (-5)) = ((q⁻¹ : R₀ˣ) : R₀) ^ 5 :=
  eval_qPow_neg_nat q 5

theorem eval_qPow_neg_four (q : R₀ˣ) : eval q (qPow (-4)) = ((q⁻¹ : R₀ˣ) : R₀) ^ 4 :=
  eval_qPow_neg_nat q 4

theorem eval_qPow_neg_three (q : R₀ˣ) : eval q (qPow (-3)) = ((q⁻¹ : R₀ˣ) : R₀) ^ 3 :=
  eval_qPow_neg_nat q 3

theorem eval_qPow_neg_two (q : R₀ˣ) : eval q (qPow (-2)) = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 :=
  eval_qPow_neg_nat q 2

theorem eval_qPow_neg_one (q : R₀ˣ) : eval q (qPow (-1)) = ((q⁻¹ : R₀ˣ) : R₀) := by simp [eval_qPow]

theorem eval_qPow_one (q : R₀ˣ) : eval q (qPow 1) = (q : R₀) := by simp [eval_qPow]

theorem eval_qPow_two (q : R₀ˣ) : eval q (qPow 2) = (q : R₀) ^ 2 := eval_qPow_nat q 2

@[simp, grind =] theorem eval_lam (q : R₀ˣ) :
    eval q lam = (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) := by simp [lam]; ring

private theorem eval_insertTerm (q : R₀ˣ) (k c : ℤ) (p : LPoly) :
    eval q (insertTerm k c p) = (c : R₀) * ((q ^ k : R₀ˣ) : R₀) + eval q p := by
  induction p with
  | nil => dsimp only [insertTerm]; by_cases h : c = 0 <;> simp [h]
  | cons t rest ih =>
      rcases t with ⟨k', c'⟩; dsimp only [insertTerm]; split_ifs with h1 h2 h3 h4
      · simp [h2]
      · rw [eval_cons]
      · subst h3; rw [eval_cons, ← add_assoc, ← add_mul, ← Int.cast_add, h4]; simp
      · subst h3; simp [eval_cons, Int.cast_add]; ring
      · rw [eval_cons, ih, eval_cons]; ring

private theorem eval_foldl_insertTerm (q : R₀ˣ) (l acc : LPoly) :
    eval q (l.foldl (fun a t ↦ insertTerm t.1 t.2 a) acc) = eval q l + eval q acc := by
  induction l generalizing acc with
  | nil => simp
  | cons t rest ih => simp only [List.foldl_cons, eval_cons, ih, eval_insertTerm]; ring

@[simp, grind =] theorem eval_add (q : R₀ˣ) (p₁ p₂ : LPoly) :
    eval q (add p₁ p₂) = eval q p₁ + eval q p₂ := eval_foldl_insertTerm q p₁ p₂

@[simp, grind =] theorem eval_neg (q : R₀ˣ) (p : LPoly) : eval q (neg p) = -eval q p := by
  induction p with
  | nil => simp [neg]
  | cons t rest ih => rw [neg, List.map_cons, eval_cons, eval_cons, ← neg, ih, Int.cast_neg]; ring

@[simp, grind =] theorem eval_sub (q : R₀ˣ) (p₁ p₂ : LPoly) :
    eval q (sub p₁ p₂) = eval q p₁ - eval q p₂ := by rw [sub, eval_add, eval_neg, sub_eq_add_neg]

private theorem eval_foldl_mulTerm (q : R₀ˣ) (k c : ℤ) (l acc : LPoly) :
    eval q (l.foldl (fun a t ↦ insertTerm (k + t.1) (c * t.2) a) acc) =
      ((c : R₀) * ((q ^ k : R₀ˣ) : R₀)) * eval q l + eval q acc := by
  induction l generalizing acc with
  | nil => simp
  | cons t rest ih =>
      simp only [List.foldl_cons, eval_cons, ih, eval_insertTerm, Int.cast_mul, zpow_add,
        Units.val_mul]; ring

private theorem eval_mulTerm (q : R₀ˣ) (k c : ℤ) (p : LPoly) :
    eval q (mulTerm k c p) = ((c : R₀) * ((q ^ k : R₀ˣ) : R₀)) * eval q p := by
  rw [mulTerm]; simpa using eval_foldl_mulTerm q k c p []

private theorem eval_foldl_mul (q : R₀ˣ) (p₁ p₂ acc : LPoly) :
    eval q (p₁.foldl (fun a t ↦ add a (mulTerm t.1 t.2 p₂)) acc) =
      eval q acc + eval q p₁ * eval q p₂ := by
  induction p₁ generalizing acc with
  | nil => simp
  | cons t rest ih => simp only [List.foldl_cons, eval_cons, ih, eval_add, eval_mulTerm]; ring

@[simp, grind =] theorem eval_mul (q : R₀ˣ) (p₁ p₂ : LPoly) :
    eval q (mul p₁ p₂) = eval q p₁ * eval q p₂ := by
  rw [mul]; simpa using eval_foldl_mul q p₁ p₂ []
end Eval
end LPoly

/-! ### 2. Noncommutative PBW Polynomial Engine (`NCPoly9` and `NCPoly4`) -/

/-- Noncommutative polynomial in `m` ordered generators over `LPoly`. -/
abbrev NCPoly (m : ℕ) : Type := List (List (Fin m) × LPoly)

namespace NCPoly
variable {m : ℕ}
/-- Lexicographic comparison on generator words in `Fin m`. -/
def cmpWord : List (Fin m) → List (Fin m) → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      if (x : ℕ) < (y : ℕ) then .lt else if (x : ℕ) > (y : ℕ) then .gt else cmpWord xs ys

private theorem cmpWord_eq : ∀ w₁ w₂ : List (Fin m), cmpWord w₁ w₂ = .eq → w₁ = w₂
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      dsimp only [cmpWord] at h; split_ifs at h with h1 h2
      rw [Fin.ext (Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)), cmpWord_eq xs ys h]

/-- Evaluate a word of generators `List (Fin m)` in a ring `A` along `g : Fin m → A`. -/
def evalWord {A : Type*} [Ring A] (g : Fin m → A) : List (Fin m) → A
  | [] => 1 | x :: xs => g x * evalWord g xs

@[simp] theorem evalWord_nil {A : Type*} [Ring A] (g : Fin m → A) : evalWord g [] = 1 := rfl

@[simp] theorem evalWord_cons {A : Type*} [Ring A] (g : Fin m → A) (x : Fin m)
    (xs : List (Fin m)) : evalWord g (x :: xs) = g x * evalWord g xs := rfl

@[simp] theorem evalWord_append {A : Type*} [Ring A] (g : Fin m → A) (w₁ w₂ : List (Fin m)) :
    evalWord g (w₁ ++ w₂) = evalWord g w₁ * evalWord g w₂ := by
  induction w₁ with | nil => simp | cons x xs ih => simp [ih, mul_assoc]

/-- Insert a monomial `(w, c)` into a word-sorted noncommutative polynomial. -/
def insertMonomial (w : List (Fin m)) (c : LPoly) : NCPoly m → NCPoly m
  | [] => if c.isEmpty then [] else [(w, c)]
  | (w', c') :: rest =>
      match cmpWord w w' with
      | .lt => if c.isEmpty then (w', c') :: rest else (w, c) :: (w', c') :: rest
      | .eq => let s := LPoly.add c c'; if s.isEmpty then rest else (w, s) :: rest
      | .gt => (w', c') :: insertMonomial w c rest

/-- Sum of two noncommutative polynomials. -/
def addPoly (p₁ p₂ : NCPoly m) : NCPoly m :=
  p₁.foldl (fun acc t ↦ insertMonomial t.1 t.2 acc) p₂

/-- Negation of a noncommutative polynomial. -/
def negPoly (p : NCPoly m) : NCPoly m := p.map fun t ↦ (t.1, LPoly.neg t.2)

/-- Difference of two noncommutative polynomials. -/
def subPoly (p₁ p₂ : NCPoly m) : NCPoly m := addPoly p₁ (negPoly p₂)

/-- Scale a noncommutative polynomial by a Laurent polynomial `c : LPoly`. -/
def scalePoly (c : LPoly) (p : NCPoly m) : NCPoly m :=
  p.foldl (fun acc t ↦ insertMonomial t.1 (LPoly.mul c t.2) acc) []

/-- Left-multiply a noncommutative polynomial by a single monomial `(w, c)`. -/
def mulTermPoly (w : List (Fin m)) (c : LPoly) (p : NCPoly m) : NCPoly m :=
  p.foldl (fun acc t ↦ insertMonomial (w ++ t.1) (LPoly.mul c t.2) acc) []

/-- Product of two noncommutative polynomials. -/
def mulPoly (p₁ p₂ : NCPoly m) : NCPoly m :=
  p₁.foldl (fun acc t ↦ addPoly acc (mulTermPoly t.1 t.2 p₂)) []

/-- Single-generator monomial `x` in `NCPoly m`. -/
def var (x : Fin m) : NCPoly m := [([x], LPoly.one)]

/-- Quadratic monomial `c · x y` in `NCPoly m`. -/
def term2 (c : LPoly) (x y : Fin m) : NCPoly m := [([x, y], c)]

/-- Single leftmost inversion-straightening step on a word using `rule`. -/
def stepWord (rule : Fin m → Fin m → NCPoly m) : List (Fin m) → NCPoly m
  | [] => [([], LPoly.one)] | [x] => [([x], LPoly.one)]
  | x :: y :: rest =>
      if (x : ℕ) ≤ (y : ℕ) then mulTermPoly [x] LPoly.one (stepWord rule (y :: rest))
      else mulPoly (rule x y) [(rest, LPoly.one)]

/-- Apply one straightening pass across all monomials of `p : NCPoly m`. -/
def stepPoly (rule : Fin m → Fin m → NCPoly m) (p : NCPoly m) : NCPoly m :=
  p.foldl (fun acc t ↦ addPoly acc (scalePoly t.2 (stepWord rule t.1))) []

/-- Iterate `stepPoly rule` `k` times to straighten `NCPoly m` toward PBW normal form. -/
def normPoly (rule : Fin m → Fin m → NCPoly m) (k : ℕ) : NCPoly m → NCPoly m :=
  (stepPoly rule)^[k]

section Eval
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
/-- Evaluate a noncommutative polynomial over `LPoly` in an `R₀`-algebra `A`. -/
def eval (q : R₀ˣ) (g : Fin m → A) (p : NCPoly m) : A :=
  p.foldr (fun t acc ↦ LPoly.eval q t.2 • evalWord g t.1 + acc) 0

@[simp] theorem eval_nil (q : R₀ˣ) (g : Fin m → A) : eval q g ([] : NCPoly m) = 0 := rfl

@[simp] theorem eval_cons (q : R₀ˣ) (g : Fin m → A) (t : List (Fin m) × LPoly)
    (rest : NCPoly m) :
    eval q g (t :: rest) = LPoly.eval q t.2 • evalWord g t.1 + eval q g rest := rfl

private theorem eval_isEmpty (q : R₀ˣ) (c : LPoly) (hc : c.isEmpty = true) :
    LPoly.eval q c = 0 := by cases c <;> simp at hc ⊢

private theorem eval_insertMonomial (q : R₀ˣ) (g : Fin m → A) (w : List (Fin m)) (c : LPoly)
    (p : NCPoly m) :
    eval q g (insertMonomial w c p) = LPoly.eval q c • evalWord g w + eval q g p := by
  induction p with
  | nil =>
      by_cases hc : c.isEmpty = true
      · simp [insertMonomial, hc, eval_isEmpty q c hc]
      · simp [insertMonomial, hc]
  | cons t rest ih =>
      rcases t with ⟨w', c'⟩; dsimp only [insertMonomial]; cases hcmp : cmpWord w w'
      · by_cases hc : c.isEmpty = true
        · simp [hc, eval_isEmpty q c hc]
        · simp [hc, eval_cons]
      · have hw : w = w' := cmpWord_eq w w' hcmp
        subst hw; by_cases hs : (LPoly.add c c').isEmpty = true
        · have h0 : LPoly.eval q c + LPoly.eval q c' = 0 := by
            rw [← LPoly.eval_add]; exact eval_isEmpty q _ hs
          simp only [hs, ↓reduceIte, eval_cons, ← add_assoc, ← add_smul, h0, zero_smul, zero_add]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, eval_cons, eval_cons, LPoly.eval_add,
            add_smul, add_assoc]
      · simp only [eval_cons, ih]; abel

private theorem eval_foldl_insertMonomial (q : R₀ˣ) (g : Fin m → A) (l acc : NCPoly m) :
    eval q g (l.foldl (fun a t ↦ insertMonomial t.1 t.2 a) acc) = eval q g l + eval q g acc := by
  induction l generalizing acc with
  | nil => simp
  | cons t rest ih => simp only [List.foldl_cons, eval_cons, ih, eval_insertMonomial]; abel

@[simp] theorem eval_addPoly (q : R₀ˣ) (g : Fin m → A) (p₁ p₂ : NCPoly m) :
    eval q g (addPoly p₁ p₂) = eval q g p₁ + eval q g p₂ := eval_foldl_insertMonomial q g p₁ p₂

@[simp] theorem eval_negPoly (q : R₀ˣ) (g : Fin m → A) (p : NCPoly m) :
    eval q g (negPoly p) = -eval q g p := by
  induction p with
  | nil => simp [negPoly]
  | cons t rest ih =>
      rw [negPoly, List.map_cons, eval_cons, eval_cons, ← negPoly, ih, LPoly.eval_neg,
        neg_smul, neg_add]

@[simp] theorem eval_subPoly (q : R₀ˣ) (g : Fin m → A) (p₁ p₂ : NCPoly m) :
    eval q g (subPoly p₁ p₂) = eval q g p₁ - eval q g p₂ := by
  rw [subPoly, eval_addPoly, eval_negPoly, sub_eq_add_neg]

private theorem eval_foldl_scalePoly (q : R₀ˣ) (g : Fin m → A) (c : LPoly) (l acc : NCPoly m) :
    eval q g (l.foldl (fun a t ↦ insertMonomial t.1 (LPoly.mul c t.2) a) acc) =
      LPoly.eval q c • eval q g l + eval q g acc := by
  induction l generalizing acc with
  | nil => simp
  | cons t rest ih =>
      simp only [List.foldl_cons, eval_cons, ih, eval_insertMonomial, LPoly.eval_mul,
        smul_add, smul_smul]; abel

@[simp] theorem eval_scalePoly (q : R₀ˣ) (g : Fin m → A) (c : LPoly) (p : NCPoly m) :
    eval q g (scalePoly c p) = LPoly.eval q c • eval q g p := by
  rw [scalePoly]; simpa using eval_foldl_scalePoly q g c p []

private theorem eval_foldl_mulTermPoly (q : R₀ˣ) (g : Fin m → A) (w : List (Fin m)) (c : LPoly)
    (l acc : NCPoly m) :
    eval q g (l.foldl (fun a t ↦ insertMonomial (w ++ t.1) (LPoly.mul c t.2) a) acc) =
      (LPoly.eval q c • evalWord g w) * eval q g l + eval q g acc := by
  induction l generalizing acc with
  | nil => simp
  | cons t rest ih =>
      simp only [List.foldl_cons, eval_cons, ih, eval_insertMonomial, LPoly.eval_mul,
        evalWord_append, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm (LPoly.eval q c)]; abel

@[simp] theorem eval_mulTermPoly (q : R₀ˣ) (g : Fin m → A) (w : List (Fin m)) (c : LPoly)
    (p : NCPoly m) :
    eval q g (mulTermPoly w c p) = (LPoly.eval q c • evalWord g w) * eval q g p := by
  rw [mulTermPoly]; simpa using eval_foldl_mulTermPoly q g w c p []

private theorem eval_foldl_mulPoly (q : R₀ˣ) (g : Fin m → A) (p₁ p₂ acc : NCPoly m) :
    eval q g (p₁.foldl (fun a t ↦ addPoly a (mulTermPoly t.1 t.2 p₂)) acc) =
      eval q g acc + eval q g p₁ * eval q g p₂ := by
  induction p₁ generalizing acc with
  | nil => simp
  | cons t rest ih =>
      simp only [List.foldl_cons, eval_cons, ih, eval_addPoly, eval_mulTermPoly, add_mul]; abel

@[simp] theorem eval_mulPoly (q : R₀ˣ) (g : Fin m → A) (p₁ p₂ : NCPoly m) :
    eval q g (mulPoly p₁ p₂) = eval q g p₁ * eval q g p₂ := by
  rw [mulPoly]; simpa using eval_foldl_mulPoly q g p₁ p₂ []

@[simp] theorem eval_var (q : R₀ˣ) (g : Fin m → A) (x : Fin m) : eval q g (var x) = g x := by
  simp [var]

@[simp] theorem eval_term2 (q : R₀ˣ) (g : Fin m → A) (c : LPoly) (x y : Fin m) :
    eval q g (term2 c x y) = LPoly.eval q c • (g x * g y) := by simp [term2]

private theorem eval_stepWord (rule : Fin m → Fin m → NCPoly m) (q : R₀ˣ) (g : Fin m → A)
    (hrule : ∀ x y : Fin m, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (rule x y))
    (w : List (Fin m)) : eval q g (stepWord rule w) = evalWord g w := by
  match w with
  | [] => simp [stepWord]
  | [x] => simp [stepWord]
  | x :: y :: rest =>
      dsimp only [stepWord]; split_ifs with hxy
      · rw [eval_mulTermPoly, eval_stepWord rule q g hrule (y :: rest)]; simp
      · rw [eval_mulPoly, ← hrule x y (Nat.lt_of_not_le hxy)]; simp [mul_assoc]
termination_by w.length

private theorem eval_foldl_stepPoly (rule : Fin m → Fin m → NCPoly m) (q : R₀ˣ) (g : Fin m → A)
    (hrule : ∀ x y : Fin m, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (rule x y))
    (l acc : NCPoly m) :
    eval q g (l.foldl (fun a t ↦ addPoly a (scalePoly t.2 (stepWord rule t.1))) acc) =
      eval q g acc + eval q g l := by
  induction l generalizing acc with
  | nil => simp
  | cons t rest ih =>
      simp only [List.foldl_cons, eval_cons, ih, eval_addPoly, eval_scalePoly,
        eval_stepWord rule q g hrule]; abel

private theorem eval_stepPoly (rule : Fin m → Fin m → NCPoly m) (q : R₀ˣ) (g : Fin m → A)
    (hrule : ∀ x y : Fin m, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (rule x y))
    (p : NCPoly m) : eval q g (stepPoly rule p) = eval q g p := by
  rw [stepPoly]; simpa using eval_foldl_stepPoly rule q g hrule p []

private theorem eval_normPoly_gen (rule : Fin m → Fin m → NCPoly m) (q : R₀ˣ) (g : Fin m → A)
    (hrule : ∀ x y : Fin m, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (rule x y))
    (k : ℕ) (p : NCPoly m) : eval q g (normPoly rule k p) = eval q g p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
      rw [normPoly, Function.iterate_succ_apply', ← normPoly, eval_stepPoly rule q g hrule, ih]
end Eval
end NCPoly

open LPoly NCPoly in
/-- Pyatov's 36 PBW straightening rules for `3 × 3` reflection matrices. -/
def pbwRule9 (x y : Fin 9) : NCPoly 9 :=
  let lq1 := mul lam (qPow (-1)); let lq2 := mul lam (qPow (-2))
  let lq3 := mul lam (qPow (-3)); let lq4 := mul lam (qPow (-4))
  let lq5 := mul lam (qPow (-5)); let l2q0 := mul lam lam
  let l2q2 := mul l2q0 (qPow (-2)); let l2q4 := mul l2q0 (qPow (-4))
  match x.val, y.val with
  | 1, 0 => term2 one 0 1 | 2, 0 => term2 one 0 2 | 2, 1 => term2 one 1 2
  | 3, 0 => term2 (qPow 2) 0 3 | 3, 1 => subPoly (term2 one 1 3) (term2 lq1 0 3)
  | 3, 2 => term2 one 2 3 | 4, 0 => term2 one 0 4
  | 4, 1 => addPoly (subPoly (term2 (qPow 2) 1 4) (term2 l2q0 0 4)) (term2 lam 5 6)
  | 4, 2 => subPoly (addPoly (subPoly (term2 one 2 4) (term2 lq1 1 4)) (term2 l2q2 0 4))
      (term2 lq2 5 6)
  | 4, 3 => addPoly (term2 (qPow 1) 3 4) (term2 lam 0 5) | 5, 0 => term2 (qPow 2) 0 5
  | 5, 1 => addPoly (addPoly (term2 one 1 5) (term2 l2q0 0 5)) (term2 (mul (qPow 1) lam) 3 4)
  | 5, 2 => subPoly (subPoly (term2 one 2 5) (term2 lq1 0 5)) (term2 lq1 3 4)
  | 5, 3 => term2 (qPow 1) 3 5 | 5, 4 => term2 (qPow 1) 4 5
  | 6, 0 => term2 (qPow (-2)) 0 6 | 6, 1 => addPoly (term2 one 1 6) (term2 lq3 0 6)
  | 6, 2 => term2 one 2 6 | 7, 0 => term2 one 0 7 | 7, 3 => term2 (qPow (-1)) 3 7
  | 6, 3 => subPoly (addPoly (term2 one 3 6) (term2 lq1 0 0)) (term2 lq1 0 1)
  | 6, 4 => term2 (qPow (-1)) 4 6 | 6, 5 => subPoly (term2 (qPow (-1)) 5 6) (term2 lq1 0 4)
  | 7, 1 => subPoly (addPoly (term2 (qPow (-2)) 1 7) (term2 l2q2 0 7)) (term2 lq2 3 8)
  | 7, 2 => addPoly (subPoly (addPoly (term2 one 2 7) (term2 lq3 1 7)) (term2 l2q4 0 7))
      (term2 lq4 3 8)
  | 7, 4 => addPoly (subPoly (subPoly (addPoly (subPoly (addPoly (term2 one 4 7)
      (term2 lq3 3 6)) (term2 lq1 5 8)) (term2 lq1 1 1)) (term2 lq1 1 2))
      (term2 l2q2 0 1)) (term2 l2q2 0 2)
  | 7, 5 => addPoly (addPoly (subPoly (term2 (qPow 1) 5 7) (term2 lam 2 3))
      (term2 lam 1 3)) (term2 lq2 0 3)
  | 7, 6 => subPoly (term2 (qPow (-1)) 6 7) (term2 lq3 0 8) | 8, 0 => term2 (qPow (-2)) 0 8
  | 8, 1 => subPoly (term2 one 1 8) (term2 lam 6 7)
  | 8, 2 => addPoly (addPoly (term2 one 2 8) (term2 lq5 0 8)) (term2 lq2 6 7)
  | 8, 3 => subPoly (term2 (qPow (-1)) 3 8) (term2 lq1 0 7)
  | 8, 4 => addPoly (addPoly (subPoly (term2 (qPow 1) 4 8) (term2 lam 2 6))
      (term2 lam 1 6)) (term2 lq2 0 6)
  | 8, 5 => subPoly (addPoly (addPoly (term2 one 5 8) (term2 lq1 3 6))
      (term2 lq1 0 0)) (term2 lq1 0 2)
  | 8, 6 => term2 (qPow (-1)) 6 8 | 8, 7 => term2 (qPow (-1)) 7 8
  | _, _ => []

/-- Noncommutative polynomials in the 9 ordered generators of a `3 × 3` reflection matrix. -/
abbrev NCPoly9 : Type := NCPoly 9

namespace NCPoly9
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
/-- Evaluate an `NCPoly9` polynomial in an `R₀`-algebra `A`. -/
def eval (q : R₀ˣ) (g : Fin 9 → A) (p : NCPoly9) : A := NCPoly.eval q g p

theorem eval_def (q : R₀ˣ) (g : Fin 9 → A) (p : NCPoly9) : eval q g p = NCPoly.eval q g p := rfl

/-- Sum of two `NCPoly9` polynomials. -/
def addPoly (p₁ p₂ : NCPoly9) : NCPoly9 := NCPoly.addPoly p₁ p₂

theorem addPoly_def (p₁ p₂ : NCPoly9) : addPoly p₁ p₂ = NCPoly.addPoly p₁ p₂ := rfl

/-- Negation of an `NCPoly9` polynomial. -/
def negPoly (p : NCPoly9) : NCPoly9 := NCPoly.negPoly p

theorem negPoly_def (p : NCPoly9) : negPoly p = NCPoly.negPoly p := rfl

/-- Difference of two `NCPoly9` polynomials. -/
def subPoly (p₁ p₂ : NCPoly9) : NCPoly9 := NCPoly.subPoly p₁ p₂

theorem subPoly_def (p₁ p₂ : NCPoly9) : subPoly p₁ p₂ = NCPoly.subPoly p₁ p₂ := rfl

/-- Product of two `NCPoly9` polynomials. -/
def mulPoly (p₁ p₂ : NCPoly9) : NCPoly9 := NCPoly.mulPoly p₁ p₂

theorem mulPoly_def (p₁ p₂ : NCPoly9) : mulPoly p₁ p₂ = NCPoly.mulPoly p₁ p₂ := rfl

/-- Single straightening step on a word in `Fin 9` using `pbwRule9`. -/
def stepWord (w : List (Fin 9)) : NCPoly9 := NCPoly.stepWord pbwRule9 w

theorem stepWord_def (w : List (Fin 9)) : stepWord w = NCPoly.stepWord pbwRule9 w := rfl

/-- Single straightening pass on `NCPoly9` using `pbwRule9`. -/
def stepPoly (p : NCPoly9) : NCPoly9 := NCPoly.stepPoly pbwRule9 p

theorem stepPoly_def (p : NCPoly9) : stepPoly p = NCPoly.stepPoly pbwRule9 p := rfl

/-- `k`-fold PBW straightening operator on `NCPoly9`. -/
def normPoly (k : ℕ) : NCPoly9 → NCPoly9 := (stepPoly)^[k]

theorem normPoly_def (k : ℕ) : normPoly k = (stepPoly)^[k] := rfl

theorem eval_normPoly (q : R₀ˣ) (g : Fin 9 → A)
    (hrule : ∀ x y : Fin 9, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (pbwRule9 x y))
    (k : ℕ) (p : NCPoly9) : eval q g (normPoly k p) = eval q g p :=
  NCPoly.eval_normPoly_gen pbwRule9 q g hrule k p

theorem eval_eq_zero_of_normPoly (q : R₀ˣ) (g : Fin 9 → A)
    (hrule : ∀ x y : Fin 9, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (pbwRule9 x y))
    (k : ℕ) (p : NCPoly9) (hp : normPoly k p = []) : eval q g p = 0 := by
  rw [← eval_normPoly q g hrule k p, hp]; rfl
end NCPoly9

open LPoly NCPoly in
/-- Pyatov's 6 PBW straightening rules for `2 × 2` reflection matrices. -/
def pbwRule4 (x y : Fin 4) : NCPoly 4 :=
  let lq1 := mul lam (qPow (-1)); let lq3 := mul lam (qPow (-3))
  match x.val, y.val with
  | 1, 0 => term2 one 0 1 | 2, 0 => term2 (qPow 2) 0 2
  | 2, 1 => subPoly (term2 one 1 2) (term2 lq1 0 2) | 3, 0 => term2 (qPow (-2)) 0 3
  | 3, 1 => addPoly (term2 one 1 3) (term2 lq3 0 3)
  | 3, 2 => subPoly (addPoly (term2 one 2 3) (term2 lq1 0 0)) (term2 lq1 0 1)
  | _, _ => []

/-- Noncommutative polynomials in the 4 ordered generators of a `2 × 2` reflection matrix. -/
abbrev NCPoly4 : Type := NCPoly 4

namespace NCPoly4
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
/-- Evaluate an `NCPoly4` polynomial in an `R₀`-algebra `A`. -/
def eval (q : R₀ˣ) (g : Fin 4 → A) (p : NCPoly4) : A := NCPoly.eval q g p

theorem eval_def (q : R₀ˣ) (g : Fin 4 → A) (p : NCPoly4) : eval q g p = NCPoly.eval q g p := rfl

/-- Sum of two `NCPoly4` polynomials. -/
def addPoly (p₁ p₂ : NCPoly4) : NCPoly4 := NCPoly.addPoly p₁ p₂

theorem addPoly_def (p₁ p₂ : NCPoly4) : addPoly p₁ p₂ = NCPoly.addPoly p₁ p₂ := rfl

/-- Negation of an `NCPoly4` polynomial. -/
def negPoly (p : NCPoly4) : NCPoly4 := NCPoly.negPoly p

theorem negPoly_def (p : NCPoly4) : negPoly p = NCPoly.negPoly p := rfl

/-- Difference of two `NCPoly4` polynomials. -/
def subPoly (p₁ p₂ : NCPoly4) : NCPoly4 := NCPoly.subPoly p₁ p₂

theorem subPoly_def (p₁ p₂ : NCPoly4) : subPoly p₁ p₂ = NCPoly.subPoly p₁ p₂ := rfl

/-- Product of two `NCPoly4` polynomials. -/
def mulPoly (p₁ p₂ : NCPoly4) : NCPoly4 := NCPoly.mulPoly p₁ p₂

theorem mulPoly_def (p₁ p₂ : NCPoly4) : mulPoly p₁ p₂ = NCPoly.mulPoly p₁ p₂ := rfl

/-- Single straightening step on a word in `Fin 4` using `pbwRule4`. -/
def stepWord (w : List (Fin 4)) : NCPoly4 := NCPoly.stepWord pbwRule4 w

theorem stepWord_def (w : List (Fin 4)) : stepWord w = NCPoly.stepWord pbwRule4 w := rfl

/-- Single straightening pass on `NCPoly4` using `pbwRule4`. -/
def stepPoly (p : NCPoly4) : NCPoly4 := NCPoly.stepPoly pbwRule4 p

theorem stepPoly_def (p : NCPoly4) : stepPoly p = NCPoly.stepPoly pbwRule4 p := rfl

/-- `k`-fold PBW straightening operator on `NCPoly4`. -/
def normPoly (k : ℕ) : NCPoly4 → NCPoly4 := (stepPoly)^[k]

theorem normPoly_def (k : ℕ) : normPoly k = (stepPoly)^[k] := rfl

theorem eval_normPoly (q : R₀ˣ) (g : Fin 4 → A)
    (hrule : ∀ x y : Fin 4, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (pbwRule4 x y))
    (k : ℕ) (p : NCPoly4) : eval q g (normPoly k p) = eval q g p :=
  NCPoly.eval_normPoly_gen pbwRule4 q g hrule k p

theorem eval_eq_zero_of_normPoly (q : R₀ˣ) (g : Fin 4 → A)
    (hrule : ∀ x y : Fin 4, (y : ℕ) < (x : ℕ) → g x * g y = eval q g (pbwRule4 x y))
    (k : ℕ) (p : NCPoly4) (hp : normPoly k p = []) : eval q g p = 0 := by
  rw [← eval_normPoly q g hrule k p, hp]; rfl
end NCPoly4

/-! ### 3. Entrywise Reflection Equation Expansion and Generator Orderings -/

section Entrywise
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

private def rl1Entry (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (a b e f : Fin n) : A :=
  (if b = f ∧ a < b then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • L a e else 0) +
  (if a = f then (if a = b then (q : R₀) • L b e else L b e) else 0)

private theorem embedRMatrix_mul_legOne_apply (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A)
    (a b e f : Fin n) :
    (embedRMatrix q n A * L.legOne) (a, b) (e, f) = rl1Entry q L a b e f := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [embedRMatrix_apply, drinfeldRMatrix_apply, Matrix.legOne_apply, map_add, add_mul,
    Finset.sum_add_distrib, rl1Entry]
  congr 1
  · rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
      (by simp), Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
    by_cases hbf : b = f
    · subst hbf; by_cases hab : a < b
      · simp only [hab, and_self, ↓reduceIte, ← Algebra.smul_def]
      · simp [hab]
    · simp [hbf]
  · rw [Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
      (by simp), Finset.sum_eq_single a (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
    by_cases haf : a = f
    · subst haf; by_cases hab : a = b <;> simp [hab, ← Algebra.smul_def]
    · simp [haf]

private def l1rEntry (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (a b e f : Fin n) : A :=
  (if b = f ∧ e < f then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • L a e else 0) +
  (if b = e then (if e = f then (q : R₀) • L a f else L a f) else 0)

private theorem legOne_mul_embedRMatrix_apply (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A)
    (a b e f : Fin n) :
    (L.legOne * embedRMatrix q n A) (a, b) (e, f) = l1rEntry q L a b e f := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [embedRMatrix_apply, drinfeldRMatrix_apply, Matrix.legOne_apply, map_add, mul_add,
    Finset.sum_add_distrib, l1rEntry]
  congr 1
  · rw [Finset.sum_eq_single e (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
      (by simp), Finset.sum_eq_single f (fun y _ hy ↦ by simp [hy]) (by simp)]
    by_cases hbf : b = f <;> by_cases hef : e < f
    · simp only [hbf, hef, and_self, ↓reduceIte, ← Algebra.commutes, ← Algebra.smul_def]
    · simp [hbf, hef]
    · simp [hbf, hef]
    · simp [hbf, hef]
  · rw [Finset.sum_eq_single f (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
      (by simp), Finset.sum_eq_single e (fun y _ hy ↦ by simp [hy]) (by simp)]
    by_cases hbe : b = e <;> by_cases hef : e = f
    · subst hbe; subst hef
      simp only [and_self, ↓reduceIte, ← Algebra.commutes, ← Algebra.smul_def]
    · have hfe : f ≠ e := Ne.symm hef; simp [hbe, hef, hfe]
    · simp [hbe]
    · simp [hbe]

private theorem re_lhs_apply (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A)
    (i₁ i₂ j₁ j₂ : Fin n) :
    (embedRMatrix q n A * L.legOne * embedRMatrix q n A * L.legOne) (i₁, i₂) (j₁, j₂) =
      ∑ a : Fin n, ∑ b : Fin n, rl1Entry q L i₁ i₂ a b * rl1Entry q L a b j₁ j₂ := by
  have hassoc : embedRMatrix q n A * L.legOne * embedRMatrix q n A * L.legOne =
      (embedRMatrix q n A * L.legOne) * (embedRMatrix q n A * L.legOne) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [embedRMatrix_mul_legOne_apply, embedRMatrix_mul_legOne_apply]

private theorem re_rhs_apply (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A)
    (i₁ i₂ j₁ j₂ : Fin n) :
    (L.legOne * embedRMatrix q n A * L.legOne * embedRMatrix q n A) (i₁, i₂) (j₁, j₂) =
      ∑ a : Fin n, ∑ b : Fin n, l1rEntry q L i₁ i₂ a b * l1rEntry q L a b j₁ j₂ := by
  have hassoc : L.legOne * embedRMatrix q n A * L.legOne * embedRMatrix q n A =
      (L.legOne * embedRMatrix q n A) * (L.legOne * embedRMatrix q n A) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [legOne_mul_embedRMatrix_apply, legOne_mul_embedRMatrix_apply]
end Entrywise

private def rl1Poly {n m : ℕ} (idx : Fin n → Fin n → Fin m) (a b e f : Fin n) : NCPoly m :=
  NCPoly.addPoly
    (if b = f ∧ a < b then NCPoly.scalePoly LPoly.lam (NCPoly.var (idx a e)) else [])
    (if a = f then (if a = b then NCPoly.scalePoly (LPoly.qPow 1) (NCPoly.var (idx b e))
      else NCPoly.var (idx b e)) else [])

private theorem eval_rl1Poly {n m : ℕ} (idx : Fin n → Fin n → Fin m)
    {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A] (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A)
    (g : Fin m → A) (hg : ∀ i j, g (idx i j) = L i j) (a b e f : Fin n) :
    NCPoly.eval q g (rl1Poly idx a b e f) = rl1Entry q L a b e f := by
  dsimp only [rl1Poly, rl1Entry]; rw [NCPoly.eval_addPoly]; congr 1 <;> split_ifs <;> simp_all

private def l1rPoly {n m : ℕ} (idx : Fin n → Fin n → Fin m) (a b e f : Fin n) : NCPoly m :=
  NCPoly.addPoly
    (if b = f ∧ e < f then NCPoly.scalePoly LPoly.lam (NCPoly.var (idx a e)) else [])
    (if b = e then (if e = f then NCPoly.scalePoly (LPoly.qPow 1) (NCPoly.var (idx a f))
      else NCPoly.var (idx a f)) else [])

private theorem eval_l1rPoly {n m : ℕ} (idx : Fin n → Fin n → Fin m)
    {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A] (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A)
    (g : Fin m → A) (hg : ∀ i j, g (idx i j) = L i j) (a b e f : Fin n) :
    NCPoly.eval q g (l1rPoly idx a b e f) = l1rEntry q L a b e f := by
  dsimp only [l1rPoly, l1rEntry]; rw [NCPoly.eval_addPoly]; congr 1 <;> split_ifs <;> simp_all

private def reDiffPoly {n m : ℕ} (idx : Fin n → Fin n → Fin m)
    (i₁ i₂ j₁ j₂ : Fin n) : NCPoly m :=
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ (a, b)
  NCPoly.subPoly
    (pairs.foldl (fun acc p ↦ NCPoly.addPoly acc
      (NCPoly.mulPoly (rl1Poly idx i₁ i₂ p.1 p.2) (rl1Poly idx p.1 p.2 j₁ j₂))) [])
    (pairs.foldl (fun acc p ↦ NCPoly.addPoly acc
      (NCPoly.mulPoly (l1rPoly idx i₁ i₂ p.1 p.2) (l1rPoly idx p.1 p.2 j₁ j₂))) [])

private theorem eval_foldl_addPoly {m : ℕ} {R₀ A : Type*} [CommRing R₀] [Ring A]
    [Algebra R₀ A] (q : R₀ˣ) (g : Fin m → A) {α : Type*} (l : List α) (f : α → NCPoly m) :
    NCPoly.eval q g (l.foldl (fun acc x ↦ NCPoly.addPoly acc (f x)) []) =
      (l.map fun x ↦ NCPoly.eval q g (f x)).sum := by
  have hgen : ∀ acc : NCPoly m,
      NCPoly.eval q g (l.foldl (fun acc x ↦ NCPoly.addPoly acc (f x)) acc) =
        NCPoly.eval q g acc + (l.map fun x ↦ NCPoly.eval q g (f x)).sum := by
    induction l with
    | nil => simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, NCPoly.eval_addPoly]; abel
  simpa using hgen []

private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih]

private theorem sum_map_finRange {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    (List.map f (List.finRange n)).sum = ∑ a : Fin n, f a := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]; congr; ext; simp

private theorem eval_reDiffPoly {n m : ℕ} (idx : Fin n → Fin n → Fin m)
    {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A] (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A)
    (g : Fin m → A) (hg : ∀ i j, g (idx i j) = L i j) (i₁ i₂ j₁ j₂ : Fin n) :
    NCPoly.eval q g (reDiffPoly idx i₁ i₂ j₁ j₂) =
      (embedRMatrix q n A * L.legOne * embedRMatrix q n A * L.legOne) (i₁, i₂) (j₁, j₂) -
      (L.legOne * embedRMatrix q n A * L.legOne * embedRMatrix q n A) (i₁, i₂) (j₁, j₂) := by
  dsimp only [reDiffPoly]
  rw [NCPoly.eval_subPoly, eval_foldl_addPoly, eval_foldl_addPoly, re_lhs_apply, re_rhs_apply]
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def,
    NCPoly.eval_mulPoly, eval_rl1Poly idx q L g hg, eval_l1rPoly idx q L g hg, sum_map_finRange]

/-- Pyatov's PBW generator index `Fin 3 → Fin 3 → Fin 9` ordering diagonal, upper-triangular,
and lower-triangular entries of a `3 × 3` reflection matrix. -/
def idx3 : Fin 3 → Fin 3 → Fin 9
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 3 | ⟨1, _⟩, ⟨2, _⟩ => 4 | ⟨0, _⟩, ⟨2, _⟩ => 5
  | ⟨1, _⟩, ⟨0, _⟩ => 6 | ⟨2, _⟩, ⟨1, _⟩ => 7 | ⟨2, _⟩, ⟨0, _⟩ => 8

/-- Assignment of the 9 PBW generators `Fin 9 → A` to the entries of a `3 × 3` matrix `L`. -/
def vars3 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : Fin 9 → A
  | ⟨0, _⟩ => L 0 0 | ⟨1, _⟩ => L 1 1 | ⟨2, _⟩ => L 2 2
  | ⟨3, _⟩ => L 0 1 | ⟨4, _⟩ => L 1 2 | ⟨5, _⟩ => L 0 2
  | ⟨6, _⟩ => L 1 0 | ⟨7, _⟩ => L 2 1 | ⟨8, _⟩ => L 2 0

/-- Compatibility of `vars3` with the PBW index `idx3`. -/
@[simp] theorem vars3_idx3 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) (i j : Fin 3) :
    vars3 L (idx3 i j) = L i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Pyatov's PBW generator index `Fin 2 → Fin 2 → Fin 4` ordering the entries of a `2 × 2`
reflection matrix as `(L₀₀, L₁₁, L₀₁, L₁₀)`. -/
def idx2 : Fin 2 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨0, _⟩ => 3

/-- Assignment of the 4 PBW generators `Fin 4 → A` to the entries of a `2 × 2` matrix `L`. -/
def vars2 {A : Type*} (L : Matrix (Fin 2) (Fin 2) A) : Fin 4 → A
  | ⟨0, _⟩ => L 0 0 | ⟨1, _⟩ => L 1 1 | ⟨2, _⟩ => L 0 1 | ⟨3, _⟩ => L 1 0

/-- Compatibility of `vars2` with the PBW index `idx2`. -/
@[simp] theorem vars2_idx2 {A : Type*} (L : Matrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    vars2 L (idx2 i j) = L i j := by fin_cases i <;> fin_cases j <;> rfl

end ReflectionEquation

/-! ### 4. Pyatov's PBW Presentation for `3 × 3` Reflection Matrices -/

namespace Matrix

/-- Pyatov's 36 PBW straightening relations for a `3 × 3` reflection matrix `L`. -/
def IsPyatovPBW3 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) : Prop :=
  let lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)
  let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀); let q2 : R₀ := q1 ^ 2; let q3 : R₀ := q1 ^ 3
  (L 1 1 * L 0 0 = L 0 0 * L 1 1 ∧ L 2 2 * L 0 0 = L 0 0 * L 2 2 ∧
   L 2 2 * L 1 1 = L 1 1 * L 2 2) ∧
  (L 0 1 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 1) ∧
   L 0 1 * L 1 1 = L 1 1 * L 0 1 - (lam * q1) • (L 0 0 * L 0 1) ∧
   L 0 1 * L 2 2 = L 2 2 * L 0 1 ∧ L 1 0 * L 2 2 = L 2 2 * L 1 0 ∧
   L 1 2 * L 0 0 = L 0 0 * L 1 2 ∧ L 2 1 * L 0 0 = L 0 0 * L 2 1) ∧
  (L 1 0 * L 0 2 = q1 • (L 0 2 * L 1 0) - (lam * q1) • (L 0 0 * L 1 2) ∧
   L 1 2 * L 1 1 =
     (q : R₀) ^ 2 • (L 1 1 * L 1 2) - lam ^ 2 • (L 0 0 * L 1 2) + lam • (L 0 2 * L 1 0) ∧
   L 1 2 * L 2 2 = L 2 2 * L 1 2 - (lam * q1) • (L 1 1 * L 1 2) +
     (lam ^ 2 * q2) • (L 0 0 * L 1 2) - (lam * q2) • (L 0 2 * L 1 0) ∧
   L 1 2 * L 0 1 = (q : R₀) • (L 0 1 * L 1 2) + lam • (L 0 0 * L 0 2)) ∧
  (L 0 2 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 2) ∧
   L 0 2 * L 1 1 =
     L 1 1 * L 0 2 + lam ^ 2 • (L 0 0 * L 0 2) + ((q : R₀) * lam) • (L 0 1 * L 1 2) ∧
   L 0 2 * L 2 2 =
     L 2 2 * L 0 2 - (lam * q1) • (L 0 0 * L 0 2) - (lam * q1) • (L 0 1 * L 1 2) ∧
   L 0 2 * L 0 1 = (q : R₀) • (L 0 1 * L 0 2) ∧ L 0 2 * L 1 2 = (q : R₀) • (L 1 2 * L 0 2)) ∧
  (L 1 0 * L 0 0 = q2 • (L 0 0 * L 1 0) ∧
   L 1 0 * L 1 1 = L 1 1 * L 1 0 + (lam * q3) • (L 0 0 * L 1 0) ∧
   L 1 0 * L 0 1 = L 0 1 * L 1 0 + (lam * q1) • (L 0 0 * L 0 0 - L 0 0 * L 1 1) ∧
   L 1 0 * L 1 2 = q1 • (L 1 2 * L 1 0) ∧ L 2 1 * L 0 1 = q1 • (L 0 1 * L 2 1)) ∧
  (L 2 0 * L 0 0 = q2 • (L 0 0 * L 2 0) ∧
   L 2 0 * L 0 1 = q1 • (L 0 1 * L 2 0) - (lam * q1) • (L 0 0 * L 2 1) ∧
   L 2 1 * L 1 1 =
     q2 • (L 1 1 * L 2 1) + (lam ^ 2 * q2) • (L 0 0 * L 2 1) - (lam * q2) • (L 0 1 * L 2 0) ∧
   L 2 1 * L 2 2 = L 2 2 * L 2 1 + (lam * q3) • (L 1 1 * L 2 1) -
     (lam ^ 2 * q1 ^ 4) • (L 0 0 * L 2 1) + (lam * q1 ^ 4) • (L 0 1 * L 2 0) ∧
   L 2 0 * L 0 2 = L 0 2 * L 2 0 + (lam * q1) • (L 0 1 * L 1 0) +
     (lam * q1) • (L 0 0 * L 0 0) - (lam * q1) • (L 0 0 * L 2 2)) ∧
  (L 2 1 * L 1 2 = L 1 2 * L 2 1 + (lam * q3) • (L 0 1 * L 1 0) -
     (lam * q1) • (L 0 2 * L 2 0) + (lam * q1) • (L 1 1 * L 1 1) -
     (lam * q1) • (L 1 1 * L 2 2) - (lam ^ 2 * q2) • (L 0 0 * L 1 1) +
     (lam ^ 2 * q2) • (L 0 0 * L 2 2) ∧
   L 2 1 * L 0 2 = (q : R₀) • (L 0 2 * L 2 1) - lam • (L 2 2 * L 0 1) +
     lam • (L 1 1 * L 0 1) + (lam * q2) • (L 0 0 * L 0 1) ∧
   L 2 1 * L 1 0 = q1 • (L 1 0 * L 2 1) - (lam * q3) • (L 0 0 * L 2 0) ∧
   L 2 0 * L 1 1 =
     (L 1 1 - (lam ^ 2 * q2) • L 0 0) * L 2 0 - ((q : R₀) * lam) • (L 2 1 * L 1 0) ∧
   L 2 0 * L 2 2 = (L 2 2 + (lam * q3) • L 0 0) * L 2 0 + (lam * q1) • (L 2 1 * L 1 0) ∧
   L 2 0 * L 1 2 = (q : R₀) • (L 1 2 * L 2 0) - lam • (L 2 2 * L 1 0) +
     lam • (L 1 1 * L 1 0) + (lam * q2) • (L 0 0 * L 1 0) ∧
   L 2 0 * L 1 0 = q1 • (L 1 0 * L 2 0) ∧ L 2 0 * L 2 1 = q1 • (L 2 1 * L 2 0))

theorem isPyatovPBW3_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    L.IsPyatovPBW3 q ↔
      let lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)
      let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀); let q2 : R₀ := q1 ^ 2; let q3 : R₀ := q1 ^ 3
      (L 1 1 * L 0 0 = L 0 0 * L 1 1 ∧ L 2 2 * L 0 0 = L 0 0 * L 2 2 ∧
       L 2 2 * L 1 1 = L 1 1 * L 2 2) ∧
      (L 0 1 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 1) ∧
       L 0 1 * L 1 1 = L 1 1 * L 0 1 - (lam * q1) • (L 0 0 * L 0 1) ∧
       L 0 1 * L 2 2 = L 2 2 * L 0 1 ∧ L 1 0 * L 2 2 = L 2 2 * L 1 0 ∧
       L 1 2 * L 0 0 = L 0 0 * L 1 2 ∧ L 2 1 * L 0 0 = L 0 0 * L 2 1) ∧
      (L 1 0 * L 0 2 = q1 • (L 0 2 * L 1 0) - (lam * q1) • (L 0 0 * L 1 2) ∧
       L 1 2 * L 1 1 =
         (q : R₀) ^ 2 • (L 1 1 * L 1 2) - lam ^ 2 • (L 0 0 * L 1 2) + lam • (L 0 2 * L 1 0) ∧
       L 1 2 * L 2 2 = L 2 2 * L 1 2 - (lam * q1) • (L 1 1 * L 1 2) +
         (lam ^ 2 * q2) • (L 0 0 * L 1 2) - (lam * q2) • (L 0 2 * L 1 0) ∧
       L 1 2 * L 0 1 = (q : R₀) • (L 0 1 * L 1 2) + lam • (L 0 0 * L 0 2)) ∧
      (L 0 2 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 2) ∧
       L 0 2 * L 1 1 =
         L 1 1 * L 0 2 + lam ^ 2 • (L 0 0 * L 0 2) + ((q : R₀) * lam) • (L 0 1 * L 1 2) ∧
       L 0 2 * L 2 2 =
         L 2 2 * L 0 2 - (lam * q1) • (L 0 0 * L 0 2) - (lam * q1) • (L 0 1 * L 1 2) ∧
       L 0 2 * L 0 1 = (q : R₀) • (L 0 1 * L 0 2) ∧ L 0 2 * L 1 2 = (q : R₀) • (L 1 2 * L 0 2)) ∧
      (L 1 0 * L 0 0 = q2 • (L 0 0 * L 1 0) ∧
       L 1 0 * L 1 1 = L 1 1 * L 1 0 + (lam * q3) • (L 0 0 * L 1 0) ∧
       L 1 0 * L 0 1 = L 0 1 * L 1 0 + (lam * q1) • (L 0 0 * L 0 0 - L 0 0 * L 1 1) ∧
       L 1 0 * L 1 2 = q1 • (L 1 2 * L 1 0) ∧ L 2 1 * L 0 1 = q1 • (L 0 1 * L 2 1)) ∧
      (L 2 0 * L 0 0 = q2 • (L 0 0 * L 2 0) ∧
       L 2 0 * L 0 1 = q1 • (L 0 1 * L 2 0) - (lam * q1) • (L 0 0 * L 2 1) ∧
       L 2 1 * L 1 1 =
         q2 • (L 1 1 * L 2 1) + (lam ^ 2 * q2) • (L 0 0 * L 2 1) - (lam * q2) • (L 0 1 * L 2 0) ∧
       L 2 1 * L 2 2 = L 2 2 * L 2 1 + (lam * q3) • (L 1 1 * L 2 1) -
         (lam ^ 2 * q1 ^ 4) • (L 0 0 * L 2 1) + (lam * q1 ^ 4) • (L 0 1 * L 2 0) ∧
       L 2 0 * L 0 2 = L 0 2 * L 2 0 + (lam * q1) • (L 0 1 * L 1 0) +
         (lam * q1) • (L 0 0 * L 0 0) - (lam * q1) • (L 0 0 * L 2 2)) ∧
      (L 2 1 * L 1 2 = L 1 2 * L 2 1 + (lam * q3) • (L 0 1 * L 1 0) -
         (lam * q1) • (L 0 2 * L 2 0) + (lam * q1) • (L 1 1 * L 1 1) -
         (lam * q1) • (L 1 1 * L 2 2) - (lam ^ 2 * q2) • (L 0 0 * L 1 1) +
         (lam ^ 2 * q2) • (L 0 0 * L 2 2) ∧
       L 2 1 * L 0 2 = (q : R₀) • (L 0 2 * L 2 1) - lam • (L 2 2 * L 0 1) +
         lam • (L 1 1 * L 0 1) + (lam * q2) • (L 0 0 * L 0 1) ∧
       L 2 1 * L 1 0 = q1 • (L 1 0 * L 2 1) - (lam * q3) • (L 0 0 * L 2 0) ∧
       L 2 0 * L 1 1 =
         (L 1 1 - (lam ^ 2 * q2) • L 0 0) * L 2 0 - ((q : R₀) * lam) • (L 2 1 * L 1 0) ∧
       L 2 0 * L 2 2 = (L 2 2 + (lam * q3) • L 0 0) * L 2 0 + (lam * q1) • (L 2 1 * L 1 0) ∧
       L 2 0 * L 1 2 = (q : R₀) • (L 1 2 * L 2 0) - lam • (L 2 2 * L 1 0) +
         lam • (L 1 1 * L 1 0) + (lam * q2) • (L 0 0 * L 1 0) ∧
       L 2 0 * L 1 0 = q1 • (L 1 0 * L 2 0) ∧ L 2 0 * L 2 1 = q1 • (L 2 1 * L 2 0)) := Iff.rfl

end Matrix

namespace ReflectionEquation

private theorem smul_congr {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (r₁ r₂ : R₀) (h : r₁ = r₂) (x : A) : r₁ • x = r₂ • x := by rw [h]

private theorem eq_qInv_smul {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {x y : A} (h : (q : R₀) • x = y) : x = ((q⁻¹ : R₀ˣ) : R₀) • y := by
  rw [← h, smul_smul, Units.inv_mul, one_smul]

private theorem eq_qInv_sq_smul {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {x y : A} (h : (q : R₀) ^ 2 • x = y) : x = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • y := by
  have hq : ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = 1 := by
    calc ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = (((q⁻¹ : R₀ˣ) : R₀) * (q : R₀)) ^ 2 := by ring
      _ = 1 := by rw [Units.inv_mul, one_pow]
  rw [← h, smul_smul, hq, one_smul]

/-- Every `3 × 3` matrix satisfying `Matrix.IsPyatovPBW3` obeys all 36 ordered pair straightening
identities encoded by `pbwRule9`. -/
theorem pbw3_rules_of_isPyatovPBW3 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) (hL : L.IsPyatovPBW3 q) :
    ∀ x y : Fin 9, (y : ℕ) < (x : ℕ) →
      vars3 L x * vars3 L y = NCPoly9.eval q (vars3 L) (pbwRule9 x y) := by
  rcases hL with ⟨⟨h10, h20, h21⟩, ⟨h30, h31, h32, h62, h40, h70⟩, ⟨h65, h41, h42, h43⟩,
    ⟨h50, h51, h52, h53, h54⟩, ⟨h60, h61, h63, h64, h73⟩, ⟨h80, h83, h71, h72, h85⟩,
    ⟨h74, h75, h76, h81, h82, h84, h86, h87⟩⟩
  let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀); let lam : R₀ := (q : R₀) - q1
  have hq : (q : R₀) * q1 = 1 := Units.mul_inv q
  have h63' : L 1 0 * L 0 1 =
      L 0 1 * L 1 0 + (lam * q1) • (L 0 0 * L 0 0) - (lam * q1) • (L 0 0 * L 1 1) := by
    rw [h63, smul_sub, add_sub_assoc]
  have h81' : L 2 0 * L 1 1 = L 1 1 * L 2 0 - lam • (L 1 0 * L 2 1) := by
    rw [h81, sub_mul, smul_mul_assoc, h76, smul_sub, smul_smul, smul_smul,
      smul_congr (((q : R₀) * lam) * q1) lam (by linear_combination lam * hq),
      smul_congr (((q : R₀) * lam) * (lam * q1 ^ 3)) (lam ^ 2 * q1 ^ 2)
        (by linear_combination (lam ^ 2 * q1 ^ 2) * hq)]
    dsimp only [lam, q1]; abel
  have h82' : L 2 0 * L 2 2 = L 2 2 * L 2 0 +
      (lam * q1 ^ 5) • (L 0 0 * L 2 0) + (lam * q1 ^ 2) • (L 1 0 * L 2 1) := by
    rw [h82, add_mul, smul_mul_assoc, h76, smul_sub, smul_smul, smul_smul,
      smul_congr ((lam * q1) * q1) (lam * q1 ^ 2) (by ring),
      smul_congr (lam * q1 ^ 5) (lam * q1 ^ 3 - (lam * q1) * (lam * q1 ^ 3))
        (by linear_combination (lam * q1 ^ 3) * hq), sub_smul]
    dsimp only [lam, q1]; abel
  intro x y hyx
  fin_cases x <;> fin_cases y <;> try exact absurd hyx (by decide)
  all_goals simp only [NCPoly9.eval_def, pbwRule9, vars3, NCPoly.eval_addPoly,
    NCPoly.eval_subPoly, NCPoly.eval_term2, LPoly.eval_mul, LPoly.eval_one, LPoly.eval_lam,
    LPoly.eval_qPow_one, LPoly.eval_qPow_two, LPoly.eval_qPow_neg_one, LPoly.eval_qPow_neg_two,
    LPoly.eval_qPow_neg_three, LPoly.eval_qPow_neg_four, LPoly.eval_qPow_neg_five, one_smul,
    ← sq ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀))]
  exacts [h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54,
    h60, h61, h62, h63', h64, h65, h70, h71, h72, h73, h74, h75, h76, h80, h81', h82',
    h83, h84, h85, h86, h87]

private theorem re_fwd {n m : ℕ} (idx : Fin n → Fin n → Fin m)
    {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A) (hL : L.IsReflectionMatrix q)
    (g : Fin m → A) (hg : ∀ i j, g (idx i j) = L i j)
    (i₁ i₂ j₁ j₂ : Fin n) (lhs rhs : NCPoly m)
    (hp : reDiffPoly idx i₁ i₂ j₁ j₂ = NCPoly.subPoly lhs rhs := by rfl) :
    NCPoly.eval q g lhs = NCPoly.eval q g rhs := by
  have h : NCPoly.eval q g (NCPoly.subPoly lhs rhs) = 0 := by
    rw [← hp, eval_reDiffPoly idx q L g hg i₁ i₂ j₁ j₂,
      (Matrix.isReflectionMatrix_iff q L).mp hL i₁ i₂ j₁ j₂, sub_self]
  rwa [NCPoly.eval_subPoly, sub_eq_zero] at h

private theorem re_bwd {n m : ℕ} (idx : Fin n → Fin n → Fin m)
    {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A) (hL : L.IsReflectionMatrix q)
    (g : Fin m → A) (hg : ∀ i j, g (idx i j) = L i j)
    (i₁ i₂ j₁ j₂ : Fin n) (lhs rhs : NCPoly m)
    (hp : reDiffPoly idx i₁ i₂ j₁ j₂ = NCPoly.subPoly rhs lhs := by rfl) :
    NCPoly.eval q g lhs = NCPoly.eval q g rhs :=
  (re_fwd idx q L hL g hg i₁ i₂ j₁ j₂ rhs lhs hp).symm

private theorem re_fwd3 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q)
    (i₁ i₂ j₁ j₂ : Fin 3) (lhs rhs : NCPoly 9)
    (hp : reDiffPoly idx3 i₁ i₂ j₁ j₂ = NCPoly.subPoly lhs rhs := by rfl) :
    NCPoly.eval q (vars3 L) lhs = NCPoly.eval q (vars3 L) rhs :=
  re_fwd idx3 q L hL (vars3 L) (vars3_idx3 L) i₁ i₂ j₁ j₂ lhs rhs hp

private theorem re_bwd3 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q)
    (i₁ i₂ j₁ j₂ : Fin 3) (lhs rhs : NCPoly 9)
    (hp : reDiffPoly idx3 i₁ i₂ j₁ j₂ = NCPoly.subPoly rhs lhs := by rfl) :
    NCPoly.eval q (vars3 L) lhs = NCPoly.eval q (vars3 L) rhs :=
  re_bwd idx3 q L hL (vars3 L) (vars3_idx3 L) i₁ i₂ j₁ j₂ lhs rhs hp

local notation "t9" => @NCPoly.term2 9
local notation "a9" => @NCPoly.addPoly 9
local notation "s9" => @NCPoly.subPoly 9
local notation "oneL" => LPoly.one
local notation "lamL" => LPoly.lam
local notation "qpL" => LPoly.qPow

private theorem isPyatovPBW3_of_isReflectionMatrix {R₀ A : Type*}
    [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) (hL : L.IsReflectionMatrix q) :
    L.IsPyatovPBW3 q := by
  let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀); let lam : R₀ := (q : R₀) - q1
  have hq : (q : R₀) * q1 = 1 := Units.mul_inv q
  have h10 : L 1 1 * L 0 0 = L 0 0 * L 1 1 := by
    simpa [vars3] using re_fwd3 hL 0 1 0 1 (t9 oneL 1 0) (t9 oneL 0 1)
  have h20 : L 2 2 * L 0 0 = L 0 0 * L 2 2 := by
    simpa [vars3] using re_fwd3 hL 0 2 0 2 (t9 oneL 2 0) (t9 oneL 0 2)
  have h21 : L 2 2 * L 1 1 = L 1 1 * L 2 2 := by
    simpa [vars3] using re_fwd3 hL 1 2 1 2 (t9 oneL 2 1) (t9 oneL 1 2)
  have h30 : L 0 1 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 1) := by
    simpa [vars3, LPoly.eval_qPow_two] using re_bwd3 hL 0 0 1 0 (t9 oneL 3 0) (t9 (qpL 2) 0 3)
  have h31 : L 0 1 * L 1 1 = L 1 1 * L 0 1 - (lam * q1) • (L 0 0 * L 0 1) := by
    simpa [vars3] using re_bwd3 hL 0 1 1 1 (t9 oneL 3 1)
      (s9 (t9 oneL 1 3) (t9 (LPoly.mul lamL (qpL (-1))) 0 3))
  have h32 : L 0 1 * L 2 2 = L 2 2 * L 0 1 := by
    simpa [vars3] using re_fwd3 hL 2 0 2 1 (t9 oneL 3 2) (t9 oneL 2 3)
  have h62 : L 1 0 * L 2 2 = L 2 2 * L 1 0 := by
    simpa [vars3] using re_fwd3 hL 2 1 2 0 (t9 oneL 6 2) (t9 oneL 2 6)
  have h40 : L 1 2 * L 0 0 = L 0 0 * L 1 2 := by
    simpa [vars3] using re_fwd3 hL 0 1 0 2 (t9 oneL 4 0) (t9 oneL 0 4)
  have h70 : L 2 1 * L 0 0 = L 0 0 * L 2 1 := by
    simpa [vars3] using re_fwd3 hL 0 2 0 1 (t9 oneL 7 0) (t9 oneL 0 7)
  have h65 : L 1 0 * L 0 2 = q1 • (L 0 2 * L 1 0) - (lam * q1) • (L 0 0 * L 1 2) := by
    have h := re_fwd3 hL 0 1 2 0 (a9 (t9 (qpL 1) 6 5) (t9 lamL 0 4)) (t9 oneL 5 6)
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_lam,
      LPoly.eval_qPow_one, one_smul, vars3] at h
    have hdiv := eq_qInv_smul q (eq_sub_of_add_eq h)
    simp only [smul_sub, smul_smul] at hdiv
    rwa [smul_congr (q1 * lam) (lam * q1) (by ring)] at hdiv
  have h41 : L 1 2 * L 1 1 =
      (q : R₀) ^ 2 • (L 1 1 * L 1 2) - lam ^ 2 • (L 0 0 * L 1 2) + lam • (L 0 2 * L 1 0) := by
    have h := re_bwd3 hL 1 1 2 1 (t9 oneL 4 1)
      (a9 (t9 (qpL 2) 1 4) (t9 (LPoly.sub (qpL 2) oneL) 6 5))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_sub, LPoly.eval_one,
      LPoly.eval_qPow_two, one_smul, vars3] at h
    rw [h, smul_congr ((q : R₀) ^ 2 - 1) ((q : R₀) * lam) (by linear_combination hq),
      h65, smul_sub, smul_smul, smul_smul,
      smul_congr (((q : R₀) * lam) * q1) lam (by linear_combination lam * hq),
      smul_congr (((q : R₀) * lam) * (lam * q1)) (lam ^ 2) (by linear_combination lam ^ 2 * hq)]
    dsimp only [lam, q1]; abel
  have h42 : L 1 2 * L 2 2 = L 2 2 * L 1 2 - (lam * q1) • (L 1 1 * L 1 2) +
      (lam ^ 2 * q1 ^ 2) • (L 0 0 * L 1 2) - (lam * q1 ^ 2) • (L 0 2 * L 1 0) := by
    have h := re_fwd3 hL 2 1 2 2 (a9 (t9 (qpL 1) 4 2) (t9 lamL 1 4))
      (s9 (t9 (qpL 1) 2 4) (t9 lamL 6 5))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_subPoly, NCPoly.eval_term2, LPoly.eval_lam,
      LPoly.eval_qPow_one, vars3] at h
    have hdiv := eq_qInv_smul q (eq_sub_of_add_eq h)
    simp only [smul_sub, smul_smul, Units.inv_mul, one_smul] at hdiv
    rw [hdiv, h65, smul_sub, smul_smul, smul_smul,
      smul_congr ((q1 * lam) * q1) (lam * q1 ^ 2) (by ring),
      smul_congr ((q1 * lam) * (lam * q1)) (lam ^ 2 * q1 ^ 2) (by ring),
      smul_congr (q1 * lam) (lam * q1) (by ring)]
    dsimp only [lam, q1]; abel
  have h43 : L 1 2 * L 0 1 = (q : R₀) • (L 0 1 * L 1 2) + lam • (L 0 0 * L 0 2) := by
    simpa [vars3] using re_fwd3 hL 0 1 1 2 (t9 oneL 4 3) (a9 (t9 (qpL 1) 3 4) (t9 lamL 0 5))
  have h50 : L 0 2 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 2) := by
    simpa [vars3, LPoly.eval_qPow_two] using re_bwd3 hL 0 0 2 0 (t9 oneL 5 0) (t9 (qpL 2) 0 5)
  have h51 : L 0 2 * L 1 1 =
      L 1 1 * L 0 2 + lam ^ 2 • (L 0 0 * L 0 2) + ((q : R₀) * lam) • (L 0 1 * L 1 2) := by
    simpa [vars3, ← sq ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀))] using re_bwd3 hL 0 1 2 1 (t9 oneL 5 1)
      (a9 (a9 (t9 oneL 1 5) (t9 (LPoly.mul lamL lamL) 0 5)) (t9 (LPoly.mul (qpL 1) lamL) 3 4))
  have h52 : L 0 2 * L 2 2 =
      L 2 2 * L 0 2 - (lam * q1) • (L 0 0 * L 0 2) - (lam * q1) • (L 0 1 * L 1 2) := by
    simpa [vars3] using re_bwd3 hL 0 2 2 2 (t9 oneL 5 2)
      (s9 (s9 (t9 oneL 2 5) (t9 (LPoly.mul lamL (qpL (-1))) 0 5))
        (t9 (LPoly.mul lamL (qpL (-1))) 3 4))
  have h53 : L 0 2 * L 0 1 = (q : R₀) • (L 0 1 * L 0 2) := by
    simpa [vars3] using re_bwd3 hL 0 0 2 1 (t9 oneL 5 3) (t9 (qpL 1) 3 5)
  have h54 : L 0 2 * L 1 2 = (q : R₀) • (L 1 2 * L 0 2) := by
    have h := re_fwd3 hL 0 1 2 2 (t9 oneL 4 5) (t9 (qpL (-1)) 5 4)
    simp only [NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_qPow_neg_one, one_smul, vars3] at h
    calc L 0 2 * L 1 2 = ((q : R₀) * q1) • (L 0 2 * L 1 2) := by rw [hq, one_smul]
      _ = (q : R₀) • (q1 • (L 0 2 * L 1 2)) := by rw [smul_smul]
      _ = (q : R₀) • (L 1 2 * L 0 2) := by rw [← h]
  have h60 : L 1 0 * L 0 0 = q1 ^ 2 • (L 0 0 * L 1 0) := by
    have h := re_bwd3 hL 1 0 0 0 (t9 (qpL 2) 6 0) (t9 oneL 0 6)
    simp only [NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_qPow_two, one_smul, vars3] at h
    exact eq_qInv_sq_smul q h
  have h61 : L 1 0 * L 1 1 = L 1 1 * L 1 0 + (lam * q1 ^ 3) • (L 0 0 * L 1 0) := by
    have h := re_bwd3 hL 1 1 0 1 (t9 oneL 6 1)
      (a9 (t9 oneL 1 6) (t9 (LPoly.sub oneL (qpL (-2))) 6 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_sub, LPoly.eval_one,
      LPoly.eval_qPow_neg_two, one_smul, vars3] at h
    rw [h, h60, smul_smul,
      smul_congr ((1 - q1 ^ 2) * q1 ^ 2) (lam * q1 ^ 3) (by linear_combination -q1 ^ 2 * hq)]
  have h63 : L 1 0 * L 0 1 =
      L 0 1 * L 1 0 + (lam * q1) • (L 0 0 * L 0 0 - L 0 0 * L 1 1) := by
    have h := re_fwd3 hL 0 1 1 0 (a9 (t9 (qpL 1) 6 3) (t9 lamL 0 1))
      (a9 (t9 (qpL 1) 3 6) (t9 lamL 0 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_lam, LPoly.eval_qPow_one,
      vars3] at h
    have hq' : (q : R₀) • (L 1 0 * L 0 1) =
        (q : R₀) • (L 0 1 * L 1 0) + lam • (L 0 0 * L 0 0 - L 0 0 * L 1 1) := by
      rw [eq_sub_of_add_eq h, smul_sub]; dsimp only [lam, q1]; abel
    have hdiv := eq_qInv_smul q hq'
    simp only [smul_add, smul_smul, Units.inv_mul, one_smul] at hdiv
    rwa [smul_congr (q1 * lam) (lam * q1) (by ring)] at hdiv
  have h64 : L 1 0 * L 1 2 = q1 • (L 1 2 * L 1 0) := by
    have h := re_fwd3 hL 1 1 2 0 (t9 (qpL 1) 6 4) (t9 oneL 4 6)
    simp only [NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_qPow_one, one_smul, vars3] at h
    exact eq_qInv_smul q h
  have h73 : L 2 1 * L 0 1 = q1 • (L 0 1 * L 2 1) := by
    simpa [vars3] using re_fwd3 hL 0 2 1 1 (t9 oneL 7 3) (t9 (qpL (-1)) 3 7)
  have h80 : L 2 0 * L 0 0 = q1 ^ 2 • (L 0 0 * L 2 0) := by
    have h := re_bwd3 hL 2 0 0 0 (t9 (qpL 2) 8 0) (t9 oneL 0 8)
    simp only [NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_qPow_two, one_smul, vars3] at h
    exact eq_qInv_sq_smul q h
  have h83 : L 2 0 * L 0 1 = q1 • (L 0 1 * L 2 0) - (lam * q1) • (L 0 0 * L 2 1) := by
    have h := re_fwd3 hL 0 2 1 0 (a9 (t9 (qpL 1) 8 3) (t9 lamL 0 7)) (t9 oneL 3 8)
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_lam,
      LPoly.eval_qPow_one, one_smul, vars3] at h
    have hdiv := eq_qInv_smul q (eq_sub_of_add_eq h)
    simp only [smul_sub, smul_smul] at hdiv
    rwa [smul_congr (q1 * lam) (lam * q1) (by ring)] at hdiv
  have h71 : L 2 1 * L 1 1 = q1 ^ 2 • (L 1 1 * L 2 1) +
      (lam ^ 2 * q1 ^ 2) • (L 0 0 * L 2 1) - (lam * q1 ^ 2) • (L 0 1 * L 2 0) := by
    have h := re_bwd3 hL 2 1 1 1 (t9 (qpL 2) 7 1)
      (a9 (t9 oneL 1 7) (t9 (LPoly.sub oneL (qpL 2)) 8 3))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_sub, LPoly.eval_one,
      LPoly.eval_qPow_two, one_smul, vars3] at h
    have hdiv := eq_qInv_sq_smul q h
    simp only [smul_add, smul_smul] at hdiv
    rw [hdiv, smul_congr (q1 ^ 2 * (1 - (q : R₀) ^ 2)) (-(lam * q1))
        (by linear_combination -((q : R₀) * q1) * hq),
      h83, neg_smul, smul_sub, smul_smul, smul_smul,
      smul_congr ((lam * q1) * q1) (lam * q1 ^ 2) (by ring),
      smul_congr ((lam * q1) * (lam * q1)) (lam ^ 2 * q1 ^ 2) (by ring)]
    dsimp only [lam, q1]; abel
  have h72 : L 2 1 * L 2 2 = L 2 2 * L 2 1 + (lam * q1 ^ 3) • (L 1 1 * L 2 1) -
      (lam ^ 2 * q1 ^ 4) • (L 0 0 * L 2 1) + (lam * q1 ^ 4) • (L 0 1 * L 2 0) := by
    have h := re_bwd3 hL 2 2 1 2 (t9 oneL 7 2)
      (a9 (a9 (t9 oneL 2 7) (t9 (LPoly.sub oneL (qpL (-2))) 7 1))
        (t9 (LPoly.sub oneL (qpL (-2))) 8 3))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_sub, LPoly.eval_one,
      LPoly.eval_qPow_neg_two, one_smul, vars3] at h
    have h1m : (1 : R₀) - q1 ^ 2 = lam * q1 := by linear_combination -hq
    simp only [h, smul_congr (1 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2) (lam * q1) h1m, h71, h83, smul_sub,
      smul_add, smul_smul, smul_congr ((lam * q1) * q1 ^ 2) (lam * q1 ^ 3) (by ring),
      smul_congr (lam ^ 2 * q1 ^ 4) ((lam * q1) * (lam * q1) - (lam * q1) * (lam ^ 2 * q1 ^ 2))
        (by linear_combination (lam ^ 2 * q1 ^ 2) * hq),
      smul_congr (lam * q1 ^ 4) ((lam * q1) * q1 - (lam * q1) * (lam * q1 ^ 2))
        (by linear_combination (lam * q1 ^ 2) * hq), sub_smul]
    dsimp only [lam, q1]; abel
  have h85 : L 2 0 * L 0 2 = L 0 2 * L 2 0 + (lam * q1) • (L 0 1 * L 1 0) +
      (lam * q1) • (L 0 0 * L 0 0) - (lam * q1) • (L 0 0 * L 2 2) := by
    have h := re_fwd3 hL 0 2 2 0 (a9 (t9 (qpL 1) 8 5) (t9 lamL 0 2))
      (a9 (a9 (t9 (qpL 1) 5 8) (t9 lamL 3 6)) (t9 lamL 0 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_lam, LPoly.eval_qPow_one,
      vars3] at h
    have hdiv := eq_qInv_smul q (eq_sub_of_add_eq h)
    simp only [smul_sub, smul_add, smul_smul, Units.inv_mul, one_smul] at hdiv
    simp only [hdiv,
      smul_congr (((q⁻¹ : R₀ˣ) : R₀) * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀))) (lam * q1) (by ring)]
  have h74 : L 2 1 * L 1 2 = L 1 2 * L 2 1 + (lam * q1 ^ 3) • (L 0 1 * L 1 0) -
      (lam * q1) • (L 0 2 * L 2 0) + (lam * q1) • (L 1 1 * L 1 1) -
      (lam * q1) • (L 1 1 * L 2 2) - (lam ^ 2 * q1 ^ 2) • (L 0 0 * L 1 1) +
      (lam ^ 2 * q1 ^ 2) • (L 0 0 * L 2 2) := by
    have h := re_fwd3 hL 1 2 2 1
      (a9 (a9 (t9 (qpL 1) 7 4) (t9 lamL 1 2)) (t9 lamL 8 5))
      (a9 (a9 (t9 (qpL 1) 4 7) (t9 lamL 1 1)) (t9 lamL 6 3))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_lam, LPoly.eval_qPow_one,
      vars3] at h
    have hdiv := eq_qInv_smul q (eq_sub_of_add_eq (eq_sub_of_add_eq h))
    simp only [smul_sub, smul_add, smul_smul, Units.inv_mul, one_smul] at hdiv
    simp only [hdiv,
      smul_congr (((q⁻¹ : R₀ˣ) : R₀) * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀))) (lam * q1) (by ring),
      h63, h85, smul_add, smul_sub, smul_smul,
      smul_congr ((lam * q1) * (lam * q1)) (lam ^ 2 * q1 ^ 2) (by ring),
      smul_congr (lam * q1 ^ 3) (lam * q1 - lam ^ 2 * q1 ^ 2)
        (by linear_combination (lam * q1) * hq), sub_smul]
    dsimp only [lam, q1]; abel
  have h75 : L 2 1 * L 0 2 = (q : R₀) • (L 0 2 * L 2 1) - lam • (L 2 2 * L 0 1) +
      lam • (L 1 1 * L 0 1) + (lam * q1 ^ 2) • (L 0 0 * L 0 1) := by
    have h := re_fwd3 hL 0 2 2 1 (a9 (t9 oneL 7 5) (t9 lamL 3 2))
      (a9 (a9 (t9 (qpL 1) 5 7) (t9 lamL 0 3)) (t9 lamL 3 1))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_lam,
      LPoly.eval_qPow_one, one_smul, vars3] at h
    have h75c : (lam * q1 ^ 2) • (L 0 0 * L 0 1) =
        lam • (L 0 0 * L 0 1) - (lam * (lam * q1)) • (L 0 0 * L 0 1) := by
      rw [← sub_smul]; exact smul_congr _ _ (by linear_combination lam * hq) _
    rw [eq_sub_of_add_eq h, h31, h32, smul_sub, smul_smul, h75c]
    dsimp only [lam, q1]; abel
  have h76 : L 2 1 * L 1 0 = q1 • (L 1 0 * L 2 1) - (lam * q1 ^ 3) • (L 0 0 * L 2 0) := by
    have h := re_bwd3 hL 2 1 1 0 (a9 (t9 (qpL 1) 7 6) (t9 lamL 8 0)) (t9 oneL 6 7)
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_lam,
      LPoly.eval_qPow_one, one_smul, vars3] at h
    have hdiv := eq_qInv_smul q (eq_sub_of_add_eq h)
    simp only [smul_sub, smul_smul] at hdiv
    rw [hdiv, h80, smul_smul, smul_congr ((q1 * lam) * q1 ^ 2) (lam * q1 ^ 3) (by ring)]
  have h81 : L 2 0 * L 1 1 =
      (L 1 1 - (lam ^ 2 * q1 ^ 2) • L 0 0) * L 2 0 - ((q : R₀) * lam) • (L 2 1 * L 1 0) := by
    have h := re_fwd3 hL 2 1 0 1
      (a9 (t9 oneL 1 8) (t9 (LPoly.sub oneL (qpL 2)) 7 6))
      (a9 (t9 oneL 8 1) (t9 (LPoly.mul lamL lamL) 8 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_sub, LPoly.eval_mul,
      LPoly.eval_one, LPoly.eval_lam, LPoly.eval_qPow_two, one_smul, vars3,
      ← sq ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀))] at h
    rw [eq_sub_iff_add_eq.mpr h.symm, h80,
      smul_congr (1 - (q : R₀) ^ 2) (-((q : R₀) * lam)) (by linear_combination -hq),
      smul_smul, sub_mul, smul_mul_assoc, neg_smul]
    dsimp only [lam, q1]; abel
  have h82 : L 2 0 * L 2 2 =
      (L 2 2 + (lam * q1 ^ 3) • L 0 0) * L 2 0 + (lam * q1) • (L 2 1 * L 1 0) := by
    have h := re_fwd3 hL 2 2 2 0 (t9 (qpL 1) 8 2)
      (a9 (a9 (t9 (qpL 1) 2 8) (t9 lamL 7 6)) (t9 lamL 8 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_lam, LPoly.eval_qPow_one,
      vars3] at h
    have hdiv := eq_qInv_smul q h
    simp only [smul_add, smul_smul, Units.inv_mul, one_smul] at hdiv
    rw [hdiv, h80, smul_smul, smul_congr (q1 * lam) (lam * q1) (by ring),
      smul_congr ((q1 * lam) * q1 ^ 2) (lam * q1 ^ 3) (by ring), add_mul, smul_mul_assoc]
    dsimp only [lam, q1]; abel
  have h84 : L 2 0 * L 1 2 = (q : R₀) • (L 1 2 * L 2 0) - lam • (L 2 2 * L 1 0) +
      lam • (L 1 1 * L 1 0) + (lam * q1 ^ 2) • (L 0 0 * L 1 0) := by
    have h := re_fwd3 hL 1 2 2 0 (a9 (t9 oneL 8 4) (t9 lamL 6 2))
      (a9 (a9 (t9 (qpL 1) 4 8) (t9 lamL 1 6)) (t9 lamL 6 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_lam,
      LPoly.eval_qPow_one, one_smul, vars3] at h
    rw [eq_sub_of_add_eq h, h60, h62, smul_smul]
    dsimp only [lam, q1]; abel
  have h86 : L 2 0 * L 1 0 = q1 • (L 1 0 * L 2 0) := by
    have h := re_bwd3 hL 2 1 0 0 (t9 (qpL 1) 8 6) (t9 oneL 6 8)
    simp only [NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_qPow_one, one_smul, vars3] at h
    exact eq_qInv_smul q h
  have h87 : L 2 0 * L 2 1 = q1 • (L 2 1 * L 2 0) := by
    have h := re_fwd3 hL 2 2 1 0 (t9 (qpL 1) 8 7) (t9 oneL 7 8)
    simp only [NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_qPow_one, one_smul, vars3] at h
    exact eq_qInv_smul q h
  exact ⟨⟨h10, h20, h21⟩, ⟨h30, h31, h32, h62, h40, h70⟩, ⟨h65, h41, h42, h43⟩,
    ⟨h50, h51, h52, h53, h54⟩, ⟨h60, h61, h63, h64, h73⟩, ⟨h80, h83, h71, h72, h85⟩,
    ⟨h74, h75, h76, h81, h82, h84, h86, h87⟩⟩

end ReflectionEquation

namespace Matrix

/-- Equivalence between `Matrix.IsReflectionMatrix` and Pyatov's 36 PBW relations for `3 × 3`
matrices. -/
theorem isReflectionMatrix_fin_three_iff_pbw {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    L.IsReflectionMatrix q ↔ L.IsPyatovPBW3 q := by
  refine ⟨ReflectionEquation.isPyatovPBW3_of_isReflectionMatrix q L, fun hL ↦ ?_⟩
  rw [Matrix.isReflectionMatrix_iff]; intro i₁ i₂ j₁ j₂
  rw [← sub_eq_zero, ← ReflectionEquation.eval_reDiffPoly ReflectionEquation.idx3
    q L (ReflectionEquation.vars3 L) (ReflectionEquation.vars3_idx3 L) i₁ i₂ j₁ j₂]
  have hnorm : ∀ a b c d : Fin 3,
      ReflectionEquation.NCPoly9.normPoly 4
        (ReflectionEquation.reDiffPoly ReflectionEquation.idx3 a b c d) = [] := by decide
  exact ReflectionEquation.NCPoly9.eval_eq_zero_of_normPoly q (ReflectionEquation.vars3 L)
    (ReflectionEquation.pbw3_rules_of_isPyatovPBW3 q L hL) 4 _ (hnorm i₁ i₂ j₁ j₂)

/-! ### 5. Pyatov's PBW Presentation for `2 × 2` Reflection Matrices -/

/-- Pyatov's 6 PBW straightening relations for a `2 × 2` reflection matrix `L`. -/
def IsPyatovPBW2 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) : Prop :=
  let lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀); let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀)
  L 1 1 * L 0 0 = L 0 0 * L 1 1 ∧ L 0 1 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 1) ∧
  L 0 1 * L 1 1 = L 1 1 * L 0 1 - (lam * q1) • (L 0 0 * L 0 1) ∧
  L 1 0 * L 0 0 = q1 ^ 2 • (L 0 0 * L 1 0) ∧
  L 1 0 * L 1 1 = L 1 1 * L 1 0 + (lam * q1 ^ 3) • (L 0 0 * L 1 0) ∧
  L 1 0 * L 0 1 = L 0 1 * L 1 0 + (lam * q1) • (L 0 0 * L 0 0 - L 0 0 * L 1 1)

theorem isPyatovPBW2_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) :
    L.IsPyatovPBW2 q ↔
      let lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀); let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀)
      L 1 1 * L 0 0 = L 0 0 * L 1 1 ∧ L 0 1 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 1) ∧
      L 0 1 * L 1 1 = L 1 1 * L 0 1 - (lam * q1) • (L 0 0 * L 0 1) ∧
      L 1 0 * L 0 0 = q1 ^ 2 • (L 0 0 * L 1 0) ∧
      L 1 0 * L 1 1 = L 1 1 * L 1 0 + (lam * q1 ^ 3) • (L 0 0 * L 1 0) ∧
      L 1 0 * L 0 1 = L 0 1 * L 1 0 + (lam * q1) • (L 0 0 * L 0 0 - L 0 0 * L 1 1) := Iff.rfl

end Matrix

namespace ReflectionEquation

local notation "t4" => @NCPoly.term2 4
local notation "a4" => @NCPoly.addPoly 4
local notation "s4" => @NCPoly.subPoly 4

/-- Every `2 × 2` matrix satisfying `Matrix.IsPyatovPBW2` obeys all 6 ordered pair straightening
identities encoded by `pbwRule4`. -/
theorem pbw2_rules_of_isPyatovPBW2 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) (hL : L.IsPyatovPBW2 q) :
    ∀ x y : Fin 4, (y : ℕ) < (x : ℕ) →
      vars2 L x * vars2 L y = NCPoly4.eval q (vars2 L) (pbwRule4 x y) := by
  rcases hL with ⟨h10, h20, h21, h30, h31, h32⟩
  have h32' : L 1 0 * L 0 1 = L 0 1 * L 1 0 +
      (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0) -
      (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 1 1) := by
    rw [h32, smul_sub, add_sub_assoc]
  intro x y hyx
  fin_cases x <;> fin_cases y <;> try exact absurd hyx (by decide)
  all_goals simp only [NCPoly4.eval_def, pbwRule4, vars2, NCPoly.eval_addPoly,
    NCPoly.eval_subPoly, NCPoly.eval_term2, LPoly.eval_mul, LPoly.eval_one, LPoly.eval_lam,
    LPoly.eval_qPow_two, LPoly.eval_qPow_neg_one, LPoly.eval_qPow_neg_two,
    LPoly.eval_qPow_neg_three, one_smul]
  exacts [h10, h20, h21, h30, h31, h32']

private theorem isPyatovPBW2_of_isReflectionMatrix {R₀ A : Type*}
    [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) (hL : L.IsReflectionMatrix q) :
    L.IsPyatovPBW2 q := by
  let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀); let lam : R₀ := (q : R₀) - q1
  have hq : (q : R₀) * q1 = 1 := Units.mul_inv q
  have h10 : L 1 1 * L 0 0 = L 0 0 * L 1 1 := by
    simpa [vars2] using re_fwd idx2 q L hL (vars2 L) (vars2_idx2 L) 0 1 0 1
      (t4 LPoly.one 1 0) (t4 LPoly.one 0 1)
  have h20 : L 0 1 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 1) := by
    simpa [vars2, LPoly.eval_qPow_two] using re_bwd idx2 q L hL (vars2 L) (vars2_idx2 L) 0 0 1 0
      (t4 LPoly.one 2 0) (t4 (LPoly.qPow 2) 0 2)
  have h21 : L 0 1 * L 1 1 = L 1 1 * L 0 1 - (lam * q1) • (L 0 0 * L 0 1) := by
    simpa [vars2] using re_bwd idx2 q L hL (vars2 L) (vars2_idx2 L) 0 1 1 1 (t4 LPoly.one 2 1)
      (s4 (t4 LPoly.one 1 2) (t4 (LPoly.mul LPoly.lam (LPoly.qPow (-1))) 0 2))
  have h30 : L 1 0 * L 0 0 = q1 ^ 2 • (L 0 0 * L 1 0) := by
    have h := re_bwd idx2 q L hL (vars2 L) (vars2_idx2 L) 1 0 0 0 (t4 (LPoly.qPow 2) 3 0)
      (t4 LPoly.one 0 3)
    simp only [NCPoly.eval_term2, LPoly.eval_one, LPoly.eval_qPow_two, one_smul, vars2] at h
    exact eq_qInv_sq_smul q h
  have h31 : L 1 0 * L 1 1 = L 1 1 * L 1 0 + (lam * q1 ^ 3) • (L 0 0 * L 1 0) := by
    have h := re_bwd idx2 q L hL (vars2 L) (vars2_idx2 L) 1 1 0 1 (t4 LPoly.one 3 1)
      (a4 (t4 LPoly.one 1 3) (t4 (LPoly.sub LPoly.one (LPoly.qPow (-2))) 3 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_sub, LPoly.eval_one,
      LPoly.eval_qPow_neg_two, one_smul, vars2] at h
    rw [h, h30, smul_smul,
      smul_congr ((1 - q1 ^ 2) * q1 ^ 2) (lam * q1 ^ 3) (by linear_combination -q1 ^ 2 * hq)]
  have h32 : L 1 0 * L 0 1 =
      L 0 1 * L 1 0 + (lam * q1) • (L 0 0 * L 0 0 - L 0 0 * L 1 1) := by
    have h := re_fwd idx2 q L hL (vars2 L) (vars2_idx2 L) 0 1 1 0
      (a4 (t4 (LPoly.qPow 1) 3 2) (t4 LPoly.lam 0 1))
      (a4 (t4 (LPoly.qPow 1) 2 3) (t4 LPoly.lam 0 0))
    simp only [NCPoly.eval_addPoly, NCPoly.eval_term2, LPoly.eval_lam, LPoly.eval_qPow_one,
      vars2] at h
    have hq' : (q : R₀) • (L 1 0 * L 0 1) =
        (q : R₀) • (L 0 1 * L 1 0) + lam • (L 0 0 * L 0 0 - L 0 0 * L 1 1) := by
      rw [eq_sub_of_add_eq h, smul_sub]; dsimp only [lam, q1]; abel
    have hdiv := eq_qInv_smul q hq'
    simp only [smul_add, smul_smul, Units.inv_mul, one_smul] at hdiv
    rwa [smul_congr (q1 * lam) (lam * q1) (by ring)] at hdiv
  exact ⟨h10, h20, h21, h30, h31, h32⟩

end ReflectionEquation

namespace Matrix

/-- Equivalence between `Matrix.IsReflectionMatrix` and Pyatov's 6 PBW relations for `2 × 2`
matrices. -/
theorem isReflectionMatrix_fin_two_iff_pbw {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) :
    L.IsReflectionMatrix q ↔ L.IsPyatovPBW2 q := by
  refine ⟨ReflectionEquation.isPyatovPBW2_of_isReflectionMatrix q L, fun hL ↦ ?_⟩
  rw [Matrix.isReflectionMatrix_iff]; intro i₁ i₂ j₁ j₂
  rw [← sub_eq_zero, ← ReflectionEquation.eval_reDiffPoly ReflectionEquation.idx2
    q L (ReflectionEquation.vars2 L) (ReflectionEquation.vars2_idx2 L) i₁ i₂ j₁ j₂]
  have hnorm : ∀ a b c d : Fin 2,
      ReflectionEquation.NCPoly4.normPoly 3
        (ReflectionEquation.reDiffPoly ReflectionEquation.idx2 a b c d) = [] := by decide
  exact ReflectionEquation.NCPoly4.eval_eq_zero_of_normPoly q (ReflectionEquation.vars2 L)
    (ReflectionEquation.pbw2_rules_of_isPyatovPBW2 q L hL) 3 _ (hnorm i₁ i₂ j₁ j₂)

end Matrix
