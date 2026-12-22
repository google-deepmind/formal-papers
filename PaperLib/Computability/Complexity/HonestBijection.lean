/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.Nat.Log
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomially Honest Functions and Two-Way Bijections

This module develops the complexity-theoretic algebra of polynomially length-bounded word
transformations, polynomially honest word functions, and two-way bijections, proved under standard
Lean axioms.

A word map `f : List α → List β` is *polynomially length-bounded* (`IsPolyLengthBounded`) when a
polynomial over `ℕ` bounds `(f x).length` in terms of `x.length`, and *polynomially honest*
(`IsPolynomiallyHonest`) when a polynomial over `ℕ` bounds `x.length` in terms of `(f x).length`,
precluding super-polynomial compression of inputs. Relative to any function complexity class
`InClass : (List α → List α) → Prop`, a bijection `f : List α → List α` is a *two-way bijection*
(`IsTwoWayBijectionWrt`) when both `f` and its inverse belong to `InClass` and are polynomially
honest. Whenever every member of `InClass` is polynomially length-bounded (as holds for
deterministic polynomial-time single-tape Turing machines), polynomial honesty of both `f` and
`f⁻¹` follows automatically from `f ∈ InClass` and `f⁻¹ ∈ InClass`.

## Main definitions

- `PaperLib.Computability.IsPolyLengthBounded`: polynomial upper bound on output word length in
  terms of input word length.
- `PaperLib.Computability.IsPolynomiallyHonest`: polynomial upper bound on input word length in
  terms of output word length (polynomial honesty).
- `PaperLib.Computability.IsTwoWayBijectionWrt`: bijections `f : List α → List α` such that both
  `f` and `f⁻¹` are polynomially honest and belong to a function class `InClass`.
- `PaperLib.Computability.IsPolyTimeTwoWayBijection`: two-way bijections on `List Symbol` with
  respect to `Computability.ComputableInPolyTime (id : List Symbol → List Symbol) id`.

## Main results

- `PaperLib.Computability.IsPolyLengthBounded.id`,
  `PaperLib.Computability.IsPolyLengthBounded.comp`,
  `PaperLib.Computability.IsPolyLengthBounded.of_polyTimeComputable`: closure of polynomial
  length-boundedness under identity and composition, and derivation from polynomial-time
  computability on single-tape Turing machines.
- `PaperLib.Computability.IsPolynomiallyHonest.id`,
  `PaperLib.Computability.IsPolynomiallyHonest.comp`,
  `PaperLib.Computability.IsPolyLengthBounded.isPolynomiallyHonest_of_leftInverse`: closure of
  polynomial honesty under identity and composition, and automatic polynomial honesty of any map
  admitting a polynomially length-bounded left inverse.
- `PaperLib.Computability.isTwoWayBijectionWrt_iff_inClass`: when every function in `InClass` is
  polynomially length-bounded, a bijection is two-way with respect to `InClass` if and only if
  both `f` and `f⁻¹` belong to `InClass`.
- `PaperLib.Computability.IsTwoWayBijectionWrt.id`,
  `PaperLib.Computability.IsTwoWayBijectionWrt.of_inverse`,
  `PaperLib.Computability.IsTwoWayBijectionWrt.comp`: group closure of two-way bijections under
  identity, inversion, and composition.
- `PaperLib.Computability.isPolyTimeTwoWayBijection_iff`: characterization of polynomial-time
  two-way bijections via two-sided polynomial-time computability.

## References

- L. A. Hemaspaandra and M. Ogihara, *The Complexity Theory Companion*, Texts in Theoretical
  Computer Science, Springer, 2002, ISBN 978-3-540-42545-8.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.

## Tags

computational complexity, polynomial honesty, two-way bijection, FP, Turing machine
-/

public section

open Function Polynomial

namespace PaperLib.Computability

section WordBounds

variable {α β γ : Type*}

/-- A word function `f : List α → List β` is *polynomially length-bounded* if there exists a
polynomial `p : Polynomial ℕ` such that `(f x).length ≤ p.eval x.length` for every input `x`. -/
@[expose]
def IsPolyLengthBounded (f : List α → List β) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x : List α, (f x).length ≤ p.eval x.length

/-- Characterization of `IsPolyLengthBounded` by an explicit polynomial length upper bound. -/
theorem isPolyLengthBounded_iff {f : List α → List β} :
    IsPolyLengthBounded f ↔
      ∃ p : Polynomial ℕ, ∀ x : List α, (f x).length ≤ p.eval x.length :=
  Iff.rfl

/-- The identity function on words is polynomially length-bounded (by `X`). -/
@[simp]
theorem IsPolyLengthBounded.id : IsPolyLengthBounded (fun x : List α ↦ x) :=
  ⟨X, fun x ↦ by simp⟩

/-- Composition preserves polynomial length-boundedness via polynomial composition over `ℕ`. -/
theorem IsPolyLengthBounded.comp {g : List β → List γ} {f : List α → List β}
    (hg : IsPolyLengthBounded g) (hf : IsPolyLengthBounded f) :
    IsPolyLengthBounded (g ∘ f) := by
  rcases hg with ⟨pg, hpg⟩
  rcases hf with ⟨pf, hpf⟩
  refine ⟨pg.comp pf, fun x ↦ ?_⟩
  rw [Function.comp_apply, eval_comp]
  exact (hpg (f x)).trans (pg.monotone_eval_nat (hpf x))

/-- Any constant word function is polynomially length-bounded. -/
@[simp]
theorem IsPolyLengthBounded.const (w : List β) :
    IsPolyLengthBounded (fun _ : List α ↦ w) :=
  ⟨C w.length, fun _ ↦ by simp⟩

/-- Every polynomial-time computable word function is polynomially length-bounded. -/
theorem IsPolyLengthBounded.of_polyTimeComputable {Symbol : Type}
    {f : List Symbol → List Symbol}
    (hf : Computability.ComputableInPolyTime (_root_.id : List Symbol → List Symbol) _root_.id f) :
    IsPolyLengthBounded f :=
  hf.exists_output_length_poly

/-- A word function `f : List α → List β` is *polynomially honest* if there exists a polynomial
`q : Polynomial ℕ` such that `x.length ≤ q.eval (f x).length` for every input word `x`, so `f`
never shrinks inputs super-polynomially. -/
@[expose]
def IsPolynomiallyHonest (f : List α → List β) : Prop :=
  ∃ q : Polynomial ℕ, ∀ x : List α, x.length ≤ q.eval (f x).length

/-- Characterization of `IsPolynomiallyHonest` by an explicit polynomial lower-growth witness. -/
theorem isPolynomiallyHonest_iff {f : List α → List β} :
    IsPolynomiallyHonest f ↔
      ∃ q : Polynomial ℕ, ∀ x : List α, x.length ≤ q.eval (f x).length :=
  Iff.rfl

/-- The identity function on words is polynomially honest (with witness `X`). -/
@[simp]
theorem IsPolynomiallyHonest.id : IsPolynomiallyHonest (fun x : List α ↦ x) :=
  ⟨X, fun x ↦ by simp⟩

/-- Composition of polynomially honest word functions is polynomially honest. -/
theorem IsPolynomiallyHonest.comp {g : List β → List γ} {f : List α → List β}
    (hg : IsPolynomiallyHonest g) (hf : IsPolynomiallyHonest f) :
    IsPolynomiallyHonest (g ∘ f) := by
  rcases hf with ⟨qf, hqf⟩
  rcases hg with ⟨qg, hqg⟩
  refine ⟨qf.comp qg, fun x ↦ ?_⟩
  rw [Function.comp_apply, eval_comp]
  exact (hqf x).trans (qf.monotone_eval_nat (hqg (f x)))

/-- If `f` admits a left inverse `g` that is polynomially length-bounded, then `f` is
automatically polynomially honest. -/
theorem IsPolyLengthBounded.isPolynomiallyHonest_of_leftInverse
    {f : List α → List β} {g : List β → List α}
    (hg : IsPolyLengthBounded g) (hinv : LeftInverse g f) :
    IsPolynomiallyHonest f := by
  rcases hg with ⟨p, hp⟩
  refine ⟨p, fun x ↦ ?_⟩
  simpa only [hinv x] using hp (f x)

/-- Every length-nondecreasing word function (`x.length ≤ (f x).length`) is polynomially honest.
-/
theorem IsPolynomiallyHonest.of_length_le {f : List α → List β}
    (hle : ∀ x : List α, x.length ≤ (f x).length) :
    IsPolynomiallyHonest f :=
  ⟨X, fun x ↦ by simpa using hle x⟩

end WordBounds

section TwoWayBijection

variable {α : Type*}

/-- Relative to a function class `InClass : (List α → List α) → Prop`, a map `f : List α → List α`
is a *two-way bijection* if `f` is bijective and both `f` and its inverse `g` are polynomially
honest and belong to `InClass`. -/
@[expose]
def IsTwoWayBijectionWrt (InClass : (List α → List α) → Prop)
    (f : List α → List α) : Prop :=
  ∃ g : List α → List α,
    LeftInverse g f ∧ RightInverse g f ∧
      IsPolynomiallyHonest f ∧ IsPolynomiallyHonest g ∧ InClass f ∧ InClass g

/-- Every two-way bijection with respect to `InClass` is bijective. -/
theorem IsTwoWayBijectionWrt.bijective {InClass : (List α → List α) → Prop}
    {f : List α → List α} (hf : IsTwoWayBijectionWrt InClass f) : Bijective f := by
  rcases hf with ⟨g, hL, hR, -, -, -, -⟩
  exact ⟨hL.injective, hR.surjective⟩

/-- Every two-way bijection with respect to `InClass` belongs to `InClass`. -/
theorem IsTwoWayBijectionWrt.inClass {InClass : (List α → List α) → Prop}
    {f : List α → List α} (hf : IsTwoWayBijectionWrt InClass f) : InClass f := by
  rcases hf with ⟨_, -, -, -, -, hfC, -⟩
  exact hfC

/-- Every two-way bijection with respect to `InClass` is polynomially honest. -/
theorem IsTwoWayBijectionWrt.honest {InClass : (List α → List α) → Prop}
    {f : List α → List α} (hf : IsTwoWayBijectionWrt InClass f) : IsPolynomiallyHonest f := by
  rcases hf with ⟨_, -, -, hHon, -, -, -⟩
  exact hHon

/-- Any two-sided inverse `g` of a two-way bijection `f` belongs to `InClass` and is itself a
two-way bijection with respect to `InClass`. -/
theorem IsTwoWayBijectionWrt.of_inverse {InClass : (List α → List α) → Prop}
    {f g : List α → List α} (hf : IsTwoWayBijectionWrt InClass f)
    (hL : LeftInverse g f) (hR : RightInverse g f) :
    IsTwoWayBijectionWrt InClass g := by
  rcases hf with ⟨g', hL', _hR', hHonF, hHonG', hfC, hg'C⟩
  have hgg' : g = g' := funext fun y ↦ by rw [← hR y, hL (g y), hL' (g y)]
  subst hgg'
  exact ⟨f, hR, hL, hHonG', hHonF, hg'C, hfC⟩

/-- For an equivalence `e : List α ≃ List α`, `e` is a two-way bijection iff `e.symm` is. -/
@[simp]
theorem isTwoWayBijectionWrt_symm_iff {InClass : (List α → List α) → Prop}
    (e : List α ≃ List α) :
    IsTwoWayBijectionWrt InClass e.symm ↔ IsTwoWayBijectionWrt InClass e :=
  ⟨fun h ↦ h.of_inverse e.right_inv e.left_inv, fun h ↦ h.of_inverse e.left_inv e.right_inv⟩

/-- When every function in `InClass` is polynomially length-bounded, polynomial honesty of `f` and
`f⁻¹` is redundant: a map `f` is a two-way bijection with respect to `InClass` if and only if it
admits a two-sided inverse `g` with both `f ∈ InClass` and `g ∈ InClass`. -/
theorem isTwoWayBijectionWrt_iff_inClass {InClass : (List α → List α) → Prop}
    (hBound : ∀ h : List α → List α, InClass h → IsPolyLengthBounded h)
    {f : List α → List α} :
    IsTwoWayBijectionWrt InClass f ↔
      ∃ g : List α → List α,
        LeftInverse g f ∧ RightInverse g f ∧ InClass f ∧ InClass g := by
  constructor
  · rintro ⟨g, hL, hR, -, -, hfC, hgC⟩
    exact ⟨g, hL, hR, hfC, hgC⟩
  · rintro ⟨g, hL, hR, hfC, hgC⟩
    exact ⟨g, hL, hR,
      (hBound g hgC).isPolynomiallyHonest_of_leftInverse hL,
      (hBound f hfC).isPolynomiallyHonest_of_leftInverse hR,
      hfC, hgC⟩

/-- Characterization of `IsTwoWayBijectionWrt` for a known bijection `f` (`Function.Bijective f`)
via `(Equiv.ofBijective f hbij).symm`. -/
theorem isTwoWayBijectionWrt_of_bijective_iff {InClass : (List α → List α) → Prop}
    {f : List α → List α} (hbij : Bijective f) :
    IsTwoWayBijectionWrt InClass f ↔
      IsPolynomiallyHonest f ∧
        IsPolynomiallyHonest (Equiv.ofBijective f hbij).symm ∧
        InClass f ∧
        InClass (Equiv.ofBijective f hbij).symm := by
  let e := Equiv.ofBijective f hbij
  constructor
  · rintro ⟨g, hL, _hR, hHonF, hHonG, hfC, hgC⟩
    have hge : g = e.symm := funext fun y ↦ by
      have hy : f (e.symm y) = y := e.apply_symm_apply y
      calc g y = g (f (e.symm y)) := congrArg g hy.symm
        _ = e.symm y := hL (e.symm y)
    subst hge
    exact ⟨hHonF, hHonG, hfC, hgC⟩
  · rintro ⟨hHonF, hHonG, hfC, hgC⟩
    exact ⟨e.symm, e.left_inv, e.right_inv, hHonF, hHonG, hfC, hgC⟩

/-- The identity on `List α` is a two-way bijection whenever `InClass` contains the identity. -/
theorem IsTwoWayBijectionWrt.id {InClass : (List α → List α) → Prop}
    (hid : InClass (fun x : List α ↦ x)) :
    IsTwoWayBijectionWrt InClass (fun x : List α ↦ x) :=
  ⟨fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl, .id, .id, hid, hid⟩

/-- Two-way bijections with respect to `InClass` are closed under composition whenever `InClass`
is closed under composition. -/
theorem IsTwoWayBijectionWrt.comp {InClass : (List α → List α) → Prop}
    (hcomp : ∀ {g f : List α → List α}, InClass g → InClass f → InClass (g ∘ f))
    {g f : List α → List α}
    (hg : IsTwoWayBijectionWrt InClass g) (hf : IsTwoWayBijectionWrt InClass f) :
    IsTwoWayBijectionWrt InClass (g ∘ f) := by
  rcases hg with ⟨ginv, hgL, hgR, hHonG, hHonGinv, hgC, hginvC⟩
  rcases hf with ⟨finv, hfL, hfR, hHonF, hHonFinv, hfC, hfinvC⟩
  refine ⟨finv ∘ ginv,
    fun x ↦ by simp [Function.comp_apply, hgL (f x), hfL x],
    fun y ↦ by simp [Function.comp_apply, hfR (ginv y), hgR y],
    hHonG.comp hHonF, hHonFinv.comp hHonGinv,
    hcomp hgC hfC, hcomp hfinvC hginvC⟩

/-- Two-way bijections on `List Symbol` with respect to polynomial-time Turing machine
computability (`Computability.ComputableInPolyTime`). -/
@[expose]
def IsPolyTimeTwoWayBijection {Symbol : Type} (f : List Symbol → List Symbol) : Prop :=
  IsTwoWayBijectionWrt
    (Computability.ComputableInPolyTime (id : List Symbol → List Symbol) id) f

/-- Characterization of polynomial-time two-way bijections: polynomial honesty of both `f` and
`f⁻¹` follows automatically from two-sided polynomial-time computability. -/
theorem isPolyTimeTwoWayBijection_iff {Symbol : Type} {f : List Symbol → List Symbol} :
    IsPolyTimeTwoWayBijection f ↔
      ∃ g : List Symbol → List Symbol,
        LeftInverse g f ∧ RightInverse g f ∧
          Computability.ComputableInPolyTime (id : List Symbol → List Symbol) id f ∧
          Computability.ComputableInPolyTime (id : List Symbol → List Symbol) id g :=
  isTwoWayBijectionWrt_iff_inClass (fun _ ↦ IsPolyLengthBounded.of_polyTimeComputable)

/-- The identity on `List Symbol` is a polynomial-time two-way bijection. -/
theorem IsPolyTimeTwoWayBijection.id {Symbol : Type} [Finite Symbol] :
    IsPolyTimeTwoWayBijection (fun x : List Symbol ↦ x) :=
  IsTwoWayBijectionWrt.id
    (Computability.computableInPolyTime_id (_root_.id : List Symbol → List Symbol))

/-- Polynomial-time two-way bijections are closed under two-sided inversion. -/
theorem IsPolyTimeTwoWayBijection.of_inverse {Symbol : Type}
    {f g : List Symbol → List Symbol}
    (hf : IsPolyTimeTwoWayBijection f) (hL : LeftInverse g f) (hR : RightInverse g f) :
    IsPolyTimeTwoWayBijection g :=
  IsTwoWayBijectionWrt.of_inverse hf hL hR

/-- Polynomial-time two-way bijections are closed under composition. -/
theorem IsPolyTimeTwoWayBijection.comp {Symbol : Type}
    {g f : List Symbol → List Symbol}
    (hg : IsPolyTimeTwoWayBijection g) (hf : IsPolyTimeTwoWayBijection f) :
    IsPolyTimeTwoWayBijection (g ∘ f) :=
  IsTwoWayBijectionWrt.comp (fun h1 h2 ↦ h2.comp h1) hg hf

/-! ### Private Non-Vacuity and Sharpness Checks -/

private def flipFirstBit : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: bs

private theorem flipFirstBit_involutive : Involutive flipFirstBit := by
  rintro (_ | ⟨b, bs⟩) <;> simp [flipFirstBit]

private def flipFirstBitProg : Unit → Turing.TM2.Stmt (fun _ : Unit ↦ Bool) Unit (Option Bool)
  | () =>
    .pop () (fun _ o ↦ o)
      (.branch Option.isSome
        (.push () (fun o ↦ !(o.getD false)) (.load (fun _ ↦ none) .halt))
        (.load (fun _ ↦ none) .halt))

private theorem isPolyTimeTwoWayBijection_flipFirstBit :
    IsPolyTimeTwoWayBijection flipFirstBit := by
  rw [isPolyTimeTwoWayBijection_iff]
  have hpoly :
      Computability.ComputableInPolyTime (_root_.id : List Bool → List Bool) _root_.id
        flipFirstBit := by
    refine Computability.computableInPolyTime_iff.mpr ⟨{
      tm :=
        { K := Unit, k₀ := (), k₁ := (), Γ := fun _ ↦ Bool, Λ := Unit, main := (),
          σ := Option Bool, initialState := none, m := flipFirstBitProg }
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 1
      outputsFun := fun w ↦ by
        refine ⟨⟨1, ?_⟩, by simp⟩
        cases w with
        | nil =>
          change some _ = some _
          congr 1
        | cons b bs =>
          change some _ = some _
          congr 1
    }⟩
  exact ⟨flipFirstBit, flipFirstBit_involutive, flipFirstBit_involutive, hpoly, hpoly⟩

private theorem not_isPolynomiallyHonest_logShrink :
    ¬ IsPolynomiallyHonest (fun w : List Bool ↦ List.replicate (Nat.log 2 w.length) false) := by
  rintro ⟨q, hq⟩
  have hpow : ∀ m : ℕ, m + 1 < 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => omega
  have hex : ∃ k : ℕ, q.eval k < 2 ^ k := by
    suffices ∀ d a : ℕ, ∃ k : ℕ, a * (k + 1) ^ d < 2 ^ k by
      have had : ∀ n : ℕ, q.eval n ≤ (q.eval 1 + q.eval 0) * (n + 1) ^ q.natDegree := by
        intro n
        cases n with
        | zero => simp
        | succ n =>
          have h1 : q.eval (n + 1) ≤ q.eval 1 * (n + 1) ^ q.natDegree := by
            rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            simp only [one_pow, mul_one]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
          have h2 : (n + 1) ^ q.natDegree ≤ (n + 1 + 1) ^ q.natDegree :=
            Nat.pow_le_pow_left (Nat.le_succ _) _
          exact h1.trans (Nat.mul_le_mul (Nat.le_add_right _ _) h2)
      rcases this q.natDegree (q.eval 1 + q.eval 0) with ⟨k, hk⟩
      exact ⟨k, (had k).trans_lt hk⟩
    intro d
    induction d with
    | zero =>
      intro a
      refine ⟨a + 1, ?_⟩
      simp only [pow_zero, mul_one]
      exact (Nat.lt_succ_self a).trans (hpow a)
    | succ d ih =>
      intro a
      rcases ih (a * 4 ^ (d + 1) + 1) with ⟨m, hm⟩
      refine ⟨2 * m + 2, ?_⟩
      have hbase : 2 * m + 2 + 1 ≤ 4 * (m + 1) := by omega
      have h1 : a * (2 * m + 2 + 1) ^ (d + 1) ≤ a * (4 * (m + 1)) ^ (d + 1) :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_left hbase (d + 1))
      have h2 : a * (4 * (m + 1)) ^ (d + 1) = (a * 4 ^ (d + 1)) * (m + 1) ^ d * (m + 1) := by
        rw [mul_pow]
        ring
      have h3 : (a * 4 ^ (d + 1)) * (m + 1) ^ d < 2 ^ m :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hm
      have h4 : m + 1 < 2 ^ (m + 2) :=
        (hpow m).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have h5 : (a * 4 ^ (d + 1)) * (m + 1) ^ d * (m + 1) < 2 ^ m * 2 ^ (m + 2) :=
        Nat.mul_lt_mul_of_lt_of_lt h3 h4
      have h6 : 2 ^ m * 2 ^ (m + 2) = 2 ^ (2 * m + 2) := by
        rw [← pow_add]
        congr 1
        omega
      exact h1.trans_lt (h2 ▸ h6 ▸ h5)
  rcases hex with ⟨k, hk⟩
  let w := List.replicate (2 ^ k) false
  have hw := hq w
  have hlen : (List.replicate (Nat.log 2 w.length) false).length = k := by
    simp [w, Nat.log_pow (by decide : 1 < 2)]
  rw [hlen] at hw
  have hlenw : w.length = 2 ^ k := by simp [w]
  rw [hlenw] at hw
  omega

end TwoWayBijection

end PaperLib.Computability
