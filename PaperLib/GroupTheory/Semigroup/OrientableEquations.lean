/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# One-Variable Orientable Equations over Semigroups

For an arbitrary semigroup `S`, this module formalizes one-variable simple and orientable
equations $a = b t c$ over `S`, the subset `Semigroup.orientable S` of orientable elements, and
the bundled subsemigroup `Semigroup.orientableSubsemigroup S` (`Orientable(S)`), under standard
Lean axioms. See A. H. Clifford, P. A. Cummings, and J. Teymouri, "Two cancellative commutative
congruences and group diagrams", Semigroup Forum 50 (1995), 243–246.

Because a general semigroup `S` need not possess an identity element, potentially empty words are
modeled canonically in `WithOne S` ($S^1$), while non-empty words reside in `S`. We establish both
the indexed-factorization definition with explicit bijective factor pairings and the equivalent
permutation characterization via `List.Perm` and `Semigroup.withOneProd`, together with a
specialized product characterization when `S` is a `Monoid`.

## Main declarations

* `Semigroup.withOneProd`: product in `WithOne S` of a list of elements of `S`, evaluating to `1`
  on the empty list and to `(l.prod : WithOne M)` on non-empty lists over a monoid `M`.
* `Semigroup.SimpleEquation`, `Semigroup.SimpleEquation.IsSatisfiedBy`,
  `Semigroup.SimpleEquation.IsOrientable`: one-variable simple and orientable equations $a = b t c$
  over `S`.
* `Semigroup.SimpleEquation.isOrientable_iff_exists_list_perm`,
  `Semigroup.SimpleEquation.IsOrientable.length_pos`: list-permutation characterization and
  positivity of the factorization length for orientable one-variable equations.
* `Semigroup.IsOrientableElement`, `Semigroup.orientable`, `Semigroup.orientableSubsemigroup`:
  orientable elements of `S` and the bundled subsemigroup `Orientable(S)`
  (`Semigroup.orientable_mul_mem`), together with the monoid product characterization
  (`Semigroup.mem_orientable_monoid_iff_exists_list_perm`) and membership of idempotents
  (`Semigroup.idempotent_mem_orientable`).
* `Semigroup.exists_simpleEquation_orientable_and_not_orientable`: non-trivial witness on
  `Equiv.Perm (Fin 3)` exhibiting both an orientable and a non-orientable simple equation.

## References

* Paul A Cummings, Brian Ortega, *On a reformulation of the commutator subgroup*,
  arXiv:2211.00187 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

/-! ### List permutation and `Fin` indexing helpers -/

private lemma fin_append_finSumFinEquiv {α : Type*} {m n : ℕ}
    (f : Fin m → α) (g : Fin n → α) (s : Fin m ⊕ Fin n) :
    Fin.append f g (finSumFinEquiv s) = Sum.elim f g s := by
  cases s with
  | inl i => simp
  | inr j => simp

private lemma list_perm_iff_exists_equiv_get {α : Type*} {l₁ l₂ : List α} :
    l₁.Perm l₂ ↔ ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂.get (e i) = l₁.get i := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
    | @cons x la lb _ ih =>
      rcases ih with ⟨e, he⟩
      refine ⟨(finSuccEquiv la.length).trans ((Equiv.optionCongr e).trans
        (finSuccEquiv lb.length).symm), fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simpa using he j
    | swap x y l =>
      refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)), fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
      · simp
      · simp
      · have hk0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
        have hk1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := by
          intro h
          have h' : k.succ.succ = Fin.succ 0 := h.trans Fin.succ_zero_eq_one.symm
          exact Fin.succ_ne_zero k (Fin.succ_inj.mp h')
        simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁, he₁⟩
      rcases ih₂ with ⟨e₂, he₂⟩
      exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩
  · rintro ⟨e, he⟩
    have hlen : l₁.length = l₂.length := by simpa using Fintype.card_congr e
    let σ : Equiv.Perm (Fin l₂.length) := (finCongr hlen).symm.trans e
    have hl₁ : l₁ = List.ofFn (l₂.get ∘ σ) := by
      conv_lhs => rw [← List.ofFn_get l₁, List.ofFn_congr hlen l₁.get]
      congr 1
      funext i
      exact (he ((finCongr hlen).symm i)).symm
    rw [hl₁]
    exact (σ.ofFn_comp_perm l₂.get).trans (by rw [List.ofFn_get])

private lemma ofFn_perm_ofFn_iff {α : Type*} {m₁ m₂ : ℕ} (f : Fin m₁ → α) (g : Fin m₂ → α) :
    (List.ofFn f).Perm (List.ofFn g) ↔
      ∃ (n : ℕ) (x : Fin n → α) (σ₁ : Fin n ≃ Fin m₁) (σ₂ : Fin n ≃ Fin m₂),
        m₁ = n ∧ m₂ = n ∧ (∀ ν, f (σ₁ ν) = x ν) ∧ (∀ ν, g (σ₂ ν) = x ν) := by
  constructor
  · intro h
    have hm : m₁ = m₂ := by simpa using h.length_eq
    rcases list_perm_iff_exists_equiv_get.mp h with ⟨e, he⟩
    let e₁ : Fin m₁ ≃ Fin (List.ofFn f).length := finCongr (List.length_ofFn).symm
    let e₂ : Fin (List.ofFn g).length ≃ Fin m₂ := finCongr List.length_ofFn
    refine ⟨m₁, f, Equiv.refl (Fin m₁), e₁.trans (e.trans e₂), rfl, hm.symm, fun _ ↦ rfl,
      fun ν ↦ ?_⟩
    have hν := he (e₁ ν)
    rw [List.get_ofFn, List.get_ofFn] at hν
    exact hν
  · rintro ⟨n, x, σ₁, σ₂, rfl, rfl, h₁, h₂⟩
    have hx₁ : f ∘ σ₁ = x := funext h₁
    have hx₂ : g ∘ σ₂ = x := funext h₂
    have hp₁ : (List.ofFn x).Perm (List.ofFn f) := hx₁ ▸ Equiv.Perm.ofFn_comp_perm σ₁ f
    have hp₂ : (List.ofFn x).Perm (List.ofFn g) := hx₂ ▸ Equiv.Perm.ofFn_comp_perm σ₂ g
    exact hp₁.symm.trans hp₂

private lemma perm_of_forall_count_eq {α : Type*} {l₁ l₂ : List α}
    (h : ∀ [DecidableEq α] (z : α), l₁.count z = l₂.count z) : l₁.Perm l₂ := by
  classical
  exact List.perm_iff_count.mpr h

/-! ### Products of semigroup words in `WithOne S` -/

section WithOneProd

private lemma coe_mul_ne_one {S : Type*} [Semigroup S] (a : S) (z : WithOne S) :
    (a : WithOne S) * z ≠ 1 := by
  induction z with
  | one => simp
  | coe b =>
    rw [← WithOne.coe_mul]
    exact WithOne.coe_ne_one

/-- Product in `WithOne S` of a list of elements of a semigroup `S`, sending the empty list to `1`
and a non-empty list `[s₁, …, sₖ]` to `(s₁ * ⋯ * sₖ : S)` coerced to `WithOne S`. -/
@[expose]
def withOneProd {S : Type*} [Semigroup S] (l : List S) : WithOne S :=
  (l.map WithOne.coe).prod

lemma withOneProd_def {S : Type*} [Semigroup S] (l : List S) :
    withOneProd l = (l.map WithOne.coe).prod :=
  rfl

@[simp, grind =]
theorem withOneProd_nil {S : Type*} [Semigroup S] :
    withOneProd ([] : List S) = 1 :=
  rfl

@[simp, grind =]
theorem withOneProd_cons {S : Type*} [Semigroup S] (a : S) (l : List S) :
    withOneProd (a :: l) = (a : WithOne S) * withOneProd l := by
  simp [withOneProd]

/-- Evaluating `withOneProd` on a singleton list `[a]` yields `(a : WithOne S)`. -/
theorem withOneProd_singleton {S : Type*} [Semigroup S] (a : S) :
    withOneProd [a] = (a : WithOne S) := by
  simp

@[simp, grind =]
theorem withOneProd_append {S : Type*} [Semigroup S] (l₁ l₂ : List S) :
    withOneProd (l₁ ++ l₂) = withOneProd l₁ * withOneProd l₂ := by
  simp [withOneProd]

@[simp, grind =]
theorem withOneProd_eq_one_iff {S : Type*} [Semigroup S] {l : List S} :
    withOneProd l = 1 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a ls => simp [coe_mul_ne_one]

/-- The product `withOneProd l` in `WithOne S` is distinct from `1` if and only if `l` is
non-empty. -/
theorem withOneProd_ne_one_iff {S : Type*} [Semigroup S] {l : List S} :
    withOneProd l ≠ 1 ↔ l ≠ [] :=
  withOneProd_eq_one_iff.not

/-- Over a monoid `M`, `withOneProd l` on any non-empty list `l` agrees with the monoid product
`l.prod` coerced into `WithOne M`. -/
theorem withOneProd_eq_coe_prod_of_ne_nil {M : Type*} [Monoid M] {l : List M} (hl : l ≠ []) :
    withOneProd l = ((l.prod : M) : WithOne M) :=
  List.prod_hom_nonempty WithOne.coeMulHom hl

/-- Over a monoid `M`, flanking a coerced element `(m : WithOne M)` by `withOneProd l₁` and
`withOneProd l₂` always evaluates to `((l₁.prod * m * l₂.prod : M) : WithOne M)`, whether or not
`l₁` or `l₂` is empty. -/
theorem withOneProd_mul_coe_mul_withOneProd {M : Type*} [Monoid M]
    (l₁ : List M) (m : M) (l₂ : List M) :
    withOneProd l₁ * (m : WithOne M) * withOneProd l₂ =
      ((l₁.prod * m * l₂.prod : M) : WithOne M) := by
  rcases eq_or_ne l₁ [] with rfl | hl₁ <;> rcases eq_or_ne l₂ [] with rfl | hl₂
  · simp
  · simp [withOneProd_eq_coe_prod_of_ne_nil hl₂]
  · simp [withOneProd_eq_coe_prod_of_ne_nil hl₁]
  · simp [withOneProd_eq_coe_prod_of_ne_nil hl₁, withOneProd_eq_coe_prod_of_ne_nil hl₂]

end WithOneProd

/-! ### One-variable simple and orientable equations and `orientable S` -/

/-- A one-variable simple equation $a = b t c$ over a type `S`, consisting of a non-empty left-hand
side `lhs : S` and potentially empty coefficients `leftCoeff, rightCoeff : WithOne S` not both
equal to `1`. -/
@[ext]
structure SimpleEquation (S : Type*) where
  /-- The non-empty left-hand side $a \in S$ of the equation $a = b t c$. -/
  lhs : S
  /-- The potentially empty left coefficient $b \in S^1$ of the variable $t$. -/
  leftCoeff : WithOne S
  /-- The potentially empty right coefficient $c \in S^1$ of the variable $t$. -/
  rightCoeff : WithOne S
  /-- At least one of the coefficients $b$ and $c$ is non-empty. -/
  coeff_ne_one : leftCoeff ≠ 1 ∨ rightCoeff ≠ 1

section OneVar

variable {S : Type*} [Semigroup S]

/-- An element `w : S` satisfies a one-variable simple equation $a = b t c$ if $a = b w c$ holds
upon substitution (evaluated in `WithOne S` to account for an empty coefficient $b$ or $c$). -/
@[expose]
def SimpleEquation.IsSatisfiedBy (eq : SimpleEquation S) (w : S) : Prop :=
  (eq.lhs : WithOne S) = eq.leftCoeff * (w : WithOne S) * eq.rightCoeff

lemma SimpleEquation.isSatisfiedBy_def (eq : SimpleEquation S) (w : S) :
    eq.IsSatisfiedBy w =
      ((eq.lhs : WithOne S) = eq.leftCoeff * (w : WithOne S) * eq.rightCoeff) :=
  rfl

@[simp, grind =]
theorem SimpleEquation.isSatisfiedBy_iff (eq : SimpleEquation S) (w : S) :
    eq.IsSatisfiedBy w ↔
      (eq.lhs : WithOne S) = eq.leftCoeff * (w : WithOne S) * eq.rightCoeff :=
  Iff.rfl

/-- When both coefficients $b, c \in S$ are non-empty, `w` satisfies $a = b t c$ if and only if
`a = b * w * c` in `S`. -/
theorem SimpleEquation.isSatisfiedBy_coe_coe_iff (a b c w : S) :
    (SimpleEquation.mk a (b : WithOne S) (c : WithOne S)
      (by exact Or.inl WithOne.coe_ne_one)).IsSatisfiedBy w ↔ a = b * w * c := by
  simp [← WithOne.coe_mul]

/-- When $b$ is empty (`1`) and $c \in S$ is non-empty, `w` satisfies $a = t c$ if and only if
`a = w * c` in `S`. -/
theorem SimpleEquation.isSatisfiedBy_one_coe_iff (a c w : S) :
    (SimpleEquation.mk a 1 (c : WithOne S)
      (by exact Or.inr WithOne.coe_ne_one)).IsSatisfiedBy w ↔ a = w * c := by
  simp [← WithOne.coe_mul]

/-- When $b \in S$ is non-empty and $c$ is empty (`1`), `w` satisfies $a = b t$ if and only if
`a = b * w` in `S`. -/
theorem SimpleEquation.isSatisfiedBy_coe_one_iff (a b w : S) :
    (SimpleEquation.mk a (b : WithOne S) 1
      (by exact Or.inl WithOne.coe_ne_one)).IsSatisfiedBy w ↔ a = b * w := by
  simp [← WithOne.coe_mul]

/-- A one-variable simple equation $a = b t c$ over `S` is orientable if there exist elements
$x_1, \dots, x_n \in S$ and factorizations $a = \prod_{i=1}^{n_1} a_i$,
$b = \prod_{j=1}^{n_2} b_j$, $c = \prod_{k=1}^{n_3} c_k$ with $n_1 + n_2 + n_3 = 2n$ and
$n_1 = n_2 + n_3$ such that each $x_\nu$ occurs once among $a_1, \dots, a_{n_1}$ and once among
$b_1, \dots, b_{n_2}, c_1, \dots, c_{n_3}$ via bijections `σ` and `τ`. -/
@[expose]
def SimpleEquation.IsOrientable (eq : SimpleEquation S) : Prop :=
  ∃ (n n₁ n₂ n₃ : ℕ) (x : Fin n → S)
    (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S) (cFactor : Fin n₃ → S)
    (σ : Fin n ≃ Fin n₁) (τ : Fin n ≃ Fin n₂ ⊕ Fin n₃),
    n₁ + n₂ + n₃ = 2 * n ∧
    n₁ = n₂ + n₃ ∧
    (eq.lhs : WithOne S) = withOneProd (List.ofFn aFactor) ∧
    eq.leftCoeff = withOneProd (List.ofFn bFactor) ∧
    eq.rightCoeff = withOneProd (List.ofFn cFactor) ∧
    (∀ ν : Fin n, aFactor (σ ν) = x ν) ∧
    (∀ ν : Fin n, Sum.elim bFactor cFactor (τ ν) = x ν)

lemma SimpleEquation.isOrientable_def (eq : SimpleEquation S) :
    eq.IsOrientable =
      ∃ (n n₁ n₂ n₃ : ℕ) (x : Fin n → S)
        (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S) (cFactor : Fin n₃ → S)
        (σ : Fin n ≃ Fin n₁) (τ : Fin n ≃ Fin n₂ ⊕ Fin n₃),
        n₁ + n₂ + n₃ = 2 * n ∧
        n₁ = n₂ + n₃ ∧
        (eq.lhs : WithOne S) = withOneProd (List.ofFn aFactor) ∧
        eq.leftCoeff = withOneProd (List.ofFn bFactor) ∧
        eq.rightCoeff = withOneProd (List.ofFn cFactor) ∧
        (∀ ν : Fin n, aFactor (σ ν) = x ν) ∧
        (∀ ν : Fin n, Sum.elim bFactor cFactor (τ ν) = x ν) :=
  rfl

/-- A one-variable simple equation `eq` over `S` is orientable if and only if its left-hand side
and coefficients admit factor lists `la`, `lb`, `lc` in `S` such that `la` is a permutation of
`lb ++ lc`. -/
theorem SimpleEquation.isOrientable_iff_exists_list_perm (eq : SimpleEquation S) :
    eq.IsOrientable ↔
      ∃ (la lb lc : List S),
        la.Perm (lb ++ lc) ∧
        (eq.lhs : WithOne S) = withOneProd la ∧
        eq.leftCoeff = withOneProd lb ∧
        eq.rightCoeff = withOneProd lc := by
  constructor
  · rintro ⟨n, n₁, n₂, n₃, x, aF, bF, cF, σ, τ, h2n, hn1, ha, hb, hc, hσ, hτ⟩
    refine ⟨List.ofFn aF, List.ofFn bF, List.ofFn cF, ?_, ha, hb, hc⟩
    rw [← List.ofFn_fin_append, ofFn_perm_ofFn_iff]
    refine ⟨n, x, σ, τ.trans finSumFinEquiv, by omega, by omega, hσ, fun ν ↦ ?_⟩
    simpa [fin_append_finSumFinEquiv] using hτ ν
  · rintro ⟨la, lb, lc, hperm, ha, hb, hc⟩
    have hperm' : (List.ofFn la.get).Perm (List.ofFn (Fin.append lb.get lc.get)) := by
      simpa [List.ofFn_fin_append] using hperm
    rcases (ofFn_perm_ofFn_iff la.get (Fin.append lb.get lc.get)).mp hperm' with
      ⟨n, x, σ₁, σ₂, hm₁, hm₂, h₁, h₂⟩
    refine ⟨n, la.length, lb.length, lc.length, x, la.get, lb.get, lc.get,
      σ₁, σ₂.trans finSumFinEquiv.symm, by omega, by omega,
      by simpa using ha, by simpa using hb, by simpa using hc, h₁, fun ν ↦ ?_⟩
    have hν := h₂ ν
    simpa [← fin_append_finSumFinEquiv] using hν

/-- Any orientable one-variable simple equation admits a witness factorization of positive length
`1 ≤ n`, because the left-hand side `eq.lhs` lies in `S` and therefore cannot be represented by
an empty product in `WithOne S`. -/
theorem SimpleEquation.IsOrientable.length_pos
    {eq : SimpleEquation S} (h : eq.IsOrientable) :
    ∃ (n n₁ n₂ n₃ : ℕ) (x : Fin n → S)
      (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S) (cFactor : Fin n₃ → S)
      (σ : Fin n ≃ Fin n₁) (τ : Fin n ≃ Fin n₂ ⊕ Fin n₃),
      1 ≤ n ∧ n₁ + n₂ + n₃ = 2 * n ∧ n₁ = n₂ + n₃ ∧
      (eq.lhs : WithOne S) = withOneProd (List.ofFn aFactor) ∧
      eq.leftCoeff = withOneProd (List.ofFn bFactor) ∧
      eq.rightCoeff = withOneProd (List.ofFn cFactor) ∧
      (∀ ν : Fin n, aFactor (σ ν) = x ν) ∧
      (∀ ν : Fin n, Sum.elim bFactor cFactor (τ ν) = x ν) := by
  rcases h with ⟨n, n₁, n₂, n₃, x, aF, bF, cF, σ, τ, h2n, hn1, ha, hb, hc, hσ, hτ⟩
  have hn_pos : 1 ≤ n := by
    by_contra! hn0
    have hn1_zero : n₁ = 0 := by omega
    subst hn1_zero
    simp only [List.ofFn_zero, withOneProd_nil] at ha
    exact WithOne.coe_ne_one ha
  exact ⟨n, n₁, n₂, n₃, x, aF, bF, cF, σ, τ, hn_pos, h2n, hn1, ha, hb, hc, hσ, hτ⟩

/-- An element `w : S` is an orientable element of `S` if it satisfies some one-variable orientable
equation over `S`. -/
@[expose]
def IsOrientableElement (w : S) : Prop :=
  ∃ eq : SimpleEquation S, eq.IsOrientable ∧ eq.IsSatisfiedBy w

lemma isOrientableElement_def (w : S) :
    IsOrientableElement w = ∃ eq : SimpleEquation S, eq.IsOrientable ∧ eq.IsSatisfiedBy w :=
  rfl

end OneVar

/-- The set $\mathrm{Orientable}(S)$ of orientable elements of a semigroup `S`. -/
@[expose]
def orientable (S : Type*) [Semigroup S] : Set S :=
  {w : S | IsOrientableElement w}

lemma orientable_def (S : Type*) [Semigroup S] :
    orientable S = {w : S | IsOrientableElement w} :=
  rfl

section OrientableSet

variable {S : Type*} [Semigroup S]

@[simp, grind =]
theorem mem_orientable_iff {w : S} : w ∈ orientable S ↔ IsOrientableElement w :=
  Iff.rfl

/-- An element `w : S` belongs to `orientable S` if and only if there exist lists `la, lb, lc` of
elements of `S` with `la` non-empty, `la` a permutation of `lb ++ lc`, and
`withOneProd la = withOneProd lb * (w : WithOne S) * withOneProd lc`. -/
theorem mem_orientable_iff_exists_list_perm {w : S} :
    w ∈ orientable S ↔
      ∃ (la lb lc : List S),
        la ≠ [] ∧
        la.Perm (lb ++ lc) ∧
        withOneProd la = withOneProd lb * (w : WithOne S) * withOneProd lc := by
  rw [mem_orientable_iff, isOrientableElement_def]
  constructor
  · rintro ⟨eq, hor, hsat⟩
    rcases eq.isOrientable_iff_exists_list_perm.mp hor with ⟨la, lb, lc, hperm, ha, hb, hc⟩
    have hla : la ≠ [] := by
      rw [← withOneProd_ne_one_iff, ← ha]
      exact WithOne.coe_ne_one
    rw [SimpleEquation.isSatisfiedBy_iff, ha, hb, hc] at hsat
    exact ⟨la, lb, lc, hla, hperm, hsat⟩
  · rintro ⟨la, lb, lc, hla, hperm, heq⟩
    have hla1 : withOneProd la ≠ 1 := withOneProd_ne_one_iff.mpr hla
    have hbc_ne : lb ≠ [] ∨ lc ≠ [] := by
      by_contra! h
      exact hla (List.length_eq_zero_iff.mp (by simpa [h.1, h.2] using hperm.length_eq))
    have hcoeff : withOneProd lb ≠ 1 ∨ withOneProd lc ≠ 1 :=
      hbc_ne.imp withOneProd_ne_one_iff.mpr withOneProd_ne_one_iff.mpr
    let eq : SimpleEquation S :=
      { lhs := WithOne.unone hla1
        leftCoeff := withOneProd lb
        rightCoeff := withOneProd lc
        coeff_ne_one := by exact hcoeff }
    have hlhs : (eq.lhs : WithOne S) = withOneProd la := WithOne.coe_unone hla1
    refine ⟨eq, eq.isOrientable_iff_exists_list_perm.mpr ⟨la, lb, lc, hperm, hlhs, rfl, rfl⟩, ?_⟩
    rw [SimpleEquation.isSatisfiedBy_iff, hlhs]
    exact heq

/-- The subset `orientable S` of a semigroup `S` is closed under multiplication. -/
theorem orientable_mul_mem {u v : S} (hu : u ∈ orientable S) (hv : v ∈ orientable S) :
    u * v ∈ orientable S := by
  rcases mem_orientable_iff_exists_list_perm.mp hu with ⟨la, lb, lc, _, hperm₁, heq₁⟩
  rcases mem_orientable_iff_exists_list_perm.mp hv with ⟨la', lb', lc', _, hperm₂, heq₂⟩
  rw [mem_orientable_iff_exists_list_perm]
  refine ⟨la ++ [u, v] ++ la', lb ++ [u] ++ lc, lb' ++ [v] ++ lc', by simp, ?_, ?_⟩
  · refine perm_of_forall_count_eq fun z ↦ ?_
    have h₁ := hperm₁.count_eq z
    have h₂ := hperm₂.count_eq z
    simp only [List.count_append, List.count_cons, List.count_nil] at h₁ h₂ ⊢
    omega
  · have hLB : withOneProd (lb ++ [u] ++ lc) = withOneProd la := by
      simpa [mul_assoc] using heq₁.symm
    have hLC : withOneProd (lb' ++ [v] ++ lc') = withOneProd la' := by
      simpa [mul_assoc] using heq₂.symm
    rw [hLB, hLC]
    simp [mul_assoc]

end OrientableSet

/-- Over a monoid `M`, an element `w : M` belongs to `orientable M` if and only if there exist lists
`la, lb, lc` in `M` with `la` non-empty, `la` a permutation of `lb ++ lc`, and
`la.prod = lb.prod * w * lc.prod` in `M`. -/
theorem mem_orientable_monoid_iff_exists_list_perm {M : Type*} [Monoid M] {w : M} :
    w ∈ orientable M ↔
      ∃ (la lb lc : List M),
        la ≠ [] ∧ la.Perm (lb ++ lc) ∧ la.prod = lb.prod * w * lc.prod := by
  rw [mem_orientable_iff_exists_list_perm]
  refine exists_congr fun la ↦ exists_congr fun lb ↦ exists_congr fun lc ↦
    and_congr_right fun hla ↦ and_congr_right fun _ ↦ ?_
  rw [withOneProd_eq_coe_prod_of_ne_nil hla, withOneProd_mul_coe_mul_withOneProd, WithOne.coe_inj]

/-- The orientable elements of a semigroup `S`, bundled as a `Subsemigroup S`. -/
@[expose]
def orientableSubsemigroup (S : Type*) [Semigroup S] : Subsemigroup S where
  carrier := orientable S
  mul_mem' := by exact fun hu hv ↦ orientable_mul_mem hu hv

@[simp, grind =]
theorem orientableSubsemigroup_carrier (S : Type*) [Semigroup S] :
    (orientableSubsemigroup S : Set S) = orientable S :=
  rfl

@[simp, grind =]
theorem mem_orientableSubsemigroup {S : Type*} [Semigroup S] {w : S} :
    w ∈ orientableSubsemigroup S ↔ w ∈ orientable S :=
  Iff.rfl

/-- Every idempotent element `e` (`e * e = e`) of a semigroup `S` is orientable, witnessed by the
one-variable orientable equation `e = e * t`. -/
theorem idempotent_mem_orientable {S : Type*} [Semigroup S] {e : S} (he : e * e = e) :
    e ∈ orientable S := by
  refine mem_orientable_iff_exists_list_perm.mpr ⟨[e], [e], [], by simp, List.Perm.refl [e], ?_⟩
  simp [← WithOne.coe_mul, he]

/-- Over the symmetric group `Equiv.Perm (Fin 3)`, there exist both an orientable one-variable
simple equation and a non-orientable one-variable simple equation. -/
theorem exists_simpleEquation_orientable_and_not_orientable :
    ∃ eq₁ eq₂ : SimpleEquation (Equiv.Perm (Fin 3)), eq₁.IsOrientable ∧ ¬ eq₂.IsOrientable := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨⟨a * b, 1, ((b * a : Equiv.Perm (Fin 3)) : WithOne (Equiv.Perm (Fin 3))),
      Or.inr WithOne.coe_ne_one⟩,
    ⟨a, ((1 : Equiv.Perm (Fin 3)) : WithOne (Equiv.Perm (Fin 3))), 1,
      Or.inl WithOne.coe_ne_one⟩, ?_, ?_⟩
  · refine (SimpleEquation.isOrientable_iff_exists_list_perm _).mpr
      ⟨[a, b], [], [b, a], List.Perm.swap b a [], ?_, rfl, ?_⟩
    · simp [withOneProd_cons, ← WithOne.coe_mul]
    · simp [withOneProd_cons, ← WithOne.coe_mul]
  · intro hor
    rcases (SimpleEquation.isOrientable_iff_exists_list_perm _).mp hor with
      ⟨la, lb, lc, hperm, ha, hb, hc⟩
    have hlc : lc = [] := withOneProd_eq_one_iff.mp hc.symm
    subst hlc
    rw [List.append_nil] at hperm
    have hla : la ≠ [] := by
      rw [← withOneProd_ne_one_iff, ← ha]
      exact WithOne.coe_ne_one
    have hlb : lb ≠ [] := by
      rw [← withOneProd_ne_one_iff, ← hb]
      exact WithOne.coe_ne_one
    have ha_prod : a = la.prod := by
      apply WithOne.coe_inj.mp
      rw [← withOneProd_eq_coe_prod_of_ne_nil hla]
      exact ha
    have hb_prod : (1 : Equiv.Perm (Fin 3)) = lb.prod := by
      apply WithOne.coe_inj.mp
      rw [← withOneProd_eq_coe_prod_of_ne_nil hlb]
      exact hb
    have hsign_eq : Equiv.Perm.sign la.prod = Equiv.Perm.sign lb.prod := by
      rw [map_list_prod, map_list_prod]
      exact (hperm.map Equiv.Perm.sign).prod_eq
    rw [← ha_prod, ← hb_prod, map_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
      at hsign_eq
    exact absurd hsign_eq (by decide)

end Semigroup
