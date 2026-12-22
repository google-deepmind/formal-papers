/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Semigroup.OrientableEquations
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Congruence.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Two-Variable Orientable Equations and the Orientable Congruence

For an arbitrary semigroup `S`, this module formalizes two-variable simple and orientable
equations $a t_1 b = c t_2 d$ over `S` and the induced congruence `Semigroup.orientableCon`
($\sigma_{\mathrm{orient}}$), following A. H. Clifford, P. A. Cummings, and J. Teymouri,
"Two cancellative commutative congruences and group diagrams", Semigroup Forum 50 (1995),
243–246.

We prove that `(Semigroup.orientableCon S).Quotient` is a commutative, cancellative semigroup.
When `Semigroup.orientable S` is non-empty, it forms a single congruence class serving as the
unique two-sided identity (`Semigroup.existsUnique_identity_of_orientable_nonempty`,
`Semigroup.orientableQuotientCommMonoid`). Over a monoid `M`, `Semigroup.orientable M` consists
precisely of the elements orientably equivalent to `1`. Finally, `Multiplicative ℕ+` witnesses
that `Semigroup.orientable S` can be empty, whereas non-bijective self-maps on `Fin 3` witness a
non-monoid semigroup with non-empty orientable subset.

## Main declarations

* `Semigroup.TwoVarSimpleEquation`, `Semigroup.TwoVarSimpleEquation.IsSatisfiedBy`,
  `Semigroup.TwoVarSimpleEquation.IsOrientable`: two-variable simple and orientable equations.
* `Semigroup.OrientablyEquivalent`, `Semigroup.orientableCon`: the orientable congruence
  $\sigma_{\mathrm{orient}}$ and its commutative, cancellative quotient semigroup.
* `Semigroup.existsUnique_identity_of_orientable_nonempty`,
  `Semigroup.orientableQuotientCommMonoid`: uniqueness of the quotient identity class and
  left/right unitarity (`Semigroup.mem_orientable_of_mul_left_mem`,
  `Semigroup.mem_orientable_of_mul_right_mem`).
* `Semigroup.mem_orientable_of_isId`, `Semigroup.one_mem_orientable`,
  `Semigroup.mem_orientable_monoid_iff_orientablyEquivalent_one`: identity and monoid
  characterizations of `Semigroup.orientable`.
* `Semigroup.orientable_multiplicative_pnat_eq_empty`,
  `Semigroup.exists_nonMonoid_semigroup_orientable_nonempty`: examples with empty orientable
  subset and with non-empty orientable subset in a non-monoid semigroup.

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
  cases s <;> simp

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
      refine Fin.cases (by simp) (fun j ↦ by simpa using he j) i
    | swap x y l =>
      refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)), fun i ↦ ?_⟩
      refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun k ↦ ?_) j) i
      have hk0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
      have hk1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := fun h ↦
        Fin.succ_ne_zero k (Fin.succ_inj.mp (h.trans Fin.succ_zero_eq_one.symm))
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
      exact congrArg List.ofFn (funext fun i ↦ (he ((finCongr hlen).symm i)).symm)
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
    rwa [List.get_ofFn, List.get_ofFn] at hν
  · rintro ⟨n, x, σ₁, σ₂, rfl, rfl, h₁, h₂⟩
    have hp₁ : (List.ofFn x).Perm (List.ofFn f) := (funext h₁) ▸ Equiv.Perm.ofFn_comp_perm σ₁ f
    have hp₂ : (List.ofFn x).Perm (List.ofFn g) := (funext h₂) ▸ Equiv.Perm.ofFn_comp_perm σ₂ g
    exact hp₁.symm.trans hp₂

private lemma perm_of_forall_count_eq {α : Type*} {l₁ l₂ : List α}
    (h : ∀ [DecidableEq α] (z : α), l₁.count z = l₂.count z) : l₁.Perm l₂ := by
  classical
  exact List.perm_iff_count.mpr h

/-! ### Two-variable simple and orientable equations -/

/-- A two-variable simple equation $a t_1 b = c t_2 d$ over a type `S`, whose four coefficients
$a, b, c, d \in S^1$ (`WithOne S`) may some or all be empty (`1`). -/
@[ext]
structure TwoVarSimpleEquation (S : Type*) where
  /-- The potentially empty left coefficient $a \in S^1$ of $t_1$. -/
  lhsLeft : WithOne S
  /-- The potentially empty right coefficient $b \in S^1$ of $t_1$. -/
  lhsRight : WithOne S
  /-- The potentially empty left coefficient $c \in S^1$ of $t_2$. -/
  rhsLeft : WithOne S
  /-- The potentially empty right coefficient $d \in S^1$ of $t_2$. -/
  rhsRight : WithOne S

section TwoVar

variable {S : Type*} [Semigroup S]

/-- An ordered pair `(u, v) : S × S` satisfies a two-variable simple equation $a t_1 b = c t_2 d$
if $a u b = c v d$ holds upon substitution in `WithOne S`. -/
@[expose]
def TwoVarSimpleEquation.IsSatisfiedBy (eq : TwoVarSimpleEquation S) (p : S × S) : Prop :=
  eq.lhsLeft * (p.1 : WithOne S) * eq.lhsRight = eq.rhsLeft * (p.2 : WithOne S) * eq.rhsRight

lemma TwoVarSimpleEquation.isSatisfiedBy_def (eq : TwoVarSimpleEquation S) (p : S × S) :
    eq.IsSatisfiedBy p =
      (eq.lhsLeft * (p.1 : WithOne S) * eq.lhsRight =
        eq.rhsLeft * (p.2 : WithOne S) * eq.rhsRight) := rfl

@[simp, grind =]
theorem TwoVarSimpleEquation.isSatisfiedBy_iff (eq : TwoVarSimpleEquation S) (p : S × S) :
    eq.IsSatisfiedBy p ↔
      eq.lhsLeft * (p.1 : WithOne S) * eq.lhsRight =
        eq.rhsLeft * (p.2 : WithOne S) * eq.rhsRight := Iff.rfl

/-- When all four coefficients $a, b, c, d \in S$ are non-empty, `(u, v)` satisfies
$a t_1 b = c t_2 d$ if and only if `a * u * b = c * v * d` in `S`. -/
theorem TwoVarSimpleEquation.isSatisfiedBy_coe_iff (a b c d u v : S) :
    (TwoVarSimpleEquation.mk (a : WithOne S) (b : WithOne S) (c : WithOne S)
      (d : WithOne S)).IsSatisfiedBy (u, v) ↔ a * u * b = c * v * d := by
  simp [← WithOne.coe_mul]

/-- A two-variable simple equation $a t_1 b = c t_2 d$ over `S` is orientable if its four
coefficients factor into elements $x_1, \dots, x_n \in S$ appearing once on each side via
bijections `σ` and `τ`. -/
@[expose]
def TwoVarSimpleEquation.IsOrientable (eq : TwoVarSimpleEquation S) : Prop :=
  ∃ (n n₁ n₂ n₃ n₄ : ℕ) (x : Fin n → S)
    (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S)
    (cFactor : Fin n₃ → S) (dFactor : Fin n₄ → S)
    (σ : Fin n ≃ Fin n₁ ⊕ Fin n₂) (τ : Fin n ≃ Fin n₃ ⊕ Fin n₄),
    n₁ + n₂ + n₃ + n₄ = 2 * n ∧ n₁ + n₂ = n₃ + n₄ ∧
    eq.lhsLeft = withOneProd (List.ofFn aFactor) ∧
    eq.lhsRight = withOneProd (List.ofFn bFactor) ∧
    eq.rhsLeft = withOneProd (List.ofFn cFactor) ∧
    eq.rhsRight = withOneProd (List.ofFn dFactor) ∧
    (∀ ν : Fin n, Sum.elim aFactor bFactor (σ ν) = x ν) ∧
    (∀ ν : Fin n, Sum.elim cFactor dFactor (τ ν) = x ν)

lemma TwoVarSimpleEquation.isOrientable_def (eq : TwoVarSimpleEquation S) :
    eq.IsOrientable =
      ∃ (n n₁ n₂ n₃ n₄ : ℕ) (x : Fin n → S)
        (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S)
        (cFactor : Fin n₃ → S) (dFactor : Fin n₄ → S)
        (σ : Fin n ≃ Fin n₁ ⊕ Fin n₂) (τ : Fin n ≃ Fin n₃ ⊕ Fin n₄),
        n₁ + n₂ + n₃ + n₄ = 2 * n ∧ n₁ + n₂ = n₃ + n₄ ∧
        eq.lhsLeft = withOneProd (List.ofFn aFactor) ∧
        eq.lhsRight = withOneProd (List.ofFn bFactor) ∧
        eq.rhsLeft = withOneProd (List.ofFn cFactor) ∧
        eq.rhsRight = withOneProd (List.ofFn dFactor) ∧
        (∀ ν : Fin n, Sum.elim aFactor bFactor (σ ν) = x ν) ∧
        (∀ ν : Fin n, Sum.elim cFactor dFactor (τ ν) = x ν) := rfl

/-- A two-variable simple equation `eq` over `S` is orientable if and only if its four coefficients
admit factor lists `la, lb, lc, ld` in `S` such that `la ++ lb` is a permutation of `lc ++ ld`. -/
theorem TwoVarSimpleEquation.isOrientable_iff_exists_list_perm (eq : TwoVarSimpleEquation S) :
    eq.IsOrientable ↔
      ∃ (la lb lc ld : List S),
        (la ++ lb).Perm (lc ++ ld) ∧
        eq.lhsLeft = withOneProd la ∧ eq.lhsRight = withOneProd lb ∧
        eq.rhsLeft = withOneProd lc ∧ eq.rhsRight = withOneProd ld := by
  constructor
  · rintro ⟨n, n₁, n₂, n₃, n₄, x, aF, bF, cF, dF, σ, τ, h2n, hsum, ha, hb, hc, hd, hσ, hτ⟩
    refine ⟨List.ofFn aF, List.ofFn bF, List.ofFn cF, List.ofFn dF, ?_, ha, hb, hc, hd⟩
    rw [← List.ofFn_fin_append, ← List.ofFn_fin_append, ofFn_perm_ofFn_iff]
    exact ⟨n, x, σ.trans finSumFinEquiv, τ.trans finSumFinEquiv, by omega, by omega,
      fun ν ↦ by simpa [fin_append_finSumFinEquiv] using hσ ν,
      fun ν ↦ by simpa [fin_append_finSumFinEquiv] using hτ ν⟩
  · rintro ⟨la, lb, lc, ld, hperm, ha, hb, hc, hd⟩
    have hperm' : (List.ofFn (Fin.append la.get lb.get)).Perm
        (List.ofFn (Fin.append lc.get ld.get)) := by simpa [List.ofFn_fin_append] using hperm
    rcases (ofFn_perm_ofFn_iff (Fin.append la.get lb.get)
        (Fin.append lc.get ld.get)).mp hperm' with ⟨n, x, σ₁, σ₂, hm₁, hm₂, h₁, h₂⟩
    refine ⟨n, la.length, lb.length, lc.length, ld.length, x, la.get, lb.get, lc.get, ld.get,
      σ₁.trans finSumFinEquiv.symm, σ₂.trans finSumFinEquiv.symm, by omega, by omega,
      by simpa using ha, by simpa using hb, by simpa using hc, by simpa using hd,
      fun ν ↦ by simpa [← fin_append_finSumFinEquiv] using h₁ ν,
      fun ν ↦ by simpa [← fin_append_finSumFinEquiv] using h₂ ν⟩

/-- Two elements `u, v : S` are orientably equivalent ($u \, \sigma_{\mathrm{orient}} \, v$) if the
pair `(u, v)` satisfies some two-variable orientable equation over `S`. -/
@[expose]
def OrientablyEquivalent (u v : S) : Prop :=
  ∃ eq : TwoVarSimpleEquation S, eq.IsOrientable ∧ eq.IsSatisfiedBy (u, v)

lemma orientablyEquivalent_def (u v : S) :
    OrientablyEquivalent u v =
      ∃ eq : TwoVarSimpleEquation S, eq.IsOrientable ∧ eq.IsSatisfiedBy (u, v) := rfl

/-- Elements `u, v : S` are orientably equivalent if and only if there exist factor lists
`la, lb, lc, ld` in `S` with `(la ++ lb).Perm (lc ++ ld)` and
`withOneProd la * (u : WithOne S) * withOneProd lb =
  withOneProd lc * (v : WithOne S) * withOneProd ld`. -/
theorem orientablyEquivalent_iff_exists_list_perm {u v : S} :
    OrientablyEquivalent u v ↔
      ∃ (la lb lc ld : List S),
        (la ++ lb).Perm (lc ++ ld) ∧
        withOneProd la * (u : WithOne S) * withOneProd lb =
          withOneProd lc * (v : WithOne S) * withOneProd ld := by
  rw [orientablyEquivalent_def]
  constructor
  · rintro ⟨eq, hor, hsat⟩
    rcases eq.isOrientable_iff_exists_list_perm.mp hor with ⟨la, lb, lc, ld, hperm, ha, hb, hc, hd⟩
    rw [TwoVarSimpleEquation.isSatisfiedBy_iff, ha, hb, hc, hd] at hsat
    exact ⟨la, lb, lc, ld, hperm, hsat⟩
  · rintro ⟨la, lb, lc, ld, hperm, heq⟩
    let eq : TwoVarSimpleEquation S :=
      ⟨withOneProd la, withOneProd lb, withOneProd lc, withOneProd ld⟩
    exact ⟨eq, eq.isOrientable_iff_exists_list_perm.mpr ⟨la, lb, lc, ld, hperm, rfl, rfl, rfl, rfl⟩,
      heq⟩

/-- Requiring at least one non-empty coefficient (`la ++ lb ≠ []`) yields the exact same
`OrientablyEquivalent` relation, since `u = v` satisfies $u t_1 = u t_2$. -/
theorem orientablyEquivalent_iff_exists_nonempty_list_perm {u v : S} :
    OrientablyEquivalent u v ↔
      ∃ (la lb lc ld : List S),
        la ++ lb ≠ [] ∧ (la ++ lb).Perm (lc ++ ld) ∧
        withOneProd la * (u : WithOne S) * withOneProd lb =
          withOneProd lc * (v : WithOne S) * withOneProd ld := by
  rw [orientablyEquivalent_iff_exists_list_perm]
  constructor
  · rintro ⟨la, lb, lc, ld, hperm, heq⟩
    by_cases hne : la ++ lb = []
    · have hcd : lc ++ ld = [] :=
        List.length_eq_zero_iff.mp (by simpa [hne] using hperm.symm.length_eq)
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hne
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hcd
      have huv : u = v := by simpa using heq
      subst huv
      exact ⟨[u], [], [u], [], by simp, List.Perm.refl _, rfl⟩
    · exact ⟨la, lb, lc, ld, hne, hperm, heq⟩
  · rintro ⟨la, lb, lc, ld, _, hperm, heq⟩
    exact ⟨la, lb, lc, ld, hperm, heq⟩

end TwoVar

/-- Over a monoid `M`, elements `u, v : M` are orientably equivalent if and only if there exist
lists `la, lb, lc, ld` in `M` with `(la ++ lb).Perm (lc ++ ld)` and
`la.prod * u * lb.prod = lc.prod * v * ld.prod` in `M`. -/
theorem orientablyEquivalent_monoid_iff_exists_list_perm {M : Type*} [Monoid M] {u v : M} :
    OrientablyEquivalent u v ↔
      ∃ (la lb lc ld : List M),
        (la ++ lb).Perm (lc ++ ld) ∧ la.prod * u * lb.prod = lc.prod * v * ld.prod := by
  rw [orientablyEquivalent_iff_exists_list_perm]
  refine exists_congr fun la ↦ exists_congr fun lb ↦ exists_congr fun lc ↦
    exists_congr fun ld ↦ and_congr_right fun _ ↦ ?_
  rw [withOneProd_mul_coe_mul_withOneProd, withOneProd_mul_coe_mul_withOneProd, WithOne.coe_inj]

/-! ### Congruence, commutativity, and cancellativity of `(orientableCon S).Quotient` -/

section OrientablyEquivalentRel

variable {S : Type*} [Semigroup S]

/-- Orientable equivalence is reflexive on any semigroup `S`. -/
theorem orientablyEquivalent_refl (u : S) : OrientablyEquivalent u u :=
  orientablyEquivalent_iff_exists_list_perm.mpr ⟨[], [], [], [], List.Perm.nil, rfl⟩

/-- Orientable equivalence is symmetric on any semigroup `S`. -/
theorem OrientablyEquivalent.symm {u v : S} (h : OrientablyEquivalent u v) :
    OrientablyEquivalent v u := by
  rcases orientablyEquivalent_iff_exists_list_perm.mp h with ⟨la, lb, lc, ld, hperm, heq⟩
  exact orientablyEquivalent_iff_exists_list_perm.mpr ⟨lc, ld, la, lb, hperm.symm, heq.symm⟩

/-- Orientable equivalence is transitive on any semigroup `S`. -/
theorem OrientablyEquivalent.trans {u v w : S}
    (huv : OrientablyEquivalent u v) (hvw : OrientablyEquivalent v w) :
    OrientablyEquivalent u w := by
  rcases orientablyEquivalent_iff_exists_list_perm.mp huv with ⟨la, lb, lc, ld, hperm₁, heq₁⟩
  rcases orientablyEquivalent_iff_exists_list_perm.mp hvw with ⟨la', lb', lc', ld', hperm₂, heq₂⟩
  rw [orientablyEquivalent_iff_exists_list_perm]
  refine ⟨[], la ++ [u] ++ lb ++ (la' ++ [v] ++ lb'),
    [u] ++ lc ++ [v] ++ ld ++ lc', ld', ?_, ?_⟩
  · refine perm_of_forall_count_eq fun z ↦ ?_
    have h₁ := hperm₁.count_eq z
    have h₂ := hperm₂.count_eq z
    simp only [List.count_append, List.count_cons, List.count_nil] at h₁ h₂ ⊢
    omega
  · have hLB : withOneProd (la ++ [u] ++ lb ++ (la' ++ [v] ++ lb')) =
        (withOneProd lc * (v : WithOne S) * withOneProd ld) *
          (withOneProd lc' * (w : WithOne S) * withOneProd ld') := by
      calc withOneProd (la ++ [u] ++ lb ++ (la' ++ [v] ++ lb'))
          = (withOneProd la * (u : WithOne S) * withOneProd lb) *
              (withOneProd la' * (v : WithOne S) * withOneProd lb') := by simp [mul_assoc]
        _ = (withOneProd lc * (v : WithOne S) * withOneProd ld) *
              (withOneProd lc' * (w : WithOne S) * withOneProd ld') := by rw [heq₁, heq₂]
    rw [hLB]
    simp [mul_assoc]

/-- Every product `x * y` in `S` is orientably equivalent to `y * x`, witnessed by
$(x y) x = x (y x)$. -/
theorem orientablyEquivalent_mul_comm (x y : S) : OrientablyEquivalent (x * y) (y * x) :=
  orientablyEquivalent_iff_exists_list_perm.mpr
    ⟨[], [x], [x], [], List.Perm.refl [x], by simp [mul_assoc]⟩

/-- Orientable equivalence is preserved under right multiplication in `S`. -/
theorem OrientablyEquivalent.mul_right {u v : S} (h : OrientablyEquivalent u v) (x : S) :
    OrientablyEquivalent (u * x) (v * x) := by
  rcases orientablyEquivalent_iff_exists_list_perm.mp h with ⟨la, lb, lc, ld, hperm, heq⟩
  rw [orientablyEquivalent_iff_exists_list_perm]
  refine ⟨[], (la ++ [u] ++ lb) ++ [v, x], [u, x] ++ lc ++ [v] ++ ld, [], ?_, ?_⟩
  · refine perm_of_forall_count_eq fun z ↦ ?_
    have hz := hperm.count_eq z
    simp only [List.count_append, List.count_cons, List.count_nil] at hz ⊢
    omega
  · have hLB : withOneProd ((la ++ [u] ++ lb) ++ [v, x]) =
        (withOneProd lc * (v : WithOne S) * withOneProd ld) *
          ((v : WithOne S) * (x : WithOne S)) := by
      calc withOneProd ((la ++ [u] ++ lb) ++ [v, x])
          = (withOneProd la * (u : WithOne S) * withOneProd lb) *
              ((v : WithOne S) * (x : WithOne S)) := by simp [mul_assoc]
        _ = (withOneProd lc * (v : WithOne S) * withOneProd ld) *
              ((v : WithOne S) * (x : WithOne S)) := by rw [heq]
    rw [hLB]
    simp [mul_assoc]

/-- Orientable equivalence is preserved under left multiplication in `S`. -/
theorem OrientablyEquivalent.mul_left {u v : S} (h : OrientablyEquivalent u v) (x : S) :
    OrientablyEquivalent (x * u) (x * v) :=
  (orientablyEquivalent_mul_comm x u).trans
    ((h.mul_right x).trans (orientablyEquivalent_mul_comm v x))

/-- Orientable equivalence is compatible with multiplication in both arguments. -/
theorem OrientablyEquivalent.mul {u₁ u₂ v₁ v₂ : S}
    (hu : OrientablyEquivalent u₁ u₂) (hv : OrientablyEquivalent v₁ v₂) :
    OrientablyEquivalent (u₁ * v₁) (u₂ * v₂) :=
  (hu.mul_right v₁).trans (hv.mul_left u₂)

/-- Left cancellation for orientable equivalence: if `x * u` is orientably equivalent to `x * v`,
then `u` is orientably equivalent to `v`. -/
theorem OrientablyEquivalent.cancel_left {x u v : S}
    (h : OrientablyEquivalent (x * u) (x * v)) : OrientablyEquivalent u v := by
  rcases orientablyEquivalent_iff_exists_list_perm.mp h with ⟨la, lb, lc, ld, hperm, heq⟩
  rw [orientablyEquivalent_iff_exists_list_perm]
  refine ⟨la ++ [x], lb, lc ++ [x], ld, ?_, ?_⟩
  · refine perm_of_forall_count_eq fun z ↦ ?_
    have hz := hperm.count_eq z
    simp only [List.count_append, List.count_cons, List.count_nil] at hz ⊢
    omega
  · simpa [mul_assoc] using heq

/-- Right cancellation for orientable equivalence: if `u * x` is orientably equivalent to `v * x`,
then `u` is orientably equivalent to `v`. -/
theorem OrientablyEquivalent.cancel_right {x u v : S}
    (h : OrientablyEquivalent (u * x) (v * x)) : OrientablyEquivalent u v :=
  OrientablyEquivalent.cancel_left
    ((orientablyEquivalent_mul_comm x u).trans (h.trans (orientablyEquivalent_mul_comm v x)))

end OrientablyEquivalentRel

/-- The orientable congruence $\sigma_{\mathrm{orient}}$ on a semigroup `S`. -/
@[expose]
def orientableCon (S : Type*) [Semigroup S] : Con S where
  r := OrientablyEquivalent
  iseqv := ⟨orientablyEquivalent_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' := fun h₁ h₂ ↦ h₁.mul h₂

section OrientableConQuotient

variable {S : Type*} [Semigroup S]

@[simp, grind =]
theorem orientableCon_rel {u v : S} :
    orientableCon S u v ↔ OrientablyEquivalent u v := Iff.rfl

/-- Two elements of `S` project to the same congruence class in `(orientableCon S).Quotient` if and
only if they are orientably equivalent. -/
theorem orientableCon_eq {u v : S} :
    ((u : (orientableCon S).Quotient) = (v : (orientableCon S).Quotient)) ↔
      OrientablyEquivalent u v := Con.eq (orientableCon S)

/-- The quotient semigroup `(orientableCon S).Quotient` ($S / \sigma_{\mathrm{orient}}$) is a
commutative semigroup. -/
instance instCommSemigroupOrientableConQuotient :
    CommSemigroup (orientableCon S).Quotient where
  __ := Con.semigroup (orientableCon S)
  mul_comm p q := by
    induction p using Con.induction_on with | H x =>
    induction q using Con.induction_on with | H y =>
    exact orientableCon_eq.mpr (orientablyEquivalent_mul_comm x y)

/-- The quotient semigroup `(orientableCon S).Quotient` ($S / \sigma_{\mathrm{orient}}$) is both
left- and right-cancellative. -/
instance instIsCancelMulOrientableConQuotient :
    IsCancelMul (orientableCon S).Quotient where
  mul_left_cancel a b c habc := by
    induction a using Con.induction_on with | H x =>
    induction b using Con.induction_on with | H u =>
    induction c using Con.induction_on with | H v =>
    exact orientableCon_eq.mpr (OrientablyEquivalent.cancel_left (orientableCon_eq.mp habc))
  mul_right_cancel a b c habc := by
    induction a using Con.induction_on with | H x =>
    induction b using Con.induction_on with | H u =>
    induction c using Con.induction_on with | H v =>
    exact orientableCon_eq.mpr (OrientablyEquivalent.cancel_right (orientableCon_eq.mp habc))

/-! ### Identity class in `(orientableCon S).Quotient`, unitarity, and monoids -/

/-- Multiplying on the left by any orientable element `w ∈ orientable S` yields an element
orientably equivalent to `x`. -/
theorem orientablyEquivalent_mul_right_self_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (x : S) : OrientablyEquivalent (w * x) x := by
  rcases mem_orientable_iff_exists_list_perm.mp hw with ⟨la, lb, lc, _, hperm, heq⟩
  rw [orientablyEquivalent_iff_exists_list_perm]
  refine ⟨[], lb ++ [w] ++ lc, [w], la, ?_, ?_⟩
  · refine perm_of_forall_count_eq fun z ↦ ?_
    have hz := hperm.count_eq z
    simp only [List.count_append, List.count_cons, List.count_nil] at hz ⊢
    omega
  · have hLB : withOneProd (lb ++ [w] ++ lc) = withOneProd la := by
      simpa [mul_assoc] using heq.symm
    rw [hLB]
    simp [mul_assoc]

/-- Multiplying on the right by any orientable element `w ∈ orientable S` yields an element
orientably equivalent to `x`. -/
theorem orientablyEquivalent_mul_left_self_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (x : S) : OrientablyEquivalent (x * w) x :=
  (orientablyEquivalent_mul_comm x w).trans
    (orientablyEquivalent_mul_right_self_of_mem_orientable hw x)

/-- The congruence class of any orientable element `w ∈ orientable S` acts as a left identity in
`(orientableCon S).Quotient`. -/
theorem orientableCon_quotient_mul_left_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (q : (orientableCon S).Quotient) :
    (w : (orientableCon S).Quotient) * q = q := by
  induction q using Con.induction_on with | H x =>
  exact orientableCon_eq.mpr (orientablyEquivalent_mul_right_self_of_mem_orientable hw x)

/-- The congruence class of any orientable element `w ∈ orientable S` acts as a right identity in
`(orientableCon S).Quotient`. -/
theorem orientableCon_quotient_mul_right_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (q : (orientableCon S).Quotient) :
    q * (w : (orientableCon S).Quotient) = q := by
  rw [mul_comm, orientableCon_quotient_mul_left_of_mem_orientable hw]

/-- Any two orientable elements of `S` are orientably equivalent to one another. -/
theorem orientablyEquivalent_of_mem_orientable
    {u v : S} (hu : u ∈ orientable S) (hv : v ∈ orientable S) : OrientablyEquivalent u v := by
  rw [← orientableCon_eq]
  exact (orientableCon_quotient_mul_right_of_mem_orientable hv _).symm.trans
    (orientableCon_quotient_mul_left_of_mem_orientable hu _)

/-- Membership in `orientable S` is saturated under `OrientablyEquivalent`: any element orientably
equivalent to an orientable element is itself orientable. -/
theorem mem_orientable_of_orientablyEquivalent
    {u w : S} (huw : OrientablyEquivalent u w) (hw : w ∈ orientable S) : u ∈ orientable S := by
  rcases mem_orientable_iff_exists_list_perm.mp hw with ⟨la, lb, lc, _, hperm₁, heq₁⟩
  rcases orientablyEquivalent_iff_exists_list_perm.mp huw with ⟨ld, le, lf, lg, hperm₂, heq₂⟩
  rw [mem_orientable_iff_exists_list_perm]
  refine ⟨(lf ++ [w] ++ lg) ++ la, ld, le ++ (lb ++ [w] ++ lc), by simp, ?_, ?_⟩
  · refine perm_of_forall_count_eq fun z ↦ ?_
    have h₁ := hperm₁.count_eq z
    have h₂ := hperm₂.count_eq z
    simp only [List.count_append, List.count_cons, List.count_nil] at h₁ h₂ ⊢
    omega
  · calc withOneProd ((lf ++ [w] ++ lg) ++ la)
        = (withOneProd lf * (w : WithOne S) * withOneProd lg) * withOneProd la := by
          simp [mul_assoc]
      _ = (withOneProd ld * (u : WithOne S) * withOneProd le) *
            (withOneProd lb * (w : WithOne S) * withOneProd lc) := by rw [← heq₂, heq₁]
      _ = withOneProd ld * (u : WithOne S) * withOneProd (le ++ (lb ++ [w] ++ lc)) := by
          simp [mul_assoc]

/-- For any `w ∈ orientable S`, the set `orientable S` coincides with the congruence class of `w`
in `(orientableCon S).Quotient`. -/
theorem orientable_eq_equivClass_of_mem {w : S} (hw : w ∈ orientable S) :
    orientable S =
      {u : S | (u : (orientableCon S).Quotient) = (w : (orientableCon S).Quotient)} := by
  ext u
  simp only [Set.mem_ofPred_eq, orientableCon_eq]
  exact ⟨fun hu ↦ orientablyEquivalent_of_mem_orientable hu hw,
    fun huw ↦ mem_orientable_of_orientablyEquivalent huw hw⟩

/-- When `orientable S` is non-empty, `(orientableCon S).Quotient` possesses a unique two-sided
multiplicative identity element `e`, whose underlying congruence class in `S` is `orientable S`. -/
theorem existsUnique_identity_of_orientable_nonempty (h : (orientable S).Nonempty) :
    ∃! e : (orientableCon S).Quotient,
      (∀ q : (orientableCon S).Quotient, e * q = q ∧ q * e = q) ∧
        {u : S | (u : (orientableCon S).Quotient) = e} = orientable S := by
  rcases h with ⟨w, hw⟩
  refine ⟨(w : (orientableCon S).Quotient),
    ⟨fun q ↦ ⟨orientableCon_quotient_mul_left_of_mem_orientable hw q,
      orientableCon_quotient_mul_right_of_mem_orientable hw q⟩,
      (orientable_eq_equivClass_of_mem hw).symm⟩, ?_⟩
  rintro e' ⟨he', -⟩
  exact (orientableCon_quotient_mul_right_of_mem_orientable hw e').symm.trans (he' _).1

/-- Commutative monoid structure on `(orientableCon S).Quotient` with a specified orientable
element `w ∈ orientable S` serving as the identity element. -/
@[expose, instance_reducible]
def orientableQuotientCommMonoidOfMem
    {w : S} (hw : w ∈ orientable S) : CommMonoid (orientableCon S).Quotient where
  __ := instCommSemigroupOrientableConQuotient
  one := (w : (orientableCon S).Quotient)
  one_mul := orientableCon_quotient_mul_left_of_mem_orientable hw
  mul_one := orientableCon_quotient_mul_right_of_mem_orientable hw

/-- Commutative monoid structure on `(orientableCon S).Quotient` when `orientable S` is non-empty,
with `orientable S` serving as the identity element. -/
@[expose, instance_reducible]
noncomputable def orientableQuotientCommMonoid
    (h : (orientable S).Nonempty) : CommMonoid (orientableCon S).Quotient :=
  orientableQuotientCommMonoidOfMem h.some_mem

/-- Relative to `orientableQuotientCommMonoid h`, every orientable element of `S` maps to `1` in
`(orientableCon S).Quotient`. -/
theorem orientableQuotientCommMonoid_coe_eq_one_of_mem
    (h : (orientable S).Nonempty) {w : S} (hw : w ∈ orientable S) :
    let _ := orientableQuotientCommMonoid h
    (w : (orientableCon S).Quotient) = 1 :=
  orientableCon_eq.mpr (orientablyEquivalent_of_mem_orientable hw h.some_mem)

/-- Relative to `orientableQuotientCommMonoid h`, the fiber over `1` in `S` is `orientable S`. -/
theorem orientableQuotientCommMonoid_eq_one_set (h : (orientable S).Nonempty) :
    let _ := orientableQuotientCommMonoid h
    {u : S | (u : (orientableCon S).Quotient) = 1} = orientable S :=
  (orientable_eq_equivClass_of_mem h.some_mem).symm

/-- Left unitarity of `orientable S`: if `u` and `u * v` are orientable in `S`, then `v` is
orientable in `S`. -/
theorem mem_orientable_of_mul_left_mem
    {u v : S} (hu : u ∈ orientable S) (huv : u * v ∈ orientable S) : v ∈ orientable S :=
  mem_orientable_of_orientablyEquivalent
    (orientablyEquivalent_mul_right_self_of_mem_orientable hu v).symm huv

/-- Right unitarity of `orientable S`: if `v` and `u * v` are orientable in `S`, then `u` is
orientable in `S`. -/
theorem mem_orientable_of_mul_right_mem
    {u v : S} (hv : v ∈ orientable S) (huv : u * v ∈ orientable S) : u ∈ orientable S :=
  mem_orientable_of_orientablyEquivalent
    (orientablyEquivalent_mul_left_self_of_mem_orientable hv u).symm huv

end OrientableConQuotient

/-! ### Identity element and monoid characterizations -/

section Monoids

/-- Any two-sided multiplicative identity element `e` of a semigroup `S` is orientable, witnessed
by the equation $e = e \cdot t$. -/
theorem mem_orientable_of_isId {S : Type*} [Semigroup S] {e : S}
    (he : ∀ x : S, e * x = x ∧ x * e = x) : e ∈ orientable S :=
  mem_orientable_iff_exists_list_perm.mpr
    ⟨[e], [e], [], by simp, List.Perm.refl [e], by simp [← WithOne.coe_mul, (he e).1]⟩

/-- When `e` is a two-sided identity element of a semigroup `S`, an element `w : S` is orientable
if and only if `w` is orientably equivalent to `e`. -/
theorem mem_orientable_iff_orientablyEquivalent_of_isId {S : Type*} [Semigroup S] {e : S}
    (he : ∀ x : S, e * x = x ∧ x * e = x) {w : S} :
    w ∈ orientable S ↔ OrientablyEquivalent w e :=
  ⟨fun hw ↦ orientablyEquivalent_of_mem_orientable hw (mem_orientable_of_isId he),
    fun hwe ↦ mem_orientable_of_orientablyEquivalent hwe (mem_orientable_of_isId he)⟩

/-- In any monoid `M`, the identity element `1` is orientable, witnessed by $1 = 1 \cdot t$. -/
theorem one_mem_orientable (M : Type*) [Monoid M] : (1 : M) ∈ orientable M :=
  mem_orientable_of_isId fun x ↦ ⟨one_mul x, mul_one x⟩

/-- Over a monoid `M`, an element `w : M` belongs to `orientable M` if and only if `w` is orientably
equivalent to `1`. -/
theorem mem_orientable_monoid_iff_orientablyEquivalent_one {M : Type*} [Monoid M] {w : M} :
    w ∈ orientable M ↔ OrientablyEquivalent w 1 :=
  mem_orientable_iff_orientablyEquivalent_of_isId fun x ↦ ⟨one_mul x, mul_one x⟩

/-- Over a monoid `M`, an element `w : M` belongs to `orientable M` if and only if its class in the
quotient monoid `(orientableCon M).Quotient` is `1`. -/
theorem mem_orientable_monoid_iff_quotient_eq_one {M : Type*} [Monoid M] {w : M} :
    w ∈ orientable M ↔ ((w : (orientableCon M).Quotient) = 1) := by
  rw [← Con.coe_one (c := orientableCon M), orientableCon_eq,
    mem_orientable_monoid_iff_orientablyEquivalent_one]

/-- Over a monoid `M`, the quotient `(orientableCon M).Quotient` is a commutative monoid. -/
@[instance_reducible]
instance instCommMonoidOrientableConQuotient {M : Type*} [Monoid M] :
    CommMonoid (orientableCon M).Quotient where
  __ := Con.monoid (orientableCon M)
  mul_comm := instCommSemigroupOrientableConQuotient.mul_comm

end Monoids

/-! ### Examples -/

section Examples

private def pnatToNatMulHom : Multiplicative ℕ+ →ₙ* Multiplicative ℕ where
  toFun x := Multiplicative.ofAdd (x.toAdd : ℕ)
  map_mul' x y := by
    change Multiplicative.ofAdd (((x.toAdd + y.toAdd : ℕ+) : ℕ)) =
      Multiplicative.ofAdd (x.toAdd : ℕ) * Multiplicative.ofAdd (y.toAdd : ℕ)
    rw [PNat.add_coe, ofAdd_add]

private lemma lift_pnatToNatMulHom_withOneProd (l : List (Multiplicative ℕ+)) :
    WithOne.lift pnatToNatMulHom (withOneProd l) = (l.map pnatToNatMulHom).prod := by
  rw [withOneProd_def, ← List.prod_hom _ (WithOne.lift pnatToNatMulHom), List.map_map]; rfl

private lemma lift_pnatToNatMulHom_eq_of_perm {l₁ l₂ : List (Multiplicative ℕ+)}
    (h : l₁.Perm l₂) :
    WithOne.lift pnatToNatMulHom (withOneProd l₁) =
      WithOne.lift pnatToNatMulHom (withOneProd l₂) := by
  rw [lift_pnatToNatMulHom_withOneProd, lift_pnatToNatMulHom_withOneProd]
  exact (h.map pnatToNatMulHom).prod_eq

/-- For the additive semigroup `ℕ+` (viewed as `Multiplicative ℕ+`), `orientable` is empty,
demonstrating that non-emptiness in `existsUnique_identity_of_orientable_nonempty` is sharp. -/
theorem orientable_multiplicative_pnat_eq_empty :
    orientable (Multiplicative ℕ+) = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  rcases mem_orientable_iff_exists_list_perm.mp hw with ⟨la, lb, lc, _, hperm, heq⟩
  have hmap := congrArg (WithOne.lift pnatToNatMulHom) heq
  rw [lift_pnatToNatMulHom_eq_of_perm hperm, withOneProd_append, map_mul, map_mul, map_mul,
    WithOne.lift_coe] at hmap
  have hadd := congrArg Multiplicative.toAdd hmap
  simp only [toAdd_mul] at hadd
  have hpos : 0 < (w.toAdd : ℕ) := PNat.pos w.toAdd
  change _ = _ + (w.toAdd : ℕ) + _ at hadd
  omega

/-- On `Multiplicative ℕ+`, orientable equivalence reduces to equality. -/
theorem orientablyEquivalent_multiplicative_pnat_iff {u v : Multiplicative ℕ+} :
    OrientablyEquivalent u v ↔ u = v := by
  constructor
  · intro huv
    rcases orientablyEquivalent_iff_exists_list_perm.mp huv with ⟨la, lb, lc, ld, hperm, heq⟩
    have hmap := congrArg (WithOne.lift pnatToNatMulHom) heq
    have hperm_eq := lift_pnatToNatMulHom_eq_of_perm hperm
    rw [withOneProd_append, withOneProd_append, map_mul, map_mul] at hperm_eq
    have hsum := congrArg Multiplicative.toAdd hperm_eq
    have hadd := congrArg Multiplicative.toAdd hmap
    simp only [map_mul, WithOne.lift_coe, toAdd_mul] at hsum hadd
    change _ + (u.toAdd : ℕ) + _ = _ + (v.toAdd : ℕ) + _ at hadd
    exact Multiplicative.ext (PNat.eq (by omega))
  · rintro rfl
    exact orientablyEquivalent_refl u

/-- The quotient semigroup `(orientableCon (Multiplicative ℕ+)).Quotient` admits no left identity
element. -/
theorem not_exists_left_id_orientableCon_pnat :
    ¬ ∃ e : (orientableCon (Multiplicative ℕ+)).Quotient, ∀ q, e * q = q := by
  rintro ⟨e, he⟩
  induction e using Con.induction_on with | H x =>
  have hx := he (x : (orientableCon (Multiplicative ℕ+)).Quotient)
  rw [← Con.coe_mul, orientableCon_eq, orientablyEquivalent_multiplicative_pnat_iff] at hx
  have hadd := congrArg (fun z : Multiplicative ℕ+ ↦ (z.toAdd : ℕ)) hx
  simp only [toAdd_mul, PNat.add_coe] at hadd
  have hpos : 0 < (x.toAdd : ℕ) := PNat.pos x.toAdd
  omega

/-- The quotient semigroup `(orientableCon (Multiplicative ℕ+)).Quotient` admits no right identity
element. -/
theorem not_exists_right_id_orientableCon_pnat :
    ¬ ∃ e : (orientableCon (Multiplicative ℕ+)).Quotient, ∀ q, q * e = q := by
  rintro ⟨e, he⟩
  exact not_exists_left_id_orientableCon_pnat ⟨e, fun q ↦ by rw [mul_comm, he]⟩

private def nonBijectiveEndFinThree : Subsemigroup (Function.End (Fin 3)) where
  carrier := {f : Function.End (Fin 3) | ¬ Function.Bijective f}
  mul_mem' {f _} hf _ hfg := by
    have : Finite (Fin 3) := Finite.intro (Equiv.refl (Fin 3))
    exact hf ⟨Finite.injective_iff_surjective.mpr hfg.2.of_comp, hfg.2.of_comp⟩

/-- There exists a semigroup without an identity element whose set of orientable elements is
non-empty (witnessed by non-bijective self-maps on `Fin 3`). -/
theorem exists_nonMonoid_semigroup_orientable_nonempty :
    ∃ (S : Type) (_ : Semigroup S),
      (¬ ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x) ∧ (orientable S).Nonempty := by
  refine ⟨nonBijectiveEndFinThree, inferInstance, ?_, ?_⟩
  · rintro ⟨e, he⟩
    have hid : ∀ i : Fin 3, e.val i = i := fun i ↦ by
      let ci : nonBijectiveEndFinThree :=
        ⟨fun _ ↦ i, fun h ↦ absurd (h.1 rfl : (0 : Fin 3) = 1) (by decide)⟩
      exact congrFun (congrArg Subtype.val (he ci).1) 0
    exact e.property (by rw [funext hid]; exact Function.bijective_id)
  · let c0 : nonBijectiveEndFinThree :=
      ⟨fun _ ↦ 0, fun h ↦ absurd (h.1 rfl : (0 : Fin 3) = 1) (by decide)⟩
    exact ⟨c0, idempotent_mem_orientable (by ext; rfl)⟩

end Examples

end Semigroup
