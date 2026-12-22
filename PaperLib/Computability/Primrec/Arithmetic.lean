module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.NumberTheory.PrimeCounting

import TauCeti.Computability.Primrec.List

import all Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Bounded Minimization, Number-Theoretic Functions, and Gödel's Beta Function

This module establishes uniform primitive-recursive closure principles over arbitrary
primitive-recursively encoded parameter carriers `[Primcodable α]` for strict and inclusive
bounded quantifiers, option-valued and total bounded least-witness minimization, and parametric
finite-range sums and products, and deduces the primitive recursiveness of classical
number-theoretic functions and Gödel's Chinese-remainder sequence coding (`Nat.beta` and
`Nat.unbeta`).

## Main declarations

- `PrimrecPred.exists_le`, `PrimrecPred.forall_le`, `PrimrecRel.exists_le`,
  `PrimrecRel.forall_le`: non-parametric inclusive bounded quantifier closure on `ℕ`.
- `PrimrecRel.exists_lt_bound`, `PrimrecRel.forall_lt_bound`, `PrimrecRel.exists_le_bound`,
  `PrimrecRel.forall_le_bound`: parametric strict and inclusive bounded quantifier closure over
  arbitrary `[Primcodable α]`.
- `Nat.boundedMinOpt`, `Nat.boundedMinOpt_def`, `Nat.boundedMinOpt_eq_none_iff`,
  `Nat.boundedMinOpt_eq_some_iff`, `Nat.boundedMinOpt_zero`: option-valued parametric bounded
  least-witness minimization and its characterizing API.
- `Nat.boundedMin`, `Nat.boundedMin_def`, `Nat.boundedMin_zero`, `Nat.boundedMin_le`,
  `Nat.boundedMin_lt_iff`, `Nat.boundedMin_eq_bound_iff`, `Nat.boundedMin_spec`,
  `Nat.not_of_lt_boundedMin`, `Nat.boundedMin_le_of_lt`, `Nat.boundedMin_le_of_prop`,
  `Nat.exists_boundedMin_lt_bound`, `Nat.exists_boundedMin_eq_bound`,
  `Nat.exists_primrec_boundedMin_lt_and_eq_bound`, `Nat.boundedMinZero`,
  `Nat.boundedMinZero_def`, `Nat.boundedMinZero_zero`, `Nat.boundedMinZero_succ`,
  `Nat.boundedMinZero_le`, `Nat.boundedMinZero_lt_iff`, `Nat.boundedMinZero_eq_self_iff`,
  `Nat.boundedMinZero_spec_of_lt`, `Nat.boundedMinZero_eq_iff_of_lt`,
  `Nat.boundedMinZero_eq_findIdx_range`: total parametric and zero-test bounded least-witness
  minimization with fallback `b a`, specification lemmas, and `[Nontrivial]` witnesses for both
  active hit (`boundedMin < b a`) and fallback (`boundedMin = b a`).
- `Primrec.nat_boundedMinOpt`, `Primrec.nat_boundedMin`: primitive recursiveness of option-valued
  and total parametric bounded minimization.
- `Primrec.finset_sum_range`, `Primrec.finset_prod_range`, `Primrec.finset_sum_range_succ`,
  `Primrec.finset_prod_range_succ`, `Primrec.nat_count`: primitive recursiveness of parametric
  finite-range sums and products and of `Nat.count`.
- `Primrec.nat_factorial`, `Primrec.nat_choose`, `Primrec.nat_dvd`, `Primrec.nat_gcd`,
  `Primrec.nat_lcm`, `Primrec.nat_coprime`, `Primrec.nat_prime`, `Primrec.nat_minFac`,
  `Primrec.nat_primeCounting'`, `Primrec.nat_primeCounting`, `Primrec.nat_nth_prime`: primitive
  recursiveness of classical number-theoretic functions, predicates, and relations on `ℕ`.
- `Primrec.nat_beta`, `Primrec.nat_unbeta`: primitive recursiveness of Gödel's `β`-function and
  its Chinese-remainder sequence encoder `Nat.unbeta`.

## References

* Arthur Azevedo de Amorim, Cheng Zhang, Marco Gaboardi, *Kleene algebra with commutativity
  conditions is undecidable*, arXiv:2411.15979 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Function

/-! ### Non-parametric and parametric bounded quantifiers -/

namespace PrimrecPred

/-- Inclusive bounded existential quantification `∃ x ≤ n, p x` preserves primitive recursive
predicates on `ℕ`. -/
theorem exists_le {p : ℕ → Prop} (hp : PrimrecPred p) :
    PrimrecPred fun n ↦ ∃ x ≤ n, p x :=
  (hp.exists_lt.comp Primrec.succ).of_eq fun _ ↦ by simp

/-- Inclusive bounded universal quantification `∀ x ≤ n, p x` preserves primitive recursive
predicates on `ℕ`. -/
theorem forall_le {p : ℕ → Prop} (hp : PrimrecPred p) :
    PrimrecPred fun n ↦ ∀ x ≤ n, p x :=
  (hp.forall_lt.comp Primrec.succ).of_eq fun _ ↦ by simp

end PrimrecPred

namespace PrimrecRel

/-- Inclusive bounded existential quantification `∃ x ≤ n, R x y` in the first argument preserves
primitive recursive binary relations on `ℕ`. -/
theorem exists_le {R : ℕ → ℕ → Prop} (hR : PrimrecRel R) :
    PrimrecRel fun n y ↦ ∃ x ≤ n, R x y :=
  (hR.exists_lt.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).primrecRel.of_eq fun _ _ ↦ by
    simp

/-- Inclusive bounded universal quantification `∀ x ≤ n, R x y` in the first argument preserves
primitive recursive binary relations on `ℕ`. -/
theorem forall_le {R : ℕ → ℕ → Prop} (hR : PrimrecRel R) :
    PrimrecRel fun n y ↦ ∀ x ≤ n, R x y :=
  (hR.forall_lt.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).primrecRel.of_eq fun _ _ ↦ by
    simp

section ParametricBounds

variable {α : Type*} [Primcodable α]

/-- Parametric strict bounded existential quantification `∃ y < b a, R a y` yields a primitive
recursive predicate on `α` whenever `b` and `R` are primitive recursive. -/
theorem exists_lt_bound {b : α → ℕ} {R : α → ℕ → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∃ y < b a, R a y :=
  (hR.swap.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ ↦ by
    simp [Function.swap]

/-- Parametric strict bounded universal quantification `∀ y < b a, R a y` yields a primitive
recursive predicate on `α` whenever `b` and `R` are primitive recursive. -/
theorem forall_lt_bound {b : α → ℕ} {R : α → ℕ → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∀ y < b a, R a y :=
  (hR.swap.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ ↦ by
    simp [Function.swap]

/-- Parametric inclusive bounded existential quantification `∃ y ≤ b a, R a y` yields a primitive
recursive predicate on `α` whenever `b` and `R` are primitive recursive. -/
theorem exists_le_bound {b : α → ℕ} {R : α → ℕ → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∃ y ≤ b a, R a y :=
  (hR.exists_lt_bound (Primrec.succ.comp hb)).of_eq fun _ ↦ by simp

/-- Parametric inclusive bounded universal quantification `∀ y ≤ b a, R a y` yields a primitive
recursive predicate on `α` whenever `b` and `R` are primitive recursive. -/
theorem forall_le_bound {b : α → ℕ} {R : α → ℕ → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∀ y ≤ b a, R a y :=
  (hR.forall_lt_bound (Primrec.succ.comp hb)).of_eq fun _ ↦ by simp

end ParametricBounds

end PrimrecRel

/-! ### Option-valued and total parametric bounded minimization -/

namespace Nat

section BoundedMin

variable {α : Type*}

/-- Option-valued parametric bounded least-witness minimization: `Nat.boundedMinOpt b R a` returns
`some y` for the least `y < b a` satisfying `R a y` if such a witness exists, and `none`
otherwise. -/
def boundedMinOpt (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) : Option ℕ :=
  (List.range (b a)).find? fun y ↦ decide (R a y)

/-- Total parametric bounded least-witness minimization: `Nat.boundedMin b R a` returns the least
`y < b a` satisfying `R a y` if such a witness exists, and falls back to `b a` otherwise. -/
def boundedMin (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) : ℕ :=
  (Nat.boundedMinOpt b R a).getD (b a)

/-- Explicit unfolding equation for `Nat.boundedMinOpt`. -/
theorem boundedMinOpt_def (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) :
    boundedMinOpt b R a = (List.range (b a)).find? fun y ↦ decide (R a y) := by
  rfl

/-- Explicit unfolding equation for `Nat.boundedMin`. -/
theorem boundedMin_def (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) :
    boundedMin b R a = (boundedMinOpt b R a).getD (b a) := by
  rfl

/-- Option-valued bounded minimization returns `none` if and only if no `y < b a` satisfies
`R a y`. -/
@[simp, grind =]
theorem boundedMinOpt_eq_none_iff (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) :
    boundedMinOpt b R a = none ↔ ∀ y < b a, ¬ R a y := by
  simp [boundedMinOpt]

/-- Option-valued bounded minimization returns `some y` if and only if `y < b a`, `R a y`,
and every `z < y` fails `R a z`. -/
@[simp, grind =]
theorem boundedMinOpt_eq_some_iff (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) (y : ℕ) :
    boundedMinOpt b R a = some y ↔ y < b a ∧ R a y ∧ ∀ z < y, ¬ R a z := by
  rw [boundedMinOpt, List.find?_eq_some_iff_append]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨hRy, as, bs, heq, hnot⟩
    have hy : y < b a := List.mem_range.mp (by simp [heq])
    refine ⟨hy, hRy, fun z hz ↦ hnot z ?_⟩
    have hz_mem : z ∈ List.range (b a) := List.mem_range.mpr (hz.trans hy)
    rw [heq, List.mem_append, List.mem_cons] at hz_mem
    rcases hz_mem with hzas | rfl | hzbs
    · exact hzas
    · exact (lt_irrefl _ hz).elim
    · exfalso
      have hsorted : (List.range (b a)).Pairwise (· < ·) := List.pairwise_lt_range
      rw [heq, List.pairwise_append] at hsorted
      exact (hz.trans ((List.pairwise_cons.mp hsorted.2.1).1 z hzbs)).false
  · rintro ⟨hy, hRy, hnot⟩
    refine ⟨hRy, List.range y, (List.range (b a)).drop (y + 1), ?_, ?_⟩
    · have htake : (List.range (b a)).take y = List.range y := by
        rw [List.take_range, min_eq_left (Nat.le_of_lt hy)]
      have hdrop : (List.range (b a)).drop y = y :: (List.range (b a)).drop (y + 1) := by
        rw [← List.getElem_cons_drop (h := by simpa using hy), List.getElem_range]
      rw [← htake, ← hdrop, List.take_append_drop]
    · intro z hz
      exact hnot z (List.mem_range.mp hz)

/-- Option-valued bounded minimization with constant zero bound returns `none`. -/
@[simp, grind =]
theorem boundedMinOpt_zero (R : α → ℕ → Prop) [∀ a, DecidablePred (R a)] (a : α) :
    boundedMinOpt (fun _ ↦ 0) R a = none := by
  simp [boundedMinOpt]

/-- Total bounded minimization with constant zero bound returns `0`. -/
@[simp, grind =]
theorem boundedMin_zero (R : α → ℕ → Prop) [∀ a, DecidablePred (R a)] (a : α) :
    boundedMin (fun _ ↦ 0) R a = 0 := by
  simp [boundedMin]

/-- Total bounded minimization never exceeds its upper bound `b a`. -/
theorem boundedMin_le (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) :
    boundedMin b R a ≤ b a := by
  rw [boundedMin]
  rcases h : boundedMinOpt b R a with _ | y
  · simp
  · simp [Nat.le_of_lt ((boundedMinOpt_eq_some_iff b R a y).mp h).1]

/-- Total bounded minimization is strictly below `b a` if and only if some `y < b a`
satisfies `R a y`. -/
@[simp, grind =]
theorem boundedMin_lt_iff (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) :
    boundedMin b R a < b a ↔ ∃ y < b a, R a y := by
  rw [boundedMin]
  rcases h : boundedMinOpt b R a with _ | y
  · have hnone := (boundedMinOpt_eq_none_iff b R a).mp h
    simp only [Option.getD_none, lt_irrefl, false_iff, not_exists, not_and]
    exact hnone
  · obtain ⟨hy, hRy, _⟩ := (boundedMinOpt_eq_some_iff b R a y).mp h
    simp only [Option.getD_some, hy, true_iff]
    exact ⟨y, hy, hRy⟩

/-- Total bounded minimization equals its fallback bound `b a` if and only if no `y < b a`
satisfies `R a y`. -/
@[simp]
theorem boundedMin_eq_bound_iff (b : α → ℕ) (R : α → ℕ → Prop)
    [∀ a, DecidablePred (R a)] (a : α) :
    boundedMin b R a = b a ↔ ∀ y < b a, ¬ R a y := by
  rw [boundedMin]
  rcases h : boundedMinOpt b R a with _ | y
  · have hnone := (boundedMinOpt_eq_none_iff b R a).mp h
    simp only [Option.getD_none, true_iff]
    exact hnone
  · obtain ⟨hy, hRy, _⟩ := (boundedMinOpt_eq_some_iff b R a y).mp h
    simp only [Option.getD_some, ne_of_lt hy, false_iff, not_forall, not_not]
    exact ⟨y, hy, hRy⟩

/-- Whenever a witness below `b a` exists, `Nat.boundedMin b R a` satisfies `R a`. -/
theorem boundedMin_spec {b : α → ℕ} {R : α → ℕ → Prop}
    [∀ a, DecidablePred (R a)] {a : α} (h : ∃ y < b a, R a y) :
    R a (boundedMin b R a) := by
  rw [boundedMin]
  rcases hopt : boundedMinOpt b R a with _ | y
  · obtain ⟨w, hw, hRw⟩ := h
    exact (((boundedMinOpt_eq_none_iff b R a).mp hopt) w hw hRw).elim
  · exact ((boundedMinOpt_eq_some_iff b R a y).mp hopt).2.1

/-- No natural number strictly below `Nat.boundedMin b R a` satisfies `R a`. -/
theorem not_of_lt_boundedMin {b : α → ℕ} {R : α → ℕ → Prop}
    [∀ a, DecidablePred (R a)] {a : α} {z : ℕ} (hz : z < boundedMin b R a) :
    ¬ R a z := by
  rw [boundedMin] at hz
  rcases hopt : boundedMinOpt b R a with _ | y
  · rw [hopt, Option.getD_none] at hz
    exact ((boundedMinOpt_eq_none_iff b R a).mp hopt) z hz
  · rw [hopt, Option.getD_some] at hz
    exact ((boundedMinOpt_eq_some_iff b R a y).mp hopt).2.2 z hz

/-- Every witness `y < b a` satisfying `R a y` is an upper bound for `Nat.boundedMin b R a`. -/
theorem boundedMin_le_of_lt {b : α → ℕ} {R : α → ℕ → Prop}
    [∀ a, DecidablePred (R a)] {a : α} {y : ℕ} (hy : y < b a) (hRy : R a y) :
    boundedMin b R a ≤ y := by
  rw [boundedMin]
  rcases hopt : boundedMinOpt b R a with _ | z
  · exact (((boundedMinOpt_eq_none_iff b R a).mp hopt) y hy hRy).elim
  · rw [Option.getD_some]
    by_contra! hlt
    exact ((boundedMinOpt_eq_some_iff b R a z).mp hopt).2.2 y hlt hRy

/-- Every witness `y` satisfying `R a y` (whether below `b a` or not) is an upper bound for
`Nat.boundedMin b R a`. -/
theorem boundedMin_le_of_prop (b : α → ℕ) {R : α → ℕ → Prop}
    [∀ a, DecidablePred (R a)] {a : α} {y : ℕ} (hRy : R a y) :
    boundedMin b R a ≤ y := by
  by_contra! hlt
  exact not_of_lt_boundedMin hlt hRy

end BoundedMin

section Witnesses

/-- Active-hit witness on any `[Nontrivial]` parameter type `α`: there exist `b`, `R`, and `a : α`
such that `Nat.boundedMin b R a < b a`. -/
theorem exists_boundedMin_lt_bound (α : Type*) [Nontrivial α] :
    ∃ (b : α → ℕ) (R : α → ℕ → Prop) (inst : ∀ a, DecidablePred (R a)) (a : α),
      @boundedMin α b R inst a < b a := by
  obtain ⟨a₀, _⟩ := exists_pair_ne α
  refine ⟨fun _ ↦ 2, fun _ y ↦ y = 1, fun _ _ ↦ inferInstance, a₀, ?_⟩
  rw [boundedMin_lt_iff]
  exact ⟨1, by omega, rfl⟩

/-- Fallback witness on any `[Nontrivial]` parameter type `α`: there exist a positive bound `b`,
a decidable relation `R`, and `a : α` such that `Nat.boundedMin b R a = b a`. -/
theorem exists_boundedMin_eq_bound (α : Type*) [Nontrivial α] :
    ∃ (b : α → ℕ) (R : α → ℕ → Prop) (inst : ∀ a, DecidablePred (R a)) (a : α),
      0 < b a ∧ @boundedMin α b R inst a = b a := by
  obtain ⟨a₀, _⟩ := exists_pair_ne α
  refine ⟨fun _ ↦ 2, fun _ y ↦ 3 ≤ y, fun _ _ ↦ inferInstance, a₀, Nat.zero_lt_two, ?_⟩
  rw [boundedMin_eq_bound_iff]
  intro y hy
  omega

/-- Simultaneous primitive-recursive witness on any `[Primcodable α] [Nontrivial α]` carrier: a
single primitive-recursive bound `b` and relation `R` exhibit both an active hit
(`Nat.boundedMin b R a₀ < b a₀`) and a fallback (`Nat.boundedMin b R a₁ = b a₁`) on distinct
parameters `a₀ ≠ a₁`. -/
theorem exists_primrec_boundedMin_lt_and_eq_bound (α : Type*) [Primcodable α] [Nontrivial α] :
    ∃ (b : α → ℕ) (R : α → ℕ → Prop) (inst : ∀ a, DecidablePred (R a)) (a₀ a₁ : α),
      _root_.Primrec b ∧ PrimrecRel R ∧ a₀ ≠ a₁ ∧
      @boundedMin α b R inst a₀ < b a₀ ∧ @boundedMin α b R inst a₁ = b a₁ := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne α
  let R : α → ℕ → Prop := fun a y ↦ a = a₀ ∧ y = 1
  have hR : PrimrecRel R :=
    ((_root_.Primrec.eq.comp _root_.Primrec.fst (_root_.Primrec.const a₀)).and
      (_root_.Primrec.eq.comp _root_.Primrec.snd (_root_.Primrec.const 1))).primrecRel
  let decEq : DecidableEq α := Encodable.decidableEqOfEncodable α
  refine ⟨fun _ ↦ 2, R, fun _ _ ↦ inferInstance, a₀, a₁, _root_.Primrec.const 2, hR, hne, ?_, ?_⟩
  · rw [boundedMin_lt_iff]
    exact ⟨1, by omega, rfl, rfl⟩
  · rw [boundedMin_eq_bound_iff]
    rintro y - ⟨heq, -⟩
    exact hne heq.symm

end Witnesses

end Nat

/-! ### Primitive recursiveness of bounded minimization and finite-range operators -/

namespace Primrec

section BoundedOperators

variable {α : Type*} [Primcodable α]

/-- Option-valued parametric bounded least-witness minimization `Nat.boundedMinOpt b R` is
primitive recursive whenever `b` and `R` are primitive recursive. -/
theorem nat_boundedMinOpt {b : α → ℕ} {R : α → ℕ → Prop}
    [∀ a, DecidablePred (R a)] (hb : Primrec b) (hR : PrimrecRel R) :
    Primrec (Nat.boundedMinOpt b R) := by
  have hdec : Primrec₂ fun a y ↦ decide (R a y) := by
    let inst : DecidableRel R := fun a y ↦ inferInstance
    exact hR.decide
  exact list_find? (list_range.comp hb) hdec

/-- Total parametric bounded least-witness minimization `Nat.boundedMin b R` is primitive
recursive whenever `b` and `R` are primitive recursive. -/
theorem nat_boundedMin {b : α → ℕ} {R : α → ℕ → Prop}
    [∀ a, DecidablePred (R a)] (hb : Primrec b) (hR : PrimrecRel R) :
    Primrec (Nat.boundedMin b R) :=
  option_getD.comp (nat_boundedMinOpt hb hR) hb

/-- Parametric finite-range summation `a ↦ ∑ y ∈ Finset.range (b a), g a y` is primitive
recursive whenever `b` and `g` are primitive recursive. -/
theorem finset_sum_range {b : α → ℕ} {g : α → ℕ → ℕ}
    (hb : Primrec b) (hg : Primrec₂ g) :
    Primrec fun a ↦ ∑ y ∈ Finset.range (b a), g a y := by
  have hstep : Primrec₂ fun (a : α) (p : ℕ × ℕ) ↦ p.2 + g a p.1 :=
    (nat_add.comp (snd.comp snd) (hg.comp fst (fst.comp snd))).to₂
  refine (nat_rec' hb (const 0) hstep).of_eq fun a ↦ ?_
  induction b a with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ih]

/-- Parametric finite-range product `a ↦ ∏ y ∈ Finset.range (b a), g a y` is primitive recursive
whenever `b` and `g` are primitive recursive. -/
theorem finset_prod_range {b : α → ℕ} {g : α → ℕ → ℕ}
    (hb : Primrec b) (hg : Primrec₂ g) :
    Primrec fun a ↦ ∏ y ∈ Finset.range (b a), g a y := by
  have hstep : Primrec₂ fun (a : α) (p : ℕ × ℕ) ↦ p.2 * g a p.1 :=
    (nat_mul.comp (snd.comp snd) (hg.comp fst (fst.comp snd))).to₂
  refine (nat_rec' hb (const 1) hstep).of_eq fun a ↦ ?_
  induction b a with
  | zero => simp
  | succ k ih => simp [Finset.prod_range_succ, ih]

/-- Inclusive parametric finite-range summation `a ↦ ∑ y ∈ Finset.range (b a + 1), g a y` is
primitive recursive whenever `b` and `g` are primitive recursive. -/
theorem finset_sum_range_succ {b : α → ℕ} {g : α → ℕ → ℕ}
    (hb : Primrec b) (hg : Primrec₂ g) :
    Primrec fun a ↦ ∑ y ∈ Finset.range (b a + 1), g a y :=
  finset_sum_range (succ.comp hb) hg

/-- Inclusive parametric finite-range product `a ↦ ∏ y ∈ Finset.range (b a + 1), g a y` is
primitive recursive whenever `b` and `g` are primitive recursive. -/
theorem finset_prod_range_succ {b : α → ℕ} {g : α → ℕ → ℕ}
    (hb : Primrec b) (hg : Primrec₂ g) :
    Primrec fun a ↦ ∏ y ∈ Finset.range (b a + 1), g a y :=
  finset_prod_range (succ.comp hb) hg

end BoundedOperators

/-- Counting naturals below `n` satisfying a decidable primitive-recursive predicate
(`Nat.count p`) is primitive recursive. -/
theorem nat_count {p : ℕ → Prop} [DecidablePred p] (hp : PrimrecPred p) :
    Primrec (Nat.count p) := by
  have hg : Primrec₂ fun (_ : ℕ) (y : ℕ) ↦ if p y then 1 else 0 :=
    (ite (hp.comp snd) (const 1) (const 0)).to₂
  refine (finset_sum_range (b := fun n ↦ n) Primrec.id hg).of_eq fun n ↦ ?_
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.count_succ]

/-! ### Classical number-theoretic functions, predicates, and relations -/

/-- Natural-number factorial `Nat.factorial` is primitive recursive. -/
theorem nat_factorial : Primrec Nat.factorial := by
  refine (finset_prod_range (b := fun n ↦ n) (g := fun _ y ↦ y + 1)
      Primrec.id (succ.comp snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

/-- Natural-number binomial coefficient `Nat.choose` is binary primitive recursive. -/
theorem nat_choose : Primrec₂ Nat.choose := by
  have hdiv : Primrec fun p : ℕ × ℕ ↦
      p.1.factorial / (p.2.factorial * (p.1 - p.2).factorial) :=
    nat_div.comp (nat_factorial.comp fst)
      (nat_mul.comp (nat_factorial.comp snd) (nat_factorial.comp nat_sub))
  refine (ite (nat_le.comp snd fst) hdiv (const 0)).to₂.of_eq fun n k ↦ ?_
  by_cases hkn : k ≤ n
  · simp [hkn, Nat.choose_eq_factorial_div_factorial hkn]
  · simp [hkn, Nat.choose_eq_zero_of_lt (not_le.mp hkn)]

/-- Natural-number divisibility `(· ∣ ·)` is a primitive recursive binary relation. -/
theorem nat_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) := by
  have hrel : PrimrecRel fun (p : ℕ × ℕ) (q : ℕ) ↦ p.2 = p.1 * q :=
    Primrec.eq.comp (snd.comp fst) (nat_mul.comp (fst.comp fst) snd)
  refine (hrel.exists_le_bound snd).primrecRel.of_eq fun d n ↦ ?_
  constructor
  · rintro ⟨q, _, hq⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    by_cases hd : d = 0
    · exact ⟨0, by simp [hd]⟩
    · exact ⟨q, Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hd), rfl⟩

private def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

private lemma gcdStep_gcd (p : ℕ × ℕ) :
    Nat.gcd (gcdStep p).1 (gcdStep p).2 = Nat.gcd p.1 p.2 := by
  dsimp only [gcdStep]
  split_ifs with h
  · rfl
  · rw [Nat.gcd_comm p.2, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma gcdStep_iterate_gcd (k : ℕ) (p : ℕ × ℕ) :
    Nat.gcd (gcdStep^[k] p).1 (gcdStep^[k] p).2 = Nat.gcd p.1 p.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, gcdStep_gcd]

private lemma gcdStep_iterate_snd_eq_zero (k : ℕ) (p : ℕ × ℕ) (hp : p.2 ≤ k) :
    (gcdStep^[k] p).2 = 0 := by
  induction k generalizing p with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    dsimp only [gcdStep]
    split_ifs with h
    · omega
    · have hlt := Nat.mod_lt p.1 (Nat.pos_of_ne_zero h)
      omega

/-- Greatest common divisor `Nat.gcd` on `ℕ` is binary primitive recursive. -/
theorem nat_gcd : Primrec₂ Nat.gcd := by
  have hstep : Primrec gcdStep :=
    ite (Primrec.eq.comp snd (const 0)) Primrec.id (pair snd nat_mod)
  refine (fst.comp (nat_iterate snd Primrec.id (hstep.comp snd).to₂)).to₂.of_eq fun a b ↦ ?_
  have hgcd := gcdStep_iterate_gcd b (a, b)
  rwa [gcdStep_iterate_snd_eq_zero b (a, b) le_rfl, Nat.gcd_zero_right] at hgcd

/-- Least common multiple `Nat.lcm` on `ℕ` is binary primitive recursive. -/
theorem nat_lcm : Primrec₂ Nat.lcm :=
  nat_div.comp nat_mul nat_gcd

/-- Coprimality `Nat.Coprime` on `ℕ` is a primitive recursive binary relation. -/
theorem nat_coprime : PrimrecRel Nat.Coprime :=
  (Primrec.eq.comp nat_gcd (const 1)).primrecRel

/-- Primality `Nat.Prime` on `ℕ` is a primitive recursive predicate. -/
theorem nat_prime : PrimrecPred Nat.Prime := by
  have hbody : PrimrecRel fun (p : ℕ) (d : ℕ) ↦ ¬ d ∣ p ∨ d = 1 :=
    (nat_dvd.swap.not.or (Primrec.eq.comp snd (const 1))).primrecRel
  refine ((nat_le.comp (const 2) Primrec.id).and
    (hbody.forall_lt_bound Primrec.id)).of_eq fun p ↦ ?_
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨hp2, hall⟩
    exact ⟨hp2, fun m hm hmd ↦ (hall m hm).resolve_left (not_not.mpr hmd)⟩
  · rintro ⟨hp2, hall⟩
    exact ⟨hp2, fun m hm ↦ imp_iff_not_or.mp (hall m hm)⟩

/-- The minimal factor function `Nat.minFac` (with `minFac 0 = 2` and `minFac 1 = 1`) is
primitive recursive. -/
theorem nat_minFac : Primrec Nat.minFac := by
  have hR : PrimrecRel fun n d ↦ 2 ≤ d ∧ d ∣ n :=
    ((nat_le.comp (const 2) snd).and (nat_dvd.comp snd fst)).primrecRel
  have hmin : Primrec fun n ↦ Nat.boundedMin (fun m ↦ m + 1) (fun m d ↦ 2 ≤ d ∧ d ∣ m) n :=
    nat_boundedMin succ hR
  refine (ite (Primrec.eq.comp Primrec.id (const 0)) (const 2)
    (ite (Primrec.eq.comp Primrec.id (const 1)) (const 1) hmin)).of_eq fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  have hn2 : 2 ≤ n := by omega
  simp only [id_eq, hn0, hn1, ↓reduceIte]
  apply le_antisymm
  · exact Nat.boundedMin_le_of_lt (Nat.lt_succ_of_le (Nat.minFac_le (by omega)))
      ⟨(Nat.minFac_prime hn1).two_le, Nat.minFac_dvd n⟩
  · have hex : ∃ d < n + 1, 2 ≤ d ∧ d ∣ n := ⟨n, Nat.lt_succ_self n, hn2, dvd_rfl⟩
    obtain ⟨hd2, hddvd⟩ := Nat.boundedMin_spec (b := fun m ↦ m + 1)
      (R := fun m d ↦ 2 ≤ d ∧ d ∣ m) (a := n) hex
    exact Nat.minFac_le_of_dvd hd2 hddvd

/-- The strict prime-counting function `Nat.primeCounting'` (`π'(n) = |{p < n | Prime p}|`) is
primitive recursive. -/
theorem nat_primeCounting' : Primrec Nat.primeCounting' :=
  nat_count nat_prime

/-- The inclusive prime-counting function `Nat.primeCounting` (`π(n) = |{p ≤ n | Prime p}|`) is
primitive recursive. -/
theorem nat_primeCounting : Primrec Nat.primeCounting :=
  nat_primeCounting'.comp succ

private def nextPrime (q : ℕ) : ℕ :=
  Nat.boundedMin (fun m ↦ m.factorial + 2) (fun m p ↦ m < p ∧ p.Prime) q

private lemma exists_prime_lt_factorial_add_two (q : ℕ) :
    ∃ p < q.factorial + 2, q < p ∧ p.Prime := by
  refine ⟨(q.factorial + 1).minFac, ?_, ?_, ?_⟩
  · have hle : (q.factorial + 1).minFac ≤ q.factorial + 1 :=
      Nat.minFac_le (Nat.succ_pos _)
    omega
  · by_contra! hle
    have hp : (q.factorial + 1).minFac.Prime :=
      Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos q)))
    have hdvd_fac : (q.factorial + 1).minFac ∣ q.factorial :=
      Nat.dvd_factorial hp.pos hle
    have hdvd_one : (q.factorial + 1).minFac ∣ 1 :=
      (Nat.dvd_add_right hdvd_fac).mp (Nat.minFac_dvd _)
    exact hp.not_dvd_one hdvd_one
  · exact Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos q)))

private lemma nextPrime_spec (q : ℕ) : q < nextPrime q ∧ (nextPrime q).Prime :=
  Nat.boundedMin_spec (b := fun m ↦ m.factorial + 2) (R := fun m p ↦ m < p ∧ p.Prime)
    (exists_prime_lt_factorial_add_two q)

private lemma nextPrime_le {q p : ℕ} (hqp : q < p) (hp : p.Prime) : nextPrime q ≤ p := by
  dsimp only [nextPrime]
  exact Nat.boundedMin_le_of_prop _ ⟨hqp, hp⟩

private lemma nth_prime_succ (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) = nextPrime (Nat.nth Nat.Prime n) := by
  have hspec := nextPrime_spec (Nat.nth Nat.Prime n)
  apply le_antisymm
  · obtain ⟨k, _, hkp⟩ := Nat.exists_lt_card_nth_eq hspec.2
    have hnk : n < k := by
      rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, hkp]
      exact hspec.1
    calc
      Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime k :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hnk
      _ = nextPrime (Nat.nth Nat.Prime n) := hkp
  · exact nextPrime_le
      ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n))
      (Nat.prime_nth_prime (n + 1))

/-- Enumeration of prime numbers `Nat.nth Nat.Prime` (`n ↦ p_n`, with `p_0 = 2`) is primitive
recursive. -/
theorem nat_nth_prime : Primrec (Nat.nth Nat.Prime) := by
  have hnext : Primrec nextPrime :=
    nat_boundedMin (nat_add.comp nat_factorial (const 2))
      ((nat_lt.comp fst snd).and (nat_prime.comp snd)).primrecRel
  refine (nat_iterate (f := fun n ↦ n) (g := fun _ ↦ 2) (h := fun _ q ↦ nextPrime q)
      Primrec.id (const 2) (hnext.comp snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nth_prime_succ]

/-! ### Gödel's `β`-function and Chinese-remainder sequence encoder -/

/-- Gödel's sequence-decoding function `Nat.beta` is binary primitive recursive. -/
theorem nat_beta : Primrec₂ Nat.beta :=
  (nat_mod.comp (fst.comp (unpair.comp fst))
    (succ.comp (nat_mul.comp (succ.comp snd) (snd.comp (unpair.comp fst))))).to₂

private lemma list_foldr_max_eq_sup (l : List ℕ) :
    l.foldr max 0 = Finset.sup .univ (fun i : Fin l.length ↦ l[i]) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    apply le_antisymm
    · refine max_le (Finset.le_sup (f := fun i : Fin (a :: t).length ↦ (a :: t)[i])
        (Finset.mem_univ ⟨0, by simp⟩)) (Finset.sup_le fun i _ ↦ ?_)
      exact Finset.le_sup (f := fun j : Fin (a :: t).length ↦ (a :: t)[j])
        (Finset.mem_univ i.succ)
    · refine Finset.sup_le fun i _ ↦ ?_
      cases i using Fin.cases with
      | zero => exact le_max_left _ _
      | succ j => exact le_max_of_le_right (Finset.le_sup (Finset.mem_univ j))

private lemma list_prod_map_range (m : ℕ) (d : ℕ → ℕ) :
    ((List.range m).map d).prod = ∏ i ∈ Finset.range m, d i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

private lemma modEq_prod_range_of_pairwise_coprime {m x y : ℕ} {d : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on fun i : Fin m ↦ d i))
    (hmod : ∀ i < m, x ≡ y [MOD d i]) :
    x ≡ y [MOD ∏ i ∈ Finset.range m, d i] := by
  have hlist : (List.range m).Pairwise (Nat.Coprime on d) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : (List.range m)[i] < m := by simpa using hi
    have hj' : (List.range m)[j] < m := by simpa using hj
    have hne : (⟨(List.range m)[i], hi'⟩ : Fin m) ≠ ⟨(List.range m)[j], hj'⟩ := by
      simp [List.getElem_range, ne_of_lt hij]
    exact hcop hne
  rw [← list_prod_map_range, Nat.modEq_list_map_prod_iff hlist]
  intro i hi
  exact hmod i (List.mem_range.mp hi)

private def unbetaMod (l : List ℕ) : ℕ :=
  (max l.length (l.foldr max 0) + 1).factorial

private def unbetaModulus (l : List ℕ) (i : ℕ) : ℕ :=
  (i + 1) * unbetaMod l + 1

private def unbetaBound (l : List ℕ) : ℕ :=
  ∏ i ∈ Finset.range l.length, unbetaModulus l i

private def unbetaRel (l : List ℕ) (x : ℕ) : Prop :=
  ∀ i < l.length, x % unbetaModulus l i = l.getD i 0

private instance instDecidablePredUnbetaRel (l : List ℕ) : DecidablePred (unbetaRel l) :=
  fun x ↦ inferInstanceAs (Decidable (∀ i < l.length, x % unbetaModulus l i = l.getD i 0))

/-- Gödel's Chinese-remainder sequence encoder `Nat.unbeta : List ℕ → ℕ` is primitive recursive. -/
theorem nat_unbeta : Primrec Nat.unbeta := by
  have hmaxL : Primrec fun l : List ℕ ↦ l.foldr max 0 :=
    list_foldr Primrec.id (const 0) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂
  have hmod : Primrec unbetaMod :=
    nat_factorial.comp (succ.comp (nat_max.comp list_length hmaxL))
  have hmodulus : Primrec₂ unbetaModulus :=
    (succ.comp (nat_mul.comp (succ.comp snd) (hmod.comp fst))).to₂
  have hbound : Primrec unbetaBound :=
    finset_prod_range list_length hmodulus
  have hbody : PrimrecRel fun (p : List ℕ × ℕ) (i : ℕ) ↦
      p.2 % unbetaModulus p.1 i = p.1.getD i 0 :=
    (Primrec.eq.comp
      (nat_mod.comp (snd.comp fst) (hmodulus.comp (fst.comp fst) snd))
      ((list_getD 0).comp (fst.comp fst) snd)).primrecRel
  have hrel : PrimrecRel unbetaRel :=
    (hbody.forall_lt_bound (list_length.comp fst)).primrecRel
  have hx : Primrec fun l : List ℕ ↦ Nat.boundedMin unbetaBound unbetaRel l :=
    nat_boundedMin hbound hrel
  refine (Primrec₂.natPair.comp hx hmod).of_eq fun l ↦ ?_
  have hsup : unbetaMod l = (Nat.supOfSeq (m := l.length) (l[·])).factorial := by
    simp [unbetaMod, Nat.supOfSeq, list_foldr_max_eq_sup]
  have hcop_eq : ∀ i : Fin l.length, Nat.coprimes (l[·]) i = unbetaModulus l i := by
    intro i
    simp [Nat.coprimes, unbetaModulus, hsup]
  let c := Nat.chineseRemainderOfFinset (ι := Fin l.length) (l[·]) (Nat.coprimes (l[·]))
    Finset.univ (by simp [Nat.coprimes])
    (by simpa using Set.pairwise_univ.mpr (Nat.pairwise_coprime_coprimes _))
  have hc_lt : (c : ℕ) < unbetaBound l := by
    have hlt := Nat.chineseRemainderOfFinset_lt_prod (l[·]) (Nat.coprimes (l[·]))
      (t := Finset.univ) (by simp [Nat.coprimes])
      (by simpa using Set.pairwise_univ.mpr (Nat.pairwise_coprime_coprimes _))
    have hprod_eq : (∏ i : Fin l.length, Nat.coprimes (l[·]) i) = unbetaBound l := by
      calc
        (∏ i : Fin l.length, Nat.coprimes (l[·]) i)
            = ∏ i : Fin l.length, unbetaModulus l i := Finset.prod_congr rfl fun i _ ↦ hcop_eq i
        _ = unbetaBound l := Fin.prod_univ_eq_prod_range (unbetaModulus l) l.length
    exact hlt.trans_eq hprod_eq
  have hc_rel : unbetaRel l c := by
    intro i hi
    have hmod_i := c.prop ⟨i, hi⟩ (Finset.mem_univ _)
    have hlt_i : l[i] < Nat.coprimes (l[·]) ⟨i, hi⟩ := Nat.coprimes_lt (l[·]) ⟨i, hi⟩
    have heq_mod := Nat.mod_eq_of_modEq hmod_i hlt_i
    have hget : l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [← hcop_eq ⟨i, hi⟩, hget]
    exact heq_mod
  have hmin_eq : Nat.boundedMin unbetaBound unbetaRel l = (c : ℕ) := by
    have hex : ∃ x < unbetaBound l, unbetaRel l x := ⟨c, hc_lt, hc_rel⟩
    have hmin_lt : Nat.boundedMin unbetaBound unbetaRel l < unbetaBound l :=
      (Nat.boundedMin_lt_iff _ _ _).mpr hex
    have hmin_rel : unbetaRel l (Nat.boundedMin unbetaBound unbetaRel l) :=
      Nat.boundedMin_spec hex
    have hpair : Pairwise (Nat.Coprime on fun i : Fin l.length ↦ unbetaModulus l i) := by
      intro i j hij
      have hcop_ij := Nat.pairwise_coprime_coprimes (l[·]) hij
      dsimp only [Function.onFun] at hcop_ij ⊢
      rwa [hcop_eq i, hcop_eq j] at hcop_ij
    have hmodEq : Nat.boundedMin unbetaBound unbetaRel l ≡ (c : ℕ) [MOD unbetaBound l] := by
      refine modEq_prod_range_of_pairwise_coprime hpair fun i hi ↦ ?_
      change _ % _ = _ % _
      rw [hmin_rel i hi, hc_rel i hi]
    exact hmodEq.eq_of_lt_of_lt hmin_lt hc_lt
  simp [Nat.unbeta, c, hmin_eq, hsup]

end Primrec

namespace Nat

/-- Total bounded zero-minimization `μ y < b, (f y = 0)`, defaulting to `b`. -/
def boundedMinZero (b : ℕ) (f : ℕ → ℕ) : ℕ :=
  b.rec 0 fun y IH ↦ if IH < y then IH else if f y = 0 then y else y + 1

/-- Definitional unfolding of `Nat.boundedMinZero`. -/
theorem boundedMinZero_def (b : ℕ) (f : ℕ → ℕ) :
    boundedMinZero b f =
      b.rec 0 fun y IH ↦ if IH < y then IH else if f y = 0 then y else y + 1 := (rfl)

/-- Total bounded zero-minimization with bound `0` returns `0`. -/
@[simp, grind =]
theorem boundedMinZero_zero (f : ℕ → ℕ) : boundedMinZero 0 f = 0 := (rfl)

/-- Successor recursion equation for `Nat.boundedMinZero`. -/
@[simp, grind =]
theorem boundedMinZero_succ (b : ℕ) (f : ℕ → ℕ) :
    boundedMinZero (b + 1) f =
      if boundedMinZero b f < b then boundedMinZero b f
      else if f b = 0 then b else b + 1 := (rfl)

/-- Total bounded zero-minimization never exceeds its search bound `b`. -/
theorem boundedMinZero_le (b : ℕ) (f : ℕ → ℕ) : boundedMinZero b f ≤ b := by
  induction b with | zero => simp | succ b ih => rw [boundedMinZero_succ]; split_ifs <;> omega

/-- `boundedMinZero b f < b` holds if and only if some `y < b` satisfies `f y = 0`. -/
theorem boundedMinZero_lt_iff {b : ℕ} {f : ℕ → ℕ} :
    boundedMinZero b f < b ↔ ∃ y < b, f y = 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [boundedMinZero_succ]; split_ifs with hlt hfb
    · obtain ⟨y, hy, hfy⟩ := ih.1 hlt
      exact ⟨fun _ ↦ ⟨y, by omega, hfy⟩, fun _ ↦ by omega⟩
    · exact ⟨fun _ ↦ ⟨b, by omega, hfb⟩, fun _ ↦ by omega⟩
    · refine ⟨by omega, fun ⟨y, hy, hfy⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hy) with rfl | hylt
      · exact (hfb hfy).elim
      · exact (hlt (ih.2 ⟨y, hylt, hfy⟩)).elim

/-- `boundedMinZero b f = b` holds if and only if `f y ≠ 0` for all `y < b`. -/
theorem boundedMinZero_eq_self_iff {b : ℕ} {f : ℕ → ℕ} :
    boundedMinZero b f = b ↔ ∀ y < b, f y ≠ 0 := by
  have := boundedMinZero_le b f
  rw [show (boundedMinZero b f = b) ↔ ¬ boundedMinZero b f < b by omega, boundedMinZero_lt_iff]
  push Not; rfl

/-- Whenever `boundedMinZero b f < b`, it evaluates `f` to `0` and minimizes the index. -/
theorem boundedMinZero_spec_of_lt {b : ℕ} {f : ℕ → ℕ} (h : boundedMinZero b f < b) :
    f (boundedMinZero b f) = 0 ∧ ∀ z < boundedMinZero b f, f z ≠ 0 := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [boundedMinZero_succ] at h ⊢; split_ifs at h ⊢ with hlt hfb
    · exact ih hlt
    · exact ⟨hfb, boundedMinZero_eq_self_iff.1 (le_antisymm (boundedMinZero_le b f) (not_lt.1 hlt))⟩
    · omega

/-- For `y < b`, `boundedMinZero b f = y` holds iff `f y = 0` and `f z ≠ 0` for all `z < y`. -/
theorem boundedMinZero_eq_iff_of_lt {b y : ℕ} {f : ℕ → ℕ} (hy : y < b) :
    boundedMinZero b f = y ↔ f y = 0 ∧ ∀ z < y, f z ≠ 0 := by
  refine ⟨by rintro rfl; exact boundedMinZero_spec_of_lt hy, fun ⟨hfy, hmin⟩ ↦ ?_⟩
  obtain ⟨hf0, hmin0⟩ := boundedMinZero_spec_of_lt (boundedMinZero_lt_iff.2 ⟨y, hy, hfy⟩)
  rcases lt_trichotomy (boundedMinZero b f) y with h1 | h1 | h1
  · exact absurd hf0 (hmin _ h1)
  · exact h1
  · exact absurd hfy (hmin0 _ h1)

/-- `boundedMinZero b f` agrees with `(List.range b).findIdx (fun y ↦ f y == 0)`. -/
theorem boundedMinZero_eq_findIdx_range (b : ℕ) (f : ℕ → ℕ) :
    boundedMinZero b f = (List.range b).findIdx fun y ↦ f y == 0 := by
  by_cases h : ∃ y < b, f y = 0
  · have hlt := boundedMinZero_lt_iff.2 h
    obtain ⟨hf0, hmin0⟩ := boundedMinZero_spec_of_lt hlt
    symm; rw [List.findIdx_eq (by simpa using hlt)]
    exact ⟨by simp [List.getElem_range, hf0], fun j hj ↦ by simp [List.getElem_range, hmin0 j hj]⟩
  · push Not at h; rw [boundedMinZero_eq_self_iff.2 h]; symm
    nth_rw 2 [(List.length_range (n := b)).symm]
    rw [List.findIdx_eq_length]; intro x hx; simp [h x (List.mem_range.1 hx)]

end Nat

end
