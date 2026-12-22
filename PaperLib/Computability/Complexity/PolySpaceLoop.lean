module

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialHierarchy
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Polynomial-Space Bounded-Memory While-Loop Combinators

Formalizes deterministic bounded-memory `while`-loop trajectories (`Computability.whileState`),
least halting-time predicates (`Computability.WhileHaltsAt`), list and Boolean `while`-loop
evaluators (`Computability.evalWhileList`, `Computability.evalWhileBool`), and closure of
`Computability.ComputableInPolySpace` and `Computability.InPSPACE` under arbitrary-time,
polynomially space-bounded `while` loops over multi-stack Turing machines (`Turing.FinTM2`),
together with an explicit exponential-time ($2^n - 1$ iterations), linear-space $n$-bit binary
counter benchmark under standard Lean axioms.

## Main declarations

- **Pure `while`-loop semantics**: `Computability.whileState`, `Computability.WhileHaltsAt`,
  `Computability.WhileHaltsAt.unique`, `Computability.whileHaltsAt_find`,
  `Computability.evalWhileList`, `Computability.evalWhileList_of_whileHaltsAt`,
  `Computability.evalWhileList_eq_of_init`, `Computability.evalWhileList_unfold`,
  `Computability.whileHaltsAt_of_measure`, `Computability.evalWhileBool`,
  `Computability.evalWhileBool_of_whileHaltsAt`.
- **Polynomial-space combinators and loop closure**: `Computability.ComputableInPolySpace.of_eq`,
  `Computability.ComputableInPolySpace.evalWhileList`,
  `Computability.ComputableInPolySpace.evalWhileBool`, `Computability.InPSPACE.of_boundedWhile`.
- **Exponential-time binary counter benchmark**: `Computability.incBits`,
  `Computability.natToBits`, `Computability.binaryCounterInit`,
  `Computability.binaryCounterStep`, `Computability.whileHaltsAt_binaryCounter`,
  `Computability.evalWhileBool_binaryCounter`,
  `Computability.computableInPolySpace_binaryCounter`,
  `Computability.exists_expTime_whileLoop_computableInPolySpace`.

## References

* Tim S. Lyon, Omar Y. A. A. Taher, *Optimizing Proof-Search via Linearization for Gödel-Löb
  Logic with Tree-Hypersequents*, arXiv:2606.03484 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Pure Mathematical `while`-Loop Trajectory and Evaluator -/

namespace Computability

section PureWhile

variable {α : Type*}

/-- Iterative state trajectory of a `while` loop `(init, step)` on input `x`, interpreting the tail
of `step (x, s)` as the next state whenever the loop continues. -/
def whileState (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => (step (x, whileState init step x k)).tail

/-- Definitional unfolding of `Computability.whileState`. -/
lemma whileState_def (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) (k : ℕ) :
    whileState init step x k =
      match k with
      | 0 => init x
      | m + 1 => (step (x, whileState init step x m)).tail := by
  cases k <;> rfl

/-- Initial state of `Computability.whileState` at iteration `0`. -/
@[simp, grind =]
lemma whileState_zero (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) :
    whileState init step x 0 = init x := by rfl

/-- Step recurrence of `Computability.whileState` at iteration `k + 1`. -/
@[simp, grind =]
lemma whileState_succ (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) (k : ℕ) :
    whileState init step x (k + 1) = (step (x, whileState init step x k)).tail := by rfl

/-- Congruence of `whileState` when `init₁ x = init₂ x`. -/
lemma whileState_congr_init {init₁ init₂ : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} (h : init₁ x = init₂ x) (k : ℕ) :
    whileState init₁ step x k = whileState init₂ step x k := by
  induction k with
  | zero => exact h
  | succ k ih => simp [ih]

/-- One-step shift law for `whileState`: iteration `k + 1` from `init` equals iteration `k` from
the one-step successor state `(step (x, init x)).tail`. -/
lemma whileState_succ_eq_shift (init : α → List Bool) (step : α × List Bool → List Bool)
    (x : α) (k : ℕ) :
    whileState init step x (k + 1) =
      whileState (fun y ↦ (step (y, init y)).tail) step x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [whileState_succ (k := k + 1), ih, whileState_succ]

/-- Addition law for `whileState` along `m + k` iterations. -/
lemma whileState_add (init : α → List Bool) (step : α × List Bool → List Bool)
    (x : α) (m k : ℕ) :
    whileState init step x (m + k) = whileState (fun y ↦ whileState init step y m) step x k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, whileState_succ, ih, whileState_succ]

/-- Exact least halting-time predicate: `step` first emits head bit `true` at iteration `t`, and
never emits head bit `true` at any earlier iteration `k < t`. -/
def WhileHaltsAt (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) (t : ℕ) :
    Prop :=
  (step (x, whileState init step x t)).head? = some true ∧
    ∀ k < t, (step (x, whileState init step x k)).head? ≠ some true

/-- Definitional unfolding of `Computability.WhileHaltsAt`. -/
lemma whileHaltsAt_def (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) (t : ℕ) :
    WhileHaltsAt init step x t =
      ((step (x, whileState init step x t)).head? = some true ∧
        ∀ k < t, (step (x, whileState init step x k)).head? ≠ some true) := by rfl

/-- Equivalence characterization of `Computability.WhileHaltsAt`. -/
@[simp, grind =]
lemma whileHaltsAt_iff {init : α → List Bool} {step : α × List Bool → List Bool} {x : α} {t : ℕ} :
    WhileHaltsAt init step x t ↔
      (step (x, whileState init step x t)).head? = some true ∧
        ∀ k < t, (step (x, whileState init step x k)).head? ≠ some true := Iff.rfl

/-- Uniqueness of the halting iteration `t` for `WhileHaltsAt`. -/
theorem WhileHaltsAt.unique {init : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} {t₁ t₂ : ℕ} (h₁ : WhileHaltsAt init step x t₁) (h₂ : WhileHaltsAt init step x t₂) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd h₁.1 (h₂.2 t₁ hlt)
  · rfl
  · exact absurd h₂.1 (h₁.2 t₂ hgt)

/-- Existence of the least halting step `Nat.find h` satisfying `WhileHaltsAt` whenever `step`
eventually emits head bit `true`. -/
theorem whileHaltsAt_find {init : α → List Bool} {step : α × List Bool → List Bool} {x : α}
    (h : ∃ t, (step (x, whileState init step x t)).head? = some true) :
    WhileHaltsAt init step x (Nat.find h) :=
  ⟨Nat.find_spec h, fun _ hk ↦ Nat.find_min h hk⟩

/-- Equivalence between eventual halting and existence of a `WhileHaltsAt` witness. -/
theorem exists_whileHaltsAt_iff {init : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} :
    (∃ t, WhileHaltsAt init step x t) ↔
      ∃ t, (step (x, whileState init step x t)).head? = some true :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.1⟩, fun h ↦ ⟨Nat.find h, whileHaltsAt_find h⟩⟩

/-- Congruence of `WhileHaltsAt` when `init₁ x = init₂ x`. -/
lemma whileHaltsAt_congr_init {init₁ init₂ : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} {t : ℕ} (h : init₁ x = init₂ x) :
    WhileHaltsAt init₁ step x t ↔ WhileHaltsAt init₂ step x t := by
  simp only [whileHaltsAt_iff, whileState_congr_init h]

/-- Halting at step `0` holds iff `step (x, init x)` has head `some true`. -/
@[grind =]
lemma whileHaltsAt_zero_iff {init : α → List Bool} {step : α × List Bool → List Bool} {x : α} :
    WhileHaltsAt init step x 0 ↔ (step (x, init x)).head? = some true := by
  simp [WhileHaltsAt]

/-- Halting at step `t + 1` holds iff `step (x, init x)` does not halt and the shifted loop halts
at step `t`. -/
lemma whileHaltsAt_succ_iff {init : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} {t : ℕ} :
    WhileHaltsAt init step x (t + 1) ↔
      (step (x, init x)).head? ≠ some true ∧
        WhileHaltsAt (fun y ↦ (step (y, init y)).tail) step x t := by
  simp only [whileHaltsAt_iff, whileState_succ_eq_shift]
  refine ⟨fun ⟨ht, hlt⟩ ↦ ⟨hlt 0 (Nat.zero_lt_succ t), ht, fun k hk ↦ ?_⟩,
    fun ⟨h0, ht, hlt⟩ ↦ ⟨ht, fun k hk ↦ ?_⟩⟩
  · simpa only [whileState_succ_eq_shift] using hlt (k + 1) (Nat.succ_lt_succ hk)
  · cases k with
    | zero => exact h0
    | succ k =>
      simpa only [whileState_succ_eq_shift] using hlt k (Nat.lt_of_succ_lt_succ hk)

/-- Pure `while`-loop list evaluator: returns the tail of `step (x, whileState init step x t)` at
the least halting iteration `t` when such a `t` exists, and `[]` if the loop diverges. -/
noncomputable def evalWhileList (init : α → List Bool) (step : α × List Bool → List Bool)
    (x : α) : List Bool := by
  classical
  exact if h : ∃ t, (step (x, whileState init step x t)).head? = some true then
    (step (x, whileState init step x (Nat.find h))).tail
  else []

/-- Definitional unfolding of `Computability.evalWhileList`. -/
lemma evalWhileList_def (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) :
    evalWhileList init step x = by
      classical
      exact if h : ∃ t, (step (x, whileState init step x t)).head? = some true then
        (step (x, whileState init step x (Nat.find h))).tail
      else [] := by rfl

/-- Exact evaluation of `evalWhileList` at any `WhileHaltsAt` witness `t`. -/
theorem evalWhileList_of_whileHaltsAt {init : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} {t : ℕ} (ht : WhileHaltsAt init step x t) :
    evalWhileList init step x = (step (x, whileState init step x t)).tail := by
  classical
  rw [evalWhileList_def]
  split_ifs with hex
  · have hfind : WhileHaltsAt init step x (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun _ hk ↦ Nat.find_min hex hk⟩
    rw [hfind.unique ht]
  · exact (hex ⟨t, ht.1⟩).elim

/-- Diverging `while` loops evaluate to `[]` under `evalWhileList`. -/
theorem evalWhileList_eq_nil_of_forall_ne {init : α → List Bool}
    {step : α × List Bool → List Bool} {x : α}
    (hdiv : ∀ t, (step (x, whileState init step x t)).head? ≠ some true) :
    evalWhileList init step x = [] := by
  classical
  rw [evalWhileList_def]
  split_ifs with hex
  · rcases hex with ⟨t, ht⟩; exact (hdiv t ht).elim
  · rfl

/-- Initial-state congruence for `evalWhileList` when `init₁ x = init₂ x`. -/
theorem evalWhileList_eq_of_init {init₁ init₂ : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} (h : init₁ x = init₂ x) :
    evalWhileList init₁ step x = evalWhileList init₂ step x := by
  by_cases hex : ∃ t, WhileHaltsAt init₁ step x t
  · rcases hex with ⟨t, ht⟩
    have ht₂ : WhileHaltsAt init₂ step x t := (whileHaltsAt_congr_init h).mp ht
    rw [evalWhileList_of_whileHaltsAt ht, evalWhileList_of_whileHaltsAt ht₂,
      whileState_congr_init h]
  · have hdiv₁ : ∀ t, (step (x, whileState init₁ step x t)).head? ≠ some true :=
      fun t ht ↦ hex (exists_whileHaltsAt_iff.mpr ⟨t, ht⟩)
    have hdiv₂ : ∀ t, (step (x, whileState init₂ step x t)).head? ≠ some true := by
      intro t; rw [← whileState_congr_init h]; exact hdiv₁ t
    rw [evalWhileList_eq_nil_of_forall_ne hdiv₁, evalWhileList_eq_nil_of_forall_ne hdiv₂]

/-- One-step recursive unfolding of `evalWhileList`. -/
theorem evalWhileList_unfold (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) :
    evalWhileList init step x =
      if (step (x, init x)).head? = some true then (step (x, init x)).tail
      else evalWhileList (fun y ↦ (step (y, init y)).tail) step x := by
  split_ifs with h0
  · exact evalWhileList_of_whileHaltsAt (whileHaltsAt_zero_iff.mpr h0)
  · by_cases hex : ∃ t, WhileHaltsAt (fun y ↦ (step (y, init y)).tail) step x t
    · rcases hex with ⟨t, ht⟩
      have ht1 : WhileHaltsAt init step x (t + 1) := whileHaltsAt_succ_iff.mpr ⟨h0, ht⟩
      rw [evalWhileList_of_whileHaltsAt ht1, evalWhileList_of_whileHaltsAt ht,
        whileState_succ_eq_shift]
    · have hdiv' : ∀ t,
          (step (x, whileState (fun y ↦ (step (y, init y)).tail) step x t)).head? ≠ some true :=
        fun t ht ↦ hex (exists_whileHaltsAt_iff.mpr ⟨t, ht⟩)
      have hdiv : ∀ t, (step (x, whileState init step x t)).head? ≠ some true := fun t ↦ by
        cases t with
        | zero => exact h0
        | succ t => rw [whileState_succ_eq_shift]; exact hdiv' t
      rw [evalWhileList_eq_nil_of_forall_ne hdiv, evalWhileList_eq_nil_of_forall_ne hdiv']

/-- Invariant-and-variant specification principle for `while` loops: if an invariant `Inv` holds on
`init x` and every non-halting transition preserves `Inv` while strictly decreasing a natural-number
ranking measure `μ`, then the loop halts within `μ (init x)` steps with `Inv` holding at every
visited state and returns `out`. -/
theorem whileHaltsAt_of_measure {init : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} {Inv : List Bool → Prop} {μ : List Bool → ℕ} {out : List Bool}
    (h₀ : Inv (init x))
    (hstep : ∀ s, Inv s →
      if (step (x, s)).head? = some true then (step (x, s)).tail = out
      else Inv (step (x, s)).tail ∧ μ (step (x, s)).tail < μ s) :
    ∃ t ≤ μ (init x), WhileHaltsAt init step x t ∧
      (∀ k ≤ t, Inv (whileState init step x k)) ∧ evalWhileList init step x = out := by
  suffices ∀ (m : ℕ) (init' : α → List Bool), μ (init' x) ≤ m → Inv (init' x) →
      ∃ t ≤ μ (init' x), WhileHaltsAt init' step x t ∧
        (∀ k ≤ t, Inv (whileState init' step x k)) ∧ evalWhileList init' step x = out from
    this (μ (init x)) init le_rfl h₀
  intro m
  induction m with
  | zero =>
    intro init' hm hinv
    have hs := hstep (init' x) hinv
    split_ifs at hs with hh
    · have ht0 : WhileHaltsAt init' step x 0 := whileHaltsAt_zero_iff.mpr hh
      exact ⟨0, Nat.zero_le _, ht0,
        fun k hk ↦ by obtain rfl := Nat.eq_zero_of_le_zero hk; exact hinv,
        (evalWhileList_of_whileHaltsAt ht0).trans hs⟩
    · omega
  | succ m ih =>
    intro init' hm hinv
    have hs := hstep (init' x) hinv
    split_ifs at hs with hh
    · have ht0 : WhileHaltsAt init' step x 0 := whileHaltsAt_zero_iff.mpr hh
      exact ⟨0, Nat.zero_le _, ht0,
        fun k hk ↦ by obtain rfl := Nat.eq_zero_of_le_zero hk; exact hinv,
        (evalWhileList_of_whileHaltsAt ht0).trans hs⟩
    · rcases hs with ⟨hinv1, hlt⟩
      let nextInit : α → List Bool := fun y ↦ (step (y, init' y)).tail
      rcases ih nextInit (by dsimp only [nextInit]; omega) hinv1 with ⟨t, htμ, ht, hall, hout⟩
      have ht1 : WhileHaltsAt init' step x (t + 1) := whileHaltsAt_succ_iff.mpr ⟨hh, ht⟩
      refine ⟨t + 1, by dsimp only [nextInit] at htμ; omega, ht1, fun k hk ↦ ?_, ?_⟩
      · cases k with
        | zero => exact hinv
        | succ k =>
          rw [whileState_succ_eq_shift]; exact hall k (Nat.le_of_succ_le_succ hk)
      · rw [evalWhileList_unfold]
        split_ifs
        exact hout

/-- Pure `while`-loop Boolean evaluator, reading the head bit of `evalWhileList` (defaulting to
`false`). -/
noncomputable def evalWhileBool (init : α → List Bool) (step : α × List Bool → List Bool)
    (x : α) : Bool :=
  (evalWhileList init step x).headD false

/-- Definitional unfolding of `Computability.evalWhileBool`. -/
lemma evalWhileBool_def (init : α → List Bool) (step : α × List Bool → List Bool) (x : α) :
    evalWhileBool init step x = (evalWhileList init step x).headD false := by rfl

/-- Exact evaluation of `evalWhileBool` at any `WhileHaltsAt` witness `t`. -/
theorem evalWhileBool_of_whileHaltsAt {init : α → List Bool} {step : α × List Bool → List Bool}
    {x : α} {t : ℕ} (ht : WhileHaltsAt init step x t) :
    evalWhileBool init step x = ((step (x, whileState init step x t)).tail).headD false := by
  rw [evalWhileBool_def, evalWhileList_of_whileHaltsAt ht]

end PureWhile
end Computability

/-! ### 2. Multi-Stack Space-Bounded Machine Helpers and `while`-Loop Simulation -/

namespace Turing

open Computability StateTransition

section SpacePrimitives

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
  {M : Λ → TM2.Stmt Γ Λ σ}

private def moveStmt (kSrc kDst : K) (f : Γ kSrc → Γ kDst) (dflt : Option (Γ kDst))
    (getO : σ → Option (Γ kDst)) (setO : Option (Γ kDst) → σ) (lSelf lDone : Λ) :
    TM2.Stmt Γ Λ σ :=
  match dflt with
  | none => .load (fun _ ↦ setO none) (.goto fun _ ↦ lDone)
  | some d => .pop kSrc (fun _ o ↦ setO (o.map f))
      (.branch (fun s ↦ (getO s).isSome)
        (.push kDst (fun s ↦ (getO s).getD d) (.load (fun _ ↦ setO none) (.goto fun _ ↦ lSelf)))
        (.load (fun _ ↦ setO none) (.goto fun _ ↦ lDone)))

private def clearStmt (kSrc : K) (getB : σ → Bool) (setB : Bool → σ) (v₀ : σ)
    (lSelf lDone : Λ) : TM2.Stmt Γ Λ σ :=
  .pop kSrc (fun _ o ↦ setB o.isSome)
    (.branch getB (.load (fun _ ↦ v₀) (.goto fun _ ↦ lSelf))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ lDone)))

private lemma reachesInSpace_clear (kSrc : K) (getB : σ → Bool) (setB : Bool → σ) (v₀ : σ)
    (hgb : ∀ b, getB (setB b) = b) (lSelf lDone : Λ)
    (hM : M lSelf = clearStmt kSrc getB setB v₀ lSelf lDone)
    (S : ∀ k, List (Γ k)) {B : ℕ} (hB : (∑ k : K, (S k).length) ≤ B) :
    ReachesInSpace M ⟨some lSelf, v₀, S⟩ ⟨some lDone, v₀, Function.update S kSrc []⟩ B := by
  generalize hu : S kSrc = u
  induction u generalizing S with
  | nil =>
    have heq : Function.update S kSrc [] = S := funext fun k ↦ by
      by_cases hk : k = kSrc <;> [ (subst hk; simp [hu]); simp [hk] ]
    rw [heq]; refine ReachesInSpace.step hB ?_ (ReachesInSpace.refl hB)
    change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
    simp only [clearStmt, TM2.stepAux, hu, List.head?_nil, Option.isSome_none, hgb,
      Bool.cond_false, List.tail_nil]
    exact congrArg some (cfg_ext rfl rfl fun k ↦ by
      by_cases hk : k = kSrc <;> [ (subst hk; simp [hu]); simp [hk] ])
  | cons x xs ih =>
    let S' := Function.update S kSrc xs
    have hS' : (∑ k : K, (S' k).length) ≤ B := by
      have h1 := sum_length_update S kSrc xs; rw [hu, List.length_cons] at h1
      dsimp only [S']; omega
    have hupd : Function.update S' kSrc [] = Function.update S kSrc [] := by simp [S']
    rw [← hupd]
    refine ReachesInSpace.step hB ?_ (ih S' hS' (by simp [S']))
    change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
    simp [clearStmt, TM2.stepAux, hu, hgb, S']

private def dupStmt (kSrc kDst₁ kDst₂ : K) (f₁ : Γ kSrc → Γ kDst₁) (f₂ : Γ kSrc → Γ kDst₂)
    (d₁ : Option (Γ kDst₁)) (d₂ : Option (Γ kDst₂))
    (getO : σ → Option (Γ kSrc)) (setO : Option (Γ kSrc) → σ) (lSelf lDone : Λ) :
    TM2.Stmt Γ Λ σ :=
  match d₁, d₂ with
  | some x₁, some x₂ =>
    .pop kSrc (fun _ o ↦ setO o)
      (.branch (fun s ↦ (getO s).isSome)
        (.push kDst₁ (fun s ↦ ((getO s).map f₁).getD x₁)
          (.push kDst₂ (fun s ↦ ((getO s).map f₂).getD x₂)
            (.load (fun _ ↦ setO none) (.goto fun _ ↦ lSelf))))
        (.load (fun _ ↦ setO none) (.goto fun _ ↦ lDone)))
  | _, _ => .load (fun _ ↦ setO none) (.goto fun _ ↦ lDone)

private lemma reachesInSpace_dup (kSrc kDst₁ kDst₂ : K)
    (h01 : kSrc ≠ kDst₁) (h02 : kSrc ≠ kDst₂) (h12 : kDst₁ ≠ kDst₂)
    (f₁ : Γ kSrc → Γ kDst₁) (f₂ : Γ kSrc → Γ kDst₂)
    (d₁ : Option (Γ kDst₁)) (hd₁ : Nonempty (Γ kDst₁) → d₁.isSome = true)
    (d₂ : Option (Γ kDst₂)) (hd₂ : Nonempty (Γ kDst₂) → d₂.isSome = true)
    (getO : σ → Option (Γ kSrc)) (setO : Option (Γ kSrc) → σ) (hgs : ∀ o, getO (setO o) = o)
    (lSelf lDone : Λ)
    (hM : M lSelf = dupStmt kSrc kDst₁ kDst₂ f₁ f₂ d₁ d₂ getO setO lSelf lDone)
    (S : ∀ k, List (Γ k)) {B : ℕ}
    (hB : (∑ k : K, (S k).length) + (S kSrc).length ≤ B) :
    ReachesInSpace M ⟨some lSelf, setO none, S⟩
      ⟨some lDone, setO none,
        Function.update
          (Function.update (Function.update S kSrc []) kDst₁
            ((S kSrc).reverse.map f₁ ++ S kDst₁))
          kDst₂ ((S kSrc).reverse.map f₂ ++ S kDst₂)⟩ B := by
  have heq_nil : ∀ (T : ∀ k, List (Γ k)), T kSrc = [] →
      Function.update
        (Function.update (Function.update T kSrc []) kDst₁
          ((T kSrc).reverse.map f₁ ++ T kDst₁))
        kDst₂ ((T kSrc).reverse.map f₂ ++ T kDst₂) = T := fun T hT ↦ funext fun k ↦ by
    by_cases hk2 : k = kDst₂
    · subst hk2; simp [hT]
    · rw [Function.update_of_ne hk2]
      by_cases hk1 : k = kDst₁
      · subst hk1; simp [hT]
      · rw [Function.update_of_ne hk1]
        by_cases hk0 : k = kSrc <;> [ (subst hk0; simp [hT]); simp [hk0] ]
  rcases hopt₁ : d₁ with _ | x₁
  · have hB0 : (∑ k : K, (S k).length) ≤ B := by omega
    have hnil : S kSrc = [] := by
      cases h : S kSrc with
      | nil => rfl
      | cons a _ => have := hd₁ ⟨f₁ a⟩; rw [hopt₁] at this; cases this
    rw [heq_nil S hnil]; refine ReachesInSpace.step hB0 ?_ (ReachesInSpace.refl hB0)
    change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]; simp [dupStmt, hopt₁, TM2.stepAux]
  · rcases hopt₂ : d₂ with _ | x₂
    · have hB0 : (∑ k : K, (S k).length) ≤ B := by omega
      have hnil : S kSrc = [] := by
        cases h : S kSrc with
        | nil => rfl
        | cons a _ => have := hd₂ ⟨f₂ a⟩; rw [hopt₂] at this; cases this
      rw [heq_nil S hnil]; refine ReachesInSpace.step hB0 ?_ (ReachesInSpace.refl hB0)
      change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
      simp [dupStmt, hopt₁, hopt₂, TM2.stepAux]
    · generalize hu : S kSrc = u
      induction u generalizing S with
      | nil =>
        have hB0 : (∑ k : K, (S k).length) ≤ B := by omega
        have hnil := heq_nil S hu; rw [hu] at hnil; rw [hnil]
        refine ReachesInSpace.step hB0 ?_ (ReachesInSpace.refl hB0)
        change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
        simp only [dupStmt, hopt₁, hopt₂, TM2.stepAux, hu, List.head?_nil, hgs, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        exact congrArg some (cfg_ext rfl rfl fun k ↦ by
          by_cases hk : k = kSrc <;> [ (subst hk; simp [hu]); simp [hk] ])
      | cons a as ih =>
        have hB0 : (∑ k : K, (S k).length) ≤ B := by omega
        let S₁ := Function.update S kSrc as
        let S₂ := Function.update S₁ kDst₁ (f₁ a :: S kDst₁)
        let S' := Function.update S₂ kDst₂ (f₂ a :: S kDst₂)
        have hS'B : (∑ k : K, (S' k).length) + (S' kSrc).length ≤ B := by
          have h1 := sum_length_update S kSrc as; rw [hu, List.length_cons] at h1
          have h2 := sum_length_update S₁ kDst₁ (f₁ a :: S kDst₁)
          rw [show S₁ kDst₁ = S kDst₁ by simp [S₁, h01.symm], List.length_cons] at h2
          have h3 := sum_length_update S₂ kDst₂ (f₂ a :: S kDst₂)
          rw [show S₂ kDst₂ = S kDst₂ by simp [S₂, S₁, h02.symm, h12.symm], List.length_cons] at h3
          have h4 : S' kSrc = as := by simp [S', S₂, S₁, h01, h02]
          rw [hu, List.length_cons] at hB; rw [h4]; dsimp only [S', S₂, S₁] at *; omega
        have hfin : Function.update
            (Function.update (Function.update S' kSrc []) kDst₁
              (as.reverse.map f₁ ++ S' kDst₁))
            kDst₂ (as.reverse.map f₂ ++ S' kDst₂) =
            Function.update
              (Function.update (Function.update S kSrc []) kDst₁
                ((a :: as).reverse.map f₁ ++ S kDst₁))
              kDst₂ ((a :: as).reverse.map f₂ ++ S kDst₂) := funext fun k ↦ by
          by_cases hk2 : k = kDst₂
          · subst hk2; simp [S', S₂, S₁, List.reverse_cons, List.map_append]
          · rw [Function.update_of_ne hk2, Function.update_of_ne hk2]
            by_cases hk1 : k = kDst₁
            · subst hk1; simp [S', S₂, S₁, hk2, List.reverse_cons, List.map_append]
            · rw [Function.update_of_ne hk1, Function.update_of_ne hk1]
              by_cases hk0 : k = kSrc
              · subst hk0; simp
              · simp [S', S₂, S₁, hk0, hk1, hk2]
        rw [← hfin]
        refine ReachesInSpace.step hB0 ?_ (ih S' hS'B (by simp [S', S₂, S₁, h01, h02]))
        change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
        simp only [dupStmt, hopt₁, hopt₂, TM2.stepAux, hu, List.head?_cons, hgs, Option.isSome_some,
          Option.map_some, Option.getD_some, Bool.cond_true, List.tail_cons]
        exact congrArg some (cfg_ext rfl rfl fun k ↦ by
          dsimp only [S', S₂, S₁]
          by_cases hk2 : k = kDst₂
          · subst hk2; simp [h02.symm, h12.symm]
          · rw [Function.update_of_ne hk2, Function.update_of_ne hk2]
            by_cases hk1 : k = kDst₁
            · subst hk1; simp [h01.symm]
            · rw [Function.update_of_ne hk1, Function.update_of_ne hk1])

end SpacePrimitives

section WhileLoopMachine

private abbrev WLK (tmI tmS : FinTM2) := (tmI.K ⊕ tmS.K) ⊕ Fin 4

private abbrev WLΛ (tmI tmS : FinTM2) := (tmI.Λ ⊕ tmS.Λ) ⊕ Fin 13

private abbrev WLΓ (αΓ : Type) (tmI tmS : FinTM2) : WLK tmI tmS → Type
  | .inl (.inl k) => tmI.Γ k
  | .inl (.inr k) => tmS.Γ k
  | .inr 0 | .inr 1 => αΓ
  | .inr 2 | .inr 3 => Bool

private abbrev WLσ (αΓ : Type) (tmI tmS : FinTM2) :=
  tmI.σ × tmS.σ × Option (αΓ ⊕ Bool)

private def whileLoopProg {αΓ : Type} (tmI tmS : FinTM2)
    (eI₀ : tmI.Γ tmI.k₀ ≃ αΓ) (eI₁ : tmI.Γ tmI.k₁ ≃ Bool)
    (eS₀ : tmS.Γ tmS.k₀ ≃ αΓ ⊕ Bool) (eS₁ : tmS.Γ tmS.k₁ ≃ Bool) (aOpt : Option αΓ) :
    WLΛ tmI tmS → TM2.Stmt (WLΓ αΓ tmI tmS) (WLΛ tmI tmS) (WLσ αΓ tmI tmS) :=
  let v₀ : WLσ αΓ tmI tmS := (tmI.initialState, tmS.initialState, none)
  let getAB (s : WLσ αΓ tmI tmS) : Option (αΓ ⊕ Bool) := s.2.2
  let setAB (o : Option (αΓ ⊕ Bool)) : WLσ αΓ tmI tmS := (tmI.initialState, tmS.initialState, o)
  let getA (s : WLσ αΓ tmI tmS) : Option αΓ :=
    match s.2.2 with | some (.inl a) => some a | _ => none
  let setA (o : Option αΓ) : WLσ αΓ tmI tmS := setAB (o.map Sum.inl)
  let getB (s : WLσ αΓ tmI tmS) : Option Bool :=
    match s.2.2 with | some (.inr b) => some b | _ => none
  let setB (o : Option Bool) : WLσ αΓ tmI tmS := setAB (o.map Sum.inr)
  let getS0 (s : WLσ αΓ tmI tmS) : Option (tmS.Γ tmS.k₀) := (getAB s).map eS₀.invFun
  let setS0 (o : Option (tmS.Γ tmS.k₀)) : WLσ αΓ tmI tmS := setAB (o.map eS₀)
  fun
  | .inr 0 => moveStmt (.inr 0) (.inr 1) id aOpt getA setA (.inr 0) (.inr 1)
  | .inr 1 =>
    dupStmt (.inr 1) (.inr 0) (.inl (.inl tmI.k₀)) id eI₀.invFun
      aOpt (aOpt.map eI₀.invFun) getA setA (.inr 1) (.inr 2)
  | .inr 2 => moveStmt (.inr 0) (.inr 1) id aOpt getA setA (.inr 2) (.inl (.inl tmI.main))
  | .inl (.inl l) =>
    liftStmt (.inl ∘ .inl) (.inl ∘ .inl) (some (.inr 3)) (fun s ↦ s.1) (fun s v ↦ (v, s.2))
      (tmI.m l)
  | .inr 3 => moveStmt (.inl (.inl tmI.k₁)) (.inr 2) eI₁ (some false) getB setB (.inr 3) (.inr 4)
  | .inr 4 =>
    moveStmt (.inr 2) (.inl (.inr tmS.k₀)) (fun b ↦ eS₀.invFun (.inr b))
      (some (eS₀.invFun (.inr false))) getS0 setS0 (.inr 4) (.inr 5)
  | .inr 5 =>
    dupStmt (.inr 1) (.inr 0) (.inl (.inr tmS.k₀)) id (fun a ↦ eS₀.invFun (.inl a))
      aOpt (some (eS₀.invFun (.inr false))) getA setA (.inr 5) (.inr 6)
  | .inr 6 => moveStmt (.inr 0) (.inr 1) id aOpt getA setA (.inr 6) (.inl (.inr tmS.main))
  | .inl (.inr l) =>
    liftStmt (.inl ∘ .inr) (.inl ∘ .inr) (some (.inr 7)) (fun s ↦ s.2.1)
      (fun s v ↦ (s.1, v, s.2.2)) (tmS.m l)
  | .inr 7 =>
    .pop (.inl (.inr tmS.k₁)) (fun _ o ↦ setB (o.map eS₁))
      (.branch (fun s ↦ getB s == some true)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 8))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 9)))
  | .inr 8 => moveStmt (.inl (.inr tmS.k₁)) (.inr 2) eS₁ (some false) getB setB (.inr 8) (.inr 10)
  | .inr 9 => moveStmt (.inl (.inr tmS.k₁)) (.inr 2) eS₁ (some false) getB setB (.inr 9) (.inr 4)
  | .inr 10 =>
    clearStmt (.inr 1) (fun s ↦ getB s == some true) (fun b ↦ setB (some b)) v₀ (.inr 10) (.inr 11)
  | .inr 11 => moveStmt (.inr 2) (.inr 3) id (some false) getB setB (.inr 11) (.inr 12)
  | .inr 12 => .halt

private def wlCfg {αΓ : Type} (tmI tmS : FinTM2) (l : Option (WLΛ tmI tmS))
    (kI : ∀ k, List (tmI.Γ k)) (kS : ∀ k, List (tmS.Γ k))
    (s0 s1 : List αΓ) (s2 s3 : List Bool) :
    TM2.Cfg (WLΓ αΓ tmI tmS) (WLΛ tmI tmS) (WLσ αΓ tmI tmS) :=
  ⟨l, (tmI.initialState, tmS.initialState, none), fun
    | .inl (.inl k) => kI k | .inl (.inr k) => kS k
    | .inr 0 => s0 | .inr 1 => s1 | .inr 2 => s2 | .inr 3 => s3⟩

private lemma wlCfg_sp {αΓ : Type} (tmI tmS : FinTM2)
    (l : Option (WLΛ tmI tmS)) (kI : ∀ k, List (tmI.Γ k)) (kS : ∀ k, List (tmS.Γ k))
    (s0 s1 : List αΓ) (s2 s3 : List Bool) :
    (let _ := tmI.kFin; let _ := tmS.kFin; (wlCfg tmI tmS l kI kS s0 s1 s2 s3).totalSpace) =
      (let _ := tmI.kFin; ∑ k, (kI k).length) + (let _ := tmS.kFin; ∑ k, (kS k).length) +
        s0.length + s1.length + s2.length + s3.length := by
  let _ := tmI.kFin; let _ := tmS.kFin
  simp only [TM2.Cfg.totalSpace_def, wlCfg, Fintype.sum_sum_type, Fin.sum_univ_four]; omega

private lemma sum_update_empty {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (k₀ : K) (u : List (Γ k₀)) :
    (∑ k : K, (Function.update (fun _ ↦ []) k₀ u k).length) = u.length := by
  have h := sum_length_update (fun k : K ↦ ([] : List (Γ k))) k₀ u
  simp only [List.length_nil, Finset.sum_const_zero, Nat.add_zero, Nat.zero_add] at h
  exact h

private lemma whileLoop_init {α αΓ : Type} {ea : α → List αΓ} {init : α → List Bool}
    (tmI tmS : FinTM2) (eI₀ : tmI.Γ tmI.k₀ ≃ αΓ) (eI₁ : tmI.Γ tmI.k₁ ≃ Bool)
    (eS₀ : tmS.Γ tmS.k₀ ≃ αΓ ⊕ Bool) (eS₁ : tmS.Γ tmS.k₁ ≃ Bool)
    (aOpt : Option αΓ) (haOpt : Nonempty αΓ → aOpt.isSome = true) (pInit : Polynomial ℕ)
    (hOutI : ∀ a, TM2OutputsInSpace tmI ((ea a).map eI₀.invFun)
      (some ((init a).map eI₁.invFun)) (pInit.eval (ea a).length))
    (x : α) (Smax : ℕ) (hS : 2 * (ea x).length + pInit.eval (ea x).length ≤ Smax) :
    let _ := tmI.kDecidableEq; let _ := tmS.kDecidableEq
    let _ := tmI.kFin; let _ := tmS.kFin
    ReachesInSpace (whileLoopProg tmI tmS eI₀ eI₁ eS₀ eS₁ aOpt)
      (wlCfg tmI tmS (some (.inr 0)) (fun _ ↦ []) (fun _ ↦ []) (ea x) [] [] [])
      (wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] (ea x).reverse
        (init x).reverse []) Smax := by
  let _ := tmI.kDecidableEq; let _ := tmS.kDecidableEq
  let _ := tmI.kFin; let _ := tmS.kFin
  let prog := whileLoopProg tmI tmS eI₀ eI₁ eS₀ eS₁ aOpt
  let injKI (k : tmI.K) : WLK tmI tmS := .inl (.inl k)
  let injΛI (l : tmI.Λ) : WLΛ tmI tmS := .inl (.inl l)
  let L := ea x; let s₀ := init x; let inI := L.map eI₀.invFun; let outI := s₀.map eI₁.invFun
  have hs₀_le : s₀.length ≤ pInit.eval L.length := by
    rcases hOutI x with ⟨steps, hsteps, hsp⟩
    have ht := hsp steps le_rfl (haltList tmI outI) hsteps
    rw [totalSpace_haltList, List.length_map] at ht; exact ht
  -- 0 -> 1: L on .inr 0 -> L.reverse on .inr 1
  let c0 := wlCfg tmI tmS (some (.inr 0)) (fun _ ↦ []) (fun _ ↦ []) L [] [] []
  have hp0 := reachesInSpace_transfer (M := prog) (.inr 0) (.inr 1) (fun h ↦ by cases h) id
    aOpt haOpt (fun s ↦ match s.2.2 with | some (.inl a) => some a | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inl))
    (fun o ↦ by cases o <;> rfl) (.inr 0) (.inr 1) rfl c0.stk (B := Smax)
    (by rw [← TM2.Cfg.totalSpace_def, wlCfg_sp]; simp [L] at hS ⊢; omega)
  have hc0_eq : (⟨some (.inr 1),
      (tmI.initialState, tmS.initialState, (none : Option αΓ).map Sum.inl),
      Function.update (Function.update c0.stk (.inr 0) []) (.inr 1)
        ((c0.stk (.inr 0)).reverse.map id ++ c0.stk (.inr 1))⟩ :
      TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg tmI tmS (some (.inr 1)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse [] [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inl (.inr _) => by
        dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr,
          Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inr i => by fin_cases i <;> simp [c0, wlCfg]
  rw [hc0_eq] at hp0
  -- 1 -> 2: dup L.reverse onto .inr 0 (L) and .inl (.inl tmI.k₀) (inI)
  let c1 := wlCfg tmI tmS (some (.inr 1)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse [] []
  have hp1 := reachesInSpace_dup (M := prog) (.inr 1) (.inr 0) (injKI tmI.k₀)
    (fun h ↦ by cases h) Sum.inr_ne_inl Sum.inr_ne_inl id eI₀.invFun aOpt haOpt
    (aOpt.map eI₀.invFun) (fun ⟨z⟩ ↦ by rw [Option.isSome_map]; exact haOpt ⟨eI₀ z⟩)
    (fun s ↦ match s.2.2 with | some (.inl a) => some a | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inl))
    (fun o ↦ by cases o <;> rfl) (.inr 1) (.inr 2) rfl c1.stk (B := Smax)
    (by rw [← TM2.Cfg.totalSpace_def, wlCfg_sp]; simp [c1, wlCfg, L] at hS ⊢; omega)
  have hc1_eq : (⟨some (.inr 2),
      (tmI.initialState, tmS.initialState, (none : Option αΓ).map Sum.inl),
      Function.update (Function.update (Function.update c1.stk (.inr 1) []) (.inr 0)
        ((c1.stk (.inr 1)).reverse.map id ++ c1.stk (.inr 0))) (injKI tmI.k₀)
        ((c1.stk (.inr 1)).reverse.map eI₀.invFun ++ c1.stk (injKI tmI.k₀))⟩ :
      TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg tmI tmS (some (.inr 2)) (Function.update (fun _ ↦ []) tmI.k₀ inI) (fun _ ↦ [])
        L [] [] [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [injKI]
        by_cases hk : k = tmI.k₀
        · subst hk; simp [c1, wlCfg, inI]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
            Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]
          simp [c1, wlCfg, hk]
      | .inl (.inr _) => by
        dsimp only [injKI]; rw [Function.update_of_ne (by simp),
          Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inr i => by fin_cases i <;> simp [c1, wlCfg, injKI]
  rw [hc1_eq] at hp1
  -- 2 -> tmI.main: restore L from .inr 0 to L.reverse on .inr 1
  let c2 := wlCfg tmI tmS (some (.inr 2)) (Function.update (fun _ ↦ []) tmI.k₀ inI) (fun _ ↦ [])
    L [] [] []
  have hp2 := reachesInSpace_transfer (M := prog) (.inr 0) (.inr 1) (fun h ↦ by cases h) id
    aOpt haOpt (fun s ↦ match s.2.2 with | some (.inl a) => some a | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inl))
    (fun o ↦ by cases o <;> rfl) (.inr 2) (injΛI tmI.main) rfl c2.stk (B := Smax)
    (by
      rw [← TM2.Cfg.totalSpace_def, wlCfg_sp, sum_update_empty]
      simp [inI, L] at hS ⊢; omega)
  let mkI : (∀ k, List (tmI.Γ k)) → ∀ k', List (WLΓ αΓ tmI tmS k') :=
    fun S ↦ (wlCfg tmI tmS none S (fun _ ↦ []) [] L.reverse [] []).stk
  have hc2_eq : (⟨some (injΛI tmI.main),
      (tmI.initialState, tmS.initialState, (none : Option αΓ).map Sum.inl),
      Function.update (Function.update c2.stk (.inr 0) []) (.inr 1)
        ((c2.stk (.inr 0)).reverse.map id ++ c2.stk (.inr 1))⟩ :
      TM2.Cfg (WLΓ αΓ tmI tmS) (WLΛ tmI tmS) (WLσ αΓ tmI tmS)) =
      liftCfg (Γ' := WLΓ αΓ tmI tmS) injKI injΛI (some (Sum.inr 3))
        (fun v ↦ (v, tmS.initialState, none)) mkI (initList tmI inI) :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [mkI, wlCfg, liftCfg, initList, injKI]
        rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]
        by_cases hk : k = tmI.k₀ <;> [subst hk; skip] <;> simp [c2, wlCfg, *]
      | .inl (.inr _) => by
        dsimp only [mkI, wlCfg, liftCfg]; rw [Function.update_of_ne Sum.inl_ne_inr,
          Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inr i => by fin_cases i <;> simp [c2, wlCfg, mkI, liftCfg]
  rw [hc2_eq] at hp2
  -- run tmI
  have hmI := (reachesInSpace_of_liftStmt injKI injΛI (some (Sum.inr 3))
    (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, tmS.initialState, none))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkI (fun _ _ ↦ rfl) (fun S k u ↦ funext fun
      | .inl (.inl k') => by
        dsimp only [injKI]
        by_cases hk : k' = k
        · subst hk; simp [mkI, wlCfg]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
          simp [mkI, wlCfg, hk]
      | .inl (.inr _) => rfl
      | .inr i => by fin_cases i <;> rfl)
    L.length (fun S ↦ by simp [mkI, wlCfg, Fin.sum_univ_four])
    (tmI.m : tmI.Λ → TM2.Stmt (fun k ↦ WLΓ αΓ tmI tmS (injKI k)) tmI.Λ tmI.σ) prog
    (fun _ ↦ rfl) (hOutI x).reaches).mono
    (by change pInit.eval L.length + L.length ≤ Smax; dsimp only [L]; omega)
  -- 3 -> 4: move outI from tmI.k₁ to s₀.reverse on .inr 2
  let S3 := mkI (haltList tmI outI).stk
  have hp3 := reachesInSpace_transfer (M := prog) (injKI tmI.k₁) (.inr 2) Sum.inl_ne_inr
    eI₁ (some false) (fun _ ↦ rfl)
    (fun s ↦ match s.2.2 with | some (.inr b) => some b | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inr))
    (fun o ↦ by cases o <;> rfl) (.inr 3) (.inr 4) rfl S3 (B := Smax)
    (by
      have ht : (∑ k, ((haltList tmI outI).stk k).length) = outI.length :=
        totalSpace_haltList tmI outI
      simp only [S3, mkI, wlCfg, Fintype.sum_sum_type, Fin.sum_univ_four, List.length_nil,
        Finset.sum_const_zero, List.length_reverse]
      rw [ht]; simp only [outI, List.length_map]; dsimp only [L] at hs₀_le ⊢; omega)
  have hc3_eq : (⟨some (.inr 4),
      (tmI.initialState, tmS.initialState, (none : Option Bool).map Sum.inr),
      Function.update (Function.update S3 (injKI tmI.k₁) []) (.inr 2)
        ((S3 (injKI tmI.k₁)).reverse.map eI₁ ++ S3 (.inr 2))⟩ :
      TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse s₀.reverse [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [injKI]; rw [Function.update_of_ne Sum.inl_ne_inr]
        by_cases hk : k = tmI.k₁
        · subst hk; simp [wlCfg]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
          simp [S3, mkI, wlCfg, haltList, hk]
      | .inl (.inr _) => by
        dsimp only [injKI]; rw [Function.update_of_ne Sum.inl_ne_inr,
          Function.update_of_ne (by simp)]; rfl
      | .inr i => by
        fin_cases i <;> simp [S3, mkI, wlCfg, haltList, injKI, outI, ← List.map_reverse]
  rw [hc3_eq] at hp3
  exact (((hp0.trans hp1).trans hp2).trans hmI).trans hp3

private lemma whileLoop_iter {α αΓ : Type} {ea : α → List αΓ} {step : α × List Bool → List Bool}
    (tmI tmS : FinTM2) (eI₀ : tmI.Γ tmI.k₀ ≃ αΓ) (eI₁ : tmI.Γ tmI.k₁ ≃ Bool)
    (eS₀ : tmS.Γ tmS.k₀ ≃ αΓ ⊕ Bool) (eS₁ : tmS.Γ tmS.k₁ ≃ Bool)
    (aOpt : Option αΓ) (haOpt : Nonempty αΓ → aOpt.isSome = true) (pStep : Polynomial ℕ)
    (hOutS : ∀ q, TM2OutputsInSpace tmS ((encodeProdList ea id q).map eS₀.invFun)
      (some ((step q).map eS₁.invFun)) (pStep.eval (encodeProdList ea id q).length))
    (x : α) (B Smax : ℕ) (sk : List Bool) (hsk : sk.length ≤ B)
    (hS : 2 * ((ea x).length + B) + pStep.eval ((ea x).length + B) + 1 ≤ Smax) :
    let _ := tmI.kDecidableEq; let _ := tmS.kDecidableEq
    let _ := tmI.kFin; let _ := tmS.kFin
    ReachesInSpace (whileLoopProg tmI tmS eI₀ eI₁ eS₀ eS₁ aOpt)
      (wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] (ea x).reverse sk.reverse [])
      (wlCfg tmI tmS (some (if (step (x, sk)).head? == some true then .inr 8 else .inr 9))
        (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₁ ((step (x, sk)).tail.map eS₁.invFun))
        [] (ea x).reverse [] [])
      Smax := by
  let _ := tmI.kDecidableEq; let _ := tmS.kDecidableEq
  let _ := tmI.kFin; let _ := tmS.kFin
  let prog := whileLoopProg tmI tmS eI₀ eI₁ eS₀ eS₁ aOpt
  let injKS (k : tmS.K) : WLK tmI tmS := .inl (.inr k)
  let injΛS (l : tmS.Λ) : WLΛ tmI tmS := .inl (.inr l)
  let L := ea x; let y := step (x, sk); let N := L.length + B
  let inB : List (tmS.Γ tmS.k₀) := sk.map (fun b ↦ eS₀.invFun (.inr b))
  let inFull : List (tmS.Γ tmS.k₀) := (encodeProdList ea id (x, sk)).map eS₀.invFun
  have hinFull : L.map (fun a ↦ eS₀.symm (.inl a)) ++ inB = inFull := by
    simp [inFull, inB, L, encodeProdList_apply, List.map_append, List.map_map, Function.comp_def]
  have hy_len : y.length ≤ pStep.eval N := by
    rcases hOutS (x, sk) with ⟨steps, hsteps, hsp⟩
    have ht := hsp steps le_rfl (haltList tmS (y.map eS₁.invFun)) hsteps
    rw [totalSpace_haltList, List.length_map] at ht
    exact ht.trans (pStep.monotone_eval_nat (by simp [N, L]; omega))
  -- 4 -> 5: move sk.reverse from .inr 2 to inB on tmS.k₀
  let c4 := wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse sk.reverse []
  have hp4 := reachesInSpace_transfer (M := prog) (.inr 2) (injKS tmS.k₀) Sum.inr_ne_inl
    (fun b ↦ eS₀.invFun (.inr b)) (some (eS₀.invFun (.inr false))) (fun _ ↦ rfl)
    (fun s ↦ s.2.2.map eS₀.invFun) (fun o ↦ (tmI.initialState, tmS.initialState, o.map eS₀))
    (fun o ↦ by cases o <;> simp) (.inr 4) (.inr 5) rfl c4.stk (B := Smax)
    (by rw [← TM2.Cfg.totalSpace_def, wlCfg_sp]; simp [L] at hS ⊢; omega)
  have hc4_eq : (⟨some (.inr 5),
      (tmI.initialState, tmS.initialState, (none : Option (tmS.Γ tmS.k₀)).map eS₀),
      Function.update (Function.update c4.stk (.inr 2) []) (injKS tmS.k₀)
        ((c4.stk (.inr 2)).reverse.map (fun b ↦ eS₀.invFun (.inr b)) ++
          c4.stk (injKS tmS.k₀))⟩ : TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg tmI tmS (some (.inr 5)) (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₀ inB)
        [] L.reverse [] [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) => by
        dsimp only [injKS]; rw [Function.update_of_ne (by simp),
          Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inl (.inr k) => by
        dsimp only [injKS]
        by_cases hk : k = tmS.k₀
        · subst hk; simp [c4, wlCfg, inB]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne Sum.inl_ne_inr]; simp [c4, wlCfg, hk]
      | .inr i => by fin_cases i <;> simp [c4, wlCfg, injKS]
  rw [hc4_eq] at hp4
  -- 5 -> 6: dup L.reverse onto .inr 0 (L) and tmS.k₀ (inFull)
  let c5 := wlCfg tmI tmS (some (.inr 5)) (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₀ inB)
    [] L.reverse [] []
  have hp5 := reachesInSpace_dup (M := prog) (.inr 1) (.inr 0) (injKS tmS.k₀)
    (fun h ↦ by cases h) Sum.inr_ne_inl Sum.inr_ne_inl id (fun a ↦ eS₀.invFun (.inl a))
    aOpt haOpt (some (eS₀.invFun (.inr false))) (fun _ ↦ rfl)
    (fun s ↦ match s.2.2 with | some (.inl a) => some a | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inl))
    (fun o ↦ by cases o <;> rfl) (.inr 5) (.inr 6) rfl c5.stk (B := Smax)
    (by
      rw [← TM2.Cfg.totalSpace_def, wlCfg_sp, sum_update_empty]
      simp [c5, wlCfg, inB, L] at hS ⊢; omega)
  have hc5_eq : (⟨some (.inr 6),
      (tmI.initialState, tmS.initialState, (none : Option αΓ).map Sum.inl),
      Function.update (Function.update (Function.update c5.stk (.inr 1) []) (.inr 0)
        ((c5.stk (.inr 1)).reverse.map id ++ c5.stk (.inr 0))) (injKS tmS.k₀)
        ((c5.stk (.inr 1)).reverse.map (fun a ↦ eS₀.invFun (.inl a)) ++
          c5.stk (injKS tmS.k₀))⟩ : TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg tmI tmS (some (.inr 6)) (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₀ inFull)
        L [] [] [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) => by
        dsimp only [injKS]; rw [Function.update_of_ne (by simp),
          Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inl (.inr k) => by
        dsimp only [injKS]
        by_cases hk : k = tmS.k₀
        · subst hk; simp [c5, wlCfg, hinFull]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]
          simp [c5, wlCfg, hk]
      | .inr i => by fin_cases i <;> simp [c5, wlCfg, injKS]
  rw [hc5_eq] at hp5
  -- 6 -> tmS.main: restore L from .inr 0 to L.reverse on .inr 1
  let c6 := wlCfg tmI tmS (some (.inr 6)) (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₀ inFull)
    L [] [] []
  have hp6 := reachesInSpace_transfer (M := prog) (.inr 0) (.inr 1) (fun h ↦ by cases h) id
    aOpt haOpt (fun s ↦ match s.2.2 with | some (.inl a) => some a | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inl))
    (fun o ↦ by cases o <;> rfl) (.inr 6) (injΛS tmS.main) rfl c6.stk (B := Smax)
    (by
      rw [← TM2.Cfg.totalSpace_def, wlCfg_sp, sum_update_empty]
      simp [inFull, L] at hS ⊢; omega)
  let mkS : (∀ k, List (tmS.Γ k)) → ∀ k', List (WLΓ αΓ tmI tmS k') :=
    fun S ↦ (wlCfg tmI tmS none (fun _ ↦ []) S [] L.reverse [] []).stk
  have hc6_eq : (⟨some (injΛS tmS.main),
      (tmI.initialState, tmS.initialState, (none : Option αΓ).map Sum.inl),
      Function.update (Function.update c6.stk (.inr 0) []) (.inr 1)
        ((c6.stk (.inr 0)).reverse.map id ++ c6.stk (.inr 1))⟩ :
      TM2.Cfg (WLΓ αΓ tmI tmS) (WLΛ tmI tmS) (WLσ αΓ tmI tmS)) =
      liftCfg (Γ' := WLΓ αΓ tmI tmS) injKS injΛS (some (Sum.inr 7))
        (fun v ↦ (tmI.initialState, v, none)) mkS (initList tmS inFull) :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) => by
        dsimp only [mkS, wlCfg, liftCfg]; rw [Function.update_of_ne Sum.inl_ne_inr,
          Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inl (.inr k) => by
        dsimp only [mkS, wlCfg, liftCfg, initList, injKS]
        rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]
        by_cases hk : k = tmS.k₀ <;> [subst hk; skip] <;> simp [c6, wlCfg, *]
      | .inr i => by fin_cases i <;> simp [c6, wlCfg, mkS, liftCfg]
  rw [hc6_eq] at hp6
  -- run tmS
  have hmS := (reachesInSpace_of_liftStmt injKS injΛS (some (Sum.inr 7))
    (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (tmI.initialState, v, none))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkS (fun _ _ ↦ rfl) (fun S k u ↦ funext fun
      | .inl (.inl _) => rfl
      | .inl (.inr k') => by
        dsimp only [injKS]
        by_cases hk : k' = k
        · subst hk; simp [mkS, wlCfg]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
          simp [mkS, wlCfg, hk]
      | .inr i => by fin_cases i <;> rfl)
    L.length (fun S ↦ by simp [mkS, wlCfg, Fin.sum_univ_four])
    (tmS.m : tmS.Λ → TM2.Stmt (fun k ↦ WLΓ αΓ tmI tmS (injKS k)) tmS.Λ tmS.σ) prog
    (fun _ ↦ rfl) (hOutS (x, sk)).reaches).mono (by
      have hle := pStep.monotone_eval_nat (show (encodeProdList ea id (x, sk)).length ≤ N by
        simp [N, L]; omega)
      change pStep.eval (encodeProdList ea id (x, sk)).length + L.length ≤ Smax
      dsimp only [N, L] at hle hS ⊢; omega)
  -- 7 -> 8 / 9: pop head bit of y.map eS₁.invFun
  have hp7 : ReachesInSpace prog
      (liftCfg (Γ' := WLΓ αΓ tmI tmS) injKS injΛS (some (Sum.inr 7))
        (fun v ↦ (tmI.initialState, v, none)) mkS (haltList tmS (y.map eS₁.invFun)))
      (wlCfg tmI tmS (some (if y.head? == some true then .inr 8 else .inr 9))
        (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₁ (y.tail.map eS₁.invFun))
        [] L.reverse [] []) Smax := by
    have hsp7 : (liftCfg (Γ' := WLΓ αΓ tmI tmS) (Λ' := WLΛ tmI tmS) (σ' := WLσ αΓ tmI tmS)
        injKS injΛS (some (Sum.inr 7)) (fun v ↦ (tmI.initialState, v, none)) mkS
        (haltList tmS (y.map eS₁.invFun))).totalSpace ≤ Smax := by
      have ht : (∑ k, ((haltList tmS (y.map eS₁.invFun)).stk k).length) =
          (y.map eS₁.invFun).length := totalSpace_haltList tmS (y.map eS₁.invFun)
      rw [TM2.Cfg.totalSpace_def]; dsimp only [liftCfg]
      simp only [Fintype.sum_sum_type, mkS, wlCfg, Fin.sum_univ_four, List.length_nil,
        Finset.sum_const_zero, List.length_reverse]
      rw [ht, List.length_map]; dsimp only [N, L] at hy_len hS ⊢; omega
    have hsp8 : (wlCfg tmI tmS (some (if y.head? == some true then .inr 8 else .inr 9))
        (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₁ (y.tail.map eS₁.invFun))
        [] L.reverse [] []).totalSpace ≤ Smax := by
      rw [wlCfg_sp, sum_update_empty]
      simp only [List.length_nil, Finset.sum_const_zero, List.length_map, List.length_tail,
        List.length_reverse]
      dsimp only [N, L] at hy_len hS ⊢; omega
    refine ReachesInSpace.step hsp7 ?_ (ReachesInSpace.refl hsp8)
    have hstk_upd : ∀ u : List (tmS.Γ tmS.k₁),
        Function.update (mkS (haltList tmS u).stk) (.inl (.inr tmS.k₁)) u.tail =
          (wlCfg tmI tmS none (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₁ u.tail)
            [] L.reverse [] []).stk := fun u ↦ funext fun
      | .inl (.inl _) => by rw [Function.update_of_ne (by simp)]; rfl
      | .inl (.inr k) => by
        by_cases hk : k = tmS.k₁
        · subst hk; simp [wlCfg]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
          simp [mkS, wlCfg, haltList, hk]
      | .inr i => by fin_cases i <;> rfl
    have hstk1 : mkS (haltList tmS (y.map eS₁.invFun)).stk (.inl (.inr tmS.k₁)) =
        y.map eS₁.invFun := by simp [mkS, wlCfg, haltList]
    change some (TM2.stepAux (prog (.inr 7)) _ _) = _
    dsimp only [prog, whileLoopProg, TM2.stepAux]
    rw [hstk1]
    rcases y with _ | ⟨b, ys⟩
    · simp only [List.map_nil, List.head?_nil, Option.map_none, List.tail_nil,
        show ((none : Option Bool) == some true) = false from rfl, Bool.cond_false,
        Bool.false_eq_true, ite_false]
      exact congrArg some (cfg_ext rfl rfl (congrFun (hstk_upd [])))
    · cases b
      · simp only [List.map_cons, List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
          Equiv.apply_symm_apply, show (some false == some true) = false from rfl,
          Bool.cond_false, Bool.false_eq_true, ite_false]
        exact congrArg some (cfg_ext rfl rfl (congrFun (hstk_upd _)))
      · simp only [List.map_cons, List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
          Equiv.apply_symm_apply, beq_self_eq_true, Bool.cond_true, ite_true]
        exact congrArg some (cfg_ext rfl rfl (congrFun (hstk_upd _)))
  exact (((hp4.trans hp5).trans hp6).trans hmS).trans hp7

private lemma whileLoop_halt {αΓ : Type} (tmI tmS : FinTM2)
    (eI₀ : tmI.Γ tmI.k₀ ≃ αΓ) (eI₁ : tmI.Γ tmI.k₁ ≃ Bool)
    (eS₀ : tmS.Γ tmS.k₀ ≃ αΓ ⊕ Bool) (eS₁ : tmS.Γ tmS.k₁ ≃ Bool)
    (aOpt : Option αΓ) (L : List αΓ) (out : List Bool) (Smax : ℕ)
    (hS : L.length + out.length ≤ Smax) :
    let _ := tmI.kDecidableEq; let _ := tmS.kDecidableEq
    let _ := tmI.kFin; let _ := tmS.kFin
    ReachesInSpace (whileLoopProg tmI tmS eI₀ eI₁ eS₀ eS₁ aOpt)
      (wlCfg tmI tmS (some (.inr 8)) (fun _ ↦ [])
        (Function.update (fun _ ↦ []) tmS.k₁ (out.map eS₁.invFun)) [] L.reverse [] [])
      (wlCfg (αΓ := αΓ) tmI tmS none (fun _ ↦ []) (fun _ ↦ []) [] [] [] out) Smax := by
  let _ := tmI.kDecidableEq; let _ := tmS.kDecidableEq
  let _ := tmI.kFin; let _ := tmS.kFin
  let prog := whileLoopProg tmI tmS eI₀ eI₁ eS₀ eS₁ aOpt
  let c8 := wlCfg tmI tmS (some (.inr 8)) (fun _ ↦ [])
    (Function.update (fun _ ↦ []) tmS.k₁ (out.map eS₁.invFun)) [] L.reverse [] []
  have hp8 := reachesInSpace_transfer (M := prog) (.inl (.inr tmS.k₁)) (.inr 2) Sum.inl_ne_inr eS₁
    (some false) (fun _ ↦ rfl)
    (fun s ↦ match s.2.2 with | some (.inr b) => some b | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inr))
    (fun o ↦ by cases o <;> rfl) (.inr 8) (.inr 10) rfl c8.stk (B := Smax)
    (by rw [← TM2.Cfg.totalSpace_def, wlCfg_sp, sum_update_empty]; simp; omega)
  have hc8_eq : (⟨some (.inr 10),
      (tmI.initialState, tmS.initialState, (none : Option Bool).map Sum.inr),
      Function.update (Function.update c8.stk (.inl (.inr tmS.k₁)) []) (.inr 2)
        ((c8.stk (.inl (.inr tmS.k₁))).reverse.map eS₁ ++ c8.stk (.inr 2))⟩ :
      TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg tmI tmS (some (.inr 10)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse out.reverse [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) => by
        dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne (by simp)]; rfl
      | .inl (.inr k) => by
        dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr]
        by_cases hk : k = tmS.k₁
        · subst hk; simp [wlCfg]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
          simp [c8, wlCfg, hk]
      | .inr i => by fin_cases i <;> simp [c8, wlCfg, ← List.map_reverse]
  rw [hc8_eq] at hp8
  let c10 := wlCfg tmI tmS (some (.inr 10)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse out.reverse []
  have hp10 := reachesInSpace_clear (M := prog) (.inr 1)
    (fun s ↦ (match s.2.2 with | some (.inr b) => some b | _ => none) == some true)
    (fun b ↦ (tmI.initialState, tmS.initialState, some (.inr b)))
    (tmI.initialState, tmS.initialState, none)
    (fun b ↦ by cases b <;> rfl) (.inr 10) (.inr 11) rfl c10.stk (B := Smax)
    (by rw [← TM2.Cfg.totalSpace_def, wlCfg_sp]; simp; omega)
  have hc10_eq : (⟨some (.inr 11), (tmI.initialState, tmS.initialState, none),
      Function.update c10.stk (.inr 1) []⟩ : TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg (αΓ := αΓ) tmI tmS (some (.inr 11)) (fun _ ↦ []) (fun _ ↦ []) [] [] out.reverse [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inl (.inr _) => by
        dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inr i => by fin_cases i <;> simp [c10, wlCfg]
  rw [hc10_eq] at hp10
  let c11 := wlCfg (αΓ := αΓ) tmI tmS (some (.inr 11)) (fun _ ↦ []) (fun _ ↦ [])
    [] [] out.reverse []
  have hp11 := reachesInSpace_transfer (M := prog) (.inr 2) (.inr 3) (fun h ↦ by cases h) id
    (some false) (fun _ ↦ rfl) (fun s ↦ match s.2.2 with | some (.inr b) => some b | _ => none)
    (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inr))
    (fun o ↦ by cases o <;> rfl) (.inr 11) (.inr 12) rfl c11.stk (B := Smax)
    (by rw [← TM2.Cfg.totalSpace_def, wlCfg_sp]; simp; omega)
  have hc11_eq : (⟨some (.inr 12),
      (tmI.initialState, tmS.initialState, (none : Option Bool).map Sum.inr),
      Function.update (Function.update c11.stk (.inr 2) []) (.inr 3)
        ((c11.stk (.inr 2)).reverse.map id ++ c11.stk (.inr 3))⟩ :
      TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
      wlCfg (αΓ := αΓ) tmI tmS (some (.inr 12)) (fun _ ↦ []) (fun _ ↦ []) [] [] [] out :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inl (.inr _) => by
        dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr,
          Function.update_of_ne Sum.inl_ne_inr]; rfl
      | .inr i => by fin_cases i <;> simp [c11, wlCfg]
  rw [hc11_eq] at hp11
  have hp12 : ReachesInSpace prog
      (wlCfg (αΓ := αΓ) tmI tmS (some (.inr 12)) (fun _ ↦ []) (fun _ ↦ []) [] [] [] out)
      (wlCfg (αΓ := αΓ) tmI tmS none (fun _ ↦ []) (fun _ ↦ []) [] [] [] out) Smax := by
    have hrefl : ReachesInSpace prog
        (wlCfg (αΓ := αΓ) tmI tmS none (fun _ ↦ []) (fun _ ↦ []) [] [] [] out)
        (wlCfg (αΓ := αΓ) tmI tmS none (fun _ ↦ []) (fun _ ↦ []) [] [] [] out) Smax :=
      ReachesInSpace.refl (by rw [wlCfg_sp]; simp; omega)
    exact ReachesInSpace.step (by rw [wlCfg_sp]; simp; omega) rfl hrefl
  exact ((hp8.trans hp10).trans hp11).trans hp12

end WhileLoopMachine
end Turing

/-! ### 3. Polynomial-Space Combinators and `while`-Loop Closure Theorems -/

namespace Computability

open Turing

section SpaceLoopClosure

variable {α β αΓ βΓ : Type}

/-- Pointwise extensionality for `ComputableInPolySpace`. -/
theorem ComputableInPolySpace.of_eq {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (hf : ComputableInPolySpace ea eb f) (h : ∀ x, f x = g x) :
    ComputableInPolySpace ea eb g := by
  have hfg : f = g := funext h; rwa [← hfg]

/-- Polynomial-space closure under bounded-memory `while` loops (`evalWhileList`): if `init` and
`step` are computable in polynomial space and on every input `x` the loop halts at some iteration
`t` with all intermediate states `whileState init step x k` (`k ≤ t`) bounded in length by
`pS.eval (ea x).length`, then `evalWhileList init step` is computable in polynomial space. -/
theorem ComputableInPolySpace.evalWhileList {ea : α → List αΓ}
    {init : α → List Bool} {step : α × List Bool → List Bool}
    (hinit : ComputableInPolySpace ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolySpace (encodeProdList ea (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (pS : Polynomial ℕ)
    (hbound : ∀ x, ∃ t, WhileHaltsAt init step x t ∧
      ∀ k ≤ t, (whileState init step x k).length ≤ pS.eval (ea x).length) :
    ComputableInPolySpace ea (id : List Bool → List Bool)
      (Computability.evalWhileList init step) := by
  rcases hinit with ⟨pInit, tmI, eI₀, eI₁, hOutI⟩
  rcases hstep with ⟨pStep, tmS, eS₀, eS₁, hOutS⟩
  let _ := tmI.kDecidableEq; let _ := tmS.kDecidableEq
  let _ := tmI.kFin; let _ := tmS.kFin; let _ := tmI.ΛFin; let _ := tmS.ΛFin
  let _ := tmI.σFin; let _ := tmS.σFin; let _ := tmI.Γk₀Fin; let _ := tmS.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ eI₀
  let prog := whileLoopProg tmI tmS eI₀ eI₁ eS₀ eS₁ (sampleOpt αΓ)
  let tmW : FinTM2 :=
    { K := WLK tmI tmS, k₀ := .inr 0, k₁ := .inr 3, Γ := WLΓ αΓ tmI tmS,
      Λ := WLΛ tmI tmS, main := .inr 0, σ := WLσ αΓ tmI tmS,
      initialState := (tmI.initialState, tmS.initialState, none),
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
  let pTot : Polynomial ℕ :=
    pInit + Polynomial.C 2 * (Polynomial.X + pS) + pStep.comp (Polynomial.X + pS) + Polynomial.C 1
  refine ⟨pTot, tmW, Equiv.refl αΓ, Equiv.refl Bool, fun x ↦ ?_⟩
  rcases hbound x with ⟨t, ht, hB⟩
  let L := ea x; let B := pS.eval L.length; let N := L.length + B
  let Smax := pInit.eval L.length + 2 * N + pStep.eval N + 1
  let out := (step (x, whileState init step x t)).tail
  have hSval : pTot.eval L.length = Smax := by simp [pTot, Smax, N, B, Polynomial.eval_comp]
  have hout_eq : Computability.evalWhileList init step x = out := evalWhileList_of_whileHaltsAt ht
  have hloop : ∀ (rem k : ℕ), k + rem = t →
      ReachesInSpace prog
        (wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse
          (whileState init step x k).reverse [])
        (wlCfg tmI tmS none (fun _ ↦ []) (fun _ ↦ []) [] [] [] out) Smax := fun rem ↦ by
    induction rem with
    | zero =>
      intro k hk; have hkt : k = t := by omega
      subst hkt
      have hit : ReachesInSpace prog
          (wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse
            (whileState init step x k).reverse [])
          (wlCfg tmI tmS (some (if (step (x, whileState init step x k)).head? == some true
            then .inr 8 else .inr 9))
            (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₁ (out.map eS₁.invFun))
            [] L.reverse [] []) Smax :=
        whileLoop_iter tmI tmS eI₀ eI₁ eS₀ eS₁ (sampleOpt αΓ)
          (fun ⟨a⟩ ↦ sampleOpt_isSome a) pStep hOutS x B Smax (whileState init step x k)
          (hB k le_rfl) (by dsimp only [Smax, N, L]; omega)
      have hh : ((step (x, whileState init step x k)).head? == some true) = true := by simp [ht.1]
      simp only [hh, ite_true] at hit
      have hout_le : out.length ≤ pStep.eval N := by
        rcases hOutS (x, whileState init step x k) with ⟨steps, hsteps, hsp⟩
        have hst := hsp steps le_rfl
          (haltList tmS ((step (x, whileState init step x k)).map eS₁.invFun)) hsteps
        rw [totalSpace_haltList, List.length_map] at hst
        have htl : out.length ≤ (step (x, whileState init step x k)).length := by
          simp [out, List.length_tail]
        exact htl.trans (hst.trans (pStep.monotone_eval_nat (by
          simp only [encodeProdList_apply, id_eq, List.length_append, List.length_map, N, L, B]
          exact Nat.add_le_add_left (hB k le_rfl) _)))
      exact hit.trans (whileLoop_halt tmI tmS eI₀ eI₁ eS₀ eS₁ (sampleOpt αΓ) L out Smax
        (by dsimp only [Smax, N] at hout_le ⊢; omega))
    | succ rem ih =>
      intro k hk; have hkt : k < t := by omega
      let sk1 := whileState init step x (k + 1)
      have hit : ReachesInSpace prog
          (wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse
            (whileState init step x k).reverse [])
          (wlCfg tmI tmS (some (if (step (x, whileState init step x k)).head? == some true
            then .inr 8 else .inr 9))
            (fun _ ↦ []) (Function.update (fun _ ↦ []) tmS.k₁ (sk1.map eS₁.invFun))
            [] L.reverse [] []) Smax :=
        whileLoop_iter tmI tmS eI₀ eI₁ eS₀ eS₁ (sampleOpt αΓ)
          (fun ⟨a⟩ ↦ sampleOpt_isSome a) pStep hOutS x B Smax (whileState init step x k)
          (hB k (by omega)) (by dsimp only [Smax, N, L]; omega)
      have hne : ((step (x, whileState init step x k)).head? == some true) = false :=
        beq_eq_false_iff_ne.mpr (ht.2 k hkt)
      simp only [hne, Bool.false_eq_true, ite_false] at hit
      have hsk1 : sk1.length ≤ B := hB (k + 1) (by omega)
      let c9 := wlCfg tmI tmS (some (.inr 9)) (fun _ ↦ [])
        (Function.update (fun _ ↦ []) tmS.k₁ (sk1.map eS₁.invFun)) [] L.reverse [] []
      have hp9 := reachesInSpace_transfer (M := prog) (.inl (.inr tmS.k₁)) (.inr 2) Sum.inl_ne_inr
        eS₁ (some false) (fun _ ↦ rfl)
        (fun s ↦ match s.2.2 with | some (.inr b) => some b | _ => none)
        (fun o ↦ (tmI.initialState, tmS.initialState, o.map Sum.inr))
        (fun o ↦ by cases o <;> rfl) (.inr 9) (.inr 4) rfl c9.stk (B := Smax)
        (by rw [← TM2.Cfg.totalSpace_def, wlCfg_sp, sum_update_empty]; simp [Smax, N]; omega)
      have hc9_eq : (⟨some (.inr 4),
          (tmI.initialState, tmS.initialState, (none : Option Bool).map Sum.inr),
          Function.update (Function.update c9.stk (.inl (.inr tmS.k₁)) []) (.inr 2)
            ((c9.stk (.inl (.inr tmS.k₁))).reverse.map eS₁ ++ c9.stk (.inr 2))⟩ :
          TM2.Cfg (WLΓ αΓ tmI tmS) _ _) =
          wlCfg tmI tmS (some (.inr 4)) (fun _ ↦ []) (fun _ ↦ []) [] L.reverse sk1.reverse [] :=
        cfg_ext rfl rfl fun
          | .inl (.inl _) => by
            dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne (by simp)]
            rfl
          | .inl (.inr j) => by
            dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr]
            by_cases hj : j = tmS.k₁
            · subst hj; simp [wlCfg]
            · rw [Function.update_of_ne (fun h ↦ hj (Sum.inr.inj (Sum.inl.inj h)))]
              simp [c9, wlCfg, hj]
          | .inr i => by fin_cases i <;> simp [c9, wlCfg, ← List.map_reverse]
      rw [hc9_eq] at hp9
      exact (hit.trans hp9).trans (ih (k + 1) (by omega))
  have hini := whileLoop_init tmI tmS eI₀ eI₁ eS₀ eS₁ (sampleOpt αΓ)
    (fun ⟨a⟩ ↦ sampleOpt_isSome a) pInit hOutI x Smax (by dsimp only [Smax, N, L]; omega)
  have hinit_cfg : initList tmW L =
      wlCfg tmI tmS (some (.inr 0)) (fun _ ↦ []) (fun _ ↦ []) L [] [] [] :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inl (.inr _) => by simp [initList, tmW, wlCfg]
      | .inr i => by fin_cases i <;> rfl
  have hhalt_cfg : haltList tmW out =
      wlCfg tmI tmS none (fun _ ↦ []) (fun _ ↦ []) [] [] [] out :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inl (.inr _) => by simp [haltList, tmW, wlCfg]
      | .inr i => by fin_cases i <;> rfl
  dsimp only [id_eq]
  rw [show (ea x).map (Equiv.refl αΓ).invFun = L by simp [L], hout_eq,
    show out.map (Equiv.refl Bool).invFun = out by simp, hSval]
  change ReachesInSpace prog (initList tmW L) (haltList tmW out) Smax
  rw [hinit_cfg, hhalt_cfg]
  exact hini.trans (hloop t 0 (Nat.zero_add t))

/-- Polynomial-space closure under Boolean bounded-memory `while` loops (`evalWhileBool`). -/
theorem ComputableInPolySpace.evalWhileBool {ea : α → List αΓ}
    {init : α → List Bool} {step : α × List Bool → List Bool}
    (hinit : ComputableInPolySpace ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolySpace (encodeProdList ea (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (pS : Polynomial ℕ)
    (hbound : ∀ x, ∃ t, WhileHaltsAt init step x t ∧
      ∀ k ≤ t, (whileState init step x k).length ≤ pS.eval (ea x).length) :
    ComputableInPolySpace ea encodeBool (Computability.evalWhileBool init step) :=
  (hinit.evalWhileList hstep pS hbound).comp computableInPolyTime_list_headD.computableInPolySpace

/-- Membership in `InPSPACE` via a bounded-memory `while`-loop decision procedure. -/
theorem InPSPACE.of_boundedWhile {ea : α → List αΓ} {L : Set α}
    {init : α → List Bool} {step : α × List Bool → List Bool}
    (hinit : ComputableInPolySpace ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolySpace (encodeProdList ea (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (pS : Polynomial ℕ)
    (hbound : ∀ x, ∃ t, WhileHaltsAt init step x t ∧
      ∀ k ≤ t, (whileState init step x k).length ≤ pS.eval (ea x).length)
    (hL : ∀ x, x ∈ L ↔ Computability.evalWhileBool init step x = true) :
    InPSPACE ea L :=
  ⟨Computability.evalWhileBool init step, hL, hinit.evalWhileBool hstep pS hbound⟩

end SpaceLoopClosure

/-! ### 4. Exponential-Time, Linear-Space Binary Counter Benchmark -/

section BinaryCounterBenchmark

/-- Little-endian fixed-width binary increment on a `List Bool`, flipping all leading `true` bits
to `false` up to and including the first `false` bit (and wrapping around on all-`true`). -/
def incBits : List Bool → List Bool
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

/-- Definitional unfolding of `Computability.incBits`. -/
lemma incBits_def (s : List Bool) :
    incBits s =
      match s with
      | [] => []
      | false :: bs => true :: bs
      | true :: bs => false :: incBits bs := by
  cases s with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- `incBits` preserves list length. -/
@[simp, grind =]
lemma length_incBits (s : List Bool) : (incBits s).length = s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [incBits, ih]

/-- Direct bitwise carry characterization of `incBits`: bit `i` flips iff all lower bits `j < i`
are `true`. -/
lemma incBits_eq_map_range (s : List Bool) :
    incBits s = (List.range s.length).map fun i ↦
      if (List.range i).all (fun j ↦ s.getD j false) then !(s.getD i false)
      else s.getD i false := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [incBits, List.length_cons, List.range_succ_eq_map, List.map_cons, List.range_zero,
        List.all_nil, ite_true, List.getD_cons_zero, Bool.not_false, List.map_map,
        Function.comp_def, List.cons.injEq, true_and]
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      rw [List.getElem_map, List.getElem_range]
      simp [Function.comp_def, List.getElem?_eq_getElem hk]
    · simp only [incBits, List.length_cons, List.range_succ_eq_map, List.map_cons, List.range_zero,
        List.all_nil, ite_true, List.getD_cons_zero, Bool.not_true, List.map_map,
        Function.comp_def, List.cons.injEq, true_and]
      rw [ih]
      refine List.map_congr_left fun k _ ↦ ?_
      simp [Function.comp_def]

/-- Little-endian binary increment `incBits` is computable in polynomial time. -/
theorem computableInPolyTime_incBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) incBits := by
  let enc1 := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hget1 : ComputableInPolyTime enc1 encodeBool (fun p : List Bool × ℕ ↦ p.1.getD p.2 false) :=
    computableInPolyTime_list_getD
  have hcarry : ComputableInPolyTime enc1 encodeBool
      (fun p : List Bool × ℕ ↦ (List.range p.2).all (fun j ↦ p.1.getD j false)) :=
    (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit).forall_lt
      ((((computableInPolyTime_fst enc1 unaryUnit).comp
        (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)).prodMk
          (computableInPolyTime_snd enc1 unaryUnit)).comp computableInPolyTime_list_getD)
  have hbit : ComputableInPolyTime enc1 encodeBool
      (fun p : List Bool × ℕ ↦
        if (List.range p.2).all (fun j ↦ p.1.getD j false) then !(p.1.getD p.2 false)
        else p.1.getD p.2 false) :=
    ComputableInPolyTime.ite hcarry hget1.not hget1
  exact ((computableInPolyTime_length (id : List Bool → List Bool)).build_bool_list hbit).of_eq
    fun s ↦ (incBits_eq_map_range s).symm

/-- Little-endian `n`-bit binary representation of `v : ℕ` modulo `2 ^ n`. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => decide (v % 2 = 1) :: natToBits n (v / 2)

/-- Definitional unfolding of `Computability.natToBits`. -/
lemma natToBits_def (n v : ℕ) :
    natToBits n v =
      match n with
      | 0 => []
      | m + 1 => decide (v % 2 = 1) :: natToBits m (v / 2) := by
  cases n <;> rfl

/-- `natToBits n v` has exact length `n`. -/
@[simp, grind =]
lemma length_natToBits (n v : ℕ) : (natToBits n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [natToBits, ih]

/-- `natToBits n 0` is the all-`false` list of length `n`. -/
@[simp, grind =]
lemma natToBits_zero (n : ℕ) : natToBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToBits, List.replicate_succ, ih]

/-- `incBits` advances `natToBits n v` to `natToBits n (v + 1)` for all `n, v : ℕ`. -/
@[simp, grind =]
lemma incBits_natToBits (n v : ℕ) : incBits (natToBits n v) = natToBits n (v + 1) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [natToBits]
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv
    · simp [hv, show (v + 1) % 2 = 1 by omega, show (v + 1) / 2 = v / 2 by omega, incBits]
    · simp [hv, show (v + 1) % 2 = 0 by omega, show (v + 1) / 2 = v / 2 + 1 by omega, incBits, ih]

/-- For `v < 2 ^ n`, all `n` bits of `natToBits n v` are `true` iff `v = 2 ^ n - 1`. -/
lemma all_natToBits_eq_true_iff {n v : ℕ} (hv : v < 2 ^ n) :
    (natToBits n v).all id = true ↔ v = 2 ^ n - 1 := by
  induction n generalizing v with
  | zero => simp [natToBits]; omega
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hdiv : v / 2 < 2 ^ n := by rw [pow_succ] at hv; omega
    simp only [natToBits, List.all_cons, id_eq, Bool.and_eq_true, decide_eq_true_eq, ih hdiv]
    rw [pow_succ]; omega

/-- Initializer of the `n`-bit binary counter `while` loop (`List.replicate n false`). -/
def binaryCounterInit (n : ℕ) : List Bool := List.replicate n false

/-- Definitional unfolding of `Computability.binaryCounterInit`. -/
lemma binaryCounterInit_def (n : ℕ) : binaryCounterInit n = List.replicate n false := by rfl

/-- Step function of the `n`-bit binary counter `while` loop: halts returning `[true]` once all bits
of `s` are `true`, and otherwise continues with `incBits s`. -/
def binaryCounterStep (p : ℕ × List Bool) : List Bool :=
  if p.2.all id then [true, true] else false :: incBits p.2

/-- Definitional unfolding of `Computability.binaryCounterStep`. -/
lemma binaryCounterStep_def (p : ℕ × List Bool) :
    binaryCounterStep p = if p.2.all id then [true, true] else false :: incBits p.2 := by rfl

/-- `binaryCounterInit` is computable in polynomial time under `(unaryUnit, id)`. -/
theorem computableInPolyTime_binaryCounterInit :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) binaryCounterInit :=
  (computableInPolyTime_map (fun _ : Unit ↦ false)).reencode fun n ↦ by
    rw [binaryCounterInit_def, unaryUnit_def]; simp

private lemma range_all_getD_eq_all_id (s : List Bool) :
    ((List.range s.length).all fun i ↦ s.getD i false) = s.all id := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [List.range_succ_eq_map]
    · simp only [List.length_cons, List.range_succ_eq_map, List.all_cons, List.getD_cons_zero,
        List.all_map, Function.comp_def, List.getD_cons_succ, id_eq, Bool.true_and]
      exact ih

/-- `binaryCounterStep` is computable in polynomial time under
`(encodeProdList unaryUnit id, id)`. -/
theorem computableInPolyTime_binaryCounterStep :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) binaryCounterStep := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  have hs : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd unaryUnit (id : List Bool → List Bool)
  have hall_list : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun s : List Bool ↦ s.all id) :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).forall_lt
      computableInPolyTime_list_getD).of_eq range_all_getD_eq_all_id
  have hcont : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × List Bool ↦ false :: incBits p.2) :=
    ((computableInPolyTime_const enc encodeBool false).prodMk
      (hs.comp computableInPolyTime_incBits)).comp computableInPolyTime_list_cons
  exact ComputableInPolyTime.ite (hs.comp hall_list)
    (computableInPolyTime_const enc (id : List Bool → List Bool) [true, true]) hcont

/-- At every iteration `k ≤ 2 ^ n - 1`, the `n`-bit binary counter `while` loop has state
`natToBits n k`. -/
theorem whileState_binaryCounter {n k : ℕ} (hk : k ≤ 2 ^ n - 1) :
    whileState binaryCounterInit binaryCounterStep n k = natToBits n k := by
  induction k with
  | zero => simp [binaryCounterInit]
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hlt : k < 2 ^ n := by omega
    have hne : k ≠ 2 ^ n - 1 := by omega
    have hall : (natToBits n k).all id = false :=
      Bool.eq_false_iff.mpr (mt (all_natToBits_eq_true_iff hlt).mp hne)
    rw [whileState_succ, ih (by omega), binaryCounterStep_def]
    simp [hall]

/-- The `n`-bit binary counter `while` loop halts at exact iteration `2 ^ n - 1` for all `n : ℕ`. -/
theorem whileHaltsAt_binaryCounter (n : ℕ) :
    WhileHaltsAt binaryCounterInit binaryCounterStep n (2 ^ n - 1) := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [whileState_binaryCounter le_rfl, binaryCounterStep_def,
      (all_natToBits_eq_true_iff (by omega)).mpr rfl]; rfl
  · have hall : (natToBits n k).all id = false :=
      Bool.eq_false_iff.mpr (mt (all_natToBits_eq_true_iff (by omega)).mp (by omega))
    rw [whileState_binaryCounter (by omega), binaryCounterStep_def]; simp [hall]

/-- The `n`-bit binary counter `while` loop evaluates to `true` for every `n : ℕ`. -/
@[simp, grind =]
theorem evalWhileBool_binaryCounter (n : ℕ) :
    evalWhileBool binaryCounterInit binaryCounterStep n = true := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  rw [evalWhileBool_of_whileHaltsAt (whileHaltsAt_binaryCounter n),
    whileState_binaryCounter le_rfl, binaryCounterStep_def,
    (all_natToBits_eq_true_iff (by omega)).mpr rfl]; rfl

/-- Despite taking `2 ^ n - 1` (exponentially many) iterations on unary input `n`, the `n`-bit
binary counter `while` loop is computable in deterministic polynomial space via
`ComputableInPolySpace.evalWhileBool`. -/
theorem computableInPolySpace_binaryCounter :
    ComputableInPolySpace unaryUnit encodeBool
      (evalWhileBool binaryCounterInit binaryCounterStep) :=
  computableInPolyTime_binaryCounterInit.computableInPolySpace.evalWhileBool
    computableInPolyTime_binaryCounterStep.computableInPolySpace Polynomial.X fun n ↦
    ⟨2 ^ n - 1, whileHaltsAt_binaryCounter n, fun k hk ↦ by
      rw [whileState_binaryCounter hk, length_natToBits, Polynomial.eval_X, length_unaryUnit]⟩

/-- Combined exponential-time, polynomial-space `while`-loop benchmark under standard Lean axioms:
there exist polynomial-time `init` and `step` on `unaryUnit` whose `while` loop runs for exactly
`2 ^ n - 1` iterations in linear state space `≤ n` and is computable in polynomial space. -/
theorem exists_expTime_whileLoop_computableInPolySpace :
    ∃ (init : ℕ → List Bool) (step : ℕ × List Bool → List Bool),
      ComputableInPolyTime unaryUnit (id : List Bool → List Bool) init ∧
      ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool) step ∧
      (∀ n, WhileHaltsAt init step n (2 ^ n - 1)) ∧
      (∀ n k, k ≤ 2 ^ n - 1 → (whileState init step n k).length = n) ∧
      (∀ n, evalWhileBool init step n = true) ∧
      ComputableInPolySpace unaryUnit encodeBool (evalWhileBool init step) :=
  ⟨binaryCounterInit, binaryCounterStep, computableInPolyTime_binaryCounterInit,
    computableInPolyTime_binaryCounterStep, whileHaltsAt_binaryCounter,
    fun n k hk ↦ by rw [whileState_binaryCounter hk, length_natToBits],
    evalWhileBool_binaryCounter, computableInPolySpace_binaryCounter⟩

end BinaryCounterBenchmark
end Computability
