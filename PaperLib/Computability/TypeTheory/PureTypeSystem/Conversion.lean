/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Logic.Relation

/-!
# Pure Type System Syntax, Capture-Avoiding Substitution, and $\beta$-Confluence

This module formalizes the universe-polymorphic de Bruijn term syntax of Pure Type Systems (PTS)
over arbitrary sorts `S : Type u` and constants `C : Type v`, shifting and single-variable
capture-avoiding substitution, one-step $\beta$-reduction (`BetaStep`), $\beta$-conversion
(`BetaConv`), conversion modulo an auxiliary relation (`ConvUnder`), parallel $\beta$-reduction
(`ParRed`), Takahashi's complete development (`completeDev`), and the Church–Rosser / confluence
theorem for $\beta$-reduction via `PaperLib.Logic.ProofTheory.Rewriting`. All declarations live
in `namespace PaperLib.Computability.TypeTheory.PureTypeSystem` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.TypeTheory.PureTypeSystem.Term`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Term.arrow`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Term.comp`:
  de Bruijn PTS terms (`sort`, `var`, `const`, `app`, `lam`, `pi`), non-dependent arrows, and
  function composition.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.shift`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.subst`:
  index-lifting and capture-avoiding substitution along with their standard commutation and
  cancellation identities.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaStep`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.ConvUnder`:
  one-step $\beta$-reduction, $\beta$-convertibility, and convertibility modulo an auxiliary
  relation.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.ParRed`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.completeDev`:
  parallel $\beta$-reduction and Takahashi's complete parallel development.

## Main results

* `PaperLib.Computability.TypeTheory.PureTypeSystem.shift_zero`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.shift_shift_add`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.shift_shift_comm`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.shift_subst_ge`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.shift_subst_lt`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.subst_shift_cancel`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.subst_shift_self`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.subst_subst`:
  de Bruijn shifting and capture-avoiding substitution algebra.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.ParRed.takahashi`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.betaStep_isConfluent`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.betaStep_isChurchRosser`:
  Takahashi's parallel-reduction triangle property, confluence, and Church–Rosser theorem for
  `BetaStep`.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv.eq_of_isNormalForm`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv.sort_inj`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv.var_inj`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv.const_inj`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv.not_sort_pi`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv.pi_inj`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.BetaConv.lam_inj`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.betaConv_of_iterate_completeDev_eq`:
  normal-form uniqueness, constructor discrimination and injectivity, and $\beta$-convertibility
  from shared iterates of `completeDev`.

## References

* H. P. Barendregt, *Lambda Calculi with Types*, in *Handbook of Logic in Computer Science*,
  Vol. 2: Background: Computational Structures (S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum,
  eds.), Oxford University Press, 1992, pp. 117–309, ISBN 0-19-853761-1.
* H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed., Studies in Logic
  and the Foundations of Mathematics 103, North-Holland Publishing Co., Amsterdam, 1984, Ch. 3,
  ISBN 0-444-87508-5.
* M. Takahashi, *Parallel Reductions in $\lambda$-Calculus*, Information and Computation **118**
  (1995), no. 1, 120–127, doi:10.1006/inco.1995.1057.
* N. G. de Bruijn, *Lambda Calculus Notation with Nameless Dummies, a Tool for Automatic Formula
  Manipulation, with Application to the Church-Rosser Theorem*, Indagationes Mathematicae **34**
  (1972), 381–392, doi:10.1016/1385-7258(72)90034-0.

## Tags

pure type system, de Bruijn indices, beta reduction, confluence, Church-Rosser, Takahashi
-/

public section

namespace PaperLib.Computability.TypeTheory.PureTypeSystem

universe u v

/-! ### De Bruijn PTS Terms, Shifting, and Substitution -/

/-- De Bruijn syntax of Pure Type System (PTS) terms over sorts `S : Type u` and constants
`C : Type v`. -/
inductive Term (S : Type u) (C : Type v) : Type (max u v)
  /-- Sort constant $s \in S$. -/
  | sort : S → Term S C
  /-- Bound or free de Bruijn variable $\mathrm{var}(k)$ ($k \in \mathbb{N}$). -/
  | var : ℕ → Term S C
  /-- Constant symbol $c \in C$. -/
  | const : C → Term S C
  /-- Term application $M\,N$. -/
  | app : Term S C → Term S C → Term S C
  /-- Dependent $\lambda$-abstraction $\lambda (x : A).\, M$. -/
  | lam : Term S C → Term S C → Term S C
  /-- Dependent product $\Pi (x : A).\, B$. -/
  | pi : Term S C → Term S C → Term S C
  deriving DecidableEq, Repr

instance Term.instInhabited {S : Type u} {C : Type v} : Inhabited (Term S C) :=
  ⟨.var 0⟩

instance Term.instNontrivial {S : Type u} {C : Type v} : Nontrivial (Term S C) :=
  ⟨⟨.var 0, .var 1, fun h ↦ by cases h⟩⟩

section ShiftSubst

variable {S : Type u} {C : Type v}

/-- Shifts all de Bruijn indices `≥ c` in a term by `d`. -/
@[expose] def shift (d c : ℕ) : Term S C → Term S C
  | .sort s => .sort s
  | .var k => if k < c then .var k else .var (k + d)
  | .const a => .const a
  | .app M N => .app (shift d c M) (shift d c N)
  | .lam A M => .lam (shift d c A) (shift d (c + 1) M)
  | .pi A B => .pi (shift d c A) (shift d (c + 1) B)

/-- Shifting leaves sorts unchanged. -/
@[simp]
theorem shift_sort (d c : ℕ) (s : S) : shift (C := C) d c (.sort s) = .sort s :=
  rfl

/-- Shifting a de Bruijn variable increases indices `≥ c` by `d`. -/
@[simp]
theorem shift_var (d c k : ℕ) :
    shift (S := S) (C := C) d c (.var k) = if k < c then .var k else .var (k + d) :=
  rfl

/-- Shifting leaves constants unchanged. -/
@[simp]
theorem shift_const (d c : ℕ) (a : C) : shift (S := S) d c (.const a) = .const a :=
  rfl

/-- Shifting distributes over applications. -/
@[simp]
theorem shift_app (d c : ℕ) (M N : Term S C) :
    shift d c (.app M N) = .app (shift d c M) (shift d c N) :=
  rfl

/-- Shifting distributes over $\lambda$-abstractions, incrementing the cutoff inside the body. -/
@[simp]
theorem shift_lam (d c : ℕ) (A M : Term S C) :
    shift d c (.lam A M) = .lam (shift d c A) (shift d (c + 1) M) :=
  rfl

/-- Shifting distributes over $\Pi$-types, incrementing the cutoff inside the codomain. -/
@[simp]
theorem shift_pi (d c : ℕ) (A B : Term S C) :
    shift d c (.pi A B) = .pi (shift d c A) (shift d (c + 1) B) :=
  rfl

/-- Capture-avoiding substitution of `U` for de Bruijn variable `k`. -/
@[expose] def subst (k : ℕ) (U : Term S C) : Term S C → Term S C
  | .sort s => .sort s
  | .var i => if i < k then .var i else if i = k then shift k 0 U else .var (i - 1)
  | .const a => .const a
  | .app M N => .app (subst k U M) (subst k U N)
  | .lam A M => .lam (subst k U A) (subst (k + 1) U M)
  | .pi A B => .pi (subst k U A) (subst (k + 1) U B)

/-- Substitution leaves sorts unchanged. -/
@[simp]
theorem subst_sort (k : ℕ) (U : Term S C) (s : S) : subst k U (.sort s) = .sort s :=
  rfl

/-- Substitution on a de Bruijn variable preserves indices `< k`, substitutes `shift k 0 U` at `k`,
and decrements indices `> k`. -/
@[simp]
theorem subst_var (k : ℕ) (U : Term S C) (i : ℕ) :
    subst k U (.var i) =
      if i < k then .var i else if i = k then shift k 0 U else .var (i - 1) :=
  rfl

/-- Substitution leaves constants unchanged. -/
@[simp]
theorem subst_const (k : ℕ) (U : Term S C) (a : C) : subst k U (.const a) = .const a :=
  rfl

/-- Substitution distributes over applications. -/
@[simp]
theorem subst_app (k : ℕ) (U M N : Term S C) :
    subst k U (.app M N) = .app (subst k U M) (subst k U N) :=
  rfl

/-- Substitution distributes over $\lambda$-abstractions, incrementing the index inside the body. -/
@[simp]
theorem subst_lam (k : ℕ) (U A M : Term S C) :
    subst k U (.lam A M) = .lam (subst k U A) (subst (k + 1) U M) :=
  rfl

/-- Substitution distributes over $\Pi$-types, incrementing the index inside the codomain. -/
@[simp]
theorem subst_pi (k : ℕ) (U A B : Term S C) :
    subst k U (.pi A B) = .pi (subst k U A) (subst (k + 1) U B) :=
  rfl

/-- Non-dependent arrow type $A \to B = \Pi (\_ : A).\, (\uparrow_0^1 B)$. -/
@[expose] def Term.arrow (A B : Term S C) : Term S C :=
  .pi A (shift 1 0 B)

/-- Definitional expansion of `Term.arrow`. -/
theorem Term.arrow_def (A B : Term S C) : A.arrow B = .pi A (shift 1 0 B) :=
  rfl

/-- Function composition $\lambda (x : A).\, g\,(f\,x)$ on PTS terms. -/
@[expose] def Term.comp (A g f : Term S C) : Term S C :=
  .lam A (.app (shift 1 0 g) (.app (shift 1 0 f) (.var 0)))

/-- Definitional expansion of `Term.comp`. -/
theorem Term.comp_def (A g f : Term S C) :
    Term.comp A g f = .lam A (.app (shift 1 0 g) (.app (shift 1 0 f) (.var 0))) :=
  rfl

/-- Shifting by `0` is the identity on terms. -/
@[simp]
theorem shift_zero (c : ℕ) (M : Term S C) : shift 0 c M = M := by
  induction M generalizing c with
  | sort | const => rfl
  | var i =>
    simp only [shift_var]
    split_ifs <;> simp
  | app M N ihM ihN => simp [ihM, ihN]
  | lam A M ihA ihM => simp [ihA, ihM]
  | pi A B ihA ihB => simp [ihA, ihB]

/-- Coalescing adjacent shifts `shift d₂ k (shift d₁ c M)` when `c ≤ k ≤ c + d₁`. -/
theorem shift_shift_add {d₁ d₂ c k : ℕ} (hck : c ≤ k) (hkd : k ≤ c + d₁) (M : Term S C) :
    shift d₂ k (shift d₁ c M) = shift (d₁ + d₂) c M := by
  induction M generalizing c k with
  | sort | const => rfl
  | var i =>
    by_cases hic : i < c
    · have hik : i < k := by omega
      simp [shift_var, hic, hik]
    · have hnik : ¬ i + d₁ < k := by omega
      simp [shift_var, hic, hnik]
      omega
  | app M N ihM ihN => simp [ihM hck hkd, ihN hck hkd]
  | lam A M ihA ihM =>
    simp [ihA hck hkd, ihM (Nat.add_le_add_right hck 1) (by omega)]
  | pi A B ihA ihB =>
    simp [ihA hck hkd, ihB (Nat.add_le_add_right hck 1) (by omega)]

/-- Commuting shifts at nested cutoffs `k ≤ c`. -/
theorem shift_shift_comm {d₁ d₂ c k : ℕ} (hkc : k ≤ c) (M : Term S C) :
    shift d₁ (c + d₂) (shift d₂ k M) = shift d₂ k (shift d₁ c M) := by
  induction M generalizing c k with
  | sort | const => rfl
  | var i =>
    by_cases hik : i < k
    · have hic : i < c := by omega
      have hcd : i < c + d₂ := by omega
      simp [shift_var, hik, hic, hcd]
    · by_cases hic : i < c
      · have hcd : i + d₂ < c + d₂ := by omega
        simp [shift_var, hik, hic, hcd]
      · have hcd : ¬ i + d₂ < c + d₂ := by omega
        have hdk : ¬ i + d₁ < k := by omega
        simp [shift_var, hik, hic, hcd, hdk]
        omega
  | app M N ihM ihN => simp [ihM hkc, ihN hkc]
  | lam A M ihA ihM =>
    have h1 := ihA hkc
    have h2 := ihM (Nat.add_le_add_right hkc 1)
    simp only [shift_lam, h1]
    congr 1
    simpa [Nat.add_right_comm c 1 d₂] using h2
  | pi A B ihA ihB =>
    have h1 := ihA hkc
    have h2 := ihB (Nat.add_le_add_right hkc 1)
    simp only [shift_pi, h1]
    congr 1
    simpa [Nat.add_right_comm c 1 d₂] using h2

/-- Distributing `shift d c` over `subst k U M` when `c ≤ k`. -/
theorem shift_subst_ge {d c k : ℕ} (hck : c ≤ k) (U M : Term S C) :
    shift d c (subst k U M) = subst (k + d) U (shift d c M) := by
  induction M generalizing c k with
  | sort | const => rfl
  | var i =>
    by_cases hik : i < k
    · by_cases hic : i < c
      · have hkdi : i < k + d := by omega
        simp [subst_var, shift_var, hik, hic, hkdi]
      · have hkdi : i + d < k + d := by omega
        simp [subst_var, shift_var, hik, hic, hkdi]
    · by_cases hieq : i = k
      · subst hieq
        have hnic : ¬ i < c := by omega
        simp only [subst_var, lt_irrefl, ↓reduceIte, shift_var, hnic]
        exact shift_shift_add (Nat.zero_le c) (by omega) U
      · have hnic : ¬ i < c := by omega
        have hnim1 : ¬ i - 1 < c := by omega
        have hnk : ¬ i + d < k + d := by omega
        have hne : i + d ≠ k + d := by omega
        simp only [subst_var, hik, hieq, ↓reduceIte, shift_var, hnic, hnim1, hnk, hne]
        congr 1
        omega
  | app M N ihM ihN => simp [ihM hck, ihN hck]
  | lam A M ihA ihM =>
    simp only [subst_lam, shift_lam, ihA hck]
    congr 1
    simpa [Nat.add_right_comm k 1 d] using ihM (Nat.add_le_add_right hck 1)
  | pi A B ihA ihB =>
    simp only [subst_pi, shift_pi, ihA hck]
    congr 1
    simpa [Nat.add_right_comm k 1 d] using ihB (Nat.add_le_add_right hck 1)

/-- Shifting distributes over non-dependent arrows. -/
@[simp]
theorem shift_arrow (d c : ℕ) (A B : Term S C) :
    shift d c (A.arrow B) = (shift d c A).arrow (shift d c B) := by
  simp only [Term.arrow, shift_pi]
  congr 1
  exact shift_shift_comm (Nat.zero_le c) B

/-- Substituting distributes over non-dependent arrows. -/
@[simp]
theorem subst_arrow (k : ℕ) (U A B : Term S C) :
    subst k U (A.arrow B) = (subst k U A).arrow (subst k U B) := by
  simp only [Term.arrow, subst_pi]
  congr 1
  exact (shift_subst_ge (Nat.zero_le k) U B).symm

/-- Distributing `shift d c` over `subst k U M` when `k ≤ c`. -/
theorem shift_subst_lt {d c k : ℕ} (hkc : k ≤ c) (U M : Term S C) :
    shift d c (subst k U M) = subst k (shift d (c - k) U) (shift d (c + 1) M) := by
  induction M generalizing c k with
  | sort | const => rfl
  | var i =>
    by_cases hik : i < k
    · have hic1 : i < c + 1 := by omega
      have hic : i < c := by omega
      simp [subst_var, shift_var, hik, hic1, hic]
    · by_cases hieq : i = k
      · subst hieq
        have hic1 : i < c + 1 := by omega
        simp only [subst_var, lt_irrefl, ↓reduceIte, shift_var, hic1]
        have hsub : (c - i) + i = c := Nat.sub_add_cancel hkc
        simpa [hsub] using
          (shift_shift_comm (S := S) (C := C) (d₁ := d) (d₂ := i) (c := c - i) (k := 0)
            (Nat.zero_le _) U)
      · by_cases hic1 : i < c + 1
        · have him1 : i - 1 < c := by omega
          simp [subst_var, shift_var, hik, hieq, hic1, him1]
        · have hnim1 : ¬ i - 1 < c := by omega
          have hnikd : ¬ i + d < k := by omega
          have hnekd : i + d ≠ k := by omega
          simp only [subst_var, hik, hieq, ↓reduceIte, shift_var, hic1, hnim1, hnikd, hnekd]
          congr 1
          omega
  | app M N ihM ihN => simp [ihM hkc, ihN hkc]
  | lam A M ihA ihM =>
    simp only [subst_lam, shift_lam, ihA hkc]
    congr 1
    simpa [Nat.add_sub_add_right] using ihM (Nat.add_le_add_right hkc 1)
  | pi A B ihA ihB =>
    simp only [subst_pi, shift_pi, ihA hkc]
    congr 1
    simpa [Nat.add_sub_add_right] using ihB (Nat.add_le_add_right hkc 1)

/-- Substituting at index `k` inside a block shifted by `d ≥ 1` at `c ≤ k < c + d` drops one
level of shift. -/
theorem subst_shift_cancel {d k c : ℕ} (hck : c ≤ k) (hkd : k < c + d) (U M : Term S C) :
    subst k U (shift d c M) = shift (d - 1) c M := by
  induction M generalizing c k with
  | sort | const => rfl
  | var i =>
    by_cases hic : i < c
    · have hik : i < k := by omega
      simp [shift_var, subst_var, hic, hik]
    · have hnik : ¬ i + d < k := by omega
      have hnek : i + d ≠ k := by omega
      simp only [shift_var, subst_var, hic, ↓reduceIte, hnik, hnek]
      congr 1
      omega
  | app M N ihM ihN => simp [ihM hck hkd, ihN hck hkd]
  | lam A M ihA ihM =>
    simp [ihA hck hkd, ihM (Nat.add_le_add_right hck 1) (by omega)]
  | pi A B ihA ihB =>
    simp [ihA hck hkd, ihB (Nat.add_le_add_right hck 1) (by omega)]

/-- Substituting into a freshly shifted term `shift 1 k M` recovers `M`. -/
@[simp]
theorem subst_shift_self (k : ℕ) (U M : Term S C) :
    subst k U (shift 1 k M) = M := by
  simpa using subst_shift_cancel (d := 1) (k := k) (c := k) le_rfl (Nat.lt_succ_self k) U M

/-- Substitution composition lemma: for `k ≤ j`,
`subst j V (subst k U M) = subst k (subst (j - k) V U) (subst (j + 1) V M)`. -/
theorem subst_subst {k j : ℕ} (hkj : k ≤ j) (U V M : Term S C) :
    subst j V (subst k U M) = subst k (subst (j - k) V U) (subst (j + 1) V M) := by
  induction M generalizing k j with
  | sort | const => rfl
  | var i =>
    by_cases hik : i < k
    · have hij : i < j + 1 := by omega
      have hij0 : i < j := by omega
      simp [subst_var, hik, hij, hij0]
    · by_cases heqk : i = k
      · subst heqk
        have hij1 : i < j + 1 := by omega
        simp only [subst_var, lt_irrefl, ↓reduceIte, hij1]
        simpa [Nat.sub_add_cancel hkj] using
          (shift_subst_ge (d := i) (c := 0) (k := j - i) (Nat.zero_le _) V U).symm
      · by_cases hij1 : i < j + 1
        · have hijm : i - 1 < j := by omega
          simp [subst_var, hik, heqk, hij1, hijm]
        · by_cases heqj1 : i = j + 1
          · subst heqj1
            have hlt : ¬ j + 1 < k := by omega
            have hne : j + 1 ≠ k := by omega
            simp only [subst_var, hlt, ↓reduceIte, hne, Nat.add_sub_cancel, lt_irrefl]
            exact (subst_shift_cancel (d := j + 1) (c := 0) (Nat.zero_le k) (by omega) _ V).symm
          · have h1 : ¬ i - 1 < j := by omega
            have h2 : i - 1 ≠ j := by omega
            have h3 : ¬ i - 1 < k := by omega
            have h4 : i - 1 ≠ k := by omega
            simp only [subst_var, hik, heqk, hij1, heqj1, ↓reduceIte, h1, h2, h3, h4]
  | app M N ihM ihN => simp [ihM hkj, ihN hkj]
  | lam A M ihA ihM =>
    simp only [subst_lam, ihA hkj]
    congr 1
    simpa [Nat.add_sub_add_right] using ihM (Nat.add_le_add_right hkj 1)
  | pi A B ihA ihB =>
    simp only [subst_pi, ihA hkj]
    congr 1
    simpa [Nat.add_sub_add_right] using ihB (Nat.add_le_add_right hkj 1)

end ShiftSubst

/-! ### $\beta$-Reduction, Auxiliary Conversion, and Parallel Reduction Confluence -/

section BetaAndConfluence

variable {S : Type u} {C : Type v}

/-- One-step full $\beta$-reduction on PTS terms. -/
inductive BetaStep : Term S C → Term S C → Prop
  /-- Root $\beta$-contraction $(\lambda A.\, M)\,N \to_\beta M[0 := N]$. -/
  | beta (A M N : Term S C) : BetaStep (.app (.lam A M) N) (subst 0 N M)
  /-- Left application congruence. -/
  | appLeft {M₁ M₂ N : Term S C} : BetaStep M₁ M₂ → BetaStep (.app M₁ N) (.app M₂ N)
  /-- Right application congruence. -/
  | appRight {M N₁ N₂ : Term S C} : BetaStep N₁ N₂ → BetaStep (.app M N₁) (.app M N₂)
  /-- $\lambda$-domain congruence. -/
  | lamDom {A₁ A₂ M : Term S C} : BetaStep A₁ A₂ → BetaStep (.lam A₁ M) (.lam A₂ M)
  /-- $\lambda$-body congruence. -/
  | lamBody {A M₁ M₂ : Term S C} : BetaStep M₁ M₂ → BetaStep (.lam A M₁) (.lam A M₂)
  /-- $\Pi$-domain congruence. -/
  | piDom {A₁ A₂ B : Term S C} : BetaStep A₁ A₂ → BetaStep (.pi A₁ B) (.pi A₂ B)
  /-- $\Pi$-codomain congruence. -/
  | piBody {A B₁ B₂ : Term S C} : BetaStep B₁ B₂ → BetaStep (.pi A B₁) (.pi A B₂)

/-- Standard $\beta$-convertibility on PTS terms (`Relation.EqvGen BetaStep`). -/
@[expose] def BetaConv (M N : Term S C) : Prop :=
  Relation.EqvGen BetaStep M N

/-- Definitional expansion of `BetaConv`. -/
theorem betaConv_def (M N : Term S C) : BetaConv M N = Relation.EqvGen BetaStep M N :=
  rfl

/-- Convertibility generated by $\beta$-reduction together with an auxiliary relation `R`. -/
@[expose] def ConvUnder (R : Term S C → Term S C → Prop) (M N : Term S C) : Prop :=
  Relation.EqvGen (fun a b ↦ BetaStep a b ∨ R a b) M N

/-- Definitional expansion of `ConvUnder`. -/
theorem convUnder_def (R : Term S C → Term S C → Prop) (M N : Term S C) :
    ConvUnder R M N = Relation.EqvGen (fun a b ↦ BetaStep a b ∨ R a b) M N :=
  rfl

/-- Reflexivity of `ConvUnder R`. -/
theorem ConvUnder.refl (R : Term S C → Term S C → Prop) (M : Term S C) : ConvUnder R M M :=
  Relation.EqvGen.refl M

/-- Symmetry of `ConvUnder R`. -/
theorem ConvUnder.symm {R : Term S C → Term S C → Prop} {M N : Term S C}
    (h : ConvUnder R M N) : ConvUnder R N M :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `ConvUnder R`. -/
theorem ConvUnder.trans {R : Term S C → Term S C → Prop} {M N P : Term S C}
    (h₁ : ConvUnder R M N) (h₂ : ConvUnder R N P) : ConvUnder R M P :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Lift $\beta$-convertibility into `ConvUnder R`. -/
theorem ConvUnder.of_betaConv {R : Term S C → Term S C → Prop} {M N : Term S C}
    (h : BetaConv M N) : ConvUnder R M N :=
  Relation.EqvGen.mono (fun _ _ hb ↦ Or.inl hb) M N h

/-- Introduce `ConvUnder R` from a single auxiliary relation step. -/
theorem ConvUnder.of_rel {R : Term S C → Term S C → Prop} {M N : Term S C}
    (h : R M N) : ConvUnder R M N :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Convertibility with an empty auxiliary relation coincides with $\beta$-convertibility. -/
theorem betaConv_eq_convUnder_false :
    (BetaConv : Term S C → Term S C → Prop) = ConvUnder (fun _ _ ↦ False) := by
  funext M N
  apply propext
  refine ⟨ConvUnder.of_betaConv, fun h ↦ ?_⟩
  exact Relation.EqvGen.mono (fun _ _ hr ↦ hr.elim id False.elim) M N h

/-- Reflexivity of $\beta$-convertibility. -/
theorem BetaConv.refl (M : Term S C) : BetaConv M M :=
  Relation.EqvGen.refl M

/-- Symmetry of $\beta$-convertibility. -/
theorem BetaConv.symm {M N : Term S C} (h : BetaConv M N) : BetaConv N M :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of $\beta$-convertibility. -/
theorem BetaConv.trans {M N P : Term S C} (h₁ : BetaConv M N) (h₂ : BetaConv N P) :
    BetaConv M P :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Lift a single $\beta$-reduction step to $\beta$-convertibility. -/
theorem BetaConv.of_step {M N : Term S C} (h : BetaStep M N) : BetaConv M N :=
  Relation.EqvGen.rel _ _ h

/-- Root $\beta$-contraction as $\beta$-convertibility. -/
theorem BetaConv.beta (A M N : Term S C) :
    BetaConv (.app (.lam A M) N) (subst 0 N M) :=
  BetaConv.of_step (.beta A M N)

/-- Lift multi-step $\beta$-reduction to $\beta$-convertibility. -/
theorem BetaConv.of_reflTransGen {M N : Term S C} (h : Relation.ReflTransGen BetaStep M N) :
    BetaConv M N :=
  Relation.reflTransGen_le_eqvGen BetaStep M N h

private theorem BetaConv.map {f : Term S C → Term S C}
    (hf : ∀ {a b : Term S C}, BetaStep a b → BetaStep (f a) (f b))
    {M N : Term S C} (h : BetaConv M N) : BetaConv (f M) (f N) := by
  induction h with
  | rel _ _ hstep => exact .of_step (hf hstep)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Left application congruence for $\beta$-convertibility. -/
theorem BetaConv.appLeft {M₁ M₂ N : Term S C} (h : BetaConv M₁ M₂) :
    BetaConv (.app M₁ N) (.app M₂ N) :=
  BetaConv.map (fun hb ↦ .appLeft hb) h

/-- Right application congruence for $\beta$-convertibility. -/
theorem BetaConv.appRight {M N₁ N₂ : Term S C} (h : BetaConv N₁ N₂) :
    BetaConv (.app M N₁) (.app M N₂) :=
  BetaConv.map (fun hb ↦ .appRight hb) h

/-- Application congruence for $\beta$-convertibility. -/
theorem BetaConv.app {M₁ M₂ N₁ N₂ : Term S C} (hM : BetaConv M₁ M₂) (hN : BetaConv N₁ N₂) :
    BetaConv (.app M₁ N₁) (.app M₂ N₂) :=
  (BetaConv.appLeft hM).trans (BetaConv.appRight hN)

/-- $\lambda$-domain congruence for $\beta$-convertibility. -/
theorem BetaConv.lamDom {A₁ A₂ M : Term S C} (h : BetaConv A₁ A₂) :
    BetaConv (.lam A₁ M) (.lam A₂ M) :=
  BetaConv.map (fun hb ↦ .lamDom hb) h

/-- $\lambda$-body congruence for $\beta$-convertibility. -/
theorem BetaConv.lamBody {A M₁ M₂ : Term S C} (h : BetaConv M₁ M₂) :
    BetaConv (.lam A M₁) (.lam A M₂) :=
  BetaConv.map (fun hb ↦ .lamBody hb) h

/-- $\lambda$-abstraction congruence for $\beta$-convertibility. -/
theorem BetaConv.lam {A₁ A₂ M₁ M₂ : Term S C} (hA : BetaConv A₁ A₂) (hM : BetaConv M₁ M₂) :
    BetaConv (.lam A₁ M₁) (.lam A₂ M₂) :=
  (BetaConv.lamDom hA).trans (BetaConv.lamBody hM)

/-- $\Pi$-domain congruence for $\beta$-convertibility. -/
theorem BetaConv.piDom {A₁ A₂ B : Term S C} (h : BetaConv A₁ A₂) :
    BetaConv (.pi A₁ B) (.pi A₂ B) :=
  BetaConv.map (fun hb ↦ .piDom hb) h

/-- $\Pi$-codomain congruence for $\beta$-convertibility. -/
theorem BetaConv.piBody {A B₁ B₂ : Term S C} (h : BetaConv B₁ B₂) :
    BetaConv (.pi A B₁) (.pi A B₂) :=
  BetaConv.map (fun hb ↦ .piBody hb) h

/-- $\Pi$-type congruence for $\beta$-convertibility. -/
theorem BetaConv.pi {A₁ A₂ B₁ B₂ : Term S C} (hA : BetaConv A₁ A₂) (hB : BetaConv B₁ B₂) :
    BetaConv (.pi A₁ B₁) (.pi A₂ B₂) :=
  (BetaConv.piDom hA).trans (BetaConv.piBody hB)

/-- Shifting preserves one-step $\beta$-reduction. -/
theorem BetaStep.shift {M N : Term S C} (d c : ℕ) (h : BetaStep M N) :
    BetaStep (PureTypeSystem.shift d c M) (PureTypeSystem.shift d c N) := by
  induction h generalizing c with
  | beta A M N =>
    have hs := shift_subst_lt (S := S) (C := C) (d := d) (c := c) (k := 0) (Nat.zero_le c) N M
    simp only [Nat.sub_zero] at hs
    simpa [shift_app, shift_lam, hs] using
      BetaStep.beta (PureTypeSystem.shift d c A) (PureTypeSystem.shift d (c + 1) M)
        (PureTypeSystem.shift d c N)
  | appLeft _ ih => exact .appLeft (ih c)
  | appRight _ ih => exact .appRight (ih c)
  | lamDom _ ih => exact .lamDom (ih c)
  | lamBody _ ih => exact .lamBody (ih (c + 1))
  | piDom _ ih => exact .piDom (ih c)
  | piBody _ ih => exact .piBody (ih (c + 1))

/-- Substitution into the target preserves one-step $\beta$-reduction. -/
theorem BetaStep.subst {M₁ M₂ : Term S C} (k : ℕ) (U : Term S C) (h : BetaStep M₁ M₂) :
    BetaStep (PureTypeSystem.subst k U M₁) (PureTypeSystem.subst k U M₂) := by
  induction h generalizing k with
  | beta A M N =>
    have hs := subst_subst (S := S) (C := C) (k := 0) (j := k) (Nat.zero_le k) N U M
    simp only [Nat.sub_zero] at hs
    simpa [subst_app, subst_lam, hs] using
      BetaStep.beta (PureTypeSystem.subst k U A) (PureTypeSystem.subst (k + 1) U M)
        (PureTypeSystem.subst k U N)
  | appLeft _ ih => exact .appLeft (ih k)
  | appRight _ ih => exact .appRight (ih k)
  | lamDom _ ih => exact .lamDom (ih k)
  | lamBody _ ih => exact .lamBody (ih (k + 1))
  | piDom _ ih => exact .piDom (ih k)
  | piBody _ ih => exact .piBody (ih (k + 1))

/-- Shifting preserves $\beta$-convertibility. -/
theorem BetaConv.shift {M N : Term S C} (d c : ℕ) (h : BetaConv M N) :
    BetaConv (shift d c M) (shift d c N) :=
  BetaConv.map (fun hb ↦ hb.shift d c) h

/-- Non-dependent arrow congruence for $\beta$-convertibility. -/
theorem BetaConv.arrow {A₁ A₂ B₁ B₂ : Term S C} (hA : BetaConv A₁ A₂) (hB : BetaConv B₁ B₂) :
    BetaConv (A₁.arrow B₁) (A₂.arrow B₂) :=
  BetaConv.pi hA (hB.shift 1 0)

/-- Function composition congruence for $\beta$-convertibility. -/
theorem BetaConv.comp {A₁ A₂ g₁ g₂ f₁ f₂ : Term S C}
    (hA : BetaConv A₁ A₂) (hg : BetaConv g₁ g₂) (hf : BetaConv f₁ f₂) :
    BetaConv (Term.comp A₁ g₁ f₁) (Term.comp A₂ g₂ f₂) :=
  BetaConv.lam hA (BetaConv.app (hg.shift 1 0) (BetaConv.app (hf.shift 1 0) (.refl (.var 0))))

/-- Substituting into the argument preserves $\beta$-convertibility. -/
theorem BetaConv.subst_right {U₁ U₂ : Term S C} (k : ℕ) (M : Term S C) (h : BetaConv U₁ U₂) :
    BetaConv (subst k U₁ M) (subst k U₂ M) := by
  induction M generalizing k with
  | sort | const => exact .refl _
  | var i =>
    simp only [subst_var]
    split_ifs
    · exact .refl _
    · exact h.shift k 0
    · exact .refl _
  | app M N ihM ihN => exact (ihM k).app (ihN k)
  | lam A M ihA ihM => exact (ihA k).lam (ihM (k + 1))
  | pi A B ihA ihB => exact (ihA k).pi (ihB (k + 1))

/-- Substitution in both target and argument preserves $\beta$-convertibility. -/
theorem BetaConv.subst {M₁ M₂ U₁ U₂ : Term S C} (k : ℕ)
    (hM : BetaConv M₁ M₂) (hU : BetaConv U₁ U₂) :
    BetaConv (subst k U₁ M₁) (subst k U₂ M₂) :=
  (BetaConv.map (fun hb ↦ hb.subst k U₁) hM).trans (BetaConv.subst_right k M₂ hU)

/-- Parallel $\beta$-reduction for Takahashi's confluence proof. -/
inductive ParRed : Term S C → Term S C → Prop
  /-- Reflexivity on sorts. -/
  | sort (s : S) : ParRed (.sort s) (.sort s)
  /-- Reflexivity on variables. -/
  | var (k : ℕ) : ParRed (.var k) (.var k)
  /-- Reflexivity on constants. -/
  | const (a : C) : ParRed (.const a) (.const a)
  /-- Parallel application congruence. -/
  | app {M₁ M₂ N₁ N₂ : Term S C} :
      ParRed M₁ M₂ → ParRed N₁ N₂ → ParRed (.app M₁ N₁) (.app M₂ N₂)
  /-- Parallel $\lambda$-abstraction congruence. -/
  | lam {A₁ A₂ M₁ M₂ : Term S C} :
      ParRed A₁ A₂ → ParRed M₁ M₂ → ParRed (.lam A₁ M₁) (.lam A₂ M₂)
  /-- Parallel $\Pi$-type congruence. -/
  | pi {A₁ A₂ B₁ B₂ : Term S C} :
      ParRed A₁ A₂ → ParRed B₁ B₂ → ParRed (.pi A₁ B₁) (.pi A₂ B₂)
  /-- Parallel root $\beta$-contraction. -/
  | beta {A₁ A₂ M₁ M₂ N₁ N₂ : Term S C} :
      ParRed A₁ A₂ → ParRed M₁ M₂ → ParRed N₁ N₂ →
      ParRed (.app (.lam A₁ M₁) N₁) (subst 0 N₂ M₂)

/-- Reflexivity of parallel $\beta$-reduction. -/
theorem ParRed.refl (M : Term S C) : ParRed M M := by
  induction M with
  | sort s => exact .sort s
  | var k => exact .var k
  | const a => exact .const a
  | app M N ihM ihN => exact .app ihM ihN
  | lam A M ihA ihM => exact .lam ihA ihM
  | pi A B ihA ihB => exact .pi ihA ihB

/-- Every one-step $\beta$-reduction is a parallel $\beta$-reduction. -/
theorem ParRed.of_betaStep {M N : Term S C} (h : BetaStep M N) : ParRed M N := by
  induction h with
  | beta A M N => exact .beta (.refl A) (.refl M) (.refl N)
  | appLeft _ ih => exact .app ih (.refl _)
  | appRight _ ih => exact .app (.refl _) ih
  | lamDom _ ih => exact .lam ih (.refl _)
  | lamBody _ ih => exact .lam (.refl _) ih
  | piDom _ ih => exact .pi ih (.refl _)
  | piBody _ ih => exact .pi (.refl _) ih

private theorem reflTransGen_betaStep_map {f : Term S C → Term S C}
    (hf : ∀ {a b : Term S C}, BetaStep a b → BetaStep (f a) (f b))
    {M N : Term S C} (h : Relation.ReflTransGen BetaStep M N) :
    Relation.ReflTransGen BetaStep (f M) (f N) :=
  Relation.ReflTransGen.lift f (fun _ _ hstep ↦ hf hstep) _ _ h

private theorem reflTransGen_betaStep_app {M₁ M₂ N₁ N₂ : Term S C}
    (hM : Relation.ReflTransGen BetaStep M₁ M₂) (hN : Relation.ReflTransGen BetaStep N₁ N₂) :
    Relation.ReflTransGen BetaStep (.app M₁ N₁) (.app M₂ N₂) :=
  (reflTransGen_betaStep_map (fun h ↦ .appLeft h) hM).trans
    (reflTransGen_betaStep_map (fun h ↦ .appRight h) hN)

private theorem reflTransGen_betaStep_lam_pair {A₁ A₂ M₁ M₂ : Term S C}
    (hA : Relation.ReflTransGen BetaStep A₁ A₂) (hM : Relation.ReflTransGen BetaStep M₁ M₂) :
    Relation.ReflTransGen BetaStep (.lam A₁ M₁) (.lam A₂ M₂) :=
  (reflTransGen_betaStep_map (fun h ↦ .lamDom h) hA).trans
    (reflTransGen_betaStep_map (fun h ↦ .lamBody h) hM)

private theorem reflTransGen_betaStep_pi_pair {A₁ A₂ B₁ B₂ : Term S C}
    (hA : Relation.ReflTransGen BetaStep A₁ A₂) (hB : Relation.ReflTransGen BetaStep B₁ B₂) :
    Relation.ReflTransGen BetaStep (.pi A₁ B₁) (.pi A₂ B₂) :=
  (reflTransGen_betaStep_map (fun h ↦ .piDom h) hA).trans
    (reflTransGen_betaStep_map (fun h ↦ .piBody h) hB)

/-- Every parallel $\beta$-reduction step decomposes into zero or more single $\beta$-steps. -/
theorem ParRed.reflTransGen_betaStep {M N : Term S C} (h : ParRed M N) :
    Relation.ReflTransGen BetaStep M N := by
  induction h with
  | sort | var | const => exact .refl
  | app _ _ ihM ihN => exact reflTransGen_betaStep_app ihM ihN
  | lam _ _ ihA ihM => exact reflTransGen_betaStep_lam_pair ihA ihM
  | pi _ _ ihA ihB => exact reflTransGen_betaStep_pi_pair ihA ihB
  | beta _ _ _ ihA ihM ihN =>
    exact (reflTransGen_betaStep_app (reflTransGen_betaStep_lam_pair ihA ihM) ihN).tail
      (BetaStep.beta _ _ _)

/-- Shifting preserves parallel $\beta$-reduction. -/
theorem ParRed.shift {M N : Term S C} (d c : ℕ) (h : ParRed M N) :
    ParRed (shift d c M) (shift d c N) := by
  induction h generalizing c with
  | sort s => exact .sort s
  | var k => exact .refl _
  | const a => exact .const a
  | app _ _ ihM ihN => exact .app (ihM c) (ihN c)
  | lam _ _ ihA ihM => exact .lam (ihA c) (ihM (c + 1))
  | pi _ _ ihA ihB => exact .pi (ihA c) (ihB (c + 1))
  | @beta A₁ A₂ M₁ M₂ N₁ N₂ _ _ _ ihA ihM ihN =>
    have hs := shift_subst_lt (S := S) (C := C) (d := d) (c := c) (k := 0) (Nat.zero_le c) N₂ M₂
    simp only [Nat.sub_zero] at hs
    simpa [shift_app, shift_lam, hs] using ParRed.beta (ihA c) (ihM (c + 1)) (ihN c)

/-- Substitution preserves parallel $\beta$-reduction. -/
theorem ParRed.subst {M₁ M₂ U₁ U₂ : Term S C} (k : ℕ)
    (hM : ParRed M₁ M₂) (hU : ParRed U₁ U₂) :
    ParRed (subst k U₁ M₁) (subst k U₂ M₂) := by
  induction hM generalizing k with
  | sort s => exact .sort s
  | var i =>
    simp only [subst_var]
    split_ifs
    · exact .var i
    · exact hU.shift k 0
    · exact .var (i - 1)
  | const a => exact .const a
  | app _ _ ihM ihN => exact .app (ihM k) (ihN k)
  | lam _ _ ihA ihM => exact .lam (ihA k) (ihM (k + 1))
  | pi _ _ ihA ihB => exact .pi (ihA k) (ihB (k + 1))
  | @beta A₁ A₂ M₁ M₂ N₁ N₂ _ _ _ ihA ihM ihN =>
    have hs := subst_subst (S := S) (C := C) (k := 0) (j := k) (Nat.zero_le k) N₂ U₂ M₂
    simp only [Nat.sub_zero] at hs
    simpa [subst_app, subst_lam, hs] using ParRed.beta (ihA k) (ihM (k + 1)) (ihN k)

/-- Takahashi's complete parallel development of a PTS term. -/
@[expose] def completeDev : Term S C → Term S C
  | .sort s => .sort s
  | .var k => .var k
  | .const a => .const a
  | .app (.lam _ M) N => subst 0 (completeDev N) (completeDev M)
  | .app M N => .app (completeDev M) (completeDev N)
  | .lam A M => .lam (completeDev A) (completeDev M)
  | .pi A B => .pi (completeDev A) (completeDev B)

/-- Takahashi triangle property: every parallel reduct of `M` reduces in one parallel step to
`completeDev M`. -/
theorem ParRed.takahashi {M N : Term S C} (h : ParRed M N) : ParRed N (completeDev M) := by
  induction h with
  | sort s => exact .sort s
  | var k => exact .var k
  | const a => exact .const a
  | @app M₁ M₂ N₁ N₂ hM _ ihM ihN =>
    cases M₁ with
    | lam A₁ M₁' =>
      cases hM with
      | lam _ hM' =>
        cases ihM with
        | lam _ ihM' =>
          simpa [completeDev] using ParRed.beta (.refl _) ihM' ihN
    | sort | var | const | app | pi =>
      exact .app ihM ihN
  | lam _ _ ihA ihM => exact .lam ihA ihM
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | beta _ _ _ _ ihM ihN =>
    simpa [completeDev] using ParRed.subst 0 ihM ihN

/-- Every term reduces in one parallel step to its complete development. -/
theorem ParRed.to_completeDev (M : Term S C) : ParRed M (completeDev M) :=
  (ParRed.refl M).takahashi

/-- Parallel $\beta$-reduction satisfies the diamond property. -/
theorem ParRed.diamond {M N₁ N₂ : Term S C} (h₁ : ParRed M N₁) (h₂ : ParRed M N₂) :
    ∃ P : Term S C, ParRed N₁ P ∧ ParRed N₂ P :=
  ⟨completeDev M, h₁.takahashi, h₂.takahashi⟩

/-- Every parallel reduction is semi-confluent by Takahashi's diamond property. -/
theorem ParRed.isSemiConfluent : Relation.IsSemiConfluent (ParRed (S := S) (C := C)) := by
  intro a b c hab hac
  induction hac using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact ⟨b, .refl, .single hab⟩
  | head hay _ ih =>
    rcases ParRed.diamond hab hay with ⟨d, hbd, hyd⟩
    rcases ih d hyd with ⟨e, hde, hce⟩
    exact ⟨e, .head hbd hde, hce⟩

/-- Parallel $\beta$-reduction is confluent. -/
theorem ParRed.isConfluent : Relation.IsConfluent (ParRed (S := S) (C := C)) :=
  Relation.strip_lemma ParRed.isSemiConfluent

/-- Multi-step parallel $\beta$-reduction coincides with multi-step one-step $\beta$-reduction. -/
theorem reflTransGen_parRed_iff_reflTransGen_betaStep {M N : Term S C} :
    Relation.ReflTransGen ParRed M N ↔ Relation.ReflTransGen BetaStep M N := by
  refine ⟨fun h ↦ ?_, Relation.ReflTransGen.mono (fun _ _ ↦ ParRed.of_betaStep) M N⟩
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans hstep.reflTransGen_betaStep

/-- Single-step $\beta$-reduction is confluent (`Relation.IsConfluent BetaStep`). -/
theorem betaStep_isConfluent : Relation.IsConfluent (BetaStep (S := S) (C := C)) := by
  intro a b c hab hac
  rcases ParRed.isConfluent a b c
      (reflTransGen_parRed_iff_reflTransGen_betaStep.mpr hab)
      (reflTransGen_parRed_iff_reflTransGen_betaStep.mpr hac) with ⟨d, hbd, hcd⟩
  exact ⟨d, reflTransGen_parRed_iff_reflTransGen_betaStep.mp hbd,
    reflTransGen_parRed_iff_reflTransGen_betaStep.mp hcd⟩

/-- Single-step $\beta$-reduction satisfies the Church–Rosser property
(`Relation.IsChurchRosser BetaStep`). -/
theorem betaStep_isChurchRosser : Relation.IsChurchRosser (BetaStep (S := S) (C := C)) :=
  betaStep_isConfluent.isChurchRosser

/-- Two $\beta$-convertible normal forms are syntactically equal. -/
theorem BetaConv.eq_of_isNormalForm {M N : Term S C} (h : BetaConv M N)
    (hM : Relation.IsNormalForm BetaStep M) (hN : Relation.IsNormalForm BetaStep N) :
    M = N :=
  Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent betaStep_isConfluent h hM hN

/-- Every sort `.sort s` is in $\beta$-normal form. -/
theorem isNormalForm_betaStep_sort (s : S) :
    Relation.IsNormalForm (BetaStep (C := C)) (.sort s) := by
  intro _ h
  cases h

/-- Every variable `.var k` is in $\beta$-normal form. -/
theorem isNormalForm_betaStep_var (k : ℕ) :
    Relation.IsNormalForm (BetaStep (S := S) (C := C)) (.var k) := by
  intro _ h
  cases h

/-- Every constant `.const a` is in $\beta$-normal form. -/
theorem isNormalForm_betaStep_const (a : C) :
    Relation.IsNormalForm (BetaStep (S := S)) (.const a) := by
  intro _ h
  cases h

private theorem reflTransGen_betaStep_lam {A M P : Term S C}
    (h : Relation.ReflTransGen BetaStep (.lam A M) P) :
    ∃ A' M', P = .lam A' M' ∧
      Relation.ReflTransGen BetaStep A A' ∧ Relation.ReflTransGen BetaStep M M' := by
  have haux : ∀ X, Relation.ReflTransGen BetaStep X P →
      ∀ A₀ M₀, X = .lam A₀ M₀ →
        ∃ A' M', P = .lam A' M' ∧
          Relation.ReflTransGen BetaStep A₀ A' ∧ Relation.ReflTransGen BetaStep M₀ M' := by
    intro X hXP
    induction hXP using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro A₀ M₀ hX
      subst hX
      exact ⟨A₀, M₀, rfl, .refl, .refl⟩
    | head hstep _ ih =>
      intro A₀ M₀ hX
      subst hX
      cases hstep with
      | lamDom hA =>
        rcases ih _ _ rfl with ⟨A', M', rfl, hAA', hMM'⟩
        exact ⟨A', M', rfl, .head hA hAA', hMM'⟩
      | lamBody hM =>
        rcases ih _ _ rfl with ⟨A', M', rfl, hAA', hMM'⟩
        exact ⟨A', M', rfl, hAA', .head hM hMM'⟩
  exact haux (.lam A M) h A M rfl

private theorem reflTransGen_betaStep_pi {A B P : Term S C}
    (h : Relation.ReflTransGen BetaStep (.pi A B) P) :
    ∃ A' B', P = .pi A' B' ∧
      Relation.ReflTransGen BetaStep A A' ∧ Relation.ReflTransGen BetaStep B B' := by
  have haux : ∀ X, Relation.ReflTransGen BetaStep X P →
      ∀ A₀ B₀, X = .pi A₀ B₀ →
        ∃ A' B', P = .pi A' B' ∧
          Relation.ReflTransGen BetaStep A₀ A' ∧ Relation.ReflTransGen BetaStep B₀ B' := by
    intro X hXP
    induction hXP using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro A₀ B₀ hX
      subst hX
      exact ⟨A₀, B₀, rfl, .refl, .refl⟩
    | head hstep _ ih =>
      intro A₀ B₀ hX
      subst hX
      cases hstep with
      | piDom hA =>
        rcases ih _ _ rfl with ⟨A', B', rfl, hAA', hBB'⟩
        exact ⟨A', B', rfl, .head hA hAA', hBB'⟩
      | piBody hB =>
        rcases ih _ _ rfl with ⟨A', B', rfl, hAA', hBB'⟩
        exact ⟨A', B', rfl, hAA', .head hB hBB'⟩
  exact haux (.pi A B) h A B rfl

/-- $\beta$-convertible sorts are identical. -/
theorem BetaConv.sort_inj {s₁ s₂ : S}
    (h : BetaConv (C := C) (.sort s₁) (.sort s₂)) : s₁ = s₂ := by
  have heq := BetaConv.eq_of_isNormalForm h
    (isNormalForm_betaStep_sort s₁) (isNormalForm_betaStep_sort s₂)
  cases heq
  rfl

/-- $\beta$-convertible variables have the same index. -/
theorem BetaConv.var_inj {k₁ k₂ : ℕ}
    (h : BetaConv (S := S) (C := C) (.var k₁) (.var k₂)) : k₁ = k₂ := by
  have heq := BetaConv.eq_of_isNormalForm h
    (isNormalForm_betaStep_var k₁) (isNormalForm_betaStep_var k₂)
  cases heq
  rfl

/-- $\beta$-convertible constants are identical. -/
theorem BetaConv.const_inj {a₁ a₂ : C}
    (h : BetaConv (S := S) (.const a₁) (.const a₂)) : a₁ = a₂ := by
  have heq := BetaConv.eq_of_isNormalForm h
    (isNormalForm_betaStep_const a₁) (isNormalForm_betaStep_const a₂)
  cases heq
  rfl

/-- No sort is $\beta$-convertible to a dependent product $\Pi$-type. -/
theorem BetaConv.not_sort_pi (s : S) (A B : Term S C) :
    ¬ BetaConv (.sort s) (.pi A B) := by
  intro h
  rcases betaStep_isChurchRosser _ _ h with ⟨P, hs, hp⟩
  have h1 : Term.sort s = P :=
    Relation.eq_of_isNormalForm_of_reflTransGen (isNormalForm_betaStep_sort s) hs
  rcases reflTransGen_betaStep_pi hp with ⟨A', B', h2, -, -⟩
  have hcontr : Term.sort s = .pi A' B' := h1.trans h2
  cases hcontr

/-- Dependent products are injective up to $\beta$-convertibility. -/
theorem BetaConv.pi_inj {A₁ A₂ B₁ B₂ : Term S C}
    (h : BetaConv (.pi A₁ B₁) (.pi A₂ B₂)) :
    BetaConv A₁ A₂ ∧ BetaConv B₁ B₂ := by
  rcases betaStep_isChurchRosser _ _ h with ⟨P, h₁, h₂⟩
  rcases reflTransGen_betaStep_pi h₁ with ⟨A₁', B₁', rfl, hA₁, hB₁⟩
  rcases reflTransGen_betaStep_pi h₂ with ⟨A₂', B₂', heq, hA₂, hB₂⟩
  cases heq
  exact ⟨Relation.Joinable.eqvGen ⟨A₁', hA₁, hA₂⟩, Relation.Joinable.eqvGen ⟨B₁', hB₁, hB₂⟩⟩

/-- $\lambda$-abstractions are injective up to $\beta$-convertibility. -/
theorem BetaConv.lam_inj {A₁ A₂ M₁ M₂ : Term S C}
    (h : BetaConv (.lam A₁ M₁) (.lam A₂ M₂)) :
    BetaConv A₁ A₂ ∧ BetaConv M₁ M₂ := by
  rcases betaStep_isChurchRosser _ _ h with ⟨P, h₁, h₂⟩
  rcases reflTransGen_betaStep_lam h₁ with ⟨A₁', M₁', rfl, hA₁, hM₁⟩
  rcases reflTransGen_betaStep_lam h₂ with ⟨A₂', M₂', heq, hA₂, hM₂⟩
  cases heq
  exact ⟨Relation.Joinable.eqvGen ⟨A₁', hA₁, hA₂⟩, Relation.Joinable.eqvGen ⟨M₁', hM₁, hM₂⟩⟩

/-- Every term reduces in multiple $\beta$-steps to any iterate of `completeDev`. -/
theorem reflTransGen_betaStep_iterate_completeDev (n : ℕ) (M : Term S C) :
    Relation.ReflTransGen BetaStep M (completeDev^[n] M) := by
  induction n generalizing M with
  | zero => exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact Relation.ReflTransGen.trans (ParRed.to_completeDev M).reflTransGen_betaStep
      (ih (completeDev M))

/-- Any two terms sharing an iterate under `completeDev` are $\beta$-convertible. -/
theorem betaConv_of_iterate_completeDev_eq {n k : ℕ} {M N : Term S C}
    (h : completeDev^[n] M = completeDev^[k] N) : BetaConv M N :=
  Relation.Joinable.eqvGen
    ⟨completeDev^[n] M, reflTransGen_betaStep_iterate_completeDev n M,
      h ▸ reflTransGen_betaStep_iterate_completeDev k N⟩

/-- Non-vacuity witness: there exist terms with a one-step $\beta$-reduction. -/
theorem exists_betaStep {s : S} :
    ∃ M N : Term S C, BetaStep M N :=
  ⟨.app (.lam (.sort s) (.var 0)) (.sort s), .sort s, BetaStep.beta (.sort s) (.var 0) (.sort s)⟩

/-- Negative witness: there exist terms with no outgoing $\beta$-reduction step. -/
theorem exists_not_betaStep {s : S} :
    ∃ M : Term S C, ∀ N : Term S C, ¬ BetaStep M N :=
  ⟨.sort s, isNormalForm_betaStep_sort s⟩

/-- Non-trivial convertibility witness: two syntactically distinct terms are $\beta$-convertible. -/
theorem exists_betaConv_distinct {s : S} :
    ∃ M N : Term S C, M ≠ N ∧ BetaConv M N :=
  ⟨.app (.lam (.sort s) (.var 0)) (.sort s), .sort s, (by intro h; cases h),
    BetaConv.of_step (BetaStep.beta (.sort s) (.var 0) (.sort s))⟩

/-- Negative witness: two distinct variables are not $\beta$-convertible. -/
theorem exists_not_betaConv :
    ∃ M N : Term S C, ¬ BetaConv M N :=
  ⟨.var 0, .var 1, (fun h ↦ by cases BetaConv.var_inj h)⟩

end BetaAndConfluence

end PaperLib.Computability.TypeTheory.PureTypeSystem
