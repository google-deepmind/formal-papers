module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Relation

/-!
# Untyped $\lambda$-Calculus: De Bruijn Syntax, Reduction, and Church Arithmetic

This module develops the untyped $\lambda$-calculus in nameless de Bruijn representation on
`LambdaCalculus.Term` under standard Lean axioms, together with variable closedness
(`LambdaCalculus.Term.ClosedAt`, `LambdaCalculus.Term.Closed`), shifting
(`LambdaCalculus.Term.shift`), capture-avoiding substitution (`LambdaCalculus.Term.subst`),
full $\beta$-reduction (`LambdaCalculus.BetaStep`, `LambdaCalculus.BetaSteps`),
$\beta$-equivalence (`LambdaCalculus.BetaEquiv`), deterministic weak head reduction
(`LambdaCalculus.WhnfStep`, `LambdaCalculus.WhnfSteps`), weak head normal forms
(`LambdaCalculus.Term.IsWhnf`), failure to weak-head reduce to an abstraction
(`LambdaCalculus.Term.NoWhnf`, coinciding with divergence on closed terms), standard combinators
($I, K, S, Y, \Omega$), Church numerals (`LambdaCalculus.church`), and arithmetic and call-by-name
branching combinators.

## Main declarations

- `LambdaCalculus.Term`, `LambdaCalculus.Term.ClosedAt`, `LambdaCalculus.Term.Closed`,
  `LambdaCalculus.Term.shift`, `LambdaCalculus.Term.subst`: de Bruijn syntax and operations.
- `LambdaCalculus.BetaStep`, `LambdaCalculus.BetaSteps`, `LambdaCalculus.BetaEquiv`: full
  $\beta$-reduction and $\beta$-equivalence.
- `LambdaCalculus.WhnfStep`, `LambdaCalculus.WhnfSteps`, `LambdaCalculus.Term.IsWhnf`,
  `LambdaCalculus.Term.NoWhnf`: deterministic weak head reduction, weak head normal forms, and
  divergence on closed terms.
- `LambdaCalculus.combI`, `LambdaCalculus.combK`, `LambdaCalculus.combKI`, `LambdaCalculus.combS`,
  `LambdaCalculus.combY`, `LambdaCalculus.omega`: combinators and Curry's fixed-point combinator.
- `LambdaCalculus.church`, `LambdaCalculus.succTerm`, `LambdaCalculus.zeroTest`,
  `LambdaCalculus.doubleTerm`, `LambdaCalculus.succDoubleTerm`, `LambdaCalculus.evenTest`,
  `LambdaCalculus.halfTerm`, `LambdaCalculus.addTerm`, `LambdaCalculus.mulTerm`,
  `LambdaCalculus.pairTerm`, `LambdaCalculus.fstTerm`, `LambdaCalculus.sndTerm`,
  `LambdaCalculus.predTerm`, `LambdaCalculus.subTerm`: Church numerals and arithmetic combinators.

## References

* Jonas Frey, *Realizability Toposes from Specifications*, arXiv:1504.06565 (2015) (source
  licensed under CC BY 3.0).
-/

public section

namespace LambdaCalculus

/-! ### De Bruijn Terms, Closedness, Shifting, and Substitution -/

/-- Untyped $\lambda$-calculus terms in nameless de Bruijn representation. -/
inductive Term : Type
  /-- Bound or free de Bruijn variable index `n`. -/
  | var (n : ℕ) : Term
  /-- $\lambda$-abstraction binding variable `0` inside `t`. -/
  | lam (t : Term) : Term
  /-- Function application `t u`. -/
  | app (t u : Term) : Term
  deriving DecidableEq, Repr, Inhabited

namespace Term

/-- `Term` has at least two distinct terms, e.g. `.var 0 ≠ .var 1`. -/
instance instNontrivial : Nontrivial Term := ⟨⟨.var 0, .var 1, by decide⟩⟩

/-- Predicate asserting that all free de Bruijn variable indices in `t` are strictly `< n`. -/
def ClosedAt (n : ℕ) : Term → Prop
  | .var k => k < n
  | .lam t => t.ClosedAt (n + 1)
  | .app t u => t.ClosedAt n ∧ u.ClosedAt n

/-- Variable case of `Term.ClosedAt`. -/
@[simp, grind =] lemma closedAt_var (n k : ℕ) : (var k).ClosedAt n ↔ k < n := by rfl
/-- Abstraction case of `Term.ClosedAt`. -/
@[simp, grind =] lemma closedAt_lam (n : ℕ) (t : Term) :
    (lam t).ClosedAt n ↔ t.ClosedAt (n + 1) := by rfl
/-- Application case of `Term.ClosedAt`. -/
@[simp, grind =] lemma closedAt_app (n : ℕ) (t u : Term) :
    (app t u).ClosedAt n ↔ t.ClosedAt n ∧ u.ClosedAt n := by rfl

/-- Decidability of `Term.ClosedAt n t`. -/
instance instDecidableClosedAt (n : ℕ) (t : Term) : Decidable (t.ClosedAt n) :=
  match t with
  | .var k => decidable_of_iff (k < n) (closedAt_var n k).symm
  | .lam t =>
    have := instDecidableClosedAt (n + 1) t
    decidable_of_iff (t.ClosedAt (n + 1)) (closedAt_lam n t).symm
  | .app t u =>
    have := instDecidableClosedAt n t
    have := instDecidableClosedAt n u
    decidable_of_iff (t.ClosedAt n ∧ u.ClosedAt n) (closedAt_app n t u).symm

/-- Predicate asserting that `t` is a closed $\lambda$-term (no free variables). -/
abbrev Closed (t : Term) : Prop := t.ClosedAt 0
/-- Equivalence characterizing `Term.Closed` as `Term.ClosedAt 0`. -/
lemma closed_iff (t : Term) : t.Closed ↔ t.ClosedAt 0 := Iff.rfl

/-- Monotonicity of `Term.ClosedAt` in the cutoff index. -/
theorem ClosedAt.mono {m n : ℕ} {t : Term} (hmn : m ≤ n) (ht : t.ClosedAt m) : t.ClosedAt n := by
  induction t generalizing m n with
  | var k => exact Nat.lt_of_lt_of_le ((closedAt_var m k).mp ht) hmn
  | lam t ih => exact ih (Nat.add_le_add_right hmn 1) ht
  | app t u iht ihu =>
    have ⟨ht1, ht2⟩ := (closedAt_app m t u).mp ht
    exact (closedAt_app n t u).mpr ⟨iht hmn ht1, ihu hmn ht2⟩

/-- Any closed term is `ClosedAt n` for every `n : ℕ`. -/
theorem Closed.closedAt {t : Term} (ht : t.Closed) (n : ℕ) : t.ClosedAt n :=
  ht.mono (Nat.zero_le n)

/-- De Bruijn lifting `t.shift d c`: increments free variables `≥ c` by `d`. -/
def shift (d c : ℕ) : Term → Term
  | .var k => if k < c then .var k else .var (k + d)
  | .lam t => .lam (t.shift d (c + 1))
  | .app t u => .app (t.shift d c) (u.shift d c)

/-- Variable case of `Term.shift`. -/
@[simp, grind =] lemma shift_var (d c k : ℕ) :
    (var k).shift d c = if k < c then var k else var (k + d) := by rfl
/-- Abstraction case of `Term.shift`. -/
@[simp, grind =] lemma shift_lam (d c : ℕ) (t : Term) :
    (lam t).shift d c = lam (t.shift d (c + 1)) := by rfl
/-- Application case of `Term.shift`. -/
@[simp, grind =] lemma shift_app (d c : ℕ) (t u : Term) :
    (app t u).shift d c = app (t.shift d c) (u.shift d c) := by rfl

/-- Shifting by `0` at any cutoff is the identity. -/
@[simp, grind =] theorem shift_zero (c : ℕ) (t : Term) : t.shift 0 c = t := by
  induction t generalizing c with
  | var k => simp | lam t ih => simp [ih] | app t u iht ihu => simp [iht, ihu]

/-- Composing two shifts at the same cutoff adds their displacements. -/
theorem shift_add (d₁ d₂ c : ℕ) (t : Term) : (t.shift d₁ c).shift d₂ c = t.shift (d₁ + d₂) c := by
  induction t generalizing c with
  | var k =>
    by_cases hk : k < c
    · simp [hk]
    · simp [hk, show ¬ k + d₁ < c by omega, Nat.add_assoc]
  | lam t ih => simp [ih] | app t u iht ihu => simp [iht, ihu]

/-- Composing shifts when `c₁ ≤ c₂ ≤ c₁ + d₁` merges both shifts at cutoff `c₁`. -/
theorem shift_shift_le {d₁ d₂ c₁ c₂ : ℕ} (hc₁ : c₁ ≤ c₂) (hc₂ : c₂ ≤ c₁ + d₁) (t : Term) :
    (t.shift d₁ c₁).shift d₂ c₂ = t.shift (d₁ + d₂) c₁ := by
  induction t generalizing c₁ c₂ with
  | var k =>
    by_cases hk : k < c₁
    · simp [hk, lt_of_lt_of_le hk hc₁]
    · simp [hk, show ¬ k + d₁ < c₂ by omega, Nat.add_assoc]
  | lam t ih => simp only [shift_lam]; exact congrArg lam (ih (by omega) (by omega))
  | app t u iht ihu => simp [iht hc₁ hc₂, ihu hc₁ hc₂]

/-- Commutation of two shifts at cutoffs `c₁ ≤ c₂`. -/
theorem shift_shift_comm {d₁ d₂ c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) (t : Term) :
    (t.shift d₁ c₁).shift d₂ (c₂ + d₁) = (t.shift d₂ c₂).shift d₁ c₁ := by
  induction t generalizing c₁ c₂ with
  | var k =>
    by_cases hk₁ : k < c₁
    · simp [hk₁, lt_of_lt_of_le hk₁ hc, show k < c₂ + d₁ by omega]
    · by_cases hk₂ : k < c₂
      · simp [hk₁, hk₂, show k + d₁ < c₂ + d₁ by omega]
      · simp [hk₁, hk₂, show ¬ k + d₁ < c₂ + d₁ by omega, show ¬ k + d₂ < c₁ by omega]; omega
  | lam t ih =>
    simp only [shift_lam]; have h := ih (Nat.add_le_add_right hc 1)
    rw [show c₂ + 1 + d₁ = c₂ + d₁ + 1 by omega] at h; exact congrArg lam h
  | app t u iht ihu => simp [iht hc, ihu hc]

/-- Shifting a term closed at `c` leaves it unchanged. -/
theorem shift_closedAt {d c : ℕ} {t : Term} (ht : t.ClosedAt c) : t.shift d c = t := by
  induction t generalizing c with
  | var k => simp [(closedAt_var c k).mp ht]
  | lam t ih => simp [ih ((closedAt_lam c t).mp ht)]
  | app t u iht ihu => have ⟨ht1, ht2⟩ := (closedAt_app c t u).mp ht; simp [iht ht1, ihu ht2]

/-- Shifting a closed term leaves it unchanged. -/
theorem shift_of_closed (d c : ℕ) {t : Term} (ht : t.Closed) : t.shift d c = t :=
  shift_closedAt (ht.mono (Nat.zero_le c))

/-- Shifting preserves closedness shifted by `d`. -/
theorem closedAt_shift {d c n : ℕ} {t : Term} (ht : t.ClosedAt n) :
    (t.shift d c).ClosedAt (n + d) := by
  induction t generalizing c n with
  | var k => rw [closedAt_var] at ht; by_cases hk : k < c <;> simp [hk] <;> omega
  | lam t ih =>
    have h := ih (c := c + 1) ((closedAt_lam n t).mp ht)
    rw [show n + 1 + d = n + d + 1 by omega] at h; simpa using h
  | app t u iht ihu => have ⟨ht1, ht2⟩ := (closedAt_app n t u).mp ht; simp [iht ht1, ihu ht2]

/-- Capture-avoiding de Bruijn substitution `t.subst k u`, replacing variable `k` by `u` and
lowering free variables strictly above `k` by `1`. -/
def subst (t : Term) (k : ℕ) (u : Term) : Term :=
  match t with
  | .var n => if n < k then .var n else if n = k then u else .var (n - 1)
  | .lam body => .lam (body.subst (k + 1) (u.shift 1 0))
  | .app t₁ t₂ => .app (t₁.subst k u) (t₂.subst k u)

/-- Variable case of `Term.subst`. -/
@[simp, grind =] lemma subst_var (n k : ℕ) (u : Term) :
    (var n).subst k u = if n < k then var n else if n = k then u else var (n - 1) := by rfl
/-- Abstraction case of `Term.subst`. -/
@[simp, grind =] lemma subst_lam (t : Term) (k : ℕ) (u : Term) :
    (lam t).subst k u = lam (t.subst (k + 1) (u.shift 1 0)) := by rfl
/-- Application case of `Term.subst`. -/
@[simp, grind =] lemma subst_app (t₁ t₂ : Term) (k : ℕ) (u : Term) :
    (app t₁ t₂).subst k u = app (t₁.subst k u) (t₂.subst k u) := by rfl

/-- Substituting at index `k` in a term closed at `k` leaves it unchanged. -/
theorem subst_closedAt {k : ℕ} {t : Term} (u : Term) (ht : t.ClosedAt k) : t.subst k u = t := by
  induction t generalizing k u with
  | var n => simp [(closedAt_var k n).mp ht]
  | lam t ih => simp [ih _ ((closedAt_lam k t).mp ht)]
  | app t₁ t₂ ih₁ ih₂ =>
    have ⟨ht1, ht2⟩ := (closedAt_app k t₁ t₂).mp ht; simp [ih₁ _ ht1, ih₂ _ ht2]

/-- Substituting into a closed term at any index leaves it unchanged. -/
theorem subst_of_closed (k : ℕ) (u : Term) {t : Term} (ht : t.Closed) : t.subst k u = t :=
  subst_closedAt u (ht.mono (Nat.zero_le k))

/-- Substitution preserves closedness: if `t` is closed at `n + 1`, `u` is closed at `n`, and
`k ≤ n`, then `t.subst k u` is closed at `n`. -/
theorem closedAt_subst {n k : ℕ} {t u : Term}
    (ht : t.ClosedAt (n + 1)) (hu : u.ClosedAt n) (hkn : k ≤ n) : (t.subst k u).ClosedAt n := by
  induction t generalizing n k u with
  | var m =>
    rw [closedAt_var] at ht
    by_cases h1 : m < k
    · simp [h1]; omega
    · by_cases h2 : m = k <;> simp [h1, h2, hu]; omega
  | lam t ih =>
    simp only [subst_lam, closedAt_lam]
    exact ih ((closedAt_lam (n + 1) t).mp ht) (closedAt_shift hu) (Nat.add_le_add_right hkn 1)
  | app t₁ t₂ ih₁ ih₂ =>
    have ⟨ht1, ht2⟩ := (closedAt_app (n + 1) t₁ t₂).mp ht; simp [ih₁ ht1 hu hkn, ih₂ ht2 hu hkn]

/-- Special case of `Term.closedAt_subst` at index `0` when `u` is closed. -/
theorem closedAt_subst_zero {n : ℕ} {t u : Term}
    (ht : t.ClosedAt (n + 1)) (hu : u.Closed) : (t.subst 0 u).ClosedAt n :=
  closedAt_subst ht (hu.closedAt n) (Nat.zero_le n)
/-- Substituting a closed term for variable `0` in a `1`-closed term yields a closed term. -/
theorem closed_subst {t u : Term} (ht : t.ClosedAt 1) (hu : u.Closed) : (t.subst 0 u).Closed :=
  closedAt_subst_zero ht hu

/-- Cancelling a shift by substitution within the lifted gap. -/
theorem subst_shift_cancel {d c k : ℕ} (hc : c ≤ k) (hk : k < c + d + 1) (t u : Term) :
    (t.shift (d + 1) c).subst k u = t.shift d c := by
  induction t generalizing c k u with
  | var m =>
    by_cases hm : m < c
    · simp [hm, lt_of_lt_of_le hm hc]
    · simp [hm, show ¬ m + (d + 1) < k by omega, show m + (d + 1) ≠ k by omega]
  | lam t ih => simp only [shift_lam, subst_lam]; exact congrArg lam (ih (by omega) (by omega) _)
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁ hc hk, ih₂ hc hk]

/-- Lifting by `1` at `0` followed by substituting at `0` recovers the original term. -/
@[simp, grind =] theorem subst_shift_zero (t u : Term) : (t.shift 1 0).subst 0 u = t := by
  simpa using subst_shift_cancel (d := 0) (c := 0) (k := 0) (Nat.le_refl 0) (by omega) t u

/-- Distributing a shift past a substitution when `k ≤ c`. -/
theorem shift_subst_of_le {d c k : ℕ} (hkc : k ≤ c) (t u : Term) :
    (t.subst k u).shift d c = (t.shift d (c + 1)).subst k (u.shift d c) := by
  induction t generalizing c k u with
  | var m =>
    by_cases h1 : m < k
    · simp [h1, lt_of_lt_of_le h1 hkc, show m < c + 1 by omega]
    · by_cases h2 : m = k
      · subst h2; simp [show m < c + 1 by omega]
      · by_cases h3 : m < c + 1
        · simp [h1, h2, h3, show m - 1 < c by omega]
        · simp [h1, h2, h3, show ¬ m - 1 < c by omega, show ¬ m + d < k by omega,
            show m + d ≠ k by omega]; omega
  | lam t ih =>
    simp only [subst_lam, shift_lam]
    have hc := shift_shift_comm (d₁ := 1) (d₂ := d) (c₁ := 0) (c₂ := c) (Nat.zero_le c) u
    rw [ih (Nat.add_le_add_right hkc 1) (u.shift 1 0), hc]
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁ hkc, ih₂ hkc]

/-- Distributing a shift past a substitution when `c ≤ k`. -/
theorem shift_subst_of_ge {d c k : ℕ} (hck : c ≤ k) (t u : Term) :
    (t.subst k u).shift d c = (t.shift d c).subst (k + d) (u.shift d c) := by
  induction t generalizing c k u with
  | var m =>
    by_cases h1 : m < c
    · simp [h1, lt_of_lt_of_le h1 hck, show m < k + d by omega]
    · by_cases h2 : m < k
      · simp [h1, h2, show m + d < k + d by omega]
      · by_cases h3 : m = k
        · subst h3; simp [h1]
        · simp [h1, h2, h3, show ¬ m - 1 < c by omega, show ¬ m + d < k + d by omega]; omega
  | lam t ih =>
    simp only [subst_lam, shift_lam]
    have hc := shift_shift_comm (d₁ := 1) (d₂ := d) (c₁ := 0) (c₂ := c) (Nat.zero_le c) u
    have h := ih (Nat.add_le_add_right hck 1) (u.shift 1 0)
    rw [show k + 1 + d = k + d + 1 by omega, hc] at h; exact congrArg lam h
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁ hck, ih₂ hck]

/-- General de Bruijn substitution composition lemma for `i ≤ j`. -/
theorem subst_subst_of_le {i j : ℕ} (hij : i ≤ j) (t u v : Term) :
    (t.subst i u).subst j v = (t.subst (j + 1) (v.shift 1 i)).subst i (u.subst j v) := by
  induction t generalizing i j u v with
  | var m =>
    by_cases h1 : m < i
    · simp [h1, lt_of_lt_of_le h1 hij, show m < j + 1 by omega]
    · by_cases h2 : m = i
      · subst h2; simp [show m < j + 1 by omega]
      · by_cases h3 : m < j + 1
        · simp [h1, h2, h3, show m - 1 < j by omega]
        · by_cases h4 : m = j + 1
          · subst h4
            have hc := subst_shift_cancel (d := 0) (c := i) (k := i)
              (Nat.le_refl i) (by omega) v (u.subst j v)
            simp only [shift_zero] at hc; simp [h1, h2, hc]
          · simp [h1, h2, h3, h4, show ¬ m - 1 < j by omega, show m - 1 ≠ j by omega,
              show ¬ m - 1 < i by omega, show m - 1 ≠ i by omega]
  | lam t ih =>
    simp only [subst_lam]
    have h1 := shift_shift_comm (d₁ := 1) (d₂ := 1) (c₁ := 0) (c₂ := i) (Nat.zero_le i) v
    have h2 := shift_subst_of_ge (d := 1) (c := 0) (k := j) (Nat.zero_le j) u v
    have h := ih (Nat.add_le_add_right hij 1) (u.shift 1 0) (v.shift 1 0)
    have h' : (v.shift 1 0).shift 1 (i + 1) = (v.shift 1 i).shift 1 0 := by simpa using h1
    rw [h', ← h2] at h; exact congrArg lam h
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁ hij, ih₂ hij]

/-- Standard substitution commutation at index `0`. -/
theorem subst_subst (j : ℕ) (t u v : Term) :
    (t.subst 0 u).subst j v = (t.subst (j + 1) (v.shift 1 0)).subst 0 (u.subst j v) :=
  subst_subst_of_le (Nat.zero_le j) t u v
/-- Simplified substitution commutation when `v` is closed. -/
theorem subst_subst_of_closed (j : ℕ) (t u : Term) {v : Term} (hv : v.Closed) :
    (t.subst 0 u).subst j v = (t.subst (j + 1) v).subst 0 (u.subst j v) := by
  rw [subst_subst, shift_closedAt hv]

end Term

/-! ### Reduction Relations and Weak Head Normal Form -/

/-- One-step full $\beta$-reduction $t \to_\beta t'$ on untyped $\lambda$-terms. -/
inductive BetaStep : Term → Term → Prop
  /-- Contraction of a top-level $\beta$-redex $(\lambda t)\,u \to_\beta t[0 := u]$. -/
  | beta {t u : Term} : BetaStep (.app (.lam t) u) (t.subst 0 u)
  /-- Reduction inside a $\lambda$-abstraction body. -/
  | lam {t t' : Term} : BetaStep t t' → BetaStep (.lam t) (.lam t')
  /-- Reduction in the function position of an application. -/
  | appLeft {t t' u : Term} : BetaStep t t' → BetaStep (.app t u) (.app t' u)
  /-- Reduction in the argument position of an application. -/
  | appRight {t u u' : Term} : BetaStep u u' → BetaStep (.app t u) (.app t u')

/-- Multi-step $\beta$-reduction $t \to_\beta^* t'$. -/
abbrev BetaSteps : Term → Term → Prop := Relation.ReflTransGen BetaStep
/-- Full $\beta$-conversion (reflexive-symmetric-transitive closure of `BetaStep`). -/
abbrev BetaEquiv : Term → Term → Prop := Relation.EqvGen BetaStep

/-- One-step call-by-name weak head reduction $t \to_{\mathrm{whnf}} t'$. -/
inductive WhnfStep : Term → Term → Prop
  /-- Contraction of a head $\beta$-redex $(\lambda t)\,u \to_{\mathrm{whnf}} t[0 := u]$. -/
  | beta {t u : Term} : WhnfStep (.app (.lam t) u) (t.subst 0 u)
  /-- Head reduction in the function position of an application. -/
  | appLeft {t t' u : Term} : WhnfStep t t' → WhnfStep (.app t u) (.app t' u)

/-- Multi-step weak head reduction $t \to_{\mathrm{whnf}}^* t'$. -/
abbrev WhnfSteps : Term → Term → Prop := Relation.ReflTransGen WhnfStep

/-- Predicate asserting that `t` is in weak head normal form (admits no `WhnfStep`). -/
def Term.IsWhnf (t : Term) : Prop := ∀ t', ¬ WhnfStep t t'

/-- Predicate asserting that `t` never weak-head reduces to any $\lambda$-abstraction.
On closed terms this coincides with having no weak head normal form (see
`Term.Closed.noWhnf_iff_forall_whnfStep`); open neutral terms such as `.var n` also satisfy it. -/
def Term.NoWhnf (t : Term) : Prop := ∀ b, ¬ WhnfSteps t (.lam b)
/-- Definitional expansion of `Term.NoWhnf`. -/
lemma Term.noWhnf_def (t : Term) : t.NoWhnf = ∀ b, ¬ WhnfSteps t (.lam b) := by rfl
/-- Logical equivalence characterizing `Term.NoWhnf`. -/
lemma Term.noWhnf_iff (t : Term) : t.NoWhnf ↔ ∀ b, ¬ WhnfSteps t (.lam b) := by rfl

namespace BetaStep

/-- Shifting preserves one-step $\beta$-reduction. -/
theorem shift (d c : ℕ) {t t' : Term} (h : BetaStep t t') :
    BetaStep (t.shift d c) (t'.shift d c) := by
  induction h generalizing c with
  | beta =>
    simpa [Term.shift_subst_of_le (Nat.zero_le c)] using
      (BetaStep.beta : BetaStep (.app (.lam _) _) _)
  | lam _ ih => exact .lam (ih (c + 1))
  | appLeft _ ih => exact .appLeft (ih c)
  | appRight _ ih => exact .appRight (ih c)

/-- Substitution in the target preserves one-step $\beta$-reduction. -/
theorem subst_left (k : ℕ) (u : Term) {t t' : Term} (h : BetaStep t t') :
    BetaStep (t.subst k u) (t'.subst k u) := by
  induction h generalizing k u with
  | beta => simpa [Term.subst_subst] using (BetaStep.beta : BetaStep (.app (.lam _) _) _)
  | lam _ ih => exact .lam (ih (k + 1) (u.shift 1 0))
  | appLeft _ ih => exact .appLeft (ih k u)
  | appRight _ ih => exact .appRight (ih k u)

/-- One-step $\beta$-reduction preserves `Term.ClosedAt`. -/
theorem closedAt {n : ℕ} {t t' : Term} (ht : t.ClosedAt n) (h : BetaStep t t') :
    t'.ClosedAt n := by
  induction h generalizing n with
  | beta =>
    have ⟨ht1, ht2⟩ := (Term.closedAt_app n _ _).mp ht
    exact Term.closedAt_subst ((Term.closedAt_lam n _).mp ht1) ht2 (Nat.zero_le n)
  | lam _ ih => exact (Term.closedAt_lam n _).mpr (ih ((Term.closedAt_lam n _).mp ht))
  | appLeft _ ih =>
    have ⟨ht1, ht2⟩ := (Term.closedAt_app n _ _).mp ht
    exact (Term.closedAt_app n _ _).mpr ⟨ih ht1, ht2⟩
  | appRight _ ih =>
    have ⟨ht1, ht2⟩ := (Term.closedAt_app n _ _).mp ht
    exact (Term.closedAt_app n _ _).mpr ⟨ht1, ih ht2⟩

end BetaStep

namespace BetaSteps

/-- Reflexivity of `BetaSteps`. -/
theorem refl (t : Term) : BetaSteps t t := Relation.ReflTransGen.refl
/-- Embedding a single `BetaStep` into `BetaSteps`. -/
theorem single {t u : Term} (h : BetaStep t u) : BetaSteps t u := Relation.ReflTransGen.single h
/-- Transitivity of `BetaSteps`. -/
@[trans] theorem trans {t u v : Term} (h₁ : BetaSteps t u) (h₂ : BetaSteps u v) :
    BetaSteps t v := Relation.ReflTransGen.trans h₁ h₂
/-- Single $\beta$-redex contraction in `BetaSteps`. -/
theorem beta (t u : Term) : BetaSteps (.app (.lam t) u) (t.subst 0 u) := single .beta

private lemma map_betaStep (f : Term → Term) (hf : ∀ {a b}, BetaStep a b → BetaStep (f a) (f b))
    {t t' : Term} (h : BetaSteps t t') : BetaSteps (f t) (f t') := by
  induction h with | refl => exact refl _ | tail _ step ih => exact ih.trans (single (hf step))

/-- Congruence of `BetaSteps` under $\lambda$-abstraction. -/
theorem lam {t t' : Term} (h : BetaSteps t t') : BetaSteps (.lam t) (.lam t') :=
  map_betaStep Term.lam (fun s ↦ .lam s) h
/-- Left application congruence of `BetaSteps`. -/
theorem appLeft {t t' u : Term} (h : BetaSteps t t') : BetaSteps (.app t u) (.app t' u) :=
  map_betaStep (fun x ↦ .app x u) (fun s ↦ .appLeft s) h
/-- Right application congruence of `BetaSteps`. -/
theorem appRight {t u u' : Term} (h : BetaSteps u u') : BetaSteps (.app t u) (.app t u') :=
  map_betaStep (Term.app t) (fun s ↦ .appRight s) h
/-- Combined application congruence of `BetaSteps`. -/
theorem app {t t' u u' : Term} (ht : BetaSteps t t') (hu : BetaSteps u u') :
    BetaSteps (.app t u) (.app t' u') := (appLeft ht).trans (appRight hu)
/-- Shifting preserves multi-step $\beta$-reduction. -/
theorem shift (d c : ℕ) {t t' : Term} (h : BetaSteps t t') :
    BetaSteps (t.shift d c) (t'.shift d c) := map_betaStep (Term.shift d c) (BetaStep.shift d c) h
/-- Substitution on the left preserves `BetaSteps`. -/
theorem subst_left (k : ℕ) (u : Term) {t t' : Term} (h : BetaSteps t t') :
    BetaSteps (t.subst k u) (t'.subst k u) :=
  map_betaStep (fun x ↦ x.subst k u) (BetaStep.subst_left k u) h

/-- Substitution on the right preserves `BetaSteps`. -/
theorem subst_right (t : Term) (k : ℕ) {u u' : Term} (h : BetaSteps u u') :
    BetaSteps (t.subst k u) (t.subst k u') := by
  induction t generalizing k u u' with
  | var n =>
    by_cases h1 : n < k
    · simp [h1, refl]
    · by_cases h2 : n = k <;> simp [h1, h2, h, refl]
  | lam body ih => exact lam (ih (k + 1) (shift 1 0 h))
  | app t₁ t₂ ih₁ ih₂ => exact app (ih₁ k h) (ih₂ k h)

/-- Full substitution congruence for `BetaSteps`. -/
theorem subst {t t' u u' : Term} (k : ℕ) (ht : BetaSteps t t') (hu : BetaSteps u u') :
    BetaSteps (t.subst k u) (t'.subst k u') := (subst_left k u ht).trans (subst_right t' k hu)
/-- Multi-step $\beta$-reduction preserves `Term.ClosedAt`. -/
theorem closedAt {n : ℕ} {t t' : Term} (ht : t.ClosedAt n) (h : BetaSteps t t') :
    t'.ClosedAt n := by
  induction h with | refl => exact ht | tail _ step ih => exact step.closedAt ih
/-- Multi-step $\beta$-reduction preserves `Term.Closed`. -/
theorem closed {t t' : Term} (ht : t.Closed) (h : BetaSteps t t') : t'.Closed := closedAt ht h
/-- Multi-step $\beta$-reduction embeds into `BetaEquiv`. -/
theorem betaEquiv {t t' : Term} (h : BetaSteps t t') : BetaEquiv t t' := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ step)

end BetaSteps

namespace BetaEquiv

/-- Reflexivity of `BetaEquiv`. -/
theorem refl (t : Term) : BetaEquiv t t := Relation.EqvGen.refl t
/-- Symmetry of `BetaEquiv`. -/
@[symm] theorem symm {t u : Term} (h : BetaEquiv t u) : BetaEquiv u t := Relation.EqvGen.symm t u h
/-- Transitivity of `BetaEquiv`. -/
@[trans] theorem trans {t u v : Term} (h₁ : BetaEquiv t u) (h₂ : BetaEquiv u v) : BetaEquiv t v :=
  Relation.EqvGen.trans t u v h₁ h₂
/-- `BetaEquiv` is an equivalence relation on `Term`. -/
theorem equivalence : Equivalence BetaEquiv := ⟨refl, symm, trans⟩
/-- Every single `BetaStep` gives `BetaEquiv`. -/
theorem of_betaStep {t u : Term} (h : BetaStep t u) : BetaEquiv t u := Relation.EqvGen.rel t u h
/-- Every multi-step reduction `BetaSteps` gives `BetaEquiv`. -/
theorem of_betaSteps {t u : Term} (h : BetaSteps t u) : BetaEquiv t u := h.betaEquiv
/-- Single $\beta$-redex contraction in `BetaEquiv`. -/
theorem beta (t u : Term) : BetaEquiv (.app (.lam t) u) (t.subst 0 u) := of_betaStep .beta

private lemma map_step (f : Term → Term) (hf : ∀ {a b}, BetaStep a b → BetaEquiv (f a) (f b))
    {t t' : Term} (h : BetaEquiv t t') : BetaEquiv (f t) (f t') := by
  induction h with
  | rel _ _ step => exact hf step | refl => exact refl _
  | symm _ _ _ ih => exact symm ih | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Congruence of `BetaEquiv` under $\lambda$-abstraction. -/
theorem lam {t t' : Term} (h : BetaEquiv t t') : BetaEquiv (.lam t) (.lam t') :=
  map_step Term.lam (fun s ↦ of_betaStep (.lam s)) h
/-- Left application congruence of `BetaEquiv`. -/
theorem appLeft {t t' u : Term} (h : BetaEquiv t t') : BetaEquiv (.app t u) (.app t' u) :=
  map_step (fun x ↦ .app x u) (fun s ↦ of_betaStep (.appLeft s)) h
/-- Right application congruence of `BetaEquiv`. -/
theorem appRight {t u u' : Term} (h : BetaEquiv u u') : BetaEquiv (.app t u) (.app t u') :=
  map_step (Term.app t) (fun s ↦ of_betaStep (.appRight s)) h
/-- Combined application congruence of `BetaEquiv`. -/
theorem app {t t' u u' : Term} (ht : BetaEquiv t t') (hu : BetaEquiv u u') :
    BetaEquiv (.app t u) (.app t' u') := (appLeft ht).trans (appRight hu)
/-- Shifting preserves $\beta$-equivalence. -/
theorem shift (d c : ℕ) {t t' : Term} (h : BetaEquiv t t') :
    BetaEquiv (t.shift d c) (t'.shift d c) :=
  map_step (Term.shift d c) (fun s ↦ of_betaStep (s.shift d c)) h
/-- Substitution on the left preserves `BetaEquiv`. -/
theorem subst_left (k : ℕ) (u : Term) {t t' : Term} (h : BetaEquiv t t') :
    BetaEquiv (t.subst k u) (t'.subst k u) :=
  map_step (fun x ↦ x.subst k u) (fun s ↦ of_betaStep (s.subst_left k u)) h
/-- Substitution on the right preserves `BetaEquiv`. -/
theorem subst_right (t : Term) (k : ℕ) {u u' : Term} (h : BetaEquiv u u') :
    BetaEquiv (t.subst k u) (t.subst k u') :=
  map_step (t.subst k) (fun s ↦ of_betaSteps (BetaSteps.subst_right t k (BetaSteps.single s))) h
/-- Full substitution congruence for `BetaEquiv`. -/
theorem subst {t t' u u' : Term} (k : ℕ) (ht : BetaEquiv t t') (hu : BetaEquiv u u') :
    BetaEquiv (t.subst k u) (t'.subst k u') := (subst_left k u ht).trans (subst_right t' k hu)

end BetaEquiv

namespace WhnfStep

/-- Every weak head step is a full $\beta$-step. -/
theorem betaStep {t t' : Term} (h : WhnfStep t t') : BetaStep t t' := by
  induction h with | beta => exact .beta | appLeft _ ih => exact .appLeft ih
/-- Weak head reduction is single-step deterministic. -/
theorem deterministic {t t₁ t₂ : Term} (h₁ : WhnfStep t t₁) (h₂ : WhnfStep t t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | beta => cases h₂ with | beta => rfl | appLeft h' => cases h'
  | appLeft h₁' ih =>
    cases h₂ with
    | beta => cases h₁'
    | appLeft h₂' => exact congrArg (fun x ↦ Term.app x _) (ih h₂')
/-- A $\lambda$-abstraction admits no weak head reduction step. -/
theorem lam_false (t u : Term) : ¬ WhnfStep (.lam t) u := by intro h; cases h
/-- A variable admits no weak head reduction step. -/
theorem var_false (n : ℕ) (u : Term) : ¬ WhnfStep (.var n) u := by intro h; cases h

/-- Shifting preserves weak head steps. -/
theorem shift (d c : ℕ) {t t' : Term} (h : WhnfStep t t') :
    WhnfStep (t.shift d c) (t'.shift d c) := by
  induction h with
  | beta =>
    simpa [Term.shift_subst_of_le (Nat.zero_le c)] using
      (WhnfStep.beta : WhnfStep (.app (.lam _) _) _)
  | appLeft _ ih => exact .appLeft ih

/-- Left substitution preserves weak head steps. -/
theorem subst_left (k : ℕ) (u : Term) {t t' : Term} (h : WhnfStep t t') :
    WhnfStep (t.subst k u) (t'.subst k u) := by
  induction h with
  | beta => simpa [Term.subst_subst] using (WhnfStep.beta : WhnfStep (.app (.lam _) _) _)
  | appLeft _ ih => exact .appLeft ih

/-- Weak head steps preserve `Term.ClosedAt`. -/
theorem closedAt {n : ℕ} {t t' : Term} (ht : t.ClosedAt n) (h : WhnfStep t t') :
    t'.ClosedAt n := h.betaStep.closedAt ht

end WhnfStep

namespace WhnfSteps

/-- Reflexivity of `WhnfSteps`. -/
theorem refl (t : Term) : WhnfSteps t t := Relation.ReflTransGen.refl
/-- Embedding a single `WhnfStep` into `WhnfSteps`. -/
theorem single {t u : Term} (h : WhnfStep t u) : WhnfSteps t u := Relation.ReflTransGen.single h
/-- Transitivity of `WhnfSteps`. -/
@[trans] theorem trans {t u v : Term} (h₁ : WhnfSteps t u) (h₂ : WhnfSteps u v) :
    WhnfSteps t v := Relation.ReflTransGen.trans h₁ h₂
/-- Single head $\beta$-redex contraction in `WhnfSteps`. -/
theorem beta (t u : Term) : WhnfSteps (.app (.lam t) u) (t.subst 0 u) := single .beta

private lemma map_whnfStep (f : Term → Term) (hf : ∀ {a b}, WhnfStep a b → WhnfStep (f a) (f b))
    {t t' : Term} (h : WhnfSteps t t') : WhnfSteps (f t) (f t') := by
  induction h with | refl => exact refl _ | tail _ step ih => exact ih.trans (single (hf step))

/-- Left application congruence of `WhnfSteps`. -/
theorem appLeft {t t' u : Term} (h : WhnfSteps t t') : WhnfSteps (.app t u) (.app t' u) :=
  map_whnfStep (fun x ↦ .app x u) (fun s ↦ .appLeft s) h
/-- Multi-step weak head reduction embeds into `BetaSteps`. -/
theorem betaSteps {t t' : Term} (h : WhnfSteps t t') : BetaSteps t t' := by
  induction h with
  | refl => exact BetaSteps.refl _
  | tail _ step ih => exact ih.trans (BetaSteps.single step.betaStep)
/-- Multi-step weak head reduction embeds into `BetaEquiv`. -/
theorem betaEquiv {t t' : Term} (h : WhnfSteps t t') : BetaEquiv t t' := h.betaSteps.betaEquiv
/-- A $\lambda$-abstraction weak-head reduces only to itself. -/
theorem lam_eq {t u : Term} (h : WhnfSteps (.lam t) u) : u = .lam t := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl | head step _ => exact False.elim (WhnfStep.lam_false t _ step)
/-- A variable weak-head reduces only to itself. -/
theorem var_eq {n : ℕ} {u : Term} (h : WhnfSteps (.var n) u) : u = .var n := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl | head step _ => exact False.elim (WhnfStep.var_false n _ step)

/-- Any two weak-head reducts of the same term are ordered by `WhnfSteps`. -/
theorem linear {t t₁ t₂ : Term} (h₁ : WhnfSteps t t₁) (h₂ : WhnfSteps t t₂) :
    WhnfSteps t₁ t₂ ∨ WhnfSteps t₂ t₁ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on generalizing t₂ with
  | refl => exact Or.inl h₂
  | head step₁ rest₁ ih =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inr (Relation.ReflTransGen.head step₁ rest₁)
    | head step₂ rest₂ => obtain rfl := step₁.deterministic step₂; exact ih rest₂

/-- Shifting preserves `WhnfSteps`. -/
theorem shift (d c : ℕ) {t t' : Term} (h : WhnfSteps t t') :
    WhnfSteps (t.shift d c) (t'.shift d c) := map_whnfStep (Term.shift d c) (WhnfStep.shift d c) h
/-- Left substitution preserves `WhnfSteps`. -/
theorem subst_left (k : ℕ) (u : Term) {t t' : Term} (h : WhnfSteps t t') :
    WhnfSteps (t.subst k u) (t'.subst k u) :=
  map_whnfStep (fun x ↦ x.subst k u) (WhnfStep.subst_left k u) h
/-- Multi-step weak head reduction preserves `Term.ClosedAt`. -/
theorem closedAt {n : ℕ} {t t' : Term} (ht : t.ClosedAt n) (h : WhnfSteps t t') :
    t'.ClosedAt n := h.betaSteps.closedAt ht
/-- Multi-step weak head reduction preserves `Term.Closed`. -/
theorem closed {t t' : Term} (ht : t.Closed) (h : WhnfSteps t t') : t'.Closed := closedAt ht h

end WhnfSteps

namespace Term

private lemma noWhnf_app_aux {s b : Term} (h : WhnfSteps s (.lam b)) :
    ∀ t u : Term, s = .app t u → t.NoWhnf → False := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ hEq _; cases hEq
  | @head _ _ step _ ih =>
    intro t u hEq ht; subst hEq
    cases step with
    | @beta body _ => exact ht body (WhnfSteps.refl _)
    | @appLeft _ t' _ step' =>
      exact ih t' u rfl fun b' hb' ↦ ht b' (Relation.ReflTransGen.head step' hb')

/-- If `t` never weak-head reduces to a $\lambda$-abstraction, neither does `t.app u`. -/
theorem NoWhnf.app_left {t : Term} (ht : t.NoWhnf) (u : Term) : (t.app u).NoWhnf :=
  fun _ h ↦ noWhnf_app_aux h t u rfl ht
/-- Backward invariance of `Term.NoWhnf` along `WhnfSteps`. -/
theorem NoWhnf.of_whnfSteps {t t' : Term} (h : WhnfSteps t t') (ht' : t'.NoWhnf) : t.NoWhnf := by
  intro b hb; rcases h.linear hb with h1 | h2
  · exact ht' b h1
  · obtain rfl := WhnfSteps.lam_eq h2; exact ht' b (WhnfSteps.refl _)
/-- Forward invariance of `Term.NoWhnf` along `WhnfSteps`. -/
theorem NoWhnf.whnfSteps {t t' : Term} (ht : t.NoWhnf) (h : WhnfSteps t t') : t'.NoWhnf :=
  fun b hb ↦ ht b (h.trans hb)

private lemma eq_of_self_step {t u : Term} (h : WhnfStep t t) (hu : WhnfSteps t u) : u = t := by
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl => rfl | head step _ ih => obtain rfl := step.deterministic h; exact ih h
/-- Any term admitting a self-loop `WhnfStep t t` satisfies `Term.NoWhnf`. -/
theorem NoWhnf.of_self_step {t : Term} (h : WhnfStep t t) : t.NoWhnf := by
  intro b hb; obtain rfl := eq_of_self_step h hb; exact WhnfStep.lam_false b (.lam b) h

/-- Every $\lambda$-abstraction is in weak head normal form. -/
theorem isWhnf_lam (t : Term) : (lam t).IsWhnf := by
  intro u h; exact WhnfStep.lam_false t u h

/-- Every variable is in weak head normal form. -/
theorem isWhnf_var (n : ℕ) : (var n).IsWhnf := by
  intro u h; exact WhnfStep.var_false n u h

/-- A weak head normal form weak-head reduces only to itself. -/
theorem IsWhnf.whnfSteps_eq {t u : Term} (ht : t.IsWhnf) (h : WhnfSteps t u) : u = t := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ => exact False.elim (ht _ step)

/-- Every closed $\lambda$-term is either a $\lambda$-abstraction or admits a weak head step. -/
theorem Closed.lam_or_whnfStep {t : Term} (ht : t.Closed) :
    (∃ b, t = .lam b) ∨ ∃ t', WhnfStep t t' := by
  induction t with
  | var k => exact False.elim (Nat.not_lt_zero k ((closedAt_var 0 k).mp ht))
  | lam b => exact Or.inl ⟨b, rfl⟩
  | app t₁ t₂ ih₁ _ =>
    have ⟨ht₁, _⟩ := (closedAt_app 0 t₁ t₂).mp ht
    rcases ih₁ ht₁ with ⟨b, rfl⟩ | ⟨t₁', hstep⟩
    · exact Or.inr ⟨b.subst 0 t₂, .beta⟩
    · exact Or.inr ⟨.app t₁' t₂, .appLeft hstep⟩

/-- A closed term is in weak head normal form iff it is a $\lambda$-abstraction. -/
theorem Closed.isWhnf_iff_exists_lam {t : Term} (ht : t.Closed) :
    t.IsWhnf ↔ ∃ b, t = .lam b := by
  constructor
  · intro hwhnf
    rcases Closed.lam_or_whnfStep ht with hlam | ⟨t', hstep⟩
    · exact hlam
    · exact False.elim (hwhnf t' hstep)
  · rintro ⟨b, rfl⟩
    exact isWhnf_lam b

/-- On closed terms, `Term.NoWhnf` is equivalent to never reaching a weak head normal form. -/
theorem Closed.noWhnf_iff_no_isWhnf {t : Term} (ht : t.Closed) :
    t.NoWhnf ↔ ∀ t', WhnfSteps t t' → ¬ t'.IsWhnf := by
  constructor
  · intro hno t' hsteps hwhnf
    rcases (Closed.isWhnf_iff_exists_lam (WhnfSteps.closed ht hsteps)).mp hwhnf with ⟨b, rfl⟩
    exact hno b hsteps
  · intro h b hsteps
    exact h (.lam b) hsteps (isWhnf_lam b)

/-- On closed terms, `Term.NoWhnf` is equivalent to diverging (every weak-head reduct steps). -/
theorem Closed.noWhnf_iff_forall_whnfStep {t : Term} (ht : t.Closed) :
    t.NoWhnf ↔ ∀ t', WhnfSteps t t' → ∃ t'', WhnfStep t' t'' := by
  constructor
  · intro hno t' hsteps
    rcases Closed.lam_or_whnfStep (WhnfSteps.closed ht hsteps) with ⟨b, rfl⟩ | hstep
    · exact False.elim (hno b hsteps)
    · exact hstep
  · intro h b hsteps
    rcases h (.lam b) hsteps with ⟨t'', hstep⟩
    exact WhnfStep.lam_false b t'' hstep

end Term

private lemma subst_shift_two (a b c : Term) :
    (((a.shift 1 0).shift 1 0).subst 1 (b.shift 1 0)).subst 0 c = a := by
  rw [Term.shift_add, Term.subst_shift_cancel (d := 1) (c := 0) (k := 1) (Nat.zero_le 1) (by omega)]
  exact Term.subst_shift_zero a c

private lemma whnfSteps_beta_eq {t u r : Term} (hr : t.subst 0 u = r) :
    WhnfSteps (.app (.lam t) u) r := hr ▸ WhnfSteps.beta t u

private lemma whnfSteps_lam2_eq {body a b r : Term}
    (hr : ((body.subst 1 (a.shift 1 0)).subst 0 b) = r) :
    WhnfSteps (.app (.app (.lam (.lam body)) a) b) r :=
  (WhnfSteps.appLeft (whnfSteps_beta_eq (r := .lam (body.subst 1 (a.shift 1 0)))
    (by simp))).trans (whnfSteps_beta_eq hr)

private lemma whnfSteps_lam3_eq {body a b c r : Term}
    (hr : (((body.subst 2 ((a.shift 1 0).shift 1 0)).subst 1 (b.shift 1 0)).subst 0 c) = r) :
    WhnfSteps (.app (.app (.app (.lam (.lam (.lam body))) a) b) c) r :=
  (WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_beta_eq
    (r := .lam (.lam (body.subst 2 ((a.shift 1 0).shift 1 0)))) (by simp)))).trans
      (whnfSteps_lam2_eq hr)

private lemma betaSteps_lam4_closed {body a b : Term} (ha : a.Closed) (hb : b.Closed) :
    BetaSteps (.app (.app (.lam (.lam (.lam (.lam body)))) a) b)
      (.lam (.lam ((body.subst 3 a).subst 2 b))) := by
  refine (BetaSteps.appLeft (BetaSteps.beta _ _)).trans ?_
  simp only [Term.subst_lam, Term.shift_of_closed _ _ ha]
  refine (BetaSteps.beta _ _).trans ?_
  simp only [Term.subst_lam, Term.shift_of_closed _ _ hb]; exact BetaSteps.refl _

/-! ### Standard Combinators, Fixed Points, and Divergence -/

/-- The identity combinator $I := \lambda x.\, x$. -/
def combI : Term := .lam (.var 0)
/-- Definitional expansion of `combI`. -/
lemma combI_def : combI = .lam (.var 0) := by rfl
/-- `combI` is closed. -/
theorem combI_closed : combI.Closed := by simp [combI_def]

/-- The constant combinator $K := \lambda x y.\, x$. -/
def combK : Term := .lam (.lam (.var 1))
/-- Definitional expansion of `combK`. -/
lemma combK_def : combK = .lam (.lam (.var 1)) := by rfl
/-- `combK` is closed. -/
theorem combK_closed : combK.Closed := by simp [combK_def]

/-- The second-projection combinator $KI := \lambda x y.\, y$. -/
def combKI : Term := .lam (.lam (.var 0))
/-- Definitional expansion of `combKI`. -/
lemma combKI_def : combKI = .lam (.lam (.var 0)) := by rfl
/-- `combKI` is closed. -/
theorem combKI_closed : combKI.Closed := by simp [combKI_def]

/-- The substitution combinator $S := \lambda x y z.\, x\,z\,(y\,z)$. -/
def combS : Term :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
/-- Definitional expansion of `combS`. -/
lemma combS_def :
    combS = .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) := by rfl
/-- `combS` is closed. -/
theorem combS_closed : combS.Closed := by simp [combS_def]

/-- Inner duplicator body $\lambda x.\, f\,(x\,x)$ of Curry's fixed-point combinator $Y$. -/
def combYBody : Term := .lam (.app (.var 1) (.app (.var 0) (.var 0)))
/-- Definitional expansion of `combYBody`. -/
lemma combYBody_def : combYBody = .lam (.app (.var 1) (.app (.var 0) (.var 0))) := by rfl
/-- `combYBody` is closed at cutoff `1`. -/
theorem combYBody_closedAt : combYBody.ClosedAt 1 := by simp [combYBody_def]

/-- Curry's fixed-point combinator
$Y := \lambda f.\, (\lambda x.\, f\,(x\,x))\,(\lambda x.\, f\,(x\,x))$. -/
def combY : Term := .lam (.app combYBody combYBody)
/-- Definitional expansion of `combY`. -/
lemma combY_def : combY = .lam (.app combYBody combYBody) := by rfl
/-- `combY` is closed. -/
theorem combY_closed : combY.Closed := by simp [combY_def, combYBody_closedAt]

/-- Self-application term $\omega := \lambda x.\, x\,x$. -/
def omegaHalf : Term := .lam (.app (.var 0) (.var 0))
/-- Definitional expansion of `omegaHalf`. -/
lemma omegaHalf_def : omegaHalf = .lam (.app (.var 0) (.var 0)) := by rfl
/-- `omegaHalf` is closed. -/
theorem omegaHalf_closed : omegaHalf.Closed := by simp [omegaHalf_def]

/-- Standard non-terminating closed term $\Omega := (\lambda x.\, x\,x)\,(\lambda x.\, x\,x)$. -/
def omega : Term := .app omegaHalf omegaHalf
/-- Definitional expansion of `omega`. -/
lemma omega_def : omega = .app omegaHalf omegaHalf := by rfl
/-- `omega` is closed. -/
theorem omega_closed : omega.Closed := by simp [omega_def, omegaHalf_closed]

/-- Weak head reduction rule `combI · x →* x`. -/
theorem whnfSteps_combI (x : Term) : WhnfSteps (.app combI x) x := by
  rw [combI_def]; exact WhnfSteps.beta (.var 0) x
/-- Multi-step $\beta$-reduction rule `combI · x →β* x`. -/
theorem betaSteps_combI (x : Term) : BetaSteps (.app combI x) x := (whnfSteps_combI x).betaSteps
/-- $\beta$-equivalence rule `combI · x ≡β x`. -/
theorem betaEquiv_combI (x : Term) : BetaEquiv (.app combI x) x := (whnfSteps_combI x).betaEquiv

/-- Weak head reduction rule `combK · x · y →* x`. -/
theorem whnfSteps_combK (x y : Term) : WhnfSteps (.app (.app combK x) y) x := by
  rw [combK_def]; exact whnfSteps_lam2_eq (by simp)
/-- Multi-step $\beta$-reduction rule `combK · x · y →β* x`. -/
theorem betaSteps_combK (x y : Term) : BetaSteps (.app (.app combK x) y) x :=
  (whnfSteps_combK x y).betaSteps
/-- $\beta$-equivalence rule `combK · x · y ≡β x`. -/
theorem betaEquiv_combK (x y : Term) : BetaEquiv (.app (.app combK x) y) x :=
  (whnfSteps_combK x y).betaEquiv

/-- Weak head reduction rule `combKI · x · y →* y`. -/
theorem whnfSteps_combKI (x y : Term) : WhnfSteps (.app (.app combKI x) y) y := by
  rw [combKI_def]; exact whnfSteps_lam2_eq (by simp)
/-- Multi-step $\beta$-reduction rule `combKI · x · y →β* y`. -/
theorem betaSteps_combKI (x y : Term) : BetaSteps (.app (.app combKI x) y) y :=
  (whnfSteps_combKI x y).betaSteps
/-- $\beta$-equivalence rule `combKI · x · y ≡β y`. -/
theorem betaEquiv_combKI (x y : Term) : BetaEquiv (.app (.app combKI x) y) y :=
  (whnfSteps_combKI x y).betaEquiv

/-- Weak head reduction rule `combS · x · y · z →* x · z · (y · z)`. -/
theorem whnfSteps_combS (x y z : Term) :
    WhnfSteps (.app (.app (.app combS x) y) z) (.app (.app x z) (.app y z)) := by
  rw [combS_def]; exact whnfSteps_lam3_eq (by simp [subst_shift_two])
/-- Multi-step $\beta$-reduction rule `combS · x · y · z →β* x · z · (y · z)`. -/
theorem betaSteps_combS (x y z : Term) :
    BetaSteps (.app (.app (.app combS x) y) z) (.app (.app x z) (.app y z)) :=
  (whnfSteps_combS x y z).betaSteps
/-- $\beta$-equivalence rule `combS · x · y · z ≡β x · z · (y · z)`. -/
theorem betaEquiv_combS (x y z : Term) :
    BetaEquiv (.app (.app (.app combS x) y) z) (.app (.app x z) (.app y z)) :=
  (whnfSteps_combS x y z).betaEquiv

/-- Weak head unfolding of `combY · t` to `t · (W_t · W_t)` where `W_t = combYBody.subst 0 t`. -/
theorem whnfSteps_combY (t : Term) :
    WhnfSteps (.app combY t) (.app t (.app (combYBody.subst 0 t) (combYBody.subst 0 t))) := by
  have h1 : combYBody.subst 0 t = .lam (.app (t.shift 1 0) (.app (.var 0) (.var 0))) := by
    simp [combYBody_def]
  have hr : (Term.app (t.shift 1 0) (.app (.var 0) (.var 0))).subst 0 (combYBody.subst 0 t) =
      .app t (.app (combYBody.subst 0 t) (combYBody.subst 0 t)) := by simp
  have hb := WhnfSteps.beta (.app (t.shift 1 0) (.app (.var 0) (.var 0))) (combYBody.subst 0 t)
  rw [← h1, hr] at hb
  rw [combY_def]; refine (WhnfSteps.beta (.app combYBody combYBody) t).trans ?_
  rw [Term.subst_app]; exact hb
/-- Fixed-point $\beta$-equivalence law `combY · t ≡β t · (combY · t)`. -/
theorem betaEquiv_combY (t : Term) : BetaEquiv (.app combY t) (.app t (.app combY t)) := by
  have h2 : BetaSteps (.app combY t) (.app (combYBody.subst 0 t) (combYBody.subst 0 t)) := by
    rw [combY_def]; exact BetaSteps.beta (.app combYBody combYBody) t
  exact (whnfSteps_combY t).betaEquiv.trans (BetaEquiv.appRight (BetaEquiv.symm h2.betaEquiv))

/-- One-step weak head self-reduction `WhnfStep omega omega`. -/
theorem whnfStep_omega : WhnfStep omega omega := by
  have h : WhnfStep (.app (.lam (.app (.var 0) (.var 0))) omegaHalf)
      ((Term.app (.var 0) (.var 0)).subst 0 omegaHalf) := WhnfStep.beta
  have hl : Term.app (.lam (.app (.var 0) (.var 0))) omegaHalf = omega := by
    rw [omega_def]; exact congrArg (fun x ↦ Term.app x omegaHalf) omegaHalf_def.symm
  have hr : (Term.app (.var 0) (.var 0)).subst 0 omegaHalf = omega := by simp [omega_def]
  rwa [hl, hr] at h
/-- $\Omega$ has no weak head normal form. -/
theorem omega_noWhnf : omega.NoWhnf := Term.NoWhnf.of_self_step whnfStep_omega
/-- Existence of a closed $\lambda$-term with no weak head normal form. -/
theorem exists_closed_noWhnf : ∃ t : Term, t.Closed ∧ t.NoWhnf :=
  ⟨omega, omega_closed, omega_noWhnf⟩

/-! ### Church Numerals, Arithmetic, and Call-by-Name Branching -/

/-- `n`-fold iterated application `f (f (... (f x) ...))`. -/
def iterApp : ℕ → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iterApp n f x)

/-- Base case of `iterApp`. -/
@[simp, grind =] lemma iterApp_zero (f x : Term) : iterApp 0 f x = x := by rfl
/-- Successor case of `iterApp`. -/
@[simp, grind =] lemma iterApp_succ (n : ℕ) (f x : Term) :
    iterApp (n + 1) f x = .app f (iterApp n f x) := by rfl
/-- Addition law for iterated application. -/
theorem iterApp_add (m n : ℕ) (f x : Term) :
    iterApp (m + n) f x = iterApp m f (iterApp n f x) := by
  induction m with | zero => simp | succ m ih => simp [Nat.succ_add, ih]
/-- Shifting the inner application inside `iterApp (n + 1) f x`. -/
theorem iterApp_succ_right (n : ℕ) (f x : Term) :
    iterApp (n + 1) f x = iterApp n f (.app f x) := by
  simpa [iterApp_succ] using iterApp_add n 1 f x
/-- Shifting distributes over `iterApp`. -/
@[simp, grind =] theorem iterApp_shift (d c n : ℕ) (f x : Term) :
    (iterApp n f x).shift d c = iterApp n (f.shift d c) (x.shift d c) := by
  induction n with | zero => rfl | succ n ih => simp [ih]
/-- Substitution distributes over `iterApp`. -/
@[simp, grind =] theorem iterApp_subst (n k : ℕ) (f x u : Term) :
    (iterApp n f x).subst k u = iterApp n (f.subst k u) (x.subst k u) := by
  induction n with | zero => rfl | succ n ih => simp [ih]
/-- `iterApp n f x` inherits `Term.ClosedAt` from `f` and `x`. -/
theorem closedAt_iterApp {c : ℕ} (n : ℕ) {f x : Term}
    (hf : f.ClosedAt c) (hx : x.ClosedAt c) : (iterApp n f x).ClosedAt c := by
  induction n with | zero => exact hx | succ n ih => exact (Term.closedAt_app c f _).mpr ⟨hf, ih⟩
/-- Congruence of `BetaSteps` under `iterApp`. -/
theorem BetaSteps.iterApp_congr (n : ℕ) {f f' x x' : Term}
    (hf : BetaSteps f f') (hx : BetaSteps x x') : BetaSteps (iterApp n f x) (iterApp n f' x') := by
  induction n with | zero => exact hx | succ n ih => exact BetaSteps.app hf ih
/-- Congruence of `BetaEquiv` under `iterApp`. -/
theorem BetaEquiv.iterApp_congr (n : ℕ) {f f' x x' : Term}
    (hf : BetaEquiv f f') (hx : BetaEquiv x x') : BetaEquiv (iterApp n f x) (iterApp n f' x') := by
  induction n with | zero => exact hx | succ n ih => exact BetaEquiv.app hf ih

/-- The Church numeral $\underline{n} := \lambda f x.\, f^n x$. -/
def church (n : ℕ) : Term := .lam (.lam (iterApp n (.var 1) (.var 0)))
/-- Definitional expansion of `church`. -/
lemma church_def (n : ℕ) : church n = .lam (.lam (iterApp n (.var 1) (.var 0))) := by rfl
/-- Every Church numeral `church n` is closed. -/
theorem church_closed (n : ℕ) : (church n).Closed := by
  rw [church_def]
  exact (Term.closedAt_lam 0 _).mpr ((Term.closedAt_lam 1 _).mpr
    (closedAt_iterApp n (by simp) (by simp)))

/-- Weak head reduction `church n · f · x →* iterApp n f x`. -/
theorem whnfSteps_church (n : ℕ) (f x : Term) :
    WhnfSteps (.app (.app (church n) f) x) (iterApp n f x) := by
  rw [church_def]; exact whnfSteps_lam2_eq (by simp)
/-- Weak head reduction `church 0 · f · x →* x`. -/
theorem whnfSteps_church_zero (f x : Term) : WhnfSteps (.app (.app (church 0) f) x) x :=
  whnfSteps_church 0 f x
/-- Weak head reduction `church (n + 1) · f · x →* f · iterApp n f x`. -/
theorem whnfSteps_church_succ (n : ℕ) (f x : Term) :
    WhnfSteps (.app (.app (church (n + 1)) f) x) (.app f (iterApp n f x)) :=
  whnfSteps_church (n + 1) f x
/-- Multi-step $\beta$-reduction `church n · f · x →β* iterApp n f x`. -/
theorem betaSteps_church (n : ℕ) (f x : Term) :
    BetaSteps (.app (.app (church n) f) x) (iterApp n f x) := (whnfSteps_church n f x).betaSteps
/-- $\beta$-equivalence `church n · f · x ≡β iterApp n f x`. -/
theorem betaEquiv_church (n : ℕ) (f x : Term) :
    BetaEquiv (.app (.app (church n) f) x) (iterApp n f x) := (whnfSteps_church n f x).betaEquiv
/-- Recursive step $\beta$-equivalence `church (n + 1) · s · t ≡β s · (church n · s · t)`. -/
theorem betaEquiv_church_succ_step (n : ℕ) (s t : Term) :
    BetaEquiv (.app (.app (church (n + 1)) s) t) (.app s (.app (.app (church n) s) t)) :=
  (betaEquiv_church (n + 1) s t).trans
    (BetaEquiv.appRight (BetaEquiv.symm (betaEquiv_church n s t)))

/-- Church successor combinator $S := \lambda n f x.\, f\,(n\,f\,x)$. -/
def succTerm : Term :=
  .lam (.lam (.lam (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))
/-- Definitional expansion of `succTerm`. -/
lemma succTerm_def :
    succTerm = .lam (.lam (.lam (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0))))) := by
  rfl
/-- `succTerm` is closed. -/
theorem succTerm_closed : succTerm.Closed := by simp [succTerm_def]
/-- Weak head unfolding `succTerm · M · f · x →* f · (M · f · x)`. -/
theorem whnfSteps_succTerm (M f x : Term) :
    WhnfSteps (.app (.app (.app succTerm M) f) x) (.app f (.app (.app M f) x)) := by
  rw [succTerm_def]; exact whnfSteps_lam3_eq (by simp [subst_shift_two])
/-- Multi-step $\beta$-reduction `succTerm · church n →β* church (n + 1)`. -/
theorem betaSteps_succTerm (n : ℕ) : BetaSteps (.app succTerm (church n)) (church (n + 1)) := by
  rw [succTerm_def, church_def (n + 1)]
  refine (BetaSteps.beta _ _).trans ?_
  simpa [Term.shift_of_closed _ _ (church_closed n)] using
    BetaSteps.lam (BetaSteps.lam (BetaSteps.appRight (betaSteps_church n (.var 1) (.var 0))))
/-- $\beta$-equivalence `succTerm · church n ≡β church (n + 1)`. -/
theorem betaEquiv_succTerm (n : ℕ) : BetaEquiv (.app succTerm (church n)) (church (n + 1)) :=
  (betaSteps_succTerm n).betaEquiv

/-- Zero-test combinator $Z := \lambda n s t.\, n\,(\lambda \_.\, t)\,s$. -/
def zeroTest : Term := .lam (.lam (.lam (.app (.app (.var 2) (.lam (.var 1))) (.var 1))))
/-- Definitional expansion of `zeroTest`. -/
lemma zeroTest_def :
    zeroTest = .lam (.lam (.lam (.app (.app (.var 2) (.lam (.var 1))) (.var 1)))) := by rfl
/-- `zeroTest` is closed. -/
theorem zeroTest_closed : zeroTest.Closed := by simp [zeroTest_def]
/-- Call-by-name head expansion `zeroTest · M · s · t →* M · (λ _. t↑1) · s`. -/
theorem whnfSteps_zeroTest_head (M s t : Term) :
    WhnfSteps (.app (.app (.app zeroTest M) s) t) (.app (.app M (.lam (t.shift 1 0))) s) := by
  rw [zeroTest_def]; exact whnfSteps_lam3_eq (by simp [subst_shift_two])
/-- Weak head reduction `zeroTest · M · s · t →* s` when `WhnfSteps M (church 0)`. -/
theorem whnfSteps_zeroTest_zero {M : Term} (hM : WhnfSteps M (church 0)) (s t : Term) :
    WhnfSteps (.app (.app (.app zeroTest M) s) t) s :=
  (whnfSteps_zeroTest_head M s t).trans
    ((WhnfSteps.appLeft (WhnfSteps.appLeft hM)).trans (whnfSteps_church_zero _ s))
/-- Weak head reduction `zeroTest · M · s · t →* t` when `WhnfSteps M (church (n + 1))`. -/
theorem whnfSteps_zeroTest_succ {M : Term} {n : ℕ}
    (hM : WhnfSteps M (church (n + 1))) (s t : Term) :
    WhnfSteps (.app (.app (.app zeroTest M) s) t) t :=
  (whnfSteps_zeroTest_head M s t).trans ((WhnfSteps.appLeft (WhnfSteps.appLeft hM)).trans
    ((whnfSteps_church_succ n (.lam (t.shift 1 0)) s).trans (whnfSteps_beta_eq (by simp))))
/-- Non-termination propagation through `zeroTest`. -/
theorem Term.NoWhnf.zeroTest {M : Term} (hM : M.NoWhnf) (s t : Term) :
    (Term.app (.app (.app zeroTest M) s) t).NoWhnf :=
  ((hM.app_left (.lam (t.shift 1 0))).app_left s).of_whnfSteps (whnfSteps_zeroTest_head M s t)
/-- Multi-step $\beta$-reduction `zeroTest · church 0 · s · t →β* s`. -/
theorem betaSteps_zeroTest_zero (s t : Term) :
    BetaSteps (.app (.app (.app zeroTest (church 0)) s) t) s :=
  (whnfSteps_zeroTest_zero (WhnfSteps.refl _) s t).betaSteps
/-- Multi-step $\beta$-reduction `zeroTest · church (n + 1) · s · t →β* t`. -/
theorem betaSteps_zeroTest_succ (n : ℕ) (s t : Term) :
    BetaSteps (.app (.app (.app zeroTest (church (n + 1))) s) t) t :=
  (whnfSteps_zeroTest_succ (WhnfSteps.refl _) s t).betaSteps
/-- $\beta$-equivalence `zeroTest · church 0 · s · t ≡β s`. -/
theorem betaEquiv_zeroTest_zero (s t : Term) :
    BetaEquiv (.app (.app (.app zeroTest (church 0)) s) t) s :=
  (whnfSteps_zeroTest_zero (WhnfSteps.refl _) s t).betaEquiv
/-- $\beta$-equivalence `zeroTest · church (n + 1) · s · t ≡β t`. -/
theorem betaEquiv_zeroTest_succ (n : ℕ) (s t : Term) :
    BetaEquiv (.app (.app (.app zeroTest (church (n + 1))) s) t) t :=
  (whnfSteps_zeroTest_succ (WhnfSteps.refl _) s t).betaEquiv

/-- Doubling combinator $B := \lambda n f x.\, n\,f\,(n\,f\,x)$. -/
def doubleTerm : Term :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0)))))
/-- Definitional expansion of `doubleTerm`. -/
lemma doubleTerm_def :
    doubleTerm = .lam (.lam (.lam (.app (.app (.var 2) (.var 1))
      (.app (.app (.var 2) (.var 1)) (.var 0))))) := by rfl
/-- `doubleTerm` is closed. -/
theorem doubleTerm_closed : doubleTerm.Closed := by simp [doubleTerm_def]
/-- Multi-step $\beta$-reduction `doubleTerm · church n →β* church (2 * n)`. -/
theorem betaSteps_doubleTerm (n : ℕ) :
    BetaSteps (.app doubleTerm (church n)) (church (2 * n)) := by
  rw [doubleTerm_def, church_def (2 * n), show 2 * n = n + n by omega, iterApp_add]
  refine (BetaSteps.beta _ _).trans ?_
  simpa [Term.shift_of_closed _ _ (church_closed n)] using
    BetaSteps.lam (BetaSteps.lam ((BetaSteps.appRight (betaSteps_church n (.var 1) (.var 0))).trans
      (betaSteps_church n (.var 1) (iterApp n (.var 1) (.var 0)))))
/-- $\beta$-equivalence `doubleTerm · church n ≡β church (2 * n)`. -/
theorem betaEquiv_doubleTerm (n : ℕ) :
    BetaEquiv (.app doubleTerm (church n)) (church (2 * n)) := (betaSteps_doubleTerm n).betaEquiv

/-- Successor-double combinator $C := \lambda n f x.\, f\,(n\,f\,(n\,f\,x))$. -/
def succDoubleTerm : Term :=
  .lam (.lam (.lam (.app (.var 1)
    (.app (.app (.var 2) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))))
/-- Definitional expansion of `succDoubleTerm`. -/
lemma succDoubleTerm_def :
    succDoubleTerm = .lam (.lam (.lam (.app (.var 1)
      (.app (.app (.var 2) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0)))))) := by rfl
/-- `succDoubleTerm` is closed. -/
theorem succDoubleTerm_closed : succDoubleTerm.Closed := by simp [succDoubleTerm_def]
/-- Multi-step $\beta$-reduction `succDoubleTerm · church n →β* church (2 * n + 1)`. -/
theorem betaSteps_succDoubleTerm (n : ℕ) :
    BetaSteps (.app succDoubleTerm (church n)) (church (2 * n + 1)) := by
  rw [succDoubleTerm_def, church_def (2 * n + 1), iterApp_succ, show 2 * n = n + n by omega,
    iterApp_add]
  refine (BetaSteps.beta _ _).trans ?_
  simpa [Term.shift_of_closed _ _ (church_closed n)] using
    BetaSteps.lam (BetaSteps.lam (BetaSteps.appRight
      ((BetaSteps.appRight (betaSteps_church n (.var 1) (.var 0))).trans
        (betaSteps_church n (.var 1) (iterApp n (.var 1) (.var 0))))))
/-- $\beta$-equivalence `succDoubleTerm · church n ≡β church (2 * n + 1)`. -/
theorem betaEquiv_succDoubleTerm (n : ℕ) :
    BetaEquiv (.app succDoubleTerm (church n)) (church (2 * n + 1)) :=
  (betaSteps_succDoubleTerm n).betaEquiv

/-- Church boolean negation $\lambda b x y.\, b\,y\,x$. -/
def notTerm : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
/-- Definitional expansion of `notTerm`. -/
lemma notTerm_def : notTerm = .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))) := by rfl
/-- `notTerm` is closed. -/
theorem notTerm_closed : notTerm.Closed := by simp [notTerm_def]
/-- Weak head reduction `notTerm · b · x · y →* b · y · x`. -/
theorem whnfSteps_notTerm (b x y : Term) :
    WhnfSteps (.app (.app (.app notTerm b) x) y) (.app (.app b y) x) := by
  rw [notTerm_def]; exact whnfSteps_lam3_eq (by simp [subst_shift_two])

/-- Parity-test combinator $E := \lambda n s t.\, n\,\mathrm{not}\,K\,s\,t$. -/
def evenTest : Term :=
  .lam (.lam (.lam (.app (.app (.app (.app (.var 2) notTerm) combK) (.var 1)) (.var 0))))
/-- Definitional expansion of `evenTest`. -/
lemma evenTest_def :
    evenTest = .lam (.lam (.lam (.app (.app (.app (.app (.var 2) notTerm) combK) (.var 1))
      (.var 0)))) := by rfl
/-- `evenTest` is closed. -/
theorem evenTest_closed : evenTest.Closed := by
  simp [evenTest_def, notTerm_closed.closedAt, combK_closed.closedAt]
/-- Call-by-name head expansion `evenTest · M · s · t →* M · notTerm · combK · s · t`. -/
theorem whnfSteps_evenTest_head (M s t : Term) :
    WhnfSteps (.app (.app (.app evenTest M) s) t)
      (.app (.app (.app (.app M notTerm) combK) s) t) := by
  rw [evenTest_def]
  exact whnfSteps_lam3_eq (by
    simp [subst_shift_two, Term.subst_of_closed _ _ notTerm_closed,
      Term.subst_of_closed _ _ combK_closed])

private lemma whnfSteps_iterApp_notTerm (k : ℕ) (s t : Term) :
    WhnfSteps (.app (.app (iterApp k notTerm combK) s) t) (if k % 2 = 0 then s else t) := by
  induction k generalizing s t with
  | zero => simpa using whnfSteps_combK s t
  | succ k ih =>
    have hstep := (whnfSteps_notTerm (iterApp k notTerm combK) s t).trans (ih t s)
    by_cases hk : k % 2 = 0
    · simpa [iterApp_succ, hk, show (k + 1) % 2 ≠ 0 by omega] using hstep
    · simpa [iterApp_succ, hk, show (k + 1) % 2 = 0 by omega] using hstep

/-- Weak head parity evaluation when `WhnfSteps M (church k)`. -/
theorem whnfSteps_evenTest_church {M : Term} {k : ℕ} (hM : WhnfSteps M (church k)) (s t : Term) :
    WhnfSteps (.app (.app (.app evenTest M) s) t) (if k % 2 = 0 then s else t) :=
  (whnfSteps_evenTest_head M s t).trans
    ((WhnfSteps.appLeft (WhnfSteps.appLeft (WhnfSteps.appLeft (WhnfSteps.appLeft hM)))).trans
      ((WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_church k notTerm combK))).trans
        (whnfSteps_iterApp_notTerm k s t)))
/-- Weak head reduction `evenTest · M · s · t →* s` when `WhnfSteps M (church (2 * n))`. -/
theorem whnfSteps_evenTest_even {M : Term} {n : ℕ}
    (hM : WhnfSteps M (church (2 * n))) (s t : Term) :
    WhnfSteps (.app (.app (.app evenTest M) s) t) s := by
  simpa [Nat.mul_mod_right] using whnfSteps_evenTest_church hM s t
/-- Weak head reduction `evenTest · M · s · t →* t` when `WhnfSteps M (church (2 * n + 1))`. -/
theorem whnfSteps_evenTest_odd {M : Term} {n : ℕ}
    (hM : WhnfSteps M (church (2 * n + 1))) (s t : Term) :
    WhnfSteps (.app (.app (.app evenTest M) s) t) t := by
  simpa [show (2 * n + 1) % 2 ≠ 0 by omega] using whnfSteps_evenTest_church hM s t
/-- Non-termination propagation through `evenTest`. -/
theorem Term.NoWhnf.evenTest {M : Term} (hM : M.NoWhnf) (s t : Term) :
    (Term.app (.app (.app evenTest M) s) t).NoWhnf :=
  ((((hM.app_left notTerm).app_left combK).app_left s).app_left t).of_whnfSteps
    (whnfSteps_evenTest_head M s t)
/-- Multi-step $\beta$-reduction `evenTest · church (2 * n) · s · t →β* s`. -/
theorem betaSteps_evenTest_even (n : ℕ) (s t : Term) :
    BetaSteps (.app (.app (.app evenTest (church (2 * n))) s) t) s :=
  (whnfSteps_evenTest_even (WhnfSteps.refl _) s t).betaSteps
/-- Multi-step $\beta$-reduction `evenTest · church (2 * n + 1) · s · t →β* t`. -/
theorem betaSteps_evenTest_odd (n : ℕ) (s t : Term) :
    BetaSteps (.app (.app (.app evenTest (church (2 * n + 1))) s) t) t :=
  (whnfSteps_evenTest_odd (WhnfSteps.refl _) s t).betaSteps
/-- $\beta$-equivalence `evenTest · church (2 * n) · s · t ≡β s`. -/
theorem betaEquiv_evenTest_even (n : ℕ) (s t : Term) :
    BetaEquiv (.app (.app (.app evenTest (church (2 * n))) s) t) s :=
  (whnfSteps_evenTest_even (WhnfSteps.refl _) s t).betaEquiv
/-- $\beta$-equivalence `evenTest · church (2 * n + 1) · s · t ≡β t`. -/
theorem betaEquiv_evenTest_odd (n : ℕ) (s t : Term) :
    BetaEquiv (.app (.app (.app evenTest (church (2 * n + 1))) s) t) t :=
  (whnfSteps_evenTest_odd (WhnfSteps.refl _) s t).betaEquiv

/-- Church pair constructor $\lambda a b p.\, p\,a\,b$. -/
def pairTerm : Term := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))
/-- Definitional expansion of `pairTerm`. -/
lemma pairTerm_def :
    pairTerm = .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1)))) := by rfl
/-- `pairTerm` is closed. -/
theorem pairTerm_closed : pairTerm.Closed := by simp [pairTerm_def]
/-- Church first-projection combinator $\lambda p.\, p\,K$. -/
def fstTerm : Term := .lam (.app (.var 0) combK)
/-- Definitional expansion of `fstTerm`. -/
lemma fstTerm_def : fstTerm = .lam (.app (.var 0) combK) := by rfl
/-- `fstTerm` is closed. -/
theorem fstTerm_closed : fstTerm.Closed := by simp [fstTerm_def, combK_closed.closedAt]
/-- Church second-projection combinator $\lambda p.\, p\,(KI)$. -/
def sndTerm : Term := .lam (.app (.var 0) combKI)
/-- Definitional expansion of `sndTerm`. -/
lemma sndTerm_def : sndTerm = .lam (.app (.var 0) combKI) := by rfl
/-- `sndTerm` is closed. -/
theorem sndTerm_closed : sndTerm.Closed := by simp [sndTerm_def, combKI_closed.closedAt]

/-- Weak head reduction `pairTerm · a · b · p →* p · a · b`. -/
theorem whnfSteps_pairTerm (a b p : Term) :
    WhnfSteps (.app (.app (.app pairTerm a) b) p) (.app (.app p a) b) := by
  rw [pairTerm_def]; exact whnfSteps_lam3_eq (by simp [subst_shift_two])
/-- Multi-step $\beta$-reduction `pairTerm · a · b · p →β* p · a · b`. -/
theorem betaSteps_pairTerm (a b p : Term) :
    BetaSteps (.app (.app (.app pairTerm a) b) p) (.app (.app p a) b) :=
  (whnfSteps_pairTerm a b p).betaSteps
/-- $\beta$-equivalence `pairTerm · a · b · p ≡β p · a · b`. -/
theorem betaEquiv_pairTerm (a b p : Term) :
    BetaEquiv (.app (.app (.app pairTerm a) b) p) (.app (.app p a) b) :=
  (whnfSteps_pairTerm a b p).betaEquiv
/-- Weak head reduction `fstTerm · (pairTerm · a · b) →* a`. -/
theorem whnfSteps_fstTerm (a b : Term) :
    WhnfSteps (.app fstTerm (.app (.app pairTerm a) b)) a := by
  rw [fstTerm_def]
  have h1 := whnfSteps_beta_eq (t := .app (.var 0) combK) (u := .app (.app pairTerm a) b)
    (r := .app (.app (.app pairTerm a) b) combK) (by simp [Term.subst_of_closed _ _ combK_closed])
  exact h1.trans ((whnfSteps_pairTerm a b combK).trans (whnfSteps_combK a b))
/-- Weak head reduction `sndTerm · (pairTerm · a · b) →* b`. -/
theorem whnfSteps_sndTerm (a b : Term) :
    WhnfSteps (.app sndTerm (.app (.app pairTerm a) b)) b := by
  rw [sndTerm_def]
  have h1 := whnfSteps_beta_eq (t := .app (.var 0) combKI) (u := .app (.app pairTerm a) b)
    (r := .app (.app (.app pairTerm a) b) combKI) (by simp [Term.subst_of_closed _ _ combKI_closed])
  exact h1.trans ((whnfSteps_pairTerm a b combKI).trans (whnfSteps_combKI a b))
/-- Multi-step $\beta$-reduction `fstTerm · (pairTerm · a · b) →β* a`. -/
theorem betaSteps_fstTerm (a b : Term) :
    BetaSteps (.app fstTerm (.app (.app pairTerm a) b)) a := (whnfSteps_fstTerm a b).betaSteps
/-- Multi-step $\beta$-reduction `sndTerm · (pairTerm · a · b) →β* b`. -/
theorem betaSteps_sndTerm (a b : Term) :
    BetaSteps (.app sndTerm (.app (.app pairTerm a) b)) b := (whnfSteps_sndTerm a b).betaSteps
/-- $\beta$-equivalence `fstTerm · (pairTerm · a · b) ≡β a`. -/
theorem betaEquiv_fstTerm (a b : Term) :
    BetaEquiv (.app fstTerm (.app (.app pairTerm a) b)) a := (whnfSteps_fstTerm a b).betaEquiv
/-- $\beta$-equivalence `sndTerm · (pairTerm · a · b) ≡β b`. -/
theorem betaEquiv_sndTerm (a b : Term) :
    BetaEquiv (.app sndTerm (.app (.app pairTerm a) b)) b := (whnfSteps_sndTerm a b).betaEquiv

/-- Step combinator used by `halfTerm` on pairs `(flag, acc)`. -/
def halfStep : Term :=
  .lam (.app (.app pairTerm (.app (.app (.app fstTerm (.var 0)) combKI) combK))
    (.app (.app (.app fstTerm (.var 0)) (.app sndTerm (.var 0)))
      (.app succTerm (.app sndTerm (.var 0)))))
/-- Definitional expansion of `halfStep`. -/
lemma halfStep_def :
    halfStep = .lam (.app (.app pairTerm (.app (.app (.app fstTerm (.var 0)) combKI) combK))
      (.app (.app (.app fstTerm (.var 0)) (.app sndTerm (.var 0)))
        (.app succTerm (.app sndTerm (.var 0))))) := by rfl
/-- `halfStep` is closed. -/
theorem halfStep_closed : halfStep.Closed := by
  simp [halfStep_def, pairTerm_closed.closedAt, fstTerm_closed.closedAt,
    sndTerm_closed.closedAt, succTerm_closed.closedAt, combKI_closed.closedAt,
    combK_closed.closedAt]

/-- Integer halving combinator
$H := \lambda n.\, \mathrm{snd}\,(n\,\mathrm{halfStep}\,(\mathrm{pair}\,K\,\underline{0}))$. -/
def halfTerm : Term :=
  .lam (.app sndTerm (.app (.app (.var 0) halfStep) (.app (.app pairTerm combK) (church 0))))
/-- Definitional expansion of `halfTerm`. -/
lemma halfTerm_def :
    halfTerm = .lam (.app sndTerm (.app (.app (.var 0) halfStep)
      (.app (.app pairTerm combK) (church 0)))) := by rfl
/-- `halfTerm` is closed. -/
theorem halfTerm_closed : halfTerm.Closed := by
  simp [halfTerm_def, sndTerm_closed.closedAt, halfStep_closed.closedAt,
    pairTerm_closed.closedAt, combK_closed.closedAt, (church_closed 0).closedAt]

private lemma halfStep_pair (flag : Term) (k : ℕ) :
    BetaSteps (.app halfStep (.app (.app pairTerm flag) (church k)))
      (.app (.app pairTerm (.app (.app flag combKI) combK))
        (.app (.app flag (church k)) (.app succTerm (church k)))) := by
  have hfst := betaSteps_fstTerm flag (church k)
  have hsnd := betaSteps_sndTerm flag (church k)
  rw [halfStep_def]; refine (BetaSteps.beta _ _).trans ?_
  simpa [Term.subst_of_closed _ _ pairTerm_closed, Term.subst_of_closed _ _ fstTerm_closed,
    Term.subst_of_closed _ _ sndTerm_closed, Term.subst_of_closed _ _ succTerm_closed,
    Term.subst_of_closed _ _ combKI_closed, Term.subst_of_closed _ _ combK_closed] using
    BetaSteps.app (BetaSteps.appRight (BetaSteps.appLeft (BetaSteps.appLeft hfst)))
      (BetaSteps.app (BetaSteps.app hfst hsnd) (BetaSteps.appRight hsnd))

private lemma betaSteps_iterApp_halfStep (n : ℕ) :
    BetaSteps (iterApp n halfStep (.app (.app pairTerm combK) (church 0)))
      (.app (.app pairTerm (if n % 2 = 0 then combK else combKI)) (church (n / 2))) := by
  induction n with
  | zero => exact BetaSteps.refl _
  | succ n ih =>
    rw [iterApp_succ]; refine (BetaSteps.appRight ih).trans ?_
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte, show (n + 1) % 2 ≠ 0 by omega, show (n + 1) / 2 = n / 2 by omega]
      exact (halfStep_pair combK (n / 2)).trans (BetaSteps.app
        (BetaSteps.appRight (betaSteps_combK combKI combK))
        (betaSteps_combK (church (n / 2)) (.app succTerm (church (n / 2)))))
    · simp only [hn, ↓reduceIte, show (n + 1) % 2 = 0 by omega,
        show (n + 1) / 2 = n / 2 + 1 by omega]
      exact (halfStep_pair combKI (n / 2)).trans (BetaSteps.app
        (BetaSteps.appRight (betaSteps_combKI combKI combK))
        ((betaSteps_combKI (church (n / 2)) (.app succTerm (church (n / 2)))).trans
          (betaSteps_succTerm (n / 2))))

/-- Multi-step $\beta$-reduction `halfTerm · church n →β* church (n / 2)`. -/
theorem betaSteps_halfTerm (n : ℕ) : BetaSteps (.app halfTerm (church n)) (church (n / 2)) := by
  rw [halfTerm_def]; refine (BetaSteps.beta _ _).trans ?_
  simpa [Term.subst_of_closed _ _ sndTerm_closed, Term.subst_of_closed _ _ halfStep_closed,
    Term.subst_of_closed _ _ pairTerm_closed, Term.subst_of_closed _ _ combK_closed,
    Term.subst_of_closed _ _ (church_closed 0)] using
    (BetaSteps.appRight ((betaSteps_church n halfStep _).trans
      (betaSteps_iterApp_halfStep n))).trans (betaSteps_sndTerm _ (church (n / 2)))
/-- $\beta$-equivalence `halfTerm · church n ≡β church (n / 2)`. -/
theorem betaEquiv_halfTerm (n : ℕ) : BetaEquiv (.app halfTerm (church n)) (church (n / 2)) :=
  (betaSteps_halfTerm n).betaEquiv

/-- Church addition combinator $\mathrm{add} := \lambda m n f x.\, m\,f\,(n\,f\,x)$. -/
def addTerm : Term :=
  .lam (.lam (.lam (.lam (.app (.app (.var 3) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))))
/-- Definitional expansion of `addTerm`. -/
lemma addTerm_def :
    addTerm = .lam (.lam (.lam (.lam (.app (.app (.var 3) (.var 1))
      (.app (.app (.var 2) (.var 1)) (.var 0)))))) := by rfl
/-- `addTerm` is closed. -/
theorem addTerm_closed : addTerm.Closed := by simp [addTerm_def]
/-- Multi-step $\beta$-reduction `addTerm · church m · church n →β* church (m + n)`. -/
theorem betaSteps_addTerm (m n : ℕ) :
    BetaSteps (.app (.app addTerm (church m)) (church n)) (church (m + n)) := by
  rw [addTerm_def, church_def (m + n), iterApp_add]
  refine (betaSteps_lam4_closed (church_closed m) (church_closed n)).trans ?_
  simpa [Term.subst_of_closed _ _ (church_closed m)] using BetaSteps.lam (BetaSteps.lam
    ((BetaSteps.appRight (betaSteps_church n (.var 1) (.var 0))).trans
      (betaSteps_church m (.var 1) (iterApp n (.var 1) (.var 0)))))
/-- $\beta$-equivalence `addTerm · church m · church n ≡β church (m + n)`. -/
theorem betaEquiv_addTerm (m n : ℕ) :
    BetaEquiv (.app (.app addTerm (church m)) (church n)) (church (m + n)) :=
  (betaSteps_addTerm m n).betaEquiv

/-- Church multiplication combinator $\mathrm{mul} := \lambda m n f x.\, m\,(n\,f)\,x$. -/
def mulTerm : Term :=
  .lam (.lam (.lam (.lam (.app (.app (.var 3) (.app (.var 2) (.var 1))) (.var 0)))))
/-- Definitional expansion of `mulTerm`. -/
lemma mulTerm_def :
    mulTerm = .lam (.lam (.lam (.lam (.app (.app (.var 3) (.app (.var 2) (.var 1)))
      (.var 0))))) := by rfl
/-- `mulTerm` is closed. -/
theorem mulTerm_closed : mulTerm.Closed := by simp [mulTerm_def]

private lemma betaSteps_iterApp_mul (m n : ℕ) :
    BetaSteps (iterApp m (.lam (iterApp n (.var 2) (.var 0))) (.var 0))
      (iterApp (m * n) (.var 1) (.var 0)) := by
  induction m with
  | zero => simp [BetaSteps.refl]
  | succ m ih =>
    rw [iterApp_succ]; refine (BetaSteps.appRight ih).trans ?_
    have hstep := BetaSteps.beta (iterApp n (.var 2) (.var 0)) (iterApp (m * n) (.var 1) (.var 0))
    simpa [iterApp_subst, Nat.succ_mul, Nat.add_comm, iterApp_add] using hstep

/-- Multi-step $\beta$-reduction `mulTerm · church m · church n →β* church (m * n)`. -/
theorem betaSteps_mulTerm (m n : ℕ) :
    BetaSteps (.app (.app mulTerm (church m)) (church n)) (church (m * n)) := by
  have hnBody : BetaSteps (.app (church n) (.var 1)) (.lam (iterApp n (.var 2) (.var 0))) := by
    rw [church_def n]
    simpa [iterApp_subst] using BetaSteps.beta (.lam (iterApp n (.var 1) (.var 0))) (.var 1)
  rw [mulTerm_def, church_def (m * n)]
  refine (betaSteps_lam4_closed (church_closed m) (church_closed n)).trans ?_
  simpa [Term.subst_of_closed _ _ (church_closed m)] using BetaSteps.lam (BetaSteps.lam
    ((BetaSteps.appLeft (BetaSteps.appRight (t := church m) hnBody)).trans
      ((betaSteps_church m _ (.var 0)).trans (betaSteps_iterApp_mul m n))))
/-- $\beta$-equivalence `mulTerm · church m · church n ≡β church (m * n)`. -/
theorem betaEquiv_mulTerm (m n : ℕ) :
    BetaEquiv (.app (.app mulTerm (church m)) (church n)) (church (m * n)) :=
  (betaSteps_mulTerm m n).betaEquiv

/-- Kleene predecessor pair-step combinator
$\lambda p.\, \mathrm{pair}\,(\mathrm{snd}\,p)\,(S\,(\mathrm{snd}\,p))$. -/
def predStep : Term :=
  .lam (.app (.app pairTerm (.app sndTerm (.var 0))) (.app succTerm (.app sndTerm (.var 0))))
/-- Definitional expansion of `predStep`. -/
lemma predStep_def :
    predStep = .lam (.app (.app pairTerm (.app sndTerm (.var 0)))
      (.app succTerm (.app sndTerm (.var 0)))) := by rfl
/-- `predStep` is closed. -/
theorem predStep_closed : predStep.Closed := by
  simp [predStep_def, pairTerm_closed.closedAt, sndTerm_closed.closedAt,
    succTerm_closed.closedAt]

/-- Church predecessor combinator
$\mathrm{pred} := \lambda n.\, \mathrm{fst}\,(n\,\mathrm{predStep}\,
(\mathrm{pair}\,\underline{0}\,\underline{0}))$. -/
def predTerm : Term :=
  .lam (.app fstTerm (.app (.app (.var 0) predStep) (.app (.app pairTerm (church 0)) (church 0))))
/-- Definitional expansion of `predTerm`. -/
lemma predTerm_def :
    predTerm = .lam (.app fstTerm (.app (.app (.var 0) predStep)
      (.app (.app pairTerm (church 0)) (church 0)))) := by rfl
/-- `predTerm` is closed. -/
theorem predTerm_closed : predTerm.Closed := by
  simp [predTerm_def, fstTerm_closed.closedAt, predStep_closed.closedAt,
    pairTerm_closed.closedAt, (church_closed 0).closedAt]

private lemma predStep_pair (a b : ℕ) :
    BetaSteps (.app predStep (.app (.app pairTerm (church a)) (church b)))
      (.app (.app pairTerm (church b)) (church (b + 1))) := by
  have hsnd := betaSteps_sndTerm (church a) (church b)
  rw [predStep_def]; refine (BetaSteps.beta _ _).trans ?_
  simpa [Term.subst_of_closed _ _ pairTerm_closed, Term.subst_of_closed _ _ sndTerm_closed,
    Term.subst_of_closed _ _ succTerm_closed] using
    BetaSteps.app (BetaSteps.appRight hsnd) ((BetaSteps.appRight hsnd).trans (betaSteps_succTerm b))

private lemma betaSteps_iterApp_predStep (n : ℕ) :
    BetaSteps (iterApp n predStep (.app (.app pairTerm (church 0)) (church 0)))
      (.app (.app pairTerm (church (n - 1))) (church n)) := by
  induction n with
  | zero => exact BetaSteps.refl _
  | succ n ih =>
    rw [iterApp_succ]; refine (BetaSteps.appRight ih).trans ?_
    simpa using predStep_pair (n - 1) n

/-- Multi-step $\beta$-reduction `predTerm · church n →β* church (n - 1)`. -/
theorem betaSteps_predTerm (n : ℕ) : BetaSteps (.app predTerm (church n)) (church (n - 1)) := by
  rw [predTerm_def]; refine (BetaSteps.beta _ _).trans ?_
  simpa [Term.subst_of_closed _ _ fstTerm_closed, Term.subst_of_closed _ _ predStep_closed,
    Term.subst_of_closed _ _ pairTerm_closed, Term.subst_of_closed _ _ (church_closed 0)] using
    (BetaSteps.appRight ((betaSteps_church n predStep _).trans
      (betaSteps_iterApp_predStep n))).trans (betaSteps_fstTerm (church (n - 1)) (church n))
/-- $\beta$-equivalence `predTerm · church n ≡β church (n - 1)`. -/
theorem betaEquiv_predTerm (n : ℕ) : BetaEquiv (.app predTerm (church n)) (church (n - 1)) :=
  (betaSteps_predTerm n).betaEquiv

/-- Church truncated subtraction combinator $\mathrm{sub} := \lambda m n.\, n\,\mathrm{pred}\,m$. -/
def subTerm : Term := .lam (.lam (.app (.app (.var 0) predTerm) (.var 1)))
/-- Definitional expansion of `subTerm`. -/
lemma subTerm_def : subTerm = .lam (.lam (.app (.app (.var 0) predTerm) (.var 1))) := by rfl
/-- `subTerm` is closed. -/
theorem subTerm_closed : subTerm.Closed := by simp [subTerm_def, predTerm_closed.closedAt]

private lemma betaSteps_iterApp_predTerm (m n : ℕ) :
    BetaSteps (iterApp n predTerm (church m)) (church (m - n)) := by
  induction n with
  | zero => exact BetaSteps.refl _
  | succ n ih =>
    rw [iterApp_succ, Nat.sub_succ]
    exact (BetaSteps.appRight ih).trans (betaSteps_predTerm (m - n))

/-- Multi-step $\beta$-reduction `subTerm · church m · church n →β* church (m - n)`. -/
theorem betaSteps_subTerm (m n : ℕ) :
    BetaSteps (.app (.app subTerm (church m)) (church n)) (church (m - n)) := by
  rw [subTerm_def]; refine (whnfSteps_lam2_eq rfl).betaSteps.trans ?_
  simpa [Term.shift_of_closed _ _ (church_closed m), Term.subst_of_closed _ _ predTerm_closed,
    Term.subst_of_closed _ _ (church_closed m)] using
    (betaSteps_church n predTerm (church m)).trans (betaSteps_iterApp_predTerm m n)
/-- $\beta$-equivalence `subTerm · church m · church n ≡β church (m - n)`. -/
theorem betaEquiv_subTerm (m n : ℕ) :
    BetaEquiv (.app (.app subTerm (church m)) (church n)) (church (m - n)) :=
  (betaSteps_subTerm m n).betaEquiv

/-- Concrete positive witness: `combI · church 0 ≡β church 0`. -/
theorem betaEquiv_combI_church_zero : BetaEquiv (.app combI (church 0)) (church 0) :=
  betaEquiv_combI (church 0)

end LambdaCalculus
