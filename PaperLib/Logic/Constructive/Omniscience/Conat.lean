module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Conatural Numbers and Constructive Omniscience

This module formalizes the one-point compactification of the natural numbers, known as the
type of conatural numbers `PaperLib.Conat` ($\mathbb{N}_\infty$), realized constructively as
antitone binary sequences $p : \mathbb{N} \to \mathrm{Bool}$ (downward-closed subsets of
$\mathbb{N}$), together with Escardó's density lemma, selection functional
`PaperLib.Conat.select`, and constructive omniscience (`PaperLib.Conat.isOmniscient`).

All theorems and lemmas in this module are proved constructively without `Classical.choice` and
tagged `@[constructive_zf]`.

## Main definitions

* `PaperLib.Conat`, `PaperLib.Conat.toFun`, `PaperLib.Conat.mk`: the type of antitone binary
  sequences $\mathbb{N} \to \mathrm{Bool}$ with function coercion.
* `PaperLib.Conat.zero`, `PaperLib.Conat.omega`, `PaperLib.Conat.ofNat`, `PaperLib.Conat.succ`,
  `PaperLib.Conat.pred`: the zero conatural $\underline{0}$, the point at infinity $\omega$,
  finite embeddings $\underline{n}$, successor, and predecessor.
* `PaperLib.Conat.select`: Escardó's constructive selection functional on `PaperLib.Conat`.

## Main results

* `PaperLib.Conat.succ_injective`, `PaperLib.Conat.succ_ne_zero`,
  `PaperLib.Conat.ofNat_injective`, `PaperLib.Conat.ofNat_ne_omega`,
  `PaperLib.Conat.eq_zero_or_exists_succ`: constructive Peano-style and coalgebraic step lemmas.
* `PaperLib.Conat.dense_of_decidable`: density of $\{\underline{n} \mid n \in \mathbb{N}\} \cup
  \{\omega\}$ in `PaperLib.Conat` for decidable (`Bool`-valued) predicates.
* `PaperLib.Conat.select_eq_omega_of_forall`, `PaperLib.Conat.select_eq_ofNat_of_first_false`,
  `PaperLib.Conat.select_spec`, `PaperLib.Conat.forall_eq_true_iff_select`,
  `PaperLib.Conat.exists_eq_false_iff_select`, `PaperLib.Conat.isOmniscient`: specification of
  Escardó's selection functional and constructive omniscience of `PaperLib.Conat`.

## References

* M. H. Escardó, *Infinite sets that satisfy the principle of omniscience in any variety of
  constructive mathematics*, Journal of Symbolic Logic 78 (2013), 764–784.
  DOI: 10.2178/jsl.7803040.
* M. H. Escardó, *Exhaustible sets in higher-type computation*, Logical Methods in Computer
  Science 4(3:3) (2008). DOI: 10.2168/lmcs-4(3:3)2008.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Vol. I,
  North-Holland, 1988. DOI: 10.1016/s0049-237x(09)x7019-9.
* Cécilia Pradic, Chad E. Brown, *Cantor-Bernstein implies Excluded Middle*, arXiv:1904.09193
  (2019) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- The type of conatural numbers `ℕ_∞`, consisting of antitone (downward-closed) binary
sequences `p : ℕ → Bool` (`m < n → p n = true → p m = true`). Finite natural numbers `n` correspond
to sequences with exactly `n` leading `true` entries, and `omega` is constantly `true`. -/
@[expose]
def Conat : Type :=
  { p : ℕ → Bool // ∀ ⦃m n : ℕ⦄, m < n → p n = true → p m = true }

namespace Conat

/-- Definitional unfolding of `Conat`. -/
@[constructive_zf]
theorem conat_def :
    Conat = { p : ℕ → Bool // ∀ ⦃m n : ℕ⦄, m < n → p n = true → p m = true } :=
  rfl

/-- Underlying binary sequence of a conatural number. -/
@[expose]
def toFun (p : Conat) : ℕ → Bool :=
  p.val

/-- Definitional unfolding of `Conat.toFun`. -/
@[constructive_zf]
theorem toFun_def (p : Conat) : p.toFun = p.val :=
  rfl

/-- Function coercion viewing a `Conat` as a binary sequence `ℕ → Bool`. -/
instance instCoeFun : CoeFun Conat (fun _ ↦ ℕ → Bool) :=
  ⟨Conat.toFun⟩

/-- Constructor for `Conat` from a sequence `p : ℕ → Bool` and a downward-closure witness. -/
@[expose]
def mk (p : ℕ → Bool) (hp : ∀ ⦃m n : ℕ⦄, m < n → p n = true → p m = true) : Conat :=
  ⟨p, hp⟩

/-- Definitional unfolding of `Conat.mk`. -/
@[constructive_zf]
theorem mk_def (p : ℕ → Bool) (hp : ∀ ⦃m n : ℕ⦄, m < n → p n = true → p m = true) :
    mk p hp = ⟨p, hp⟩ :=
  rfl

/-- Function coercion of `Conat.mk p hp` reduces to `p`. -/
@[simp, grind =, constructive_zf]
theorem coe_mk (p : ℕ → Bool) (hp : ∀ ⦃m n : ℕ⦄, m < n → p n = true → p m = true) :
    (mk p hp : ℕ → Bool) = p :=
  rfl

/-- Underlying sequence of `Conat.mk p hp` reduces to `p`. -/
@[simp, constructive_zf]
theorem toFun_mk (p : ℕ → Bool) (hp : ∀ ⦃m n : ℕ⦄, m < n → p n = true → p m = true) :
    (mk p hp).toFun = p :=
  rfl

/-- Antitonicity (downward closure) of a conatural number with respect to strict inequality. -/
@[constructive_zf]
theorem antitone' (p : Conat) ⦃m n : ℕ⦄ (h : m < n) (hn : p n = true) : p m = true :=
  p.property h hn

/-- Antitonicity (downward closure) of a conatural number with respect to non-strict inequality. -/
@[constructive_zf]
theorem antitone_le (p : Conat) ⦃m n : ℕ⦄ (h : m ≤ n) (hn : p n = true) : p m = true := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq =>
    subst heq
    exact hn
  | inr hlt =>
    exact p.antitone' hlt hn

/-- Upward propagation of `false` along `m ≤ n` for a conatural number. -/
@[constructive_zf]
theorem eq_false_of_le_of_eq_false (p : Conat) ⦃m n : ℕ⦄ (h : m ≤ n) (hm : p m = false) :
    p n = false := by
  cases hpn : p n with
  | false => rfl
  | true =>
    have hpm : p m = true := p.antitone_le h hpn
    rw [hm] at hpm
    cases hpm

/-- Function extensionality for `Conat`. -/
@[ext, constructive_zf]
theorem ext {p q : Conat} (h : ∀ n : ℕ, p n = q n) : p = q :=
  Subtype.ext (funext h)

attribute [constructive_zf] Conat.ext_iff

/-- `Conat.toFun` is injective. -/
@[constructive_zf]
theorem toFun_injective : Function.Injective Conat.toFun :=
  fun _ _ h ↦ Subtype.ext h

section Operations

/-- The zero conatural number $\underline{0}$, constantly `false`. -/
@[expose]
def zero : Conat :=
  mk (fun _ ↦ false) (fun _ _ _ h ↦ Bool.noConfusion h)

/-- Canonical `Inhabited` instance on `Conat`, witnessed by `zero`. -/
instance instInhabited : Inhabited Conat :=
  ⟨zero⟩

/-- Definitional unfolding of `Conat.zero`. -/
@[constructive_zf]
theorem zero_def :
    zero = mk (fun _ ↦ false) (fun _ _ _ h ↦ Bool.noConfusion h) :=
  rfl

/-- Evaluation of `Conat.zero` at any index `n`. -/
@[simp, grind =, constructive_zf]
theorem zero_apply (n : ℕ) : zero n = false :=
  rfl

/-- The infinite conatural number $\omega$, constantly `true`. -/
@[expose]
def omega : Conat :=
  mk (fun _ ↦ true) (fun _ _ _ _ ↦ rfl)

/-- Definitional unfolding of `Conat.omega`. -/
@[constructive_zf]
theorem omega_def :
    omega = mk (fun _ ↦ true) (fun _ _ _ _ ↦ rfl) :=
  rfl

/-- Evaluation of `Conat.omega` at any index `n`. -/
@[simp, grind =, constructive_zf]
theorem omega_apply (n : ℕ) : omega n = true :=
  rfl

/-- Canonical embedding `ℕ → Conat`, sending `n` to the indicator of `< n`. -/
@[expose]
def ofNat (n : ℕ) : Conat :=
  mk (fun m ↦ decide (m < n)) fun _m _k hmk hk ↦
    decide_eq_true (Nat.lt_trans hmk (of_decide_eq_true hk))

/-- Definitional unfolding of `Conat.ofNat`. -/
@[constructive_zf]
theorem ofNat_def (n : ℕ) :
    ofNat n = mk (fun m ↦ decide (m < n)) (fun _m _k hmk hk ↦
      decide_eq_true (Nat.lt_trans hmk (of_decide_eq_true hk))) :=
  rfl

/-- Evaluation of `Conat.ofNat n` at index `m`. -/
@[simp, grind =, constructive_zf]
theorem ofNat_apply (n m : ℕ) : ofNat n m = decide (m < n) :=
  rfl

/-- `ofNat 0` equals `zero`. -/
@[simp, constructive_zf]
theorem ofNat_zero : ofNat 0 = zero := by
  ext m
  simp

/-- `ofNat n` evaluates to `true` at indices `m < n`. -/
@[constructive_zf]
theorem ofNat_apply_of_lt {m n : ℕ} (h : m < n) : ofNat n m = true :=
  decide_eq_true h

/-- `ofNat n` evaluates to `false` at indices `n ≤ m`. -/
@[constructive_zf]
theorem ofNat_apply_of_le {m n : ℕ} (h : n ≤ m) : ofNat n m = false :=
  decide_eq_false (Nat.not_lt.mpr h)

/-- `ofNat n` vanishes at its own index `n`. -/
@[constructive_zf]
theorem ofNat_self (n : ℕ) : ofNat n n = false :=
  ofNat_apply_of_le (Nat.le_refl n)

/-- Successor on `Conat`: prepends `true` at index `0` and shifts `p` right by one. -/
@[expose]
def succ (p : Conat) : Conat :=
  mk (fun n ↦ match n with | 0 => true | k + 1 => p k) fun m n hmn hn ↦ by
    cases m with
    | zero => rfl
    | succ m' =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hmn)
      | succ n' => exact p.antitone' (Nat.lt_of_succ_lt_succ hmn) hn

/-- Definitional unfolding of `Conat.succ`. -/
@[constructive_zf]
theorem succ_def (p : Conat) (n : ℕ) :
    succ p n = match n with | 0 => true | k + 1 => p k :=
  rfl

/-- Evaluation of `Conat.succ p` at index `0`. -/
@[simp, grind =, constructive_zf]
theorem succ_zero_apply (p : Conat) : succ p 0 = true :=
  rfl

/-- Evaluation of `Conat.succ p` at index `n + 1`. -/
@[simp, grind =, constructive_zf]
theorem succ_succ_apply (p : Conat) (n : ℕ) : succ p (n + 1) = p n :=
  rfl

/-- `succ` commutes with `ofNat`. -/
@[simp, constructive_zf]
theorem succ_ofNat (n : ℕ) : succ (ofNat n) = ofNat (n + 1) := by
  ext m
  cases m with
  | zero => simp
  | succ k => simp [Nat.succ_lt_succ_iff]

/-- `omega` is a fixed point of `succ`. -/
@[simp, constructive_zf]
theorem succ_omega : succ omega = omega := by
  ext m
  cases m <;> simp

/-- Predecessor (tail shift) on `Conat`: sends `p` to `n ↦ p (n + 1)`. -/
@[expose]
def pred (p : Conat) : Conat :=
  mk (fun n ↦ p (n + 1)) fun _ _ hmn hn ↦ p.antitone' (Nat.succ_lt_succ hmn) hn

/-- Definitional unfolding of `Conat.pred`. -/
@[constructive_zf]
theorem pred_def (p : Conat) :
    pred p = mk (fun n ↦ p (n + 1)) (fun _ _ hmn hn ↦ p.antitone' (Nat.succ_lt_succ hmn) hn) :=
  rfl

/-- Evaluation of `Conat.pred p` at index `n`. -/
@[simp, grind =, constructive_zf]
theorem pred_apply (p : Conat) (n : ℕ) : pred p n = p (n + 1) :=
  rfl

/-- `pred zero` equals `zero`. -/
@[simp, constructive_zf]
theorem pred_zero : pred zero = zero := by
  ext _
  simp

/-- `pred omega` equals `omega`. -/
@[simp, constructive_zf]
theorem pred_omega : pred omega = omega := by
  ext _
  simp

/-- `pred` is a left inverse to `succ`. -/
@[simp, constructive_zf]
theorem pred_succ (p : Conat) : pred (succ p) = p := by
  ext n
  simp

/-- `pred` shifts `ofNat (n + 1)` back to `ofNat n`. -/
@[simp, constructive_zf]
theorem pred_ofNat_succ (n : ℕ) : pred (ofNat (n + 1)) = ofNat n := by
  rw [← succ_ofNat, pred_succ]

end Operations

section BasicProperties

/-- `Conat.succ` is injective. -/
@[constructive_zf]
theorem succ_injective : Function.Injective succ := by
  intro p q h
  rw [← pred_succ p, ← pred_succ q, h]

/-- No successor equals `zero`. -/
@[constructive_zf]
theorem succ_ne_zero (p : Conat) : succ p ≠ zero := by
  intro h
  have h0 : succ p 0 = zero 0 := congrArg (fun r ↦ r 0) h
  simp at h0

/-- The natural-number embedding `Conat.ofNat` is injective. -/
@[constructive_zf]
theorem ofNat_injective : Function.Injective ofNat := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      have h0 : ofNat 0 0 = ofNat (k + 1) 0 := congrArg (fun r ↦ r 0) h
      simp at h0
  | succ m ih =>
    cases n with
    | zero =>
      have h0 : ofNat (m + 1) 0 = ofNat 0 0 := congrArg (fun r ↦ r 0) h
      simp at h0
    | succ k =>
      have hpred : pred (ofNat (m + 1)) = pred (ofNat (k + 1)) := congrArg pred h
      simp only [pred_ofNat_succ] at hpred
      exact congrArg Nat.succ (ih hpred)

/-- No finite conatural number equals `omega`. -/
@[constructive_zf]
theorem ofNat_ne_omega (n : ℕ) : ofNat n ≠ omega := by
  intro h
  have hn : ofNat n n = omega n := congrArg (fun r ↦ r n) h
  simp at hn

/-- Characterization of `p = zero` by `p 0 = false`. -/
@[constructive_zf]
theorem eq_zero_iff (p : Conat) : p = zero ↔ p 0 = false := by
  constructor
  · intro h
    rw [h, zero_apply]
  · intro h0
    ext n
    rw [zero_apply]
    exact p.eq_false_of_le_of_eq_false (Nat.zero_le n) h0

/-- Characterization of `p = omega` by `∀ n, p n = true`. -/
@[constructive_zf]
theorem eq_omega_iff (p : Conat) : p = omega ↔ ∀ n : ℕ, p n = true := by
  constructor
  · intro h n
    rw [h, omega_apply]
  · intro h
    ext n
    rw [h n, omega_apply]

/-- Characterization of `p = ofNat n` as having `true` strictly below `n` and `false` at `n`. -/
@[constructive_zf]
theorem eq_ofNat_iff (p : Conat) (n : ℕ) :
    p = ofNat n ↔ (∀ k < n, p k = true) ∧ p n = false := by
  constructor
  · intro h
    subst h
    exact ⟨fun _ hk ↦ ofNat_apply_of_lt hk, ofNat_self n⟩
  · rintro ⟨hprev, hfalse⟩
    ext k
    cases Nat.lt_or_ge k n with
    | inl hlt =>
      rw [hprev k hlt, ofNat_apply_of_lt hlt]
    | inr hle =>
      rw [p.eq_false_of_le_of_eq_false hle hfalse, ofNat_apply_of_le hle]

/-- `omega` is the unique fixed point of `Conat.succ`. -/
@[constructive_zf]
theorem succ_eq_self_iff (p : Conat) : succ p = p ↔ p = omega := by
  constructor
  · intro h
    rw [eq_omega_iff]
    intro n
    induction n with
    | zero =>
      rw [← h, succ_zero_apply]
    | succ k ih =>
      rw [← h, succ_succ_apply, ih]
  · intro h
    rw [h, succ_omega]

/-- If `p 0 = true`, then `succ (pred p) = p`. -/
@[constructive_zf]
theorem succ_pred_of_apply_zero {p : Conat} (h : p 0 = true) : succ (pred p) = p := by
  ext n
  cases n with
  | zero => exact h.symm
  | succ k => simp

/-- Constructive coalgebraic step: every conatural number is either `zero` or a successor. -/
@[constructive_zf]
theorem eq_zero_or_exists_succ (p : Conat) : p = zero ∨ ∃ q : Conat, p = succ q := by
  cases hp : p 0 with
  | false =>
    left
    exact (eq_zero_iff p).mpr hp
  | true =>
    right
    exact ⟨pred p, (succ_pred_of_apply_zero hp).symm⟩

end BasicProperties

section Density

/-- Constructive density of finite conaturals and `omega` in `Conat` for decidable predicates:
if a `Bool`-valued predicate holds on `omega` and on every `ofNat n`, it holds on every `p : Conat`.
-/
@[constructive_zf]
theorem dense_of_decidable (Q : Conat → Bool)
    (hω : Q omega = true) (hnat : ∀ n : ℕ, Q (ofNat n) = true) :
    ∀ p : Conat, Q p = true := by
  intro p
  cases hQp : Q p with
  | true => rfl
  | false =>
    exfalso
    have hall : ∀ n : ℕ, p n = true := by
      intro n
      induction n with
      | zero =>
        cases hp0 : p 0 with
        | true => rfl
        | false =>
          have hpz : p = ofNat 0 := by
            rw [ofNat_zero, eq_zero_iff]
            exact hp0
          have hcontra : Q p = true := by
            rw [hpz]
            exact hnat 0
          rw [hQp] at hcontra
          cases hcontra
      | succ k ih =>
        cases hps : p (k + 1) with
        | true => rfl
        | false =>
          have hp_ofNat : p = ofNat (k + 1) := by
            rw [eq_ofNat_iff]
            refine ⟨fun m hm ↦ p.antitone_le (Nat.lt_succ_iff.mp hm) ih, hps⟩
          have hcontra : Q p = true := by
            rw [hp_ofNat]
            exact hnat (k + 1)
          rw [hQp] at hcontra
          cases hcontra
    have hpω : p = omega := (eq_omega_iff p).mpr hall
    have hcontra : Q p = true := by
      rw [hpω]
      exact hω
    rw [hQp] at hcontra
    cases hcontra

end Density

section Selection

/-- Escardó's selection functional on `Conat`: given `Q : Conat → Bool`, `select Q` holds at `n`
iff `Q (ofNat k) = true` for all `k ≤ n`. -/
@[expose]
def select (Q : Conat → Bool) : Conat :=
  mk (fun n ↦ decide (∀ k ≤ n, Q (ofNat k) = true)) fun _ _ hmn hn ↦
    decide_eq_true fun k hk ↦ (of_decide_eq_true hn) k (Nat.le_trans hk (Nat.le_of_lt hmn))

/-- Definitional unfolding of `Conat.select`. -/
@[constructive_zf]
theorem select_def (Q : Conat → Bool) :
    select Q = mk (fun n ↦ decide (∀ k ≤ n, Q (ofNat k) = true)) (fun _ _ hmn hn ↦
      decide_eq_true fun k hk ↦ (of_decide_eq_true hn) k (Nat.le_trans hk (Nat.le_of_lt hmn))) :=
  rfl

/-- Pointwise evaluation of `Conat.select Q` at index `n`. -/
@[simp, grind =, constructive_zf]
theorem select_apply (Q : Conat → Bool) (n : ℕ) :
    select Q n = decide (∀ k ≤ n, Q (ofNat k) = true) :=
  rfl

/-- Characterization of `select Q n = true`. -/
@[constructive_zf]
theorem select_eq_true_iff (Q : Conat → Bool) (n : ℕ) :
    select Q n = true ↔ ∀ k ≤ n, Q (ofNat k) = true :=
  decide_eq_true_iff

/-- Base evaluation of `Conat.select Q` at index `0`. -/
@[constructive_zf]
theorem select_zero (Q : Conat → Bool) : select Q 0 = Q (ofNat 0) := by
  cases h0 : Q (ofNat 0) with
  | true =>
    rw [select_eq_true_iff]
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact h0
  | false =>
    cases hs0 : select Q 0 with
    | false => rfl
    | true =>
      have hcontra : Q (ofNat 0) = true := (select_eq_true_iff Q 0).mp hs0 0 (Nat.le_refl 0)
      rw [h0] at hcontra
      cases hcontra

/-- Step recurrence for `Conat.select Q` at index `n + 1`. -/
@[constructive_zf]
theorem select_succ (Q : Conat → Bool) (n : ℕ) :
    select Q (n + 1) = (select Q n && Q (ofNat (n + 1))) := by
  cases hsn : select Q n with
  | false =>
    simp only [Bool.false_and]
    cases hs1 : select Q (n + 1) with
    | false => rfl
    | true =>
      have htrue : select Q n = true :=
        (select_eq_true_iff Q n).mpr fun k hk ↦
          (select_eq_true_iff Q (n + 1)).mp hs1 k (Nat.le_succ_of_le hk)
      rw [hsn] at htrue
      cases htrue
  | true =>
    simp only [Bool.true_and]
    cases hq : Q (ofNat (n + 1)) with
    | true =>
      rw [select_eq_true_iff]
      intro k hk
      cases Nat.eq_or_lt_of_le hk with
      | inl heq =>
        subst heq
        exact hq
      | inr hlt =>
        exact (select_eq_true_iff Q n).mp hsn k (Nat.lt_succ_iff.mp hlt)
    | false =>
      cases hs1 : select Q (n + 1) with
      | false => rfl
      | true =>
        have hcontra : Q (ofNat (n + 1)) = true :=
          (select_eq_true_iff Q (n + 1)).mp hs1 (n + 1) (Nat.le_refl _)
        rw [hq] at hcontra
        cases hcontra

/-- When `Q` holds on all finite conatural numbers, `select Q` equals `omega`. -/
@[constructive_zf]
theorem select_eq_omega_of_forall (Q : Conat → Bool) (h : ∀ n : ℕ, Q (ofNat n) = true) :
    select Q = omega := by
  ext n
  rw [omega_apply, select_eq_true_iff]
  intro k _
  exact h k

/-- When `n` is the least index where `Q (ofNat n) = false`, `select Q` equals `ofNat n`. -/
@[constructive_zf]
theorem select_eq_ofNat_of_first_false (Q : Conat → Bool) {n : ℕ}
    (hfalse : Q (ofNat n) = false) (hprev : ∀ k < n, Q (ofNat k) = true) :
    select Q = ofNat n := by
  ext m
  cases Nat.lt_or_ge m n with
  | inl hlt =>
    rw [ofNat_apply_of_lt hlt, select_eq_true_iff]
    intro k hk
    exact hprev k (Nat.lt_of_le_of_lt hk hlt)
  | inr hle =>
    rw [ofNat_apply_of_le hle]
    cases hsm : select Q m with
    | false => rfl
    | true =>
      have hcontra : Q (ofNat n) = true := (select_eq_true_iff Q m).mp hsm n hle
      rw [hfalse] at hcontra
      cases hcontra

/-- Constructive bounded search up to `n`: either there exists a least `m ≤ n` with
`Q (ofNat m) = false`, or `Q (ofNat k) = true` for all `k ≤ n`. -/
@[constructive_zf]
private theorem exists_first_false_or_forall_le (Q : Conat → Bool) (n : ℕ) :
    (∃ m ≤ n, Q (ofNat m) = false ∧ ∀ k < m, Q (ofNat k) = true) ∨
      (∀ k ≤ n, Q (ofNat k) = true) := by
  induction n with
  | zero =>
    cases h0 : Q (ofNat 0) with
    | false =>
      left
      exact ⟨0, Nat.le_refl 0, h0, fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩
    | true =>
      right
      intro k hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact h0
  | succ n ih =>
    cases ih with
    | inl hex =>
      left
      rcases hex with ⟨m, hm, hmf, hprev⟩
      exact ⟨m, Nat.le_succ_of_le hm, hmf, hprev⟩
    | inr hle =>
      cases hs : Q (ofNat (n + 1)) with
      | false =>
        left
        exact ⟨n + 1, Nat.le_refl _, hs, fun k hk ↦ hle k (Nat.lt_succ_iff.mp hk)⟩
      | true =>
        right
        intro k hk
        cases Nat.eq_or_lt_of_le hk with
        | inl heq =>
          subst heq
          exact hs
        | inr hlt =>
          exact hle k (Nat.lt_succ_iff.mp hlt)

/-- Selection property: if `Q (select Q) = true`, then `Q p = true` for every `p : Conat`. -/
@[constructive_zf]
theorem select_spec (Q : Conat → Bool) (h : Q (select Q) = true) :
    ∀ p : Conat, Q p = true := by
  have hnat : ∀ n : ℕ, Q (ofNat n) = true := by
    intro n
    cases exists_first_false_or_forall_le Q n with
    | inr hall => exact hall n (Nat.le_refl n)
    | inl hex =>
      rcases hex with ⟨m, _, hmf, hprev⟩
      have hsel : select Q = ofNat m := select_eq_ofNat_of_first_false Q hmf hprev
      have hcontra : Q (ofNat m) = true := by
        rw [← hsel]
        exact h
      rw [hmf] at hcontra
      cases hcontra
  have hω : Q omega = true := by
    rw [← select_eq_omega_of_forall Q hnat]
    exact h
  exact dense_of_decidable Q hω hnat

/-- Universal quantification over `Conat` for a `Bool`-valued predicate reduces to evaluating
at `select Q`. -/
@[constructive_zf]
theorem forall_eq_true_iff_select (Q : Conat → Bool) :
    (∀ p : Conat, Q p = true) ↔ Q (select Q) = true :=
  ⟨fun h ↦ h (select Q), select_spec Q⟩

/-- Existential falsification over `Conat` for a `Bool`-valued predicate reduces to evaluating
at `select Q`. -/
@[constructive_zf]
theorem exists_eq_false_iff_select (Q : Conat → Bool) :
    (∃ p : Conat, Q p = false) ↔ Q (select Q) = false := by
  constructor
  · rintro ⟨p, hp⟩
    cases hs : Q (select Q) with
    | false => rfl
    | true =>
      have hcontra : Q p = true := select_spec Q hs p
      rw [hp] at hcontra
      cases hcontra
  · intro h
    exact ⟨select Q, h⟩

/-- Constructive omniscience of `Conat`: for every decidable predicate `Q : Conat → Bool`,
either there exists `p : Conat` with `Q p = false` or `Q p = true` for all `p : Conat`. -/
@[constructive_zf]
theorem isOmniscient (Q : Conat → Bool) :
    (∃ p : Conat, Q p = false) ∨ (∀ p : Conat, Q p = true) := by
  cases h : Q (select Q) with
  | false => exact Or.inl ⟨select Q, h⟩
  | true => exact Or.inr (select_spec Q h)

end Selection

section Witnesses

/-- Concrete inequality witness on finite conatural numbers. -/
@[constructive_zf]
theorem ofNat_two_ne_three : ofNat 2 ≠ ofNat 3 :=
  fun h ↦ by
    have heq : (2 : ℕ) = 3 := ofNat_injective h
    cases heq

/-- Counterexample witness: for the predicate `Q p := !(p 0 && !p 1)`, which fails solely at
`ofNat 1`, `select Q` constructively locates `ofNat 1` and witnesses `Q (select Q) = false`. -/
@[constructive_zf]
private theorem select_counterexample_witness :
    let Q : Conat → Bool := fun p ↦ !(p 0 && !p 1)
    Q (ofNat 0) = true ∧ Q (ofNat 1) = false ∧ select Q = ofNat 1 ∧
      Q (select Q) = false ∧ ∃ p : Conat, Q p = false := by
  intro Q
  have h0 : Q (ofNat 0) = true := rfl
  have h1 : Q (ofNat 1) = false := rfl
  have hsel : select Q = ofNat 1 := by
    refine select_eq_ofNat_of_first_false Q h1 fun k hk ↦ ?_
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact h0
  have hqsel : Q (select Q) = false := by
    rw [hsel]
    exact h1
  exact ⟨h0, h1, hsel, hqsel, ⟨select Q, hqsel⟩⟩

/-- Positive benchmark witness: the non-constant predicate `Q p := !(p 2) || p 1` holds on every
`p : Conat` by antitonicity, so `select Q = omega` and `Q (select Q) = true`. -/
@[constructive_zf]
private theorem select_antitone_witness :
    let Q : Conat → Bool := fun p ↦ !(p 2) || p 1
    (∀ p : Conat, Q p = true) ∧ select Q = omega ∧ Q (select Q) = true := by
  intro Q
  have hall : ∀ p : Conat, Q p = true := by
    intro p
    change !(p 2) || p 1 = true
    cases hp2 : p 2 with
    | false => simp
    | true =>
      have hp1 : p 1 = true := p.antitone' (by decide : 1 < 2) hp2
      simp [hp1]
  have hsel : select Q = omega := select_eq_omega_of_forall Q (fun n ↦ hall (ofNat n))
  exact ⟨hall, hsel, hall (select Q)⟩

end Witnesses

end Conat

end PaperLib
