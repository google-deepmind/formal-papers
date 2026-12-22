module

public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Squarefree

/-!
# Constrained Digit Walks, Rooted Walk Trees, and Dead Ends

This module develops the combinatorics and elementary arithmetic of base-$b$ digit-appending walks
constrained to a predicate $P: \mathbb{N} \to \mathrm{Prop}$, rooted digit-walk trees of valid
digit words, Kőnig's infinity lemma for finitely branching digit-walk trees, dead ends, and the
specialization to square-free integers culminating in the canonical `Prop` statement of the
Miller–Peng–Popescu–Şiktar–Wattanawanichkul Infinite Square-Free Digit Walk Conjecture.

Every declaration in this module is proved in Lean under standard Lean axioms.

## Main declarations

- `PaperLib.Nat.digitAppend`, `PaperLib.Nat.digitAppend_def`,
  `PaperLib.Nat.digitAppend_zero_right`, `PaperLib.Nat.digitAppend_zero`,
  `PaperLib.Nat.zero_digitAppend`, `PaperLib.Nat.one_digitAppend`,
  `PaperLib.Nat.digitAppend_div`, `PaperLib.Nat.digitAppend_mod`,
  `PaperLib.Nat.digitAppend_inj_iff`, `PaperLib.Nat.digitAppend_inj`,
  `PaperLib.Nat.digitAppend_mono`, `PaperLib.Nat.digitAppend_strictMono_digit`,
  `PaperLib.Nat.digitAppend_strictMono_right`,
  `PaperLib.Nat.digitAppend_lt_digitAppend_of_lt`, `PaperLib.Nat.digitAppend_pos`,
  `PaperLib.Nat.digitAppend_pos_iff`, `PaperLib.Nat.scanl_digitAppend_inj_of_lt`:
  base-$b$ right-append digit map $T_{b,d}(n) = bn + d$, Euclidean quotient/remainder inversion,
  monotonicity, positivity, and trajectory injectivity.
- `PaperLib.Nat.IsDigitWalkStep`, `PaperLib.Nat.HasFiniteDigitWalk`,
  `PaperLib.Nat.IsInfiniteDigitWalk`, `PaperLib.Nat.HasInfiniteDigitWalk`,
  `PaperLib.Nat.digitWalkTree`:
  single-step transitions, finite $P$-walks of length $k$, infinite $P$-walks, and rooted trees of
  valid base-$b$ digit words.
- `PaperLib.Nat.hasInfiniteDigitWalk_iff_forall_hasFiniteDigitWalk`,
  `PaperLib.Nat.infinite_digitWalkTree_iff_hasInfiniteDigitWalk`,
  `PaperLib.Nat.infinite_digitWalkTree_iff_forall_hasFiniteDigitWalk`:
  Kőnig's infinity lemma equivalences relating infinite walks, arbitrarily long finite walks, and
  infinite rooted walk trees.
- `PaperLib.Nat.IsDigitWalkDeadEnd`,
  `PaperLib.Nat.isDigitWalkDeadEnd_iff_not_hasFiniteDigitWalk_one`,
  `PaperLib.Nat.isDigitWalkDeadEnd_iff_digitWalkTree_eq_singleton`,
  `PaperLib.Nat.not_isDigitWalkDeadEnd_of_isInfiniteDigitWalk`:
  dead ends in $P$-constrained digit walks, characterization via absence of length-$1$ walks and
  singleton walk trees, and disjointness from infinite walks.
- `PaperLib.Nat.IsSquarefreeDeadEnd`, `PaperLib.Nat.IsSquarefreeDeadEnd.pos`,
  `PaperLib.Nat.IsSquarefreeDeadEnd.one_le`, `PaperLib.Nat.isSquarefreeDeadEnd_two_twentyTwo`,
  `PaperLib.Nat.not_isSquarefreeDeadEnd_two_of_lt_twentyTwo`,
  `PaperLib.Nat.not_isSquarefreeDeadEnd_two_one`,
  `PaperLib.Nat.hasFiniteDigitWalk_squarefree_ten_two_five`:
  square-free dead ends, strict positivity, minimal base-$2$ dead end $22$, non-dead-end $1$, and
  finite base-$10$ walk $5 \to 51 \to 519$.
- `PaperLib.Nat.SquarefreeDigitWalkConjecture`,
  `PaperLib.Nat.squarefreeDigitWalkConjecture_iff_exists_hasInfiniteDigitWalk`,
  `PaperLib.Nat.not_squarefreeDigitWalkConjecture_zero`,
  `PaperLib.Nat.squarefreeDigitWalkConjecture_one`,
  `PaperLib.Nat.SquarefreeDigitWalkConjecture.exists_infinite_non_deadEnd_seq`:
  canonical open conjecture predicate for infinite square-free digit walks in base $b$, degenerate
  base evaluations ($b = 0$ and $b = 1$), and conditional non-dead-end trajectory consequences.

## Source correspondence

Corresponds to Section:
-
:
  `PaperLib.Nat.digitAppend` and its Euclidean inversion, monotonicity, positivity, and injectivity
  API.
-
:
  `PaperLib.Nat.IsDigitWalkStep`, `PaperLib.Nat.HasFiniteDigitWalk`,
  `PaperLib.Nat.IsInfiniteDigitWalk`, `PaperLib.Nat.HasInfiniteDigitWalk`,
  `PaperLib.Nat.digitWalkTree`, and Kőnig's infinity lemma equivalences.
-:
  `PaperLib.Nat.IsDigitWalkDeadEnd` and its finite-walk, walk-tree, and infinite-walk
  characterizations.
-

:
  `PaperLib.Nat.IsSquarefreeDeadEnd`, concrete base-$2$ and base-$10$ benchmarks, and
  `PaperLib.Nat.SquarefreeDigitWalkConjecture`.

## References

* Evan Chen, Chris Cummins, Ben Eltschig, Dejan Grubisic, Leopold Haller, et al., *Dead ends in
  square-free digit walks*, arXiv:2602.05095 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-! ### 1. Right-Append Digit Maps and Euclidean Inversion -/

/-- The base-`b` right-append digit map sending `n` to `b * n + d`. -/
@[expose]
def digitAppend (b d n : ℕ) : ℕ :=
  b * n + d

/-- Definitional unfolding of `PaperLib.Nat.digitAppend`. -/
lemma digitAppend_def (b d n : ℕ) : digitAppend b d n = b * n + d :=
  rfl

@[simp, grind =]
theorem digitAppend_zero_right (b d : ℕ) : digitAppend b d 0 = d := by
  simp [digitAppend_def]

@[simp, grind =]
theorem digitAppend_zero (b n : ℕ) : digitAppend b 0 n = b * n := by
  simp [digitAppend_def]

@[simp, grind =]
theorem zero_digitAppend (d n : ℕ) : digitAppend 0 d n = d := by
  simp [digitAppend_def]

@[simp, grind =]
theorem one_digitAppend (d n : ℕ) : digitAppend 1 d n = n + d := by
  simp [digitAppend_def]

/-- Euclidean quotient recovery for `PaperLib.Nat.digitAppend`: when `d < b`, dividing `b * n + d`
by `b` recovers `n`. -/
@[simp, grind =]
theorem digitAppend_div {b d n : ℕ} (hd : d < b) : digitAppend b d n / b = n := by
  have hb : 0 < b := Nat.zero_lt_of_lt hd
  rw [digitAppend_def, Nat.mul_add_div hb, Nat.div_eq_of_lt hd, Nat.add_zero]

/-- Euclidean remainder recovery for `PaperLib.Nat.digitAppend`: when `d < b`, reducing `b * n + d`
modulo `b` recovers `d`. -/
@[simp, grind =]
theorem digitAppend_mod {b d n : ℕ} (hd : d < b) : digitAppend b d n % b = d := by
  rw [digitAppend_def, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

@[simp, grind =]
theorem digitAppend_digit_inj {b d₁ d₂ n : ℕ} :
    digitAppend b d₁ n = digitAppend b d₂ n ↔ d₁ = d₂ := by
  simp [digitAppend_def]

/-- Injectivity of `PaperLib.Nat.digitAppend b d` in the integer argument `n` when `0 < b`. -/
theorem digitAppend_right_inj {b : ℕ} (hb : 0 < b) {d n₁ n₂ : ℕ} :
    digitAppend b d n₁ = digitAppend b d n₂ ↔ n₁ = n₂ := by
  simp [digitAppend_def, hb.ne']

/-- Joint injectivity characterization of `PaperLib.Nat.digitAppend b` on pairs `(n, d)` with
`d < b`. -/
theorem digitAppend_inj_iff {b d₁ d₂ n₁ n₂ : ℕ} (hd₁ : d₁ < b) (hd₂ : d₂ < b) :
    digitAppend b d₁ n₁ = digitAppend b d₂ n₂ ↔ n₁ = n₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    have hn : n₁ = n₂ := by
      have hdiv := congrArg (· / b) h
      rwa [digitAppend_div hd₁, digitAppend_div hd₂] at hdiv
    have hd : d₁ = d₂ := by
      have hmod := congrArg (· % b) h
      rwa [digitAppend_mod hd₁, digitAppend_mod hd₂] at hmod
    exact ⟨hn, hd⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Joint injectivity of `PaperLib.Nat.digitAppend b` on pairs `(n, d)` with `d₁ < b` and
`d₂ < b`. -/
theorem digitAppend_inj {b d₁ d₂ n₁ n₂ : ℕ} (hd₁ : d₁ < b) (hd₂ : d₂ < b)
    (h : digitAppend b d₁ n₁ = digitAppend b d₂ n₂) : n₁ = n₂ ∧ d₁ = d₂ :=
  (digitAppend_inj_iff hd₁ hd₂).mp h

/-- Monotonicity of `PaperLib.Nat.digitAppend` in all three arguments `(b, d, n)`. -/
theorem digitAppend_mono {b₁ b₂ d₁ d₂ n₁ n₂ : ℕ} (hb : b₁ ≤ b₂) (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    digitAppend b₁ d₁ n₁ ≤ digitAppend b₂ d₂ n₂ := by
  rw [digitAppend_def, digitAppend_def]
  exact Nat.add_le_add (Nat.mul_le_mul hb hn) hd

/-- Strict monotonicity of `d ↦ PaperLib.Nat.digitAppend b d n` for fixed `b` and `n`. -/
theorem digitAppend_strictMono_digit (b n : ℕ) : StrictMono (fun d ↦ digitAppend b d n) :=
  fun _ _ h ↦ Nat.add_lt_add_left h (b * n)

/-- Strict monotonicity of `PaperLib.Nat.digitAppend b d` when `0 < b`. -/
theorem digitAppend_strictMono_right {b : ℕ} (hb : 0 < b) (d : ℕ) :
    StrictMono (digitAppend b d) :=
  fun _ _ h ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hb) d

/-- Cross-digit strict separation: if `d₁ < b` and `n₁ < n₂`, then `digitAppend b d₁ n₁` is
strictly smaller than `digitAppend b d₂ n₂` for every `d₂ : ℕ`. -/
theorem digitAppend_lt_digitAppend_of_lt {b d₁ d₂ n₁ n₂ : ℕ} (hd₁ : d₁ < b) (hn : n₁ < n₂) :
    digitAppend b d₁ n₁ < digitAppend b d₂ n₂ := by
  rw [digitAppend_def, digitAppend_def]
  calc
    b * n₁ + d₁ < b * n₁ + b := Nat.add_lt_add_left hd₁ (b * n₁)
    _ = b * (n₁ + 1) := (Nat.mul_succ b n₁).symm
    _ ≤ b * n₂ := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hn)
    _ ≤ b * n₂ + d₂ := Nat.le_add_right (b * n₂) d₂

/-- Exact positivity criterion for `PaperLib.Nat.digitAppend b d n`. -/
@[simp, grind =]
theorem digitAppend_pos_iff {b d n : ℕ} :
    0 < digitAppend b d n ↔ (0 < b ∧ 0 < n) ∨ 0 < d := by
  rw [digitAppend_def, Nat.add_pos_iff_pos_or_pos]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · simp [Nat.mul_pos_iff_of_pos_left hb, hb]

/-- Positivity of `PaperLib.Nat.digitAppend b d n` when `0 < b` and `0 < n`. -/
theorem digitAppend_pos {b : ℕ} (hb : 0 < b) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < digitAppend b d n :=
  digitAppend_pos_iff.mpr (Or.inl ⟨hb, hn⟩)

/-- Positivity of `PaperLib.Nat.digitAppend b d n` when `0 < d`. -/
theorem digitAppend_pos_of_digit_pos (b : ℕ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    0 < digitAppend b d n :=
  digitAppend_pos_iff.mpr (Or.inr hd)

/-- Non-strict growth `n ≤ digitAppend b d n` in any positive base `0 < b`. -/
theorem le_digitAppend_of_pos {b : ℕ} (hb : 0 < b) (d n : ℕ) : n ≤ digitAppend b d n := by
  rw [digitAppend_def]
  exact le_trans (Nat.le_mul_of_pos_left n hb) (Nat.le_add_right (b * n) d)

/-- Strict growth `n < digitAppend b d n` whenever `2 ≤ b` and `0 < n`. -/
theorem lt_digitAppend_of_two_le {b : ℕ} (hb : 2 ≤ b) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    n < digitAppend b d n := by
  rw [digitAppend_def]
  have hmul : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb
  omega

/-- Injectivity of cumulative prefix trajectories `List.scanl (fun m d ↦ digitAppend b d m) n₀` on
valid base-`b` digit words. -/
theorem scanl_digitAppend_inj_of_lt {b n₀ : ℕ} {ds₁ ds₂ : List ℕ}
    (h₁ : ∀ d ∈ ds₁, d < b) (h₂ : ∀ d ∈ ds₂, d < b)
    (h : List.scanl (fun m d ↦ digitAppend b d m) n₀ ds₁ =
      List.scanl (fun m d ↦ digitAppend b d m) n₀ ds₂) :
    ds₁ = ds₂ := by
  induction ds₁ generalizing ds₂ n₀ with
  | nil =>
    cases ds₂ with
    | nil => rfl
    | cons d₂ tl₂ => simp at h
  | cons d₁ tl₁ ih =>
    cases ds₂ with
    | nil => simp at h
    | cons d₂ tl₂ =>
      simp only [List.scanl_cons, List.cons.injEq, true_and] at h
      have hhead : digitAppend b d₁ n₀ = digitAppend b d₂ n₀ := by
        cases tl₁ <;> cases tl₂ <;> simp_all
      have hd : d₁ = d₂ :=
        (digitAppend_inj (h₁ d₁ List.mem_cons_self) (h₂ d₂ List.mem_cons_self) hhead).2
      subst hd
      exact congrArg (d₁ :: ·)
        (ih (fun d hd ↦ h₁ d (List.mem_cons_of_mem d₁ hd))
          (fun d hd ↦ h₂ d (List.mem_cons_of_mem d₁ hd)) h)

/-! ### 2. Constrained Digit-Walk Steps, Finite Walks, and Infinite Walks -/

/-- A single `P`-constrained base-`b` digit-walk step from `m` to `n`: both `m` and `n` satisfy `P`
and `n` is obtained from `m` by appending a base-`b` digit `d < b`. -/
@[expose]
def IsDigitWalkStep (P : ℕ → Prop) (b m n : ℕ) : Prop :=
  P m ∧ P n ∧ ∃ d < b, digitAppend b d m = n

/-- Definitional unfolding of `PaperLib.Nat.IsDigitWalkStep`. -/
lemma isDigitWalkStep_def (P : ℕ → Prop) (b m n : ℕ) :
    IsDigitWalkStep P b m n = (P m ∧ P n ∧ ∃ d < b, digitAppend b d m = n) :=
  rfl

@[grind =]
theorem isDigitWalkStep_iff {P : ℕ → Prop} {b m n : ℕ} :
    IsDigitWalkStep P b m n ↔ P m ∧ P n ∧ ∃ d < b, digitAppend b d m = n :=
  Iff.rfl

/-- Source validity from `PaperLib.Nat.IsDigitWalkStep`. -/
theorem IsDigitWalkStep.left {P : ℕ → Prop} {b m n : ℕ} (h : IsDigitWalkStep P b m n) : P m :=
  h.1

/-- Target validity from `PaperLib.Nat.IsDigitWalkStep`. -/
theorem IsDigitWalkStep.right {P : ℕ → Prop} {b m n : ℕ} (h : IsDigitWalkStep P b m n) : P n :=
  h.2.1

/-- Base positivity from `PaperLib.Nat.IsDigitWalkStep`. -/
theorem IsDigitWalkStep.pos_base {P : ℕ → Prop} {b m n : ℕ} (h : IsDigitWalkStep P b m n) :
    0 < b := by
  obtain ⟨-, -, d, hd, -⟩ := h
  exact Nat.zero_lt_of_lt hd

/-- Covariance of `PaperLib.Nat.IsDigitWalkStep` in the constraining predicate `P`. -/
theorem IsDigitWalkStep.mono {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) {b m n : ℕ}
    (h : IsDigitWalkStep P b m n) : IsDigitWalkStep Q b m n :=
  ⟨hPQ m h.1, hPQ n h.2.1, h.2.2⟩

/-- Existence of a finite `P`-constrained base-`b` digit walk of length `k` (consisting of `k + 1`
visited integers and `k` digit-append transitions) starting at `n₀`. -/
@[expose]
def HasFiniteDigitWalk (P : ℕ → Prop) (b k n₀ : ℕ) : Prop :=
  ∃ w : Fin (k + 1) → ℕ,
    w 0 = n₀ ∧ (∀ i, P (w i)) ∧ ∀ i : Fin k, ∃ d < b, digitAppend b d (w i.castSucc) = w i.succ

/-- Definitional unfolding of `PaperLib.Nat.HasFiniteDigitWalk`. -/
lemma hasFiniteDigitWalk_def (P : ℕ → Prop) (b k n₀ : ℕ) :
    HasFiniteDigitWalk P b k n₀ =
      (∃ w : Fin (k + 1) → ℕ,
        w 0 = n₀ ∧ (∀ i, P (w i)) ∧
          ∀ i : Fin k, ∃ d < b, digitAppend b d (w i.castSucc) = w i.succ) :=
  rfl

/-- A length-`0` `P`-constrained base-`b` digit walk from `n₀` exists if and only if `P n₀`
holds. -/
@[simp, grind =]
theorem hasFiniteDigitWalk_zero_iff {P : ℕ → Prop} {b n₀ : ℕ} :
    HasFiniteDigitWalk P b 0 n₀ ↔ P n₀ := by
  rw [hasFiniteDigitWalk_def]
  constructor
  · rintro ⟨w, rfl, hw, -⟩
    exact hw 0
  · intro hn₀
    exact ⟨fun _ ↦ n₀, rfl, fun _ ↦ hn₀, fun i ↦ Fin.elim0 i⟩

/-- One-step recursive unfolding of `PaperLib.Nat.HasFiniteDigitWalk` at length `k + 1`: a walk of
length `k + 1` from `n₀` exists if and only if `P n₀` holds and some one-digit extension
`digitAppend b d n₀` (`d < b`) admits a walk of length `k`. -/
theorem hasFiniteDigitWalk_succ_iff {P : ℕ → Prop} {b k n₀ : ℕ} :
    HasFiniteDigitWalk P b (k + 1) n₀ ↔
      P n₀ ∧ ∃ d < b, HasFiniteDigitWalk P b k (digitAppend b d n₀) := by
  rw [hasFiniteDigitWalk_def]
  constructor
  · rintro ⟨w, rfl, hP, hstep⟩
    obtain ⟨d, hd, hd_eq⟩ := hstep 0
    refine ⟨hP 0, d, hd, ?_⟩
    rw [hasFiniteDigitWalk_def]
    refine ⟨fun j ↦ w j.succ, hd_eq.symm, fun j ↦ hP j.succ, fun j ↦ ?_⟩
    simpa only [Fin.castSucc_succ] using hstep j.succ
  · rintro ⟨hn₀, d, hd, hw⟩
    rw [hasFiniteDigitWalk_def] at hw
    obtain ⟨u, hu0, huP, hustep⟩ := hw
    refine ⟨Fin.cons n₀ u, rfl, Fin.forall_fin_succ.mpr ⟨hn₀, huP⟩, ?_⟩
    refine Fin.forall_fin_succ.mpr ⟨⟨d, hd, ?_⟩, fun j ↦ ?_⟩
    · simp [hu0]
    · simpa only [Fin.cons_succ, Fin.castSucc_succ] using hustep j

/-- Characterization of length-`1` constrained digit walks from `n₀`. -/
theorem hasFiniteDigitWalk_one_iff {P : ℕ → Prop} {b n₀ : ℕ} :
    HasFiniteDigitWalk P b 1 n₀ ↔ P n₀ ∧ ∃ d < b, P (digitAppend b d n₀) := by
  simp [hasFiniteDigitWalk_succ_iff]

/-- Downward monotonicity of `PaperLib.Nat.HasFiniteDigitWalk` in the walk length: truncating a
walk of length `k₂` to its initial `k₁ + 1` states yields a walk of length `k₁` whenever
`k₁ ≤ k₂`. -/
theorem HasFiniteDigitWalk.mono_length {P : ℕ → Prop} {b k₁ k₂ n₀ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasFiniteDigitWalk P b k₂ n₀) : HasFiniteDigitWalk P b k₁ n₀ := by
  rw [hasFiniteDigitWalk_def] at h ⊢
  obtain ⟨w, hw0, hwP, hwstep⟩ := h
  have hk1 : k₁ + 1 ≤ k₂ + 1 := Nat.add_le_add_right hk 1
  refine ⟨fun i ↦ w (i.castLE hk1), hw0, fun i ↦ hwP (i.castLE hk1), fun i ↦ ?_⟩
  simpa using hwstep (i.castLE hk)

/-- Any finite `P`-walk starting at `n₀` requires `P n₀`. -/
theorem HasFiniteDigitWalk.root {P : ℕ → Prop} {b k n₀ : ℕ} (h : HasFiniteDigitWalk P b k n₀) :
    P n₀ :=
  hasFiniteDigitWalk_zero_iff.mp (h.mono_length (Nat.zero_le k))

/-- Covariance of `PaperLib.Nat.HasFiniteDigitWalk` in the predicate `P`. -/
theorem HasFiniteDigitWalk.mono_pred {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) {b k n₀ : ℕ}
    (h : HasFiniteDigitWalk P b k n₀) : HasFiniteDigitWalk Q b k n₀ := by
  rw [hasFiniteDigitWalk_def] at h ⊢
  obtain ⟨w, hw0, hwP, hwstep⟩ := h
  exact ⟨w, hw0, fun i ↦ hPQ (w i) (hwP i), hwstep⟩

/-- In base `0`, no finite digit walk of positive length `k + 1` exists. -/
theorem not_hasFiniteDigitWalk_zero_base_succ {P : ℕ → Prop} {k n₀ : ℕ} :
    ¬ HasFiniteDigitWalk P 0 (k + 1) n₀ := by
  rw [hasFiniteDigitWalk_succ_iff]
  rintro ⟨-, d, hd, -⟩
  exact Nat.not_lt_zero d hd

/-- An infinite sequence `N : ℕ → ℕ` is an infinite `P`-constrained base-`b` digit walk if every
visited integer `N k` satisfies `P` and each `N (k + 1)` is obtained from `N k` by appending some
base-`b` digit `d < b`. -/
@[expose]
def IsInfiniteDigitWalk (P : ℕ → Prop) (b : ℕ) (N : ℕ → ℕ) : Prop :=
  (∀ k, P (N k)) ∧ ∀ k, ∃ d < b, digitAppend b d (N k) = N (k + 1)

/-- Definitional unfolding of `PaperLib.Nat.IsInfiniteDigitWalk`. -/
lemma isInfiniteDigitWalk_def (P : ℕ → Prop) (b : ℕ) (N : ℕ → ℕ) :
    IsInfiniteDigitWalk P b N =
      ((∀ k, P (N k)) ∧ ∀ k, ∃ d < b, digitAppend b d (N k) = N (k + 1)) :=
  rfl

@[grind =]
theorem isInfiniteDigitWalk_iff {P : ℕ → Prop} {b : ℕ} {N : ℕ → ℕ} :
    IsInfiniteDigitWalk P b N ↔
      (∀ k, P (N k)) ∧ ∀ k, ∃ d < b, digitAppend b d (N k) = N (k + 1) :=
  Iff.rfl

/-- Characterization of `PaperLib.Nat.IsInfiniteDigitWalk` as a sequence of
`PaperLib.Nat.IsDigitWalkStep` transitions. -/
theorem isInfiniteDigitWalk_iff_forall_step {P : ℕ → Prop} {b : ℕ} {N : ℕ → ℕ} :
    IsInfiniteDigitWalk P b N ↔ ∀ k, IsDigitWalkStep P b (N k) (N (k + 1)) := by
  rw [isInfiniteDigitWalk_iff]
  constructor
  · rintro ⟨hP, hstep⟩ k
    exact ⟨hP k, hP (k + 1), hstep k⟩
  · intro h
    refine ⟨fun k ↦ (h k).1, fun k ↦ (h k).2.2⟩

/-- Shifting an infinite `P`-walk by `m` steps yields an infinite `P`-walk. -/
theorem IsInfiniteDigitWalk.shift {P : ℕ → Prop} {b : ℕ} {N : ℕ → ℕ}
    (h : IsInfiniteDigitWalk P b N) (m : ℕ) :
    IsInfiniteDigitWalk P b (fun k ↦ N (k + m)) := by
  refine ⟨fun k ↦ h.1 (k + m), fun k ↦ ?_⟩
  simpa only [Nat.add_right_comm k m 1] using h.2 (k + m)

/-- Covariance of `PaperLib.Nat.IsInfiniteDigitWalk` in the predicate `P`. -/
theorem IsInfiniteDigitWalk.mono_pred {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) {b : ℕ}
    {N : ℕ → ℕ} (h : IsInfiniteDigitWalk P b N) : IsInfiniteDigitWalk Q b N :=
  ⟨fun k ↦ hPQ (N k) (h.1 k), h.2⟩

/-- Every infinite digit walk in base `b ≥ 2` starting from a positive integer `0 < N 0` is
strictly increasing. -/
theorem IsInfiniteDigitWalk.strictMono {P : ℕ → Prop} {b : ℕ} {N : ℕ → ℕ} (hb : 2 ≤ b)
    (hN₀ : 0 < N 0) (h : IsInfiniteDigitWalk P b N) : StrictMono N := by
  have hpos : ∀ k, 0 < N k := by
    intro k
    induction k with
    | zero => exact hN₀
    | succ k ih =>
      obtain ⟨d, -, hd_eq⟩ := h.2 k
      rw [← hd_eq]
      exact digitAppend_pos (by omega) d ih
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  obtain ⟨d, -, hd_eq⟩ := h.2 k
  rw [← hd_eq]
  exact lt_digitAppend_of_two_le hb d (hpos k)

/-- Existence of an infinite `P`-constrained base-`b` digit walk starting at `n₀`. -/
@[expose]
def HasInfiniteDigitWalk (P : ℕ → Prop) (b n₀ : ℕ) : Prop :=
  ∃ N : ℕ → ℕ, N 0 = n₀ ∧ IsInfiniteDigitWalk P b N

/-- Definitional unfolding of `PaperLib.Nat.HasInfiniteDigitWalk`. -/
lemma hasInfiniteDigitWalk_def (P : ℕ → Prop) (b n₀ : ℕ) :
    HasInfiniteDigitWalk P b n₀ = (∃ N : ℕ → ℕ, N 0 = n₀ ∧ IsInfiniteDigitWalk P b N) :=
  rfl

@[grind =]
theorem hasInfiniteDigitWalk_iff {P : ℕ → Prop} {b n₀ : ℕ} :
    HasInfiniteDigitWalk P b n₀ ↔ ∃ N : ℕ → ℕ, N 0 = n₀ ∧ IsInfiniteDigitWalk P b N :=
  Iff.rfl

/-- One-step fixed-point characterization of `PaperLib.Nat.HasInfiniteDigitWalk`. -/
theorem hasInfiniteDigitWalk_iff_step {P : ℕ → Prop} {b n₀ : ℕ} :
    HasInfiniteDigitWalk P b n₀ ↔
      P n₀ ∧ ∃ d < b, HasInfiniteDigitWalk P b (digitAppend b d n₀) := by
  constructor
  · rintro ⟨N, rfl, hN⟩
    obtain ⟨d, hd, hd_eq⟩ := hN.2 0
    exact ⟨hN.1 0, d, hd, fun k ↦ N (k + 1), hd_eq.symm, hN.shift 1⟩
  · rintro ⟨hn₀, d, hd, M, hM0, hM⟩
    refine ⟨fun k ↦ Nat.casesOn k n₀ M, rfl, ?_, ?_⟩
    · intro k
      cases k with
      | zero => exact hn₀
      | succ k => exact hM.1 k
    · intro k
      cases k with
      | zero => exact ⟨d, hd, hM0.symm⟩
      | succ k => exact hM.2 k

/-- Every root admitting an infinite `P`-walk in base `b` admits finite `P`-walks of every length
`k`. -/
theorem HasInfiniteDigitWalk.hasFiniteDigitWalk {P : ℕ → Prop} {b n₀ : ℕ}
    (h : HasInfiniteDigitWalk P b n₀) (k : ℕ) : HasFiniteDigitWalk P b k n₀ := by
  obtain ⟨N, rfl, hP, hstep⟩ := h
  rw [hasFiniteDigitWalk_def]
  exact ⟨fun i ↦ N i.val, rfl, fun i ↦ hP i.val, fun i ↦ hstep i.val⟩

/-- Covariance of `PaperLib.Nat.HasInfiniteDigitWalk` in the predicate `P`. -/
theorem HasInfiniteDigitWalk.mono_pred {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) {b n₀ : ℕ}
    (h : HasInfiniteDigitWalk P b n₀) : HasInfiniteDigitWalk Q b n₀ := by
  obtain ⟨N, rfl, hN⟩ := h
  exact ⟨N, rfl, hN.mono_pred hPQ⟩

/-- In base `0`, no integer `n₀` admits an infinite constrained digit walk. -/
theorem not_hasInfiniteDigitWalk_zero_base {P : ℕ → Prop} {n₀ : ℕ} :
    ¬ HasInfiniteDigitWalk P 0 n₀ := by
  rintro ⟨N, -, -, hstep⟩
  obtain ⟨d, hd, -⟩ := hstep 0
  exact Nat.not_lt_zero d hd

/-! ### 3. Rooted Digit-Walk Trees and Kőnig's Infinity Lemma -/

/-- The rooted `P`-constrained base-`b` digit-walk tree at `n₀`: the set of finite digit words
`ds : List ℕ` over `{0, ..., b - 1}` whose cumulative prefix trajectory
`List.scanl (fun m d ↦ digitAppend b d m) n₀ ds` (starting at `n₀`) lies entirely in `P`. -/
@[expose]
def digitWalkTree (P : ℕ → Prop) (b n₀ : ℕ) : Set (List ℕ) :=
  {ds : List ℕ |
    (∀ d ∈ ds, d < b) ∧ ∀ m ∈ List.scanl (fun m d ↦ digitAppend b d m) n₀ ds, P m}

/-- Definitional unfolding of `PaperLib.Nat.digitWalkTree`. -/
lemma digitWalkTree_def (P : ℕ → Prop) (b n₀ : ℕ) :
    digitWalkTree P b n₀ =
      {ds : List ℕ |
        (∀ d ∈ ds, d < b) ∧ ∀ m ∈ List.scanl (fun m d ↦ digitAppend b d m) n₀ ds, P m} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.digitWalkTree`. -/
@[grind =]
theorem mem_digitWalkTree_iff {P : ℕ → Prop} {b n₀ : ℕ} {ds : List ℕ} :
    ds ∈ digitWalkTree P b n₀ ↔
      (∀ d ∈ ds, d < b) ∧ ∀ m ∈ List.scanl (fun m d ↦ digitAppend b d m) n₀ ds, P m :=
  Iff.rfl

/-- The empty digit word belongs to `PaperLib.Nat.digitWalkTree P b n₀` if and only if `P n₀`
holds. -/
@[simp, grind =]
theorem nil_mem_digitWalkTree_iff {P : ℕ → Prop} {b n₀ : ℕ} :
    [] ∈ digitWalkTree P b n₀ ↔ P n₀ := by
  simp [digitWalkTree_def]

/-- Recursive subtree membership for `d :: ds` in `PaperLib.Nat.digitWalkTree P b n₀`. -/
@[grind =]
theorem cons_mem_digitWalkTree_iff {P : ℕ → Prop} {b n₀ d : ℕ} {ds : List ℕ} :
    d :: ds ∈ digitWalkTree P b n₀ ↔
      d < b ∧ P n₀ ∧ ds ∈ digitWalkTree P b (digitAppend b d n₀) := by
  simp only [digitWalkTree_def, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, List.scanl_cons]
  tauto

/-- Every word in `PaperLib.Nat.digitWalkTree P b n₀` witnesses `P n₀`. -/
theorem prop_of_mem_digitWalkTree {P : ℕ → Prop} {b n₀ : ℕ} {ds : List ℕ}
    (h : ds ∈ digitWalkTree P b n₀) : P n₀ := by
  cases ds with
  | nil => exact nil_mem_digitWalkTree_iff.mp h
  | cons d tl => exact (cons_mem_digitWalkTree_iff.mp h).2.1

/-- Nonemptiness characterization of `PaperLib.Nat.digitWalkTree P b n₀`. -/
theorem nonempty_digitWalkTree_iff {P : ℕ → Prop} {b n₀ : ℕ} :
    (digitWalkTree P b n₀).Nonempty ↔ P n₀ :=
  ⟨fun ⟨_, hds⟩ ↦ prop_of_mem_digitWalkTree hds, fun hn₀ ↦ ⟨[], nil_mem_digitWalkTree_iff.mpr hn₀⟩⟩

/-- Prefix closure of `PaperLib.Nat.digitWalkTree`: if `u ++ v` lies in the walk tree, so does
`u`. -/
theorem append_left_mem_digitWalkTree {P : ℕ → Prop} {b n₀ : ℕ} {u v : List ℕ}
    (h : u ++ v ∈ digitWalkTree P b n₀) : u ∈ digitWalkTree P b n₀ := by
  induction u generalizing n₀ with
  | nil => exact nil_mem_digitWalkTree_iff.mpr (prop_of_mem_digitWalkTree h)
  | cons d tl ih =>
    rw [List.cons_append, cons_mem_digitWalkTree_iff] at h
    exact cons_mem_digitWalkTree_iff.mpr ⟨h.1, h.2.1, ih h.2.2⟩

/-- Exact correspondence between words of length `k` in `PaperLib.Nat.digitWalkTree P b n₀` and
finite `P`-walks of length `k` from `n₀`. -/
theorem exists_mem_digitWalkTree_length_iff_hasFiniteDigitWalk {P : ℕ → Prop} {b k n₀ : ℕ} :
    (∃ ds ∈ digitWalkTree P b n₀, ds.length = k) ↔ HasFiniteDigitWalk P b k n₀ := by
  induction k generalizing n₀ with
  | zero =>
    simp
  | succ k ih =>
    rw [hasFiniteDigitWalk_succ_iff]
    constructor
    · rintro ⟨ds, hds, hlen⟩
      cases ds with
      | nil => simp at hlen
      | cons d tl =>
        rw [cons_mem_digitWalkTree_iff] at hds
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨hds.2.1, d, hds.1, (ih (n₀ := digitAppend b d n₀)).mp ⟨tl, hds.2.2, hlen⟩⟩
    · rintro ⟨hn₀, d, hd, hwalk⟩
      obtain ⟨tl, htl, hlen⟩ := (ih (n₀ := digitAppend b d n₀)).mpr hwalk
      exact ⟨d :: tl, cons_mem_digitWalkTree_iff.mpr ⟨hd, hn₀, htl⟩, by simp [hlen]⟩

/-- Finiteness of the set of all base-`b` digit words of length strictly less than `k`. -/
theorem finite_digitWords_lt_length (b k : ℕ) :
    {ds : List ℕ | ds.length < k ∧ ∀ d ∈ ds, d < b}.Finite := by
  let F : ((i : Fin k) × (Fin i.val → Fin b)) → List ℕ :=
    fun p ↦ List.ofFn (fun j ↦ (p.2 j).val)
  refine (Set.finite_range F).subset ?_
  rintro ds ⟨hlen, hdig⟩
  refine ⟨⟨⟨ds.length, hlen⟩, fun j ↦ ⟨ds[j.val], hdig ds[j.val] (List.getElem_mem j.isLt)⟩⟩, ?_⟩
  simp [F]

/-- **Kőnig's infinity lemma for constrained digit walks**: from a root `n₀`, an infinite
`P`-constrained base-`b` digit walk exists if and only if finite `P`-constrained base-`b` digit
walks of every length `k : ℕ` exist from `n₀`. -/
theorem hasInfiniteDigitWalk_iff_forall_hasFiniteDigitWalk {P : ℕ → Prop} {b n₀ : ℕ} :
    HasInfiniteDigitWalk P b n₀ ↔ ∀ k : ℕ, HasFiniteDigitWalk P b k n₀ := by
  constructor
  · exact HasInfiniteDigitWalk.hasFiniteDigitWalk
  · intro h_all
    classical
    let S : ℕ → Prop := fun m ↦ ∀ k : ℕ, HasFiniteDigitWalk P b k m
    have hstep : ∀ m, S m → ∃ d < b, S (digitAppend b d m) := by
      intro m hm
      have hsucc : ∀ k : ℕ, ∃ d : Fin b, HasFiniteDigitWalk P b k (digitAppend b d.val m) := by
        intro k
        obtain ⟨-, d, hd, hwk⟩ := hasFiniteDigitWalk_succ_iff.mp (hm (k + 1))
        exact ⟨⟨d, hd⟩, hwk⟩
      let f : ℕ → Fin b := fun k ↦ (hsucc k).choose
      have hf : ∀ k : ℕ, HasFiniteDigitWalk P b k (digitAppend b (f k).val m) :=
        fun k ↦ (hsucc k).choose_spec
      obtain ⟨d₀, hd₀_inf⟩ := Finite.exists_infinite_fiber f
      have hd₀_set : (f ⁻¹' {d₀}).Infinite := Set.infinite_coe_iff.mp hd₀_inf
      refine ⟨d₀.val, d₀.isLt, fun k₁ ↦ ?_⟩
      obtain ⟨k₂, hk₂_mem, hk₁_lt⟩ := hd₀_set.exists_gt k₁
      have hfk₂ : f k₂ = d₀ := by simpa using hk₂_mem
      have hwk₂ : HasFiniteDigitWalk P b k₂ (digitAppend b d₀.val m) := hfk₂ ▸ hf k₂
      exact hwk₂.mono_length (Nat.le_of_lt hk₁_lt)
    let ks : ℕ → {m : ℕ // S m} :=
      Nat.rec ⟨n₀, h_all⟩ fun _ s ↦
        ⟨digitAppend b (hstep s.val s.property).choose s.val,
          (hstep s.val s.property).choose_spec.2⟩
    refine ⟨fun k ↦ (ks k).val, rfl, fun k ↦ ((ks k).property 0).root, fun k ↦ ?_⟩
    exact ⟨(hstep (ks k).val (ks k).property).choose,
      (hstep (ks k).val (ks k).property).choose_spec.1, rfl⟩

/-- **Kőnig's infinity lemma (tree form)**: the rooted `P`-constrained base-`b` digit-walk tree at
`n₀` is infinite if and only if `n₀` admits an infinite `P`-constrained base-`b` digit walk. -/
theorem infinite_digitWalkTree_iff_hasInfiniteDigitWalk {P : ℕ → Prop} {b n₀ : ℕ} :
    (digitWalkTree P b n₀).Infinite ↔ HasInfiniteDigitWalk P b n₀ := by
  rw [hasInfiniteDigitWalk_iff_forall_hasFiniteDigitWalk]
  constructor
  · intro hinf k
    by_contra hk
    refine hinf ((finite_digitWords_lt_length b k).subset fun ds hds ↦ ?_)
    refine ⟨?_, (mem_digitWalkTree_iff.mp hds).1⟩
    by_contra hge
    have hwk : HasFiniteDigitWalk P b ds.length n₀ :=
      exists_mem_digitWalkTree_length_iff_hasFiniteDigitWalk.mp ⟨ds, hds, rfl⟩
    exact hk (hwk.mono_length (Nat.le_of_not_lt hge))
  · intro h_all
    classical
    have hex : ∀ k : ℕ, ∃ ds ∈ digitWalkTree P b n₀, ds.length = k :=
      fun k ↦ exists_mem_digitWalkTree_length_iff_hasFiniteDigitWalk.mpr (h_all k)
    refine Set.infinite_of_injective_forall_mem (f := fun k ↦ (hex k).choose) ?_ ?_
    · intro k₁ k₂ hEq
      have hlen := congrArg List.length hEq
      rwa [(hex k₁).choose_spec.2, (hex k₂).choose_spec.2] at hlen
    · exact fun k ↦ (hex k).choose_spec.1

/-- Equivalence between infinitude of `PaperLib.Nat.digitWalkTree P b n₀` and existence of finite
`P`-walks of every length `k` from `n₀`. -/
theorem infinite_digitWalkTree_iff_forall_hasFiniteDigitWalk {P : ℕ → Prop} {b n₀ : ℕ} :
    (digitWalkTree P b n₀).Infinite ↔ ∀ k : ℕ, HasFiniteDigitWalk P b k n₀ :=
  infinite_digitWalkTree_iff_hasInfiniteDigitWalk.trans
    hasInfiniteDigitWalk_iff_forall_hasFiniteDigitWalk

/-! ### 4. Dead Ends in Constrained Digit Walks -/

/-- An integer `n` is a dead end for `P`-constrained base-`b` digit walks if `P n` holds while
every one-digit base-`b` extension `digitAppend b d n` (`d < b`) fails `P`. -/
@[expose]
def IsDigitWalkDeadEnd (P : ℕ → Prop) (b n : ℕ) : Prop :=
  P n ∧ ∀ d < b, ¬ P (digitAppend b d n)

/-- Definitional unfolding of `PaperLib.Nat.IsDigitWalkDeadEnd`. -/
lemma isDigitWalkDeadEnd_def (P : ℕ → Prop) (b n : ℕ) :
    IsDigitWalkDeadEnd P b n = (P n ∧ ∀ d < b, ¬ P (digitAppend b d n)) :=
  rfl

@[grind =]
theorem isDigitWalkDeadEnd_iff {P : ℕ → Prop} {b n : ℕ} :
    IsDigitWalkDeadEnd P b n ↔ P n ∧ ∀ d < b, ¬ P (digitAppend b d n) :=
  Iff.rfl

/-- An integer `n` is a `P`-dead end in base `b` if and only if `P n` holds and no finite `P`-walk
of length `1` starts at `n`. -/
theorem isDigitWalkDeadEnd_iff_not_hasFiniteDigitWalk_one {P : ℕ → Prop} {b n : ℕ} :
    IsDigitWalkDeadEnd P b n ↔ P n ∧ ¬ HasFiniteDigitWalk P b 1 n := by
  rw [isDigitWalkDeadEnd_iff, hasFiniteDigitWalk_one_iff]
  push Not
  constructor
  · rintro ⟨hn, hno⟩
    exact ⟨hn, fun _ ↦ hno⟩
  · rintro ⟨hn, hno⟩
    exact ⟨hn, hno hn⟩

/-- For a valid state `hn : P n`, `n` is a `P`-dead end in base `b` if and only if `n` admits no
finite `P`-walk of length `1`. -/
theorem isDigitWalkDeadEnd_iff_not_hasFiniteDigitWalk_one_of_prop {P : ℕ → Prop} {b n : ℕ}
    (hn : P n) : IsDigitWalkDeadEnd P b n ↔ ¬ HasFiniteDigitWalk P b 1 n := by
  rw [isDigitWalkDeadEnd_iff_not_hasFiniteDigitWalk_one]
  exact and_iff_right hn

/-- A `P`-dead end in base `b` admits no finite `P`-walk of any positive length `k + 1`. -/
theorem IsDigitWalkDeadEnd.not_hasFiniteDigitWalk_succ {P : ℕ → Prop} {b n : ℕ}
    (h : IsDigitWalkDeadEnd P b n) (k : ℕ) : ¬ HasFiniteDigitWalk P b (k + 1) n := by
  intro hwk
  exact (isDigitWalkDeadEnd_iff_not_hasFiniteDigitWalk_one.mp h).2
    (hwk.mono_length (Nat.succ_le_succ (Nat.zero_le k)))

/-- Singleton walk-tree characterization of `PaperLib.Nat.IsDigitWalkDeadEnd`: `n` is a `P`-dead
end in base `b` if and only if `digitWalkTree P b n = {[]}`. -/
theorem isDigitWalkDeadEnd_iff_digitWalkTree_eq_singleton {P : ℕ → Prop} {b n : ℕ} :
    IsDigitWalkDeadEnd P b n ↔ digitWalkTree P b n = {[]} := by
  constructor
  · rintro ⟨hn, hno⟩
    ext ds
    cases ds with
    | nil => simp [hn]
    | cons d tl =>
      simp only [cons_mem_digitWalkTree_iff, Set.mem_singleton_iff, reduceCtorEq, iff_false,
        not_and]
      intro hd _ htl
      exact hno d hd (prop_of_mem_digitWalkTree htl)
  · intro htree
    have hnil : [] ∈ digitWalkTree P b n := by simp [htree]
    refine ⟨nil_mem_digitWalkTree_iff.mp hnil, fun d hd hPd ↦ ?_⟩
    have hmem : [d] ∈ digitWalkTree P b n :=
      cons_mem_digitWalkTree_iff.mpr ⟨hd, nil_mem_digitWalkTree_iff.mp hnil,
        nil_mem_digitWalkTree_iff.mpr hPd⟩
    rw [htree] at hmem
    simp at hmem

/-- In base `0`, `n` is a `P`-dead end if and only if `P n` holds. -/
theorem isDigitWalkDeadEnd_zero_iff {P : ℕ → Prop} {n : ℕ} :
    IsDigitWalkDeadEnd P 0 n ↔ P n := by
  simp [isDigitWalkDeadEnd_iff]

/-- Disjointness of dead ends from infinite walks: no state `N k` visited along an infinite
`P`-constrained base-`b` digit walk is a `P`-dead end in base `b`. -/
theorem not_isDigitWalkDeadEnd_of_isInfiniteDigitWalk {P : ℕ → Prop} {b : ℕ} {N : ℕ → ℕ}
    (h : IsInfiniteDigitWalk P b N) (k : ℕ) : ¬ IsDigitWalkDeadEnd P b (N k) := by
  rintro ⟨-, hno⟩
  obtain ⟨d, hd, hd_eq⟩ := h.2 k
  exact hno d hd (hd_eq.symm ▸ h.1 (k + 1))

/-- No root admitting an infinite `P`-constrained base-`b` digit walk is a `P`-dead end. -/
theorem not_isDigitWalkDeadEnd_of_hasInfiniteDigitWalk {P : ℕ → Prop} {b n : ℕ}
    (h : HasInfiniteDigitWalk P b n) : ¬ IsDigitWalkDeadEnd P b n := by
  obtain ⟨N, rfl, hN⟩ := h
  exact not_isDigitWalkDeadEnd_of_isInfiniteDigitWalk hN 0

/-! ### 5. Square-Free Digit Walks, Square-Free Dead Ends, and the Infinite Walk Conjecture -/

/-- An integer `n` is a square-free dead end in base `b` if `n` is square-free while for every
digit `d < b`, the integer `b * n + d` is not square-free. -/
@[expose]
def IsSquarefreeDeadEnd (b n : ℕ) : Prop :=
  IsDigitWalkDeadEnd Squarefree b n

/-- Definitional unfolding of `PaperLib.Nat.IsSquarefreeDeadEnd`. -/
lemma isSquarefreeDeadEnd_def (b n : ℕ) :
    IsSquarefreeDeadEnd b n = IsDigitWalkDeadEnd Squarefree b n :=
  rfl

@[grind =]
theorem isSquarefreeDeadEnd_iff {b n : ℕ} :
    IsSquarefreeDeadEnd b n ↔ Squarefree n ∧ ∀ d < b, ¬ Squarefree (b * n + d) := by
  simp [isSquarefreeDeadEnd_def, isDigitWalkDeadEnd_iff, digitAppend_def]

/-- Every square-free dead end is square-free. -/
theorem IsSquarefreeDeadEnd.squarefree {b n : ℕ} (h : IsSquarefreeDeadEnd b n) : Squarefree n :=
  (isSquarefreeDeadEnd_iff.mp h).1

/-- Every base-`b` digit extension `b * n + d` (`d < b`) of a square-free dead end `n` is
non-square-free. -/
theorem IsSquarefreeDeadEnd.not_squarefree_mul_add {b n : ℕ} (h : IsSquarefreeDeadEnd b n)
    {d : ℕ} (hd : d < b) : ¬ Squarefree (b * n + d) :=
  (isSquarefreeDeadEnd_iff.mp h).2 d hd

/-- Every square-free dead end `n` is strictly positive (`0 < n`), since `0` is not square-free. -/
theorem IsSquarefreeDeadEnd.pos {b n : ℕ} (h : IsSquarefreeDeadEnd b n) : 0 < n :=
  Nat.pos_of_ne_zero h.squarefree.ne_zero

/-- Lower bound `1 ≤ n` for every square-free dead end `n`. -/
theorem IsSquarefreeDeadEnd.one_le {b n : ℕ} (h : IsSquarefreeDeadEnd b n) : 1 ≤ n :=
  h.pos

/-- In base `0`, `n` is a square-free dead end if and only if `n` is square-free. -/
theorem isSquarefreeDeadEnd_zero_iff {n : ℕ} : IsSquarefreeDeadEnd 0 n ↔ Squarefree n := by
  simp [isSquarefreeDeadEnd_iff]

/-- In base `1`, there are no square-free dead ends, since `1 * n + 0 = n` preserves
square-freeness. -/
theorem not_isSquarefreeDeadEnd_one (n : ℕ) : ¬ IsSquarefreeDeadEnd 1 n := by
  rw [isSquarefreeDeadEnd_iff]
  rintro ⟨hn, hno⟩
  exact hno 0 Nat.zero_lt_one (by simpa using hn)

private lemma squarefree_iff_forall_sq_not_dvd_of_lt {m B : ℕ} (hm : m < B * B) :
    Squarefree m ↔ m ≠ 0 ∧ ∀ a < B, 1 < a → ¬ a * a ∣ m := by
  constructor
  · intro hsq
    refine ⟨hsq.ne_zero, fun a _ ha hdvd ↦ ?_⟩
    have hu : a = 1 := Nat.isUnit_iff.mp (hsq a hdvd)
    omega
  · rintro ⟨hm0, hall⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hle : p * p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
    have hpB : p < B := by
      by_contra hge
      have hB : B ≤ p := Nat.le_of_not_lt hge
      have hBB : B * B ≤ p * p := Nat.mul_le_mul hB hB
      omega
    exact hall p hpB hp.one_lt hdvd

/-- Concrete positive witness in base `2`: `n = 22 = 2 * 11` is a square-free dead end since
`2 * 22 + 0 = 44 = 2^2 * 11` and `2 * 22 + 1 = 45 = 3^2 * 5` are both non-square-free. -/
theorem isSquarefreeDeadEnd_two_twentyTwo : IsSquarefreeDeadEnd 2 22 := by
  rw [isSquarefreeDeadEnd_iff, squarefree_iff_forall_sq_not_dvd_of_lt (B := 5) (by decide)]
  refine ⟨by decide, fun d hd ↦ ?_⟩
  rw [squarefree_iff_forall_sq_not_dvd_of_lt (B := 7) (by omega)]
  revert hd
  revert d
  decide

/-- Minimality of `n = 22` among base-`2` square-free dead ends: no `n < 22` is a square-free dead
end in base `2`. -/
theorem not_isSquarefreeDeadEnd_two_of_lt_twentyTwo {n : ℕ} (hn : n < 22) :
    ¬ IsSquarefreeDeadEnd 2 n := by
  rw [isSquarefreeDeadEnd_iff, squarefree_iff_forall_sq_not_dvd_of_lt (B := 5) (by omega)]
  have hext : ∀ d < 2,
      Squarefree (2 * n + d) ↔ 2 * n + d ≠ 0 ∧ ∀ a < 7, 1 < a → ¬ a * a ∣ 2 * n + d :=
    fun d hd ↦ squarefree_iff_forall_sq_not_dvd_of_lt (by omega)
  rintro ⟨hn_sq, hno⟩
  have hdec :
      ∀ m < 22,
        ¬ ((m ≠ 0 ∧ ∀ a < 5, 1 < a → ¬ a * a ∣ m) ∧
          ∀ d < 2, ¬ (2 * m + d ≠ 0 ∧ ∀ a < 7, 1 < a → ¬ a * a ∣ 2 * m + d)) := by
    decide
  exact hdec n hn ⟨hn_sq, fun d hd h ↦ hno d hd ((hext d hd).mpr h)⟩

/-- Concrete negative witness in base `2`: `n = 1` is square-free and not a square-free dead end in
base `2` (`2 * 1 + 0 = 2` and `2 * 1 + 1 = 3` are square-free). -/
theorem not_isSquarefreeDeadEnd_two_one : ¬ IsSquarefreeDeadEnd 2 1 :=
  not_isSquarefreeDeadEnd_two_of_lt_twentyTwo (by decide)

/-- Concrete finite walk witness in base `10`: the digit word `[1, 9]` lies in
`digitWalkTree Squarefree 10 5`, tracing the square-free trajectory `5 → 51 → 519`. -/
theorem mem_digitWalkTree_squarefree_ten_five :
    [1, 9] ∈ digitWalkTree Squarefree 10 5 := by
  have h5 : Squarefree (5 : ℕ) :=
    (squarefree_iff_forall_sq_not_dvd_of_lt (B := 3) (by decide)).mpr (by decide)
  have h51 : Squarefree (51 : ℕ) :=
    (squarefree_iff_forall_sq_not_dvd_of_lt (B := 8) (by decide)).mpr (by decide)
  have h519 : Squarefree (519 : ℕ) :=
    (squarefree_iff_forall_sq_not_dvd_of_lt (B := 23) (by decide)).mpr (by decide)
  simp [cons_mem_digitWalkTree_iff, digitAppend_def, h5, h51, h519]

/-- Concrete length-`2` square-free digit walk from `5` in base `10` (`5 → 51 → 519`). -/
theorem hasFiniteDigitWalk_squarefree_ten_two_five :
    HasFiniteDigitWalk Squarefree 10 2 5 :=
  exists_mem_digitWalkTree_length_iff_hasFiniteDigitWalk.mp
    ⟨[1, 9], mem_digitWalkTree_squarefree_ten_five, rfl⟩

/-- **The Infinite Square-Free Digit Walk Conjecture** in base `b` (posed for `b = 10` by
S. Miller, Y. Peng, I. Popescu, K. Şiktar, and S. Wattanawanichkul, "Walking to infinity along
number theory sequences", *Integers* 24 (2024)): there exist an infinite sequence `N : ℕ → ℕ` of
square-free integers and a digit sequence `d : ℕ → ℕ` such that `d (k + 1) < b` and
`N (k + 1) = b * N k + d (k + 1)` for every `k : ℕ`. -/
@[expose]
def SquarefreeDigitWalkConjecture (b : ℕ) : Prop :=
  ∃ (N : ℕ → ℕ) (d : ℕ → ℕ),
    (∀ k, Squarefree (N k)) ∧ ∀ k, d (k + 1) < b ∧ N (k + 1) = b * N k + d (k + 1)

/-- Definitional unfolding of `PaperLib.Nat.SquarefreeDigitWalkConjecture`. -/
lemma squarefreeDigitWalkConjecture_def (b : ℕ) :
    SquarefreeDigitWalkConjecture b =
      (∃ (N : ℕ → ℕ) (d : ℕ → ℕ),
        (∀ k, Squarefree (N k)) ∧ ∀ k, d (k + 1) < b ∧ N (k + 1) = b * N k + d (k + 1)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.SquarefreeDigitWalkConjecture`. -/
@[grind =]
theorem squarefreeDigitWalkConjecture_iff {b : ℕ} :
    SquarefreeDigitWalkConjecture b ↔
      ∃ (N : ℕ → ℕ) (d : ℕ → ℕ),
        (∀ k, Squarefree (N k)) ∧ ∀ k, d (k + 1) < b ∧ N (k + 1) = b * N k + d (k + 1) :=
  Iff.rfl

/-- Equivalence between `PaperLib.Nat.SquarefreeDigitWalkConjecture b` and existence of a root `n₀`
admitting an infinite square-free base-`b` digit walk. -/
theorem squarefreeDigitWalkConjecture_iff_exists_hasInfiniteDigitWalk {b : ℕ} :
    SquarefreeDigitWalkConjecture b ↔ ∃ n₀, HasInfiniteDigitWalk Squarefree b n₀ := by
  rw [squarefreeDigitWalkConjecture_iff]
  constructor
  · rintro ⟨N, d, hsq, hd⟩
    refine ⟨N 0, N, rfl, hsq, fun k ↦ ⟨d (k + 1), (hd k).1, ?_⟩⟩
    rw [digitAppend_def, (hd k).2]
  · rintro ⟨_, N, rfl, hsq, hstep⟩
    refine ⟨N, fun m ↦ N m % b, hsq, fun k ↦ ?_⟩
    obtain ⟨c, hc, hc_eq⟩ := hstep k
    have hmod : N (k + 1) % b = c := by
      rw [← hc_eq, digitAppend_mod hc]
    dsimp only
    rw [hmod]
    exact ⟨hc, by rw [← hc_eq, digitAppend_def]⟩

/-- By Kőnig's infinity lemma, `PaperLib.Nat.SquarefreeDigitWalkConjecture b` holds if and only if
some single root `n₀` admits finite square-free base-`b` digit walks of every length `k`. -/
theorem squarefreeDigitWalkConjecture_iff_exists_forall_hasFiniteDigitWalk {b : ℕ} :
    SquarefreeDigitWalkConjecture b ↔ ∃ n₀, ∀ k, HasFiniteDigitWalk Squarefree b k n₀ := by
  simp only [squarefreeDigitWalkConjecture_iff_exists_hasInfiniteDigitWalk,
    hasInfiniteDigitWalk_iff_forall_hasFiniteDigitWalk]

/-- By Kőnig's infinity lemma, `PaperLib.Nat.SquarefreeDigitWalkConjecture b` holds if and only if
some root `n₀` has an infinite rooted square-free base-`b` digit-walk tree. -/
theorem squarefreeDigitWalkConjecture_iff_exists_infinite_digitWalkTree {b : ℕ} :
    SquarefreeDigitWalkConjecture b ↔ ∃ n₀, (digitWalkTree Squarefree b n₀).Infinite := by
  simp only [squarefreeDigitWalkConjecture_iff_exists_hasInfiniteDigitWalk,
    infinite_digitWalkTree_iff_hasInfiniteDigitWalk]

/-- In base `0`, `PaperLib.Nat.SquarefreeDigitWalkConjecture 0` is false since no digit satisfies
`d < 0`. -/
theorem not_squarefreeDigitWalkConjecture_zero : ¬ SquarefreeDigitWalkConjecture 0 := by
  rw [squarefreeDigitWalkConjecture_iff]
  rintro ⟨_, d, -, hd⟩
  exact Nat.not_lt_zero (d 1) (hd 0).1

/-- In base `1`, `PaperLib.Nat.SquarefreeDigitWalkConjecture 1` holds unconditionally via the
constant sequence `N k = 1` and zero digits `d k = 0`. -/
theorem squarefreeDigitWalkConjecture_one : SquarefreeDigitWalkConjecture 1 := by
  rw [squarefreeDigitWalkConjecture_iff]
  exact ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ squarefree_one, fun _ ↦ ⟨Nat.zero_lt_one, by simp⟩⟩

/-- Conditional consequence of `PaperLib.Nat.SquarefreeDigitWalkConjecture b`: every term along an
infinite square-free base-`b` digit walk is square-free and not a square-free dead end in base
`b`. -/
theorem SquarefreeDigitWalkConjecture.exists_infinite_non_deadEnd_seq {b : ℕ}
    (h : SquarefreeDigitWalkConjecture b) :
    ∃ N : ℕ → ℕ,
      (∀ k, Squarefree (N k)) ∧
        (∀ k, ¬ IsSquarefreeDeadEnd b (N k)) ∧
          ∀ k, ∃ d < b, b * N k + d = N (k + 1) := by
  obtain ⟨_, N, rfl, hN⟩ := squarefreeDigitWalkConjecture_iff_exists_hasInfiniteDigitWalk.mp h
  refine ⟨N, hN.1, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [isSquarefreeDeadEnd_def]
    exact not_isDigitWalkDeadEnd_of_isInfiniteDigitWalk hN k
  · obtain ⟨d, hd, hd_eq⟩ := hN.2 k
    exact ⟨d, hd, by rwa [digitAppend_def] at hd_eq⟩

/-- Conditional consequence of `PaperLib.Nat.SquarefreeDigitWalkConjecture b` for `2 ≤ b`: there
exists a strictly increasing infinite sequence of square-free integers none of which is a
square-free dead end in base `b`. -/
theorem SquarefreeDigitWalkConjecture.exists_strictMono_non_deadEnd_seq {b : ℕ} (hb : 2 ≤ b)
    (h : SquarefreeDigitWalkConjecture b) :
    ∃ N : ℕ → ℕ,
      StrictMono N ∧
        (∀ k, Squarefree (N k)) ∧
          (∀ k, ¬ IsSquarefreeDeadEnd b (N k)) ∧
            ∀ k, ∃ d < b, b * N k + d = N (k + 1) := by
  obtain ⟨_, N, rfl, hN⟩ := squarefreeDigitWalkConjecture_iff_exists_hasInfiniteDigitWalk.mp h
  have hpos : 0 < N 0 := Nat.pos_of_ne_zero (hN.1 0).ne_zero
  refine ⟨N, hN.strictMono hb hpos, hN.1, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [isSquarefreeDeadEnd_def]
    exact not_isDigitWalkDeadEnd_of_isInfiniteDigitWalk hN k
  · obtain ⟨d, hd, hd_eq⟩ := hN.2 k
    exact ⟨d, hd, by rwa [digitAppend_def] at hd_eq⟩

end PaperLib.Nat
