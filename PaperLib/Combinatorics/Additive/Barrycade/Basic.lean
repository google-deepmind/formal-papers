module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Breakfree Barrycades, Breakfree Corrals, and Order Bounds

Foundational definitions and structural API for combinatorial barrycades and corrals:
permutations of `{1, ..., n}` whose linear proper partial sums (`barrycadePartialSum`) or
shifted cyclic partial sums modulo `n * (n + 1) / 2` (`corralPartialSum`) are pairwise
distinct, together with their trivial lower bounds on the order `n` and the canonical open
existence conjectures (`BarrycadeConjecture`, `CorralConjecture`).

## Main declarations

- `PaperLib.Combinatorics.barrycadeWidth`, `PaperLib.Combinatorics.two_mul_barrycadeWidth`,
  `PaperLib.Combinatorics.sum_perm_add_one_eq_barrycadeWidth`: triangular width
  `w = n * (n + 1) / 2`.
- `PaperLib.Combinatorics.barrycadePartialSum`, `PaperLib.Combinatorics.IsBreakfreeBarrycade`,
  `PaperLib.Combinatorics.HasBreakfreeBarrycade`: proper partial sums and the breakfree barrycade
  predicate.
- `PaperLib.Combinatorics.mul_pred_le_barrycadeWidth_pred_of_isBreakfreeBarrycade`,
  `PaperLib.Combinatorics.two_mul_sub_two_le_of_isBreakfreeBarrycade`: counting lower bound
  `h * (n - 1) ≤ w - 1` and its equivalence with `2 * h - 2 ≤ n` for `n ≥ 2`.
- `PaperLib.Combinatorics.corralPartialSum`, `PaperLib.Combinatorics.IsBreakfreeCorral`,
  `PaperLib.Combinatorics.HasBreakfreeCorral`,
  `PaperLib.Combinatorics.IsBreakfreeCorral.add_const`:
  cyclic partial sums modulo `w` and shift-invariant breakfree corrals.
- `PaperLib.Combinatorics.mul_le_barrycadeWidth_of_isBreakfreeCorral`,
  `PaperLib.Combinatorics.two_mul_sub_one_le_of_isBreakfreeCorral`: counting lower bound
  `h * n ≤ w` and its equivalence with `2 * h - 1 ≤ n` for `n ≥ 1`.
- `PaperLib.Combinatorics.BarrycadeConjecture`, `PaperLib.Combinatorics.CorralConjecture`:
  canonical open conjectures, with small concrete base cases and nonexistence witnesses.

## References

* Jakub Binięda, Michał Dębski, Grzegorz Gutowski, Mateusz Milewski, *How to Construct High
  Barrycades*, arXiv:2609.24373 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Triangular Width -/

section Width

/-- The total brick width `n * (n + 1) / 2` of a permutation of `{1, ..., n}`. -/
@[expose]
def barrycadeWidth (n : ℕ) : ℕ := n * (n + 1) / 2

lemma barrycadeWidth_def (n : ℕ) : barrycadeWidth n = n * (n + 1) / 2 := rfl

@[simp, grind =]
lemma barrycadeWidth_zero : barrycadeWidth 0 = 0 := rfl

@[simp, grind =]
lemma barrycadeWidth_one : barrycadeWidth 1 = 1 := rfl

/-- Doubling `barrycadeWidth n` cancels the division by `2`. -/
@[simp, grind =]
theorem two_mul_barrycadeWidth (n : ℕ) : 2 * barrycadeWidth n = n * (n + 1) := by
  have heven : Even (n * (n + 1)) := Nat.even_mul_succ_self n
  rcases heven with ⟨k, hk⟩
  rw [barrycadeWidth, hk, show k + k = 2 * k by omega, Nat.mul_div_cancel_left k (by omega)]

/-- The recurrence `barrycadeWidth (n + 1) = barrycadeWidth n + (n + 1)`. -/
@[simp, grind =]
theorem barrycadeWidth_succ (n : ℕ) : barrycadeWidth (n + 1) = barrycadeWidth n + (n + 1) := by
  have h1 := two_mul_barrycadeWidth (n + 1)
  have h0 := two_mul_barrycadeWidth n
  linarith

/-- For `0 < n`, `barrycadeWidth n` is positive. -/
theorem barrycadeWidth_pos {n : ℕ} (hn : 0 < n) : 0 < barrycadeWidth n := by
  have h := two_mul_barrycadeWidth n
  have hm : 0 < n * (n + 1) := Nat.mul_pos hn (Nat.succ_pos n)
  omega

/-- Positive-order triangular widths are nonzero. -/
@[expose]
instance instNeZeroBarrycadeWidth {n : ℕ} [NeZero n] : NeZero (barrycadeWidth n) :=
  ⟨Nat.ne_of_gt (barrycadeWidth_pos (NeZero.pos n))⟩

/-- The sum `∑ k : Fin n, (k.1 + 1)` equals `barrycadeWidth n`. -/
@[simp]
theorem sum_fin_add_one_eq_barrycadeWidth (n : ℕ) :
    ∑ k : Fin n, (k.val + 1) = barrycadeWidth n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, barrycadeWidth_succ]
    simp only [Fin.val_castSucc]
    rw [ih]

/-- Summing `(ρ k).1 + 1` over `k : Fin n` for any permutation `ρ` equals `barrycadeWidth n`. -/
@[simp]
theorem sum_perm_add_one_eq_barrycadeWidth {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, ((ρ k).val + 1) = barrycadeWidth n := by
  rw [Equiv.sum_comp ρ (fun k ↦ (k : ℕ) + 1)]
  exact sum_fin_add_one_eq_barrycadeWidth n

/-- Any prefix sum of a permutation of `{1, ..., n}` of length `k < n` is strictly less than
`barrycadeWidth n`. -/
theorem prefixSum_perm_lt_barrycadeWidth {n : ℕ} (ρ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    TauCeti.prefixSum k (fun t ↦ (ρ t).val + 1) < barrycadeWidth n := by
  have hsplit := TauCeti.monotone_prefixSum (x := fun t : Fin n ↦ (ρ t).val + 1)
    (fun _ ↦ Nat.zero_le _) (show k + 1 ≤ n by omega)
  dsimp only at hsplit
  rw [TauCeti.prefixSum_of_le le_rfl, sum_perm_add_one_eq_barrycadeWidth,
    TauCeti.prefixSum_succ hk] at hsplit
  omega

end Width

/-! ### 2. Breakfree Barrycades and Order Lower Bounds -/

section Barrycade

/-- The `(j.1 + 1)`-st proper partial sum of row `i` of a barrycade `ρ`, summing `(ρ i k).1 + 1`
for `0 ≤ k ≤ j.1`. Here `j : Fin (n - 1)` ranges over the `n - 1` proper prefixes. -/
@[expose]
def barrycadePartialSum {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (i : Fin h) (j : Fin (n - 1)) : ℕ :=
  TauCeti.prefixSum (j.val + 1) (fun k ↦ (ρ i k).val + 1)

lemma barrycadePartialSum_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (i : Fin h) (j : Fin (n - 1)) :
    barrycadePartialSum ρ i j = TauCeti.prefixSum (j.val + 1) (fun k ↦ (ρ i k).val + 1) := rfl

@[simp, grind =]
lemma barrycadePartialSum_zero {h n : ℕ} (hn : 2 ≤ n) (ρ : Fin h → Equiv.Perm (Fin n))
    (i : Fin h) :
    barrycadePartialSum ρ i ⟨0, by omega⟩ = (ρ i ⟨0, by omega⟩).val + 1 := by
  simp [barrycadePartialSum, TauCeti.prefixSum_succ (show 0 < n by omega)]

/-- Recurrence for successive proper partial sums along row `i`. -/
lemma barrycadePartialSum_succ {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (i : Fin h) {k : ℕ} (hk : k + 1 < n - 1) :
    barrycadePartialSum ρ i ⟨k + 1, hk⟩ =
      barrycadePartialSum ρ i ⟨k, by omega⟩ + ((ρ i ⟨k + 1, by omega⟩).val + 1) := by
  rw [barrycadePartialSum, barrycadePartialSum, TauCeti.prefixSum_succ (by omega)]

/-- Every proper partial sum is at least `1`. -/
theorem one_le_barrycadePartialSum {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (i : Fin h) (j : Fin (n - 1)) : 1 ≤ barrycadePartialSum ρ i j := by
  have hj : j.val + 1 < n := by omega
  have h1 := TauCeti.monotone_prefixSum (x := fun k : Fin n ↦ (ρ i k).val + 1)
    (fun _ ↦ Nat.zero_le _) (show 1 ≤ j.val + 1 by omega)
  dsimp only at h1
  rw [TauCeti.prefixSum_succ (show 0 < n by omega), TauCeti.prefixSum_zero, zero_add] at h1
  rw [barrycadePartialSum]
  omega

/-- Every proper partial sum is strictly less than `barrycadeWidth n`. -/
theorem barrycadePartialSum_lt_barrycadeWidth {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (i : Fin h) (j : Fin (n - 1)) : barrycadePartialSum ρ i j < barrycadeWidth n :=
  prefixSum_perm_lt_barrycadeWidth (ρ i) (by omega)

/-- Along each row `i`, proper partial sums are strictly increasing in `j`. -/
theorem barrycadePartialSum_strictMono {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (i : Fin h) : StrictMono (barrycadePartialSum ρ i) := by
  have hstep : ∀ k : ℕ, (hk : k + 1 < n - 1) →
      barrycadePartialSum ρ i ⟨k, by omega⟩ < barrycadePartialSum ρ i ⟨k + 1, hk⟩ := by
    intro k hk
    rw [barrycadePartialSum_succ]
    omega
  have hind : ∀ d k₁ : ℕ, (hk : k₁ + d < n - 1) →
      barrycadePartialSum ρ i ⟨k₁, by omega⟩ ≤ barrycadePartialSum ρ i ⟨k₁ + d, hk⟩ := by
    intro d
    induction d with
    | zero => intro k₁ hk; exact le_rfl
    | succ d ih =>
      intro k₁ hk
      exact (ih k₁ (by omega)).trans (Nat.le_of_lt (hstep (k₁ + d) hk))
  intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hlt
  change k₁ < k₂ at hlt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hle := hind d k₁ (by omega)
  have hlast := hstep (k₁ + d) (by omega)
  have hk₂_eq : (⟨k₂, hk₂⟩ : Fin (n - 1)) = ⟨k₁ + d + 1, by omega⟩ := Fin.ext (by omega)
  rw [hk₂_eq]
  exact lt_of_le_of_lt hle hlast

/-- A family of `h` permutations of `{1, ..., n}` is a breakfree barrycade when all `h * (n - 1)`
proper partial sums are pairwise distinct. -/
@[expose]
def IsBreakfreeBarrycade {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) : Prop :=
  Function.Injective (fun p : Fin h × Fin (n - 1) ↦ barrycadePartialSum ρ p.1 p.2)

lemma isBreakfreeBarrycade_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) :
    IsBreakfreeBarrycade ρ =
      Function.Injective (fun p : Fin h × Fin (n - 1) ↦ barrycadePartialSum ρ p.1 p.2) :=
  rfl

@[grind =]
lemma isBreakfreeBarrycade_iff {h n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} :
    IsBreakfreeBarrycade ρ ↔
      ∀ i₁ i₂ j₁ j₂, barrycadePartialSum ρ i₁ j₁ = barrycadePartialSum ρ i₂ j₂ →
        i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h _ _ _ _ heq ↦ Prod.mk.inj (h heq),
    fun h ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ Prod.ext (h i₁ i₂ j₁ j₂ heq).1 (h i₁ i₂ j₁ j₂ heq).2⟩

/-- Reindexing rows of a breakfree barrycade along an equivalence preserves breakfreeness. -/
theorem IsBreakfreeBarrycade.reindex {h h' n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)}
    (hρ : IsBreakfreeBarrycade ρ) (e : Fin h' ≃ Fin h) :
    IsBreakfreeBarrycade (ρ ∘ e) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hp := hρ (a₁ := (e i₁, j₁)) (a₂ := (e i₂, j₂)) heq
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hp
  exact Prod.ext hp.1 hp.2

/-- When `n ≥ 2`, the rows of a breakfree barrycade are pairwise distinct permutations. -/
theorem IsBreakfreeBarrycade.row_inj {h n : ℕ} (hn : 2 ≤ n) {ρ : Fin h → Equiv.Perm (Fin n)}
    (hρ : IsBreakfreeBarrycade ρ) : Function.Injective ρ := by
  intro i₁ i₂ hrow
  have hp : barrycadePartialSum ρ i₁ ⟨0, by omega⟩ =
      barrycadePartialSum ρ i₂ ⟨0, by omega⟩ := by
    simp only [barrycadePartialSum, hrow]
  have heq := hρ (a₁ := (i₁, ⟨0, by omega⟩)) (a₂ := (i₂, ⟨0, by omega⟩)) hp
  exact congrArg Prod.fst heq

/-- Any family of permutations of order `n ≤ 1` is vacuously a breakfree barrycade. -/
theorem isBreakfreeBarrycade_of_le_one {h n : ℕ} (hn : n ≤ 1) (ρ : Fin h → Equiv.Perm (Fin n)) :
    IsBreakfreeBarrycade ρ := by
  intro ⟨_, j₁⟩
  exact absurd j₁.isLt (by omega)

/-- Existence of a breakfree barrycade of height `h` and order `n`. -/
@[expose]
def HasBreakfreeBarrycade (h n : ℕ) : Prop :=
  ∃ ρ : Fin h → Equiv.Perm (Fin n), IsBreakfreeBarrycade ρ

lemma hasBreakfreeBarrycade_def (h n : ℕ) :
    HasBreakfreeBarrycade h n = ∃ ρ : Fin h → Equiv.Perm (Fin n), IsBreakfreeBarrycade ρ := rfl

@[grind =]
lemma hasBreakfreeBarrycade_iff (h n : ℕ) :
    HasBreakfreeBarrycade h n ↔ ∃ ρ : Fin h → Equiv.Perm (Fin n), IsBreakfreeBarrycade ρ :=
  Iff.rfl

/-- Trivial counting bound for breakfree barrycades: `h * (n - 1) ≤ barrycadeWidth n - 1`. -/
theorem mul_pred_le_barrycadeWidth_pred_of_isBreakfreeBarrycade {h n : ℕ}
    {ρ : Fin h → Equiv.Perm (Fin n)} (hρ : IsBreakfreeBarrycade ρ) :
    h * (n - 1) ≤ barrycadeWidth n - 1 := by
  let f : Fin h × Fin (n - 1) → Fin (barrycadeWidth n - 1) := fun p ↦
    ⟨barrycadePartialSum ρ p.1 p.2 - 1, by
      have h1 := one_le_barrycadePartialSum ρ p.1 p.2
      have h2 := barrycadePartialSum_lt_barrycadeWidth ρ p.1 p.2
      omega⟩
  have hf : Function.Injective f := by
    intro p₁ p₂ hp
    have h1 := one_le_barrycadePartialSum ρ p₁.1 p₁.2
    have h2 := one_le_barrycadePartialSum ρ p₂.1 p₂.2
    have hv : barrycadePartialSum ρ p₁.1 p₁.2 - 1 = barrycadePartialSum ρ p₂.1 p₂.2 - 1 :=
      congrArg Fin.val hp
    exact hρ (show barrycadePartialSum ρ p₁.1 p₁.2 = barrycadePartialSum ρ p₂.1 p₂.2 by omega)
  simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- For `n ≥ 2`, the inequality `h * (n - 1) ≤ barrycadeWidth n - 1` is equivalent to
`2 * h - 2 ≤ n`. -/
theorem mul_pred_le_barrycadeWidth_pred_iff {h n : ℕ} (hn : 2 ≤ n) :
    h * (n - 1) ≤ barrycadeWidth n - 1 ↔ 2 * h - 2 ≤ n := by
  have hw := two_mul_barrycadeWidth n
  have hw1 : 1 ≤ barrycadeWidth n := barrycadeWidth_pos (by omega)
  have hmul : 2 * (barrycadeWidth n - 1) = (n - 1) * (n + 2) := by
    zify [hw1, show 1 ≤ n by omega]
    linarith
  constructor
  · intro hle
    have h2 : (n - 1) * (2 * h) ≤ (n - 1) * (n + 2) := by
      calc (n - 1) * (2 * h) = 2 * (h * (n - 1)) := by ring
        _ ≤ 2 * (barrycadeWidth n - 1) := by omega
        _ = (n - 1) * (n + 2) := hmul
    have hlt : 0 < n - 1 := by omega
    have hle' := Nat.le_of_mul_le_mul_left h2 hlt
    omega
  · intro hle
    have h2 : 2 * (h * (n - 1)) ≤ 2 * (barrycadeWidth n - 1) := by
      calc 2 * (h * (n - 1)) = (n - 1) * (2 * h) := by ring
        _ ≤ (n - 1) * (n + 2) := Nat.mul_le_mul_left (n - 1) (by omega)
        _ = 2 * (barrycadeWidth n - 1) := hmul.symm
    omega

/-- Any breakfree barrycade of height `h` and order `n ≥ 2` satisfies `2 * h - 2 ≤ n`. -/
theorem two_mul_sub_two_le_of_isBreakfreeBarrycade {h n : ℕ} (hn : 2 ≤ n)
    {ρ : Fin h → Equiv.Perm (Fin n)} (hρ : IsBreakfreeBarrycade ρ) :
    2 * h - 2 ≤ n :=
  (mul_pred_le_barrycadeWidth_pred_iff hn).mp
    (mul_pred_le_barrycadeWidth_pred_of_isBreakfreeBarrycade hρ)

/-- Existence of a breakfree barrycade of height `h` and order `n ≥ 2` implies `2 * h - 2 ≤ n`. -/
theorem two_mul_sub_two_le_of_hasBreakfreeBarrycade {h n : ℕ} (hn : 2 ≤ n)
    (hH : HasBreakfreeBarrycade h n) : 2 * h - 2 ≤ n :=
  let ⟨_, hρ⟩ := hH
  two_mul_sub_two_le_of_isBreakfreeBarrycade hn hρ

/-- A single-row barrycade always exists via the identity permutation. -/
theorem hasBreakfreeBarrycade_one (n : ℕ) : HasBreakfreeBarrycade 1 n := by
  refine ⟨fun _ ↦ Equiv.refl _, ?_⟩
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
  subst hi
  exact Prod.ext rfl ((barrycadePartialSum_strictMono _ i₁).injective heq)

/-- Optimal order witness at `h = 2, n = 2`. -/
theorem hasBreakfreeBarrycade_two_two : HasBreakfreeBarrycade 2 2 := by
  refine ⟨![Equiv.refl _, Equiv.swap 0 1], ?_⟩
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp_all [barrycadePartialSum, TauCeti.prefixSum_succ]

/-- There is no breakfree barrycade of height `3` and order `3`. -/
theorem not_hasBreakfreeBarrycade_three_three : ¬ HasBreakfreeBarrycade 3 3 := by
  rintro ⟨ρ, hρ⟩
  have h := mul_pred_le_barrycadeWidth_pred_of_isBreakfreeBarrycade hρ
  have hw : barrycadeWidth 3 = 6 := rfl
  omega

end Barrycade

/-! ### 3. Breakfree Corrals and Order Lower Bounds -/

section Corral

/-- The `(j.1 + 1)`-st cyclic partial sum of row `i` of a corral `(ρ, τ)`, reduced modulo
`barrycadeWidth n`. -/
@[expose]
def corralPartialSum {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ)
    (i : Fin h) (j : Fin n) : ZMod (barrycadeWidth n) :=
  ((τ i + ((TauCeti.prefixSum (j.val + 1) (fun k ↦ ((ρ i k).val + 1 : ℕ)) : ℕ) : ℤ) : ℤ) :
    ZMod (barrycadeWidth n))

lemma corralPartialSum_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ)
    (i : Fin h) (j : Fin n) :
    corralPartialSum ρ τ i j =
      ((τ i + ((TauCeti.prefixSum (j.val + 1) (fun k ↦ ((ρ i k).val + 1 : ℕ)) : ℕ) : ℤ) : ℤ) :
        ZMod (barrycadeWidth n)) := rfl

lemma corralPartialSum_add_const {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ)
    (c : ℤ) (i : Fin h) (j : Fin n) :
    corralPartialSum ρ (fun r ↦ τ r + c) i j =
      corralPartialSum ρ τ i j + (c : ZMod (barrycadeWidth n)) := by
  simp only [corralPartialSum]
  push_cast
  ring

lemma corralPartialSum_const_add {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ)
    (c : ℤ) (i : Fin h) (j : Fin n) :
    corralPartialSum ρ (fun r ↦ c + τ r) i j =
      (c : ZMod (barrycadeWidth n)) + corralPartialSum ρ τ i j := by
  simp only [corralPartialSum]
  push_cast
  ring

/-- The final cyclic partial sum of row `i` wraps back to `τ i` modulo `barrycadeWidth n`. -/
@[simp]
theorem corralPartialSum_last {h m : ℕ} (ρ : Fin h → Equiv.Perm (Fin (m + 1))) (τ : Fin h → ℤ)
    (i : Fin h) :
    corralPartialSum ρ τ i (Fin.last m) = (τ i : ZMod (barrycadeWidth (m + 1))) := by
  rw [corralPartialSum, Fin.val_last, TauCeti.prefixSum_of_le (le_refl (m + 1))]
  have hsum : ∑ k : Fin (m + 1), ((ρ i k).val + 1) = barrycadeWidth (m + 1) :=
    sum_perm_add_one_eq_barrycadeWidth (ρ i)
  rw [hsum, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- A corral `(ρ, τ)` of height `h` and order `n` is breakfree when all `h * n` cyclic partial
sums in `ZMod (barrycadeWidth n)` are pairwise distinct. -/
@[expose]
def IsBreakfreeCorral {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) : Prop :=
  Function.Injective (fun p : Fin h × Fin n ↦ corralPartialSum ρ τ p.1 p.2)

lemma isBreakfreeCorral_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) :
    IsBreakfreeCorral ρ τ =
      Function.Injective (fun p : Fin h × Fin n ↦ corralPartialSum ρ τ p.1 p.2) := rfl

@[grind =]
lemma isBreakfreeCorral_iff {h n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ} :
    IsBreakfreeCorral ρ τ ↔
      ∀ i₁ i₂ j₁ j₂, corralPartialSum ρ τ i₁ j₁ = corralPartialSum ρ τ i₂ j₂ →
        i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h _ _ _ _ heq ↦ Prod.mk.inj (h heq),
    fun h ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ Prod.ext (h i₁ i₂ j₁ j₂ heq).1 (h i₁ i₂ j₁ j₂ heq).2⟩

/-- Uniformly translating all shifts preserves the breakfree corral property. -/
theorem IsBreakfreeCorral.add_const {h n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ}
    (hρ : IsBreakfreeCorral ρ τ) (c : ℤ) :
    IsBreakfreeCorral ρ (fun i ↦ τ i + c) := by
  intro p₁ p₂ hp
  simp only [corralPartialSum_add_const, add_left_inj] at hp
  exact hρ hp

/-- Reindexing rows of a breakfree corral preserves breakfreeness. -/
theorem IsBreakfreeCorral.reindex {h h' n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ}
    (hρ : IsBreakfreeCorral ρ τ) (e : Fin h' ≃ Fin h) :
    IsBreakfreeCorral (ρ ∘ e) (τ ∘ e) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hp := hρ (a₁ := (e i₁, j₁)) (a₂ := (e i₂, j₂)) heq
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hp
  exact Prod.ext hp.1 hp.2

/-- Existence of a breakfree corral of height `h` and order `n`. -/
@[expose]
def HasBreakfreeCorral (h n : ℕ) : Prop :=
  ∃ (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ), IsBreakfreeCorral ρ τ

lemma hasBreakfreeCorral_def (h n : ℕ) :
    HasBreakfreeCorral h n =
      ∃ (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ), IsBreakfreeCorral ρ τ := rfl

@[grind =]
lemma hasBreakfreeCorral_iff (h n : ℕ) :
    HasBreakfreeCorral h n ↔
      ∃ (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ), IsBreakfreeCorral ρ τ :=
  Iff.rfl

/-- Trivial counting bound for breakfree corrals: `h * n ≤ barrycadeWidth n`. -/
theorem mul_le_barrycadeWidth_of_isBreakfreeCorral {h n : ℕ}
    {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ} (hρ : IsBreakfreeCorral ρ τ) :
    h * n ≤ barrycadeWidth n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    simpa [Fintype.card_prod, Fintype.card_fin, ZMod.card] using
      Fintype.card_le_of_injective _ hρ

/-- For `n ≥ 1`, `h * n ≤ barrycadeWidth n` is equivalent to `2 * h - 1 ≤ n`. -/
theorem mul_le_barrycadeWidth_iff {h n : ℕ} (hn : 1 ≤ n) :
    h * n ≤ barrycadeWidth n ↔ 2 * h - 1 ≤ n := by
  have hw := two_mul_barrycadeWidth n
  constructor
  · intro hle
    have h2 : n * (2 * h) ≤ n * (n + 1) := by
      calc n * (2 * h) = 2 * (h * n) := by ring
        _ ≤ 2 * barrycadeWidth n := by omega
        _ = n * (n + 1) := hw
    have hle' := Nat.le_of_mul_le_mul_left h2 hn
    omega
  · intro hle
    have h2 : 2 * (h * n) ≤ 2 * barrycadeWidth n := by
      calc 2 * (h * n) = n * (2 * h) := by ring
        _ ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
        _ = 2 * barrycadeWidth n := hw.symm
    omega

/-- Any breakfree corral of height `h` and positive order `n` satisfies `2 * h - 1 ≤ n`. -/
theorem two_mul_sub_one_le_of_isBreakfreeCorral {h n : ℕ} (hn : 1 ≤ n)
    {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ} (hρ : IsBreakfreeCorral ρ τ) :
    2 * h - 1 ≤ n :=
  (mul_le_barrycadeWidth_iff hn).mp (mul_le_barrycadeWidth_of_isBreakfreeCorral hρ)

/-- Existence of a breakfree corral of height `h` and positive order `n` implies `2 * h - 1 ≤ n`. -/
theorem two_mul_sub_one_le_of_hasBreakfreeCorral {h n : ℕ} (hn : 1 ≤ n)
    (hH : HasBreakfreeCorral h n) : 2 * h - 1 ≤ n :=
  let ⟨_, _, hρ⟩ := hH
  two_mul_sub_one_le_of_isBreakfreeCorral hn hρ

/-- A zero-height corral exists vacuously for any order `n`. -/
theorem hasBreakfreeCorral_zero (n : ℕ) : HasBreakfreeCorral 0 n :=
  ⟨Fin.elim0, Fin.elim0, fun ⟨i, _⟩ ↦ Fin.elim0 i⟩

private theorem prefixSum_perm_succ_pos {n : ℕ} (ρ : Equiv.Perm (Fin n)) (j : Fin n) :
    1 ≤ TauCeti.prefixSum (j.val + 1) (fun k ↦ (ρ k).val + 1) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hle := TauCeti.monotone_prefixSum (x := fun k : Fin n ↦ (ρ k).val + 1)
    (fun _ ↦ Nat.zero_le _) (show 1 ≤ j.val + 1 by omega)
  dsimp only at hle
  rw [TauCeti.prefixSum_succ hn, TauCeti.prefixSum_zero, zero_add] at hle
  omega

private theorem prefixSum_perm_succ_strictMono {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    StrictMono (fun j : Fin n ↦ TauCeti.prefixSum (j.val + 1) (fun k ↦ (ρ k).val + 1)) := by
  have hstep : ∀ k : ℕ, k + 1 < n →
      TauCeti.prefixSum (k + 1) (fun t ↦ (ρ t).val + 1) <
        TauCeti.prefixSum (k + 2) (fun t ↦ (ρ t).val + 1) := by
    intro k hk
    rw [TauCeti.prefixSum_succ hk]
    omega
  have hind : ∀ d k₁ : ℕ, k₁ + d < n →
      TauCeti.prefixSum (k₁ + 1) (fun t ↦ (ρ t).val + 1) ≤
        TauCeti.prefixSum (k₁ + d + 1) (fun t ↦ (ρ t).val + 1) := by
    intro d
    induction d with
    | zero => intro k₁ _; exact le_rfl
    | succ d ih =>
      intro k₁ hd
      exact (ih k₁ (by omega)).trans (Nat.le_of_lt (hstep (k₁ + d) hd))
  intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hj
  change k₁ < k₂ at hj
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj
  have hlt := hstep (k₁ + d) (by omega)
  have hle := hind d k₁ (by omega)
  have hk₂_eq : k₂ + 1 = k₁ + d + 2 := by omega
  dsimp only
  rw [hk₂_eq]
  exact lt_of_le_of_lt hle hlt

/-- A single-row corral exists for every order `n` via the identity permutation and zero shift. -/
theorem hasBreakfreeCorral_one (n : ℕ) : HasBreakfreeCorral 1 n := by
  refine ⟨fun _ ↦ Equiv.refl _, fun _ ↦ 0, ?_⟩
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
  subst hi
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have : NeZero (barrycadeWidth n) := ⟨Nat.ne_of_gt (barrycadeWidth_pos hn)⟩
  let S : Fin n → ℕ := fun j ↦ TauCeti.prefixSum (j.val + 1) (fun k : Fin n ↦ k.val + 1)
  have hSpos : ∀ j : Fin n, 1 ≤ S j := prefixSum_perm_succ_pos (Equiv.refl (Fin n))
  have hSlt_of_ne : ∀ j : Fin n, j.val + 1 < n → S j < barrycadeWidth n := fun j hj ↦
    prefixSum_perm_lt_barrycadeWidth (Equiv.refl (Fin n)) hj
  have hmod : (S j₁ : ZMod (barrycadeWidth n)) = (S j₂ : ZMod (barrycadeWidth n)) := by
    dsimp only [corralPartialSum] at heq
    change ((0 + (S j₁ : ℤ) : ℤ) : ZMod (barrycadeWidth n)) =
      ((0 + (S j₂ : ℤ) : ℤ) : ZMod (barrycadeWidth n)) at heq
    simpa only [zero_add, Int.cast_natCast] using heq
  have hval := congrArg ZMod.val hmod
  simp only [ZMod.val_natCast] at hval
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j₁.isLt) with h1 | h1 <;>
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j₂.isLt) with h2 | h2
  · have hlt1 := hSlt_of_ne j₁ h1
    have hlt2 := hSlt_of_ne j₂ h2
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    exact Prod.ext rfl ((prefixSum_perm_succ_strictMono (Equiv.refl (Fin n))).injective hval)
  · have hlt1 := hSlt_of_ne j₁ h1
    have hp1 := hSpos j₁
    have h2' : j₂.val + 1 = n := h2
    have heq2 : S j₂ = barrycadeWidth n := by
      dsimp only [S]
      rw [h2', TauCeti.prefixSum_of_le le_rfl]
      exact sum_fin_add_one_eq_barrycadeWidth n
    rw [Nat.mod_eq_of_lt hlt1, heq2, Nat.mod_self] at hval
    omega
  · have hlt2 := hSlt_of_ne j₂ h2
    have hp2 := hSpos j₂
    have h1' : j₁.val + 1 = n := h1
    have heq1 : S j₁ = barrycadeWidth n := by
      dsimp only [S]
      rw [h1', TauCeti.prefixSum_of_le le_rfl]
      exact sum_fin_add_one_eq_barrycadeWidth n
    rw [heq1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hval
    omega
  · exact Prod.ext rfl (Fin.ext (by change j₁.val = j₂.val; omega))

/-- There is no breakfree corral of height `2` and order `2`. -/
theorem not_hasBreakfreeCorral_two_two : ¬ HasBreakfreeCorral 2 2 := by
  rintro ⟨ρ, τ, hρ⟩
  have h := mul_le_barrycadeWidth_of_isBreakfreeCorral hρ
  have hw : barrycadeWidth 2 = 3 := rfl
  omega

/-- Optimal order witness at `h = 2, n = 3`: rows `(2, 3, 1)` and `(2, 1, 3)` with shifts
`(0, 1)`. -/
theorem hasBreakfreeCorral_two_three : HasBreakfreeCorral 2 3 := by
  let ρ : Fin 2 → Equiv.Perm (Fin 3) := fun i ↦ if i.val = 0 then finRotate 3 else Equiv.swap 0 1
  let τ : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 0 else 1
  let valTab : Fin 2 → Fin 3 → ZMod (barrycadeWidth 3) := fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 5
    | 0, 2 => 0
    | 1, 0 => 3
    | 1, 1 => 4
    | _, _ => 1
  have hpre₁ : ∀ σ : Equiv.Perm (Fin 3),
      TauCeti.prefixSum 1 (fun k : Fin 3 ↦ (σ k).val + 1) = (σ 0).val + 1 := fun σ ↦ by
    rw [TauCeti.prefixSum_succ (show 0 < 3 by omega), TauCeti.prefixSum_zero, zero_add]; rfl
  have hpre₂ : ∀ σ : Equiv.Perm (Fin 3),
      TauCeti.prefixSum 2 (fun k : Fin 3 ↦ (σ k).val + 1) = (σ 0).val + 1 + ((σ 1).val + 1) :=
    fun σ ↦ by rw [TauCeti.prefixSum_succ (show 1 < 3 by omega), hpre₁ σ]; rfl
  have hpre₃ : ∀ σ : Equiv.Perm (Fin 3),
      TauCeti.prefixSum 3 (fun k : Fin 3 ↦ (σ k).val + 1) =
        (σ 0).val + 1 + ((σ 1).val + 1) + ((σ 2).val + 1) :=
    fun σ ↦ by rw [TauCeti.prefixSum_succ (show 2 < 3 by omega), hpre₂ σ]; rfl
  have htab : ∀ i : Fin 2, ∀ j : Fin 3, corralPartialSum ρ τ i j = valTab i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [corralPartialSum, ρ, τ, valTab]
    · rw [hpre₁]; decide
    · rw [hpre₂]; decide
    · rw [hpre₃]; decide
    · rw [hpre₁]; decide
    · rw [hpre₂]; decide
    · rw [hpre₃]; decide
  refine ⟨ρ, τ, ?_⟩
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  rw [htab i₁ j₁, htab i₂ j₂] at heq
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    first | rfl | exact absurd heq (by decide)

end Corral

/-! ### 4. Canonical Existence Conjectures -/

section Conjectures

/-- **Breakfree Corral Conjecture**: for all positive integers `h` and `n ≥ 2 * h - 1`, there
exists a breakfree corral of height `h` and order `n`. -/
@[expose]
def CorralConjecture : Prop :=
  ∀ h n : ℕ, 1 ≤ h → 2 * h - 1 ≤ n → HasBreakfreeCorral h n

lemma corralConjecture_def :
    CorralConjecture = ∀ h n : ℕ, 1 ≤ h → 2 * h - 1 ≤ n → HasBreakfreeCorral h n :=
  rfl

@[grind =]
lemma corralConjecture_iff :
    CorralConjecture ↔ ∀ h n : ℕ, 1 ≤ h → 2 * h - 1 ≤ n → HasBreakfreeCorral h n :=
  Iff.rfl

/-- **Breakfree Barrycade Conjecture**: for all integers `h ≥ 2` and `n ≥ 2 * h - 2`, there exists
a breakfree barrycade of height `h` and order `n`. -/
@[expose]
def BarrycadeConjecture : Prop :=
  ∀ h n : ℕ, 2 ≤ h → 2 * h - 2 ≤ n → HasBreakfreeBarrycade h n

lemma barrycadeConjecture_def :
    BarrycadeConjecture = ∀ h n : ℕ, 2 ≤ h → 2 * h - 2 ≤ n → HasBreakfreeBarrycade h n :=
  rfl

@[grind =]
lemma barrycadeConjecture_iff :
    BarrycadeConjecture ↔ ∀ h n : ℕ, 2 ≤ h → 2 * h - 2 ≤ n → HasBreakfreeBarrycade h n :=
  Iff.rfl

end Conjectures

end PaperLib.Combinatorics
