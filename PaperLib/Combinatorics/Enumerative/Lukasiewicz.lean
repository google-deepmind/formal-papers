module

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Łukasiewicz Lattice Paths, Height Balance, Motzkin Paths, and Catalan Enumeration

Combinatorial theory of **Łukasiewicz paths** (`LukasiewiczPath ℓ`) of length $\ell$: step
sequences $(s_0, \dots, s_{\ell-1}) \in \mathbb{Z}^{\ell}$ with $s_i \ge -1$, nonnegative prefix
sums, and total sum $0$.

## Main declarations

- `LukasiewiczPath`, `LukasiewiczPath.prefixHeight`, `LukasiewiczPath.empty`,
  `LukasiewiczPath.horizOne`, `LukasiewiczPath.hookPath`, `LukasiewiczPath.cast`,
  `LukasiewiczPath.append`, `LukasiewiczPath.take`, `LukasiewiczPath.drop`,
  `LukasiewiczPath.nest`, `LukasiewiczPath.denest`: carrier, prefix height, extremal paths, and
  structural operations.
- `MotzkinPath`, `MotzkinPath.decompEquiv`, `card_motzkinPath`: Motzkin paths and enumeration by
  `Nat.motzkin ℓ`.
- `LukasiewiczPath.horizCountAt`, `LukasiewiczPath.upCount`, `LukasiewiczPath.downCountFrom`,
  `LukasiewiczPath.totalHorizCount`, `LukasiewiczPath.totalUpCount`,
  `LukasiewiczPath.totalDownCount`, `LukasiewiczPath.steps_lt_length`,
  `LukasiewiczPath.upCount_pred_eq_one_iff`, `LukasiewiczPath.sum_upCount_mul_eq_totalDownCount`,
  `LukasiewiczPath.sum_horizCountAt`, `LukasiewiczPath.sum_downCountFrom`: step counts, hook-path
  characterization, and height balance.
- `LukasiewiczPath.equivDyckWord`, `card_lukasiewiczPath`, `LukasiewiczPath.zeroHorizDecompEquiv`:
  Dyck-word bijection (`catalan ℓ`) and height-$0$ horizontal-step subpath decomposition.

## References

* Frédéric Chyzak, Karen Yeats, *Bijections Between Łukasiewicz Walks and Generalized Tandem
  Walks*, arXiv:1810.04117 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Łukasiewicz paths, prefix height, and extremal paths -/

/-- A **Łukasiewicz path** of length `ℓ` is a lattice path in $\mathbb{Z}^2$ from `(0, 0)` to
`(ℓ, 0)` with steps `(1, s_i)` satisfying `s_i ≥ -1` that stays above the horizontal axis. -/
@[ext]
structure LukasiewiczPath (ℓ : ℕ) where
  /-- The step sequence `(s_0, ..., s_{ℓ-1}) : Fin ℓ → ℤ`. -/
  steps : Fin ℓ → ℤ
  /-- Every step is at least `-1`. -/
  step_ge : ∀ i : Fin ℓ, -1 ≤ steps i
  /-- Every prefix sum is nonnegative. -/
  prefix_nonneg : ∀ k ≤ ℓ, 0 ≤ ∑ i : Fin ℓ, if (i : ℕ) < k then steps i else 0
  /-- The path returns to height `0` at step `ℓ`. -/
  final_zero : ∑ i : Fin ℓ, steps i = 0

namespace LukasiewiczPath

variable {ℓ ℓ₁ ℓ₂ ℓ₃ : ℕ}

instance instDecidableEq (ℓ : ℕ) : DecidableEq (LukasiewiczPath ℓ) := fun p q ↦
  decidable_of_iff (p.steps = q.steps) LukasiewiczPath.ext_iff.symm

private theorem sum_prefix_eq_total {k : ℕ} (f : Fin ℓ → ℤ) (hk : ℓ ≤ k) :
    (∑ i : Fin ℓ, if (i : ℕ) < k then f i else 0) = ∑ i : Fin ℓ, f i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

/-- The integer prefix sum of `p` after `k` steps is always nonnegative. -/
theorem prefixSum_nonneg (p : LukasiewiczPath ℓ) (k : ℕ) :
    0 ≤ ∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0 := by
  by_cases hk : k ≤ ℓ
  · exact p.prefix_nonneg k hk
  · rw [sum_prefix_eq_total p.steps (le_of_not_ge hk), p.final_zero]

/-- The **prefix height** of a Łukasiewicz path `p` after `k` steps (`0` for `k ≥ ℓ`). -/
def prefixHeight (p : LukasiewiczPath ℓ) (k : ℕ) : ℕ :=
  (∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0).toNat

/-- Unfolding formula for `LukasiewiczPath.prefixHeight`. -/
theorem prefixHeight_def (p : LukasiewiczPath ℓ) (k : ℕ) :
    p.prefixHeight k = (∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0).toNat := rfl

/-- The `ℤ`-cast of `p.prefixHeight k` equals the raw integer prefix sum. -/
theorem intCast_prefixHeight (p : LukasiewiczPath ℓ) (k : ℕ) :
    (p.prefixHeight k : ℤ) = ∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0 := by
  rw [prefixHeight_def, Int.toNat_of_nonneg (p.prefixSum_nonneg k)]

@[simp] theorem prefixHeight_zero (p : LukasiewiczPath ℓ) : p.prefixHeight 0 = 0 := by
  simp [prefixHeight_def]
theorem prefixHeight_eq_zero_of_le (p : LukasiewiczPath ℓ) {k : ℕ} (hk : ℓ ≤ k) :
    p.prefixHeight k = 0 := by
  rw [prefixHeight_def, sum_prefix_eq_total p.steps hk, p.final_zero]; rfl
@[simp] theorem prefixHeight_self (p : LukasiewiczPath ℓ) : p.prefixHeight ℓ = 0 :=
  p.prefixHeight_eq_zero_of_le le_rfl
@[simp] theorem prefixHeight_add_left (p : LukasiewiczPath ℓ) (k : ℕ) :
    p.prefixHeight (ℓ + k) = 0 := p.prefixHeight_eq_zero_of_le (Nat.le_add_right ℓ k)

private theorem sum_ite_lt_succ {m k : ℕ} (hk : k < m) {α : Type*} [AddCommMonoid α]
    (f : Fin m → α) :
    (∑ i : Fin m, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin m, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  rw [show (∑ i : Fin m, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin m, if (i : ℕ) < k then f i else 0) +
        ∑ i : Fin m, if i = ⟨k, hk⟩ then f i else 0 from by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (i : ℕ) k with h1 | h2 | h3
    · simp [h1, Nat.lt_succ_of_lt h1, Fin.ext_iff, Nat.ne_of_lt h1]
    · simp [h2, Fin.ext_iff]
    · simp [show ¬(i : ℕ) < k by omega, show ¬(i : ℕ) < k + 1 by omega, Fin.ext_iff,
        Nat.ne_of_gt h3], Finset.sum_ite_eq']; simp

private theorem sum_ite_lt_one_eq (ℓ k : ℕ) (hk : k ≤ ℓ) :
    (∑ i : Fin ℓ, if (i : ℕ) < k then (1 : ℤ) else 0) = (k : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then (1 : ℤ) else 0), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one,
    show (Finset.range ℓ).filter (· < k) = Finset.range k from by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

/-- Step recurrence for `prefixHeight` cast to `ℤ` at any index `k < ℓ`. -/
theorem intCast_prefixHeight_succ (p : LukasiewiczPath ℓ) {k : ℕ} (hk : k < ℓ) :
    (p.prefixHeight (k + 1) : ℤ) = (p.prefixHeight k : ℤ) + p.steps ⟨k, hk⟩ := by
  rw [intCast_prefixHeight, intCast_prefixHeight, sum_ite_lt_succ hk]

@[simp] theorem prefixHeight_succ (p : LukasiewiczPath ℓ) (k : ℕ) :
    (p.prefixHeight (k + 1) : ℤ) =
      (p.prefixHeight k : ℤ) + if h : k < ℓ then p.steps ⟨k, h⟩ else 0 := by
  split_ifs with hk
  · exact p.intCast_prefixHeight_succ hk
  · rw [p.prefixHeight_eq_zero_of_le (by omega), p.prefixHeight_eq_zero_of_le (by omega), add_zero]
@[simp] theorem prefixHeight_castSucc (p : LukasiewiczPath ℓ) (i : Fin ℓ) :
    p.prefixHeight (i.castSucc : ℕ) = p.prefixHeight i := rfl
theorem prefixHeight_succ_of_nonneg (p : LukasiewiczPath ℓ) {k : ℕ} (hk : k < ℓ) {j : ℕ}
    (hj : p.steps ⟨k, hk⟩ = (j : ℤ)) : p.prefixHeight (k + 1) = p.prefixHeight k + j := by
  have h := p.intCast_prefixHeight_succ hk; rw [hj] at h; exact_mod_cast h
theorem prefixHeight_succ_of_neg_one (p : LukasiewiczPath ℓ) {k : ℕ} (hk : k < ℓ)
    (hj : p.steps ⟨k, hk⟩ = -1) : p.prefixHeight (k + 1) + 1 = p.prefixHeight k := by
  have h := p.intCast_prefixHeight_succ hk; rw [hj] at h; omega
theorem one_le_prefixHeight_of_step_eq_neg_one (p : LukasiewiczPath ℓ) (i : Fin ℓ)
    (hi : p.steps i = -1) : 1 ≤ p.prefixHeight i := by
  have := p.prefixHeight_succ_of_neg_one i.isLt (by simpa using hi); omega

/-- For any `k : ℕ`, the prefix height at `k` is bounded above by `ℓ - k`. -/
theorem prefixHeight_le_sub (p : LukasiewiczPath ℓ) (k : ℕ) : p.prefixHeight k ≤ ℓ - k := by
  have h0 : (p.prefixHeight k : ℤ) +
      (∑ i : Fin ℓ, if k ≤ (i : ℕ) then p.steps i else 0) = 0 := by
    rw [p.intCast_prefixHeight k, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ ↦ by by_cases h : (i : ℕ) < k <;> simp [h]).trans
      p.final_zero
  have hcard : #{i : Fin ℓ | k ≤ (i : ℕ)} = ℓ - k := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if k ≤ i then (1 : ℕ) else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      show (Finset.range ℓ).filter (k ≤ ·) = Finset.Ico k ℓ from by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; exact and_comm,
      Nat.card_Ico]
  have hle : (∑ i : Fin ℓ, if k ≤ (i : ℕ) then (-1 : ℤ) else 0) ≤
      ∑ i : Fin ℓ, if k ≤ (i : ℕ) then p.steps i else 0 :=
    Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact p.step_ge i; exact le_rfl]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul] at hle; omega

/-- The prefix height of a Łukasiewicz path of length `ℓ` never exceeds `ℓ`. -/
theorem prefixHeight_le_length (p : LukasiewiczPath ℓ) (k : ℕ) : p.prefixHeight k ≤ ℓ :=
  (p.prefixHeight_le_sub k).trans (Nat.sub_le ℓ k)

/-- Sharp index-dependent upper bound on steps: `p.steps i ≤ ℓ - 1 - i`. -/
theorem steps_le_sub_one_sub (p : LukasiewiczPath ℓ) (i : Fin ℓ) :
    p.steps i ≤ (ℓ : ℤ) - 1 - i := by
  have h1 := p.intCast_prefixHeight_succ i.isLt; have h2 := p.prefixHeight_le_sub (i.val + 1)
  change (p.prefixHeight (i.val + 1) : ℤ) = (p.prefixHeight i : ℤ) + p.steps i at h1; omega

/-- Every step of a Łukasiewicz path of length `ℓ` is strictly less than `ℓ`. -/
theorem steps_lt_length (p : LukasiewiczPath ℓ) (i : Fin ℓ) : p.steps i < (ℓ : ℤ) := by
  have := p.steps_le_sub_one_sub i; omega

/-- Every step of a Łukasiewicz path of length `ℓ` is at most `(ℓ : ℤ) - 1`. -/
theorem steps_le_pred_length (p : LukasiewiczPath ℓ) (i : Fin ℓ) :
    p.steps i ≤ (ℓ : ℤ) - 1 := by
  have := p.steps_le_sub_one_sub i; omega

instance instFintype (ℓ : ℕ) : Fintype (LukasiewiczPath ℓ) :=
  Fintype.ofEquiv
    { s : Fin ℓ → Fin (ℓ + 2) //
      (∀ k : Fin (ℓ + 1),
        0 ≤ ∑ i : Fin ℓ, if (i : ℕ) < (k : ℕ) then ((s i : ℤ) - 1) else 0) ∧
      ∑ i : Fin ℓ, ((s i : ℤ) - 1) = 0 }
    { toFun s :=
        { steps i := (s.val i : ℤ) - 1, step_ge _ := by omega
          prefix_nonneg k hk := s.property.1 ⟨k, Nat.lt_succ_of_le hk⟩
          final_zero := s.property.2 }
      invFun p :=
        have hs (i : Fin ℓ) : (p.steps i + 1).toNat < ℓ + 2 := by
          have := p.step_ge i; have := p.steps_lt_length i; omega
        have hstep (i : Fin ℓ) : ((p.steps i + 1).toNat : ℤ) - 1 = p.steps i := by
          have := p.step_ge i; omega
        ⟨fun i ↦ ⟨(p.steps i + 1).toNat, hs i⟩,
          ⟨fun k ↦ (p.prefix_nonneg k.val (Nat.lt_succ_iff.mp k.isLt)).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> [exact (hstep i).symm; rfl]),
           (Finset.sum_congr rfl fun i _ ↦ hstep i).trans p.final_zero⟩⟩
      left_inv _ := by ext i; simp only; omega
      right_inv p := by ext i; have := p.step_ge i; simp only; omega }

/-- The unique Łukasiewicz path of length `0`. -/
def empty : LukasiewiczPath 0 where
  steps := Fin.elim0; step_ge i := Fin.elim0 i
  prefix_nonneg _ _ := by simp
  final_zero := by simp
instance instUniqueZero : Unique (LukasiewiczPath 0) :=
  ⟨⟨empty⟩, fun p ↦ by ext i; exact Fin.elim0 i⟩
@[simp] theorem prefixHeight_empty (k : ℕ) : empty.prefixHeight k = 0 := by
  simp [prefixHeight_def]

/-- The unique Łukasiewicz path of length `1`, consisting of a single horizontal step `(1, 0)`. -/
def horizOne : LukasiewiczPath 1 where
  steps _ := 0; step_ge _ := by omega
  prefix_nonneg _ _ := by simp
  final_zero := by simp
@[simp] theorem horizOne_steps (i : Fin 1) : horizOne.steps i = 0 := rfl
instance instUniqueOne : Unique (LukasiewiczPath 1) :=
  ⟨⟨horizOne⟩, fun p ↦ by
    ext i; have h := p.final_zero; rw [Fin.sum_univ_one] at h; fin_cases i; exact h⟩

private theorem hookPath_prefixSum_eq {k : ℕ} (hℓ : 0 < ℓ) (hk1 : 1 ≤ k) :
    (∑ i : Fin ℓ, if (i : ℕ) < k then
        (if (i : ℕ) = 0 then (ℓ : ℤ) - 1 else -1) else 0) =
      (ℓ : ℤ) - ∑ i : Fin ℓ, if (i : ℕ) < k then (1 : ℤ) else 0 := by
  have hk0 : 0 < k := hk1
  rw [show (∑ i : Fin ℓ, if (i : ℕ) < k then
        (if (i : ℕ) = 0 then (ℓ : ℤ) - 1 else -1) else 0) =
      (∑ i : Fin ℓ, if i = ⟨0, hℓ⟩ then (ℓ : ℤ) else 0) -
        ∑ i : Fin ℓ, if (i : ℕ) < k then (1 : ℤ) else 0 from by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : (i : ℕ) = 0
    · simp [hk0, Fin.ext_iff, hi0]
    · by_cases hik : (i : ℕ) < k <;> simp [hi0, hik, Fin.ext_iff], Finset.sum_ite_eq']; simp

/-- The **hook path** of length `ℓ ≥ 1`: an initial step `ℓ - 1` followed by `ℓ - 1` down
steps `-1`. -/
def hookPath (ℓ : ℕ) (hℓ : 0 < ℓ) : LukasiewiczPath ℓ where
  steps i := if (i : ℕ) = 0 then (ℓ : ℤ) - 1 else -1
  step_ge i := by split_ifs <;> omega
  prefix_nonneg k hk := by
    cases k with
    | zero => simp
    | succ m =>
      rw [hookPath_prefixSum_eq hℓ (Nat.succ_pos m), sum_ite_lt_one_eq ℓ (m + 1) hk]; omega
  final_zero := by
    rw [← sum_prefix_eq_total _ le_rfl, hookPath_prefixSum_eq hℓ hℓ,
      sum_ite_lt_one_eq ℓ ℓ le_rfl, sub_self]
@[simp] theorem hookPath_steps_zero (hℓ : 0 < ℓ) :
    (hookPath ℓ hℓ).steps ⟨0, hℓ⟩ = (ℓ : ℤ) - 1 := by simp [hookPath]
@[simp] theorem hookPath_steps_of_pos (hℓ : 0 < ℓ) {i : Fin ℓ} (hi : 0 < (i : ℕ)) :
    (hookPath ℓ hℓ).steps i = -1 := by simp [hookPath, Nat.ne_of_gt hi]
theorem prefixHeight_hookPath (hℓ : 0 < ℓ) {k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ ℓ) :
    (hookPath ℓ hℓ).prefixHeight k = ℓ - k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 := (hookPath ℓ hℓ).intCast_prefixHeight_succ hℓ
      have hs := hookPath_steps_zero hℓ
      simp only [prefixHeight_zero, Nat.cast_zero, zero_add, hs] at h1 ⊢; omega
    · have h1 := (hookPath ℓ hℓ).intCast_prefixHeight_succ (by omega : m < ℓ)
      rw [ih hm (by omega), hookPath_steps_of_pos hℓ hm] at h1; omega

/-! ### Structural operations: `cast`, `append`, `take`, `drop`, `nest`, `denest` -/

/-- Transport a Łukasiewicz path along an equality of lengths. -/
def cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) : LukasiewiczPath ℓ₂ where
  steps i := p.steps (i.cast h.symm)
  step_ge i := p.step_ge (i.cast h.symm)
  prefix_nonneg k hk := by subst h; exact p.prefix_nonneg k hk
  final_zero := by subst h; exact p.final_zero
@[simp] theorem cast_steps (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) (i : Fin ℓ₂) :
    (p.cast h).steps i = p.steps (i.cast h.symm) := rfl
@[simp] theorem cast_rfl (p : LukasiewiczPath ℓ) : p.cast rfl = p := by ext i; rfl
@[simp] theorem cast_cast (h₁ : ℓ₁ = ℓ₂) (h₂ : ℓ₂ = ℓ₃)
    (p : LukasiewiczPath ℓ₁) : (p.cast h₁).cast h₂ = p.cast (h₁.trans h₂) := by
  subst h₁ h₂; rfl
@[simp] theorem prefixHeight_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) (k : ℕ) :
    (p.cast h).prefixHeight k = p.prefixHeight k := by subst h; simp

/-- Concatenation of two Łukasiewicz paths. -/
def append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) :
    LukasiewiczPath (ℓ₁ + ℓ₂) where
  steps := Fin.addCases p.steps q.steps
  step_ge i := Fin.addCases (fun a ↦ by simpa using p.step_ge a)
    (fun b ↦ by simpa using q.step_ge b) i
  prefix_nonneg k _ := by
    rw [Fin.sum_univ_add]; by_cases hk1 : k ≤ ℓ₁
    · have hq : (∑ b : Fin ℓ₂, if (ℓ₁ + (b : ℕ)) < k then q.steps b else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      simpa using add_nonneg (p.prefix_nonneg k hk1) (le_of_eq hq.symm)
    · have hp : (∑ a : Fin ℓ₁, if (a : ℕ) < k then p.steps a else 0) = 0 :=
        (sum_prefix_eq_total p.steps (by omega)).trans p.final_zero
      have hq : (∑ b : Fin ℓ₂, if (ℓ₁ + (b : ℕ)) < k then q.steps b else 0) =
          ∑ b : Fin ℓ₂, if (b : ℕ) < k - ℓ₁ then q.steps b else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by
          by_cases hb : (b : ℕ) < k - ℓ₁ <;>
            simp [hb, show (ℓ₁ + (b : ℕ) < k) ↔ (b : ℕ) < k - ℓ₁ by omega]
      simpa [hp, hq] using q.prefixSum_nonneg (k - ℓ₁)
  final_zero := by rw [Fin.sum_univ_add]; simp [p.final_zero, q.final_zero]
@[simp] theorem steps_append_castAdd (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂)
    (a : Fin ℓ₁) : (p.append q).steps (Fin.castAdd ℓ₂ a) = p.steps a := by simp [append]
@[simp] theorem steps_append_natAdd (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂)
    (b : Fin ℓ₂) : (p.append q).steps (Fin.natAdd ℓ₁ b) = q.steps b := by simp [append]
private theorem cast_steps_append_left (heq : ℓ₁ + ℓ₂ = ℓ) (p : LukasiewiczPath ℓ₁)
    (q : LukasiewiczPath ℓ₂) (i : Fin ℓ) (hi : (i : ℕ) < ℓ₁) :
    ((p.append q).cast heq).steps i = p.steps ⟨i.val, hi⟩ := by
  rw [cast_steps, show i.cast heq.symm = Fin.castAdd ℓ₂ ⟨i.val, hi⟩ from rfl,
    steps_append_castAdd]
private theorem cast_steps_append_right (heq : ℓ₁ + ℓ₂ = ℓ) (p : LukasiewiczPath ℓ₁)
    (q : LukasiewiczPath ℓ₂) (i : Fin ℓ) (hi : ℓ₁ ≤ (i : ℕ)) :
    ((p.append q).cast heq).steps i = q.steps ⟨i.val - ℓ₁, by omega⟩ := by
  rw [cast_steps, show i.cast heq.symm = Fin.natAdd ℓ₁ ⟨i.val - ℓ₁, by omega⟩ from
    Fin.ext (by simp; omega), steps_append_natAdd]
theorem prefixHeight_append_of_le (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂)
    {k : ℕ} (hk : k ≤ ℓ₁) : (p.append q).prefixHeight k = p.prefixHeight k := by
  rw [prefixHeight_def, Fin.sum_univ_add]
  have hq : (∑ b : Fin ℓ₂, if (ℓ₁ + (b : ℕ)) < k then q.steps b else 0) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  simp [append, hq, prefixHeight_def]
@[simp] theorem prefixHeight_append_add (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂)
    (k : ℕ) : (p.append q).prefixHeight (ℓ₁ + k) = q.prefixHeight k := by
  suffices ((p.append q).prefixHeight (ℓ₁ + k) : ℤ) = (q.prefixHeight k : ℤ) by
    exact_mod_cast this
  rw [intCast_prefixHeight, intCast_prefixHeight, Fin.sum_univ_add]
  have hp : (∑ a : Fin ℓ₁, if (a : ℕ) < ℓ₁ + k then p.steps a else 0) = 0 :=
    (sum_prefix_eq_total p.steps (Nat.le_add_right ℓ₁ k)).trans p.final_zero
  simp [append, hp]

private theorem sum_prefix_castLE {k m : ℕ} (hk : k ≤ ℓ) (hm : m ≤ k)
    (f : Fin ℓ → ℤ) :
    (∑ i : Fin k, if (i : ℕ) < m then f (Fin.castLE hk i) else 0) =
      ∑ j : Fin ℓ, if (j : ℕ) < m then f j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  exact Finset.sum_bij (fun i _ ↦ Fin.castLE hk i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ ha ↦ Fin.ext (by simpa using congrArg Fin.val ha))
    (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le (by simpa using hj) hm⟩, by simpa using hj, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Take the prefix of length `k` of a Łukasiewicz path that returns to height `0` at `k`. -/
def take (p : LukasiewiczPath ℓ) (k : ℕ) (hk : k ≤ ℓ) (h0 : p.prefixHeight k = 0) :
    LukasiewiczPath k where
  steps i := p.steps (Fin.castLE hk i)
  step_ge i := p.step_ge (Fin.castLE hk i)
  prefix_nonneg m hm := by
    rw [sum_prefix_castLE hk hm p.steps]; exact p.prefix_nonneg m (hm.trans hk)
  final_zero := by
    rw [← sum_prefix_eq_total _ le_rfl, sum_prefix_castLE hk le_rfl p.steps,
      ← p.intCast_prefixHeight k, h0, Nat.cast_zero]
@[simp] theorem steps_take (p : LukasiewiczPath ℓ) (k : ℕ) (hk : k ≤ ℓ)
    (h0 : p.prefixHeight k = 0) (i : Fin k) :
    (p.take k hk h0).steps i = p.steps (Fin.castLE hk i) := rfl
@[simp] theorem prefixHeight_take (p : LukasiewiczPath ℓ) (k : ℕ) (hk : k ≤ ℓ)
    (h0 : p.prefixHeight k = 0) {m : ℕ} (hm : m ≤ k) :
    (p.take k hk h0).prefixHeight m = p.prefixHeight m := by
  simp only [prefixHeight_def, steps_take]; rw [sum_prefix_castLE hk hm p.steps]

private theorem sum_prefix_drop {k m : ℕ} (hk : k ≤ ℓ) (p : LukasiewiczPath ℓ)
    (h0 : p.prefixHeight k = 0) :
    (∑ i : Fin (ℓ - k), if (i : ℕ) < m then p.steps ⟨k + i.val, by omega⟩ else 0) =
      ∑ j : Fin ℓ, if (j : ℕ) < k + m then p.steps j else 0 := by
  have hsplit : (∑ j : Fin ℓ, if (j : ℕ) < k + m then p.steps j else 0) =
      (p.prefixHeight k : ℤ) +
        ∑ j : Fin ℓ, if k ≤ (j : ℕ) ∧ (j : ℕ) < k + m then p.steps j else 0 := by
    rw [p.intCast_prefixHeight k, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases h1 : (j : ℕ) < k <;> by_cases h2 : (j : ℕ) < k + m <;> simp_all; omega
  rw [hsplit, h0, Nat.cast_zero, zero_add, ← Finset.sum_filter, ← Finset.sum_filter]
  exact Finset.sum_bij (fun i _ ↦ ⟨k + i.val, by omega⟩)
    (fun _ hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    (fun _ _ _ _ ha ↦ Fin.ext (by have := congrArg Fin.val ha; dsimp at this; omega))
    (fun j hj ↦ ⟨⟨j.val - k, by simp only [Finset.mem_filter] at hj; omega⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega,
      Fin.ext (by simp only [Finset.mem_filter] at hj; dsimp; omega)⟩) (fun _ _ ↦ rfl)

/-- Take the suffix of length `ℓ - k` of a Łukasiewicz path after returning to height `0`. -/
def drop (p : LukasiewiczPath ℓ) (k : ℕ) (hk : k ≤ ℓ) (h0 : p.prefixHeight k = 0) :
    LukasiewiczPath (ℓ - k) where
  steps i := p.steps ⟨k + i.val, by omega⟩
  step_ge i := p.step_ge ⟨k + i.val, by omega⟩
  prefix_nonneg m _ := by rw [sum_prefix_drop hk p h0]; exact p.prefixSum_nonneg (k + m)
  final_zero := by
    rw [← sum_prefix_eq_total _ le_rfl, sum_prefix_drop hk p h0,
      sum_prefix_eq_total _ (by omega), p.final_zero]
@[simp] theorem steps_drop (p : LukasiewiczPath ℓ) (k : ℕ) (hk : k ≤ ℓ)
    (h0 : p.prefixHeight k = 0) (i : Fin (ℓ - k)) :
    (p.drop k hk h0).steps i = p.steps ⟨k + i.val, by omega⟩ := rfl
@[simp] theorem prefixHeight_drop (p : LukasiewiczPath ℓ) (k : ℕ) (hk : k ≤ ℓ)
    (h0 : p.prefixHeight k = 0) (m : ℕ) :
    (p.drop k hk h0).prefixHeight m = p.prefixHeight (k + m) := by
  suffices ((p.drop k hk h0).prefixHeight m : ℤ) = (p.prefixHeight (k + m) : ℤ) by
    exact_mod_cast this
  rw [intCast_prefixHeight, intCast_prefixHeight]
  simpa [steps_drop] using sum_prefix_drop (m := m) hk p h0
theorem cast_take_append_drop (p : LukasiewiczPath ℓ) (k : ℕ) (hk : k ≤ ℓ)
    (h0 : p.prefixHeight k = 0) :
    ((p.take k hk h0).append (p.drop k hk h0)).cast (Nat.add_sub_cancel' hk) = p := by
  ext i; by_cases hi : (i : ℕ) < k
  · rw [cast_steps_append_left _ _ _ i hi, steps_take]; rfl
  · rw [cast_steps_append_right _ _ _ i (not_lt.mp hi), steps_drop]; congr 1; ext; simp; omega

/-- Nest a Łukasiewicz path `q` of length `k` inside an initial `+1` step and a final `-1` step,
producing a Łukasiewicz path of length `k + 2` that stays positive on `{1, ..., k + 1}`. -/
def nest {k : ℕ} (q : LukasiewiczPath k) : LukasiewiczPath (k + 2) where
  steps i := if h0 : (i : ℕ) = 0 then 1
    else if h : (i : ℕ) ≤ k then q.steps ⟨i.val - 1, by omega⟩ else -1
  step_ge i := by split_ifs <;> [omega; exact q.step_ge _; omega]
  prefix_nonneg m hm := by
    cases m with
    | zero => simp
    | succ r =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hmid : (∑ i : Fin k, if ((i.castSucc.succ : Fin (k + 2)) : ℕ) < r + 1 then
          (if h0 : (i.castSucc.succ : ℕ) = 0 then (1 : ℤ)
            else if h : (i.castSucc.succ : ℕ) ≤ k then
              q.steps ⟨(i.castSucc.succ : ℕ) - 1, by omega⟩
            else -1) else 0) =
          ∑ i : Fin k, if (i : ℕ) < r then q.steps i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp [Fin.val_succ, Fin.val_castSucc, Nat.succ_le_of_lt i.isLt]
      rw [hmid]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, Fin.val_succ,
        Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, show ¬ k + 1 ≤ k by omega]
      by_cases hlast : r ≤ k
      · simp only [show ¬ k + 1 < r + 1 by omega, ↓reduceIte, add_zero]
        have := q.prefix_nonneg r hlast; omega
      · obtain rfl : r = k + 1 := by omega
        simp only [lt_add_iff_pos_right, Nat.zero_lt_succ, ↓reduceIte]
        rw [sum_prefix_eq_total q.steps (Nat.le_succ k), q.final_zero]; omega
  final_zero := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; simp [Fin.val_succ, Fin.val_last, q.final_zero]
@[simp] theorem steps_nest_zero {k : ℕ} (q : LukasiewiczPath k) : q.nest.steps 0 = 1 := by
  simp [nest]
@[simp] theorem steps_nest_last {k : ℕ} (q : LukasiewiczPath k) :
    q.nest.steps (Fin.last (k + 1)) = -1 := by simp [nest]
@[simp] theorem steps_nest_succ_castSucc {k : ℕ} (q : LukasiewiczPath k) (i : Fin k) :
    q.nest.steps i.castSucc.succ = q.steps i := by
  simp [nest, Fin.val_succ, Fin.val_castSucc, Nat.succ_le_of_lt i.isLt]
@[simp] theorem prefixHeight_nest_succ {k : ℕ} (q : LukasiewiczPath k) {m : ℕ} (hm : m ≤ k) :
    q.nest.prefixHeight (m + 1) = q.prefixHeight m + 1 := by
  induction m with
  | zero =>
    have h1 := q.nest.intCast_prefixHeight_succ (k := 0) (by omega)
    have h0 : q.nest.steps ⟨0, by omega⟩ = 1 := q.steps_nest_zero
    rw [prefixHeight_zero, Nat.cast_zero, zero_add, h0] at h1
    rw [prefixHeight_zero, zero_add]; exact_mod_cast h1
  | succ r ih =>
    have h1 := q.nest.intCast_prefixHeight_succ (k := r + 1) (by omega)
    have hstep : q.nest.steps ⟨r + 1, by omega⟩ = q.steps ⟨r, by omega⟩ :=
      q.steps_nest_succ_castSucc ⟨r, by omega⟩
    have h2 := q.intCast_prefixHeight_succ (k := r) (by omega)
    rw [hstep, ih (by omega)] at h1; omega

/-- Unnest a Łukasiewicz path of length `k + 2` that starts with `+1`, ends with `-1`, and stays at
height `≥ 1` on all intermediate vertices `{1, ..., k + 1}`. -/
def denest {k : ℕ} (p : LukasiewiczPath (k + 2)) (h0 : p.steps 0 = 1)
    (hlast : p.steps (Fin.last (k + 1)) = -1)
    (hpos : ∀ m, 1 ≤ m → m ≤ k + 1 → 1 ≤ p.prefixHeight m) : LukasiewiczPath k where
  steps i := p.steps i.castSucc.succ
  step_ge i := p.step_ge i.castSucc.succ
  prefix_nonneg m hm := by
    have h1 : (p.prefixHeight (m + 1) : ℤ) =
        1 + ∑ i : Fin k, if (i : ℕ) < m then p.steps i.castSucc.succ else 0 := by
      rw [intCast_prefixHeight, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]
      have hl : ¬ ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) < m + 1 := by simp; omega
      have hm_eq :
          (∑ i : Fin k, if (i.castSucc.succ : ℕ) < m + 1 then p.steps i.castSucc.succ else 0) =
            ∑ i : Fin k, if (i : ℕ) < m then p.steps i.castSucc.succ else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_castSucc]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, h0, hl, add_zero, hm_eq]
    have hge := hpos (m + 1) (by omega) (by omega); omega
  final_zero := by
    have hfull := p.final_zero
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, h0, hlast] at hfull; omega
@[simp] theorem steps_denest {k : ℕ} (p : LukasiewiczPath (k + 2)) (h0 : p.steps 0 = 1)
    (hlast : p.steps (Fin.last (k + 1)) = -1)
    (hpos : ∀ m, 1 ≤ m → m ≤ k + 1 → 1 ≤ p.prefixHeight m) (i : Fin k) :
    (p.denest h0 hlast hpos).steps i = p.steps i.castSucc.succ := rfl
@[simp] theorem nest_denest {k : ℕ} (p : LukasiewiczPath (k + 2)) (h0 : p.steps 0 = 1)
    (hlast : p.steps (Fin.last (k + 1)) = -1)
    (hpos : ∀ m, 1 ≤ m → m ≤ k + 1 → 1 ≤ p.prefixHeight m) :
    (p.denest h0 hlast hpos).nest = p := by
  ext i; rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [show i = 0 from Fin.ext hi0, steps_nest_zero, h0]
  · by_cases hik : (i : ℕ) ≤ k
    · rw [show i = (⟨i.val - 1, by omega⟩ : Fin k).castSucc.succ from by ext; simp; omega,
        steps_nest_succ_castSucc, steps_denest]
    · rw [show i = Fin.last (k + 1) from by ext; have := i.isLt; simp; omega,
        steps_nest_last, hlast]
@[simp] theorem denest_nest {k : ℕ} (q : LukasiewiczPath k) :
    q.nest.denest (steps_nest_zero q) (steps_nest_last q)
      (fun m hm1 hm2 ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
        rw [prefixHeight_nest_succ q (by omega)]; omega) = q := by ext i; simp

end LukasiewiczPath

/-! ### Motzkin paths and Motzkin enumeration -/

/-- A **Motzkin path** of length `ℓ` is a Łukasiewicz path whose steps are at most `1`, i.e.,
taking values in `{-1, 0, 1}`. -/
abbrev MotzkinPath (ℓ : ℕ) : Type :=
  { p : LukasiewiczPath ℓ // ∀ i : Fin ℓ, p.steps i ≤ 1 }

namespace MotzkinPath
open LukasiewiczPath hiding ext

@[ext] theorem ext {ℓ : ℕ} {p q : MotzkinPath ℓ} (h : p.val = q.val) : p = q := Subtype.ext h
private theorem intCast_prefixHeight_one {n : ℕ} (p : LukasiewiczPath (n + 2)) :
    (p.prefixHeight 1 : ℤ) = p.steps 0 := by
  have h := p.intCast_prefixHeight_succ (k := 0) (by omega)
  change (p.prefixHeight 1 : ℤ) = (p.prefixHeight 0 : ℤ) + p.steps 0 at h
  simpa only [prefixHeight_zero, Nat.cast_zero, zero_add] using h
/-- Index `k` such that `k + 2` is the first return of `p` to height `0`. -/
noncomputable def firstReturn {n : ℕ} (p : LukasiewiczPath (n + 2)) : Fin (n + 1) :=
  (Finset.univ.filter fun k : Fin (n + 1) ↦ p.prefixHeight (k.val + 2) = 0).min'
    ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
/-- A Łukasiewicz path returns to height `0` at `(firstReturn p).val + 2`. -/
theorem firstReturn_spec {n : ℕ} (p : LukasiewiczPath (n + 2)) :
    p.prefixHeight ((firstReturn p).val + 2) = 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun k : Fin (n + 1) ↦ p.prefixHeight (k.val + 2) = 0) _)).2
/-- Minimality of `firstReturn`. -/
theorem firstReturn_le {n : ℕ} (p : LukasiewiczPath (n + 2)) {j : Fin (n + 1)}
    (hj : p.prefixHeight (j.val + 2) = 0) : firstReturn p ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
/-- A path starting with `+1` stays at height `≥ 1` strictly before `firstReturn`. -/
theorem firstReturn_pos {n : ℕ} (p : LukasiewiczPath (n + 2)) (hstep0 : p.steps 0 = 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ (firstReturn p).val + 1) : 1 ≤ p.prefixHeight m := by
  rcases eq_or_lt_of_le hm1 with rfl | hmgt
  · have := intCast_prefixHeight_one p; omega
  · by_contra hzero
    have : (firstReturn p).val ≤ m - 2 := firstReturn_le p (j := ⟨m - 2, by omega⟩) (by
      simpa [show m - 2 + 2 = m by omega] using show p.prefixHeight m = 0 by omega)
    omega

/-- First-return decomposition equivalence for Motzkin paths of length `n + 2`:
either the first step is horizontal (`0`), leaving a Motzkin path of length `n + 1`, or the first
step is `+1` and returns to height `0` for the first time at step `k + 2` (`0 ≤ k ≤ n`), leaving
a nested Motzkin path of length `k` and a trailing Motzkin path of length `n - k`. -/
noncomputable def decompEquiv (n : ℕ) :
    MotzkinPath (n + 2) ≃
      MotzkinPath (n + 1) ⊕ Σ k : Fin (n + 1), MotzkinPath k × MotzkinPath (n - k) where
  toFun p :=
    if h0 : p.val.steps 0 = 0 then
      have hp1 : p.val.prefixHeight 1 = 0 := by have := intCast_prefixHeight_one p.val; omega
      Sum.inl ⟨(p.val.drop 1 (by omega) hp1).cast (by omega), fun _ ↦ p.property _⟩
    else
      let k := firstReturn p.val; have hk_ret := firstReturn_spec p.val
      let pt := p.val.take (k.val + 2) (by omega) hk_ret
      have hstep0 : p.val.steps 0 = 1 := by
        have := intCast_prefixHeight_one p.val; have := p.property 0; omega
      have htake_pos : ∀ m, 1 ≤ m → m ≤ k.val + 1 → 1 ≤ pt.prefixHeight m :=
        fun m h1 h2 ↦ by
          rw [prefixHeight_take _ _ _ _ (by omega)]; exact firstReturn_pos p.val hstep0 h1 h2
      have htake0 : pt.steps 0 = 1 := by simpa [pt, steps_take] using hstep0
      have htake_last : pt.steps (Fin.last (k.val + 1)) = -1 := by
        have hsucc := pt.intCast_prefixHeight_succ (k := k.val + 1) (by omega)
        have h1 : pt.prefixHeight (k.val + 2) = 0 := prefixHeight_self _
        have h2 := htake_pos (k.val + 1) (by omega) le_rfl
        have hge := pt.step_ge (Fin.last (k.val + 1))
        rw [h1, Nat.cast_zero, show (⟨k.val + 1, by omega⟩ : Fin (k.val + 2)) =
          Fin.last (k.val + 1) from rfl] at hsucc; omega
      Sum.inr ⟨k, ⟨pt.denest htake0 htake_last htake_pos, fun _ ↦ p.property _⟩,
        ⟨(p.val.drop (k.val + 2) (by omega) hk_ret).cast (by omega), fun _ ↦ p.property _⟩⟩
  invFun
    | Sum.inl q =>
      ⟨(horizOne.append q.val).cast (by omega), fun i ↦ by
        rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
        · rw [cast_steps_append_left _ _ _ i (by omega)]; simp
        · rw [cast_steps_append_right _ _ _ i hipos]; exact q.property _⟩
    | Sum.inr ⟨k, q₁, q₂⟩ =>
      ⟨((q₁.val.nest).append q₂.val).cast (by omega), fun i ↦ by
        by_cases hlt : (i : ℕ) < k.val + 2
        · rw [cast_steps_append_left _ _ _ i hlt]
          rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
          · rw [show (⟨i.val, hlt⟩ : Fin (k.val + 2)) = 0 from Fin.ext hi0, steps_nest_zero]
          · by_cases hik : i.val ≤ k.val
            · rw [show (⟨i.val, hlt⟩ : Fin (k.val + 2)) =
                (⟨i.val - 1, by omega⟩ : Fin k.val).castSucc.succ from Fin.ext (by simp; omega),
                steps_nest_succ_castSucc]; exact q₁.property _
            · rw [show (⟨i.val, hlt⟩ : Fin (k.val + 2)) = Fin.last (k.val + 1) from
                Fin.ext (by simp; omega), steps_nest_last]; omega
        · rw [cast_steps_append_right _ _ _ i (not_lt.mp hlt)]; exact q₂.property _⟩
  left_inv p := by
    dsimp only; split_ifs with h0
    · ext i; rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · rw [cast_steps_append_left _ _ _ i (by omega), horizOne_steps,
          show i = 0 from Fin.ext hi0, h0]
      · rw [cast_steps_append_right _ _ _ i hipos, cast_steps, steps_drop]
        congr 1; ext; simp; omega
    · ext i; by_cases hlt : (i : ℕ) < (firstReturn p.val).val + 2
      · rw [cast_steps_append_left _ _ _ i hlt, nest_denest, steps_take]; rfl
      · rw [cast_steps_append_right _ _ _ i (not_lt.mp hlt), cast_steps, steps_drop]
        congr 1; ext; simp only [Fin.val_cast]; omega
  right_inv x := by
    rcases x with q | ⟨k, q₁, q₂⟩ <;> dsimp only
    · have h0 : ((horizOne.append q.val).cast (by omega : 1 + (n + 1) = n + 2)).steps 0 = 0 := by
        rw [cast_steps_append_left (by omega : 1 + (n + 1) = n + 2) _ _ 0 (by simp), horizOne_steps]
      split_ifs with hne
      · refine congrArg Sum.inl ?_; ext i
        rw [cast_steps, steps_drop, cast_steps_append_right (by omega : 1 + (n + 1) = n + 2)
          horizOne q.val _ (by dsimp; omega)]
        congr 1; ext; simp
      · exact False.elim (hne h0)
    · have heq : (k.val + 2) + (n - k.val) = n + 2 := by omega
      let p := ((q₁.val.nest).append q₂.val).cast heq
      have h0 : p.steps 0 ≠ 0 := by
        rw [cast_steps_append_left heq _ _ 0 (by simp),
          show (⟨(0 : Fin (n + 2)).val, by simp⟩ : Fin (k.val + 2)) = 0 from rfl, steps_nest_zero]
        omega
      split_ifs with heq0
      · exact False.elim (h0 heq0)
      · have hk_min : firstReturn p = k := by
          refine le_antisymm (firstReturn_le p ?_) ?_
          · simp only [p, prefixHeight_cast]; rw [prefixHeight_append_of_le _ _ le_rfl]
            exact q₁.val.nest.prefixHeight_self
          · by_contra hlt; let r := firstReturn p; have hlt' : r.val < k.val := not_le.mp hlt
            have hmem : p.prefixHeight (r.val + 2) = 0 := firstReturn_spec p
            simp only [p, prefixHeight_cast] at hmem
            rw [prefixHeight_append_of_le _ _ (by omega), show r.val + 2 = (r.val + 1) + 1 by omega,
              prefixHeight_nest_succ q₁.val (by omega)] at hmem; omega
        refine congrArg Sum.inr ?_
        suffices ∀ (k' : Fin (n + 1)) (_ : k' = k) (hret : p.prefixHeight (k'.val + 2) = 0)
            (h0' : (p.take (k'.val + 2) (by omega) hret).steps 0 = 1)
            (hlast : (p.take (k'.val + 2) (by omega) hret).steps (Fin.last (k'.val + 1)) = -1)
            (hpos : ∀ m, 1 ≤ m → m ≤ k'.val + 1 →
              1 ≤ (p.take (k'.val + 2) (by omega) hret).prefixHeight m)
            (hq₁ : ∀ i,
              ((p.take (k'.val + 2) (by omega) hret).denest h0' hlast hpos).steps i ≤ 1)
            (hq₂ : ∀ i, ((p.drop (k'.val + 2) (by omega) hret).cast (by omega)).steps i ≤ 1),
            (⟨k', (⟨(p.take (k'.val + 2) (by omega) hret).denest h0' hlast hpos, hq₁⟩,
              ⟨(p.drop (k'.val + 2) (by omega) hret).cast (by omega), hq₂⟩)⟩ :
              Σ j : Fin (n + 1), MotzkinPath j × MotzkinPath (n - j)) = ⟨k, (q₁, q₂)⟩ from
          this (firstReturn p) hk_min _ _ _ _ _ _
        rintro k' rfl _ _ _ _ _ _; congr 1; refine Prod.ext ?_ ?_
        · ext i; rw [steps_denest, steps_take, cast_steps_append_left heq _ _ _ (by simp)]
          exact q₁.val.steps_nest_succ_castSucc i
        · ext i
          rw [cast_steps, steps_drop, cast_steps_append_right heq _ _ _ (by dsimp; omega)]
          congr 1; ext; dsimp; omega

end MotzkinPath

/-- The number of Motzkin paths of length `ℓ` equals `Nat.motzkin ℓ`. -/
theorem card_motzkinPath (ℓ : ℕ) : Fintype.card (MotzkinPath ℓ) = Nat.motzkin ℓ := by
  refine Nat.eq_motzkin_of_rec (f := fun m ↦ Fintype.card (MotzkinPath m))
    ?_ ?_ (fun n ↦ ?_) ℓ
  · have : Unique (MotzkinPath 0) :=
      ⟨⟨⟨LukasiewiczPath.empty, fun i ↦ Fin.elim0 i⟩⟩,
        fun p ↦ MotzkinPath.ext (Subsingleton.elim p.val _)⟩
    exact Fintype.card_unique
  · have : Unique (MotzkinPath 1) :=
      ⟨⟨⟨LukasiewiczPath.horizOne, fun _ ↦ by simp⟩⟩,
        fun p ↦ MotzkinPath.ext (Subsingleton.elim p.val _)⟩
    exact Fintype.card_unique
  · rw [Fintype.card_congr (MotzkinPath.decompEquiv n), Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_prod]
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ Fintype.card (MotzkinPath k) * Fintype.card (MotzkinPath (n - k)))]

/-! ### Step counts, maximal-jump characterization, and height balance -/

namespace LukasiewiczPath

variable {ℓ ℓ₁ ℓ₂ : ℕ}

/-- Number of horizontal steps `(1, 0)` of `p` starting at height `h`. -/
def horizCountAt (p : LukasiewiczPath ℓ) (h : ℕ) : ℕ :=
  #{i : Fin ℓ | p.prefixHeight i = h ∧ p.steps i = 0}
theorem horizCountAt_def (p : LukasiewiczPath ℓ) (h : ℕ) :
    p.horizCountAt h = #{i : Fin ℓ | p.prefixHeight i = h ∧ p.steps i = 0} := rfl

/-- Number of steps of `p` equal to `j` (for `j = 0`, horizontal; for `j ≥ 1`, up steps). -/
def upCount (p : LukasiewiczPath ℓ) (j : ℕ) : ℕ := #{i : Fin ℓ | p.steps i = (j : ℤ)}
theorem upCount_def (p : LukasiewiczPath ℓ) (j : ℕ) :
    p.upCount j = #{i : Fin ℓ | p.steps i = (j : ℤ)} := rfl

/-- Number of down steps `(1, -1)` of `p` starting from height `h`. -/
def downCountFrom (p : LukasiewiczPath ℓ) (h : ℕ) : ℕ :=
  #{i : Fin ℓ | p.prefixHeight i = h ∧ p.steps i = -1}
theorem downCountFrom_def (p : LukasiewiczPath ℓ) (h : ℕ) :
    p.downCountFrom h = #{i : Fin ℓ | p.prefixHeight i = h ∧ p.steps i = -1} := rfl
/-- Total number of horizontal steps (`steps i = 0`) in `p`. -/
def totalHorizCount (p : LukasiewiczPath ℓ) : ℕ := #{i : Fin ℓ | p.steps i = 0}
theorem totalHorizCount_def (p : LukasiewiczPath ℓ) :
    p.totalHorizCount = #{i : Fin ℓ | p.steps i = 0} := rfl
theorem totalHorizCount_eq_upCount_zero (p : LukasiewiczPath ℓ) :
    p.totalHorizCount = p.upCount 0 := rfl
/-- Total number of strict up steps (`steps i ≥ 1`) in `p`. -/
def totalUpCount (p : LukasiewiczPath ℓ) : ℕ := #{i : Fin ℓ | 1 ≤ p.steps i}
theorem totalUpCount_def (p : LukasiewiczPath ℓ) :
    p.totalUpCount = #{i : Fin ℓ | 1 ≤ p.steps i} := rfl
/-- Total number of down steps (`steps i = -1`) in `p`. -/
def totalDownCount (p : LukasiewiczPath ℓ) : ℕ := #{i : Fin ℓ | p.steps i = -1}
theorem totalDownCount_def (p : LukasiewiczPath ℓ) :
    p.totalDownCount = #{i : Fin ℓ | p.steps i = -1} := rfl
@[simp] theorem horizCountAt_empty (h : ℕ) : empty.horizCountAt h = 0 := rfl
@[simp] theorem upCount_empty (j : ℕ) : empty.upCount j = 0 := rfl
@[simp] theorem downCountFrom_empty (h : ℕ) : empty.downCountFrom h = 0 := rfl
@[simp] theorem totalHorizCount_empty : empty.totalHorizCount = 0 := rfl
@[simp] theorem totalUpCount_empty : empty.totalUpCount = 0 := rfl
@[simp] theorem totalDownCount_empty : empty.totalDownCount = 0 := rfl
@[simp] theorem horizCountAt_horizOne (h : ℕ) :
    horizOne.horizCountAt h = if h = 0 then 1 else 0 := by
  rw [horizCountAt_def, Finset.card_filter, Fin.sum_univ_one]
  by_cases hh : h = 0 <;> simp [hh, eq_comm]
@[simp] theorem upCount_horizOne (j : ℕ) : horizOne.upCount j = if j = 0 then 1 else 0 := by
  rw [upCount_def, Finset.card_filter, Fin.sum_univ_one, horizOne_steps]
  by_cases hj : j = 0 <;> simp [hj, eq_comm]
@[simp] theorem downCountFrom_horizOne (h : ℕ) : horizOne.downCountFrom h = 0 := by
  simp [downCountFrom_def]
@[simp] theorem totalHorizCount_horizOne : horizOne.totalHorizCount = 1 := by
  simp [totalHorizCount_def]
@[simp] theorem totalUpCount_horizOne : horizOne.totalUpCount = 0 := by simp [totalUpCount_def]
@[simp] theorem totalDownCount_horizOne : horizOne.totalDownCount = 0 := by
  simp [totalDownCount_def]
@[simp] theorem horizCountAt_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) (k : ℕ) :
    (p.cast h).horizCountAt k = p.horizCountAt k := by subst h; rfl
@[simp] theorem upCount_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) (j : ℕ) :
    (p.cast h).upCount j = p.upCount j := by subst h; rfl
@[simp] theorem downCountFrom_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) (k : ℕ) :
    (p.cast h).downCountFrom k = p.downCountFrom k := by subst h; rfl
@[simp] theorem totalHorizCount_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) :
    (p.cast h).totalHorizCount = p.totalHorizCount := by subst h; rfl
@[simp] theorem totalUpCount_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) :
    (p.cast h).totalUpCount = p.totalUpCount := by subst h; rfl
@[simp] theorem totalDownCount_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) :
    (p.cast h).totalDownCount = p.totalDownCount := by subst h; rfl
private theorem card_filter_append (P : Fin (ℓ₁ + ℓ₂) → Prop) (P₁ : Fin ℓ₁ → Prop)
    (P₂ : Fin ℓ₂ → Prop) [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂]
    (h₁ : ∀ a, P (Fin.castAdd ℓ₂ a) ↔ P₁ a)
    (h₂ : ∀ b, P (Fin.natAdd ℓ₁ b) ↔ P₂ b) :
    #{i | P i} = #{a | P₁ a} + #{b | P₂ b} := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ by simp [h₁ a])
    (Finset.sum_congr rfl fun b _ ↦ by simp [h₂ b])
@[simp] theorem horizCountAt_append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂)
    (h : ℕ) : (p.append q).horizCountAt h = p.horizCountAt h + q.horizCountAt h :=
  card_filter_append _ _ _
    (fun a ↦ by simp [prefixHeight_append_of_le p q a.isLt.le]) (fun _ ↦ by simp)
@[simp] theorem upCount_append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) (j : ℕ) :
    (p.append q).upCount j = p.upCount j + q.upCount j :=
  card_filter_append _ _ _ (fun _ ↦ by simp) (fun _ ↦ by simp)
@[simp] theorem downCountFrom_append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂)
    (h : ℕ) : (p.append q).downCountFrom h = p.downCountFrom h + q.downCountFrom h :=
  card_filter_append _ _ _
    (fun a ↦ by simp [prefixHeight_append_of_le p q a.isLt.le]) (fun _ ↦ by simp)
@[simp] theorem totalHorizCount_append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) :
    (p.append q).totalHorizCount = p.totalHorizCount + q.totalHorizCount :=
  card_filter_append _ _ _ (fun _ ↦ by simp) (fun _ ↦ by simp)
@[simp] theorem totalUpCount_append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) :
    (p.append q).totalUpCount = p.totalUpCount + q.totalUpCount :=
  card_filter_append _ _ _ (fun _ ↦ by simp) (fun _ ↦ by simp)
@[simp] theorem totalDownCount_append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) :
    (p.append q).totalDownCount = p.totalDownCount + q.totalDownCount :=
  card_filter_append _ _ _ (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- For `j ≥ ℓ`, a Łukasiewicz path of length `ℓ` has no step equal to `j`. -/
theorem upCount_eq_zero_of_le (p : LukasiewiczPath ℓ) {j : ℕ} (hj : ℓ ≤ j) :
    p.upCount j = 0 := by
  rw [upCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ _; have := p.steps_lt_length i; omega
private theorem sum_card_filter_fiber {s : Finset ℕ} {P : Fin ℓ → Prop}
    [DecidablePred P] (f : Fin ℓ → ℕ) (hmem : ∀ i, P i → f i ∈ s) :
    ∑ x ∈ s, #{i : Fin ℓ | f i = x ∧ P i} = #{i : Fin ℓ | P i} := by
  simp only [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : P i
  · simp only [h, and_true, ↓reduceIte]
    rw [show (∑ x ∈ s, if f i = x then 1 else 0) = ∑ x ∈ s, if x = f i then 1 else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]]; simp [hmem i h]
  · simp [h]
/-- Every Łukasiewicz path partitions its `ℓ` steps into horizontal, up, and down steps. -/
theorem totalHorizCount_add_totalUpCount_add_totalDownCount (p : LukasiewiczPath ℓ) :
    p.totalHorizCount + p.totalUpCount + p.totalDownCount = ℓ := by
  simp only [totalHorizCount_def, totalUpCount_def, totalDownCount_def, Finset.card_filter,
    ← Finset.sum_add_distrib]
  trans ∑ _i : Fin ℓ, 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; have := p.step_ge i
    rcases lt_trichotomy (p.steps i) 0 with h | h | h
    · simp [show p.steps i = -1 by omega]
    · simp [h]
    · simp [show 1 ≤ p.steps i by omega, show p.steps i ≠ 0 by omega,
        show p.steps i ≠ -1 by omega]
  · simp
/-- No horizontal step of a Łukasiewicz path of length `ℓ` starts at height `≥ ℓ`. -/
theorem horizCountAt_eq_zero_of_le (p : LukasiewiczPath ℓ) {h : ℕ} (hh : ℓ ≤ h) :
    p.horizCountAt h = 0 := by
  rw [horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨hht, hs⟩
  have h1 := p.prefixHeight_succ_of_nonneg i.isLt (j := 0) (by simpa using hs)
  have h2 := p.prefixHeight_le_sub (i.val + 1); omega
/-- Summing `horizCountAt h` over `0 ≤ h < ℓ` recovers `totalHorizCount`. -/
theorem sum_horizCountAt (p : LukasiewiczPath ℓ) :
    ∑ h ∈ Finset.range ℓ, p.horizCountAt h = p.totalHorizCount :=
  sum_card_filter_fiber (fun i ↦ p.prefixHeight i) fun i hs ↦ by
    have h1 := p.prefixHeight_succ_of_nonneg i.isLt (j := 0) (by simpa using hs)
    have h2 := p.prefixHeight_le_sub (i.val + 1); exact Finset.mem_range.mpr (by omega)
/-- The hook path of length `ℓ ≥ 1` has exactly one step of size `ℓ - 1`. -/
theorem upCount_hookPath_pred (hℓ : 0 < ℓ) : (hookPath ℓ hℓ).upCount (ℓ - 1) = 1 := by
  rw [upCount_def, show (Finset.univ.filter fun i : Fin ℓ ↦
      (hookPath ℓ hℓ).steps i = ((ℓ - 1 : ℕ) : ℤ)) = {⟨0, hℓ⟩} from by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hi ↦ by_contra fun hne ↦ ?_, by rintro rfl; rw [hookPath_steps_zero]; omega⟩
    rw [hookPath_steps_of_pos hℓ (Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv))] at hi; omega,
    Finset.card_singleton]
/-- For `ℓ ≥ 2` and `j ≠ ℓ - 1`, the hook path of length `ℓ` has no step of size `j`. -/
theorem upCount_hookPath_ne (hℓ : 2 ≤ ℓ) {j : ℕ} (hj : j ≠ ℓ - 1) :
    (hookPath ℓ (by omega)).upCount j = 0 := by
  rw [upCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ hstep
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hookPath_steps_zero] at hstep; omega
  · rw [hookPath_steps_of_pos (by omega) hipos] at hstep; omega
/-- For `1 ≤ h ≤ ℓ - 1`, the hook path of length `ℓ` has one down step from height `h`. -/
theorem downCountFrom_hookPath_of_mem (hℓ : 0 < ℓ) {h : ℕ} (hh1 : 1 ≤ h)
    (hh2 : h ≤ ℓ - 1) : (hookPath ℓ hℓ).downCountFrom h = 1 := by
  rw [downCountFrom_def, show (Finset.univ.filter fun i : Fin ℓ ↦
      (hookPath ℓ hℓ).prefixHeight i = h ∧ (hookPath ℓ hℓ).steps i = -1) =
      {⟨ℓ - h, by omega⟩} from by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hht, _⟩ ↦ ?_, by
      rintro rfl; have hpos : 0 < ℓ - h := by omega
      have := prefixHeight_hookPath hℓ hpos (by omega)
      exact ⟨by dsimp; omega, hookPath_steps_of_pos hℓ hpos⟩⟩
    have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun hv ↦ by
      rw [hv, prefixHeight_zero] at hht; omega
    rw [prefixHeight_hookPath hℓ hipos i.isLt.le] at hht; exact Fin.ext (by dsimp; omega),
    Finset.card_singleton]
/-- For `h = 0` or `h ≥ ℓ`, the hook path of length `ℓ ≥ 1` has no down step from `h`. -/
theorem downCountFrom_hookPath_of_not_mem (hℓ : 0 < ℓ) {h : ℕ} (hh : h = 0 ∨ ℓ ≤ h) :
    (hookPath ℓ hℓ).downCountFrom h = 0 := by
  rw [downCountFrom_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨hht, hstep⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [show i = ⟨0, hℓ⟩ from Fin.ext hi0, hookPath_steps_zero] at hstep; omega
  · rw [prefixHeight_hookPath hℓ hipos i.isLt.le] at hht; omega
/-- For `ℓ ≥ 2`, the hook path of length `ℓ` has no horizontal steps at any height. -/
theorem horizCountAt_hookPath (hℓ : 2 ≤ ℓ) (h : ℕ) :
    (hookPath ℓ (by omega)).horizCountAt h = 0 := by
  rw [horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨_, hstep⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hookPath_steps_zero] at hstep; omega
  · rw [hookPath_steps_of_pos (by omega) hipos] at hstep; omega
/-- Among Łukasiewicz paths of length `ℓ ≥ 1`, `hookPath ℓ hℓ` is the unique path with a
step of size `ℓ - 1`. -/
theorem upCount_pred_ne_zero_iff (hℓ : 0 < ℓ) (p : LukasiewiczPath ℓ) :
    p.upCount (ℓ - 1) ≠ 0 ↔ p = hookPath ℓ hℓ := by
  constructor
  · intro hne; rw [upCount_def, Finset.card_ne_zero] at hne; obtain ⟨i, hi⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hle := p.steps_le_sub_one_sub i; have hi0 : (i : ℕ) = 0 := by omega
    have hs0 : p.steps ⟨0, hℓ⟩ = (ℓ : ℤ) - 1 := by
      rw [show (⟨0, hℓ⟩ : Fin ℓ) = i from (Fin.ext hi0).symm, hi]; omega
    let e0 : Fin ℓ := ⟨0, hℓ⟩
    have hsum_erase : (∑ j ∈ Finset.univ.erase e0, (p.steps j + 1)) = 0 := by
      have := Finset.add_sum_erase Finset.univ p.steps (Finset.mem_univ e0)
      rw [p.final_zero, hs0, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul] at *; omega
    have hneg : ∀ j ∈ Finset.univ.erase e0, p.steps j = -1 := fun j hj ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by have := p.step_ge x; omega).mp
        hsum_erase j hj
      omega
    ext j; rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · rw [show j = e0 from Fin.ext hj0, hs0, hookPath_steps_zero]
    · exact (hneg j (Finset.mem_erase.mpr ⟨fun h ↦ Nat.ne_of_gt hjpos (congrArg Fin.val h),
        Finset.mem_univ _⟩)).trans (hookPath_steps_of_pos hℓ hjpos).symm
  · rintro rfl; rw [upCount_hookPath_pred hℓ]; exact one_ne_zero
/-- A Łukasiewicz path of length `ℓ ≥ 1` has `upCount (ℓ - 1) = 1` if and only if it is
`hookPath ℓ hℓ`. -/
theorem upCount_pred_eq_one_iff (hℓ : 0 < ℓ) (p : LukasiewiczPath ℓ) :
    p.upCount (ℓ - 1) = 1 ↔ p = hookPath ℓ hℓ :=
  ⟨fun h ↦ (p.upCount_pred_ne_zero_iff hℓ).mp (by omega),
    fun h ↦ h ▸ upCount_hookPath_pred hℓ⟩
/-- Total number of strict up steps equals the sum of `upCount j` over `1 ≤ j ≤ ℓ`. -/
theorem totalUpCount_eq_sum_upCount (p : LukasiewiczPath ℓ) :
    p.totalUpCount = ∑ j ∈ Finset.Icc 1 ℓ, p.upCount j := by
  have h := sum_card_filter_fiber (s := Finset.Icc 1 ℓ) (P := fun i : Fin ℓ ↦ 1 ≤ p.steps i)
    (fun i ↦ (p.steps i).toNat) fun i h1 ↦ by
      have := p.steps_lt_length i; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [totalUpCount_def, ← h]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  rw [upCount_def]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
/-- **Up-down step balance**: for every Łukasiewicz path `p` of length `ℓ`,
`∑ j ∈ Icc 1 ℓ, j * p.upCount j = p.totalDownCount`. -/
theorem sum_upCount_mul_eq_totalDownCount (p : LukasiewiczPath ℓ) :
    ∑ j ∈ Finset.Icc 1 ℓ, j * p.upCount j = p.totalDownCount := by
  suffices (∑ j ∈ Icc 1 ℓ, (j : ℤ) * (p.upCount j : ℤ)) = (p.totalDownCount : ℤ) by
    exact_mod_cast this
  have hsteps : (∑ i : Fin ℓ, p.steps i) =
      (∑ i : Fin ℓ, ∑ j ∈ Icc 1 ℓ, if p.steps i = (j : ℤ) then (j : ℤ) else 0) -
        ∑ i : Fin ℓ, if p.steps i = -1 then (1 : ℤ) else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hge := p.step_ge i; have hlt := p.steps_lt_length i
    rcases le_or_gt (p.steps i) 0 with hle | hpos
    · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := (Finset.mem_Icc.mp hj).1; omega]
      split_ifs <;> omega
    · have hk : (p.steps i).toNat ∈ Icc 1 ℓ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [show (∑ j ∈ Icc 1 ℓ, if p.steps i = (j : ℤ) then (j : ℤ) else 0) =
          ∑ j ∈ Icc 1 ℓ, if j = (p.steps i).toNat then p.steps i else 0 from
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j = (p.steps i).toNat
          · subst hj; rw [show ((p.steps i).toNat : ℤ) = p.steps i by omega]; simp
          · simp [hj, show p.steps i ≠ (j : ℤ) by omega]]
      simp [hk, show p.steps i ≠ -1 by omega]
  have hup :
      (∑ i : Fin ℓ, ∑ j ∈ Icc 1 ℓ, if p.steps i = (j : ℤ) then (j : ℤ) else 0) =
        ∑ j ∈ Icc 1 ℓ, (j : ℤ) * (p.upCount j : ℤ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [upCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hdown :
      (∑ i : Fin ℓ, if p.steps i = -1 then (1 : ℤ) else 0) = (p.totalDownCount : ℤ) := by
    rw [totalDownCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [p.final_zero, hup, hdown] at hsteps; omega
/-- No down step of a Łukasiewicz path starts at height `0`. -/
theorem downCountFrom_zero (p : LukasiewiczPath ℓ) : p.downCountFrom 0 = 0 := by
  rw [downCountFrom_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨_, hstep⟩; have := p.one_le_prefixHeight_of_step_eq_neg_one i hstep; omega
/-- No down step of a Łukasiewicz path of length `ℓ` starts at height `> ℓ`. -/
theorem downCountFrom_eq_zero_of_lt (p : LukasiewiczPath ℓ) {h : ℕ} (hh : ℓ < h) :
    p.downCountFrom h = 0 := by
  rw [downCountFrom_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨_, _⟩; have := p.prefixHeight_le_length i; omega
/-- Summing `downCountFrom h` over `1 ≤ h ≤ ℓ` recovers `totalDownCount`. -/
theorem sum_downCountFrom (p : LukasiewiczPath ℓ) :
    ∑ h ∈ Finset.Icc 1 ℓ, p.downCountFrom h = p.totalDownCount :=
  sum_card_filter_fiber (fun i ↦ p.prefixHeight i) fun i hs ↦
    Finset.mem_Icc.mpr
      ⟨p.one_le_prefixHeight_of_step_eq_neg_one i hs, p.prefixHeight_le_length i⟩

end LukasiewiczPath

/-! ### Dyck word bijection and Catalan enumeration -/

namespace LukasiewiczPath

/-- Encode a single nonnegative offset `j : ℕ` (representing step `j - 1`) as the Dyck block
`U^j ++ [D]`. -/
def dyckBlock (j : ℕ) : List DyckStep := List.replicate j DyckStep.U ++ [DyckStep.D]

/-- Flatten a list of run lengths into a list of `DyckStep`s by replacing `j` with `U^j ++ [D]`. -/
def flattenDyckBlocks (as : List ℕ) : List DyckStep := (as.map dyckBlock).flatten

/-- Decode a list of `DyckStep`s ending in `D` (or empty) into the list of `U`-run lengths
preceding each `D`, starting with accumulated `U`-count `acc`. -/
def dyckRunLengthsAux (acc : ℕ) : List DyckStep → List ℕ
  | [] => []
  | DyckStep.U :: xs => dyckRunLengthsAux (acc + 1) xs
  | DyckStep.D :: xs => acc :: dyckRunLengthsAux 0 xs

private theorem dyckRunLengthsAux_dyckBlock_append (acc a : ℕ) (xs : List DyckStep) :
    dyckRunLengthsAux acc (dyckBlock a ++ xs) = (acc + a) :: dyckRunLengthsAux 0 xs := by
  induction a generalizing acc with
  | zero => simp [dyckBlock, dyckRunLengthsAux]
  | succ n ih =>
    simp only [dyckBlock, List.replicate_succ, List.cons_append, dyckRunLengthsAux]
    rw [← dyckBlock, ih (acc + 1), show acc + 1 + n = acc + (n + 1) by omega]
private theorem dyckRunLengthsAux_flatten (as : List ℕ) :
    dyckRunLengthsAux 0 (flattenDyckBlocks as) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [flattenDyckBlocks, List.map_cons, List.flatten_cons]
    rw [dyckRunLengthsAux_dyckBlock_append, zero_add, ← flattenDyckBlocks, ih]
private theorem flattenDyckBlocks_dyckRunLengthsAux (acc : ℕ) (xs : List DyckStep)
    (hlast : (acc = 0 ∧ xs = []) ∨ xs.getLast? = some DyckStep.D) :
    List.replicate acc DyckStep.U ++ xs = flattenDyckBlocks (dyckRunLengthsAux acc xs) := by
  induction xs generalizing acc with
  | nil => exact hlast.elim (fun ⟨h, _⟩ ↦ by subst h; rfl) (by simp)
  | cons s xs ih =>
    cases s with
    | U =>
      have hlast' : xs.getLast? = some DyckStep.D :=
        hlast.elim (fun ⟨_, h⟩ ↦ nomatch h) fun h ↦ by
          cases xs with | nil => simp at h | cons _ _ => simpa using h
      rw [show List.replicate acc DyckStep.U ++ DyckStep.U :: xs =
          List.replicate (acc + 1) DyckStep.U ++ xs by
            rw [List.replicate_succ', List.append_assoc, List.singleton_append],
        dyckRunLengthsAux, ih (acc + 1) (Or.inr hlast')]
    | D =>
      have hlast' : (0 = 0 ∧ xs = []) ∨ xs.getLast? = some DyckStep.D := by
        cases xs with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons _ _ => exact Or.inr (hlast.elim (fun ⟨_, h⟩ ↦ nomatch h) (by simp))
      simp only [dyckRunLengthsAux, flattenDyckBlocks, List.map_cons, List.flatten_cons, dyckBlock]
      rw [← flattenDyckBlocks, ← ih 0 hlast']; simp [List.append_assoc]
private theorem length_dyckRunLengthsAux (acc : ℕ) (xs : List DyckStep) :
    (dyckRunLengthsAux acc xs).length = xs.count DyckStep.D := by
  induction xs generalizing acc with
  | nil => rfl | cons s xs ih => cases s <;> simp [dyckRunLengthsAux, ih]
private theorem count_U_flattenDyckBlocks (as : List ℕ) :
    (flattenDyckBlocks as).count DyckStep.U = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [flattenDyckBlocks, List.map_cons, List.flatten_cons, dyckBlock, List.count_append]
    rw [← flattenDyckBlocks, ih]; simp
private theorem count_D_flattenDyckBlocks (as : List ℕ) :
    (flattenDyckBlocks as).count DyckStep.D = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [flattenDyckBlocks, List.map_cons, List.flatten_cons, dyckBlock, List.count_append]
    rw [← flattenDyckBlocks, ih]; simp [List.count_replicate]; omega
private theorem dyckRunLengthsAux_take_sum_add (acc₁ acc₂ : ℕ) (xs : List DyckStep)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ xs.count DyckStep.D) :
    ((dyckRunLengthsAux (acc₁ + acc₂) xs).take m).sum =
      acc₁ + ((dyckRunLengthsAux acc₂ xs).take m).sum := by
  induction xs generalizing acc₂ with
  | nil => simp at hm2; omega
  | cons s xs ih =>
    cases s with
    | U =>
      simp only [dyckRunLengthsAux]; simp only [List.count_cons] at hm2
      rw [show acc₁ + acc₂ + 1 = acc₁ + (acc₂ + 1) by omega]
      exact ih (acc₂ + 1) (by simpa using hm2)
    | D =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      simp only [dyckRunLengthsAux, List.take_succ_cons, List.sum_cons]; omega
private theorem length_le_sum_take_dyckRunLengthsAux (acc : ℕ) (xs : List DyckStep)
    (hbal : ∀ i : ℕ, (xs.take i).count DyckStep.D ≤ acc + (xs.take i).count DyckStep.U)
    {m : ℕ} (hm : m ≤ (dyckRunLengthsAux acc xs).length) :
    m ≤ ((dyckRunLengthsAux acc xs).take m).sum := by
  induction xs generalizing acc m with
  | nil => simp [dyckRunLengthsAux] at hm; simp [hm]
  | cons s xs ih =>
    cases s with
    | U =>
      exact ih (acc + 1) (fun i ↦ by
        have h := hbal (i + 1)
        simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, reduceCtorEq,
          beq_iff_eq, ↓reduceIte] at h; omega) hm
    | D =>
      cases m with
      | zero => simp
      | succ r =>
        have h1 : 1 ≤ acc := by simpa [List.take_succ_cons] using hbal 1
        simp only [dyckRunLengthsAux, List.length_cons] at hm
        have hih := ih (acc - 1) (m := r) (fun i ↦ by
          have h := hbal (i + 1)
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, reduceCtorEq,
            beq_iff_eq, ↓reduceIte] at h; omega)
          (by rw [length_dyckRunLengthsAux] at hm ⊢; omega)
        simp only [dyckRunLengthsAux, List.take_succ_cons, List.sum_cons]
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · omega
        · have hadd := dyckRunLengthsAux_take_sum_add (acc - 1) 0 xs hrpos
            (by rw [length_dyckRunLengthsAux] at hm; omega)
          rw [add_zero] at hadd; omega
private theorem count_D_take_flatten_le_count_U (as : List ℕ) (excess k : ℕ)
    (hpref : ∀ m : ℕ, m ≤ as.length → m ≤ excess + (as.take m).sum) :
    ((flattenDyckBlocks as).take k).count DyckStep.D ≤
      excess + ((flattenDyckBlocks as).take k).count DyckStep.U := by
  induction as generalizing excess k with
  | nil => simp [flattenDyckBlocks]
  | cons a as ih =>
    have h1 : 1 ≤ excess + a := by simpa using hpref 1 (by simp)
    rw [show flattenDyckBlocks (a :: as) =
      (List.replicate a DyckStep.U ++ [DyckStep.D]) ++ flattenDyckBlocks as by
        simp [flattenDyckBlocks, dyckBlock]]
    by_cases hk : k ≤ a + 1
    · rw [List.take_append_of_le_length (by simp; omega)]
      by_cases hka : k ≤ a
      · rw [List.take_append_of_le_length (by simp; omega), List.take_replicate]
        simp [List.count_replicate]
      · obtain rfl : k = a + 1 := by omega
        rw [List.take_of_length_le (by simp)]; simp [List.count_replicate]; omega
    · rw [List.take_append, List.take_of_length_le (show
        (List.replicate a DyckStep.U ++ [DyckStep.D]).length ≤ k by simp; omega)]
      have hih := ih (excess + a - 1) (k - (List.replicate a DyckStep.U ++ [DyckStep.D]).length)
        (fun m hm ↦ by
          have := hpref (m + 1) (by simp; omega)
          simp only [List.take_succ_cons, List.sum_cons] at this; omega)
      simp only [List.count_append, List.count_replicate] at hih ⊢; simp at hih ⊢; omega
private theorem sum_take_list_eq (as : List ℕ) {k : ℕ} (hk : k ≤ as.length) :
    (as.take k).sum = ∑ i : Fin as.length, if (i : ℕ) < k then as[i.val] else 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < as.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.sum_append,
      List.sum_singleton, ih (Nat.le_of_lt hm),
      sum_ite_lt_succ hm (fun i : Fin as.length ↦ as[i.val])]
private theorem dyckWord_getLast_cond (d : DyckWord) :
    (0 = 0 ∧ d.toList = []) ∨ d.toList.getLast? = some DyckStep.D := by
  by_cases hd : d = 0
  · exact Or.inl ⟨rfl, DyckWord.toList_eq_nil.mpr hd⟩
  · have hne : d.toList ≠ [] := DyckWord.toList_ne_nil.mpr hd
    exact Or.inr (by rw [List.getLast?_eq_some_getLast hne, d.getLast_eq_D hne])

/-- Explicit equivalence between Łukasiewicz paths of length `ℓ` and Dyck words of semilength
`ℓ`, mapping each step `s_i` to the Dyck block `U^(s_i + 1) D`. -/
def equivDyckWord (ℓ : ℕ) : LukasiewiczPath ℓ ≃ { d : DyckWord // d.semilength = ℓ } where
  toFun p :=
    let as : List ℕ := List.ofFn fun i : Fin ℓ ↦ (p.steps i + 1).toNat
    have hlen : as.length = ℓ := List.length_ofFn
    have hsum : as.sum = ℓ := by
      have hstep (i : Fin ℓ) : ((p.steps i + 1).toNat : ℤ) = p.steps i + 1 := by
        have := p.step_ge i; omega
      suffices (as.sum : ℤ) = (ℓ : ℤ) by exact_mod_cast this
      rw [List.sum_ofFn, Nat.cast_sum]; simp_rw [hstep, Finset.sum_add_distrib, p.final_zero,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; omega
    have hpref : ∀ m : ℕ, m ≤ as.length → m ≤ (as.take m).sum := fun m hm ↦ by
      rw [hlen] at hm
      have htake : ((as.take m).sum : ℤ) =
          (∑ i : Fin ℓ, if (i : ℕ) < m then p.steps i else 0) +
            ∑ i : Fin ℓ, if (i : ℕ) < m then (1 : ℤ) else 0 := by
        rw [sum_take_list_eq as (by omega), Nat.cast_sum, ← Equiv.sum_comp (finCongr hlen.symm),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [finCongr_apply, Fin.val_cast]
        split_ifs with h
        · have := p.step_ge i; simp only [as, List.getElem_ofFn, Fin.eta]; omega
        · ring
      have hp := p.prefix_nonneg m hm; rw [sum_ite_lt_one_eq ℓ m hm] at htake; omega
    ⟨{ toList := flattenDyckBlocks as
       count_U_eq_count_D := by
         rw [count_U_flattenDyckBlocks, count_D_flattenDyckBlocks, hsum, hlen]
       count_D_le_count_U := fun k ↦ by
         simpa using count_D_take_flatten_le_count_U as 0 k fun m hm ↦ by
           simpa using hpref m hm },
     by simp [DyckWord.semilength, count_U_flattenDyckBlocks, hsum]⟩
  invFun d :=
    let as : List ℕ := dyckRunLengthsAux 0 d.val.toList
    have hlen : as.length = ℓ := by
      rw [length_dyckRunLengthsAux, ← d.val.semilength_eq_count_D, d.property]
    have hflat : d.val.toList = flattenDyckBlocks as := by
      simpa using flattenDyckBlocks_dyckRunLengthsAux 0 d.val.toList (dyckWord_getLast_cond d.val)
    { steps i := (as[i.val]'(by omega) : ℤ) - 1
      step_ge _ := by omega
      prefix_nonneg k hk := by
        have htake :
            (∑ i : Fin ℓ, if (i : ℕ) < k then ((as[i.val]'(by omega) : ℤ) - 1) else 0) =
              ((as.take k).sum : ℤ) - (k : ℤ) := by
          rw [sum_take_list_eq as (by omega), Nat.cast_sum, ← Equiv.sum_comp (finCongr hlen.symm),
            ← sum_ite_lt_one_eq ℓ k hk, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [finCongr_apply, Fin.val_cast]; split_ifs <;> simp
        have hbal : k ≤ (as.take k).sum := by
          simpa [as] using length_le_sum_take_dyckRunLengthsAux 0 d.val.toList
            (fun i ↦ by simpa using d.val.count_D_le_count_U i) (hlen.symm ▸ hk)
        omega
      final_zero := by
        have hnat : (∑ i : Fin ℓ, as[i.val]'(by omega)) = ℓ := calc
          (∑ i : Fin ℓ, as[i.val]'(by omega)) = (as.take ℓ).sum := by
            rw [sum_take_list_eq as (by omega), ← Equiv.sum_comp (finCongr hlen.symm)]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
          _ = as.sum := by rw [← hlen, List.take_length]
          _ = d.val.toList.count DyckStep.U := by rw [hflat, count_U_flattenDyckBlocks]
          _ = ℓ := d.property
        have hsum : (∑ i : Fin ℓ, (as[i.val]'(by omega) : ℤ)) = (ℓ : ℤ) := by
          exact_mod_cast hnat
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        omega }
  left_inv p := by
    ext i; dsimp only
    have := p.step_ge i; simp_rw [dyckRunLengthsAux_flatten, List.getElem_ofFn, Fin.eta]; omega
  right_inv d := by
    refine Subtype.ext (DyckWord.ext ?_); dsimp only
    set as := dyckRunLengthsAux 0 d.val.toList
    have hlen : as.length = ℓ := by
      rw [length_dyckRunLengthsAux, ← d.val.semilength_eq_count_D, d.property]
    have hlist : ∀ (h : ∀ i : Fin ℓ, i.val < as.length),
        (List.ofFn fun i : Fin ℓ ↦ ((as[i.val]'(h i) : ℤ) - 1 + 1).toNat) = as := fun _ ↦
      List.ext_getElem (by simp [hlen]) fun j hj1 hj2 ↦ by simp
    rw [hlist, ← flattenDyckBlocks_dyckRunLengthsAux 0 d.val.toList (dyckWord_getLast_cond d.val)]
    simp

end LukasiewiczPath

/-- The number of Łukasiewicz paths of length `ℓ` equals `catalan ℓ`. -/
theorem card_lukasiewiczPath (ℓ : ℕ) : Fintype.card (LukasiewiczPath ℓ) = catalan ℓ := by
  rw [Fintype.card_congr (LukasiewiczPath.equivDyckWord ℓ),
    DyckWord.card_dyckWord_semilength_eq_catalan ℓ]

end

public section

/-! ### Height-0 horizontal-step subpath decomposition -/

namespace LukasiewiczPath

variable {ℓ : ℕ}

private noncomputable def firstZeroHorizIdx (p : LukasiewiczPath ℓ) (hp : 0 < p.horizCountAt 0) :
    Fin ℓ :=
  (Finset.univ.filter fun i : Fin ℓ ↦ p.prefixHeight i = 0 ∧ p.steps i = 0).min'
    (Finset.card_ne_zero.mp (by rw [← horizCountAt_def]; omega))
private theorem firstZeroHorizIdx_mem (p : LukasiewiczPath ℓ) (hp : 0 < p.horizCountAt 0) :
    p.prefixHeight (firstZeroHorizIdx p hp) = 0 ∧ p.steps (firstZeroHorizIdx p hp) = 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i : Fin ℓ ↦ p.prefixHeight i = 0 ∧ p.steps i = 0) _)).2
private theorem firstZeroHorizIdx_le (p : LukasiewiczPath ℓ) (hp : 0 < p.horizCountAt 0)
    {j : Fin ℓ} (hj1 : p.prefixHeight j = 0) (hj2 : p.steps j = 0) :
    firstZeroHorizIdx p hp ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩)
private theorem firstZeroHorizIdx_succ_height (p : LukasiewiczPath ℓ)
    (hp : 0 < p.horizCountAt 0) : p.prefixHeight ((firstZeroHorizIdx p hp).val + 1) = 0 := by
  have h1 := p.intCast_prefixHeight_succ (firstZeroHorizIdx p hp).isLt
  have hm := firstZeroHorizIdx_mem p hp
  change (p.prefixHeight ((firstZeroHorizIdx p hp).val + 1) : ℤ) =
    (p.prefixHeight (firstZeroHorizIdx p hp) : ℤ) + p.steps (firstZeroHorizIdx p hp) at h1
  rw [hm.1, hm.2] at h1; omega
private theorem zeroHorizSplit_eq (p : LukasiewiczPath ℓ) (i₀ : Fin ℓ)
    (hht0 : p.prefixHeight i₀ = 0) (hs0 : p.steps i₀ = 0)
    (hht1 : p.prefixHeight (i₀.val + 1) = 0) :
    p = (((p.take i₀.val i₀.isLt.le hht0).append horizOne).append
      (p.drop (i₀.val + 1) i₀.isLt hht1)).cast (by omega) := by
  ext i; by_cases hlt : (i : ℕ) < i₀.val + 1
  · rw [cast_steps_append_left _ _ _ i hlt]
    by_cases hlt0 : (i : ℕ) < i₀.val
    · rw [show (⟨i.val, hlt⟩ : Fin (i₀.val + 1)) = Fin.castAdd 1 ⟨i.val, hlt0⟩ from rfl,
        steps_append_castAdd, steps_take]; rfl
    · rw [show (⟨i.val, hlt⟩ : Fin (i₀.val + 1)) = Fin.natAdd i₀.val 0 from
        Fin.ext (by simp; omega), steps_append_natAdd, horizOne_steps,
        show i = i₀ from Fin.ext (by omega), hs0]
  · rw [cast_steps_append_right _ _ _ i (not_lt.mp hlt), steps_drop]
    congr 1; ext; change i.val = i₀.val + 1 + (i.val - (i₀.val + 1)); omega
private theorem firstZeroHorizIdx_append {s : ℕ} (k : { k : ℕ // k < ℓ })
    (q : { x : LukasiewiczPath k.val // x.horizCountAt 0 = 0 })
    (r : { x : LukasiewiczPath (ℓ - k.val - 1) // x.horizCountAt 0 = s })
    (heq : (k.val + 1) + (ℓ - k.val - 1) = ℓ)
    (hp : 0 < (((q.val.append horizOne).append r.val).cast heq).horizCountAt 0) :
    (⟨(firstZeroHorizIdx (((q.val.append horizOne).append r.val).cast heq) hp).val,
      (firstZeroHorizIdx _ hp).isLt⟩ : { j : ℕ // j < ℓ }) = k := by
  set p := ((q.val.append horizOne).append r.val).cast heq
  have hk_mem : p.prefixHeight (⟨k.val, k.property⟩ : Fin ℓ) = 0 ∧
      p.steps ⟨k.val, k.property⟩ = 0 :=
    ⟨by simp only [p, prefixHeight_cast]
        rw [prefixHeight_append_of_le _ _ (by omega), prefixHeight_append_of_le _ _ le_rfl,
          prefixHeight_self],
     by rw [cast_steps_append_left heq _ _ ⟨k.val, k.property⟩ (by dsimp; omega),
          show (⟨k.val, _⟩ : Fin (k.val + 1)) = Fin.natAdd k.val 0 from Fin.ext (by simp),
          steps_append_natAdd, horizOne_steps]⟩
  refine Subtype.ext (Nat.le_antisymm (firstZeroHorizIdx_le p hp hk_mem.1 hk_mem.2) ?_)
  by_contra hlt; have hjlt : (firstZeroHorizIdx p hp).val < k.val := not_le.mp hlt
  have hjmem := firstZeroHorizIdx_mem p hp
  have hh : q.val.prefixHeight (firstZeroHorizIdx p hp).val = 0 := by
    have h1 := hjmem.1; simp only [p, prefixHeight_cast] at h1
    rwa [prefixHeight_append_of_le _ _ (Nat.le_succ_of_le hjlt.le),
      prefixHeight_append_of_le _ _ hjlt.le] at h1
  have hs : q.val.steps ⟨(firstZeroHorizIdx p hp).val, hjlt⟩ = 0 := by
    have h2 := hjmem.2
    rwa [cast_steps_append_left heq _ _ _ (Nat.lt_succ_of_lt hjlt),
      show (⟨(firstZeroHorizIdx p hp).val, _⟩ : Fin (k.val + 1)) =
        Fin.castAdd 1 ⟨(firstZeroHorizIdx p hp).val, hjlt⟩ from rfl, steps_append_castAdd] at h2
  have hcard := q.property
  rw [horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  exact hcard (Finset.mem_univ ⟨(firstZeroHorizIdx p hp).val, hjlt⟩) ⟨hh, hs⟩
private noncomputable def zeroHorizSplitEquiv (s ℓ : ℕ) :
    { p : LukasiewiczPath ℓ // p.horizCountAt 0 = s + 1 } ≃
      Σ k : { k : ℕ // k < ℓ }, { q : LukasiewiczPath k.val // q.horizCountAt 0 = 0 } ×
        { r : LukasiewiczPath (ℓ - k.val - 1) // r.horizCountAt 0 = s } where
  toFun p :=
    have hp : 0 < p.val.horizCountAt 0 := by rw [p.property]; omega
    let i₀ := firstZeroHorizIdx p.val hp; have hi₀ := firstZeroHorizIdx_mem p.val hp
    have hht1 := firstZeroHorizIdx_succ_height p.val hp
    have hq0 : (p.val.take i₀.val i₀.isLt.le hi₀.1).horizCountAt 0 = 0 := by
      rw [horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a _ ⟨ha1, ha2⟩
      rw [prefixHeight_take _ _ _ _ a.isLt.le] at ha1; rw [steps_take] at ha2
      have : i₀.val ≤ a.val :=
        firstZeroHorizIdx_le p.val hp (j := Fin.castLE i₀.isLt.le a) ha1 ha2
      omega
    have hr0 : ((p.val.drop (i₀.val + 1) i₀.isLt hht1).cast
        (Nat.sub_add_eq ℓ i₀.val 1).symm).horizCountAt 0 = s := by
      have hc := congrArg (·.horizCountAt 0) (zeroHorizSplit_eq p.val i₀ hi₀.1 hi₀.2 hht1)
      simp only [horizCountAt_cast, horizCountAt_append, horizCountAt_horizOne, ↓reduceIte] at hc
      rw [hq0, zero_add] at hc; have := p.property; simp only [horizCountAt_cast]; omega
    ⟨⟨i₀.val, i₀.isLt⟩, ⟨p.val.take i₀.val i₀.isLt.le hi₀.1, hq0⟩,
      ⟨(p.val.drop (i₀.val + 1) i₀.isLt hht1).cast (Nat.sub_add_eq ℓ i₀.val 1).symm, hr0⟩⟩
  invFun x :=
    ⟨((x.2.1.val.append horizOne).append x.2.2.val).cast (by have := x.1.property; omega),
      by simp [x.2.1.property, x.2.2.property]; omega⟩
  left_inv p := Subtype.ext <| by
    have hp : 0 < p.val.horizCountAt 0 := by rw [p.property]; omega
    exact (zeroHorizSplit_eq p.val _ (firstZeroHorizIdx_mem p.val hp).1
      (firstZeroHorizIdx_mem p.val hp).2 (firstZeroHorizIdx_succ_height p.val hp)).symm
  right_inv := fun ⟨k, q, r⟩ ↦ by
    dsimp only; have heq : (k.val + 1) + (ℓ - k.val - 1) = ℓ := by have := k.property; omega
    let p := ((q.val.append horizOne).append r.val).cast heq
    have hp : 0 < p.horizCountAt 0 := by simp [p, q.property, r.property]
    suffices ∀ (k' : { j : ℕ // j < ℓ }) (_ : k' = k) (hht0 : p.prefixHeight k'.val = 0)
        (hht1 : p.prefixHeight (k'.val + 1) = 0)
        (hq0 : (p.take k'.val k'.property.le hht0).horizCountAt 0 = 0)
        (hr0 : ((p.drop (k'.val + 1) k'.property hht1).cast
          (Nat.sub_add_eq ℓ k'.val 1).symm).horizCountAt 0 = s),
        (⟨k', (⟨p.take k'.val k'.property.le hht0, hq0⟩,
          ⟨(p.drop (k'.val + 1) k'.property hht1).cast (Nat.sub_add_eq ℓ k'.val 1).symm, hr0⟩)⟩ :
          Σ j : { j : ℕ // j < ℓ }, { x : LukasiewiczPath j.val // x.horizCountAt 0 = 0 } ×
            { x : LukasiewiczPath (ℓ - j.val - 1) // x.horizCountAt 0 = s }) = ⟨k, (q, r)⟩ from
      this ⟨(firstZeroHorizIdx p hp).val, (firstZeroHorizIdx p hp).isLt⟩
        (firstZeroHorizIdx_append k q r heq hp)
        (firstZeroHorizIdx_mem p hp).1 (firstZeroHorizIdx_succ_height p hp) _ _
    rintro k' rfl _ _ _ _; congr 1; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i; rw [steps_take, cast_steps_append_left heq _ _ _ (by simp),
        show (⟨(Fin.castLE k'.property.le i).val, _⟩ : Fin (k'.val + 1)) =
          Fin.castAdd 1 i from rfl,
        steps_append_castAdd]
    · ext i
      rw [cast_steps, steps_drop, cast_steps_append_right heq _ _ _ (by simp)]; congr 1; ext; simp
private def consLen (k : ℕ) {s : ℕ} (f : Fin (s + 1) → ℕ) : Fin (s + 2) → ℕ
  | ⟨0, _⟩ => k | ⟨m + 1, hm⟩ => f ⟨m, Nat.lt_of_succ_lt_succ hm⟩
private def consZeroHoriz {k s : ℕ} {f : Fin (s + 1) → ℕ}
    (q : { x : LukasiewiczPath k // x.horizCountAt 0 = 0 })
    (qs : ∀ a : Fin (s + 1), { x : LukasiewiczPath (f a) // x.horizCountAt 0 = 0 }) :
    ∀ a : Fin (s + 2), { x : LukasiewiczPath (consLen k f a) // x.horizCountAt 0 = 0 }
  | ⟨0, _⟩ => q | ⟨m + 1, hm⟩ => qs ⟨m, Nat.lt_of_succ_lt_succ hm⟩
private def zeroHorizConsEquiv (s ℓ : ℕ) :
    (Σ k : { k : ℕ // k < ℓ }, { x : LukasiewiczPath k.val // x.horizCountAt 0 = 0 } ×
      (Σ lens : { f : Fin (s + 1) → ℕ // s + ∑ a : Fin (s + 1), f a = ℓ - k.val - 1 },
        ∀ a : Fin (s + 1), { x : LukasiewiczPath (lens.val a) // x.horizCountAt 0 = 0 })) ≃
    Σ lens : { f : Fin (s + 2) → ℕ // s + 1 + ∑ a : Fin (s + 2), f a = ℓ },
      ∀ a : Fin (s + 2), { x : LukasiewiczPath (lens.val a) // x.horizCountAt 0 = 0 } where
  toFun x := ⟨⟨consLen x.1.val x.2.2.1.val, by
    rw [Fin.sum_univ_succ]; change s + 1 + (x.1.val + ∑ a, x.2.2.1.val a) = ℓ
    have := x.1.property; have := x.2.2.1.property; omega⟩, consZeroHoriz x.2.1 x.2.2.2⟩
  invFun y :=
    have hy : s + 1 + (y.1.val 0 + ∑ i : Fin (s + 1), y.1.val i.succ) = ℓ := by
      have h := y.1.property; rwa [Fin.sum_univ_succ] at h
    ⟨⟨y.1.val 0, by omega⟩, y.2 0,
      ⟨fun a ↦ y.1.val a.succ,
        by change s + ∑ i : Fin (s + 1), y.1.val i.succ = ℓ - y.1.val 0 - 1; omega⟩,
      fun a ↦ y.2 a.succ⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨lens, qs⟩ ↦ by
    dsimp only
    have hf : consLen (lens.val 0) (fun a ↦ lens.val a.succ) = lens.val :=
      funext fun a ↦ by rcases a with ⟨_ | m, _⟩ <;> rfl
    refine Sigma.ext (Subtype.ext hf) (Function.hfunext rfl fun a b hab ↦ ?_)
    subst hab; rcases a with ⟨_ | m, _⟩ <;> rfl
private noncomputable def zeroHorizDecompAuxEquiv : ∀ (s ℓ : ℕ),
    { p : LukasiewiczPath ℓ // p.horizCountAt 0 = s } ≃
      Σ lens : { f : Fin (s + 1) → ℕ // s + ∑ a : Fin (s + 1), f a = ℓ },
        ∀ a : Fin (s + 1), { q : LukasiewiczPath (lens.val a) // q.horizCountAt 0 = 0 }
  | 0, ℓ =>
    { toFun p := ⟨⟨fun _ ↦ ℓ, by simp⟩, fun _ ↦ ⟨p.val, p.property⟩⟩
      invFun y := ⟨(y.2 0).val.cast (by simpa using y.1.property), by simp [(y.2 0).property]⟩
      left_inv p := Subtype.ext (by simp)
      right_inv := fun ⟨⟨f, hf_sum⟩, qs⟩ ↦ by
        have hf : (fun _ : Fin 1 ↦ ℓ) = f :=
          funext fun a ↦ by fin_cases a; simpa using hf_sum.symm
        subst hf; exact Sigma.ext rfl (heq_of_eq (funext fun a ↦ by fin_cases a; rfl)) }
  | s + 1, ℓ =>
    (zeroHorizSplitEquiv s ℓ).trans
      ((Equiv.sigmaCongrRight fun (k : { k : ℕ // k < ℓ }) ↦
        Equiv.prodCongr (Equiv.refl _) (zeroHorizDecompAuxEquiv s (ℓ - k.val - 1))).trans
        (zeroHorizConsEquiv s ℓ))

/-- Bijective decomposition of Łukasiewicz paths of length `ℓ` at their height-`0` horizontal
steps: each path `p` with `s = p.horizCountAt 0` decomposes into `s + 1` Łukasiewicz subpaths
with no height-`0` horizontal steps and lengths summing to `ℓ - s`. -/
noncomputable def zeroHorizDecompEquiv (ℓ : ℕ) :
    LukasiewiczPath ℓ ≃
      Σ (s : ℕ) (lens : { f : Fin (s + 1) → ℕ // s + ∑ a : Fin (s + 1), f a = ℓ }),
        ∀ a : Fin (s + 1), { q : LukasiewiczPath (lens.val a) // q.horizCountAt 0 = 0 } :=
  (Equiv.sigmaFiberEquiv (fun p : LukasiewiczPath ℓ ↦ p.horizCountAt 0)).symm.trans
    (Equiv.sigmaCongrRight fun s ↦ zeroHorizDecompAuxEquiv s ℓ)

@[simp] theorem fst_zeroHorizDecompEquiv (p : LukasiewiczPath ℓ) :
    (zeroHorizDecompEquiv ℓ p).1 = p.horizCountAt 0 := by rfl
private theorem additive_zeroHorizDecompEquiv (g : ∀ {k}, LukasiewiczPath k → ℕ)
    (hcast : ∀ {k₁ k₂} (h : k₁ = k₂) (q : LukasiewiczPath k₁), g (q.cast h) = g q)
    (happ : ∀ {k₁ k₂} (q₁ : LukasiewiczPath k₁) (q₂ : LukasiewiczPath k₂),
      g (q₁.append q₂) = g q₁ + g q₂) (p : LukasiewiczPath ℓ) :
    g p = p.horizCountAt 0 * g horizOne +
      ∑ a : Fin ((zeroHorizDecompEquiv ℓ p).1 + 1),
        g ((zeroHorizDecompEquiv ℓ p).2.2 a).val := by
  suffices ∀ {s m : ℕ} (q : { q : LukasiewiczPath m // q.horizCountAt 0 = s }),
      g q.val = s * g horizOne +
        ∑ a : Fin (s + 1), g ((zeroHorizDecompAuxEquiv s m q).2 a).val from
    this ⟨p, rfl⟩
  intro s; induction s with
  | zero => intro m q; simp [zeroHorizDecompAuxEquiv]
  | succ s ih =>
    intro m q; let sp := zeroHorizSplitEquiv s m q
    have hq : q.val =
        ((sp.2.1.val.append horizOne).append sp.2.2.val).cast (by have := sp.1.property; omega) :=
      (congrArg Subtype.val ((zeroHorizSplitEquiv s m).left_inv q)).symm
    have hsplit : g q.val = g sp.2.1.val + g horizOne + g sp.2.2.val := by
      rw [hq, hcast, happ, happ]
    have hsum_succ :
        ∑ a : Fin (s + 2), g ((zeroHorizDecompAuxEquiv (s + 1) m q).2 a).val =
          g sp.2.1.val + ∑ a : Fin (s + 1),
            g ((zeroHorizDecompAuxEquiv s (m - sp.1.val - 1) sp.2.2).2 a).val := by
      simp only [zeroHorizDecompAuxEquiv, Equiv.trans_apply, zeroHorizConsEquiv, Fin.sum_univ_succ]
      rfl
    rw [hsplit, ih sp.2.2, hsum_succ, Nat.succ_mul]; omega
/-- The height-`0` horizontal-step decomposition preserves horizontal-step counts at all heights
`h ≥ 1`. -/
theorem horizCountAt_zeroHorizDecompEquiv (p : LukasiewiczPath ℓ) {h : ℕ} (hh : 1 ≤ h) :
    p.horizCountAt h =
      ∑ a : Fin ((zeroHorizDecompEquiv ℓ p).1 + 1),
        ((zeroHorizDecompEquiv ℓ p).2.2 a).val.horizCountAt h := by
  simpa [horizCountAt_horizOne, show h ≠ 0 by omega] using
    additive_zeroHorizDecompEquiv (·.horizCountAt h) (fun heq q ↦ q.horizCountAt_cast heq h)
      (fun q₁ q₂ ↦ q₁.horizCountAt_append q₂ h) p
/-- The height-`0` horizontal-step decomposition preserves `upCount j` (adding `p.horizCountAt 0`
when `j = 0`, and preserving `upCount j` identically for all `j ≥ 1`). -/
theorem upCount_zeroHorizDecompEquiv (p : LukasiewiczPath ℓ) (j : ℕ) :
    p.upCount j = (if j = 0 then p.horizCountAt 0 else 0) +
      ∑ a : Fin ((zeroHorizDecompEquiv ℓ p).1 + 1),
        ((zeroHorizDecompEquiv ℓ p).2.2 a).val.upCount j := by
  have h := additive_zeroHorizDecompEquiv (·.upCount j)
    (fun heq q ↦ q.upCount_cast heq j) (fun q₁ q₂ ↦ q₁.upCount_append q₂ j) p
  rw [upCount_horizOne] at h; split_ifs at h ⊢ <;> simpa using h
/-- The height-`0` horizontal-step decomposition decomposes `totalHorizCount` into the `s`
height-`0` horizontal steps plus the horizontal steps of the subpaths. -/
theorem totalHorizCount_zeroHorizDecompEquiv (p : LukasiewiczPath ℓ) :
    p.totalHorizCount = p.horizCountAt 0 +
      ∑ a : Fin ((zeroHorizDecompEquiv ℓ p).1 + 1),
        ((zeroHorizDecompEquiv ℓ p).2.2 a).val.totalHorizCount := by
  simpa [totalHorizCount_eq_upCount_zero] using p.upCount_zeroHorizDecompEquiv 0
/-- The height-`0` horizontal-step decomposition preserves down-step counts at every height `h`. -/
theorem downCountFrom_zeroHorizDecompEquiv (p : LukasiewiczPath ℓ) (h : ℕ) :
    p.downCountFrom h =
      ∑ a : Fin ((zeroHorizDecompEquiv ℓ p).1 + 1),
        ((zeroHorizDecompEquiv ℓ p).2.2 a).val.downCountFrom h := by
  simpa [downCountFrom_horizOne] using
    additive_zeroHorizDecompEquiv (·.downCountFrom h) (fun heq q ↦ q.downCountFrom_cast heq h)
      (fun q₁ q₂ ↦ q₁.downCountFrom_append q₂ h) p
end LukasiewiczPath

/-! ### Non-vacuity and separation witnesses -/

/-- `LukasiewiczPath 3` is strictly larger than `MotzkinPath 3`: the hook path of length `3` has
initial step `2 > 1` (not Motzkin), separating `card_lukasiewiczPath 3 = 5` from
`card_motzkinPath 3 = 4`. -/
theorem hookPath_three_not_motzkin :
    ¬ ∀ i : Fin 3, (LukasiewiczPath.hookPath 3 (by omega)).steps i ≤ 1 := by
  intro h; have := h ⟨0, by omega⟩; rw [LukasiewiczPath.hookPath_steps_zero] at this; omega
/-- Non-vacuity witness for `zeroHorizDecompEquiv`: concatenating `horizOne` and `hookPath 2`
yields a Łukasiewicz path of length `3` with exactly one height-`0` horizontal step. -/
theorem horizOne_append_hookPath_two_horizCountAt :
    (LukasiewiczPath.horizOne.append (LukasiewiczPath.hookPath 2 (by omega))).horizCountAt 0 = 1 :=
  by rw [LukasiewiczPath.horizCountAt_append, LukasiewiczPath.horizCountAt_horizOne,
    LukasiewiczPath.horizCountAt_hookPath (by omega)]; simp
