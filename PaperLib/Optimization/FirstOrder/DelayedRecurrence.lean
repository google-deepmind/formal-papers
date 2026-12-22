/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval

/-!
# Delayed Linear-Max Recurrences and Sliding-Window Maxima

Sliding-window maximum operators on two-sided integer sequences and geometric convergence bounds
for scalar delayed linear-max recurrences, following Gürbüzbalaban, Ozdaglar, and Parrilo (2017)
for incremental aggregated gradient and asynchronous delayed first-order methods:

1. **Sliding-window maximum (`Optimization.delayedWindowMax`)**:
   finite-window maximum $\max_{a \le t \le b} V(t)$ on `ℤ → ℝ` (defaulting to `0` on empty
   windows `¬a ≤ b`), with unfolding equations, pointwise lower bounds, window-supremum upper
   bounds, nonnegativity, left- and right-endpoint monotonicity, integer-shift invariance, and
   identification with `sSup (V '' Set.Icc a b)`.
2. **Delayed linear-max recurrence (`Optimization.delayedMaxRecurrence_le`)**:
   for a nonnegative sequence $V : \mathbb{Z} \to \mathbb{R}$ with constant negative-time history
   $V(t) = V(0)$ for $t \le 0$, nonnegative weights $p, q \ge 0$ with $p + q < 1$, and bounded
   delays $0 \le d(k) \le d_{\max}$ ($d_{\max} \ge 1$) satisfying
   $$V(k + 1) \le p\, V(k) + q \max_{k - d(k) \le t \le k} V(t),$$
   every iterate $k \in \mathbb{N}$ satisfies
   $$V(k) \le \bigl((p + q)^{1 / (1 + d_{\max})}\bigr)^k V(0)
   = (p + q)^{k / (1 + d_{\max})} V(0),$$
   together with relaxed denominator bounds $M \ge 1 + d_{\max}$, 1-based shifted sequences
   ($k \ge 1$), and asymptotic convergence $V(k) \to 0$.
3. **Non-vacuity and hypothesis-sharpness witnesses**:
   an interior positive witness ($p, q > 0$, $V(k) > 0$), a nontrivial geometric attainment
   witness achieving exact equality at $k = 2$ (and all even $k$), a boundary counterexample with
   $p + q = 1$ where $V(k) = 1$ fails to converge to $0$, and a counterexample without the
   negative-time history bound violating the geometric estimate at $k = 1$.

## Main declarations

- **Sliding-window maximum**: `Optimization.delayedWindowMax`, `Optimization.delayedWindowMax_def`,
  `Optimization.delayedWindowMax_of_le`, `Optimization.delayedWindowMax_of_not_le`,
  `Optimization.delayedWindowMax_self`, `Optimization.le_delayedWindowMax`,
  `Optimization.delayedWindowMax_le`, `Optimization.delayedWindowMax_nonneg`,
  `Optimization.delayedWindowMax_mono_left`, `Optimization.delayedWindowMax_mono_right`,
  `Optimization.delayedWindowMax_shift`, `Optimization.delayedWindowMax_eq_sSup`.
- **Delayed linear-max recurrence**: `Optimization.delayedMaxRecurrence_le`,
  `Optimization.delayedMaxRecurrence_rpow_le`, `Optimization.delayedMaxRecurrence_rpow_le_of_le`,
  `Optimization.delayedMaxRecurrence_oneBased_le`,
  `Optimization.tendsto_zero_of_delayedMaxRecurrence`.
- **Witnesses and sharpness counterexamples**:
  `Optimization.delayedMaxRecurrence_positive_witness`,
  `Optimization.delayedMaxRecurrence_exact_witness`,
  `Optimization.not_tendsto_zero_delayedMaxRecurrence_of_sum_eq_one`,
  `Optimization.not_delayedMaxRecurrence_without_history_bound`.

## References

* Arman Adibi, Aritra Mitra, Hamed Hassani, *Min-Max Optimization under Delays*,
  arXiv:2307.06886 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Optimization

/-! ### 1. Sliding-window maximum -/

/-- Maximum of a two-sided integer-indexed real sequence `V : ℤ → ℝ` over the closed integer
interval `[a, b] = {t : ℤ | a ≤ t ∧ t ≤ b}`, defaulting to `0` when `¬a ≤ b`. -/
noncomputable def delayedWindowMax (V : ℤ → ℝ) (a b : ℤ) : ℝ :=
  if h : a ≤ b then
    ((Finset.Icc a b).image V).max' (Finset.image_nonempty.2 (Finset.nonempty_Icc.2 h))
  else 0

/-- Definitional unfolding of `Optimization.delayedWindowMax`. -/
theorem delayedWindowMax_def (V : ℤ → ℝ) (a b : ℤ) :
    delayedWindowMax V a b =
      if h : a ≤ b then
        ((Finset.Icc a b).image V).max' (Finset.image_nonempty.2 (Finset.nonempty_Icc.2 h))
      else 0 := rfl

/-- Evaluation of `Optimization.delayedWindowMax` on a nonempty integer window `a ≤ b`. -/
@[simp, grind =]
theorem delayedWindowMax_of_le {V : ℤ → ℝ} {a b : ℤ} (h : a ≤ b) :
    delayedWindowMax V a b =
      ((Finset.Icc a b).image V).max' (Finset.image_nonempty.2 (Finset.nonempty_Icc.2 h)) :=
  dite_eq_left_of_eq_true (eq_true h)

/-- Evaluation of `Optimization.delayedWindowMax` on an empty integer window `¬a ≤ b`. -/
@[simp, grind =]
theorem delayedWindowMax_of_not_le {V : ℤ → ℝ} {a b : ℤ} (h : ¬a ≤ b) :
    delayedWindowMax V a b = 0 :=
  dite_eq_right_of_eq_false (eq_false h)

/-- Pointwise lower bound: if `a ≤ t` and `t ≤ b`, then `V t ≤ delayedWindowMax V a b`. -/
theorem le_delayedWindowMax {V : ℤ → ℝ} {a b t : ℤ} (hat : a ≤ t) (htb : t ≤ b) :
    V t ≤ delayedWindowMax V a b := by
  rw [delayedWindowMax_of_le (le_trans hat htb)]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem V (Finset.mem_Icc.2 ⟨hat, htb⟩))

/-- Upper bound over a nonempty integer window: if `a ≤ b` and `V t ≤ M` for every `t ∈ [a, b]`,
then `delayedWindowMax V a b ≤ M`. -/
theorem delayedWindowMax_le {V : ℤ → ℝ} {a b : ℤ} {M : ℝ} (hab : a ≤ b)
    (hM : ∀ t, a ≤ t → t ≤ b → V t ≤ M) : delayedWindowMax V a b ≤ M := by
  rw [delayedWindowMax_of_le hab]
  refine Finset.max'_le _ _ _ ?_
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨t, ht, rfl⟩
  rcases Finset.mem_Icc.1 ht with ⟨hat, htb⟩
  exact hM t hat htb

/-- Singleton window evaluation: `delayedWindowMax V a a = V a`. -/
theorem delayedWindowMax_self (V : ℤ → ℝ) (a : ℤ) :
    delayedWindowMax V a a = V a :=
  le_antisymm (delayedWindowMax_le le_rfl fun _ hat htb ↦ by rw [le_antisymm htb hat])
    (le_delayedWindowMax le_rfl le_rfl)

/-- Nonnegativity of `Optimization.delayedWindowMax` whenever `V` is nonnegative on `[a, b]`. -/
theorem delayedWindowMax_nonneg {V : ℤ → ℝ} {a b : ℤ} (h : ∀ t, a ≤ t → t ≤ b → 0 ≤ V t) :
    0 ≤ delayedWindowMax V a b := by
  by_cases hab : a ≤ b
  · exact (h a le_rfl hab).trans (le_delayedWindowMax le_rfl hab)
  · rw [delayedWindowMax_of_not_le hab]

/-- Antitonicity of `Optimization.delayedWindowMax` in the left window endpoint: enlarging
`[a₂, b]` to `[a₁, b]` with `a₁ ≤ a₂ ≤ b` can only increase the window maximum. -/
theorem delayedWindowMax_mono_left {V : ℤ → ℝ} {a₁ a₂ b : ℤ} (ha : a₁ ≤ a₂) (hb : a₂ ≤ b) :
    delayedWindowMax V a₂ b ≤ delayedWindowMax V a₁ b :=
  delayedWindowMax_le hb fun _ hat htb ↦ le_delayedWindowMax (le_trans ha hat) htb

/-- Monotonicity of `Optimization.delayedWindowMax` in the right window endpoint: enlarging
`[a, b₁]` to `[a, b₂]` with `a ≤ b₁ ≤ b₂` can only increase the window maximum. -/
theorem delayedWindowMax_mono_right {V : ℤ → ℝ} {a b₁ b₂ : ℤ} (ha : a ≤ b₁) (hb : b₁ ≤ b₂) :
    delayedWindowMax V a b₁ ≤ delayedWindowMax V a b₂ :=
  delayedWindowMax_le ha fun _ hat htb ↦ le_delayedWindowMax hat (le_trans htb hb)

/-- Integer-translation invariance of `Optimization.delayedWindowMax`. -/
theorem delayedWindowMax_shift (V : ℤ → ℝ) (a b c : ℤ) :
    delayedWindowMax (fun t ↦ V (t + c)) a b = delayedWindowMax V (a + c) (b + c) := by
  by_cases hab : a ≤ b
  · have habc : a + c ≤ b + c := by omega
    refine le_antisymm ?_ ?_
    · refine delayedWindowMax_le hab fun t hat htb ↦ ?_
      exact le_delayedWindowMax (by omega) (by omega)
    · refine delayedWindowMax_le habc fun t hat htb ↦ ?_
      have ht : V t = V ((t - c) + c) := by ring_nf
      rw [ht]
      exact le_delayedWindowMax (V := fun t ↦ V (t + c)) (a := a) (b := b) (t := t - c)
        (by omega) (by omega)
  · have habc : ¬a + c ≤ b + c := by omega
    rw [delayedWindowMax_of_not_le hab, delayedWindowMax_of_not_le habc]

/-- Identification of `Optimization.delayedWindowMax` on a nonempty window `a ≤ b` with the real
supremum `sSup (V '' Set.Icc a b)`. -/
theorem delayedWindowMax_eq_sSup {V : ℤ → ℝ} {a b : ℤ} (h : a ≤ b) :
    delayedWindowMax V a b = sSup (V '' Set.Icc a b) := by
  have hne : (V '' Set.Icc a b).Nonempty := ⟨V a, a, ⟨le_rfl, h⟩, rfl⟩
  have hbdd : BddAbove (V '' Set.Icc a b) := by
    refine ⟨delayedWindowMax V a b, ?_⟩
    rintro y ⟨t, ⟨hat, htb⟩, rfl⟩
    exact le_delayedWindowMax hat htb
  refine le_antisymm ?_ ?_
  · refine delayedWindowMax_le h fun t hat htb ↦ ?_
    exact le_csSup hbdd ⟨t, ⟨hat, htb⟩, rfl⟩
  · refine csSup_le hne ?_
    rintro y ⟨t, ⟨hat, htb⟩, rfl⟩
    exact le_delayedWindowMax hat htb

/-! ### 2. Delayed linear-max recurrence bounds -/

/-- Geometric decay bound for a delayed linear-max recurrence (Gürbüzbalaban, Ozdaglar, and
Parrilo, 2017): if `V : ℤ → ℝ` is nonnegative on `ℕ` with constant history `V t = V 0` for `t ≤ 0`,
`0 ≤ p`, `0 ≤ q`, `p + q < 1`, `1 ≤ dMax`, `d k ≤ dMax`, and
`V (k + 1) ≤ p * V k + q * delayedWindowMax V (k - d k) k` for all `k : ℕ`, then
`V k ≤ ((p + q) ^ (1 / (1 + dMax))) ^ k * V 0` for every `k : ℕ`. -/
theorem delayedMaxRecurrence_le {V : ℤ → ℝ} {p q : ℝ} {dMax : ℕ} {d : ℕ → ℕ}
    (hhist : ∀ t : ℤ, t ≤ 0 → V t = V 0)
    (hnonneg : ∀ k : ℕ, 0 ≤ V k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1)
    (hdMax : 1 ≤ dMax) (hd : ∀ k : ℕ, d k ≤ dMax)
    (hrec : ∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k)
    (k : ℕ) :
    V k ≤ ((p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))) ^ k * V 0 := by
  have hdMax_ge : (1 : ℝ) ≤ dMax := by exact_mod_cast hdMax
  have hden_pos : (0 : ℝ) < 1 + (dMax : ℝ) := by linarith
  have hV0 : 0 ≤ V 0 := hnonneg 0
  have hpq_nonneg : 0 ≤ p + q := add_nonneg hp hq
  rcases eq_or_lt_of_le hpq_nonneg with hpq_zero | hpq_pos
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    cases k with
    | zero => simp
    | succ m =>
      have hstep := hrec m
      rw [hp0, hq0, zero_mul, zero_mul, add_zero] at hstep
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      exact hstep.trans (by positivity)
  · set ρ : ℝ := (p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))
    have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hpq_nonneg _
    have hρ_le_one : ρ ≤ 1 :=
      Real.rpow_le_one hpq_nonneg hpq.le (div_nonneg zero_le_one hden_pos.le)
    have hρ_pow : ρ ^ (1 + dMax) = p + q := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpq_nonneg]
      have hden : (1 : ℝ) + (dMax : ℝ) ≠ 0 := hden_pos.ne'
      have hexp : (1 : ℝ) / (1 + (dMax : ℝ)) * ((1 + dMax : ℕ) : ℝ) = 1 := by
        push_cast
        field_simp
      rw [hexp, Real.rpow_one]
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp
      | succ m =>
        have hVm : V m ≤ ρ ^ m * V 0 := ih m (Nat.lt_succ_self m)
        have hVm_sub : V m ≤ ρ ^ (m - dMax) * V 0 :=
          hVm.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hρ_nonneg hρ_le_one (Nat.sub_le m dMax)) hV0)
        have hwin_le : delayedWindowMax V ((m : ℤ) - (d m : ℤ)) m ≤ ρ ^ (m - dMax) * V 0 := by
          refine delayedWindowMax_le (by omega) fun t hat htb ↦ ?_
          by_cases ht0 : t ≤ 0
          · rw [hhist t ht0]
            have hmd : m ≤ dMax := by
              have hdm : d m ≤ dMax := hd m
              omega
            rw [Nat.sub_eq_zero_of_le hmd, pow_zero, one_mul]
          · push Not at ht0
            have ht_eq : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0.le
            have ht_le_m : t.toNat ≤ m := by omega
            have hsub_le_t : m - dMax ≤ t.toNat := by
              have hdm : d m ≤ dMax := hd m
              omega
            have hVt : V t.toNat ≤ ρ ^ t.toNat * V 0 := ih t.toNat (Nat.lt_succ_of_le ht_le_m)
            rw [← ht_eq]
            exact hVt.trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hρ_nonneg hρ_le_one hsub_le_t) hV0)
        have hstep := hrec m
        have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [hcast]
        calc V ((m : ℤ) + 1)
            ≤ p * V m + q * delayedWindowMax V ((m : ℤ) - (d m : ℤ)) m := hstep
          _ ≤ p * (ρ ^ (m - dMax) * V 0) + q * (ρ ^ (m - dMax) * V 0) :=
              add_le_add (mul_le_mul_of_nonneg_left hVm_sub hp)
                (mul_le_mul_of_nonneg_left hwin_le hq)
          _ = (p + q) * ρ ^ (m - dMax) * V 0 := by ring
          _ = ρ ^ ((1 + dMax) + (m - dMax)) * V 0 := by rw [← hρ_pow, ← pow_add]
          _ ≤ ρ ^ (m + 1) * V 0 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hρ_nonneg hρ_le_one (by omega)) hV0

/-- Real-exponent form of `Optimization.delayedMaxRecurrence_le`: under the same hypotheses,
`V k ≤ (p + q) ^ ((k : ℝ) / (1 + (dMax : ℝ))) * V 0` for every `k : ℕ`. -/
theorem delayedMaxRecurrence_rpow_le {V : ℤ → ℝ} {p q : ℝ} {dMax : ℕ} {d : ℕ → ℕ}
    (hhist : ∀ t : ℤ, t ≤ 0 → V t = V 0)
    (hnonneg : ∀ k : ℕ, 0 ≤ V k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1)
    (hdMax : 1 ≤ dMax) (hd : ∀ k : ℕ, d k ≤ dMax)
    (hrec : ∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k)
    (k : ℕ) :
    V k ≤ (p + q) ^ ((k : ℝ) / (1 + (dMax : ℝ))) * V 0 := by
  have hbase := delayedMaxRecurrence_le hhist hnonneg hp hq hpq hdMax hd hrec k
  have heq : ((p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))) ^ k =
      (p + q) ^ ((k : ℝ) / (1 + (dMax : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg hp hq), one_div_mul_eq_div]
  rwa [heq] at hbase

/-- Monotone-denominator relaxation of `Optimization.delayedMaxRecurrence_rpow_le`: for any real
upper bound `M` with `1 + (dMax : ℝ) ≤ M`, `V k ≤ (p + q) ^ ((k : ℝ) / M) * V 0` for all `k : ℕ`.
-/
theorem delayedMaxRecurrence_rpow_le_of_le {V : ℤ → ℝ} {p q : ℝ} {dMax : ℕ} {d : ℕ → ℕ}
    (hhist : ∀ t : ℤ, t ≤ 0 → V t = V 0)
    (hnonneg : ∀ k : ℕ, 0 ≤ V k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1)
    (hdMax : 1 ≤ dMax) (hd : ∀ k : ℕ, d k ≤ dMax)
    (hrec : ∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k)
    {M : ℝ} (hM : 1 + (dMax : ℝ) ≤ M) (k : ℕ) :
    V k ≤ (p + q) ^ ((k : ℝ) / M) * V 0 := by
  have hbase := delayedMaxRecurrence_rpow_le hhist hnonneg hp hq hpq hdMax hd hrec k
  have hpq_nn : 0 ≤ p + q := add_nonneg hp hq
  have hden_pos : 0 < 1 + (dMax : ℝ) := by positivity
  have hM_pos : 0 < M := lt_of_lt_of_le hden_pos hM
  have hexp_le : (k : ℝ) / M ≤ (k : ℝ) / (1 + (dMax : ℝ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg k) hden_pos hM
  have hrpow_le : (p + q) ^ ((k : ℝ) / (1 + (dMax : ℝ))) ≤ (p + q) ^ ((k : ℝ) / M) := by
    rcases eq_or_lt_of_le hpq_nn with hpq0 | hpq_pos
    · rw [← hpq0]
      cases k with
      | zero => simp
      | succ m =>
        have hpos1 : 0 < ((m + 1 : ℕ) : ℝ) / (1 + (dMax : ℝ)) := div_pos (by positivity) hden_pos
        have hpos2 : 0 < ((m + 1 : ℕ) : ℝ) / M := div_pos (by positivity) hM_pos
        rw [Real.zero_rpow hpos1.ne', Real.zero_rpow hpos2.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpq_pos hpq.le hexp_le
  exact hbase.trans (mul_le_mul_of_nonneg_right hrpow_le (hnonneg 0))

/-- One-based shifted delayed linear-max recurrence bound: if `W : ℤ → ℝ` satisfies
`W t = W 1` for `t ≤ 1`, `0 ≤ W k` for `1 ≤ k`, `0 ≤ p`, `0 ≤ q`, `p + q < 1`, `1 ≤ dMax`,
`d k ≤ dMax` for `1 ≤ k`, `W (k + 1) ≤ p * W k + q * delayedWindowMax W (k - d k) k` for
`1 ≤ k`, and `1 + (dMax : ℝ) ≤ M`, then `W k ≤ (p + q) ^ (((k : ℝ) - 1) / M) * W 1` for all
`k ≥ 1`. -/
theorem delayedMaxRecurrence_oneBased_le {W : ℤ → ℝ} {p q : ℝ} {dMax : ℕ} {d : ℕ → ℕ}
    (hhist : ∀ t : ℤ, t ≤ 1 → W t = W 1)
    (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ W k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1)
    (hdMax : 1 ≤ dMax) (hd : ∀ k : ℕ, 1 ≤ k → d k ≤ dMax)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      W ((k : ℤ) + 1) ≤ p * W k + q * delayedWindowMax W ((k : ℤ) - (d k : ℤ)) k)
    {M : ℝ} (hM : 1 + (dMax : ℝ) ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    W k ≤ (p + q) ^ (((k : ℝ) - 1) / M) * W 1 := by
  let V : ℤ → ℝ := fun t ↦ W (t + 1)
  let d' : ℕ → ℕ := fun n ↦ d (n + 1)
  have hV_hist : ∀ t : ℤ, t ≤ 0 → V t = V 0 := fun t ht ↦ by
    dsimp only [V]
    rw [zero_add]
    exact hhist (t + 1) (by omega)
  have hV_nonneg : ∀ n : ℕ, 0 ≤ V n := fun n ↦ by
    dsimp only [V]
    have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    exact hnonneg (n + 1) (Nat.le_add_left 1 n)
  have hd'_le : ∀ n : ℕ, d' n ≤ dMax := fun n ↦ hd (n + 1) (Nat.le_add_left 1 n)
  have hV_rec : ∀ n : ℕ,
      V ((n : ℤ) + 1) ≤ p * V n + q * delayedWindowMax V ((n : ℤ) - (d' n : ℤ)) n := by
    intro n
    have hshift : delayedWindowMax V ((n : ℤ) - (d' n : ℤ)) n =
        delayedWindowMax W (((n + 1 : ℕ) : ℤ) - (d (n + 1) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
      dsimp only [V, d']
      rw [delayedWindowMax_shift W ((n : ℤ) - (d (n + 1) : ℤ)) n 1]
      have ha : (n : ℤ) - (d (n + 1) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) - (d (n + 1) : ℤ) := by
        push_cast; ring
      have hb : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ha, hb]
    have hstep := hrec (n + 1) (Nat.le_add_left 1 n)
    have hcast_lhs : V ((n : ℤ) + 1) = W (((n + 1 : ℕ) : ℤ) + 1) := by
      dsimp only [V]; push_cast; ring_nf
    have hcast_n : V n = W ((n + 1 : ℕ) : ℤ) := by
      dsimp only [V]; push_cast; rfl
    rw [hcast_lhs, hcast_n, hshift]
    exact hstep
  have hbound := delayedMaxRecurrence_rpow_le_of_le hV_hist hV_nonneg hp hq hpq hdMax hd'_le
    hV_rec hM (k - 1)
  have hVk : V ((k - 1 : ℕ) : ℤ) = W k := by
    dsimp only [V]
    congr 1
    omega
  have hV0 : V 0 = W 1 := by dsimp only [V]; norm_num
  have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rwa [hVk, hV0, hcast_sub] at hbound

/-- Asymptotic convergence to zero for a delayed linear-max recurrence with `p + q < 1`. -/
theorem tendsto_zero_of_delayedMaxRecurrence {V : ℤ → ℝ} {p q : ℝ} {dMax : ℕ} {d : ℕ → ℕ}
    (hhist : ∀ t : ℤ, t ≤ 0 → V t = V 0)
    (hnonneg : ∀ k : ℕ, 0 ≤ V k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1)
    (hdMax : 1 ≤ dMax) (hd : ∀ k : ℕ, d k ≤ dMax)
    (hrec : ∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k) :
    Tendsto (fun k : ℕ ↦ V k) atTop (𝓝 0) := by
  set ρ : ℝ := (p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))
  have hpq_nn : 0 ≤ p + q := add_nonneg hp hq
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hpq_nn _
  have hρ_lt : ρ < 1 := by
    rcases eq_or_lt_of_le hpq_nn with hpq0 | hpq_pos
    · dsimp only [ρ]
      rw [← hpq0, Real.zero_rpow (by positivity)]
      exact zero_lt_one
    · exact Real.rpow_lt_one hpq_nn hpq (by positivity)
  have hlim : Tendsto (fun k : ℕ ↦ ρ ^ k * V 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const (V 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnonneg
    (delayedMaxRecurrence_le hhist hnonneg hp hq hpq hdMax hd hrec)

/-! ### 3. Non-vacuity and hypothesis-sharpness witnesses -/

/-- **Interior positive non-vacuity witness**: with strictly positive parameters `p = 1 / 4`,
`q = 1 / 4`, `dMax = 1`, `d k = 1`, and strictly positive sequence `V t = 1` for `t ≤ 0` and
`V k = (1 / 2) ^ k` for `k ≥ 0`, every hypothesis of `Optimization.delayedMaxRecurrence_le`
holds and yields the geometric decay bound. -/
theorem delayedMaxRecurrence_positive_witness :
    let V : ℤ → ℝ := fun t ↦ if t ≤ 0 then 1 else (1 / 2 : ℝ) ^ t.toNat
    let p : ℝ := 1 / 4
    let q : ℝ := 1 / 4
    let dMax : ℕ := 1
    let d : ℕ → ℕ := fun _ ↦ 1
    (∀ t : ℤ, t ≤ 0 → V t = V 0) ∧
      (∀ k : ℕ, 0 < V k) ∧
      0 < p ∧ 0 < q ∧ p + q < 1 ∧ 1 ≤ dMax ∧
      (∀ k : ℕ, d k ≤ dMax) ∧
      (∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k) ∧
      (∀ k : ℕ, V k ≤ ((p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))) ^ k * V 0) := by
  dsimp only
  let V : ℤ → ℝ := fun t ↦ if t ≤ 0 then 1 else (1 / 2 : ℝ) ^ t.toNat
  let p : ℝ := 1 / 4
  let q : ℝ := 1 / 4
  let dMax : ℕ := 1
  let d : ℕ → ℕ := fun _ ↦ 1
  have hV_nat : ∀ n : ℕ, V (n : ℤ) = (1 / 2 : ℝ) ^ n := fun n ↦ by
    cases n with
    | zero => simp [V]
    | succ m =>
      dsimp only [V]
      split_ifs with hle
      · omega
      · simp
  have hhist : ∀ t : ℤ, t ≤ 0 → V t = V 0 := fun t ht ↦ by simp [V, ht]
  have hpos : ∀ k : ℕ, 0 < V k := fun k ↦ by rw [hV_nat]; positivity
  have hrec : ∀ k : ℕ,
      V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k := by
    intro k
    cases k with
    | zero =>
      have hw : (1 : ℝ) ≤ delayedWindowMax V (((0 : ℕ) : ℤ) - (d 0 : ℤ)) 0 := by
        have hv0 : (1 : ℝ) = V (0 : ℕ) := by simp [V]
        rw [hv0]
        exact le_delayedWindowMax (by dsimp [d]; omega) le_rfl
      have hcast1 : ((0 : ℕ) : ℤ) + 1 = (1 : ℕ) := by norm_num
      rw [hcast1, hV_nat 1, hV_nat 0]
      dsimp only [p, q]
      calc (1 / 2 : ℝ) ^ 1
          = (1 / 4 : ℝ) * (1 / 2) ^ 0 + (1 / 4) * 1 := by norm_num
        _ ≤ (1 / 4 : ℝ) * (1 / 2) ^ 0 +
              (1 / 4) * delayedWindowMax V (((0 : ℕ) : ℤ) - (d 0 : ℤ)) 0 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (a := (1 / 4 : ℝ)) (by norm_num))
    | succ m =>
      have hw : (1 / 2 : ℝ) ^ m ≤
          delayedWindowMax V (((m + 1 : ℕ) : ℤ) - (d (m + 1) : ℤ)) (m + 1) := by
        rw [← hV_nat m]
        exact le_delayedWindowMax (V := V) (a := ((m + 1 : ℕ) : ℤ) - (d (m + 1) : ℤ))
          (b := ((m + 1 : ℕ) : ℤ)) (t := (m : ℤ)) (by dsimp [d]; omega) (by omega)
      have hcast2 : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast2, hV_nat (m + 2), hV_nat (m + 1)]
      dsimp only [p, q]
      have hpow2 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 4 : ℝ) * (1 / 2) ^ m := by ring
      have hpow1 : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (m + 1)) = (1 / 8 : ℝ) * (1 / 2) ^ m := by ring
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      calc (1 / 2 : ℝ) ^ (m + 2)
          ≤ (1 / 4 : ℝ) * (1 / 2) ^ (m + 1) + (1 / 4) * (1 / 2) ^ m := by
            rw [hpow2, hpow1]; linarith
        _ ≤ (1 / 4 : ℝ) * (1 / 2) ^ (m + 1) +
              (1 / 4) * delayedWindowMax V (((m + 1 : ℕ) : ℤ) - (d (m + 1) : ℤ)) (m + 1) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (a := (1 / 4 : ℝ)) (by norm_num))
  have hbound := delayedMaxRecurrence_le hhist (fun k ↦ (hpos k).le) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (fun _ ↦ le_rfl) hrec
  exact ⟨hhist, hpos, by norm_num, by norm_num, by norm_num, le_rfl, fun _ ↦ le_rfl, hrec, hbound⟩

/-- **Nontrivial geometric attainment witness (exactness at `k = 2`)**: for `p = 0`, `q = 1 / 4`,
`dMax = 1`, `d k = 1`, and the staircase sequence `V t = 1` for `t ≤ 0` and
`V k = (1 / 4) ^ ((k + 1) / 2)` for `k ≥ 0`, all hypotheses of
`Optimization.delayedMaxRecurrence_le` hold and exact equality holds at `k = 2`. -/
theorem delayedMaxRecurrence_exact_witness :
    let V : ℤ → ℝ := fun t ↦ if t ≤ 0 then 1 else (1 / 4 : ℝ) ^ ((t.toNat + 1) / 2)
    let p : ℝ := 0
    let q : ℝ := 1 / 4
    let dMax : ℕ := 1
    let d : ℕ → ℕ := fun _ ↦ 1
    (∀ t : ℤ, t ≤ 0 → V t = V 0) ∧
      (∀ k : ℕ, 0 < V k) ∧
      0 ≤ p ∧ 0 < q ∧ p + q < 1 ∧ 1 ≤ dMax ∧
      (∀ k : ℕ, d k ≤ dMax) ∧
      (∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k) ∧
      V 2 = ((p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))) ^ 2 * V 0 := by
  dsimp only
  let V : ℤ → ℝ := fun t ↦ if t ≤ 0 then 1 else (1 / 4 : ℝ) ^ ((t.toNat + 1) / 2)
  let p : ℝ := 0
  let q : ℝ := 1 / 4
  let dMax : ℕ := 1
  let d : ℕ → ℕ := fun _ ↦ 1
  have hV_nat : ∀ n : ℕ, V (n : ℤ) = (1 / 4 : ℝ) ^ ((n + 1) / 2) := fun n ↦ by
    cases n with
    | zero => simp [V]
    | succ m =>
      dsimp only [V]
      split_ifs with hle
      · omega
      · simp
  have hhist : ∀ t : ℤ, t ≤ 0 → V t = V 0 := fun t ht ↦ by simp [V, ht]
  have hpos : ∀ k : ℕ, 0 < V k := fun k ↦ by rw [hV_nat]; positivity
  have hrec : ∀ k : ℕ,
      V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k := by
    intro k
    cases k with
    | zero =>
      have hw : delayedWindowMax V ((0 : ℕ) - (1 : ℕ)) (0 : ℕ) = 1 := by
        refine le_antisymm ?_ ?_
        · refine delayedWindowMax_le (by norm_num) fun t _ htb ↦ ?_
          have ht0 : t ≤ 0 := by omega
          dsimp only [V]
          split_ifs
          exact le_rfl
        · have hv0 : (1 : ℝ) = V (0 : ℕ) := by simp [V]
          rw [hv0]
          exact le_delayedWindowMax (by norm_num) le_rfl
      have hcast1 : ((0 : ℕ) : ℤ) + 1 = (1 : ℕ) := by norm_num
      have hd0 : d 0 = 1 := rfl
      rw [hd0, hcast1, hV_nat 1]
      dsimp only [p, q]
      rw [hw]
      norm_num
    | succ m =>
      have hw : delayedWindowMax V (((m + 1 : ℕ) : ℤ) - (1 : ℕ)) ((m + 1 : ℕ) : ℤ) =
          (1 / 4 : ℝ) ^ ((m + 1) / 2) := by
        refine le_antisymm ?_ ?_
        · refine delayedWindowMax_le (by omega) fun t hat htb ↦ ?_
          have ht0 : 0 ≤ t := by omega
          have ht_eq : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
          have hm_le : (m + 1) / 2 ≤ (t.toNat + 1) / 2 := by omega
          rw [← ht_eq, hV_nat]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le
        · have hcast_m : (((m + 1 : ℕ) : ℤ) - (1 : ℕ)) = (m : ℤ) := by push_cast; ring
          rw [← hV_nat m, hcast_m]
          exact le_delayedWindowMax le_rfl (by omega)
      have hcast2 : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
      have hdm : d (m + 1) = 1 := rfl
      rw [hdm, hcast2, hV_nat (m + 2)]
      dsimp only [p, q]
      rw [hw, zero_mul, zero_add]
      have hdiv : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      rw [hdiv, pow_succ']
  have hexact : V 2 = ((p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))) ^ 2 * V 0 := by
    have hv2 : V 2 = 1 / 4 := by
      have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
      rw [h2, hV_nat 2]
      norm_num
    have hv0 : V 0 = 1 := by simp [V]
    rw [hv2, hv0, mul_one]
    dsimp only [p, q, dMax]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (1 : ℝ) / (1 + ((1 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    have hbase : (0 : ℝ) + 1 / 4 = 1 / 4 := by norm_num
    rw [hbase, hexp, Real.rpow_one]
  exact ⟨hhist, hpos, le_rfl, by norm_num, by norm_num, le_rfl, fun _ ↦ le_rfl, hrec, hexact⟩

/-- **Sharpness counterexample 1 (necessity of strict contraction `p + q < 1`)**: when `p + q = 1`
(specifically `p = 1 / 2`, `q = 1 / 2`, `dMax = 1`, `d k = 1`), the constant sequence `V t = 1`
satisfies all remaining hypotheses of `Optimization.delayedMaxRecurrence_le`, yet `V k = 1`
does not converge to `0`. -/
theorem not_tendsto_zero_delayedMaxRecurrence_of_sum_eq_one :
    let V : ℤ → ℝ := fun _ ↦ 1
    let p : ℝ := 1 / 2
    let q : ℝ := 1 / 2
    let dMax : ℕ := 1
    let d : ℕ → ℕ := fun _ ↦ 1
    (∀ t : ℤ, t ≤ 0 → V t = V 0) ∧
      (∀ k : ℕ, 0 ≤ V k) ∧
      0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ 1 ≤ dMax ∧
      (∀ k : ℕ, d k ≤ dMax) ∧
      (∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k) ∧
      ¬ Tendsto (fun k : ℕ ↦ V k) atTop (𝓝 0) := by
  dsimp only
  let V : ℤ → ℝ := fun _ ↦ 1
  let p : ℝ := 1 / 2
  let q : ℝ := 1 / 2
  let dMax : ℕ := 1
  let d : ℕ → ℕ := fun _ ↦ 1
  have hrec : ∀ k : ℕ,
      V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k := by
    intro k
    have hdk : d k = 1 := rfl
    rw [hdk]
    have hw : delayedWindowMax V ((k : ℤ) - (1 : ℕ)) k = 1 := by
      refine le_antisymm ?_ ?_
      · exact delayedWindowMax_le (by omega) fun _ _ _ ↦ le_rfl
      · exact le_delayedWindowMax (V := V) (a := (k : ℤ) - (1 : ℕ)) (b := (k : ℤ))
          (t := (k : ℤ)) (by omega) le_rfl
    rw [hw]
    dsimp only [V, p, q]
    norm_num
  have hnot_lim : ¬ Tendsto (fun k : ℕ ↦ V k) atTop (𝓝 0) := by
    intro h
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 h)
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ zero_le_one, by norm_num, by norm_num, by norm_num, le_rfl,
    fun _ ↦ le_rfl, hrec, hnot_lim⟩

/-- **Sharpness counterexample 2 (necessity of the negative-time history condition)**: omitting
`∀ t : ℤ, t ≤ 0 → V t = V 0` invalidates `Optimization.delayedMaxRecurrence_le`: with `p = 1 / 4`,
`q = 1 / 2`, `dMax = 1`, `d k = 1`, and `V (-1) = 8`, `V 0 = 1`, `V 1 = 4`, `V t = 0` (`t ≥ 2`),
all nonnegative-time hypotheses hold, yet `V 1 = 4 > ((p + q) ^ (1 / (1 + dMax))) ^ 1 * V 0`. -/
theorem not_delayedMaxRecurrence_without_history_bound :
    let V : ℤ → ℝ := fun t ↦ if t < 0 then 8 else if t = 0 then 1 else if t = 1 then 4 else 0
    let p : ℝ := 1 / 4
    let q : ℝ := 1 / 2
    let dMax : ℕ := 1
    let d : ℕ → ℕ := fun _ ↦ 1
    (∀ k : ℕ, 0 ≤ V k) ∧
      0 ≤ p ∧ 0 ≤ q ∧ p + q < 1 ∧ 1 ≤ dMax ∧
      (∀ k : ℕ, d k ≤ dMax) ∧
      (∀ k : ℕ, V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k) ∧
      ¬ (∀ k : ℕ, V k ≤ ((p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))) ^ k * V 0) := by
  dsimp only
  let V : ℤ → ℝ := fun t ↦ if t < 0 then 8 else if t = 0 then 1 else if t = 1 then 4 else 0
  let p : ℝ := 1 / 4
  let q : ℝ := 1 / 2
  let dMax : ℕ := 1
  let d : ℕ → ℕ := fun _ ↦ 1
  have hV_nn : ∀ t : ℤ, 0 ≤ V t := fun t ↦ by
    dsimp only [V]
    split_ifs <;> norm_num
  have hrec : ∀ k : ℕ,
      V ((k : ℤ) + 1) ≤ p * V k + q * delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k := by
    intro k
    cases k with
    | zero =>
      have hw : delayedWindowMax V ((0 : ℕ) - (1 : ℕ)) (0 : ℕ) = 8 := by
        refine le_antisymm ?_ ?_
        · refine delayedWindowMax_le (by norm_num) fun t hat htb ↦ ?_
          dsimp only [V]
          split_ifs <;> norm_num
        · have hm1 : (8 : ℝ) = V (-1) := by simp [V]
          rw [hm1]
          exact le_delayedWindowMax (by norm_num) (by norm_num)
      have hv1 : V (((0 : ℕ) : ℤ) + 1) = 4 := by norm_num [V]
      have hv0 : V (0 : ℕ) = 1 := by simp [V]
      have hd0 : d 0 = 1 := rfl
      rw [hd0, hv1, hv0, hw]
      dsimp only [p, q]
      norm_num
    | succ m =>
      have hV_ge2 : ∀ t : ℤ, 2 ≤ t → V t = 0 := fun t ht ↦ by
        dsimp only [V]
        split_ifs <;> first | rfl | omega
      have hv_next : V (((m + 1 : ℕ) : ℤ) + 1) = 0 := hV_ge2 _ (by omega)
      have hw_nn : 0 ≤ delayedWindowMax V (((m + 1 : ℕ) : ℤ) - (d (m + 1) : ℤ)) (m + 1) :=
        delayedWindowMax_nonneg fun t _ _ ↦ hV_nn t
      have hv_nn : 0 ≤ V (m + 1) := hV_nn _
      rw [hv_next]
      exact add_nonneg (mul_nonneg (by norm_num) hv_nn) (mul_nonneg (by norm_num) hw_nn)
  have hnot_bound :
      ¬ (∀ k : ℕ, V k ≤ ((p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ)))) ^ k * V 0) := by
    intro h
    have h1 := h 1
    have hv1 : V (1 : ℕ) = 4 := by norm_num [V]
    have hv0 : V 0 = 1 := by simp [V]
    rw [hv1, hv0, pow_one, mul_one] at h1
    have hrpow : (p + q) ^ ((1 : ℝ) / (1 + (dMax : ℝ))) ≤ 1 := by
      dsimp only [p, q, dMax]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact ⟨fun k ↦ hV_nn k, by norm_num, by norm_num, by norm_num, le_rfl, fun _ ↦ le_rfl, hrec,
    hnot_bound⟩

end Optimization
