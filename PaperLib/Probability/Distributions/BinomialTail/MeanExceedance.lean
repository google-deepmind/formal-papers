/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Jogdeo–Samuels and Greenberg–Mohri Binomial Mean-Exceedance Anticoncentration

Quantitative lower bounds on the probability that a binomial random variable `Bin(n, p)` exceeds
or meets its expectation `n * p`:
1. **Poisson–Binomial upper-ratio inequality and dual Robin Hood tail smoothing**: for success
   probabilities in `[0, q]` with `q ≤ 1`, `(r : ℝ) * (1 - q) * P(r) ≤ (m + 1 - r) * q * P(r - 1)`,
   yielding `P(r) ≤ P(r - 1)` when `q = r / (m + 1)` and monotonicity of upper tails under
   sum-preserving, product-increasing two-coordinate swaps.
2. **Jogdeo–Samuels (1968) constant-mean monotonicity**: for integers `1 ≤ r < k`,
   `Bin(k, r / k).real (Set.Ici (r + 1))` is nondecreasing in `k`, hence bounded below by
   `((r : ℝ) / (r + 1)) ^ (r + 1) ≥ 1 / 4`.
3. **Greenberg–Mohri (2014) mean-exceedance anticoncentration**: strict exceedance `≥ 1 / 4` for
   `1 / n < p < 1` (and `1 / n ≤ p < 1`), weak exceedance `≥ 1 / 4` for `1 / n < p ≤ 1`, the global
   bound `min p (1 / 4) ≤ Bin(n, p).real {k | n * p ≤ k}` for all `1 ≤ n` and `p ∈ [0, 1]`, the
   symmetric `p = 1 / 2` bound `≥ 1 / 2`, and sharpness witnesses at `(2, 1 / 2)`, `(n, 1)`, and
   `(3, 17 / 50)`.

## Main declarations

* `ProbabilityTheory.binomial_real_Ici_div_le_succ`:
  Jogdeo–Samuels constant-mean monotonicity step from `k` to `k + 1`.
* `ProbabilityTheory.pow_div_succ_le_binomial_real_Ici_div`:
  Jogdeo–Samuels lower bound `((r : ℝ) / (r + 1)) ^ (r + 1) ≤ Bin(k, r / k).real (Set.Ici (r + 1))`.
* `ProbabilityTheory.one_fourth_le_pow_div_succ`:
  monotonicity lower bound `1 / 4 ≤ ((r : ℝ) / (r + 1)) ^ (r + 1)` for `1 ≤ r`.
* `ProbabilityTheory.one_fourth_le_binomial_real_gt_mean_of_inv_le`,
  `ProbabilityTheory.one_fourth_le_binomial_real_gt_mean`:
  strict mean-exceedance lower bound `1 / 4 ≤ Bin(n, p).real {k | n * p < k}`.
* `ProbabilityTheory.one_fourth_le_binomial_real_ge_mean_of_inv_lt`:
  weak mean-exceedance lower bound `1 / 4 ≤ Bin(n, p).real {k | n * p ≤ k}` for `1 / n < p`.
* `ProbabilityTheory.min_le_binomial_real_ge_mean`,
  `ProbabilityTheory.le_binomial_real_ge_mean_of_le_one_fourth`:
  Greenberg–Mohri global bound `min p (1 / 4) ≤ Bin(n, p).real {k | n * p ≤ k}` and small-`p`
  corollary.
* `ProbabilityTheory.one_half_le_binomial_real_half_ge_half`:
  symmetric binomial median/mean bound `1 / 2 ≤ Bin(n, 1 / 2).real {k | n / 2 ≤ k}`.
* `ProbabilityTheory.binomial_real_two_half_gt_mean_eq_one_fourth`,
  `ProbabilityTheory.binomial_real_prob_one_gt_mean_eq_zero`,
  `ProbabilityTheory.binomial_real_three_ge_mean_lt_self_witness`:
  attainment and hypothesis-sharpness witnesses.

## References

* Reese Pathak, Cong Ma, *On the design-dependent suboptimality of the Lasso*, arXiv:2402.00382
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators unitInterval

namespace ProbabilityTheory

private lemma binomial_real_Ici_eq_sum (n : ℕ) (p : unitInterval) (m : ℕ) :
    Bin(n, p).real (Set.Ici m) =
      ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) :=
  (TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p).trans
    (TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p).symm

private lemma binomial_real_Ici_mono {n m : ℕ} {p q : unitInterval} (hpq : (p : ℝ) ≤ (q : ℝ)) :
    Bin(n, p).real (Set.Ici m) ≤ Bin(n, q).real (Set.Ici m) := by
  change Bin(n, p).real {k | m ≤ k} ≤ Bin(n, q).real {k | m ≤ k}
  rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
  exact TauCeti.regularizedIncompleteBeta_monotone _ _ hpq

/-! ### Poisson–Binomial upper-ratio inequality and dual Robin Hood swap -/

private def pbProb : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | p :: ps, 0 => (1 - p) * pbProb ps 0
  | p :: ps, k + 1 => (1 - p) * pbProb ps (k + 1) + p * pbProb ps k

private lemma pbProb_nonneg : ∀ (ps : List ℝ), (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) → ∀ k, 0 ≤ pbProb ps k
  | [], _, 0 => zero_le_one
  | [], _, _ + 1 => le_rfl
  | p :: ps, hps, 0 => mul_nonneg (sub_nonneg.mpr (hps p List.mem_cons_self).2)
      (pbProb_nonneg ps (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) 0)
  | p :: ps, hps, k + 1 =>
    have hp := hps p List.mem_cons_self
    have hps' := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (pbProb_nonneg ps hps' (k + 1)))
      (mul_nonneg hp.1 (pbProb_nonneg ps hps' k))

private lemma pbProb_eq_zero_of_length_lt :
    ∀ (ps : List ℝ) {k : ℕ}, ps.length < k → pbProb ps k = 0
  | [], _ + 1, _ => rfl
  | _ :: _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: ps, k + 1, hk => by
    have hk' : ps.length < k := by simpa using hk
    simp [pbProb, pbProb_eq_zero_of_length_lt ps hk',
      pbProb_eq_zero_of_length_lt ps (hk'.trans (Nat.lt_succ_self k))]

private lemma pbProb_replicate (n : ℕ) (p : ℝ) (k : ℕ) :
    pbProb (List.replicate n p) k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [pbProb]
  | succ n ih => cases k with
    | zero => simp [List.replicate_succ, pbProb, ih 0]; ring
    | succ k =>
      simp only [List.replicate_succ, pbProb, ih (k + 1), ih k]
      rcases le_or_gt (k + 1) n with hkn | hkn
      · rw [show n + 1 - (k + 1) = n - k by omega, Nat.choose_succ_succ', Nat.cast_add,
          show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with rfl | _
        · simp [pow_succ]; ring
        · simp [Nat.choose_eq_zero_of_lt hkn, Nat.choose_eq_zero_of_lt (by omega : n < k),
            Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]

private lemma pbProb_perm {ps qs : List ℝ} (h : ps.Perm qs) (k : ℕ) :
    pbProb ps k = pbProb qs k := by
  induction h generalizing k with
  | nil => rfl
  | cons _ _ ih => cases k <;> simp [pbProb, ih]
  | swap _ _ _ =>
    cases k with
    | zero => simp [pbProb]; ring
    | succ k => cases k <;> simp [pbProb] <;> ring
  | trans _ _ ih1 ih2 => exact (ih1 k).trans (ih2 k)

private lemma pbProb_upper_ratio (ps : List ℝ) {q : ℝ} (hq1 : q ≤ 1)
    (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) * (1 - q) * pbProb ps r ≤
      ((ps.length + 1 - r : ℕ) : ℝ) * q * pbProb ps (r - 1) := by
  induction ps generalizing r with
  | nil =>
    rcases r with _ | r; · omega
    simp [pbProb]
  | cons p ps ih =>
    have hp : 0 ≤ p ∧ p ≤ q := hps p List.mem_cons_self
    have hps_q : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ q := fun x hx ↦ hps x (List.mem_cons_of_mem p hx)
    have hps_01 : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ ⟨(hps_q x hx).1, (hps_q x hx).2.trans hq1⟩
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (hp.2.trans hq1)
    have hpq_cross : p * (1 - q) ≤ q * (1 - p) := by linarith
    rcases lt_or_ge (ps.length + 1) r with hlen | hlen
    · have hz : pbProb (p :: ps) r = 0 :=
        pbProb_eq_zero_of_length_lt (p :: ps) (by simpa using hlen)
      have hsub : (p :: ps).length + 1 - r = 0 := by simp only [List.length_cons]; omega
      rw [hz, hsub]
      simp
    · rcases eq_or_lt_of_le hr with rfl | hr2
      · simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_one, one_mul,
          pbProb]
        have ih1 := ih hps_q (le_rfl : 1 ≤ 1)
        simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_one, one_mul] at ih1
        have hterm1 : (1 - p) * ((1 - q) * pbProb ps 1) ≤
            (ps.length : ℝ) * q * ((1 - p) * pbProb ps 0) := by
          linarith [mul_le_mul_of_nonneg_left ih1 hp1]
        have hterm2 : p * (1 - q) * pbProb ps 0 ≤ q * (1 - p) * pbProb ps 0 :=
          mul_le_mul_of_nonneg_right hpq_cross (pbProb_nonneg ps hps_01 0)
        push_cast
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
        have ih_hi := ih hps_q (by omega : 1 ≤ k + 2)
        have ih_lo := ih hps_q (by omega : 1 ≤ k + 1)
        rw [show k + 2 - 1 = k + 1 by omega] at ih_hi ⊢
        simp only [Nat.add_sub_cancel] at ih_lo
        have h1 : (1 - p) * (((k + 2 : ℕ) : ℝ) * (1 - q) * pbProb ps (k + 2)) ≤
            ((ps.length + 1 - (k + 2) : ℕ) : ℝ) * q * ((1 - p) * pbProb ps (k + 1)) := by
          linarith [mul_le_mul_of_nonneg_left ih_hi hp1]
        have h2 : p * (1 - q) * pbProb ps (k + 1) ≤ q * ((1 - p) * pbProb ps (k + 1)) := by
          linarith [mul_le_mul_of_nonneg_right hpq_cross (pbProb_nonneg ps hps_01 (k + 1))]
        have h3 : p * (((k + 1 : ℕ) : ℝ) * (1 - q) * pbProb ps (k + 1)) ≤
            ((ps.length + 1 - (k + 1) : ℕ) : ℝ) * q * (p * pbProb ps k) := by
          linarith [mul_le_mul_of_nonneg_left ih_lo hp.1]
        have hcast1 : ((ps.length + 1 - (k + 2) : ℕ) : ℝ) + 1 =
            (((p :: ps).length + 1 - (k + 2) : ℕ) : ℝ) := by
          simp only [List.length_cons]
          exact_mod_cast (by omega : ps.length + 1 - (k + 2) + 1 = ps.length + 1 + 1 - (k + 2))
        have hcast2 : ps.length + 1 - (k + 1) = (p :: ps).length + 1 - (k + 2) := by
          simp only [List.length_cons]; omega
        rw [hcast2] at h3
        have hlhs : ((k + 2 : ℕ) : ℝ) * (1 - q) * pbProb (p :: ps) (k + 2) =
            (1 - p) * (((k + 2 : ℕ) : ℝ) * (1 - q) * pbProb ps (k + 2)) +
              p * (1 - q) * pbProb ps (k + 1) +
              p * (((k + 1 : ℕ) : ℝ) * (1 - q) * pbProb ps (k + 1)) := by
          simp only [pbProb]; push_cast; ring
        have hrhs : (((p :: ps).length + 1 - (k + 2) : ℕ) : ℝ) * q * pbProb (p :: ps) (k + 1) =
            (((ps.length + 1 - (k + 2) : ℕ) : ℝ) + 1) * q * ((1 - p) * pbProb ps (k + 1)) +
              (((p :: ps).length + 1 - (k + 2) : ℕ) : ℝ) * q * (p * pbProb ps k) := by
          rw [hcast1]; simp only [pbProb]; ring
        linarith

private lemma pbProb_le_pred_of_le_div (ps : List ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hr_le : r ≤ ps.length + 1)
    (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ (r : ℝ) / ((ps.length : ℝ) + 1)) :
    pbProb ps r ≤ pbProb ps (r - 1) := by
  rcases eq_or_lt_of_le hr_le with rfl | hr_lt
  · rw [pbProb_eq_zero_of_length_lt ps (Nat.lt_succ_self _)]
    refine pbProb_nonneg ps (fun p hp ↦ ⟨(hps p hp).1, (hps p hp).2.trans ?_⟩) _
    push_cast
    exact div_le_one_of_le₀ le_rfl (by positivity)
  · set q : ℝ := (r : ℝ) / ((ps.length : ℝ) + 1)
    have hden : (0 : ℝ) < (ps.length : ℝ) + 1 := by positivity
    have hq_lt : q < 1 := (div_lt_one hden).mpr (by exact_mod_cast hr_lt)
    have hpos : 0 < (r : ℝ) * (1 - q) :=
      mul_pos (by exact_mod_cast hr) (sub_pos.mpr hq_lt)
    have hbalance : ((ps.length + 1 - r : ℕ) : ℝ) * q = (r : ℝ) * (1 - q) := by
      rw [Nat.cast_sub hr_le]
      simp only [q]
      push_cast
      field_simp [hden.ne']
    have hrat := pbProb_upper_ratio ps hq_lt.le hps hr
    rw [hbalance] at hrat
    exact le_of_mul_le_mul_left hrat hpos

private def pbTail (ps : List ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico m (ps.length + 1), pbProb ps j

private lemma pbTail_perm {ps qs : List ℝ} (h : ps.Perm qs) (m : ℕ) :
    pbTail ps m = pbTail qs m := by
  simp only [pbTail, h.length_eq]
  exact Finset.sum_congr rfl fun j _ ↦ pbProb_perm h j

private lemma pbTail_cons_succ (a : ℝ) (ps : List ℝ) (r : ℕ) :
    pbTail (a :: ps) (r + 1) = pbTail ps (r + 1) + a * pbProb ps r := by
  simp only [pbTail, List.length_cons]
  rcases le_or_gt (r + 1) (ps.length + 1) with hr | hr
  · have hc : ∀ j ∈ Finset.Ico (r + 1) (ps.length + 2),
        pbProb (a :: ps) j = (1 - a) * pbProb ps j + a * pbProb ps (j - 1) := fun j hj ↦ by
      rcases j with _ | j'
      · exact absurd (Finset.mem_Ico.mp hj).1 (by omega)
      · simp [pbProb]
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ j ∈ Finset.Ico (r + 1) (ps.length + 2), pbProb ps j =
        ∑ j ∈ Finset.Ico (r + 1) (ps.length + 1), pbProb ps j by
        rw [Finset.sum_Ico_succ_top hr, pbProb_eq_zero_of_length_lt ps (Nat.lt_succ_self _),
          add_zero],
      show ∑ j ∈ Finset.Ico (r + 1) (ps.length + 2), pbProb ps (j - 1) =
        pbProb ps r + ∑ j ∈ Finset.Ico (r + 1) (ps.length + 1), pbProb ps j by
        rw [← Finset.sum_Ico_add (fun j ↦ pbProb ps (j - 1)) r (ps.length + 1) 1]
        simpa [Nat.add_sub_cancel_left] using
          Finset.sum_eq_sum_Ico_succ_bot (f := fun j ↦ pbProb ps j) hr]
    ring
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega),
      Finset.sum_empty, Finset.sum_empty, pbProb_eq_zero_of_length_lt ps (by omega)]
    ring

private lemma pbTail_two_cons_succ (u v : ℝ) (ws : List ℝ) {r : ℕ} (hr : 1 ≤ r) :
    pbTail (u :: v :: ws) (r + 1) =
      pbTail ws (r + 1) + (u + v) * pbProb ws r + u * v * (pbProb ws (r - 1) - pbProb ws r) := by
  rcases r with _ | r
  · omega
  · simp only [pbTail_cons_succ, pbProb, Nat.add_sub_cancel]
    ring

private lemma pbTail_dual_robinHood {p₁ p₂ q₁ q₂ : ℝ} {ws : List ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hsum : p₁ + p₂ = q₁ + q₂) (hprod : p₁ * p₂ ≤ q₁ * q₂)
    (hmode : pbProb ws r ≤ pbProb ws (r - 1)) :
    pbTail (p₁ :: p₂ :: ws) (r + 1) ≤ pbTail (q₁ :: q₂ :: ws) (r + 1) := by
  rw [pbTail_two_cons_succ p₁ p₂ ws hr, pbTail_two_cons_succ q₁ q₂ ws hr, hsum]
  nlinarith [sub_nonneg.mpr hmode]

private lemma pbTail_replicate_eq_binomial (n : ℕ) (p : unitInterval) (m : ℕ) :
    pbTail (List.replicate n (p : ℝ)) m = Bin(n, p).real (Set.Ici m) := by
  simp only [pbTail, List.length_replicate,
    show Finset.Ico m (n + 1) = Finset.Icc m n from by ext j; simp]
  rw [binomial_real_Ici_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ pbProb_replicate n p j

/-! ### Jogdeo–Samuels constant-mean monotonicity and `1 / 4` power bound -/

/-- **Jogdeo–Samuels constant-mean binomial tail monotonicity step**: for integers `1 ≤ r` and
`r < k`, the upper tail `Bin(k, r / k).real (Set.Ici (r + 1))` does not decrease when `(k, r / k)`
is replaced by `(k + 1, r / (k + 1))`. -/
theorem binomial_real_Ici_div_le_succ {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    Bin(k, ⟨(r : ℝ) / k, div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg k),
        div_le_one_of_le₀ (Nat.cast_le.mpr hrk.le) (Nat.cast_nonneg k)⟩).real
      (Set.Ici (r + 1)) ≤
    Bin(k + 1, ⟨(r : ℝ) / (k + 1), div_nonneg (Nat.cast_nonneg r) (by positivity),
        div_le_one_of_le₀ (by exact_mod_cast hrk.le.trans (Nat.le_succ k))
          (by positivity)⟩).real
      (Set.Ici (r + 1)) := by
  set p : ℝ := (r : ℝ) / k
  set q : ℝ := (r : ℝ) / ((k : ℝ) + 1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrk)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg r) hk_pos.le
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg r) hk1_pos.le
  have hqp : q ≤ p := div_le_div_of_nonneg_left (Nat.cast_nonneg r) hk_pos (by linarith)
  let vL : ℕ → List ℝ :=
    fun s ↦ List.replicate s q ++ List.replicate (k - s) p ++ [(s : ℝ) * (p - q)]
  have hstep : ∀ s < k, pbTail (vL s) (r + 1) ≤ pbTail (vL (s + 1)) (r + 1) := fun s hs ↦ by
    let ws := List.replicate s q ++ List.replicate (k - s - 1) p
    have hperm0 : (vL s).Perm (p :: ((s : ℝ) * (p - q)) :: ws) := by
      dsimp only [vL, ws]
      rw [show k - s = (k - s - 1) + 1 by omega, List.replicate_succ]
      exact (List.perm_append_singleton _ _).trans
        ((List.perm_middle.cons _).trans (List.Perm.swap _ _ _))
    have hperm1 : (vL (s + 1)).Perm (q :: (((s + 1 : ℕ) : ℝ) * (p - q)) :: ws) := by
      dsimp only [vL, ws]
      rw [show k - (s + 1) = k - s - 1 by omega, List.replicate_succ, List.cons_append]
      exact (List.perm_append_singleton _ _).trans (List.Perm.swap _ _ _)
    rw [pbTail_perm hperm0, pbTail_perm hperm1]
    have hprod : p * ((s : ℝ) * (p - q)) ≤ q * (((s + 1 : ℕ) : ℝ) * (p - q)) := by
      have hks : 0 ≤ (k : ℝ) - s := sub_nonneg.mpr (Nat.cast_le.mpr hs.le)
      have hd : q * (((s + 1 : ℕ) : ℝ) * (p - q)) - p * ((s : ℝ) * (p - q)) =
          ((k : ℝ) - s) * (r : ℝ) ^ 2 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        simp only [p, q]; push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
      linarith [show 0 ≤ ((k : ℝ) - s) * (r : ℝ) ^ 2 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) by
        positivity]
    have hws_len : ws.length = k - 1 := by simp [ws]; omega
    have hws_len1 : (ws.length : ℝ) + 1 = k := by
      rw [hws_len, Nat.cast_sub (by omega : 1 ≤ k)]; ring
    have hmode : pbProb ws r ≤ pbProb ws (r - 1) := by
      refine pbProb_le_pred_of_le_div ws hr (by omega) fun w hw ↦ ?_
      rw [hws_len1]
      simp only [ws, List.mem_append, List.mem_replicate] at hw
      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hq0, hqp⟩
      · exact ⟨hp0, le_rfl⟩
    exact pbTail_dual_robinHood hr (by push_cast; ring) hprod hmode
  have hrec : ∀ s ≤ k, pbTail (vL 0) (r + 1) ≤ pbTail (vL s) (r + 1) := fun s hs ↦ by
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact (ih (by omega)).trans (hstep s (by omega))
  have hperm0 : (vL 0).Perm (0 :: List.replicate k p) := by simp [vL]
  have hpermk : (vL k).Perm (List.replicate (k + 1) q) := by
    have hkq : (k : ℝ) * (p - q) = q := by
      simp only [p, q]; field_simp [hk_pos.ne', hk1_pos.ne']; ring
    simp [vL, hkq, List.replicate_succ]
  have hc := hrec k le_rfl
  rw [pbTail_perm hperm0, pbTail_cons_succ, zero_mul, add_zero, pbTail_perm hpermk] at hc
  rwa [← pbTail_replicate_eq_binomial, ← pbTail_replicate_eq_binomial]

/-- **Jogdeo–Samuels constant-mean binomial tail lower bound**: for integers `1 ≤ r` and `r < k`,
`((r : ℝ) / (r + 1)) ^ (r + 1) ≤ Bin(k, r / k).real (Set.Ici (r + 1))`. -/
theorem pow_div_succ_le_binomial_real_Ici_div {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    ((r : ℝ) / (r + 1)) ^ (r + 1) ≤
      Bin(k, ⟨(r : ℝ) / k, div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg k),
          div_le_one_of_le₀ (Nat.cast_le.mpr hrk.le) (Nat.cast_nonneg k)⟩).real
        (Set.Ici (r + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hrk)
  have hcongr : ∀ {n₁ n₂ : ℕ} {p₁ p₂ : unitInterval},
      n₁ = n₂ → (p₁ : ℝ) = (p₂ : ℝ) →
      Bin(n₁, p₁).real (Set.Ici (r + 1)) = Bin(n₂, p₂).real (Set.Ici (r + 1)) := by
    rintro n _ ⟨p, hp⟩ ⟨_, hq⟩ rfl hpq
    dsimp only at hpq
    subst hpq
    rfl
  induction d with
  | zero =>
    rw [binomial_real_Ici_eq_sum]
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, pow_zero, mul_one]
    push_cast
    rfl
  | succ d ih =>
    have hm : r < r + 1 + d := by omega
    refine (ih hm).trans ((binomial_real_Ici_div_le_succ hr hm).trans_eq ?_)
    exact hcongr (by omega) (by dsimp only; push_cast; ring)

private lemma one_add_mul_le_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ (n + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : 1 + ((n + 1 : ℕ) : ℝ) * x ≤ (1 + (n : ℝ) * x) * (1 + x) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
    exact hexp.trans hmul

/-- For every integer `1 ≤ r`, `(1 / 4 : ℝ) ≤ ((r : ℝ) / (r + 1)) ^ (r + 1)`, with equality at
`r = 1`. -/
theorem one_fourth_le_pow_div_succ {r : ℕ} (hr : 1 ≤ r) :
    (1 / 4 : ℝ) ≤ ((r : ℝ) / (r + 1)) ^ (r + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => norm_num
  | succ d ih =>
    refine ih (by omega) |>.trans ?_
    set m : ℕ := 1 + d
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 1 ≤ m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hsplit : ((m : ℝ) + 1) / ((m : ℝ) + 2) =
        ((m : ℝ) / ((m : ℝ) + 1)) * (1 + 1 / ((m : ℝ) * ((m : ℝ) + 2))) := by
      field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne']; ring
    have hbern := one_add_mul_le_pow_of_nonneg
      (by positivity : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 2))) (m + 1)
    have hfac_gt : 1 ≤ (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
        (1 + 1 / ((m : ℝ) * ((m : ℝ) + 2))) ^ (m + 1) := by
      have h1 : (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
          (1 + ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 2)))) =
          1 + 1 / ((m : ℝ) * ((m : ℝ) + 2) ^ 2) := by
        push_cast; field_simp [hm_pos.ne', hm2_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2))
      linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) * ((m : ℝ) + 2) ^ 2) by positivity]
    have hgoal_eq : (((1 + (d + 1) : ℕ) : ℝ) / (((1 + (d + 1) : ℕ) : ℝ) + 1)) ^
        (1 + (d + 1) + 1) =
        (((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1)) *
          ((((m : ℝ) + 1) / ((m : ℝ) + 2)) *
            (1 + 1 / ((m : ℝ) * ((m : ℝ) + 2))) ^ (m + 1)) := by
      have hm_eq : ((1 + (d + 1) : ℕ) : ℝ) = (m : ℝ) + 1 := by simp [m]; ring
      have hexp_eq : 1 + (d + 1) + 1 = (m + 1) + 1 := by omega
      rw [hm_eq, hexp_eq, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, pow_succ, hsplit, mul_pow]
      ring
    rw [hgoal_eq]
    exact le_mul_of_one_le_right (by positivity) hfac_gt

/-! ### Greenberg–Mohri mean-exceedance anticoncentration and sharpness witnesses -/

/-- **Greenberg–Mohri strict mean-exceedance bound (including boundary `p = 1 / n`)**: for `1 ≤ n`
and `p : unitInterval` with `1 / (n : ℝ) ≤ (p : ℝ)` and `(p : ℝ) < 1`,
`(1 / 4 : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) < (k : ℝ)}`. -/
theorem one_fourth_le_binomial_real_gt_mean_of_inv_le {n : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hp_ge : 1 / (n : ℝ) ≤ (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    (1 / 4 : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) < (k : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp_ge : 1 ≤ (n : ℝ) * (p : ℝ) := by
    have h := (div_le_iff₀ hn_pos).mp hp_ge
    linarith
  have hnp_lt : (n : ℝ) * (p : ℝ) < n := by nlinarith
  set r : ℕ := ⌊(n : ℝ) * (p : ℝ)⌋₊
  have hr1 : 1 ≤ r := (Nat.one_le_floor_iff _).mpr hnp_ge
  have hr_le_np : (r : ℝ) ≤ (n : ℝ) * (p : ℝ) := Nat.floor_le (by positivity)
  have hrn : r < n := Nat.cast_lt.mp (hr_le_np.trans_lt hnp_lt)
  have hset : {k : ℕ | (n : ℝ) * (p : ℝ) < (k : ℝ)} = Set.Ici (r + 1) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← Nat.floor_lt (by positivity : 0 ≤ (n : ℝ) * p)]
    omega
  rw [hset]
  let q : unitInterval := ⟨(r : ℝ) / n, div_nonneg (Nat.cast_nonneg r) hn_pos.le,
    div_le_one_of_le₀ (Nat.cast_le.mpr hrn.le) hn_pos.le⟩
  have hqp : (q : ℝ) ≤ (p : ℝ) := (div_le_iff₀ hn_pos).mpr (by simpa [mul_comm] using hr_le_np)
  exact (one_fourth_le_pow_div_succ hr1).trans
    ((pow_div_succ_le_binomial_real_Ici_div hr1 hrn).trans (binomial_real_Ici_mono hqp))

/-- **Greenberg–Mohri strict mean-exceedance anticoncentration**: for `1 ≤ n` and
`p : unitInterval` with `1 / (n : ℝ) < (p : ℝ)` and `(p : ℝ) < 1`,
`(1 / 4 : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) < (k : ℝ)}`. -/
theorem one_fourth_le_binomial_real_gt_mean {n : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hp_gt : 1 / (n : ℝ) < (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    (1 / 4 : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) < (k : ℝ)} :=
  one_fourth_le_binomial_real_gt_mean_of_inv_le hn hp_gt.le hp_lt

/-- **Greenberg–Mohri weak mean-exceedance anticoncentration above `1 / n`**: for `1 ≤ n` and
`p : unitInterval` with `1 / (n : ℝ) < (p : ℝ)`,
`(1 / 4 : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) ≤ (k : ℝ)}`. -/
theorem one_fourth_le_binomial_real_ge_mean_of_inv_lt {n : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hp_gt : 1 / (n : ℝ) < (p : ℝ)) :
    (1 / 4 : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) ≤ (k : ℝ)} := by
  rcases eq_or_lt_of_le p.property.2 with hp1 | hp_lt
  · have hp_eq : p = 1 := Subtype.ext hp1
    subst hp_eq
    have hsub : ({n} : Set ℕ) ⊆ {k : ℕ | (n : ℝ) * ((1 : unitInterval) : ℝ) ≤ (k : ℝ)} := by
      intro k hk; simp_all
    have hmass : Bin(n, (1 : unitInterval)).real {n} = 1 := by simp
    linarith [measureReal_mono (μ := Bin(n, 1)) hsub]
  · refine (one_fourth_le_binomial_real_gt_mean hn hp_gt hp_lt).trans (measureReal_mono ?_)
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    exact hk.le

/-- **Greenberg–Mohri global mean-exceedance anticoncentration**: for `1 ≤ n` and every
`p : unitInterval`,
`min (p : ℝ) (1 / 4) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) ≤ (k : ℝ)}`. -/
theorem min_le_binomial_real_ge_mean {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    min (p : ℝ) (1 / 4) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) ≤ (k : ℝ)} := by
  rcases lt_or_ge (1 / (n : ℝ)) (p : ℝ) with hp_gt | hp_le
  · exact (min_le_right _ _).trans (one_fourth_le_binomial_real_ge_mean_of_inv_lt hn hp_gt)
  · rcases eq_or_lt_of_le p.property.1 with hp0 | hp_pos
    · rw [← hp0, min_eq_left (by norm_num)]
      exact measureReal_nonneg
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hnp_le : (n : ℝ) * (p : ℝ) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hp_le hn_pos.le
        rwa [mul_one_div_cancel hn_pos.ne'] at h
      have hsub : Set.Ici 1 ⊆ {k : ℕ | (n : ℝ) * (p : ℝ) ≤ (k : ℝ)} := fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact hnp_le.trans hk1
      have hcompl : (Set.Ici (1 : ℕ) : Set ℕ) = ({0} : Set ℕ)ᶜ := by ext k; simp; omega
      have htail : Bin(n, p).real (Set.Ici 1) = 1 - (1 - (p : ℝ)) ^ n := by
        rw [hcompl, probReal_compl_eq_one_sub .of_discrete, binomial_real_singleton]
        simp
      have hpow : (1 - (p : ℝ)) ^ n ≤ 1 - (p : ℝ) :=
        pow_le_of_le_one (sub_nonneg.mpr p.property.2) (by linarith) (by omega)
      have hp_le_tail : (p : ℝ) ≤ Bin(n, p).real (Set.Ici 1) := by linarith
      exact (min_le_left _ _).trans (hp_le_tail.trans (measureReal_mono hsub))

/-- For `1 ≤ n` and `p : unitInterval` with `(p : ℝ) ≤ 1 / 4`,
`(p : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) ≤ (k : ℝ)}`. -/
theorem le_binomial_real_ge_mean_of_le_one_fourth {n : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hp : (p : ℝ) ≤ 1 / 4) :
    (p : ℝ) ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) ≤ (k : ℝ)} :=
  (min_eq_left hp).symm.trans_le (min_le_binomial_real_ge_mean hn p)

/-- **Symmetric binomial mean-exceedance bound**: for every `n : ℕ`,
`(1 / 2 : ℝ) ≤ Bin(n, 1 / 2).real {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)}`. -/
theorem one_half_le_binomial_real_half_ge_half (n : ℕ) :
    (1 / 2 : ℝ) ≤ Bin(n, ⟨1 / 2, by norm_num⟩).real {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let m : ℕ := (n + 1) / 2
  let f : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * (1 / 2 : ℝ) ^ n
  have hterm : ∀ j ≤ n, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) = f j := by
    intro j hj
    dsimp only [p, f]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  have hset : {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)} = Set.Ici m := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, m]
    constructor <;> intro hk
    · have hk2 : (n : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have hnat : n ≤ 2 * k := by exact_mod_cast hk2
      omega
    · have hnat : n ≤ 2 * k := by omega
      have hk2 : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnat
      linarith
  have hupper : Bin(n, p).real {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)} = ∑ j ∈ Finset.Icc m n, f j := by
    rw [hset, binomial_real_Ici_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_Icc.mp hj).2
  have htotal : ∑ j ∈ Finset.Icc 0 n, f j = 1 := by
    have hu : Bin(n, p).real (Set.Ici 0) = 1 := by
      rw [show (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ by ext j; simp, probReal_univ]
    rw [binomial_real_Ici_eq_sum] at hu
    exact (Finset.sum_congr rfl fun j hj ↦ (hterm j (Finset.mem_Icc.mp hj).2).symm).trans hu
  have hsplit : Finset.Icc 0 n = Finset.Ico 0 m ∪ Finset.Icc m n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 m) (Finset.Icc m n) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  have hinj : Set.InjOn (fun j ↦ n - j) (Finset.Ico 0 m) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico, m] at ha hb
    dsimp only at hab
    omega
  have himg_sub : (Finset.Ico 0 m).image (fun j ↦ n - j) ⊆ Finset.Icc m n := by
    intro i hi
    simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc, m] at hi ⊢
    rcases hi with ⟨j, hj, rfl⟩
    omega
  have hlow_le_high : ∑ j ∈ Finset.Ico 0 m, f j ≤ ∑ j ∈ Finset.Icc m n, f j := by
    calc
      ∑ j ∈ Finset.Ico 0 m, f j = ∑ j ∈ Finset.Ico 0 m, f (n - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := by simp only [Finset.mem_Ico, m] at hj; omega
        dsimp only [f]; rw [Nat.choose_symm hjn]
      _ = ∑ i ∈ (Finset.Ico 0 m).image (fun j ↦ n - j), f i :=
        (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ Finset.Icc m n, f j :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by dsimp only [f]; positivity
  rw [hsplit, Finset.sum_union hdisj] at htotal
  rw [hupper]
  linarith

/-- **Attainment witness for `1 / 4` strict mean exceedance**: at `n = 2` and `p = 1 / 2`,
`Bin(2, 1 / 2).real {k : ℕ | 1 < (k : ℝ)} = 1 / 4`. -/
theorem binomial_real_two_half_gt_mean_eq_one_fourth :
    Bin(2, ⟨1 / 2, by norm_num⟩).real {k : ℕ | 1 < (k : ℝ)} = 1 / 4 := by
  have hset : {k : ℕ | 1 < (k : ℝ)} = Set.Ici 2 := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; exact_mod_cast Iff.rfl
  rw [hset, binomial_real_Ici_eq_sum, Finset.Icc_self, Finset.sum_singleton]
  norm_num

/-- **Upper-endpoint sharpness witness for strict mean exceedance**: at `p = 1`,
`Bin(n, 1).real {k : ℕ | (n : ℝ) < (k : ℝ)} = 0`, showing that `(p : ℝ) < 1` is indispensable in
`one_fourth_le_binomial_real_gt_mean`. -/
theorem binomial_real_prob_one_gt_mean_eq_zero (n : ℕ) :
    Bin(n, 1).real {k : ℕ | (n : ℝ) < (k : ℝ)} = 0 := by
  have hset : {k : ℕ | (n : ℝ) < (k : ℝ)} = {k : ℕ | n + 1 ≤ k} := by
    ext k; simp only [Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl
  rw [hset, TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
  exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right (by push_cast; linarith) _ _

/-- **Sharpness witness against replacing `min p (1 / 4)` by `p` on `(0, 1 / 2]`**: at `n = 3` and
`p = 17 / 50`, `Bin(3, 17 / 50).real {k : ℕ | 3 * (17 / 50 : ℝ) ≤ (k : ℝ)} < 17 / 50`. -/
theorem binomial_real_three_ge_mean_lt_self_witness :
    Bin(3, ⟨17 / 50, by norm_num⟩).real {k : ℕ | 3 * (17 / 50 : ℝ) ≤ (k : ℝ)} < 17 / 50 := by
  have hset : {k : ℕ | 3 * (17 / 50 : ℝ) ≤ (k : ℝ)} = Set.Ici 2 := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor <;> intro hk
    · by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have hkr : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
      linarith
    · have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  rw [hset, binomial_real_Ici_eq_sum, show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]
  norm_num

end ProbabilityTheory
