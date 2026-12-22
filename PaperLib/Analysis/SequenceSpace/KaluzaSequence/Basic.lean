/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.DenjoyCarleman

/-!
# Kaluza Sequences and One-Dimensional Discrete Renewal Factorizations

This module formalizes Kaluza sequences (`PaperLib.Real.IsKaluzaSeq`) — positive, normalized,
logarithmically convex real sequences with bounded successive ratios — together with their
associated one-dimensional discrete renewal coefficients (`PaperLib.Real.kaluzaRenewalCoeff`) and
Kaluza's 1928 power-series inversion lemma (`PaperLib.Real.tsum_kaluza_eq_inv`,
`PaperLib.Real.kaluza_lemma`).

## Main definitions

* `PaperLib.Real.IsKaluzaSeq`: predicate for Kaluza sequences with ratio bound `M`.
* `PaperLib.Real.kaluzaRenewalCoeff`: one-dimensional discrete renewal coefficients.

## Main results

* `PaperLib.Real.isKaluzaSeq_def`, `PaperLib.Real.isKaluzaSeq_iff`,
  `PaperLib.Real.isKaluzaSeq_iff_sq_le_mul`, `PaperLib.Real.IsKaluzaSeq.bound_pos`,
  `PaperLib.Real.IsKaluzaSeq.zero_eq_one`, `PaperLib.Real.IsKaluzaSeq.pos`,
  `PaperLib.Real.IsKaluzaSeq.ratio_mono`, `PaperLib.Real.IsKaluzaSeq.ratio_le`,
  `PaperLib.Real.IsKaluzaSeq.le_pow`, `PaperLib.Real.IsKaluzaSeq.sq_le_mul`,
  `PaperLib.Real.IsKaluzaSeq.isLogConvexSeq`, `PaperLib.Real.IsKaluzaSeq.rescale`,
  `PaperLib.Real.IsKaluzaSeq.mul`, `PaperLib.Real.IsKaluzaSeq.mono_bound`: characterizations,
  structural properties, algebraic closure, and bridge to `ProbabilityTheory.IsLogConvexSeq`.
* `PaperLib.Real.kaluzaRenewalCoeff_zero`, `PaperLib.Real.kaluzaRenewalCoeff_one`,
  `PaperLib.Real.kaluzaRenewalCoeff_succ`, `PaperLib.Real.kaluzaRenewalCoeff_def`,
  `PaperLib.Real.kaluzaRenewalCoeff_renewal_eq`, `PaperLib.Real.kaluzaRenewalCoeff_unique`,
  `PaperLib.Real.kaluzaRenewalCoeff_nonneg`: discrete renewal equation, uniqueness, and
  nonnegativity for log-convex sequences.
* `PaperLib.Real.summable_kaluza_powerSeries_norm`, `PaperLib.Real.summable_kaluza_powerSeries`,
  `PaperLib.Real.summable_kaluzaRenewalCoeff_powerSeries_norm`,
  `PaperLib.Real.summable_kaluzaRenewalCoeff_powerSeries`,
  `PaperLib.Real.tsum_kaluzaRenewalCoeff_norm_lt_one`,
  `PaperLib.Real.one_sub_tsum_kaluzaRenewalCoeff_ne_zero`,
  `PaperLib.Real.tsum_kaluzaRenewalCoeff_eq_succ`,
  `PaperLib.Real.one_sub_tsum_kaluzaRenewalCoeff_succ_ne_zero`,
  `PaperLib.Real.tsum_kaluza_eq_inv_range`, `PaperLib.Real.tsum_kaluza_eq_inv`,
  `PaperLib.Real.kaluza_lemma`: convergence and Kaluza's lemma on the open disk `‖z‖ < 1 / M`.
* `PaperLib.Real.isKaluzaSeq_pow`, `PaperLib.Real.isKaluzaSeq_inv_add_one`,
  `PaperLib.Real.not_isKaluzaSeq_spike`, `PaperLib.Real.not_isKaluzaSeq_one_two_pow`,
  `PaperLib.Real.exists_isKaluzaSeq`, `PaperLib.Real.exists_not_isKaluzaSeq`: positive and
  negative witnesses.

## References

* Theodor Kaluza, *Über die Koeffizienten reziproker Potenzreihen*,
  Math. Z. 28 (1928), 161–170, DOI: `10.1007/bf01181155`.
* James Alexander Shohat and Jacob David Tamarkin, *The Problem of Moments*,
  Mathematical Surveys, vol. 1, American Mathematical Society, 1943,
  DOI: `10.1090/surv/001`.
* Stefan Richter, Jesse Sautel, *Multivariable versions of a lemma of Kaluza's*,
  arXiv:2208.07349 (2022) (source licensed under CC BY 4.0).
-/

public section

open Real (norm_of_nonneg)

namespace PaperLib.Real

/-! ### Section 1: Kaluza Sequences and Algebraic Closure -/

section KaluzaSeq

/-- A real sequence $c : \mathbb{N} \to \mathbb{R}$ is a *Kaluza sequence* with ratio bound $M > 0$
if $c_0 = 1$, $c_n > 0$ for all $n$, and the successive ratios $c_{n+1} / c_n$ form a nondecreasing
sequence bounded above by $M$. -/
def IsKaluzaSeq (M : ℝ) (c : ℕ → ℝ) : Prop :=
  0 < M ∧ c 0 = 1 ∧ (∀ n : ℕ, 0 < c n) ∧
    Monotone (fun n : ℕ ↦ c (n + 1) / c n) ∧ ∀ n : ℕ, c (n + 1) / c n ≤ M

/-- Definitional unfolding of `PaperLib.Real.IsKaluzaSeq`. -/
lemma isKaluzaSeq_def (M : ℝ) (c : ℕ → ℝ) :
    IsKaluzaSeq M c = (0 < M ∧ c 0 = 1 ∧ (∀ n : ℕ, 0 < c n) ∧
      Monotone (fun n : ℕ ↦ c (n + 1) / c n) ∧ ∀ n : ℕ, c (n + 1) / c n ≤ M) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Real.IsKaluzaSeq`. -/
@[grind =]
lemma isKaluzaSeq_iff {M : ℝ} {c : ℕ → ℝ} :
    IsKaluzaSeq M c ↔ 0 < M ∧ c 0 = 1 ∧ (∀ n : ℕ, 0 < c n) ∧
      Monotone (fun n : ℕ ↦ c (n + 1) / c n) ∧ ∀ n : ℕ, c (n + 1) / c n ≤ M := by
  rfl

namespace IsKaluzaSeq

/-- The ratio upper bound $M$ of a Kaluza sequence is strictly positive. -/
lemma bound_pos {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) : 0 < M := by exact hc.1

/-- A Kaluza sequence is normalized by $c_0 = 1$. -/
lemma zero_eq_one {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) : c 0 = 1 := by exact hc.2.1

/-- Every term of a Kaluza sequence is strictly positive. -/
lemma pos {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) (n : ℕ) : 0 < c n := by exact hc.2.2.1 n

/-- The successive ratios $n \mapsto c_{n+1} / c_n$ of a Kaluza sequence are nondecreasing. -/
lemma ratio_mono {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) :
    Monotone (fun n : ℕ ↦ c (n + 1) / c n) := by exact hc.2.2.2.1

/-- Every successive ratio $c_{n+1} / c_n$ of a Kaluza sequence is bounded above by $M$. -/
lemma ratio_le {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) (n : ℕ) :
    c (n + 1) / c n ≤ M := by exact hc.2.2.2.2 n

/-- Geometric upper bound: every term of a Kaluza sequence with ratio bound $M$ satisfies
$c_n \le M^n$. -/
theorem le_pow {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) (n : ℕ) : c n ≤ M ^ n := by
  induction n with
  | zero => simp [hc.zero_eq_one]
  | succ n ih =>
    have hstep : c (n + 1) ≤ M * c n := (div_le_iff₀ (hc.pos n)).mp (hc.ratio_le n)
    calc c (n + 1) ≤ M * c n := hstep
      _ ≤ M * M ^ n := mul_le_mul_of_nonneg_left ih hc.bound_pos.le
      _ = M ^ (n + 1) := by rw [pow_succ']

/-- Discrete logarithmic convexity: every Kaluza sequence satisfies
$c_{n+1}^2 \le c_n c_{n+2}$ for all $n \in \mathbb{N}$. -/
theorem sq_le_mul {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) (n : ℕ) :
    c (n + 1) ^ 2 ≤ c n * c (n + 2) := by
  have hr : c (n + 1) / c n ≤ c (n + 2) / c (n + 1) := hc.ratio_mono (Nat.le_succ n)
  rw [div_le_div_iff₀ (hc.pos n) (hc.pos (n + 1))] at hr
  simpa [sq, mul_comm] using hr

/-- Every Kaluza sequence is logarithmically convex in the sense of
`ProbabilityTheory.IsLogConvexSeq`. -/
theorem isLogConvexSeq {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) :
    ProbabilityTheory.IsLogConvexSeq c := by
  exact ⟨fun n ↦ (hc.pos n).le, hc.sq_le_mul⟩

/-- Rescaling a Kaluza sequence with ratio bound $M$ by $M^{-n}$ yields a Kaluza sequence with
ratio bound $1$. -/
theorem rescale {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) :
    IsKaluzaSeq 1 (fun n : ℕ ↦ c n / M ^ n) := by
  have hM : 0 < M := hc.bound_pos
  have hratio : ∀ n : ℕ,
      (c (n + 1) / M ^ (n + 1)) / (c n / M ^ n) = (c (n + 1) / c n) / M := fun n ↦ by
    have hMn : M ^ n ≠ 0 := (pow_pos hM n).ne'
    have hcn : c n ≠ 0 := (hc.pos n).ne'
    rw [pow_succ]
    field_simp
  refine ⟨one_pos, by simp [hc.zero_eq_one], fun n ↦ div_pos (hc.pos n) (pow_pos hM n), ?_, ?_⟩
  · intro m n hmn
    dsimp only
    rw [hratio m, hratio n]
    exact div_le_div_of_nonneg_right (hc.ratio_mono hmn) hM.le
  · intro n
    dsimp only
    rw [hratio n, div_le_one hM]
    exact hc.ratio_le n

/-- The pointwise product of two Kaluza sequences with ratio bounds $M_1$ and $M_2$ is a Kaluza
sequence with ratio bound $M_1 M_2$. -/
theorem mul {M₁ M₂ : ℝ} {c₁ c₂ : ℕ → ℝ} (h₁ : IsKaluzaSeq M₁ c₁) (h₂ : IsKaluzaSeq M₂ c₂) :
    IsKaluzaSeq (M₁ * M₂) (fun n : ℕ ↦ c₁ n * c₂ n) := by
  have hratio : ∀ n : ℕ,
      (c₁ (n + 1) * c₂ (n + 1)) / (c₁ n * c₂ n) =
        (c₁ (n + 1) / c₁ n) * (c₂ (n + 1) / c₂ n) := fun n ↦ by
    rw [mul_div_mul_comm]
  refine ⟨mul_pos h₁.bound_pos h₂.bound_pos, by simp [h₁.zero_eq_one, h₂.zero_eq_one],
    fun n ↦ mul_pos (h₁.pos n) (h₂.pos n), ?_, ?_⟩
  · intro m n hmn
    dsimp only
    rw [hratio m, hratio n]
    exact mul_le_mul (h₁.ratio_mono hmn) (h₂.ratio_mono hmn)
      (div_pos (h₂.pos (m + 1)) (h₂.pos m)).le (div_pos (h₁.pos (n + 1)) (h₁.pos n)).le
  · intro n
    dsimp only
    rw [hratio n]
    exact mul_le_mul (h₁.ratio_le n) (h₂.ratio_le n)
      (div_pos (h₂.pos (n + 1)) (h₂.pos n)).le h₁.bound_pos.le

/-- Monotonicity in the ratio upper bound: if $M_1 \le M_2$, then every Kaluza sequence with bound
$M_1$ is also a Kaluza sequence with bound $M_2$. -/
theorem mono_bound {M₁ M₂ : ℝ} {c : ℕ → ℝ} (hM : M₁ ≤ M₂) (hc : IsKaluzaSeq M₁ c) :
    IsKaluzaSeq M₂ c := by
  exact ⟨hc.bound_pos.trans_le hM, hc.zero_eq_one, hc.pos, hc.ratio_mono,
    fun n ↦ (hc.ratio_le n).trans hM⟩

end IsKaluzaSeq

/-- Equivalent characterization of Kaluza sequences replacing monotonicity of successive ratios by
discrete logarithmic convexity $c_{n+1}^2 \le c_n c_{n+2}$. -/
theorem isKaluzaSeq_iff_sq_le_mul {M : ℝ} {c : ℕ → ℝ} :
    IsKaluzaSeq M c ↔ 0 < M ∧ c 0 = 1 ∧ (∀ n : ℕ, 0 < c n) ∧
      (∀ n : ℕ, c (n + 1) ^ 2 ≤ c n * c (n + 2)) ∧ ∀ n : ℕ, c (n + 1) / c n ≤ M := by
  refine ⟨fun hc ↦ ⟨hc.bound_pos, hc.zero_eq_one, hc.pos, hc.sq_le_mul, hc.ratio_le⟩, ?_⟩
  rintro ⟨hM, h0, hpos, hsq, hle⟩
  refine ⟨hM, h0, hpos, monotone_nat_of_le_succ fun n ↦ ?_, hle⟩
  rw [div_le_div_iff₀ (hpos n) (hpos (n + 1))]
  simpa [sq, mul_comm] using hsq n

end KaluzaSeq

/-! ### Section 2: One-Dimensional Discrete Renewal Coefficients -/

section RenewalCoeff

/-- The one-dimensional discrete renewal coefficient sequence $q : \mathbb{N} \to \mathbb{R}$
associated to $c : \mathbb{N} \to \mathbb{R}$, defined recursively by $q_0 = 0$ and
$q_{n+1} = c_{n+1} - \sum_{k=0}^{n} c_{n+1-k} q_k$. -/
noncomputable def kaluzaRenewalCoeff (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      c (n + 1) - ∑ k : Fin (n + 1), c (n + 1 - k.val) * kaluzaRenewalCoeff c k.val

@[simp, grind =]
lemma kaluzaRenewalCoeff_zero (c : ℕ → ℝ) : kaluzaRenewalCoeff c 0 = 0 := by
  rw [kaluzaRenewalCoeff]

lemma kaluzaRenewalCoeff_succ (c : ℕ → ℝ) (n : ℕ) :
    kaluzaRenewalCoeff c (n + 1) =
      c (n + 1) - ∑ k ∈ Finset.range (n + 1), c (n + 1 - k) * kaluzaRenewalCoeff c k := by
  rw [kaluzaRenewalCoeff]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k ↦ c (n + 1 - k) * kaluzaRenewalCoeff c k) (n + 1)

/-- Definitional unfolding of `PaperLib.Real.kaluzaRenewalCoeff`. -/
lemma kaluzaRenewalCoeff_def (c : ℕ → ℝ) :
    kaluzaRenewalCoeff c = fun n ↦ match n with
      | 0 => 0
      | m + 1 =>
          c (m + 1) - ∑ k ∈ Finset.range (m + 1), c (m + 1 - k) * kaluzaRenewalCoeff c k := by
  funext n
  cases n with
  | zero => exact kaluzaRenewalCoeff_zero c
  | succ m => exact kaluzaRenewalCoeff_succ c m

@[simp, grind =]
lemma kaluzaRenewalCoeff_one (c : ℕ → ℝ) : kaluzaRenewalCoeff c 1 = c 1 := by
  rw [kaluzaRenewalCoeff_succ]
  simp

/-- The renewal sequence $q = \mathrm{kaluzaRenewalCoeff}(c)$ satisfies the discrete renewal
equation $c_n = \delta_{n, 0} + \sum_{k=0}^n c_{n-k} q_k$ whenever $c_0 = 1$. -/
theorem kaluzaRenewalCoeff_renewal_eq {c : ℕ → ℝ} (h0 : c 0 = 1) (n : ℕ) :
    c n = (if n = 0 then 1 else 0) +
      ∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k := by
  cases n with
  | zero => simp [h0]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    rw [Finset.sum_range_succ, Nat.sub_self, h0, one_mul, kaluzaRenewalCoeff_succ]
    ring

/-- Uniqueness of solutions to the discrete renewal equation: if $c_0 = 1$ and $q$ satisfies
$c_n = \delta_{n, 0} + \sum_{k=0}^n c_{n-k} q_k$ for all $n \in \mathbb{N}$, then
$q = \mathrm{kaluzaRenewalCoeff}(c)$. -/
theorem kaluzaRenewalCoeff_unique {c q : ℕ → ℝ} (h0 : c 0 = 1)
    (hq : ∀ n : ℕ, c n = (if n = 0 then 1 else 0) +
      ∑ k ∈ Finset.range (n + 1), c (n - k) * q k) :
    q = kaluzaRenewalCoeff c := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hq0 := hq 0
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, h0, one_mul, ↓reduceIte] at hq0
      rw [kaluzaRenewalCoeff_zero]
      linarith
    | succ m =>
      have hqm := hq (m + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add] at hqm
      rw [Finset.sum_range_succ, Nat.sub_self, h0, one_mul] at hqm
      have hsum : ∑ k ∈ Finset.range (m + 1), c (m + 1 - k) * q k =
          ∑ k ∈ Finset.range (m + 1), c (m + 1 - k) * kaluzaRenewalCoeff c k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      rw [kaluzaRenewalCoeff_succ, ← hsum]
      linarith

/-- Nonnegativity of discrete renewal coefficients (the algebraic core of Kaluza's lemma): if
$c_0 = 1$, $c_n > 0$ for all $n$, and $n \mapsto c_{n+1} / c_n$ is nondecreasing, then
$q_n \ge 0$ for every $n \in \mathbb{N}$. -/
theorem kaluzaRenewalCoeff_nonneg {c : ℕ → ℝ} (h0 : c 0 = 1) (hpos : ∀ n : ℕ, 0 < c n)
    (hmono : Monotone (fun n : ℕ ↦ c (n + 1) / c n)) :
    ∀ n : ℕ, 0 ≤ kaluzaRenewalCoeff c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [kaluzaRenewalCoeff_zero]
    | succ m =>
      have hm_eq : c m = (if m = 0 then 1 else 0) +
          ∑ k ∈ Finset.range (m + 1), c (m - k) * kaluzaRenewalCoeff c k :=
        kaluzaRenewalCoeff_renewal_eq h0 m
      have hcm_mul : c (m + 1) = (c (m + 1) / c m) * c m := by
        rw [div_mul_cancel₀ _ (hpos m).ne']
      have hterm : ∑ k ∈ Finset.range (m + 1),
          (c (m + 1) / c m - c (m + 1 - k) / c (m - k)) *
            (c (m - k) * kaluzaRenewalCoeff c k) =
          ∑ k ∈ Finset.range (m + 1),
            c (m + 1) / c m * (c (m - k) * kaluzaRenewalCoeff c k) -
          ∑ k ∈ Finset.range (m + 1),
            c (m + 1 - k) * kaluzaRenewalCoeff c k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcancel : c (m + 1 - k) / c (m - k) * (c (m - k) * kaluzaRenewalCoeff c k) =
            c (m + 1 - k) * kaluzaRenewalCoeff c k := by
          rw [← mul_assoc, div_mul_cancel₀ _ (hpos (m - k)).ne']
        rw [sub_mul, hcancel]
      have hq_id : kaluzaRenewalCoeff c (m + 1) =
          (c (m + 1) / c m) * (if m = 0 then 1 else 0) +
            ∑ k ∈ Finset.range (m + 1),
              (c (m + 1) / c m - c (m + 1 - k) / c (m - k)) *
                (c (m - k) * kaluzaRenewalCoeff c k) := by
        calc kaluzaRenewalCoeff c (m + 1)
            = c (m + 1) - ∑ k ∈ Finset.range (m + 1),
                c (m + 1 - k) * kaluzaRenewalCoeff c k := kaluzaRenewalCoeff_succ c m
          _ = (c (m + 1) / c m) * c m - ∑ k ∈ Finset.range (m + 1),
                c (m + 1 - k) * kaluzaRenewalCoeff c k := by rw [← hcm_mul]
          _ = (c (m + 1) / c m) * ((if m = 0 then 1 else 0) +
                ∑ k ∈ Finset.range (m + 1), c (m - k) * kaluzaRenewalCoeff c k) -
                ∑ k ∈ Finset.range (m + 1), c (m + 1 - k) * kaluzaRenewalCoeff c k := by
              rw [← hm_eq]
          _ = (c (m + 1) / c m) * (if m = 0 then 1 else 0) +
                (∑ k ∈ Finset.range (m + 1),
                  c (m + 1) / c m * (c (m - k) * kaluzaRenewalCoeff c k) -
                ∑ k ∈ Finset.range (m + 1),
                  c (m + 1 - k) * kaluzaRenewalCoeff c k) := by
              rw [mul_add, Finset.mul_sum]; ring
          _ = (c (m + 1) / c m) * (if m = 0 then 1 else 0) +
                ∑ k ∈ Finset.range (m + 1),
                  (c (m + 1) / c m - c (m + 1 - k) / c (m - k)) *
                    (c (m - k) * kaluzaRenewalCoeff c k) := by rw [← hterm]
      rw [hq_id]
      refine add_nonneg ?_ (Finset.sum_nonneg fun k hk ↦ ?_)
      · refine mul_nonneg (div_pos (hpos (m + 1)) (hpos m)).le ?_
        split_ifs <;> norm_num
      · have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = m - k + 1 := by omega
        have hratio : c (m + 1 - k) / c (m - k) ≤ c (m + 1) / c m := by
          rw [hsub]
          exact hmono (Nat.sub_le m k)
        exact mul_nonneg (sub_nonneg.mpr hratio)
          (mul_nonneg (hpos (m - k)).le (ih k (Nat.lt_succ_of_le hkm)))

end RenewalCoeff

/-! ### Section 3: Power-Series Convergence and Kaluza's Lemma -/

section KaluzaLemma

/-- Absolute summability of the power series $\sum_{n=0}^\infty c_n z^n$ for a Kaluza sequence
with ratio bound $M$ on the open disk $\|z\| < 1 / M$. -/
theorem summable_kaluza_powerSeries_norm {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) {z : ℂ}
    (hz : ‖z‖ < 1 / M) :
    Summable (fun n : ℕ ↦ c n * ‖z‖ ^ n) := by
  have hM : 0 < M := hc.bound_pos
  have hMz : M * ‖z‖ < 1 := by
    have hlt := mul_lt_mul_of_pos_left hz hM
    rwa [mul_one_div_cancel hM.ne'] at hlt
  have hgeom : Summable (fun n : ℕ ↦ (M * ‖z‖) ^ n) :=
    summable_geometric_of_lt_one (mul_nonneg hM.le (norm_nonneg z)) hMz
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc.pos n).le (pow_nonneg (norm_nonneg z) n))
    (fun n ↦ ?_) hgeom
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hc.le_pow n) (pow_nonneg (norm_nonneg z) n)

/-- Summability of $\sum_{n=0}^\infty c_n z^n$ in $\mathbb{C}$ for a Kaluza sequence with ratio
bound $M$ and $\|z\| < 1 / M$. -/
theorem summable_kaluza_powerSeries {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) {z : ℂ}
    (hz : ‖z‖ < 1 / M) :
    Summable (fun n : ℕ ↦ (c n : ℂ) * z ^ n) := by
  refine Summable.of_norm ?_
  have hnorm : (fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) = fun n : ℕ ↦ c n * ‖z‖ ^ n := by
    funext n
    rw [norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg (hc.pos n).le]
  rw [hnorm]
  exact summable_kaluza_powerSeries_norm hc hz

private lemma kaluzaRenewalCoeff_partialSum_le {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {r : ℝ} (hr0 : 0 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), kaluzaRenewalCoeff c k * r ^ k) *
        (∑ m ∈ Finset.range (N + 1), c m * r ^ m) ≤
      ∑ n ∈ Finset.range (2 * (N + 1)), c n * r ^ n - 1 := by
  have hqnn : ∀ k : ℕ, 0 ≤ kaluzaRenewalCoeff c k :=
    kaluzaRenewalCoeff_nonneg hc.zero_eq_one hc.pos hc.ratio_mono
  have hsub : (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ⊆
      (Finset.range (2 * (N + 1))).biUnion Finset.antidiagonal := by
    intro ⟨k, m⟩ hkm
    simp only [Finset.mem_product, Finset.mem_range] at hkm
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨k + m, by omega, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (2 * (N + 1)) : Set ℕ)
      Finset.antidiagonal := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨k, m⟩ h₁ h₂
    rw [Finset.mem_antidiagonal] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hprod :
      (∑ k ∈ Finset.range (N + 1), kaluzaRenewalCoeff c k * r ^ k) *
          (∑ m ∈ Finset.range (N + 1), c m * r ^ m) ≤
        ∑ n ∈ Finset.range (2 * (N + 1)),
          (∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k) * r ^ n := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    calc ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            (kaluzaRenewalCoeff c p.1 * r ^ p.1) * (c p.2 * r ^ p.2)
        ≤ ∑ p ∈ (Finset.range (2 * (N + 1))).biUnion Finset.antidiagonal,
            (kaluzaRenewalCoeff c p.1 * r ^ p.1) * (c p.2 * r ^ p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ ?_
          exact mul_nonneg (mul_nonneg (hqnn p.1) (pow_nonneg hr0 p.1))
            (mul_nonneg (hc.pos p.2).le (pow_nonneg hr0 p.2))
      _ = ∑ n ∈ Finset.range (2 * (N + 1)),
            ∑ p ∈ Finset.antidiagonal n,
              (kaluzaRenewalCoeff c p.1 * r ^ p.1) * (c p.2 * r ^ p.2) :=
          Finset.sum_biUnion hdisj
      _ = ∑ n ∈ Finset.range (2 * (N + 1)),
            (∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k) * r ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun k m ↦ (kaluzaRenewalCoeff c k * r ^ k) * (c m * r ^ m)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : r ^ k * r ^ (n - k) = r ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
          calc (kaluzaRenewalCoeff c k * r ^ k) * (c (n - k) * r ^ (n - k))
              = (c (n - k) * kaluzaRenewalCoeff c k) * (r ^ k * r ^ (n - k)) := by ring
            _ = (c (n - k) * kaluzaRenewalCoeff c k) * r ^ n := by rw [hpow]
  have hident :
      ∑ n ∈ Finset.range (2 * (N + 1)),
          (∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k) * r ^ n =
        ∑ n ∈ Finset.range (2 * (N + 1)), c n * r ^ n - 1 := by
    have h0mem : 0 ∈ Finset.range (2 * (N + 1)) := Finset.mem_range.mpr (by omega)
    have hconv : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k) * r ^ n =
          c n * r ^ n - (if n = 0 then 1 else 0) * r ^ n := fun n ↦ by
      have hren := kaluzaRenewalCoeff_renewal_eq hc.zero_eq_one n
      have hsub' : ∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k =
          c n - (if n = 0 then 1 else 0) := by linarith
      rw [hsub', sub_mul]
    simp_rw [hconv, Finset.sum_sub_distrib]
    have hdelta :
        ∑ n ∈ Finset.range (2 * (N + 1)), (if n = 0 then (1 : ℝ) else 0) * r ^ n = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro n _ hn0; simp [hn0]
      · intro habs; exact absurd h0mem habs
    rw [hdelta]
  exact hprod.trans_eq hident

/-- Absolute summability of the renewal power series $\sum_{n=0}^\infty q_n z^n$ for a Kaluza
sequence with ratio bound $M$ on $\|z\| < 1 / M$. -/
theorem summable_kaluzaRenewalCoeff_powerSeries_norm {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    Summable (fun n : ℕ ↦ kaluzaRenewalCoeff c n * ‖z‖ ^ n) := by
  have hqnn : ∀ k : ℕ, 0 ≤ kaluzaRenewalCoeff c k :=
    kaluzaRenewalCoeff_nonneg hc.zero_eq_one hc.pos hc.ratio_mono
  have hcsum : Summable (fun n : ℕ ↦ c n * ‖z‖ ^ n) :=
    summable_kaluza_powerSeries_norm hc hz
  have hterm_nn : ∀ n : ℕ, 0 ≤ c n * ‖z‖ ^ n :=
    fun n ↦ mul_nonneg (hc.pos n).le (pow_nonneg (norm_nonneg z) n)
  refine summable_of_sum_range_le (c := ∑' n : ℕ, c n * ‖z‖ ^ n)
    (fun k ↦ mul_nonneg (hqnn k) (pow_nonneg (norm_nonneg z) k)) fun N ↦ ?_
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact tsum_nonneg hterm_nn
  | succ N =>
    have h1le : 1 ≤ ∑ m ∈ Finset.range (N + 1), c m * ‖z‖ ^ m := by
      rw [Finset.sum_range_succ']
      have h0 : c 0 * ‖z‖ ^ 0 = 1 := by simp [hc.zero_eq_one]
      rw [h0]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) ↦ hterm_nn (k + 1)]
    have hbound := kaluzaRenewalCoeff_partialSum_le hc (norm_nonneg z) N
    have hle_tsum : ∑ n ∈ Finset.range (2 * (N + 1)), c n * ‖z‖ ^ n ≤
        ∑' n : ℕ, c n * ‖z‖ ^ n :=
      hcsum.sum_le_tsum (Finset.range (2 * (N + 1))) (fun n _ ↦ hterm_nn n)
    have hq_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), kaluzaRenewalCoeff c k * ‖z‖ ^ k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hqnn k) (pow_nonneg (norm_nonneg z) k)
    calc ∑ k ∈ Finset.range (N + 1), kaluzaRenewalCoeff c k * ‖z‖ ^ k
        ≤ (∑ k ∈ Finset.range (N + 1), kaluzaRenewalCoeff c k * ‖z‖ ^ k) *
            (∑ m ∈ Finset.range (N + 1), c m * ‖z‖ ^ m) :=
          le_mul_of_one_le_right hq_nn h1le
      _ ≤ ∑ n ∈ Finset.range (2 * (N + 1)), c n * ‖z‖ ^ n - 1 := hbound
      _ ≤ ∑' n : ℕ, c n * ‖z‖ ^ n := by linarith

/-- Summability of $\sum_{n=0}^\infty q_n z^n$ in $\mathbb{C}$ for a Kaluza sequence with ratio
bound $M$ and $\|z\| < 1 / M$. -/
theorem summable_kaluzaRenewalCoeff_powerSeries {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    Summable (fun n : ℕ ↦ (kaluzaRenewalCoeff c n : ℂ) * z ^ n) := by
  have hqnn : ∀ k : ℕ, 0 ≤ kaluzaRenewalCoeff c k :=
    kaluzaRenewalCoeff_nonneg hc.zero_eq_one hc.pos hc.ratio_mono
  refine Summable.of_norm ?_
  have hnorm : (fun n : ℕ ↦ ‖(kaluzaRenewalCoeff c n : ℂ) * z ^ n‖) =
      fun n : ℕ ↦ kaluzaRenewalCoeff c n * ‖z‖ ^ n := by
    funext n
    rw [norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg (hqnn n)]
  rw [hnorm]
  exact summable_kaluzaRenewalCoeff_powerSeries_norm hc hz

/-- Real-valued renewal-Cauchy identity on $\|z\| < 1 / M$:
$(\sum_{n=0}^\infty c_n \|z\|^n)(1 - \sum_{n=0}^\infty q_n \|z\|^n) = 1$, whence
$\sum_{n=0}^\infty q_n \|z\|^n < 1$. -/
theorem tsum_kaluzaRenewalCoeff_norm_lt_one {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    ∑' n : ℕ, kaluzaRenewalCoeff c n * ‖z‖ ^ n < 1 := by
  have hqnn : ∀ k : ℕ, 0 ≤ kaluzaRenewalCoeff c k :=
    kaluzaRenewalCoeff_nonneg hc.zero_eq_one hc.pos hc.ratio_mono
  have hcsum : Summable (fun n : ℕ ↦ c n * ‖z‖ ^ n) :=
    summable_kaluza_powerSeries_norm hc hz
  have hqsum : Summable (fun n : ℕ ↦ kaluzaRenewalCoeff c n * ‖z‖ ^ n) :=
    summable_kaluzaRenewalCoeff_powerSeries_norm hc hz
  have hc_norm : Summable (fun n : ℕ ↦ ‖c n * ‖z‖ ^ n‖) := by
    simpa [norm_of_nonneg (mul_nonneg (hc.pos _).le (pow_nonneg (norm_nonneg z) _))] using
      hcsum
  have hq_norm : Summable (fun n : ℕ ↦ ‖kaluzaRenewalCoeff c n * ‖z‖ ^ n‖) := by
    simpa [norm_of_nonneg (mul_nonneg (hqnn _) (pow_nonneg (norm_nonneg z) _))] using hqsum
  have hprod :
      (∑' n : ℕ, kaluzaRenewalCoeff c n * ‖z‖ ^ n) * (∑' n : ℕ, c n * ‖z‖ ^ n) =
        ∑' n : ℕ, (c n * ‖z‖ ^ n - (if n = 0 then (1 : ℝ) else 0)) := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hq_norm hc_norm]
    congr 1; funext n
    have hsum : ∑ k ∈ Finset.range (n + 1),
        (kaluzaRenewalCoeff c k * ‖z‖ ^ k) * (c (n - k) * ‖z‖ ^ (n - k)) =
        (∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k) * ‖z‖ ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : ‖z‖ ^ k * ‖z‖ ^ (n - k) = ‖z‖ ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      calc (kaluzaRenewalCoeff c k * ‖z‖ ^ k) * (c (n - k) * ‖z‖ ^ (n - k))
          = (c (n - k) * kaluzaRenewalCoeff c k) * (‖z‖ ^ k * ‖z‖ ^ (n - k)) := by ring
        _ = (c (n - k) * kaluzaRenewalCoeff c k) * ‖z‖ ^ n := by rw [hpow]
    rw [hsum]
    have hren := kaluzaRenewalCoeff_renewal_eq hc.zero_eq_one n
    have hsub : ∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k =
        c n - (if n = 0 then 1 else 0) := by linarith
    rw [hsub, sub_mul]
    cases n <;> simp
  have hdelta_sum : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
  have hdelta_val : ∑' n : ℕ, (if n = 0 then (1 : ℝ) else 0) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  rw [hcsum.tsum_sub hdelta_sum, hdelta_val] at hprod
  have hc_pos : 0 < ∑' n : ℕ, c n * ‖z‖ ^ n := by
    have h0 : (0 : ℝ) < c 0 * ‖z‖ ^ 0 := by simp [hc.zero_eq_one]
    exact lt_of_lt_of_le h0
      (hcsum.le_tsum 0 fun n _ ↦ mul_nonneg (hc.pos n).le (pow_nonneg (norm_nonneg z) n))
  nlinarith

/-- Nonvanishing of the renewal denominator $1 - \sum_{n=0}^\infty q_n z^n$ on $\|z\| < 1 / M$. -/
theorem one_sub_tsum_kaluzaRenewalCoeff_ne_zero {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    1 - ∑' n : ℕ, (kaluzaRenewalCoeff c n : ℂ) * z ^ n ≠ 0 := by
  have hqnn : ∀ k : ℕ, 0 ≤ kaluzaRenewalCoeff c k :=
    kaluzaRenewalCoeff_nonneg hc.zero_eq_one hc.pos hc.ratio_mono
  have hqsum : Summable (fun n : ℕ ↦ kaluzaRenewalCoeff c n * ‖z‖ ^ n) :=
    summable_kaluzaRenewalCoeff_powerSeries_norm hc hz
  have hnorm_eq : (fun n : ℕ ↦ ‖(kaluzaRenewalCoeff c n : ℂ) * z ^ n‖) =
      fun n : ℕ ↦ kaluzaRenewalCoeff c n * ‖z‖ ^ n := by
    funext n
    rw [norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg (hqnn n)]
  have hlt : ‖∑' n : ℕ, (kaluzaRenewalCoeff c n : ℂ) * z ^ n‖ < 1 :=
    (norm_tsum_le_tsum_norm (by rw [hnorm_eq]; exact hqsum)).trans_lt
      (by rw [hnorm_eq]; exact tsum_kaluzaRenewalCoeff_norm_lt_one hc hz)
  intro heq
  have h1 : ∑' n : ℕ, (kaluzaRenewalCoeff c n : ℂ) * z ^ n = 1 := (sub_eq_zero.mp heq).symm
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Index-shifted renewal series identity: since $q_0 = 0$,
$\sum_{n=0}^\infty q_n z^n = \sum_{n=0}^\infty q_{n+1} z^{n+1}$. -/
theorem tsum_kaluzaRenewalCoeff_eq_succ {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    ∑' n : ℕ, (kaluzaRenewalCoeff c n : ℂ) * z ^ n =
      ∑' n : ℕ, (kaluzaRenewalCoeff c (n + 1) : ℂ) * z ^ (n + 1) := by
  rw [(summable_kaluzaRenewalCoeff_powerSeries hc hz).tsum_eq_zero_add]
  simp

/-- Nonvanishing of the shifted renewal denominator $1 - \sum_{n=0}^\infty q_{n+1} z^{n+1}$ on
$\|z\| < 1 / M$. -/
theorem one_sub_tsum_kaluzaRenewalCoeff_succ_ne_zero {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    1 - ∑' n : ℕ, (kaluzaRenewalCoeff c (n + 1) : ℂ) * z ^ (n + 1) ≠ 0 := by
  rw [← tsum_kaluzaRenewalCoeff_eq_succ hc hz]
  exact one_sub_tsum_kaluzaRenewalCoeff_ne_zero hc hz

/-- **Kaluza's Lemma** (unshifted form): for a Kaluza sequence $c$ with ratio bound $M$ and any
$z \in \mathbb{C}$ with $\|z\| < 1 / M$,
$$\sum_{n=0}^\infty c_n z^n = \left(1 - \sum_{n=0}^\infty q_n z^n\right)^{-1},$$
where $q = \mathrm{kaluzaRenewalCoeff}(c)$ is nonnegative with $q_0 = 0$. -/
theorem tsum_kaluza_eq_inv_range {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    ∑' n : ℕ, (c n : ℂ) * z ^ n =
      (1 - ∑' n : ℕ, (kaluzaRenewalCoeff c n : ℂ) * z ^ n)⁻¹ := by
  have hqnn : ∀ k : ℕ, 0 ≤ kaluzaRenewalCoeff c k :=
    kaluzaRenewalCoeff_nonneg hc.zero_eq_one hc.pos hc.ratio_mono
  have hcsum : Summable (fun n : ℕ ↦ (c n : ℂ) * z ^ n) :=
    summable_kaluza_powerSeries hc hz
  have hc_norm : Summable (fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) := by
    have h : (fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) = fun n : ℕ ↦ c n * ‖z‖ ^ n := by
      funext n; rw [norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg (hc.pos n).le]
    rw [h]; exact summable_kaluza_powerSeries_norm hc hz
  have hq_norm : Summable (fun n : ℕ ↦ ‖(kaluzaRenewalCoeff c n : ℂ) * z ^ n‖) := by
    have h : (fun n : ℕ ↦ ‖(kaluzaRenewalCoeff c n : ℂ) * z ^ n‖) =
        fun n : ℕ ↦ kaluzaRenewalCoeff c n * ‖z‖ ^ n := by
      funext n; rw [norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg (hqnn n)]
    rw [h]; exact summable_kaluzaRenewalCoeff_powerSeries_norm hc hz
  have hprod :
      (∑' n : ℕ, (kaluzaRenewalCoeff c n : ℂ) * z ^ n) * (∑' n : ℕ, (c n : ℂ) * z ^ n) =
        (∑' n : ℕ, (c n : ℂ) * z ^ n) - 1 := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hq_norm hc_norm]
    have hconv : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
          ((kaluzaRenewalCoeff c k : ℂ) * z ^ k) * ((c (n - k) : ℂ) * z ^ (n - k)) =
        (c n : ℂ) * z ^ n - (if n = 0 then (1 : ℂ) else 0) := fun n ↦ by
      have hsum : ∑ k ∈ Finset.range (n + 1),
          ((kaluzaRenewalCoeff c k : ℂ) * z ^ k) * ((c (n - k) : ℂ) * z ^ (n - k)) =
          (↑(∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k) : ℂ) * z ^ n := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : z ^ k * z ^ (n - k) = z ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        rw [Complex.ofReal_mul]
        calc ((kaluzaRenewalCoeff c k : ℂ) * z ^ k) * ((c (n - k) : ℂ) * z ^ (n - k))
            = ((c (n - k) : ℂ) * (kaluzaRenewalCoeff c k : ℂ)) * (z ^ k * z ^ (n - k)) := by ring
          _ = ((c (n - k) : ℂ) * (kaluzaRenewalCoeff c k : ℂ)) * z ^ n := by rw [hpow]
      rw [hsum]
      have hren := kaluzaRenewalCoeff_renewal_eq hc.zero_eq_one n
      have hsub : ∑ k ∈ Finset.range (n + 1), c (n - k) * kaluzaRenewalCoeff c k =
          c n - (if n = 0 then 1 else 0) := by linarith
      rw [hsub, Complex.ofReal_sub]
      cases n <;> simp
    simp_rw [hconv]
    have hdelta_sum : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
    have hdelta_val : ∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [hn]
    rw [hcsum.tsum_sub hdelta_sum, hdelta_val]
  have hmul :
      (1 - ∑' n : ℕ, (kaluzaRenewalCoeff c n : ℂ) * z ^ n) * (∑' n : ℕ, (c n : ℂ) * z ^ n) = 1 := by
    rw [sub_mul, one_mul, hprod]
    ring
  exact eq_inv_of_mul_eq_one_right hmul

/-- **Kaluza's Lemma** (shifted form): for a Kaluza sequence $c$ with ratio bound $M$ and any
$z \in \mathbb{C}$ with $\|z\| < 1 / M$,
$$\sum_{n=0}^\infty c_n z^n = \left(1 - \sum_{n=0}^\infty q_{n+1} z^{n+1}\right)^{-1},$$
where $q = \mathrm{kaluzaRenewalCoeff}(c)$ is nonnegative. -/
theorem tsum_kaluza_eq_inv {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c)
    {z : ℂ} (hz : ‖z‖ < 1 / M) :
    ∑' n : ℕ, (c n : ℂ) * z ^ n =
      (1 - ∑' n : ℕ, (kaluzaRenewalCoeff c (n + 1) : ℂ) * z ^ (n + 1))⁻¹ := by
  rw [← tsum_kaluzaRenewalCoeff_eq_succ hc hz]
  exact tsum_kaluza_eq_inv_range hc hz

/-- **Kaluza's Lemma** (existential formulation): for every Kaluza sequence $c$ with ratio bound
$M > 0$, there exists a nonnegative sequence $q : \mathbb{N} \to \mathbb{R}$ with $q_0 = 0$ such
that for all $z \in \mathbb{C}$ with $\|z\| < 1 / M$, both power series
$\sum_{n=0}^\infty c_n z^n$ and $\sum_{n=0}^\infty q_{n+1} z^{n+1}$ converge, the denominator
$1 - \sum_{n=0}^\infty q_{n+1} z^{n+1}$ is nonzero, and
$$\sum_{n=0}^\infty c_n z^n = \left(1 - \sum_{n=0}^\infty q_{n+1} z^{n+1}\right)^{-1}.$$ -/
theorem kaluza_lemma {M : ℝ} {c : ℕ → ℝ} (hc : IsKaluzaSeq M c) :
    ∃ q : ℕ → ℝ, q 0 = 0 ∧ (∀ n : ℕ, 0 ≤ q n) ∧
      ∀ z : ℂ, ‖z‖ < 1 / M →
        Summable (fun n : ℕ ↦ (c n : ℂ) * z ^ n) ∧
        Summable (fun n : ℕ ↦ (q (n + 1) : ℂ) * z ^ (n + 1)) ∧
        1 - ∑' n : ℕ, (q (n + 1) : ℂ) * z ^ (n + 1) ≠ 0 ∧
        ∑' n : ℕ, (c n : ℂ) * z ^ n =
          (1 - ∑' n : ℕ, (q (n + 1) : ℂ) * z ^ (n + 1))⁻¹ := by
  refine ⟨kaluzaRenewalCoeff c, kaluzaRenewalCoeff_zero c,
    kaluzaRenewalCoeff_nonneg hc.zero_eq_one hc.pos hc.ratio_mono, fun z hz ↦ ?_⟩
  refine ⟨summable_kaluza_powerSeries hc hz, ?_,
    one_sub_tsum_kaluzaRenewalCoeff_succ_ne_zero hc hz, tsum_kaluza_eq_inv hc hz⟩
  exact (summable_nat_add_iff 1).mpr (summable_kaluzaRenewalCoeff_powerSeries hc hz)

end KaluzaLemma

/-! ### Section 4: Positive and Negative Witnesses -/

section Witnesses

/-- Every geometric sequence $n \mapsto r^n$ with $0 < r \le M$ is a Kaluza sequence with ratio
bound $M$. -/
theorem isKaluzaSeq_pow {M r : ℝ} (hr0 : 0 < r) (hrM : r ≤ M) :
    IsKaluzaSeq M (fun n : ℕ ↦ r ^ n) := by
  have hratio : ∀ n : ℕ, r ^ (n + 1) / r ^ n = r := fun n ↦ by
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_pos hr0 n).ne']
  refine ⟨hr0.trans_le hrM, by simp, fun n ↦ pow_pos hr0 n, ?_, fun n ↦ by
    dsimp only; rw [hratio]; exact hrM⟩
  intro m n _
  dsimp only
  rw [hratio m, hratio n]

/-- The harmonic-moment sequence $n \mapsto 1 / (n + 1)$ is a Kaluza sequence with ratio bound
$1$. -/
theorem isKaluzaSeq_inv_add_one :
    IsKaluzaSeq 1 (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  rw [isKaluzaSeq_iff_sq_le_mul]
  refine ⟨one_pos, by norm_num, fun n ↦ by positivity, fun n ↦ ?_, fun n ↦ ?_⟩
  · have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hcast1 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    have hcast2 : ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
    rw [hcast1, hcast2, div_pow, one_pow, one_div_mul_one_div,
      one_div_le_one_div (pow_pos h2 2) (mul_pos h1 h3)]
    nlinarith
  · have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast1 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast1, div_le_one (div_pos one_pos h1),
      one_div_le_one_div h2 h1]
    linarith

/-- Non-example: the spiked sequence $c_1 = 2$, $c_n = 1$ ($n \ne 1$) is not a Kaluza sequence for
any bound $M \in \mathbb{R}$, because its successive ratios drop from $2$ to $1/2$. -/
theorem not_isKaluzaSeq_spike (M : ℝ) :
    ¬ IsKaluzaSeq M (fun n : ℕ ↦ if n = 1 then (2 : ℝ) else 1) := by
  intro hc
  have h := hc.ratio_mono (Nat.zero_le 1)
  norm_num at h

/-- Non-example: the geometric sequence $n \mapsto 2^n$ is not a Kaluza sequence with bound $1$,
because its successive ratios equal $2 > 1$. -/
theorem not_isKaluzaSeq_one_two_pow :
    ¬ IsKaluzaSeq 1 (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  intro hc
  have h := hc.ratio_le 0
  norm_num at h

/-- Non-vacuity witness: there exists a Kaluza sequence with ratio bound $1$. -/
theorem exists_isKaluzaSeq : ∃ c : ℕ → ℝ, IsKaluzaSeq 1 c := by
  exact ⟨fun n ↦ 1 / ((n : ℝ) + 1), isKaluzaSeq_inv_add_one⟩

/-- Non-tautology witness: for every $M \in \mathbb{R}$, there exists a positive normalized
sequence that is not a Kaluza sequence with ratio bound $M$. -/
theorem exists_not_isKaluzaSeq (M : ℝ) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ (∀ n : ℕ, 0 < c n) ∧ ¬ IsKaluzaSeq M c := by
  exact ⟨fun n ↦ if n = 1 then (2 : ℝ) else 1, by simp,
    fun n ↦ by dsimp only; split_ifs <;> norm_num, not_isKaluzaSeq_spike M⟩

end Witnesses

end PaperLib.Real
