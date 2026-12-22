module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field

/-!
# D'Arcais Polynomials, Colored Partitions, and Associated Laguerre Bounds

This module develops the algebraic, combinatorial, and analytic theory of the D'Arcais (or
Nekrasov--Okounkov) polynomials `Polynomial.dArcais K n` over characteristic-zero fields `K`,
together with harmonic divisor-sum bounds, Euler's partition recurrence, the Heim--Luca--Neuhauser
associated Laguerre lower bounds, and the Bessenrodt--Ono and Turán difference polynomials:

- **Divisor-sum bounds and Euler's partition recurrence (`ArithmeticFunction`, `Nat.Partition`)**:
  Elementary lower bounds `ArithmeticFunction.self_le_sigma_one` and
  `ArithmeticFunction.sigma_one_pos`, logarithmic upper bounds
  `ArithmeticFunction.sigma_one_lt_mul_one_add_log` and
  `ArithmeticFunction.sigma_one_le_mul_one_add_log` via telescoping harmonic differences,
  Euler's divisor-sum recurrence `Nat.Partition.mul_card_eq_sum_Icc_sigma`, and monotonicity
  `Nat.Partition.monotone_card` and `Nat.Partition.strictMonoOn_card`.
- **D'Arcais polynomials (`Polynomial.dArcais`)**:
  Divisor-sum recurrence (`Polynomial.dArcais_of_one_le`,
  `Polynomial.mul_dArcais_eq_X_mul_sum_Icc`), low-degree closed forms (`Polynomial.dArcais_one`,
  `Polynomial.dArcais_two`, `Polynomial.dArcais_three`), functoriality (`Polynomial.map_dArcais`),
  exact degree and leading coefficient (`Polynomial.degree_dArcais`, `Polynomial.natDegree_dArcais`,
  `Polynomial.leadingCoeff_dArcais`), strict coefficient positivity over ordered fields
  (`Polynomial.coeff_dArcais_nonneg`, `Polynomial.coeff_dArcais_pos`), specialization to colored
  partition numbers (`Polynomial.eval_natCast_dArcais`,
  `Polynomial.eval_natCast_dArcais_eq_card_coloredPartition`, `Polynomial.eval_one_dArcais`),
  Cauchy convolution (`Polynomial.eval_add_dArcais`), and index monotonicity on $[1, \infty)$
  (`Polynomial.monotone_eval_dArcais_of_one_le`, `Polynomial.strictMono_eval_dArcais_of_one_lt`,
  `Polynomial.strictMonoOn_eval_dArcais_of_one_le`,
  `Polynomial.eval_dArcais_one_lt_zero_of_lt_one`).
- **Associated Laguerre and binomial lower bounds**:
  Reflected parameter-$1$ generalized Laguerre identity `Polynomial.mul_X_comp_neg_genLaguerre_one`,
  coefficientwise lower bound `Polynomial.choose_div_factorial_le_coeff_dArcais`, and evaluation
  bounds `Polynomial.mul_eval_neg_genLaguerre_one_le_eval_dArcais`,
  `Polynomial.sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais`, and
  `Polynomial.sum_Icc_choose_div_factorial_le_card_partition`.
- **Bessenrodt--Ono and Turán difference polynomials and the Heim--Neuhauser conjecture**:
  `Polynomial.dArcaisBessenrodtOno`, `Polynomial.dArcaisTuranDelta`, exact degrees and positive
  leading coefficients, `Polynomial.HeimNeuhauserConjecture`, conditional colored-partition
  log-concavity, and unconditional boundary/exception witnesses at $(2, 0)$, $(6, 4)$, and $(5, 3)$.

## Main declarations

- `ArithmeticFunction.self_le_sigma_one`, `ArithmeticFunction.sigma_one_pos`,
  `ArithmeticFunction.sigma_one_lt_mul_one_add_log`,
  `ArithmeticFunction.sigma_one_le_mul_one_add_log`: lower and logarithmic upper bounds on
  $\sigma_1(n)$.
- `Nat.Partition.mul_card_eq_sum_Icc_sigma`, `Nat.Partition.monotone_card`,
  `Nat.Partition.strictMonoOn_card`: Euler's divisor-sum recurrence and partition monotonicity.
- `Polynomial.dArcais`, `Polynomial.dArcais_def`, `Polynomial.dArcais_zero`,
  `Polynomial.dArcais_of_one_le`, `Polynomial.mul_dArcais_eq_X_mul_sum_Icc`,
  `Polynomial.eval_dArcais_of_one_le`, `Polynomial.mul_eval_dArcais_eq_sum_Icc`,
  `Polynomial.dArcais_one`, `Polynomial.dArcais_two`, `Polynomial.dArcais_three`,
  `Polynomial.map_dArcais`, `Polynomial.coeff_dArcais_zero`, `Polynomial.eval_zero_dArcais`,
  `Polynomial.coeff_dArcais_eq_zero_of_gt`, `Polynomial.coeff_dArcais_self`,
  `Polynomial.degree_dArcais`, `Polynomial.natDegree_dArcais`, `Polynomial.leadingCoeff_dArcais`,
  `Polynomial.dArcais_ne_zero`, `Polynomial.coeff_dArcais_nonneg`, `Polynomial.coeff_dArcais_pos`,
  `Polynomial.eval_dArcais_nonneg`, `Polynomial.eval_dArcais_pos`,
  `Polynomial.strictMonoOn_eval_dArcais`: D'Arcais polynomial core API.
- `Polynomial.eval_natCast_dArcais`, `Polynomial.eval_natCast_dArcais_eq_card_coloredPartition`,
  `Polynomial.eval_one_dArcais`, `Polynomial.eval_add_dArcais`,
  `Polynomial.monotone_eval_dArcais_of_one_le`, `Polynomial.strictMono_eval_dArcais_of_one_lt`,
  `Polynomial.strictMonoOn_eval_dArcais_of_one_le`,
  `Polynomial.eval_dArcais_one_lt_zero_of_lt_one`: colored-partition bridges, Cauchy convolution,
  and sharp index monotonicity.
- `Polynomial.mul_X_comp_neg_genLaguerre_one`, `Polynomial.choose_div_factorial_le_coeff_dArcais`,
  `Polynomial.eval_neg_genLaguerre_one_eq_sum_Icc`,
  `Polynomial.mul_eval_neg_genLaguerre_one_le_eval_dArcais`,
  `Polynomial.sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais`,
  `Polynomial.sum_Icc_choose_div_factorial_le_card_partition`: Heim--Luca--Neuhauser Laguerre and
  binomial lower bounds.
- `Polynomial.dArcaisBessenrodtOno`, `Polynomial.dArcaisTuranDelta`,
  `Polynomial.HeimNeuhauserConjecture`, `Polynomial.dArcaisTuranDelta_two_zero_eval_two`,
  `Polynomial.dArcaisTuranDelta_six_four_eval_two`, `Polynomial.exists_dArcais_witness`:
  Bessenrodt--Ono and Turán difference polynomials, canonical conjecture predicate, and witnesses.

## References

* Bernhard Heim, Markus Neuhauseer, *Proof of the Bessenrodt--Ono inequality by Induction*,
  arXiv:2108.00191 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

/-! ### Section 1: Divisor-Sum Bounds and Euler's Partition Recurrence -/

namespace ArithmeticFunction

/-- Every natural number `n` is bounded above by its sum of divisors `σ 1 n`. -/
theorem self_le_sigma_one (n : ℕ) : n ≤ ArithmeticFunction.sigma 1 n := by
  rcases eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · rw [ArithmeticFunction.sigma_apply]
    have hle := Finset.single_le_sum (f := fun d ↦ d ^ 1) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)
    simpa only [pow_one] using hle

/-- For `1 ≤ n`, the sum of divisors `σ 1 n` is strictly positive. -/
theorem sigma_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ArithmeticFunction.sigma 1 n :=
  lt_of_lt_of_le hn (self_le_sigma_one n)

private lemma sigma_one_eq_mul_sum_divisors_inv {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) = (n : ℝ) * ∑ d ∈ n.divisors, (1 / (d : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩
  · intro d₁ hd₁ d₂ hd₂ hEq
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) hn0, hEq,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) hn0]
  · intro d hd
    refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn0
  · intro d hd
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hq0 : ((n / d : ℕ) : ℝ) ≠ 0 := by
      have hdvd := Nat.dvd_of_mem_divisors hd
      exact Nat.cast_ne_zero.mpr fun h0 ↦ hn0 (by rw [← Nat.mul_div_cancel' hdvd, h0, mul_zero])
    simp only [pow_one]
    field_simp [hq0]
    exact hmul

private lemma one_div_lt_log_sub_log {d : ℕ} (hd : 2 ≤ d) :
    1 / (d : ℝ) < Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 1 ≤ d - 1 := by omega
    positivity
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hd1_pos hd_pos) (by
    rw [ne_eq, div_eq_one_iff_eq hd_pos.ne', hcast]
    linarith)
  rw [Real.log_div hd1_pos.ne' hd_pos.ne', hcast,
    show ((d : ℝ) - 1) / (d : ℝ) - 1 = -(1 / (d : ℝ)) by field_simp; ring] at hlt
  rw [hcast]
  linarith

private lemma sum_Icc_one_div_lt_one_add_log {n : ℕ} (hn : 2 ≤ n) :
    (∑ d ∈ Finset.Icc 1 n, (1 / (d : ℝ))) < 1 + Real.log (n : ℝ) := by
  refine Nat.le_induction ?_ ?_ n hn
  · have h2 := one_div_lt_log_sub_log (le_rfl : 2 ≤ 2)
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num at h2 ⊢
    linarith
  · intro m hm ih
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep := one_div_lt_log_sub_log (by omega : 2 ≤ m + 1)
    simp only [Nat.add_sub_cancel] at hstep
    push_cast at hstep ⊢
    linarith

/-- Strict harmonic-logarithmic upper bound on the sum of divisors: for every `n > 1`,
`σ 1 n < n * (1 + log n)`. -/
theorem sigma_one_lt_mul_one_add_log {n : ℕ} (hn : 1 < n) :
    (ArithmeticFunction.sigma 1 n : ℝ) < (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  rw [sigma_one_eq_mul_sum_divisors_inv hn1]
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
  have hle : (∑ d ∈ n.divisors, (1 / (d : ℝ))) ≤ ∑ d ∈ Finset.Icc 1 n, (1 / (d : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ by positivity
  have hlt := hle.trans_lt (sum_Icc_one_div_lt_one_add_log (by omega : 2 ≤ n))
  exact mul_lt_mul_of_pos_left hlt (by positivity)

/-- Harmonic-logarithmic upper bound on the sum of divisors: for every `n ≥ 1`,
`σ 1 n ≤ n * (1 + log n)`. -/
theorem sigma_one_le_mul_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · exact (sigma_one_lt_mul_one_add_log hlt).le

end ArithmeticFunction

namespace Nat.Partition

/-- **Euler's divisor-sum recurrence** for ordinary integer partition numbers:
`n * p(n) = ∑ k ∈ Icc 1 n, σ_1(k) * p(n - k)`. -/
theorem mul_card_eq_sum_Icc_sigma (n : ℕ) :
    n * Fintype.card n.Partition =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k * Fintype.card (n - k).Partition := by
  have h := Combinatorics.mul_weightedPartitionCount_pow_pred_eq_sum_Icc (le_rfl : 1 ≤ 1) n
  simpa only [Nat.sub_self, pow_zero, Combinatorics.weightedPartitionCount_const_one] using h

/-- The partition function `n ↦ Fintype.card n.Partition` is monotone nondecreasing on `ℕ`. -/
theorem monotone_card : Monotone (fun n : ℕ ↦ Fintype.card n.Partition) := by
  intro a b hab
  dsimp only
  rw [← Combinatorics.weightedPartitionCount_const_one a,
    ← Combinatorics.weightedPartitionCount_const_one b]
  exact Combinatorics.monotone_weightedPartitionCount_of_one_le le_rfl hab

private lemma card_lt_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card n.Partition < Fintype.card (n + 1).Partition := by
  let insOne : n.Partition → (n + 1).Partition := fun p ↦
    { parts := 1 ::ₘ p.parts
      parts_pos := fun hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ by omega) p.parts_pos
      parts_sum := by simp [p.parts_sum, add_comm] }
  have hins_inj : Function.Injective insOne := fun p₁ p₂ h ↦ by
    have hp := congrArg Nat.Partition.parts h
    simp only [insOne, Multiset.cons_inj_right] at hp
    exact Nat.Partition.ext hp
  let single : (n + 1).Partition :=
    { parts := {n + 1}
      parts_pos := by simp
      parts_sum := by simp }
  have hnotMem : single ∉ Set.range insOne := by
    rintro ⟨p, hp⟩
    have hmem : 1 ∈ single.parts := by rw [← hp]; simp [insOne]
    simp only [single, Multiset.mem_singleton] at hmem
    omega
  exact Fintype.card_lt_of_injective_of_notMem insOne hins_inj hnotMem

/-- The partition function `n ↦ Fintype.card n.Partition` is strictly increasing on `Set.Ici 1`. -/
theorem strictMonoOn_card : StrictMonoOn (fun n : ℕ ↦ Fintype.card n.Partition) (Set.Ici 1) := by
  intro a ha b _ hab
  exact (card_lt_succ_of_one_le ha).trans_le (monotone_card (Nat.succ_le_of_lt hab))

end Nat.Partition

/-! ### Section 2: D'Arcais (Nekrasov--Okounkov) Polynomials -/

namespace Polynomial

section FieldCharZero

variable (K : Type*) [Field K] [CharZero K]

/-- The `n`-th **D'Arcais polynomial** (or **Nekrasov--Okounkov polynomial**) `P_n(X) ∈ K[X]` over
a field `K` of characteristic zero, defined recursively by `P_0(X) = 1` and
`P_n(X) = (X / n) * ∑_{k = 1}^n σ_1(k) P_{n - k}(X)` for `n ≥ 1`. -/
noncomputable def dArcais (n : ℕ) : K[X] :=
  Nat.strongRecOn n fun m ih ↦
    if hm : m = 0 then 1
    else
      C (algebraMap ℚ K (1 / (m : ℚ))) * X *
        ∑ k ∈ (Finset.Icc 1 m).attach,
          C (ArithmeticFunction.sigma 1 k.val : K) *
            ih (m - k.val) (by have := Finset.mem_Icc.mp k.property; omega)

/-- The `0`-th D'Arcais polynomial is `1`. -/
@[simp, grind =]
theorem dArcais_zero : dArcais K 0 = 1 := by
  rw [dArcais, Nat.strongRecOn_eq]
  simp

/-- Divisor-sum recurrence for `dArcais K n` when `1 ≤ n`. -/
theorem dArcais_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    dArcais K n =
      C (1 / (n : K)) * X *
        ∑ k ∈ Finset.Icc 1 n, C (ArithmeticFunction.sigma 1 k : K) * dArcais K (n - k) := by
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [dArcais, Nat.strongRecOn_eq]
  rw [dite_eq_right hn0, map_div₀, map_one, map_natCast]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 n) fun k ↦
    C (ArithmeticFunction.sigma 1 k : K) * dArcais K (n - k)

/-- Recursive unfolding of `Polynomial.dArcais` valid for all `n : ℕ`. -/
theorem dArcais_def (n : ℕ) :
    dArcais K n =
      if n = 0 then 1
      else
        C (1 / (n : K)) * X *
          ∑ k ∈ Finset.Icc 1 n, C (ArithmeticFunction.sigma 1 k : K) * dArcais K (n - k) := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', dArcais_of_one_le K hn]

/-- The `1`-st D'Arcais polynomial is `X`. -/
@[simp, grind =]
theorem dArcais_one : dArcais K 1 = X := by
  rw [dArcais_of_one_le K le_rfl]
  simp

/-- Closed form of the `2`-nd D'Arcais polynomial: `P_2(X) = (1 / 2) X (X + 3)`. -/
theorem dArcais_two : dArcais K 2 = C (1 / 2 : K) * X * (X + C 3) := by
  have hsigma2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [dArcais_of_one_le K (by decide : 1 ≤ 2), show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [Nat.cast_ofNat, ArithmeticFunction.sigma_one, Nat.cast_one, map_one, one_mul,
    hsigma2, Nat.sub_self, dArcais_zero, mul_one]
  rw [show 2 - 1 = 1 by decide, dArcais_one]

/-- Constant term of `dArcais K n`: `1` at `n = 0` and `0` for `n ≥ 1`. -/
@[simp]
theorem coeff_dArcais_zero (n : ℕ) : (dArcais K n).coeff 0 = if n = 0 then 1 else 0 := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', dArcais_of_one_le K hn, mul_comm (C _), mul_assoc, coeff_X_mul_zero]

/-- Evaluating `dArcais K n` at `0` gives `1` at `n = 0` and `0` for `n ≥ 1`. -/
@[simp]
theorem eval_zero_dArcais (n : ℕ) : (dArcais K n).eval 0 = if n = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_dArcais_zero]

/-- Vanishing of `coeff k` of `dArcais K n` above degree `n` (`n < k`). -/
theorem coeff_dArcais_eq_zero_of_gt {n k : ℕ} (hnk : n < k) : (dArcais K n).coeff k = 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · rw [dArcais_zero, coeff_one, ite_eq_right hnk.ne']
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [dArcais_of_one_le K hn, mul_comm (C _), mul_assoc, coeff_X_mul, coeff_C_mul,
        finsetSum_coeff]
      suffices hsum : (∑ m ∈ Finset.Icc 1 n,
          (C (ArithmeticFunction.sigma 1 m : K) * dArcais K (n - m)).coeff j) = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_bds := Finset.mem_Icc.mp hm
      rw [coeff_C_mul, ih (n - m) (by omega) (by omega), mul_zero]

/-- The `n`-th coefficient of `dArcais K n` equals `1 / n !`. -/
@[simp]
theorem coeff_dArcais_self (n : ℕ) : (dArcais K n).coeff n = 1 / (n ! : K) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [dArcais_of_one_le K (Nat.succ_pos m), mul_comm (C _), mul_assoc, coeff_X_mul, coeff_C_mul,
      finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [ArithmeticFunction.sigma_one, Nat.cast_one, map_one, one_mul, Nat.succ_sub_one, ih,
        Nat.factorial_succ, Nat.cast_mul]
      ring
    · intro k hk hk1
      have hk_bds := Finset.mem_Icc.mp hk
      rw [coeff_C_mul, coeff_dArcais_eq_zero_of_gt K (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩) hnot

/-- Denominator-cleared recurrence
`C n * dArcais K n = X * ∑_{k = 1}^n C (σ_1 k) * dArcais K (n - k)` for all `n : ℕ`. -/
theorem mul_dArcais_eq_X_mul_sum_Icc (n : ℕ) :
    C (n : K) * dArcais K n =
      X * ∑ k ∈ Finset.Icc 1 n, C (ArithmeticFunction.sigma 1 k : K) * dArcais K (n - k) := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [dArcais_of_one_le K hn, ← mul_assoc, ← mul_assoc, ← C_mul, mul_one_div_cancel hn0,
      map_one, one_mul]

/-- Closed form of the `3`-rd D'Arcais polynomial: `P_3(X) = (1 / 6) X (X^2 + 9 X + 8)`. -/
theorem dArcais_three : dArcais K 3 = C (1 / 6 : K) * X * (X ^ 2 + C 9 * X + C 8) := by
  have hsigma2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hsigma3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  rw [dArcais_of_one_le K (by decide : 1 ≤ 3), show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), ArithmeticFunction.sigma_one, hsigma2, hsigma3,
    Nat.reduceSub, dArcais_two, dArcais_one, dArcais_zero, Nat.cast_one, Nat.cast_ofNat,
    map_one, one_mul, mul_one]
  have h1 : C (1 / 3 : K) * C (1 / 2 : K) = C (1 / 6 : K) := by
    rw [← C_mul]; congr 1; norm_num
  have h2 : C (1 / 3 : K) * C (3 : K) = C (1 : K) := by
    rw [← C_mul]; congr 1; norm_num
  have h3 : C (1 / 3 : K) * C (4 : K) = C (1 / 6 : K) * C (8 : K) := by
    rw [← C_mul, ← C_mul]; congr 1; norm_num
  have h4 : C (1 / 6 : K) * C (3 : K) + C (1 : K) = C (1 / 6 : K) * C (9 : K) := by
    rw [← C_mul, ← C_add, ← C_mul]; congr 1; norm_num
  calc C (1 / 3 : K) * X * (C (1 / 2 : K) * X * (X + C 3) + (C 3 * X + C 4))
      = (C (1 / 3 : K) * C (1 / 2 : K)) * X ^ 3 +
          (C (1 / 3 : K) * C (1 / 2 : K) * C 3 + C (1 / 3 : K) * C 3) * X ^ 2 +
          (C (1 / 3 : K) * C 4) * X := by ring
    _ = C (1 / 6 : K) * X ^ 3 + (C (1 / 6 : K) * C 3 + C 1) * X ^ 2 +
          (C (1 / 6 : K) * C 8) * X := by rw [h1, h2, h3]
    _ = C (1 / 6 : K) * X ^ 3 + (C (1 / 6 : K) * C 9) * X ^ 2 +
          (C (1 / 6 : K) * C 8) * X := by rw [h4]
    _ = C (1 / 6 : K) * X * (X ^ 2 + C 9 * X + C 8) := by ring

/-- The degree of `dArcais K n` in `WithBot ℕ` is `n`. -/
@[simp]
theorem degree_dArcais (n : ℕ) : (dArcais K n).degree = n := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    norm_cast at hk
    exact coeff_dArcais_eq_zero_of_gt K hk
  · rw [coeff_dArcais_self]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- The natural degree of `dArcais K n` is `n`. -/
@[simp]
theorem natDegree_dArcais (n : ℕ) : (dArcais K n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_dArcais K n)

/-- The leading coefficient of `dArcais K n` is `1 / n !`. -/
@[simp]
theorem leadingCoeff_dArcais (n : ℕ) : (dArcais K n).leadingCoeff = 1 / (n ! : K) := by
  rw [leadingCoeff, natDegree_dArcais, coeff_dArcais_self]

/-- Every D'Arcais polynomial `dArcais K n` is nonzero. -/
theorem dArcais_ne_zero (n : ℕ) : dArcais K n ≠ 0 :=
  (dArcais K n).degree_ne_bot.mp (by simp)

end FieldCharZero

/-- Pointwise evaluation recurrence for `dArcais K n` when `1 ≤ n`. -/
theorem eval_dArcais_of_one_le {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (dArcais K n).eval x =
      (x / (n : K)) *
        ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.sigma 1 k : K) * (dArcais K (n - k)).eval x := by
  rw [dArcais_of_one_le K hn, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum, one_div]
  simp_rw [eval_mul, eval_C]
  ring

/-- Denominator-cleared pointwise evaluation recurrence for `dArcais K n` for all `n : ℕ`. -/
theorem mul_eval_dArcais_eq_sum_Icc {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (n : K) * (dArcais K n).eval x =
      x * ∑ k ∈ Finset.Icc 1 n,
        (ArithmeticFunction.sigma 1 k : K) * (dArcais K (n - k)).eval x := by
  have h := congrArg (eval x) (mul_dArcais_eq_X_mul_sum_Icc K n)
  simpa only [eval_mul, eval_C, eval_X, eval_finsetSum] using h

/-- Functoriality of `dArcais` under ring homomorphisms between fields of characteristic zero. -/
@[simp]
theorem map_dArcais {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (n : ℕ) : (dArcais K n).map f = dArcais L n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp
    · rw [dArcais_of_one_le K hn, dArcais_of_one_le L hn]
      simp only [Polynomial.map_mul, map_C, map_div₀, map_one, map_natCast, map_X,
        Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_bds := Finset.mem_Icc.mp hk
      rw [Polynomial.map_natCast, ih (n - k) (by omega)]

section OrderedField

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over any linearly ordered field `K`, all coefficients of `dArcais K n` are nonnegative. -/
theorem coeff_dArcais_nonneg (n k : ℕ) : 0 ≤ (dArcais K n).coeff k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · rw [dArcais_zero, coeff_one]
      split_ifs <;> norm_num
    · cases k with
      | zero => simp [hn.ne']
      | succ j =>
        rw [dArcais_of_one_le K hn, mul_comm (C _), mul_assoc, coeff_X_mul, coeff_C_mul,
          finsetSum_coeff]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm ↦ ?_)
        have hm_bds := Finset.mem_Icc.mp hm
        rw [coeff_C_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (ih (n - m) (by omega) j)

/-- Over any linearly ordered field `K`, `(dArcais K n).coeff k > 0` whenever `1 ≤ k ≤ n`. -/
theorem coeff_dArcais_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < (dArcais K n).coeff k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [dArcais_of_one_le K (Nat.succ_pos m), mul_comm (C _), mul_assoc, coeff_X_mul, coeff_C_mul,
      finsetSum_coeff]
    refine mul_pos (by positivity) ?_
    cases j with
    | zero =>
      refine lt_of_lt_of_le (b := (C (ArithmeticFunction.sigma 1 (m + 1) : K) *
          dArcais K 0).coeff 0) ?_ ?_
      · simp only [dArcais_zero, mul_one, coeff_C_zero]
        exact Nat.cast_pos.mpr (ArithmeticFunction.sigma_one_pos (Nat.succ_pos m))
      · have hle := Finset.single_le_sum
          (f := fun r ↦ (C (ArithmeticFunction.sigma 1 r : K) * dArcais K (m + 1 - r)).coeff 0)
          (fun r _ ↦ by
            rw [coeff_C_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (coeff_dArcais_nonneg K _ _))
          (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
        simpa only [Nat.sub_self] using hle
    | succ i =>
      refine lt_of_lt_of_le (b := (C (ArithmeticFunction.sigma 1 1 : K) *
          dArcais K m).coeff (i + 1)) ?_ ?_
      · simp only [ArithmeticFunction.sigma_one, Nat.cast_one, map_one, one_mul]
        exact ih (Nat.succ_pos i) (by omega)
      · have hle := Finset.single_le_sum
          (f := fun r ↦
            (C (ArithmeticFunction.sigma 1 r : K) * dArcais K (m + 1 - r)).coeff (i + 1))
          (fun r _ ↦ by
            rw [coeff_C_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (coeff_dArcais_nonneg K _ _))
          (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩)
        simpa only [Nat.add_sub_cancel] using hle

end OrderedField

/-- Nonnegativity of `(dArcais ℝ n).eval x` for `0 ≤ x`. -/
theorem eval_dArcais_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ (dArcais ℝ n).eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_dArcais ℝ n).le)]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (coeff_dArcais_nonneg ℝ n k) (pow_nonneg hx k)

/-- Strict positivity of `(dArcais ℝ n).eval x` for `0 < x`. -/
theorem eval_dArcais_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < (dArcais ℝ n).eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_dArcais ℝ n).le)]
  refine lt_of_lt_of_le (b := (dArcais ℝ n).coeff n * x ^ n) ?_ ?_
  · rw [coeff_dArcais_self]
    positivity
  · exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (coeff_dArcais_nonneg ℝ n k)
      (pow_nonneg hx.le k)) (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- For `1 ≤ n`, `x ↦ (dArcais ℝ n).eval x` is strictly increasing on `Set.Ici 0`. -/
theorem strictMonoOn_eval_dArcais {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ (dArcais ℝ n).eval x) (Set.Ici 0) := by
  intro x hx y _ hxy
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_dArcais ℝ n).le),
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_dArcais ℝ n).le)]
  refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx hxy.le k) (coeff_dArcais_nonneg ℝ n k)) ?_
  exact ⟨1, Finset.mem_range.mpr (by omega), by
    simpa only [pow_one] using mul_lt_mul_of_pos_left hxy (coeff_dArcais_pos ℝ le_rfl hn)⟩

/-! ### Section 3: Colored-Partition Bridges, Convolution Law, and Index Monotonicity -/

private lemma weightedDivisorSum_const (k m : ℕ) :
    Combinatorics.weightedDivisorSum (fun _ ↦ k) m = k * ArithmeticFunction.sigma 1 m := by
  rw [Combinatorics.weightedDivisorSum_def, ArithmeticFunction.sigma_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [mul_comm]

/-- Specializing `dArcais K n` at `k : ℕ` recovers the `k`-colored partition number
`Combinatorics.weightedPartitionCount (fun _ ↦ k) n`. -/
@[simp]
theorem eval_natCast_dArcais (K : Type*) [Field K] [CharZero K] (k n : ℕ) :
    (dArcais K n).eval (k : K) = (Combinatorics.weightedPartitionCount (fun _ ↦ k) n : K) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      refine mul_left_cancel₀ hn0 ?_
      rw [mul_eval_dArcais_eq_sum_Icc]
      have hrec := congrArg (Nat.cast (R := K))
        (Combinatorics.mul_weightedPartitionCount_eq_sum_Icc (fun _ ↦ k) n)
      push_cast at hrec
      rw [hrec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_bds := Finset.mem_Icc.mp hm
      rw [ih (n - m) (by omega), weightedDivisorSum_const]
      push_cast
      ring

/-- Specializing `dArcais K n` at `k : ℕ` equals the cardinality of
`Combinatorics.ColoredPartition (fun _ ↦ k) n`. -/
theorem eval_natCast_dArcais_eq_card_coloredPartition (K : Type*) [Field K] [CharZero K]
    (k n : ℕ) :
    (dArcais K n).eval (k : K) =
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ k) n) : K) := by
  rw [eval_natCast_dArcais, Combinatorics.card_coloredPartition]

/-- Evaluating `dArcais K n` at `1` recovers the ordinary partition number
`Fintype.card n.Partition`. -/
@[simp]
theorem eval_one_dArcais (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (dArcais K n).eval 1 = (Fintype.card n.Partition : K) := by
  simpa [Combinatorics.weightedPartitionCount_const_one] using eval_natCast_dArcais K 1 n

/-- **Cauchy convolution identity** for D'Arcais polynomials:
`P_n(x + y) = ∑_{(i, j) ∈ antidiagonal n} P_i(x) * P_j(y)`. -/
theorem eval_add_dArcais {K : Type*} [Field K] [CharZero K] (n : ℕ) (x y : K) :
    (dArcais K n).eval (x + y) =
      ∑ ij ∈ Finset.antidiagonal n, (dArcais K ij.1).eval x * (dArcais K ij.2).eval y := by
  have hinf : (Set.range (Nat.cast : ℕ → K)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hstep1 : ∀ l : ℕ,
      (dArcais K n).eval (x + (l : K)) =
        ∑ ij ∈ Finset.antidiagonal n, (dArcais K ij.1).eval x * (dArcais K ij.2).eval (l : K) := by
    intro l
    let P₁ : K[X] := (dArcais K n).comp (X + C (l : K))
    let Q₁ : K[X] :=
      ∑ ij ∈ Finset.antidiagonal n, C ((dArcais K ij.2).eval (l : K)) * dArcais K ij.1
    have hPQ₁ : P₁ = Q₁ := by
      refine eq_of_infinite_eval_eq P₁ Q₁ (hinf.mono ?_)
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq, P₁, Q₁, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
        eval_natCast_dArcais, eval_finsetSum, eval_mul]
      have hadd := congrArg (Nat.cast (R := K))
        (Combinatorics.weightedPartitionCount_add (fun _ ↦ k) (fun _ ↦ l) n)
      push_cast at hadd
      rw [hadd]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hev := congrArg (eval x) hPQ₁
    simpa only [P₁, Q₁, eval_comp, eval_add, eval_X, eval_C, eval_finsetSum, eval_mul,
      mul_comm ((dArcais K _).eval (l : K))] using hev
  let P₂ : K[X] := (dArcais K n).comp (C x + X)
  let Q₂ : K[X] := ∑ ij ∈ Finset.antidiagonal n, C ((dArcais K ij.1).eval x) * dArcais K ij.2
  have hPQ₂ : P₂ = Q₂ := by
    refine eq_of_infinite_eval_eq P₂ Q₂ (hinf.mono ?_)
    rintro _ ⟨l, rfl⟩
    simpa only [Set.mem_ofPred_eq, P₂, Q₂, eval_comp, eval_add, eval_C, eval_X, eval_finsetSum,
      eval_mul] using hstep1 l
  have hev := congrArg (eval y) hPQ₂
  simpa only [P₂, Q₂, eval_comp, eval_add, eval_C, eval_X, eval_finsetSum, eval_mul] using hev

private lemma eval_dArcais_eq_sum_range_partition (n : ℕ) (x : ℝ) :
    (dArcais ℝ n).eval x =
      ∑ i ∈ Finset.range (n + 1),
        (dArcais ℝ i).eval (x - 1) * (Fintype.card (n - i).Partition : ℝ) := by
  conv_lhs => rw [show x = (x - 1) + 1 by ring]
  rw [eval_add_dArcais, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (dArcais ℝ i).eval (x - 1) * (dArcais ℝ j).eval 1)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_one_dArcais]

/-- For `1 ≤ x`, `n ↦ (dArcais ℝ n).eval x` is monotone nondecreasing on `ℕ`. -/
theorem monotone_eval_dArcais_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Monotone (fun n ↦ (dArcais ℝ n).eval x) := by
  have hx0 : 0 ≤ x - 1 := by linarith
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [eval_dArcais_eq_sum_range_partition n x, eval_dArcais_eq_sum_range_partition (n + 1) x,
    Finset.sum_range_succ (f := fun i ↦
      (dArcais ℝ i).eval (x - 1) * (Fintype.card (n + 1 - i).Partition : ℝ))]
  have hle : (∑ i ∈ Finset.range (n + 1),
        (dArcais ℝ i).eval (x - 1) * (Fintype.card (n - i).Partition : ℝ)) ≤
      ∑ i ∈ Finset.range (n + 1),
        (dArcais ℝ i).eval (x - 1) * (Fintype.card (n + 1 - i).Partition : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.Partition.monotone_card (by omega)))
      (eval_dArcais_nonneg hx0 i)
  exact le_add_of_le_of_nonneg hle
    (mul_nonneg (eval_dArcais_nonneg hx0 (n + 1)) (Nat.cast_nonneg _))

/-- For `1 < x`, `n ↦ (dArcais ℝ n).eval x` is strictly increasing on `ℕ`. -/
theorem strictMono_eval_dArcais_of_one_lt {x : ℝ} (hx : 1 < x) :
    StrictMono (fun n ↦ (dArcais ℝ n).eval x) := by
  have hx0 : 0 < x - 1 := by linarith
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [eval_dArcais_eq_sum_range_partition n x, eval_dArcais_eq_sum_range_partition (n + 1) x,
    Finset.sum_range_succ (f := fun i ↦
      (dArcais ℝ i).eval (x - 1) * (Fintype.card (n + 1 - i).Partition : ℝ))]
  have hle : (∑ i ∈ Finset.range (n + 1),
        (dArcais ℝ i).eval (x - 1) * (Fintype.card (n - i).Partition : ℝ)) ≤
      ∑ i ∈ Finset.range (n + 1),
        (dArcais ℝ i).eval (x - 1) * (Fintype.card (n + 1 - i).Partition : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.Partition.monotone_card (by omega)))
      (eval_dArcais_nonneg hx0.le i)
  refine lt_add_of_le_of_pos hle ?_
  rw [Nat.sub_self, show Fintype.card (Nat.Partition 0) = 1 from Fintype.card_unique]
  simpa using eval_dArcais_pos hx0 (n + 1)

/-- For `1 ≤ x`, `n ↦ (dArcais ℝ n).eval x` is strictly increasing on `Set.Ici 1`. -/
theorem strictMonoOn_eval_dArcais_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    StrictMonoOn (fun n ↦ (dArcais ℝ n).eval x) (Set.Ici 1) := by
  have hx0 : 0 ≤ x - 1 := by linarith
  have hstep : ∀ {n : ℕ}, 1 ≤ n → (dArcais ℝ n).eval x < (dArcais ℝ (n + 1)).eval x := by
    intro n hn
    rw [eval_dArcais_eq_sum_range_partition n x, eval_dArcais_eq_sum_range_partition (n + 1) x,
      Finset.sum_range_succ (f := fun i ↦
        (dArcais ℝ i).eval (x - 1) * (Fintype.card (n + 1 - i).Partition : ℝ))]
    have hlt : (∑ i ∈ Finset.range (n + 1),
          (dArcais ℝ i).eval (x - 1) * (Fintype.card (n - i).Partition : ℝ)) <
        ∑ i ∈ Finset.range (n + 1),
          (dArcais ℝ i).eval (x - 1) * (Fintype.card (n + 1 - i).Partition : ℝ) := by
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.Partition.monotone_card (by omega)))
        (eval_dArcais_nonneg hx0 i)) ?_
      refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
      simp only [dArcais_zero, eval_one, one_mul, Nat.sub_zero, Nat.cast_lt]
      exact Nat.Partition.strictMonoOn_card hn (by simp : 1 ≤ n + 1) (Nat.lt_succ_self n)
    have hnonneg : 0 ≤ (dArcais ℝ (n + 1)).eval (x - 1) *
        (Fintype.card (n + 1 - (n + 1)).Partition : ℝ) :=
      mul_nonneg (eval_dArcais_nonneg hx0 (n + 1)) (Nat.cast_nonneg _)
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_right hnonneg)
  intro a ha b _ hab
  exact (hstep ha).trans_le (monotone_eval_dArcais_of_one_le hx (Nat.succ_le_of_lt hab))

/-- Sharpness of `1 ≤ x` for index monotonicity: when `x < 1`, `P_1(x) = x < 1 = P_0(x)`. -/
theorem eval_dArcais_one_lt_zero_of_lt_one {x : ℝ} (hx : x < 1) :
    (dArcais ℝ 1).eval x < (dArcais ℝ 0).eval x := by
  simpa using hx

/-! ### Section 4: Heim--Luca--Neuhauser Associated Laguerre and Binomial Lower Bounds -/

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : R) ^ k * p.coeff k := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, sum_comp, finsetSum_coeff]
  have hpow : ∀ i : ℕ, ((-X : R[X]) ^ i) = C ((-1 : R) ^ i) * X ^ i := fun i ↦ by
    rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← C_pow]
  simp_rw [mul_comp, C_comp, X_pow_comp, hpow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ ite_eq_right hik.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot), ite_eq_left rfl, mul_comm]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega),
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma choose_pred_div_factorial_eq {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hn : 1 ≤ n) :
    (1 / (n : K)) * ((n.choose (m + 1) : K) / (m ! : K)) =
      ((n - 1).choose m : K) / ((m + 1)! : K) := by
  have habs : n * (n - 1).choose m = n.choose (m + 1) * (m + 1) := by
    simpa [Nat.sub_add_cancel hn] using Nat.add_one_mul_choose_eq (n - 1) m
  have habsK : (n : K) * ((n - 1).choose m : K) = (n.choose (m + 1) : K) * ((m + 1 : ℕ) : K) := by
    exact_mod_cast habs
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac0 : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp [hn0, hm0, hfac0]
  linear_combination -habsK

/-- Exact monomial expansion of `(X / n) * L_{n - 1}^{(1)}(-X)` for `1 ≤ n` over any
characteristic-zero field `K`. -/
theorem mul_X_comp_neg_genLaguerre_one (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    C (1 / (n : K)) * X * (genLaguerre K 1 (n - 1)).comp (-X) =
      ∑ k ∈ Finset.Icc 1 n, C (((n - 1).choose (k - 1) : K) / (k ! : K)) * X ^ k := by
  ext j
  rw [mul_comm (C _), mul_assoc, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  cases j with
  | zero =>
    rw [coeff_X_mul_zero, Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by
      have := (Finset.mem_Icc.mp hk).1; omega)]
  | succ m =>
    rw [coeff_X_mul, coeff_C_mul, coeff_comp_neg_X, coeff_genLaguerre]
    by_cases hm : m ≤ n - 1
    · have hmn : m + 1 ≤ n := by omega
      rw [ite_eq_left hm, Finset.sum_eq_single (m + 1)
        (fun k _ hkm ↦ ite_eq_right hkm.symm)
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hmn⟩) hnot), ite_eq_left rfl]
      have h1n : (1 : K) + ((n - 1 : ℕ) : K) = (n : K) := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      have hsign : (-1 : K) ^ m * ((-1 : K) ^ m * Ring.choose (n : K) (n - 1 - m) / (m ! : K)) =
          (n.choose (m + 1) : K) / (m ! : K) := by
        rw [Ring.choose_natCast, show n - 1 - m = n - (m + 1) by omega,
          Nat.choose_symm hmn, mul_div_assoc', ← mul_assoc, ← pow_add, ← two_mul,
          (even_two_mul m).neg_one_pow, one_mul]
      rw [h1n, hsign, Nat.add_sub_cancel]
      exact choose_pred_div_factorial_eq hn
    · have hmn : n < m + 1 := by omega
      rw [ite_eq_right hm, mul_zero, mul_zero, Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by
        have := (Finset.mem_Icc.mp hk).2; omega)]

private lemma sum_range_choose_right (N j : ℕ) :
    (∑ i ∈ Finset.range N, i.choose j) = N.choose (j + 1) := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

private lemma sum_range_sub_mul_choose (N j : ℕ) :
    (∑ i ∈ Finset.range N, (N - i) * i.choose j) = (N + 1).choose (j + 2) := by
  induction N with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_self_left, one_mul]
    have hsplit : (∑ i ∈ Finset.range m, (m + 1 - i) * i.choose j) =
        (∑ i ∈ Finset.range m, (m - i) * i.choose j) + ∑ i ∈ Finset.range m, i.choose j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [show m + 1 - i = (m - i) + 1 by omega, add_one_mul]
    rw [hsplit, ih, add_assoc, ← Finset.sum_range_succ, sum_range_choose_right, add_comm,
      ← Nat.choose_succ_succ]

/-- **Heim--Luca--Neuhauser coefficientwise lower bound**: for `1 ≤ n` and `1 ≤ k`,
`((n - 1).choose (k - 1)) / k! ≤ [X^k] dArcais ℝ n`. -/
theorem choose_div_factorial_le_coeff_dArcais {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((n - 1).choose (k - 1) : ℝ) / (k ! : ℝ) ≤ (dArcais ℝ n).coeff k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hkn : n < k
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < k - 1), Nat.cast_zero, zero_div]
      exact coeff_dArcais_nonneg ℝ n k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [dArcais_of_one_le ℝ hn, mul_comm (C _), mul_assoc, coeff_X_mul, coeff_C_mul,
        finsetSum_coeff]
      cases j with
      | zero =>
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
        have hle := Finset.single_le_sum
          (f := fun m ↦ (C (ArithmeticFunction.sigma 1 m : ℝ) * dArcais ℝ (n - m)).coeff 0)
          (fun m _ ↦ by
            rw [coeff_C_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (coeff_dArcais_nonneg ℝ _ _))
          (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
        have hnsig : (n : ℝ) ≤ (ArithmeticFunction.sigma 1 n : ℝ) :=
          Nat.cast_le.mpr (ArithmeticFunction.self_le_sigma_one n)
        simp only [Nat.sub_self, dArcais_zero, mul_one, coeff_C_zero] at hle
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [show ((0 + 1)! : ℝ) = 1 by norm_num, div_one]
        calc (1 : ℝ) = (1 / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']
          _ ≤ (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n,
                (C (ArithmeticFunction.sigma 1 m : ℝ) * dArcais ℝ (n - m)).coeff 0 :=
              mul_le_mul_of_nonneg_left (hnsig.trans hle) (by positivity)
      | succ i =>
        have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
        have hsum1 : (∑ m ∈ Finset.Icc 1 (n - 1),
              (C (ArithmeticFunction.sigma 1 m : ℝ) * dArcais ℝ (n - m)).coeff (i + 1)) ≤
            ∑ m ∈ Finset.Icc 1 n,
              (C (ArithmeticFunction.sigma 1 m : ℝ) * dArcais ℝ (n - m)).coeff (i + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by
            rw [coeff_C_mul]; exact mul_nonneg (Nat.cast_nonneg _) (coeff_dArcais_nonneg ℝ _ _)
        have hsum2 : (∑ m ∈ Finset.Icc 1 (n - 1),
              (m : ℝ) * (((n - m - 1).choose i : ℝ) / ((i + 1)! : ℝ))) ≤
            ∑ m ∈ Finset.Icc 1 (n - 1),
              (C (ArithmeticFunction.sigma 1 m : ℝ) * dArcais ℝ (n - m)).coeff (i + 1) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_bds := Finset.mem_Icc.mp hm
          rw [coeff_C_mul]
          exact mul_le_mul (Nat.cast_le.mpr (ArithmeticFunction.self_le_sigma_one m))
            (by simpa using ih (n - m) (by omega) (by omega) (Nat.succ_pos i))
            (by positivity) (Nat.cast_nonneg _)
        have hbij : (∑ m ∈ Finset.Icc 1 (n - 1),
              (m : ℝ) * (((n - m - 1).choose i : ℝ) / ((i + 1)! : ℝ))) =
            ((n.choose (i + 2) : ℝ) / ((i + 1)! : ℝ)) := by
          have hnat : (∑ m ∈ Finset.Icc 1 (n - 1), m * (n - m - 1).choose i) =
              n.choose (i + 2) := by
            calc (∑ m ∈ Finset.Icc 1 (n - 1), m * (n - m - 1).choose i)
                = ∑ r ∈ Finset.range (n - 1), (n - 1 - r) * r.choose i := by
                    refine Finset.sum_bij (fun m _ ↦ n - 1 - m) ?_ ?_ ?_ ?_
                    · intro m hm
                      have := Finset.mem_Icc.mp hm
                      exact Finset.mem_range.mpr (by omega)
                    · intro m₁ hm₁ m₂ hm₂ hEq
                      have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega
                    · intro r hr; have := Finset.mem_range.mp hr
                      exact ⟨n - 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                    · intro m hm; have := Finset.mem_Icc.mp hm
                      congr 1
                      · omega
                      · congr 1; omega
              _ = n.choose (i + 2) := by
                    simpa [Nat.sub_add_cancel hn] using sum_range_sub_mul_choose (n - 1) i
          rw [← hnat, Nat.cast_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.cast_mul, mul_div_assoc]
        rw [Nat.add_sub_cancel]
        rw [← choose_pred_div_factorial_eq (K := ℝ) hn, ← hbij]
        exact mul_le_mul_of_nonneg_left (hsum2.trans hsum1) (by positivity)

/-- Pointwise evaluation form of `mul_X_comp_neg_genLaguerre_one` over `ℝ` for `1 ≤ n`. -/
theorem eval_neg_genLaguerre_one_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (x / (n : ℝ)) * (genLaguerre ℝ 1 (n - 1)).eval (-x) =
      ∑ k ∈ Finset.Icc 1 n, ((n - 1).choose (k - 1) : ℝ) / (k ! : ℝ) * x ^ k := by
  have hev := congrArg (eval x) (mul_X_comp_neg_genLaguerre_one ℝ hn)
  simp only [eval_mul, eval_C, eval_X, eval_comp, eval_neg, eval_finsetSum, eval_pow,
    one_div] at hev
  rw [← hev]
  ring

/-- Truncated binomial-sum lower bound for `(dArcais ℝ n).eval x` for `1 ≤ n`, any `m : ℕ`,
and `0 ≤ x`. -/
theorem sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.Icc 1 m, ((n - 1).choose (k - 1) : ℝ) / (k ! : ℝ) * x ^ k ≤
      (dArcais ℝ n).eval x := by
  have hfull : ∑ k ∈ Finset.Icc 1 n, ((n - 1).choose (k - 1) : ℝ) / (k ! : ℝ) * x ^ k ≤
      (dArcais ℝ n).eval x := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_dArcais ℝ n).le),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), coeff_dArcais_zero, ite_eq_right (by omega),
      zero_mul, zero_add, show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by rfl]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (choose_div_factorial_le_coeff_dArcais hn (Finset.mem_Icc.mp hk).1) (pow_nonneg hx k)
  by_cases hmn : m ≤ n
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) ?_).trans hfull
    exact fun k _ _ ↦ mul_nonneg (by positivity) (pow_nonneg hx k)
  · have hEq : (∑ k ∈ Finset.Icc 1 m, ((n - 1).choose (k - 1) : ℝ) / (k ! : ℝ) * x ^ k) =
        ∑ k ∈ Finset.Icc 1 n, ((n - 1).choose (k - 1) : ℝ) / (k ! : ℝ) * x ^ k := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot ↦ ?_).symm
      have hk_gt : n < k := by
        rw [Finset.mem_Icc] at hk hnot
        omega
      rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < k - 1), Nat.cast_zero, zero_div, zero_mul]
    exact hEq.le.trans hfull

/-- Associated Laguerre lower bound `(x / n) * L_{n - 1}^{(1)}(-x) ≤ (dArcais ℝ n).eval x` for
`1 ≤ n` and `0 ≤ x`. -/
theorem mul_eval_neg_genLaguerre_one_le_eval_dArcais {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x / (n : ℝ)) * (genLaguerre ℝ 1 (n - 1)).eval (-x) ≤ (dArcais ℝ n).eval x := by
  rw [eval_neg_genLaguerre_one_eq_sum_Icc hn x]
  exact sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais hn n hx

/-- Truncated binomial-sum lower bound for ordinary partition numbers `p(n)` (`1 ≤ n`, `m : ℕ`). -/
theorem sum_Icc_choose_div_factorial_le_card_partition {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, ((n - 1).choose (k - 1) : ℝ) / (k ! : ℝ) ≤
      (Fintype.card n.Partition : ℝ) := by
  simpa only [one_pow, mul_one, eval_one_dArcais] using
    sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais hn m zero_le_one

/-! ### Section 5: Bessenrodt--Ono and Turán Polynomials and Heim--Neuhauser Conjecture -/

/-- The **Bessenrodt--Ono difference polynomial** `B_{a, b}(X) = P_a(X) P_b(X) - P_{a + b}(X)`
for D'Arcais polynomials over a field `K` of characteristic zero. -/
noncomputable def dArcaisBessenrodtOno (K : Type*) [Field K] [CharZero K] (a b : ℕ) : K[X] :=
  dArcais K a * dArcais K b - dArcais K (a + b)

/-- Definitional unfolding of `Polynomial.dArcaisBessenrodtOno`. -/
theorem dArcaisBessenrodtOno_def (K : Type*) [Field K] [CharZero K] (a b : ℕ) :
    dArcaisBessenrodtOno K a b = dArcais K a * dArcais K b - dArcais K (a + b) := by rfl

/-- Evaluation formula for `dArcaisBessenrodtOno`:
`(dArcaisBessenrodtOno K a b).eval x = P_a(x) * P_b(x) - P_{a + b}(x)`. -/
@[simp, grind =]
theorem eval_dArcaisBessenrodtOno (K : Type*) [Field K] [CharZero K] (a b : ℕ) (x : K) :
    (dArcaisBessenrodtOno K a b).eval x =
      (dArcais K a).eval x * (dArcais K b).eval x - (dArcais K (a + b)).eval x := by
  simp [dArcaisBessenrodtOno_def]

/-- Symmetry `B_{a, b}(X) = B_{b, a}(X)` of `dArcaisBessenrodtOno`. -/
theorem dArcaisBessenrodtOno_comm (K : Type*) [Field K] [CharZero K] (a b : ℕ) :
    dArcaisBessenrodtOno K a b = dArcaisBessenrodtOno K b a := by
  rw [dArcaisBessenrodtOno_def, dArcaisBessenrodtOno_def, mul_comm, add_comm]

/-- At `a = 0`, `dArcaisBessenrodtOno K 0 b = 0`. -/
@[simp]
theorem dArcaisBessenrodtOno_zero_left (K : Type*) [Field K] [CharZero K] (b : ℕ) :
    dArcaisBessenrodtOno K 0 b = 0 := by
  simp [dArcaisBessenrodtOno_def]

/-- At `b = 0`, `dArcaisBessenrodtOno K a 0 = 0`. -/
@[simp]
theorem dArcaisBessenrodtOno_zero_right (K : Type*) [Field K] [CharZero K] (a : ℕ) :
    dArcaisBessenrodtOno K a 0 = 0 := by
  simp [dArcaisBessenrodtOno_def]

/-- Functoriality of `dArcaisBessenrodtOno` under ring homomorphisms of characteristic-zero
fields. -/
@[simp]
theorem map_dArcaisBessenrodtOno {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (a b : ℕ) :
    (dArcaisBessenrodtOno K a b).map f = dArcaisBessenrodtOno L a b := by
  simp [dArcaisBessenrodtOno_def]

private lemma factorial_mul_lt_add_factorial {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ! * b ! < (a + b)! := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hch : 2 ≤ (a' + 1 + (b' + 1)).choose (a' + 1) := by
    rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega, Nat.choose_succ_succ]
    have h1 : 1 ≤ (a' + b' + 1).choose a' := Nat.choose_pos (by omega)
    have h2 : 1 ≤ (a' + b' + 1).choose (a' + 1) := Nat.choose_pos (by omega)
    exact Nat.add_le_add h1 h2
  have hpos : 0 < (a' + 1)! * (b' + 1)! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hbin := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a' + 1) (b' + 1))
  rw [Nat.add_sub_cancel_left] at hbin
  calc (a' + 1)! * (b' + 1)! < 2 * ((a' + 1)! * (b' + 1)!) := by omega
    _ ≤ (a' + 1 + (b' + 1)).choose (a' + 1) * ((a' + 1)! * (b' + 1)!) :=
        Nat.mul_le_mul_right _ hch
    _ = (a' + 1 + (b' + 1))! := by rw [← mul_assoc, hbin]

private lemma coeff_dArcais_mul_top (K : Type*) [Field K] [CharZero K] (m r : ℕ) :
    (dArcais K m * dArcais K r).coeff (m + r) = 1 / (m ! * r ! : K) := by
  have h := coeff_mul_degree_add_degree (dArcais K m) (dArcais K r)
  rw [natDegree_dArcais, natDegree_dArcais, leadingCoeff_dArcais, leadingCoeff_dArcais,
    one_div_mul_one_div] at h
  exact h

private lemma coeff_dArcaisBessenrodtOno_top (K : Type*) [Field K] [CharZero K] (a b : ℕ) :
    (dArcaisBessenrodtOno K a b).coeff (a + b) = 1 / (a ! * b ! : K) - 1 / ((a + b)! : K) := by
  rw [dArcaisBessenrodtOno_def, coeff_sub, coeff_dArcais_mul_top, coeff_dArcais_self]

/-- For `1 ≤ a` and `1 ≤ b`, `dArcaisBessenrodtOno K a b` has exact natural degree `a + b`. -/
theorem natDegree_dArcaisBessenrodtOno (K : Type*) [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) : (dArcaisBessenrodtOno K a b).natDegree = a + b := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [dArcaisBessenrodtOno_def]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_dArcais K (a + b)).le)
    exact natDegree_mul_le.trans (by rw [natDegree_dArcais, natDegree_dArcais])
  · rw [coeff_dArcaisBessenrodtOno_top, sub_ne_zero]
    have hlt := factorial_mul_lt_add_factorial ha hb
    have hne : (a ! * b ! : K) ≠ ((a + b)! : K) := by exact_mod_cast hlt.ne
    have h1 : (a ! * b ! : K) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr a.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr b.factorial_ne_zero)
    have h2 : ((a + b)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).factorial_ne_zero
    intro hEq
    have hcross : (1 : K) * ((a + b)! : K) = 1 * (a ! * b ! : K) := (div_eq_div_iff h1 h2).mp hEq
    exact hne (by simpa using hcross.symm)

/-- For `1 ≤ a` and `1 ≤ b`, the leading coefficient of `dArcaisBessenrodtOno K a b` is
`1 / (a! * b!) - 1 / (a + b)!`. -/
theorem leadingCoeff_dArcaisBessenrodtOno (K : Type*) [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (dArcaisBessenrodtOno K a b).leadingCoeff = 1 / (a ! * b ! : K) - 1 / ((a + b)! : K) := by
  rw [leadingCoeff, natDegree_dArcaisBessenrodtOno K ha hb, coeff_dArcaisBessenrodtOno_top]

/-- Over `ℝ`, for `1 ≤ a` and `1 ≤ b`, `dArcaisBessenrodtOno ℝ a b` has strictly positive leading
coefficient. -/
theorem leadingCoeff_dArcaisBessenrodtOno_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < (dArcaisBessenrodtOno ℝ a b).leadingCoeff := by
  rw [leadingCoeff_dArcaisBessenrodtOno ℝ ha hb, sub_pos]
  have hlt : (a ! * b ! : ℝ) < ((a + b)! : ℝ) := by
    exact_mod_cast factorial_mul_lt_add_factorial ha hb
  exact one_div_lt_one_div_of_lt (mul_pos (Nat.cast_pos.mpr a.factorial_pos)
    (Nat.cast_pos.mpr b.factorial_pos)) hlt

/-- The **Turán--Bessenrodt--Ono difference polynomial**
`Δ_{a, b}(X) = P_{a - 1}(X) P_{b + 1}(X) - P_a(X) P_b(X)` over a field `K` of characteristic
zero. -/
noncomputable def dArcaisTuranDelta (K : Type*) [Field K] [CharZero K] (a b : ℕ) : K[X] :=
  dArcais K (a - 1) * dArcais K (b + 1) - dArcais K a * dArcais K b

/-- Definitional unfolding of `Polynomial.dArcaisTuranDelta`. -/
theorem dArcaisTuranDelta_def (K : Type*) [Field K] [CharZero K] (a b : ℕ) :
    dArcaisTuranDelta K a b =
      dArcais K (a - 1) * dArcais K (b + 1) - dArcais K a * dArcais K b := by rfl

/-- Evaluation formula for `dArcaisTuranDelta`:
`(dArcaisTuranDelta K a b).eval x = P_{a - 1}(x) * P_{b + 1}(x) - P_a(x) * P_b(x)`. -/
@[simp, grind =]
theorem eval_dArcaisTuranDelta (K : Type*) [Field K] [CharZero K] (a b : ℕ) (x : K) :
    (dArcaisTuranDelta K a b).eval x =
      (dArcais K (a - 1)).eval x * (dArcais K (b + 1)).eval x -
        (dArcais K a).eval x * (dArcais K b).eval x := by
  simp [dArcaisTuranDelta_def]

/-- Functoriality of `dArcaisTuranDelta` under ring homomorphisms of characteristic-zero fields. -/
@[simp]
theorem map_dArcaisTuranDelta {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (a b : ℕ) :
    (dArcaisTuranDelta K a b).map f = dArcaisTuranDelta L a b := by
  simp [dArcaisTuranDelta_def]

/-- Along the diagonal `a = b + 1`, `dArcaisTuranDelta K (b + 1) b` vanishes identically. -/
@[simp]
theorem dArcaisTuranDelta_succ_self (K : Type*) [Field K] [CharZero K] (b : ℕ) :
    dArcaisTuranDelta K (b + 1) b = 0 := by
  rw [dArcaisTuranDelta_def, Nat.add_sub_cancel, mul_comm, sub_self]

private lemma pred_factorial_mul_succ_lt {a b : ℕ} (hab : b + 1 < a) :
    (a - 1)! * (b + 1)! < a ! * b ! := by
  have ha1 : 1 ≤ a := by omega
  have hpos : 0 < (a - 1)! * b ! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  calc (a - 1)! * (b + 1)! = (b + 1) * ((a - 1)! * b !) := by
          rw [Nat.factorial_succ]; ring
    _ < a * ((a - 1)! * b !) := Nat.mul_lt_mul_of_pos_right hab hpos
    _ = a ! * b ! := by rw [← mul_assoc, Nat.mul_factorial_pred (by omega : a ≠ 0)]

private lemma coeff_dArcaisTuranDelta_top (K : Type*) [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) :
    (dArcaisTuranDelta K a b).coeff (a + b) =
      1 / ((a - 1)! * (b + 1)! : K) - 1 / (a ! * b ! : K) := by
  rw [dArcaisTuranDelta_def, coeff_sub]
  have hleft := coeff_dArcais_mul_top K (a - 1) (b + 1)
  rw [show a - 1 + (b + 1) = a + b by omega] at hleft
  rw [hleft, coeff_dArcais_mul_top]

/-- For `b + 1 < a`, `dArcaisTuranDelta K a b` has exact natural degree `a + b`. -/
theorem natDegree_dArcaisTuranDelta (K : Type*) [Field K] [CharZero K] {a b : ℕ}
    (hab : b + 1 < a) : (dArcaisTuranDelta K a b).natDegree = a + b := by
  have ha : 1 ≤ a := by omega
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [dArcaisTuranDelta_def]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_dArcais, natDegree_dArcais]; omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_dArcais, natDegree_dArcais])
  · rw [coeff_dArcaisTuranDelta_top K ha, sub_ne_zero]
    have hlt := pred_factorial_mul_succ_lt hab
    have hne : ((a - 1)! * (b + 1)! : K) ≠ (a ! * b ! : K) := by exact_mod_cast hlt.ne
    have h1 : ((a - 1)! * (b + 1)! : K) ≠ 0 := mul_ne_zero
      (Nat.cast_ne_zero.mpr (a - 1).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (b + 1).factorial_ne_zero)
    have h2 : (a ! * b ! : K) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr a.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr b.factorial_ne_zero)
    intro hEq
    have hcross : (1 : K) * (a ! * b ! : K) = 1 * ((a - 1)! * (b + 1)! : K) :=
      (div_eq_div_iff h1 h2).mp hEq
    exact hne (by simpa using hcross.symm)

/-- For `b + 1 < a`, the leading coefficient of `dArcaisTuranDelta K a b` is
`1 / ((a - 1)! * (b + 1)!) - 1 / (a! * b!)`. -/
theorem leadingCoeff_dArcaisTuranDelta (K : Type*) [Field K] [CharZero K] {a b : ℕ}
    (hab : b + 1 < a) :
    (dArcaisTuranDelta K a b).leadingCoeff =
      1 / ((a - 1)! * (b + 1)! : K) - 1 / (a ! * b ! : K) := by
  rw [leadingCoeff, natDegree_dArcaisTuranDelta K hab, coeff_dArcaisTuranDelta_top K (by omega)]

/-- Over `ℝ`, for `b + 1 < a`, `dArcaisTuranDelta ℝ a b` has strictly positive leading
coefficient. -/
theorem leadingCoeff_dArcaisTuranDelta_pos {a b : ℕ} (hab : b + 1 < a) :
    0 < (dArcaisTuranDelta ℝ a b).leadingCoeff := by
  rw [leadingCoeff_dArcaisTuranDelta ℝ hab, sub_pos]
  have hlt : ((a - 1)! * (b + 1)! : ℝ) < (a ! * b ! : ℝ) := by
    exact_mod_cast pred_factorial_mul_succ_lt hab
  exact one_div_lt_one_div_of_lt (mul_pos (Nat.cast_pos.mpr (a - 1).factorial_pos)
    (Nat.cast_pos.mpr (b + 1).factorial_pos)) hlt

/-- The **Heim--Neuhauser Turán--Bessenrodt--Ono conjecture** for D'Arcais polynomials
(B. Heim and M. Neuhauser, *Polynomization of the Chern--Fu--Tang conjecture*, Res. Number Theory
7 (2021), no. 2, Paper No. 26): for all integers `1 ≤ b < a` with `(a, b) ≠ (6, 4)` and every real
`x ≥ 2`, `(dArcaisTuranDelta ℝ a b).eval x ≥ 0`. -/
def HeimNeuhauserConjecture : Prop :=
  ∀ a b : ℕ, 1 ≤ b → b < a → (a, b) ≠ (6, 4) → ∀ x : ℝ, 2 ≤ x →
    0 ≤ (dArcaisTuranDelta ℝ a b).eval x

/-- Definitional unfolding of `Polynomial.HeimNeuhauserConjecture`. -/
theorem heimNeuhauserConjecture_def :
    HeimNeuhauserConjecture =
      (∀ a b : ℕ, 1 ≤ b → b < a → (a, b) ≠ (6, 4) → ∀ x : ℝ, 2 ≤ x →
        0 ≤ (dArcaisTuranDelta ℝ a b).eval x) := by rfl

@[simp, grind =]
theorem heimNeuhauserConjecture_iff :
    HeimNeuhauserConjecture ↔
      ∀ a b : ℕ, 1 ≤ b → b < a → (a, b) ≠ (6, 4) → ∀ x : ℝ, 2 ≤ x →
        0 ≤ (dArcaisTuranDelta ℝ a b).eval x := by rfl

/-- Conditional consequence of `HeimNeuhauserConjecture`: for every integer color count `k ≥ 2`
and every pair `1 ≤ b < a` with `(a, b) ≠ (6, 4)`, the `k`-colored partition numbers satisfy
`p_k(a) * p_k(b) ≤ p_k(a - 1) * p_k(b + 1)`. -/
theorem HeimNeuhauserConjecture.weightedPartitionCount_mul_le (h : HeimNeuhauserConjecture)
    {a b k : ℕ} (hb : 1 ≤ b) (hba : b < a) (hne : (a, b) ≠ (6, 4)) (hk : 2 ≤ k) :
    Combinatorics.weightedPartitionCount (fun _ ↦ k) a *
        Combinatorics.weightedPartitionCount (fun _ ↦ k) b ≤
      Combinatorics.weightedPartitionCount (fun _ ↦ k) (a - 1) *
        Combinatorics.weightedPartitionCount (fun _ ↦ k) (b + 1) := by
  have hreal := h a b hb hba hne (k : ℝ) (by exact_mod_cast hk)
  rw [eval_dArcaisTuranDelta, eval_natCast_dArcais, eval_natCast_dArcais, eval_natCast_dArcais,
    eval_natCast_dArcais, sub_nonneg] at hreal
  exact_mod_cast hreal

/-- Sharpness of `1 ≤ b` in `HeimNeuhauserConjecture`: at `(a, b) = (2, 0)` and `x = 2`,
`(dArcaisTuranDelta ℝ 2 0).eval 2 = -1`. -/
theorem dArcaisTuranDelta_two_zero_eval_two : (dArcaisTuranDelta ℝ 2 0).eval 2 = -1 := by
  have hp0 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 0 = 1 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp1 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 1 = 2 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp2 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 2 = 5 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, eval_dArcaisTuranDelta]
  simp only [Nat.reduceSub, Nat.reduceAdd, eval_natCast_dArcais, hp0, hp1, hp2]
  norm_num

/-- Sharpness of `(a, b) ≠ (6, 4)` in `HeimNeuhauserConjecture`: at `(a, b) = (6, 4)` and `x = 2`,
`(dArcaisTuranDelta ℝ 6 4).eval 2 = -4`. -/
theorem dArcaisTuranDelta_six_four_eval_two : (dArcaisTuranDelta ℝ 6 4).eval 2 = -4 := by
  have hp4 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 4 = 20 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp5 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 5 = 36 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp6 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 6 = 65 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, eval_dArcaisTuranDelta]
  simp only [Nat.reduceSub, Nat.reduceAdd, eval_natCast_dArcais, hp4, hp5, hp6]
  norm_num

/-- Concrete strictly positive witness in the Heim--Neuhauser domain: at `(a, b) = (5, 3)` and
`x = 2`, `(dArcaisTuranDelta ℝ 5 3).eval 2 = 40`. -/
theorem dArcaisTuranDelta_five_three_eval_two : (dArcaisTuranDelta ℝ 5 3).eval 2 = 40 := by
  have hp3 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 3 = 10 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp4 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 4 = 20 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp5 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 5 = 36 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, eval_dArcaisTuranDelta]
  simp only [Nat.reduceSub, Nat.reduceAdd, eval_natCast_dArcais, hp3, hp4, hp5]
  norm_num

/-- Non-vacuity and sharpness witness bundling exact evaluations of `dArcais`, positive
Bessenrodt--Ono and `(5, 3)` Turán differences in the admissible regime, and the two negative
boundary/exception evaluations `(2, 0)` and `(6, 4)` at `x = 2`. -/
theorem exists_dArcais_witness :
    (dArcais ℝ 3).eval 2 = 10 ∧
      (dArcaisBessenrodtOno ℝ 2 3).eval 2 = 14 ∧
      (dArcaisTuranDelta ℝ 5 3).eval 2 = 40 ∧
      (dArcaisTuranDelta ℝ 2 0).eval 2 = -1 ∧
      (dArcaisTuranDelta ℝ 6 4).eval 2 = -4 := by
  have hp2 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 2 = 5 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp3 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 3 = 10 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  have hp5 : Combinatorics.weightedPartitionCount (fun _ ↦ 2) 5 = 36 := by
    rw [← Combinatorics.weightedPartitionCompute_eq]; decide
  refine ⟨?_, ?_, dArcaisTuranDelta_five_three_eval_two, dArcaisTuranDelta_two_zero_eval_two,
    dArcaisTuranDelta_six_four_eval_two⟩
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, eval_natCast_dArcais, hp3]
    norm_num
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, eval_dArcaisBessenrodtOno,
      eval_natCast_dArcais, eval_natCast_dArcais, eval_natCast_dArcais, hp2, hp3, hp5]
    norm_num

end Polynomial
