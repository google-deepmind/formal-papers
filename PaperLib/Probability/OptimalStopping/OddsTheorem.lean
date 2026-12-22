module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.Stopping

/-!
# Bruss's Odds Theorem of Optimal Stopping

This module develops Bruss's odds theorem for finite-horizon optimal stopping on independent
indicator random variables `I : Fin n → Ω → ℝ` taking values in `{0, 1}`.

Given success probabilities `p j = ∫ ω, I j ω ∂P < 1` and odds `brussOdds p j = p j / (1 - p j)`,
the odds algorithm stops at the first index `j.1 + 1 ≥ s` where `I j ω = 1`, where the optimal
threshold `s = brussThreshold (brussOdds p)` is the largest `l ∈ {1, ..., n}` with
`1 ≤ oddsTailSum (brussOdds p) l` (or `1` if `oddsTailSum (brussOdds p) 1 < 1`). By backward
dynamic programming on `ProbabilityTheory.brussFiltration`, this threshold rule achieves win
probability `ProbabilityTheory.brussValue p s` and maximizes the probability of stopping on the last
`1` across all admissible rules and stopping times.

## Main declarations

* `ProbabilityTheory.brussOdds`, `ProbabilityTheory.oddsTailSum`, `ProbabilityTheory.tailComplProd`,
  `ProbabilityTheory.brussThreshold`, `ProbabilityTheory.brussValue`: deterministic odds, tail sums,
  complement products, optimal starting threshold, and value formulas
  (`brussOdds_def`, `brussOdds_apply`, `brussOdds_nonneg`, `one_add_brussOdds`,
  `inv_one_add_brussOdds`, `prob_eq_brussOdds_div_one_add`, `brussOdds_div_one_add_eq`,
  `oddsTailSum_def`, `oddsTailSum_one`, `oddsTailSum_eq_zero_of_lt`, `oddsTailSum_nonneg`,
  `oddsTailSum_anti`, `oddsTailSum_eq_add_succ`, `tailComplProd_def`, `tailComplProd_one`,
  `tailComplProd_eq_one_of_lt`, `tailComplProd_nonneg`, `tailComplProd_pos`, `tailComplProd_mono`,
  `tailComplProd_eq_mul_succ`, `tailComplProd_one_sub_mul_prod_one_add`, `brussThreshold_def`,
  `one_le_brussThreshold`, `brussThreshold_le`, `brussThreshold_eq_one_of_lt`,
  `one_le_oddsTailSum_brussThreshold`, `one_le_oddsTailSum_of_two_le_brussThreshold`,
  `oddsTailSum_succ_brussThreshold_lt_one`, `brussThreshold_eq_iff`, `brussValue_def`,
  `brussValue_eq_div_prod_one_add`, `brussValue_eq_exp_neg_sum_log`, `brussValue_eq_zero_of_lt`,
  `brussValue_nonneg`, `brussValue_rec`, `tailComplProd_sub_brussValue`,
  `tailComplProd_succ_sub_brussValue`, `brussValue_le_brussValue_brussThreshold`).
* `ProbabilityTheory.brussFiltration`, `ProbabilityTheory.IsBrussIndicator`,
  `ProbabilityTheory.brussThresholdStoppingTime`, `ProbabilityTheory.brussStoppingTime`,
  `ProbabilityTheory.IsBrussAdmissible`, `ProbabilityTheory.brussWinEvent`: indicator filtration,
  threshold stopping times, admissible stopping rules, and last-success winning events
  (`brussFiltration_apply`, `brussFiltration_zero`, `indep_comap_brussFiltration`,
  `isBrussIndicator_def`, `isBrussIndicator_iff`, `isBrussIndicator_setIndicator`,
  `brussThresholdStoppingTime_def`, `one_le_brussThresholdStoppingTime`,
  `isStoppingTime_brussThresholdStoppingTime`, `brussStoppingTime_def`,
  `one_le_brussStoppingTime`, `brussStoppingTime_le`, `isStoppingTime_brussStoppingTime`,
  `isBrussAdmissible_def`, `isBrussAdmissible_iff`, `IsBrussAdmissible.of_isStoppingTime`,
  `brussWinEvent_def`, `measurableSet_brussWinEvent`, `brussWinEvent_brussStoppingTime_eq`).
* `ProbabilityTheory.integral_brussIndicator_eq_measureReal`,
  `ProbabilityTheory.measureReal_brussWinEvent_brussStoppingTime`,
  `ProbabilityTheory.measureReal_brussWinEvent_brussStoppingTime_brussThreshold`,
  `ProbabilityTheory.measureReal_brussWinEvent_le_brussValue`,
  `ProbabilityTheory.isGreatest_brussWinProb`,
  `ProbabilityTheory.isGreatest_brussWinProb_isBrussAdmissible`,
  `ProbabilityTheory.isGreatest_brussWinProb_bounded`,
  `ProbabilityTheory.bruss_odds_theorem`,
  `ProbabilityTheory.iIndepSet.bruss_odds_theorem`: Bruss's odds theorem for independent indicator
  variables and independent event sequences.
* `ProbabilityTheory.brussBernoulliMeasure`, `ProbabilityTheory.brussBernoulliInd`: canonical
  Bernoulli product realization on `Fin n → Bool`, non-vacuity witnesses on `Fin 3 → Bool`, and
  boundary sharpness witness when `p j = 1`.

## References

* A. M. Kabaeva, A. V. Logachov, A. A. Yambartsev, *Bounds for the Success Probability in the
  Odds Theorem*, arXiv:2511.21370 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Deterministic odds, tail sums, complement products, threshold, and value -/

section DeterministicOdds

/-- Odds `p j / (1 - p j)` of success at coordinate `j : Fin n`. -/
noncomputable def brussOdds {n : ℕ} (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  p j / (1 - p j)

/-- Definitional unfolding of `ProbabilityTheory.brussOdds`. -/
theorem brussOdds_def {n : ℕ} (p : Fin n → ℝ) :
    brussOdds p = fun j ↦ p j / (1 - p j) := rfl

@[simp, grind =]
theorem brussOdds_apply {n : ℕ} (p : Fin n → ℝ) (j : Fin n) :
    brussOdds p j = p j / (1 - p j) := rfl

theorem brussOdds_nonneg {n : ℕ} {p : Fin n → ℝ} {j : Fin n}
    (hp0 : 0 ≤ p j) (hp1 : p j ≤ 1) : 0 ≤ brussOdds p j :=
  div_nonneg hp0 (sub_nonneg.mpr hp1)

theorem one_add_brussOdds {n : ℕ} {p : Fin n → ℝ} {j : Fin n} (hp : p j ≠ 1) :
    1 + brussOdds p j = (1 - p j)⁻¹ := by
  have hne : 1 - p j ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [brussOdds_apply]
  field_simp [hne]
  ring

theorem inv_one_add_brussOdds {n : ℕ} {p : Fin n → ℝ} {j : Fin n} (hp : p j ≠ 1) :
    (1 + brussOdds p j)⁻¹ = 1 - p j := by
  rw [one_add_brussOdds hp, inv_inv]

theorem prob_eq_brussOdds_div_one_add {n : ℕ} {p : Fin n → ℝ} {j : Fin n} (hp : p j ≠ 1) :
    p j = brussOdds p j / (1 + brussOdds p j) := by
  rw [one_add_brussOdds hp, div_inv_eq_mul, brussOdds_apply,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hp.symm)]

theorem brussOdds_div_one_add_eq {n : ℕ} {p : Fin n → ℝ} {j : Fin n} (hp : p j ≠ 1) :
    brussOdds p j / (1 + brussOdds p j) = p j :=
  (prob_eq_brussOdds_div_one_add hp).symm

/-- Tail sum `∑_{j : l ≤ j + 1} r j` from 1-based index `l`. -/
noncomputable def oddsTailSum {n : ℕ} (r : Fin n → ℝ) (l : ℕ) : ℝ :=
  ∑ j : Fin n, if l ≤ j.val + 1 then r j else 0

/-- Definitional unfolding of `ProbabilityTheory.oddsTailSum`. -/
theorem oddsTailSum_def {n : ℕ} (r : Fin n → ℝ) (l : ℕ) :
    oddsTailSum r l = ∑ j : Fin n, if l ≤ j.val + 1 then r j else 0 := rfl

theorem oddsTailSum_one {n : ℕ} (r : Fin n → ℝ) :
    oddsTailSum r 1 = ∑ j : Fin n, r j := by
  simp [oddsTailSum_def]

theorem oddsTailSum_eq_zero_of_lt {n : ℕ} (r : Fin n → ℝ) {l : ℕ} (hl : n < l) :
    oddsTailSum r l = 0 := by
  rw [oddsTailSum_def]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ l ≤ j.val + 1 by omega]

theorem oddsTailSum_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) (l : ℕ) :
    0 ≤ oddsTailSum r l :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hr j; exact le_rfl]

theorem oddsTailSum_anti {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) :
    Antitone (oddsTailSum r) := by
  intro a b hab
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hb : b ≤ j.val + 1
  · simp [hab.trans hb, hb]
  · by_cases ha : a ≤ j.val + 1 <;> simp [ha, hb, hr j]

theorem oddsTailSum_eq_add_succ {n : ℕ} (r : Fin n → ℝ) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    oddsTailSum r l = r ⟨l - 1, by omega⟩ + oddsTailSum r (l + 1) := by
  let i : Fin n := ⟨l - 1, by omega⟩
  rw [oddsTailSum_def, oddsTailSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ if l + 1 ≤ j.val + 1 then r j else 0)
      (Finset.mem_univ i)]
  simp only [show l ≤ i.val + 1 by simp [i]; omega, show ¬ l + 1 ≤ i.val + 1 by simp [i]; omega,
    ↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hval : j.val ≠ l - 1 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext (by simp [i, h]))
  by_cases h1 : l + 1 ≤ j.val + 1
  · simp [h1, show l ≤ j.val + 1 by omega]
  · simp [h1, show ¬ l ≤ j.val + 1 by omega]

/-- Tail product `∏_{j : l ≤ j + 1} q j` from 1-based index `l`. -/
noncomputable def tailComplProd {n : ℕ} (q : Fin n → ℝ) (l : ℕ) : ℝ :=
  ∏ j : Fin n, if l ≤ j.val + 1 then q j else 1

/-- Definitional unfolding of `ProbabilityTheory.tailComplProd`. -/
theorem tailComplProd_def {n : ℕ} (q : Fin n → ℝ) (l : ℕ) :
    tailComplProd q l = ∏ j : Fin n, if l ≤ j.val + 1 then q j else 1 := rfl

theorem tailComplProd_one {n : ℕ} (q : Fin n → ℝ) :
    tailComplProd q 1 = ∏ j : Fin n, q j := by
  simp [tailComplProd_def]

theorem tailComplProd_eq_one_of_lt {n : ℕ} (q : Fin n → ℝ) {l : ℕ} (hl : n < l) :
    tailComplProd q l = 1 := by
  rw [tailComplProd_def]
  exact Finset.prod_eq_one fun j _ ↦ by simp [show ¬ l ≤ j.val + 1 by omega]

theorem tailComplProd_nonneg {n : ℕ} {q : Fin n → ℝ} (hq : ∀ j, 0 ≤ q j) (l : ℕ) :
    0 ≤ tailComplProd q l :=
  Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact hq j; exact zero_le_one]

theorem tailComplProd_pos {n : ℕ} {q : Fin n → ℝ} (hq : ∀ j, 0 < q j) (l : ℕ) :
    0 < tailComplProd q l :=
  Finset.prod_pos fun j _ ↦ by split_ifs <;> [exact hq j; exact zero_lt_one]

theorem tailComplProd_mono {n : ℕ} {q : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) :
    Monotone (tailComplProd q) := by
  intro a b hab
  refine Finset.prod_le_prod₀ (fun j _ ↦ by split_ifs <;> [exact hq0 j; exact zero_le_one])
    fun j _ ↦ ?_
  by_cases hb : b ≤ j.val + 1
  · simp [hab.trans hb, hb]
  · by_cases ha : a ≤ j.val + 1 <;> simp [ha, hb, hq1 j]

theorem tailComplProd_eq_mul_succ {n : ℕ} (q : Fin n → ℝ) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    tailComplProd q l = q ⟨l - 1, by omega⟩ * tailComplProd q (l + 1) := by
  let i : Fin n := ⟨l - 1, by omega⟩
  rw [tailComplProd_def, tailComplProd_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ if l + 1 ≤ j.val + 1 then q j else 1)
      (Finset.mem_univ i)]
  simp only [show l ≤ i.val + 1 by simp [i]; omega, show ¬ l + 1 ≤ i.val + 1 by simp [i]; omega,
    ↓reduceIte, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hval : j.val ≠ l - 1 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext (by simp [i, h]))
  by_cases h1 : l + 1 ≤ j.val + 1
  · simp [h1, show l ≤ j.val + 1 by omega]
  · simp [h1, show ¬ l ≤ j.val + 1 by omega]

theorem tailComplProd_one_sub_mul_prod_one_add {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, p j ≠ 1)
    (l : ℕ) :
    tailComplProd (fun j ↦ 1 - p j) l *
      (∏ j : Fin n, if l ≤ j.val + 1 then 1 + brussOdds p j else 1) = 1 := by
  rw [tailComplProd_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs
  · rw [one_add_brussOdds (hp j), mul_inv_cancel₀ (sub_ne_zero.mpr (hp j).symm)]
  · rw [mul_one]

/-- Optimal starting threshold for Bruss's odds algorithm: the largest `l ∈ [1, n]` with
`1 ≤ oddsTailSum r l`, or `1` if `oddsTailSum r l < 1` on `[1, n]`. -/
noncomputable def brussThreshold {n : ℕ} (r : Fin n → ℝ) : ℕ := by
  classical
  exact max 1 (((Finset.Icc 1 n).filter (fun l ↦ 1 ≤ oddsTailSum r l)).sup id)

/-- Definitional unfolding of `ProbabilityTheory.brussThreshold`. -/
theorem brussThreshold_def {n : ℕ} (r : Fin n → ℝ) :
    brussThreshold r = by
      classical
      exact max 1 (((Finset.Icc 1 n).filter (fun l ↦ 1 ≤ oddsTailSum r l)).sup id) := by
  simp only [brussThreshold]

theorem one_le_brussThreshold {n : ℕ} (r : Fin n → ℝ) : 1 ≤ brussThreshold r := by
  rw [brussThreshold_def]
  exact le_max_left _ _

theorem brussThreshold_le {n : ℕ} (r : Fin n → ℝ) (hn : 0 < n) : brussThreshold r ≤ n := by
  classical
  rw [brussThreshold_def]
  exact max_le hn (Finset.sup_le fun l hl ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2)

theorem brussThreshold_eq_one_of_lt {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hlt : oddsTailSum r 1 < 1) : brussThreshold r = 1 := by
  classical
  rw [brussThreshold_def]
  have hemp : (Finset.Icc 1 n).filter (fun l ↦ 1 ≤ oddsTailSum r l) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun l hl ↦
      not_le_of_gt ((oddsTailSum_anti hr (Finset.mem_Icc.mp hl).1).trans_lt hlt)
  simp [hemp]

theorem one_le_oddsTailSum_of_two_le_brussThreshold {n : ℕ} {r : Fin n → ℝ}
    (hle : 2 ≤ brussThreshold r) : 1 ≤ oddsTailSum r (brussThreshold r) := by
  classical
  let s := (Finset.Icc 1 n).filter (fun l ↦ 1 ≤ oddsTailSum r l)
  have hdef : brussThreshold r = max 1 (s.sup id) := brussThreshold_def r
  have hsup_ge : 2 ≤ s.sup id := by omega
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hsup_ge
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup s hne id
  dsimp only [id] at hk_eq
  have hk2 : 2 ≤ k := by omega
  have hthr : brussThreshold r = k := by rw [hdef, hk_eq]; omega
  rw [hthr]
  exact (Finset.mem_filter.mp hk_mem).2

theorem one_le_oddsTailSum_brussThreshold {n : ℕ} {r : Fin n → ℝ}
    (h1 : 1 ≤ oddsTailSum r 1) : 1 ≤ oddsTailSum r (brussThreshold r) := by
  rcases Nat.lt_or_ge (brussThreshold r) 2 with hlt | hge
  · have h1le := one_le_brussThreshold r
    have heq : brussThreshold r = 1 := by omega
    rwa [heq]
  · exact one_le_oddsTailSum_of_two_le_brussThreshold hge

theorem oddsTailSum_succ_brussThreshold_lt_one {n : ℕ} (r : Fin n → ℝ) :
    oddsTailSum r (brussThreshold r + 1) < 1 := by
  classical
  rcases lt_or_ge n (brussThreshold r + 1) with hgt | hle
  · rw [oddsTailSum_eq_zero_of_lt r hgt]; exact zero_lt_one
  · by_contra! hge
    have hmem : brussThreshold r + 1 ∈
        (Finset.Icc 1 n).filter (fun l ↦ 1 ≤ oddsTailSum r l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hge⟩
    have hle_self : brussThreshold r + 1 ≤ brussThreshold r := by
      rw [brussThreshold_def]
      exact (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)
    omega

/-- Characterization of `brussThreshold r = k` for `1 ≤ k ≤ n` and nonnegative `r`. -/
theorem brussThreshold_eq_iff {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    brussThreshold r = k ↔
      (k = 1 ∧ oddsTailSum r 1 < 1) ∨ (1 ≤ oddsTailSum r k ∧ oddsTailSum r (k + 1) < 1) := by
  classical
  constructor
  · intro heq; subst heq
    by_cases h1 : brussThreshold r = 1
    · rcases lt_or_ge (oddsTailSum r 1) 1 with hlt | hge
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨h1 ▸ hge, oddsTailSum_succ_brussThreshold_lt_one r⟩
    · have h2 : 2 ≤ brussThreshold r := by have := one_le_brussThreshold r; omega
      exact Or.inr ⟨one_le_oddsTailSum_of_two_le_brussThreshold h2,
        oddsTailSum_succ_brussThreshold_lt_one r⟩
  · rintro (⟨rfl, hlt⟩ | ⟨hge, hlt⟩)
    · exact brussThreshold_eq_one_of_lt hr hlt
    · let s := (Finset.Icc 1 n).filter (fun l ↦ 1 ≤ oddsTailSum r l)
      have hk_mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hge⟩
      have hk_le : k ≤ brussThreshold r := by
        rw [brussThreshold_def]; exact (Finset.le_sup (f := id) hk_mem).trans (le_max_right _ _)
      have hle_k : brussThreshold r ≤ k := by
        rw [brussThreshold_def]
        refine max_le hk1 (Finset.sup_le fun l hl ↦ ?_)
        by_contra! hgt
        exact not_lt_of_ge (Finset.mem_filter.mp hl).2 ((oddsTailSum_anti hr hgt).trans_lt hlt)
      exact le_antisymm hle_k hk_le

/-- Expected winning probability `tailComplProd (1 - p) l * oddsTailSum (brussOdds p) l` of the
threshold rule stopping from 1-based time `l` onward. -/
noncomputable def brussValue {n : ℕ} (p : Fin n → ℝ) (l : ℕ) : ℝ :=
  tailComplProd (fun j ↦ 1 - p j) l * oddsTailSum (brussOdds p) l

/-- Definitional unfolding of `ProbabilityTheory.brussValue`. -/
theorem brussValue_def {n : ℕ} (p : Fin n → ℝ) (l : ℕ) :
    brussValue p l = tailComplProd (fun j ↦ 1 - p j) l * oddsTailSum (brussOdds p) l := rfl

theorem brussValue_eq_div_prod_one_add {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, p j ≠ 1) (l : ℕ) :
    brussValue p l =
      oddsTailSum (brussOdds p) l /
        (∏ j : Fin n, if l ≤ j.val + 1 then 1 + brussOdds p j else 1) := by
  have hmul := tailComplProd_one_sub_mul_prod_one_add hp l
  have hprod_ne : (∏ j : Fin n, if l ≤ j.val + 1 then 1 + brussOdds p j else 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  rw [brussValue_def, eq_div_iff hprod_ne, mul_right_comm, hmul, one_mul]

theorem brussValue_eq_exp_neg_sum_log {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, p j < 1) (l : ℕ) :
    brussValue p l =
      Real.exp (- ∑ j : Fin n, if l ≤ j.val + 1 then Real.log (1 + brussOdds p j) else 0) *
        oddsTailSum (brussOdds p) l := by
  rw [brussValue_def]
  congr 1
  rw [tailComplProd_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [one_add_brussOdds (hp j).ne, Real.log_inv, neg_neg, Real.exp_log (sub_pos.mpr (hp j))]
  · simp

theorem brussValue_eq_zero_of_lt {n : ℕ} (p : Fin n → ℝ) {l : ℕ} (hl : n < l) :
    brussValue p l = 0 := by
  rw [brussValue_def, oddsTailSum_eq_zero_of_lt _ hl, mul_zero]

theorem brussValue_nonneg {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (l : ℕ) : 0 ≤ brussValue p l :=
  mul_nonneg (tailComplProd_nonneg (fun j ↦ sub_nonneg.mpr (hp1 j)) l)
    (oddsTailSum_nonneg (fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j)) l)

theorem brussValue_rec {n : ℕ} {p : Fin n → ℝ} {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (hp : p ⟨l - 1, by omega⟩ ≠ 1) :
    brussValue p l =
      p ⟨l - 1, by omega⟩ * tailComplProd (fun j ↦ 1 - p j) (l + 1) +
        (1 - p ⟨l - 1, by omega⟩) * brussValue p (l + 1) := by
  rw [brussValue_def, tailComplProd_eq_mul_succ _ hl1 hln, oddsTailSum_eq_add_succ _ hl1 hln,
    brussValue_def]
  have hmul : (1 - p ⟨l - 1, by omega⟩) * brussOdds p ⟨l - 1, by omega⟩ =
      p ⟨l - 1, by omega⟩ := by
    rw [brussOdds_apply, mul_div_cancel₀ _ (sub_ne_zero.mpr hp.symm)]
  calc
    (1 - p ⟨l - 1, by omega⟩) * tailComplProd (fun j ↦ 1 - p j) (l + 1) *
        (brussOdds p ⟨l - 1, by omega⟩ + oddsTailSum (brussOdds p) (l + 1))
      = (1 - p ⟨l - 1, by omega⟩) * brussOdds p ⟨l - 1, by omega⟩ *
          tailComplProd (fun j ↦ 1 - p j) (l + 1) +
        (1 - p ⟨l - 1, by omega⟩) *
          (tailComplProd (fun j ↦ 1 - p j) (l + 1) * oddsTailSum (brussOdds p) (l + 1)) := by ring
    _ = _ := by rw [hmul]

theorem tailComplProd_sub_brussValue {n : ℕ} (p : Fin n → ℝ) (l : ℕ) :
    tailComplProd (fun j ↦ 1 - p j) l - brussValue p l =
      tailComplProd (fun j ↦ 1 - p j) l * (1 - oddsTailSum (brussOdds p) l) := by
  rw [brussValue_def]
  ring

theorem tailComplProd_succ_sub_brussValue {n : ℕ} (p : Fin n → ℝ) (l : ℕ) :
    tailComplProd (fun j ↦ 1 - p j) (l + 1) - brussValue p (l + 1) =
      tailComplProd (fun j ↦ 1 - p j) (l + 1) * (1 - oddsTailSum (brussOdds p) (l + 1)) :=
  tailComplProd_sub_brussValue p (l + 1)

theorem brussValue_le_brussValue_brussThreshold {n : ℕ} {p : Fin n → ℝ} (hn : 0 < n)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) (l : ℕ) :
    brussValue p l ≤ brussValue p (brussThreshold (brussOdds p)) := by
  let r := brussOdds p
  let s := brussThreshold r
  have hr : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  have h1s : 1 ≤ s := one_le_brussThreshold r
  have hsn : s ≤ n := brussThreshold_le r hn
  have hq0 : ∀ j, 0 ≤ 1 - p j := fun j ↦ sub_nonneg.mpr (hp1 j).le
  have hstep : ∀ k (hk1 : 1 ≤ k) (hkn : k ≤ n),
      brussValue p k - brussValue p (k + 1) =
        p ⟨k - 1, by omega⟩ * tailComplProd (fun j ↦ 1 - p j) (k + 1) *
          (1 - oddsTailSum r (k + 1)) := fun k hk1 hkn ↦ by
    rw [brussValue_rec hk1 hkn (hp1 _).ne, brussValue_def]; ring
  rcases le_total l s with hls | hsl
  · suffices ∀ d m, m ≤ s → s - m = d → brussValue p m ≤ brussValue p s from this (s - l) l hls rfl
    intro d
    induction d with
    | zero => intro m _ hsub; rw [show m = s by omega]
    | succ _ ih =>
      intro m hms hsub
      have hsucc := ih (m + 1) (by omega) (by omega)
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simpa [brussValue_def, tailComplProd_def, oddsTailSum_def] using hsucc
      · have hm1_ge : 1 ≤ oddsTailSum r (m + 1) := le_trans
          (one_le_oddsTailSum_of_two_le_brussThreshold (by omega))
          (oddsTailSum_anti hr (by omega : m + 1 ≤ s))
        have hnonpos : brussValue p m - brussValue p (m + 1) ≤ 0 := by
          rw [hstep m hm_pos (by omega)]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hp0 _) (tailComplProd_nonneg hq0 _)) (sub_nonpos.mpr hm1_ge)
        linarith
  · induction l, hsl using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      rcases le_or_gt m n with hm_le | _
      · have hlt : oddsTailSum r (m + 1) < 1 :=
          (oddsTailSum_anti hr (by omega : s + 1 ≤ m + 1)).trans_lt
            (oddsTailSum_succ_brussThreshold_lt_one r)
        have hnonneg : 0 ≤ brussValue p m - brussValue p (m + 1) := by
          rw [hstep m (by omega) hm_le]
          exact mul_nonneg (mul_nonneg (hp0 _) (tailComplProd_nonneg hq0 _)) (sub_nonneg.mpr hlt.le)
        exact (show brussValue p (m + 1) ≤ brussValue p m by linarith).trans ih
      · rw [brussValue_eq_zero_of_lt p (by omega : n < m + 1)]
        exact brussValue_nonneg hp0 (fun j ↦ (hp1 j).le) s

end DeterministicOdds

/-! ### Filtration, stopping times, admissibility, and Bruss's odds theorem -/

section OddsTheorem

/-- Natural 1-based filtration generated by the indicator sequence `I : Fin n → Ω → ℝ`, with
`brussFiltration I hI 0 = ⊥` and `brussFiltration I hI k = ⨆ (j : Fin n) (_ : j.1 + 1 ≤ k),
MeasurableSpace.comap (I j) inferInstance`. -/
def brussFiltration {Ω : Type*} {m0 : MeasurableSpace Ω} {n : ℕ}
    (I : Fin n → Ω → ℝ) (hI : ∀ j, Measurable (I j)) : Filtration ℕ m0 where
  seq k := ⨆ (j : Fin n) (_ : j.val + 1 ≤ k), MeasurableSpace.comap (I j) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hj ↦ hj.trans hmn
  le' _ := iSup₂_le fun j _ ↦ (hI j).comap_le

theorem brussFiltration_apply {Ω : Type*} {m0 : MeasurableSpace Ω} {n : ℕ}
    (I : Fin n → Ω → ℝ) (hI : ∀ j, Measurable (I j)) (k : ℕ) :
    brussFiltration I hI k =
      ⨆ (j : Fin n) (_ : j.val + 1 ≤ k), MeasurableSpace.comap (I j) inferInstance := rfl

@[simp]
theorem brussFiltration_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {n : ℕ}
    (I : Fin n → Ω → ℝ) (hI : ∀ j, Measurable (I j)) :
    brussFiltration I hI 0 = ⊥ := by
  simp [brussFiltration_apply]

/-- For an independent sequence `I : Fin n → Ω → ℝ`, `I k` is independent of
`brussFiltration I hI k.1`. -/
theorem indep_comap_brussFiltration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {I : Fin n → Ω → ℝ} (hI : ∀ j, Measurable (I j)) (hindep : iIndepFun I P) (k : Fin n) :
    Indep (MeasurableSpace.comap (I k) inferInstance) (brussFiltration I hI k.val) P := by
  have hdisj : Disjoint ({k} : Set (Fin n)) {j : Fin n | j.val + 1 ≤ k.val} := by
    rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]; omega
  simpa [brussFiltration_apply] using indep_iSup_of_disjoint (fun j ↦ (hI j).comap_le) hindep hdisj

private theorem indep_brussFiltration_iSup_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {I : Fin n → Ω → ℝ} (hI : ∀ j, Measurable (I j)) (hindep : iIndepFun I P) (m : ℕ) :
    Indep (brussFiltration I hI m)
      (⨆ (j : Fin n) (_ : m < j.val + 1), MeasurableSpace.comap (I j) inferInstance) P := by
  have hdisj : Disjoint {j : Fin n | j.val + 1 ≤ m} {j : Fin n | m < j.val + 1} := by
    rw [Set.disjoint_left]
    intro j hj1 hj2
    rw [Set.mem_ofPred_eq] at hj1 hj2; omega
  simpa [brussFiltration_apply] using indep_iSup_of_disjoint (fun j ↦ (hI j).comap_le) hindep hdisj

/-- Predicate stating that every `I j` takes values only in `{0, 1}`. -/
def IsBrussIndicator {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ) : Prop :=
  ∀ j ω, I j ω = 0 ∨ I j ω = 1

/-- Definitional unfolding of `ProbabilityTheory.IsBrussIndicator`. -/
theorem isBrussIndicator_def {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ) :
    IsBrussIndicator I = ∀ j ω, I j ω = 0 ∨ I j ω = 1 := rfl

theorem isBrussIndicator_iff {Ω : Type*} {n : ℕ} {I : Fin n → Ω → ℝ} :
    IsBrussIndicator I ↔ ∀ j ω, I j ω = 0 ∨ I j ω = 1 := Iff.rfl

theorem isBrussIndicator_setIndicator {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) :
    IsBrussIndicator (fun j ω ↦ (A j).indicator (1 : Ω → ℝ) ω) := fun j ω ↦ by
  by_cases hω : ω ∈ A j <;> simp [hω]

/-- First 1-based time `j.1 + 1 ≥ s` at which `I j ω = 1`, or `⊤` if none exists. -/
noncomputable def brussThresholdStoppingTime {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ)
    (s : ℕ) (ω : Ω) : WithTop ℕ :=
  ⨅ (j : Fin n) (_ : s ≤ j.val + 1 ∧ I j ω = 1), ((j.val + 1 : ℕ) : WithTop ℕ)

/-- Definitional unfolding of `ProbabilityTheory.brussThresholdStoppingTime`. -/
theorem brussThresholdStoppingTime_def {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ)
    (s : ℕ) (ω : Ω) :
    brussThresholdStoppingTime I s ω =
      ⨅ (j : Fin n) (_ : s ≤ j.val + 1 ∧ I j ω = 1), ((j.val + 1 : ℕ) : WithTop ℕ) := rfl

theorem one_le_brussThresholdStoppingTime {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ)
    (s : ℕ) (ω : Ω) : 1 ≤ brussThresholdStoppingTime I s ω :=
  le_iInf₂ fun j _ ↦ by exact_mod_cast Nat.succ_pos j.val

private theorem brussThresholdStoppingTime_le_iff {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ)
    (s m : ℕ) (ω : Ω) :
    brussThresholdStoppingTime I s ω ≤ (m : WithTop ℕ) ↔
      ∃ j : Fin n, s ≤ j.val + 1 ∧ I j ω = 1 ∧ j.val + 1 ≤ m := by
  constructor
  · intro hle
    by_contra! hno
    have hge : ((m + 1 : ℕ) : WithTop ℕ) ≤ brussThresholdStoppingTime I s ω :=
      le_iInf₂ fun j ⟨hs, h1⟩ ↦ by exact_mod_cast Nat.succ_le_of_lt (hno j hs h1)
    have hm1 : ((m + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := hge.trans hle
    norm_cast at hm1; omega
  · rintro ⟨j, hs, h1, hjm⟩
    exact (iInf₂_le j ⟨hs, h1⟩).trans (by exact_mod_cast hjm)

/-- `brussThresholdStoppingTime I s` is a stopping time with respect to `brussFiltration I hI`. -/
theorem isStoppingTime_brussThresholdStoppingTime {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {I : Fin n → Ω → ℝ} (hI : ∀ j, Measurable (I j)) (s : ℕ) :
    IsStoppingTime (brussFiltration I hI) (brussThresholdStoppingTime I s) := fun m ↦ by
  have heq : {ω | brussThresholdStoppingTime I s ω ≤ (m : WithTop ℕ)} =
      ⋃ (j : Fin n) (_ : s ≤ j.val + 1 ∧ j.val + 1 ≤ m), {ω | I j ω = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, brussThresholdStoppingTime_le_iff]
    exact ⟨fun ⟨j, hs, h1, hjm⟩ ↦ ⟨j, ⟨hs, hjm⟩, h1⟩, fun ⟨j, ⟨hs, hjm⟩, h1⟩ ↦ ⟨j, hs, h1, hjm⟩⟩
  change MeasurableSet[brussFiltration I hI m]
    {ω | brussThresholdStoppingTime I s ω ≤ (m : WithTop ℕ)}
  rw [heq]
  refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun ⟨_, hjm⟩ ↦ ?_
  have hle : MeasurableSpace.comap (I j) inferInstance ≤ brussFiltration I hI m :=
    le_iSup₂ (f := fun j (_ : j.val + 1 ≤ m) ↦ MeasurableSpace.comap (I j) inferInstance) j hjm
  exact hle _ ⟨{1}, measurableSet_singleton 1, rfl⟩

/-- Finite-horizon threshold stopping rule for Bruss's odds algorithm: returns the least
`j.1 + 1 ≥ s` with `I j ω = 1`, or `(n : WithTop ℕ)` if none exists. -/
noncomputable def brussStoppingTime {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ)
    (s : ℕ) (ω : Ω) : WithTop ℕ :=
  min (brussThresholdStoppingTime I s ω) (n : WithTop ℕ)

/-- Definitional unfolding of `ProbabilityTheory.brussStoppingTime`. -/
theorem brussStoppingTime_def {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ) (s : ℕ) (ω : Ω) :
    brussStoppingTime I s ω = min (brussThresholdStoppingTime I s ω) (n : WithTop ℕ) := rfl

theorem one_le_brussStoppingTime {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ) (hn : 0 < n)
    (s : ℕ) (ω : Ω) : 1 ≤ brussStoppingTime I s ω :=
  le_min (one_le_brussThresholdStoppingTime I s ω) (by exact_mod_cast hn)

theorem brussStoppingTime_le {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ) (s : ℕ) (ω : Ω) :
    brussStoppingTime I s ω ≤ (n : WithTop ℕ) :=
  min_le_right _ _

/-- `brussStoppingTime I s` is a stopping time with respect to `brussFiltration I hI`. -/
theorem isStoppingTime_brussStoppingTime {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {I : Fin n → Ω → ℝ} (hI : ∀ j, Measurable (I j)) (s : ℕ) :
    IsStoppingTime (brussFiltration I hI) (brussStoppingTime I s) :=
  (isStoppingTime_brussThresholdStoppingTime hI s).min_const n

/-- Admissibility of a random time `t : Ω → WithTop ℕ` for Bruss's odds problem: each decision
event `{t = k.1 + 1}` is measurable at time `k.1 + 1` in `brussFiltration I hI`. -/
def IsBrussAdmissible {Ω : Type*} {m0 : MeasurableSpace Ω} {n : ℕ}
    (I : Fin n → Ω → ℝ) (hI : ∀ j, Measurable (I j)) (t : Ω → WithTop ℕ) : Prop :=
  ∀ k : Fin n, MeasurableSet[brussFiltration I hI (k.val + 1)] {ω | t ω =
    ((k.val + 1 : ℕ) : WithTop ℕ)}

/-- Definitional unfolding of `ProbabilityTheory.IsBrussAdmissible`. -/
theorem isBrussAdmissible_def {Ω : Type*} {m0 : MeasurableSpace Ω} {n : ℕ}
    (I : Fin n → Ω → ℝ) (hI : ∀ j, Measurable (I j)) (t : Ω → WithTop ℕ) :
    IsBrussAdmissible I hI t =
      ∀ k : Fin n,
        MeasurableSet[brussFiltration I hI (k.val + 1)] {ω | t ω = ((k.val + 1 : ℕ) : WithTop ℕ)} :=
  rfl

theorem isBrussAdmissible_iff {Ω : Type*} {m0 : MeasurableSpace Ω} {n : ℕ}
    {I : Fin n → Ω → ℝ} {hI : ∀ j, Measurable (I j)} {t : Ω → WithTop ℕ} :
    IsBrussAdmissible I hI t ↔
      ∀ k : Fin n,
        MeasurableSet[brussFiltration I hI (k.val + 1)] {ω | t ω = ((k.val + 1 : ℕ) : WithTop ℕ)} :=
  Iff.rfl

theorem IsBrussAdmissible.of_isStoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω} {n : ℕ}
    {I : Fin n → Ω → ℝ} {hI : ∀ j, Measurable (I j)} {t : Ω → WithTop ℕ}
    (ht : IsStoppingTime (brussFiltration I hI) t) : IsBrussAdmissible I hI t :=
  fun k ↦ ht.measurableSet_eq (k.val + 1)

/-- Event on which stopping rule `t` wins by stopping on the last `1` in the sequence `I`. -/
def brussWinEvent {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ) (t : Ω → WithTop ℕ) : Set Ω :=
  {ω | ∃ k : Fin n, t ω = ((k.val + 1 : ℕ) : WithTop ℕ) ∧ I k ω = 1 ∧ ∀ j : Fin n, k < j →
    I j ω = 0}

/-- Definitional unfolding of `ProbabilityTheory.brussWinEvent`. -/
theorem brussWinEvent_def {Ω : Type*} {n : ℕ} (I : Fin n → Ω → ℝ) (t : Ω → WithTop ℕ) :
    brussWinEvent I t =
      {ω | ∃ k : Fin n,
        t ω = ((k.val + 1 : ℕ) : WithTop ℕ) ∧ I k ω = 1 ∧ ∀ j : Fin n, k < j → I j ω = 0} :=
  rfl

theorem measurableSet_brussWinEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {I : Fin n → Ω → ℝ} (hI : ∀ j, Measurable (I j)) {t : Ω → WithTop ℕ}
    (ht : ∀ k : Fin n, MeasurableSet {ω | t ω = ((k.val + 1 : ℕ) : WithTop ℕ)}) :
    MeasurableSet (brussWinEvent I t) := by
  have heq : brussWinEvent I t =
      ⋃ k : Fin n, {ω | t ω = ((k.val + 1 : ℕ) : WithTop ℕ)} ∩ {ω | I k ω = 1} ∩
        ⋂ (j : Fin n) (_ : k < j), {ω | I j ω = 0} := by
    ext ω
    simp [brussWinEvent_def, and_assoc]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ ((ht k).inter ((hI k) (measurableSet_singleton 1))).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hI j) (measurableSet_singleton 0))

theorem IsBrussAdmissible.measurableSet_brussWinEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {I : Fin n → Ω → ℝ} {hI : ∀ j, Measurable (I j)} {t : Ω → WithTop ℕ}
    (ht : IsBrussAdmissible I hI t) : MeasurableSet (brussWinEvent I t) :=
  ProbabilityTheory.measurableSet_brussWinEvent hI
    (fun k ↦ (brussFiltration I hI).le (k.val + 1) _ (ht k))

private theorem brussThresholdStoppingTime_eq_succ_of_unique {Ω : Type*} {n : ℕ}
    {I : Fin n → Ω → ℝ} {s : ℕ} {k : Fin n} {ω : Ω} (hsk : s ≤ k.val + 1) (hk1 : I k ω = 1)
    (hother : ∀ j : Fin n, s ≤ j.val + 1 → j ≠ k → I j ω ≠ 1) :
    brussThresholdStoppingTime I s ω = ((k.val + 1 : ℕ) : WithTop ℕ) := by
  refine le_antisymm (iInf₂_le k ⟨hsk, hk1⟩) (le_iInf₂ fun j ⟨hsj, hj1⟩ ↦ ?_)
  by_cases hjk : j = k
  · subst hjk; exact le_rfl
  · exact absurd hj1 (hother j hsj hjk)

theorem brussWinEvent_brussThresholdStoppingTime_eq {Ω : Type*} {n : ℕ} {I : Fin n → Ω → ℝ}
    (hI : IsBrussIndicator I) (s : ℕ) :
    brussWinEvent I (brussThresholdStoppingTime I s) =
      {ω | ∃ k : Fin n,
        s ≤ k.val + 1 ∧ I k ω = 1 ∧ ∀ j : Fin n, s ≤ j.val + 1 → j ≠ k → I j ω = 0} := by
  ext ω
  simp only [brussWinEvent_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, htk, hk1, htail⟩
    have hsk : s ≤ k.val + 1 := by
      by_contra! hlt
      have hge : (s : WithTop ℕ) ≤ brussThresholdStoppingTime I s ω :=
        le_iInf₂ fun j ⟨hsj, _⟩ ↦ by exact_mod_cast hsj
      rw [htk] at hge
      have hle : s ≤ k.val + 1 := by exact_mod_cast hge
      omega
    refine ⟨k, hsk, hk1, fun j hsj hne ↦ ?_⟩
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · refine (hI j ω).resolve_right fun hj1 ↦ ?_
      have hle : brussThresholdStoppingTime I s ω ≤ ((j.val + 1 : ℕ) : WithTop ℕ) :=
        iInf₂_le j ⟨hsj, hj1⟩
      rw [htk] at hle
      have hval : k.val + 1 ≤ j.val + 1 := by exact_mod_cast hle
      omega
    · exact absurd rfl hne
    · exact htail j hkj
  · rintro ⟨k, hsk, hk1, hother⟩
    have hne1 : ∀ j : Fin n, s ≤ j.val + 1 → j ≠ k → I j ω ≠ 1 := fun j hsj hne hj1 ↦
      zero_ne_one ((hother j hsj hne).symm.trans hj1)
    exact ⟨k, brussThresholdStoppingTime_eq_succ_of_unique hsk hk1 hne1, hk1,
      fun j hkj ↦ hother j (by omega) (ne_of_gt hkj)⟩

theorem brussWinEvent_brussStoppingTime_eq {Ω : Type*} {n : ℕ} {I : Fin n → Ω → ℝ}
    (hI : IsBrussIndicator I) {s : ℕ} (hsn : s ≤ n) :
    brussWinEvent I (brussStoppingTime I s) =
      {ω | ∃ k : Fin n,
        s ≤ k.val + 1 ∧ I k ω = 1 ∧ ∀ j : Fin n, s ≤ j.val + 1 → j ≠ k → I j ω = 0} := by
  ext ω
  simp only [brussWinEvent_def, brussStoppingTime_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, htk, hk1, htail⟩
    have hsk : s ≤ k.val + 1 := by
      by_contra! hlt
      have hkn : ((k.val + 1 : ℕ) : WithTop ℕ) < (n : WithTop ℕ) := by
        exact_mod_cast (by omega : k.val + 1 < n)
      have hthr : brussThresholdStoppingTime I s ω = ((k.val + 1 : ℕ) : WithTop ℕ) := by
        rcases min_cases (brussThresholdStoppingTime I s ω) (n : WithTop ℕ) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact hmin.symm.trans htk
        · rw [hmin] at htk; exact absurd htk.symm hkn.ne
      have hge : (s : WithTop ℕ) ≤ brussThresholdStoppingTime I s ω :=
        le_iInf₂ fun j ⟨hsj, _⟩ ↦ by exact_mod_cast hsj
      rw [hthr] at hge
      have hle : s ≤ k.val + 1 := by exact_mod_cast hge
      omega
    refine ⟨k, hsk, hk1, fun j hsj hne ↦ ?_⟩
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · refine (hI j ω).resolve_right fun hj1 ↦ ?_
      have hle : min (brussThresholdStoppingTime I s ω) (n : WithTop ℕ) ≤
          ((j.val + 1 : ℕ) : WithTop ℕ) := min_le_of_left_le (iInf₂_le j ⟨hsj, hj1⟩)
      rw [htk] at hle
      have hval : k.val + 1 ≤ j.val + 1 := by exact_mod_cast hle
      omega
    · exact absurd rfl hne
    · exact htail j hkj
  · rintro ⟨k, hsk, hk1, hother⟩
    have hne1 : ∀ j : Fin n, s ≤ j.val + 1 → j ≠ k → I j ω ≠ 1 := fun j hsj hne hj1 ↦
      zero_ne_one ((hother j hsj hne).symm.trans hj1)
    have hthr := brussThresholdStoppingTime_eq_succ_of_unique hsk hk1 hne1
    have hle : ((k.val + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := by exact_mod_cast k.isLt
    exact ⟨k, by rw [hthr, min_eq_left hle], hk1, fun j hkj ↦ hother j (by omega) (ne_of_gt hkj)⟩

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- For a `{0, 1}`-valued measurable indicator `I j`, its expectation equals `P.real {I j = 1}`. -/
theorem integral_brussIndicator_eq_measureReal {n : ℕ} {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I) (j : Fin n) :
    ∫ ω, I j ω ∂P = P.real {ω | I j ω = 1} := by
  have hEq : I j = ({ω | I j ω = 1}).indicator (1 : Ω → ℝ) := by
    ext ω
    rcases hI_ind j ω with h0 | h1
    · simp [h0]
    · simp [h1]
  conv_lhs => rw [hEq]
  exact integral_indicator_one ((hI_meas j) (measurableSet_singleton 1))

private theorem measureReal_brussIndicator_zero {n : ℕ} {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I) (j : Fin n) :
    P.real {ω | I j ω = 0} = 1 - ∫ ω, I j ω ∂P := by
  have hcompl : {ω | I j ω = 0} = {ω | I j ω = 1}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rcases hI_ind j ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hadd := measureReal_add_measureReal_compl (μ := P) ((hI_meas j) (measurableSet_singleton 1))
  change P.real {ω | I j ω = 1} + P.real {ω | I j ω = 1}ᶜ = P.real Set.univ at hadd
  rw [probReal_univ] at hadd
  rw [hcompl, integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
  linarith

omit [IsProbabilityMeasure P] in
private theorem measureReal_inter_of_indepSet {A B : Set Ω} (h : IndepSet A B P) :
    P.real (A ∩ B) = P.real A * P.real B := by
  simp only [Measure.real, h.measure_inter_eq_mul, ENNReal.toReal_mul]

/-- Winning probability of `brussThresholdStoppingTime I s` for any `s : ℕ`. -/
theorem measureReal_brussWinEvent_brussThresholdStoppingTime {n : ℕ} {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) (s : ℕ) :
    P.real (brussWinEvent I (brussThresholdStoppingTime I s)) =
      brussValue (fun j ↦ ∫ ω, I j ω ∂P) s := by
  let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ s ≤ j.val + 1)
  let E : Fin n → Set Ω := fun k ↦
    ⋂ j ∈ S, if j = k then {ω | I j ω = 1} else {ω | I j ω = 0}
  have hev : brussWinEvent I (brussThresholdStoppingTime I s) = ⋃ k ∈ S, E k := by
    rw [brussWinEvent_brussThresholdStoppingTime_eq hI_ind s]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, E, S]
    constructor
    · rintro ⟨k, hsk, hk1, hother⟩
      refine ⟨k, hsk, fun j hsj ↦ ?_⟩
      by_cases hjk : j = k
      · subst hjk; simp [hk1]
      · simp [hjk, hother j hsj hjk]
    · rintro ⟨k, hsk, hall⟩
      exact ⟨k, hsk, by simpa using hall k hsk, fun j hsj hne ↦ by simpa [hne] using hall j hsj⟩
  have hE_meas : ∀ k ∈ S, MeasurableSet (E k) := fun k _ ↦
    MeasurableSet.biInter (Finset.countable_toSet S) fun j _ ↦ by
      split_ifs <;> [exact (hI_meas j) (measurableSet_singleton 1);
        exact (hI_meas j) (measurableSet_singleton 0)]
  have hE_disj : Set.PairwiseDisjoint (↑S) E := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iInter, E] at h1 h2
    have hm1 := h1 k₁ hk₁
    have hm2 := h2 k₁ hk₁
    simp only [↓reduceIte, Set.mem_ofPred_eq] at hm1
    simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at hm2
    exact zero_ne_one (hm2.symm.trans hm1)
  rw [hev, measureReal_biUnion_finset hE_disj hE_meas]
  have hterm : ∀ k ∈ S, P.real (E k) = tailComplProd (fun j ↦ 1 - p j) s * brussOdds p k := by
    intro k hk
    have hmeas_E : P (E k) =
        ∏ j ∈ S, P (if j = k then {ω | I j ω = 1} else {ω | I j ω = 0}) := by
      refine hI_indep.meas_biInter (S := S) fun j _ ↦ ?_
      split_ifs <;> [exact ⟨{1}, measurableSet_singleton 1, rfl⟩;
        exact ⟨{0}, measurableSet_singleton 0, rfl⟩]
    have hreal_E : P.real (E k) = ∏ j ∈ S, (if j = k then p j else 1 - p j) := by
      rw [Measure.real, hmeas_E, ENNReal.toReal_prod]
      simp only [← measureReal_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        exact (integral_brussIndicator_eq_measureReal hI_meas hI_ind j).symm
      · simp only [hjk, ↓reduceIte]
        exact measureReal_brussIndicator_zero hI_meas hI_ind j
    have hfac : (∏ j ∈ S, if j = k then p j else 1 - p j) =
        ∏ j ∈ S, (1 - p j) * (if j = k then brussOdds p j else 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, brussOdds_apply]
        rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (hp_lt j).ne.symm)]
      · simp [hjk]
    rw [hreal_E, hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq' S k]
    simp only [hk, ↓reduceIte]
    congr 1
    rw [tailComplProd_def, ← Finset.prod_filter (p := fun j : Fin n ↦ s ≤ j.val + 1)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, brussValue_def]
  congr 1
  rw [oddsTailSum_def, ← Finset.sum_filter (p := fun j : Fin n ↦ s ≤ j.val + 1)]

/-- Winning probability of `brussStoppingTime I l` for any `l ≤ n`. -/
theorem measureReal_brussWinEvent_brussStoppingTime {n : ℕ} {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) {l : ℕ} (hl : l ≤ n) :
    P.real (brussWinEvent I (brussStoppingTime I l)) =
      brussValue (fun j ↦ ∫ ω, I j ω ∂P) l := by
  have heq : brussWinEvent I (brussStoppingTime I l) =
      brussWinEvent I (brussThresholdStoppingTime I l) := by
    rw [brussWinEvent_brussStoppingTime_eq hI_ind hl,
      brussWinEvent_brussThresholdStoppingTime_eq hI_ind l]
  rw [heq]
  exact measureReal_brussWinEvent_brussThresholdStoppingTime hI_meas hI_ind hI_indep hp_lt l

/-- Winning probability of `brussStoppingTime I (brussThreshold (brussOdds p))` when `0 < n`. -/
theorem measureReal_brussWinEvent_brussStoppingTime_brussThreshold {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    P.real (brussWinEvent I
      (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) =
      brussValue (fun j ↦ ∫ ω, I j ω ∂P) (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) :=
  measureReal_brussWinEvent_brussStoppingTime hI_meas hI_ind hI_indep hp_lt
    (brussThreshold_le _ hn)

private lemma backward_induction {N : ℕ} {Q : ℕ → Prop} (hbase : Q N)
    (hstep : ∀ m < N, Q (m + 1) → Q m) {k : ℕ} (hk : k ≤ N) : Q k := by
  suffices ∀ d m, m ≤ N → N - m = d → Q m from this (N - k) k hk rfl
  intro d
  induction d with
  | zero => intro m _ hsub; exact (by omega : m = N) ▸ hbase
  | succ _ ih => intro m _ hsub; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

private noncomputable def brussOptValueAux {n : ℕ} (p : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    let m := n - (d + 1)
    if hm : m < n then
      p ⟨m, hm⟩ * max (tailComplProd (fun j ↦ 1 - p j) (m + 2)) (brussOptValueAux p d) +
        (1 - p ⟨m, hm⟩) * brussOptValueAux p d
    else 0

private noncomputable def brussOptValue {n : ℕ} (p : Fin n → ℝ) (m : ℕ) : ℝ :=
  if m ≤ n then brussOptValueAux p (n - m) else 0

private lemma brussOptValue_self {n : ℕ} (p : Fin n → ℝ) : brussOptValue p n = 0 := by
  simp [brussOptValue, brussOptValueAux]

private lemma brussOptValue_of_lt {n : ℕ} (p : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    brussOptValue p m =
      p ⟨m, hm⟩ * max (tailComplProd (fun j ↦ 1 - p j) (m + 2)) (brussOptValue p (m + 1)) +
        (1 - p ⟨m, hm⟩) * brussOptValue p (m + 1) := by
  have hm_le : m ≤ n := hm.le
  have hm1_le : m + 1 ≤ n := hm
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hm)
  have hm_eq : n - (d + 1) = m := by omega
  have hd_eq : n - (m + 1) = d := by omega
  simp only [brussOptValue, hm_le, ↓reduceIte, hm1_le, hd, brussOptValueAux, hm_eq, hm, ↓reduceDIte,
    hd_eq]

private lemma brussOptValue_nonneg {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : ∀ j, p j ≤ 1) {m : ℕ} (hm : m ≤ n) : 0 ≤ brussOptValue p m := by
  refine backward_induction (Q := fun k ↦ 0 ≤ brussOptValue p k) ?_ ?_ hm
  · rw [brussOptValue_self]
  · intro k hk ih
    rw [brussOptValue_of_lt p hk]
    exact add_nonneg (mul_nonneg (hp0 _) (le_max_of_le_right ih))
      (mul_nonneg (sub_nonneg.mpr (hp1 _)) ih)

private lemma brussOptValue_eq_brussValue {n : ℕ} {p : Fin n → ℝ} (hn : 0 < n)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) {m : ℕ} (hm : m ≤ n) :
    brussOptValue p m = brussValue p (max (m + 1) (brussThreshold (brussOdds p))) := by
  let r := brussOdds p
  let s := brussThreshold r
  have hr : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  have hs_le : s ≤ n := brussThreshold_le r hn
  have hq0 : ∀ j, 0 ≤ 1 - p j := fun j ↦ sub_nonneg.mpr (hp1 j).le
  have hq1 : ∀ j, 1 - p j ≤ 1 := fun j ↦ sub_le_self 1 (hp0 j)
  refine backward_induction (Q := fun k ↦ brussOptValue p k = brussValue p (max (k + 1) s))
    ?_ ?_ hm
  · rw [brussOptValue_self, max_eq_left (by omega : s ≤ n + 1),
      brussValue_eq_zero_of_lt p (Nat.lt_succ_self n)]
  · intro k hk ih
    rw [brussOptValue_of_lt p hk, ih]
    rcases le_or_gt s (k + 1) with hsk | hks
    · rw [max_eq_left hsk, max_eq_left (by omega : s ≤ k + 2)]
      have hlt1 : oddsTailSum r (k + 2) < 1 :=
        (oddsTailSum_anti hr (by omega : s + 1 ≤ k + 2)).trans_lt
          (oddsTailSum_succ_brussThreshold_lt_one r)
      have hle_max : brussValue p (k + 2) ≤ tailComplProd (fun j ↦ 1 - p j) (k + 2) := by
        have hsub := tailComplProd_succ_sub_brussValue p (k + 1)
        have hnonneg : 0 ≤ tailComplProd (fun j ↦ 1 - p j) (k + 2) * (1 - oddsTailSum r (k + 2)) :=
          mul_nonneg (tailComplProd_nonneg hq0 _) (sub_nonneg.mpr hlt1.le)
        linarith
      rw [max_eq_left hle_max]
      exact (brussValue_rec (Nat.succ_pos k) hk (hp1 _).ne).symm
    · rw [max_eq_right hks.le, max_eq_right (by omega : k + 2 ≤ s)]
      have h1_le : 1 ≤ oddsTailSum r s :=
        one_le_oddsTailSum_of_two_le_brussThreshold (by omega : 2 ≤ s)
      have hle_val : tailComplProd (fun j ↦ 1 - p j) s ≤ brussValue p s := by
        have hsub := tailComplProd_sub_brussValue p s
        have hnonpos : tailComplProd (fun j ↦ 1 - p j) s * (1 - oddsTailSum r s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (tailComplProd_nonneg hq0 _) (sub_nonpos.mpr h1_le)
        linarith
      rw [max_eq_right ((tailComplProd_mono hq0 hq1 (by omega : k + 2 ≤ s)).trans hle_val)]
      ring

private lemma bruss_avoid_succ_of_notMem {Ω : Type*} {n m : ℕ} {t : Ω → WithTop ℕ}
    {B : Set Ω} (hB_sub : ∀ ω ∈ B, ∀ k : Fin n, k.val + 1 ≤ m → t ω ≠ ((k.val + 1 : ℕ) : WithTop ℕ))
    {C : Set Ω} (hCB : C ⊆ B) (hCS : ∀ ω ∈ C, t ω ≠ ((m + 1 : ℕ) : WithTop ℕ)) :
    ∀ ω ∈ C, ∀ k : Fin n, k.val + 1 ≤ m + 1 → t ω ≠ ((k.val + 1 : ℕ) : WithTop ℕ) := by
  intro ω hω k hk
  rcases lt_or_eq_of_le hk with hk_lt | hk_eq
  · exact hB_sub ω (hCB hω) k (by omega)
  · exact (show ((k.val + 1 : ℕ) : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ) by
      exact_mod_cast hk_eq) ▸ hCS ω hω

private lemma measureReal_inter_ind_one_win_le {n m : ℕ} (hm_lt : m < n) {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) {t : Ω → WithTop ℕ} (ht : IsBrussAdmissible I hI_meas t)
    {B : Set Ω} (hB_meas : MeasurableSet[brussFiltration I hI_meas m] B)
    (hB_sub : ∀ ω ∈ B, ∀ k : Fin n, k.val + 1 ≤ m → t ω ≠ ((k.val + 1 : ℕ) : WithTop ℕ))
    (ih : ∀ C : Set Ω, MeasurableSet[brussFiltration I hI_meas (m + 1)] C →
      (∀ ω ∈ C, ∀ j : Fin n, j.val + 1 ≤ m + 1 → t ω ≠ ((j.val + 1 : ℕ) : WithTop ℕ)) →
      P.real (C ∩ brussWinEvent I t) ≤
        P.real C * brussOptValue (fun j ↦ ∫ ω, I j ω ∂P) (m + 1)) :
    let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
    let i : Fin n := ⟨m, hm_lt⟩
    P.real ((B ∩ {ω | I i ω = 1}) ∩ brussWinEvent I t) ≤
      P.real B * p i *
        max (tailComplProd (fun j ↦ 1 - p j) (m + 2)) (brussOptValue p (m + 1)) := by
  let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
  let ℱ := brussFiltration I hI_meas
  let W := brussWinEvent I t
  let i : Fin n := ⟨m, hm_lt⟩
  let A₁ : Set Ω := {ω | I i ω = 1}
  let S : Set Ω := {ω | t ω = ((m + 1 : ℕ) : WithTop ℕ)}
  have hA₁_comap : MeasurableSet[MeasurableSpace.comap (I i) inferInstance] A₁ :=
    ⟨{1}, measurableSet_singleton 1, rfl⟩
  have hcomap_le : MeasurableSpace.comap (I i) inferInstance ≤ ℱ (m + 1) :=
    le_iSup₂ (f := fun j (_ : j.val + 1 ≤ m + 1) ↦ MeasurableSpace.comap (I j) inferInstance)
      i (le_refl (m + 1))
  have hA₁_Fm1 : MeasurableSet[ℱ (m + 1)] A₁ := hcomap_le _ hA₁_comap
  have hB_Fm1 : MeasurableSet[ℱ (m + 1)] B := ℱ.mono (Nat.le_succ m) _ hB_meas
  have hS_amb : MeasurableSet S := ℱ.le (m + 1) _ (ht i)
  have hBA₁_real : P.real (B ∩ A₁) = P.real B * p i := by
    have hInd := (indep_comap_brussFiltration hI_meas hI_indep i).symm
    rw [measureReal_inter_of_indepSet (hInd.indepSet_of_measurableSet hB_meas hA₁_comap),
      ← integral_brussIndicator_eq_measureReal hI_meas hI_ind i]
  have hsplit1 : (B ∩ A₁) ∩ W = ((B ∩ A₁ ∩ S) ∩ W) ∪ ((B ∩ A₁ ∩ Sᶜ) ∩ W) := by
    ext ω; by_cases hωS : ω ∈ S <;> simp [hωS]
  have hwin_S : (B ∩ A₁ ∩ S) ∩ W =
      (B ∩ A₁ ∩ S) ∩ (⋂ (j : Fin n) (_ : i < j), {ω | I j ω = 0}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, W, brussWinEvent_def,
      A₁, S]
    refine ⟨fun ⟨hBAS, k, htk, hk1, htail⟩ ↦ ⟨hBAS, fun j hjk ↦ ?_⟩,
      fun ⟨⟨⟨hωB, hI1⟩, hS⟩, htail⟩ ↦ ⟨⟨⟨hωB, hI1⟩, hS⟩, i, hS, hI1, htail⟩⟩
    have hki : k = i := Fin.ext (by
      have heq := htk.symm.trans hBAS.2; norm_cast at heq; dsimp [i]; omega)
    exact htail j (hki ▸ hjk)
  have hTail_fut : MeasurableSet[⨆ (j : Fin n) (_ : m + 1 < j.val + 1),
      MeasurableSpace.comap (I j) inferInstance]
      (⋂ (j : Fin n) (_ : i < j), {ω | I j ω = 0}) := by
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hjk ↦ ?_
    have hle := le_iSup₂ (f := fun j (_ : m + 1 < j.val + 1) ↦
      MeasurableSpace.comap (I j) inferInstance) j (Nat.succ_lt_succ hjk)
    exact hle _ ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hTail_real : P.real (⋂ (j : Fin n) (_ : i < j), {ω | I j ω = 0}) =
      tailComplProd (fun j ↦ 1 - p j) (m + 2) := by
    let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ m + 2 ≤ j.val + 1)
    have hT_eq : (⋂ (j : Fin n) (_ : i < j), {ω | I j ω = 0}) = ⋂ j ∈ T, {ω | I j ω = 0} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, T]
      exact ⟨fun h j hj ↦ h j (show i.val < j.val by dsimp [i]; omega),
        fun h j hj ↦ h j (show m + 2 ≤ j.val + 1 from Nat.succ_le_of_lt (Nat.succ_lt_succ hj))⟩
    have hmeas_T : P (⋂ j ∈ T, {ω | I j ω = 0}) = ∏ j ∈ T, P {ω | I j ω = 0} :=
      hI_indep.meas_biInter (S := T) fun j _ ↦ ⟨{0}, measurableSet_singleton 0, rfl⟩
    rw [hT_eq, Measure.real, hmeas_T, ENNReal.toReal_prod, tailComplProd_def,
      ← Finset.prod_filter (p := fun j : Fin n ↦ m + 2 ≤ j.val + 1)]
    simp only [← measureReal_def]
    exact Finset.prod_congr rfl fun j _ ↦ measureReal_brussIndicator_zero hI_meas hI_ind j
  have hpieceS : P.real ((B ∩ A₁ ∩ S) ∩ W) =
      P.real (B ∩ A₁ ∩ S) * tailComplProd (fun j ↦ 1 - p j) (m + 2) := by
    rw [hwin_S, measureReal_inter_of_indepSet
      ((indep_brussFiltration_iSup_gt hI_meas hI_indep (m + 1)).indepSet_of_measurableSet
        ((hB_Fm1.inter hA₁_Fm1).inter (ht i)) hTail_fut), hTail_real]
  have hpieceSc := ih (B ∩ A₁ ∩ Sᶜ) ((hB_Fm1.inter hA₁_Fm1).inter (ht i).compl)
    (bruss_avoid_succ_of_notMem hB_sub (fun _ h ↦ h.1.1) (fun _ h ↦ h.2))
  let M := max (tailComplProd (fun j ↦ 1 - p j) (m + 2)) (brussOptValue p (m + 1))
  calc
    P.real ((B ∩ A₁) ∩ W)
      = P.real ((B ∩ A₁ ∩ S) ∩ W) + P.real ((B ∩ A₁ ∩ Sᶜ) ∩ W) := by
          rw [hsplit1]
          exact measureReal_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.1.2 h1.1.2)
            ((((ℱ.le m _ hB_meas).inter (ℱ.le (m + 1) _ hA₁_Fm1)).inter hS_amb.compl).inter
              ht.measurableSet_brussWinEvent)
    _ ≤ P.real (B ∩ A₁ ∩ S) * M + P.real (B ∩ A₁ ∩ Sᶜ) * M := add_le_add
        (hpieceS.symm ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) measureReal_nonneg)
        (hpieceSc.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) measureReal_nonneg))
    _ = (P.real ((B ∩ A₁) ∩ S) + P.real ((B ∩ A₁) \ S)) * M := by rw [Set.sdiff_eq]; ring
    _ = P.real (B ∩ A₁) * M := by rw [measureReal_inter_add_sdiff hS_amb]
    _ = P.real B * p i * M := by rw [hBA₁_real]

private lemma measureReal_inter_ind_zero_win_le {n m : ℕ} (hm_lt : m < n) {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) {t : Ω → WithTop ℕ} (ht : IsBrussAdmissible I hI_meas t)
    (hp0 : ∀ j, 0 ≤ ∫ ω, I j ω ∂P) (hp1 : ∀ j, ∫ ω, I j ω ∂P ≤ 1)
    {B : Set Ω} (hB_meas : MeasurableSet[brussFiltration I hI_meas m] B)
    (hB_sub : ∀ ω ∈ B, ∀ k : Fin n, k.val + 1 ≤ m → t ω ≠ ((k.val + 1 : ℕ) : WithTop ℕ))
    (ih : ∀ C : Set Ω, MeasurableSet[brussFiltration I hI_meas (m + 1)] C →
      (∀ ω ∈ C, ∀ j : Fin n, j.val + 1 ≤ m + 1 → t ω ≠ ((j.val + 1 : ℕ) : WithTop ℕ)) →
      P.real (C ∩ brussWinEvent I t) ≤
        P.real C * brussOptValue (fun j ↦ ∫ ω, I j ω ∂P) (m + 1)) :
    let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
    let i : Fin n := ⟨m, hm_lt⟩
    P.real ((B ∩ {ω | I i ω = 0}) ∩ brussWinEvent I t) ≤
      P.real B * (1 - p i) * brussOptValue p (m + 1) := by
  let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
  let ℱ := brussFiltration I hI_meas
  let W := brussWinEvent I t
  let i : Fin n := ⟨m, hm_lt⟩
  let A₀ : Set Ω := {ω | I i ω = 0}
  let S : Set Ω := {ω | t ω = ((m + 1 : ℕ) : WithTop ℕ)}
  have hA₀_comap : MeasurableSet[MeasurableSpace.comap (I i) inferInstance] A₀ :=
    ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hcomap_le : MeasurableSpace.comap (I i) inferInstance ≤ ℱ (m + 1) :=
    le_iSup₂ (f := fun j (_ : j.val + 1 ≤ m + 1) ↦ MeasurableSpace.comap (I j) inferInstance)
      i (le_refl (m + 1))
  have hBA₀_real : P.real (B ∩ A₀) = P.real B * (1 - p i) := by
    have hInd := (indep_comap_brussFiltration hI_meas hI_indep i).symm
    rw [measureReal_inter_of_indepSet (hInd.indepSet_of_measurableSet hB_meas hA₀_comap),
      measureReal_brussIndicator_zero hI_meas hI_ind i]
  have heq0 : (B ∩ A₀) ∩ W = (B ∩ A₀ ∩ Sᶜ) ∩ W := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, A₀, S, W,
      brussWinEvent_def]
    refine ⟨fun ⟨⟨hωB, hI0⟩, ⟨k, htk, hk1, htail⟩⟩ ↦ ⟨⟨⟨hωB, hI0⟩, fun htm ↦ ?_⟩,
      ⟨k, htk, hk1, htail⟩⟩, fun ⟨⟨⟨hωB, hI0⟩, _⟩, hW⟩ ↦ ⟨⟨hωB, hI0⟩, hW⟩⟩
    have hki : k = i := Fin.ext (by
      have heq := htk.symm.trans htm; norm_cast at heq; dsimp [i]; omega)
    exact zero_ne_one (hI0.symm.trans (hki ▸ hk1))
  have hih0 := ih (B ∩ A₀ ∩ Sᶜ)
    (((ℱ.mono (Nat.le_succ m) _ hB_meas).inter (hcomap_le _ hA₀_comap)).inter (ht i).compl)
    (bruss_avoid_succ_of_notMem hB_sub (fun _ h ↦ h.1.1) (fun _ h ↦ h.2))
  calc
    P.real ((B ∩ A₀) ∩ W) = P.real ((B ∩ A₀ ∩ Sᶜ) ∩ W) := by rw [heq0]
    _ ≤ P.real (B ∩ A₀) * brussOptValue p (m + 1) :=
        hih0.trans (mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_left)
          (brussOptValue_nonneg hp0 hp1 hm_lt))
    _ = P.real B * (1 - p i) * brussOptValue p (m + 1) := by rw [hBA₀_real]

private theorem measureReal_inter_brussWinEvent_le_brussOptValue {n : ℕ} {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) {t : Ω → WithTop ℕ} (ht : IsBrussAdmissible I hI_meas t)
    {m : ℕ} (hm : m ≤ n) :
    ∀ B : Set Ω, MeasurableSet[brussFiltration I hI_meas m] B →
      (∀ ω ∈ B, ∀ k : Fin n, k.val + 1 ≤ m → t ω ≠ ((k.val + 1 : ℕ) : WithTop ℕ)) →
      P.real (B ∩ brussWinEvent I t) ≤
        P.real B * brussOptValue (fun j ↦ ∫ ω, I j ω ∂P) m := by
  let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
  let ℱ := brussFiltration I hI_meas
  let W := brussWinEvent I t
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by
    dsimp [p]; rw [integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
    exact measureReal_nonneg
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ by
    dsimp [p]; rw [integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
    exact measureReal_le_one
  have hW_meas : MeasurableSet W := ht.measurableSet_brussWinEvent
  refine backward_induction
    (Q := fun k ↦ ∀ B : Set Ω, MeasurableSet[ℱ k] B →
      (∀ ω ∈ B, ∀ j : Fin n, j.val + 1 ≤ k → t ω ≠ ((j.val + 1 : ℕ) : WithTop ℕ)) →
      P.real (B ∩ W) ≤ P.real B * brussOptValue p k) ?_ ?_ hm
  · intro B _ hB_sub
    have hemp : B ∩ W = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hωB, j, htj, _⟩ ↦
      hB_sub ω hωB j j.isLt htj
    rw [hemp, measureReal_empty, brussOptValue_self, mul_zero]
  · intro m hm_lt ih B hB_meas hB_sub
    let i : Fin n := ⟨m, hm_lt⟩
    let A₁ : Set Ω := {ω | I i ω = 1}
    let A₀ : Set Ω := {ω | I i ω = 0}
    have hbound1 := measureReal_inter_ind_one_win_le hm_lt hI_meas hI_ind hI_indep ht
      hB_meas hB_sub ih
    have hbound0 := measureReal_inter_ind_zero_win_le hm_lt hI_meas hI_ind hI_indep ht
      hp0 hp1 hB_meas hB_sub ih
    have hsplit_B : B ∩ W = ((B ∩ A₁) ∩ W) ∪ ((B ∩ A₀) ∩ W) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, A₁, A₀]
      rcases hI_ind i ω with h | h <;> simp [h]
    have hdisj_BW : Disjoint ((B ∩ A₁) ∩ W) ((B ∩ A₀) ∩ W) :=
      Set.disjoint_left.mpr fun ω h1 h0 ↦ one_ne_zero (h1.1.2.symm.trans h0.1.2)
    calc
      P.real (B ∩ W) = P.real ((B ∩ A₁) ∩ W) + P.real ((B ∩ A₀) ∩ W) := by
        rw [hsplit_B, measureReal_union hdisj_BW
          (((ℱ.le m _ hB_meas).inter ((hI_meas i) (measurableSet_singleton 0))).inter hW_meas)]
      _ ≤ P.real B * p i *
            max (tailComplProd (fun j ↦ 1 - p j) (m + 2)) (brussOptValue p (m + 1)) +
          P.real B * (1 - p i) * brussOptValue p (m + 1) := add_le_add hbound1 hbound0
      _ = P.real B * brussOptValue p m := by rw [brussOptValue_of_lt p hm_lt]; ring

/-- **Optimality upper bound**: every `IsBrussAdmissible` rule `t` has win probability at most
`brussValue p (brussThreshold (brussOdds p))`. -/
theorem measureReal_brussWinEvent_le_brussValue {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    {t : Ω → WithTop ℕ} (ht : IsBrussAdmissible I hI_meas t) :
    P.real (brussWinEvent I t) ≤
      brussValue (fun j ↦ ∫ ω, I j ω ∂P)
        (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) := by
  let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by
    dsimp [p]
    rw [integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
    exact measureReal_nonneg
  have hle := measureReal_inter_brussWinEvent_le_brussOptValue hI_meas hI_ind hI_indep ht
    (Nat.zero_le n) Set.univ MeasurableSet.univ (fun _ _ _ hk ↦ absurd hk (by omega))
  rw [Set.univ_inter, probReal_univ, one_mul,
    brussOptValue_eq_brussValue hn hp0 hp_lt (Nat.zero_le n),
    max_eq_right (one_le_brussThreshold _)] at hle
  exact hle

/-- `brussStoppingTime` at `brussThreshold (brussOdds p)` attains the greatest win probability
over all `IsBrussAdmissible` decision rules. -/
theorem isGreatest_brussWinProb_isBrussAdmissible {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    IsGreatest ((fun t ↦ P.real (brussWinEvent I t)) '' {t | IsBrussAdmissible I hI_meas t})
      (brussValue (fun j ↦ ∫ ω, I j ω ∂P)
        (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) := by
  refine ⟨⟨brussStoppingTime I _,
      IsBrussAdmissible.of_isStoppingTime (isStoppingTime_brussStoppingTime hI_meas _),
      measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt⟩,
    ?_⟩
  rintro y ⟨t, ht, rfl⟩
  exact measureReal_brussWinEvent_le_brussValue hn hI_meas hI_ind hI_indep hp_lt ht

/-- `brussStoppingTime` at `brussThreshold (brussOdds p)` attains the greatest win probability
over all stopping times for `brussFiltration I hI_meas`. -/
theorem isGreatest_brussWinProb {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    IsGreatest
      ((fun t ↦ P.real (brussWinEvent I t)) ''
        {t | IsStoppingTime (brussFiltration I hI_meas) t})
      (brussValue (fun j ↦ ∫ ω, I j ω ∂P)
        (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) := by
  refine ⟨⟨brussStoppingTime I _, isStoppingTime_brussStoppingTime hI_meas _,
      measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt⟩,
    ?_⟩
  rintro y ⟨t, ht, rfl⟩
  exact measureReal_brussWinEvent_le_brussValue hn hI_meas hI_ind hI_indep hp_lt
    (IsBrussAdmissible.of_isStoppingTime ht)

/-- `brussStoppingTime` at `brussThreshold (brussOdds p)` attains the greatest win probability
over all stopping times constrained to `[1, n]`. -/
theorem isGreatest_brussWinProb_bounded {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    IsGreatest
      ((fun t ↦ P.real (brussWinEvent I t)) ''
        {t | IsStoppingTime (brussFiltration I hI_meas) t ∧ (∀ ω, 1 ≤ t ω) ∧ (∀ ω, t ω ≤ n)})
      (brussValue (fun j ↦ ∫ ω, I j ω ∂P)
        (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) := by
  refine ⟨⟨brussStoppingTime I _,
      ⟨isStoppingTime_brussStoppingTime hI_meas _,
        one_le_brussStoppingTime I hn _, brussStoppingTime_le I _⟩,
      measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt⟩,
    ?_⟩
  rintro y ⟨t, ⟨ht, _, _⟩, rfl⟩
  exact measureReal_brussWinEvent_le_brussValue hn hI_meas hI_ind hI_indep hp_lt
    (IsBrussAdmissible.of_isStoppingTime ht)

/-- **Bruss's Odds Theorem**: for independent `{0, 1}`-valued indicators `I : Fin n → Ω → ℝ` with
`n > 0` and `p j = ∫ ω, I j ω ∂P < 1`, the threshold rule `brussStoppingTime I s` at
`s = brussThreshold (brussOdds p)` is a `[1, n]`-bounded stopping time achieving win probability
`brussValue p s` and maximizing win probability over all `IsBrussAdmissible` rules (and in
particular all `brussFiltration I hI_meas`-stopping times). -/
theorem bruss_odds_theorem {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
    let s : ℕ := brussThreshold (brussOdds p)
    let τ : Ω → WithTop ℕ := brussStoppingTime I s
    IsStoppingTime (brussFiltration I hI_meas) τ ∧
      (∀ ω, 1 ≤ τ ω) ∧
      (∀ ω, τ ω ≤ n) ∧
      P.real (brussWinEvent I τ) = brussValue p s ∧
      ∀ t : Ω → WithTop ℕ, IsBrussAdmissible I hI_meas t →
        P.real (brussWinEvent I t) ≤ P.real (brussWinEvent I τ) := by
  intro p s τ
  have hval := measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep
    hp_lt
  refine ⟨isStoppingTime_brussStoppingTime hI_meas s, one_le_brussStoppingTime I hn s,
    brussStoppingTime_le I s, hval, fun t ht ↦ ?_⟩
  rw [hval]
  exact measureReal_brussWinEvent_le_brussValue hn hI_meas hI_ind hI_indep hp_lt ht

/-- **Event-sequence version of Bruss's Odds Theorem**: given mutually independent measurable
events `A : Fin n → Set Ω` (`n > 0`) with `P.real (A j) < 1`, stopping at the first event in `A`
from 1-based threshold `s = brussThreshold (brussOdds (fun j ↦ P.real (A j)))` onward maximizes
the probability of stopping on the last occurring event in `A`. -/
theorem iIndepSet.bruss_odds_theorem {n : ℕ} {A : Fin n → Set Ω}
    (hA_indep : iIndepSet A P) (hn : 0 < n) (hA_meas : ∀ j, MeasurableSet (A j))
    (hp_lt : ∀ j, P.real (A j) < 1) :
    let I : Fin n → Ω → ℝ := fun j ω ↦ (A j).indicator (1 : Ω → ℝ) ω
    let hI_meas : ∀ j, Measurable (I j) := fun j ↦ measurable_one.indicator (hA_meas j)
    let p : Fin n → ℝ := fun j ↦ P.real (A j)
    let s : ℕ := brussThreshold (brussOdds p)
    let τ : Ω → WithTop ℕ := brussStoppingTime I s
    IsStoppingTime (brussFiltration I hI_meas) τ ∧
      (∀ ω, 1 ≤ τ ω) ∧
      (∀ ω, τ ω ≤ n) ∧
      P.real {ω | ∃ k : Fin n, τ ω = ((k.val + 1 : ℕ) : WithTop ℕ) ∧ ω ∈ A k ∧
        ∀ j : Fin n, k < j → ω ∉ A j} = brussValue p s ∧
      ∀ t : Ω → WithTop ℕ, IsBrussAdmissible I hI_meas t →
        P.real {ω | ∃ k : Fin n, t ω = ((k.val + 1 : ℕ) : WithTop ℕ) ∧ ω ∈ A k ∧
          ∀ j : Fin n, k < j → ω ∉ A j} ≤
          P.real {ω | ∃ k : Fin n, τ ω = ((k.val + 1 : ℕ) : WithTop ℕ) ∧ ω ∈ A k ∧
            ∀ j : Fin n, k < j → ω ∉ A j} := by
  intro I hI_meas p s τ
  have hint_eq : (fun j ↦ ∫ ω, I j ω ∂P) = p := funext fun j ↦ by
    simp [I, p, integral_indicator_one (hA_meas j)]
  have hp_lt' : ∀ j, ∫ ω, I j ω ∂P < 1 := fun j ↦ (congrFun hint_eq j).symm ▸ hp_lt j
  have hwin_eq : ∀ t : Ω → WithTop ℕ,
      {ω | ∃ k : Fin n, t ω = ((k.val + 1 : ℕ) : WithTop ℕ) ∧ ω ∈ A k ∧
        ∀ j : Fin n, k < j → ω ∉ A j} = brussWinEvent I t := fun t ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, brussWinEvent_def]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    exact and_congr (by by_cases h : ω ∈ A k <;> simp [I, h])
      (forall₂_congr fun j _ ↦ by by_cases h : ω ∈ A j <;> simp [I, h])
  obtain ⟨hst, h1, hle, hval, hopt⟩ := ProbabilityTheory.bruss_odds_theorem hn hI_meas
    (isBrussIndicator_setIndicator A) hA_indep.iIndepFun_indicator hp_lt'
  simp only [hint_eq] at hst h1 hle hval hopt
  exact ⟨hst, h1, hle, by simpa only [hwin_eq τ] using hval,
    fun t ht ↦ by simpa only [hwin_eq t, hwin_eq τ] using hopt t ht⟩

end Prob

end OddsTheorem

/-! ### Canonical Bernoulli product realization and concrete witnesses -/

section BernoulliRealization

/-- Canonical product probability measure on `Fin n → Bool` with coordinate success probabilities
`p : Fin n → ℝ`. -/
noncomputable def brussBernoulliMeasure {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    Measure (Fin n → Bool) :=
  Measure.pi (fun j ↦ bernoulliMeasure true false ⟨p j, hp j⟩)

/-- Definitional unfolding of `ProbabilityTheory.brussBernoulliMeasure`. -/
theorem brussBernoulliMeasure_def {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    brussBernoulliMeasure p hp = Measure.pi (fun j ↦ bernoulliMeasure true false ⟨p j, hp j⟩) :=
  rfl

/-- `brussBernoulliMeasure p hp` is a probability measure on `Fin n → Bool`. -/
instance isProbabilityMeasure_brussBernoulliMeasure {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) : IsProbabilityMeasure (brussBernoulliMeasure p hp) := by
  rw [brussBernoulliMeasure_def]
  infer_instance

/-- Coordinate indicator random variable `ω ↦ if ω j then 1 else 0` on `Fin n → Bool`. -/
def brussBernoulliInd {n : ℕ} (j : Fin n) (ω : Fin n → Bool) : ℝ :=
  if ω j then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.brussBernoulliInd`. -/
theorem brussBernoulliInd_def {n : ℕ} (j : Fin n) :
    brussBernoulliInd j = fun ω ↦ if ω j then 1 else 0 := rfl

@[simp, grind =]
theorem brussBernoulliInd_apply {n : ℕ} (j : Fin n) (ω : Fin n → Bool) :
    brussBernoulliInd j ω = if ω j then 1 else 0 := rfl

/-- Each coordinate indicator `brussBernoulliInd j` is measurable on `Fin n → Bool`. -/
theorem measurable_brussBernoulliInd {n : ℕ} (j : Fin n) :
    Measurable (brussBernoulliInd (n := n) j) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply j)

/-- The coordinate family `brussBernoulliInd` is `{0, 1}`-valued. -/
theorem isBrussIndicator_brussBernoulliInd {n : ℕ} :
    IsBrussIndicator (brussBernoulliInd (n := n)) := fun j ω ↦ by
  cases h : ω j <;> simp [brussBernoulliInd_apply, h]

/-- The coordinate indicators `brussBernoulliInd` are mutually independent under
`brussBernoulliMeasure p hp`. -/
theorem iIndepFun_brussBernoulliInd {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    iIndepFun (brussBernoulliInd (n := n)) (brussBernoulliMeasure p hp) := by
  rw [brussBernoulliMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin n) (b : Bool) ↦ if b then (1 : ℝ) else 0)
    (fun _ ↦ (Measurable.of_discrete).aemeasurable)

/-- Under `brussBernoulliMeasure p hp`, the `j`-th coordinate hits `1` with probability `p j`. -/
theorem measureReal_brussBernoulliInd_eq {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (j : Fin n) :
    (brussBernoulliMeasure p hp).real {ω | brussBernoulliInd j ω = 1} = p j := by
  have hset : {ω : Fin n → Bool | brussBernoulliInd j ω = 1} =
      (fun ω : Fin n → Bool ↦ ω j) ⁻¹' ({true} : Set Bool) := by
    ext ω; cases h : ω j <;> simp [brussBernoulliInd_apply, h]
  rw [brussBernoulliMeasure_def, hset, Measure.real,
    ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton true),
    (measurePreserving_eval (fun j ↦ bernoulliMeasure true false ⟨p j, hp j⟩) j).map_eq,
    ← Measure.real, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp)]

/-- Under `brussBernoulliMeasure p hp`, the expectation of `brussBernoulliInd j` equals `p j`. -/
theorem integral_brussBernoulliInd_eq {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (j : Fin n) :
    ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp = p j := by
  rw [integral_brussIndicator_eq_measureReal measurable_brussBernoulliInd
      isBrussIndicator_brussBernoulliInd j,
    measureReal_brussBernoulliInd_eq p hp j]

private lemma brussBernoulli_win_eq_value {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hp_lt : ∀ j, p j < 1) {l : ℕ} (hl : l ≤ n) :
    (brussBernoulliMeasure p hp).real
        (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd l)) =
      brussValue p l := by
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]; exact hp_lt j
  rw [measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
    isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt hl]
  congr 1; funext j; exact integral_brussBernoulliInd_eq p hp j

private lemma brussBernoulli_win_fin_three (p : Fin 3 → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hp_lt : ∀ j, p j < 1) {l : ℕ} (hl : l ≤ 3) :
    (brussBernoulliMeasure p hp).real
        (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd l)) =
      (∏ j : Fin 3, if l ≤ j.val + 1 then 1 - p j else 1) *
        (∑ j : Fin 3, if l ≤ j.val + 1 then p j / (1 - p j) else 0) := by
  rw [brussBernoulli_win_eq_value p hp hp_lt hl, brussValue_def, tailComplProd_def, oddsTailSum_def]
  simp only [brussOdds_apply]

/-- Non-vacuity and strict-threshold witness on `Fin 3 → Bool`: for `p = ![1 / 2, 1 / 2, 1 / 3]`,
the optimal threshold is `s = 2` with win probability `1 / 2`, strictly beating stopping from `1`
(`5 / 12`) and stopping from `3` (`1 / 3`). -/
theorem exists_bruss_threshold_two_beats_one_fin_three :
    ∃ (P : Measure (Fin 3 → Bool)) (p : Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      p = ![1 / 2, 1 / 2, 1 / 3] ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      brussThreshold (brussOdds p) = 2 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 2)) = 1 / 2 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 1)) = 5 / 12 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 3)) = 1 / 3 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 1)) <
        P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 2)) := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 3]
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by fin_cases j <;> constructor <;> norm_num [p]
  have hp_lt : ∀ j, p j < 1 := fun j ↦ by fin_cases j <;> norm_num [p]
  have hr : ∀ j, 0 ≤ brussOdds p j := fun j ↦ brussOdds_nonneg (hp j).1 (hp j).2
  have hthr : brussThreshold (brussOdds p) = 2 := (brussThreshold_eq_iff hr (by norm_num)
    (by norm_num)).2 (Or.inr ⟨by rw [oddsTailSum_def, Fin.sum_univ_three]; norm_num [p],
      by rw [oddsTailSum_def, Fin.sum_univ_three]; norm_num [p]⟩)
  refine ⟨brussBernoulliMeasure p hp, p, inferInstance, rfl, integral_brussBernoulliInd_eq p hp,
    hthr, ?_, ?_, ?_, ?_⟩ <;>
    simp only [brussBernoulli_win_fin_three p hp hp_lt (by norm_num : 1 ≤ 3),
      brussBernoulli_win_fin_three p hp hp_lt (by norm_num : 2 ≤ 3),
      brussBernoulli_win_fin_three p hp hp_lt (by norm_num : 3 ≤ 3),
      Fin.prod_univ_three, Fin.sum_univ_three] <;> norm_num [p]

/-- Concrete unequal-probability witness on `Fin 3 → Bool`: for `p = ![1 / 2, 1 / 3, 1 / 4]`,
the odds are `(1, 1 / 2, 1 / 3)`, giving threshold `s = 1` and optimal win probability
`11 / 24 > 5 / 12`. -/
theorem exists_bruss_unequal_probs_fin_three :
    ∃ (P : Measure (Fin 3 → Bool)) (p : Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      p = ![1 / 2, 1 / 3, 1 / 4] ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      brussThreshold (brussOdds p) = 1 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 1)) = 11 / 24 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 2)) = 5 / 12 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 2)) <
        P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 1)) := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 4]
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by fin_cases j <;> constructor <;> norm_num [p]
  have hp_lt : ∀ j, p j < 1 := fun j ↦ by fin_cases j <;> norm_num [p]
  have hr : ∀ j, 0 ≤ brussOdds p j := fun j ↦ brussOdds_nonneg (hp j).1 (hp j).2
  have hthr : brussThreshold (brussOdds p) = 1 := (brussThreshold_eq_iff hr (by norm_num)
    (by norm_num)).2 (Or.inr ⟨by rw [oddsTailSum_one, Fin.sum_univ_three]; norm_num [p],
      by rw [oddsTailSum_def, Fin.sum_univ_three]; norm_num [p]⟩)
  refine ⟨brussBernoulliMeasure p hp, p, inferInstance, rfl, integral_brussBernoulliInd_eq p hp,
    hthr, ?_, ?_, ?_⟩ <;>
    simp only [brussBernoulli_win_fin_three p hp hp_lt (by norm_num : 1 ≤ 3),
      brussBernoulli_win_fin_three p hp hp_lt (by norm_num : 2 ≤ 3),
      Fin.prod_univ_three, Fin.sum_univ_three] <;> norm_num [p]

/-- Sharpness witness for `hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1`: on `Fin 2 → Bool` with `p = ![1, 0]`,
`brussOdds p = 0` (by `1 / 0 = 0`), so `brussValue p 1 = 0`, whereas stopping at `1` wins with
probability `1`. -/
theorem exists_bruss_unit_prob_sharpness :
    ∃ (P : Measure (Fin 2 → Bool)) (p : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      p = ![1, 0] ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      brussValue p 1 = 0 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 1)) = 1 := by
  let p : Fin 2 → ℝ := ![1, 0]
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by fin_cases j <;> constructor <;> norm_num [p]
  let P := brussBernoulliMeasure p hp
  have hval : brussValue p 1 = 0 := by
    rw [brussValue_def, tailComplProd_one, Fin.prod_univ_two]; norm_num [p]
  have hsub : {ω : Fin 2 → Bool | brussBernoulliInd 0 ω = 1} ∩
      {ω : Fin 2 → Bool | brussBernoulliInd 1 ω = 0} ⊆
      brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 1) := by
    intro ω ⟨h0, h1⟩
    rw [brussWinEvent_brussStoppingTime_eq isBrussIndicator_brussBernoulliInd (by norm_num)]
    exact ⟨0, by norm_num, h0, fun j _ hj ↦ by fin_cases j <;> [exact absurd rfl hj; exact h1]⟩
  have hmeas_inter :
      P ({ω : Fin 2 → Bool | brussBernoulliInd 0 ω = 1} ∩
          {ω : Fin 2 → Bool | brussBernoulliInd 1 ω = 0}) =
        P {ω : Fin 2 → Bool | brussBernoulliInd 0 ω = 1} *
          P {ω : Fin 2 → Bool | brussBernoulliInd 1 ω = 0} :=
    ((iIndepFun_brussBernoulliInd p hp).indepFun (by decide : (0 : Fin 2) ≠ 1)).meas_inter
      ⟨{1}, measurableSet_singleton 1, rfl⟩ ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hprob1 : P.real ({ω : Fin 2 → Bool | brussBernoulliInd 0 ω = 1} ∩
      {ω : Fin 2 → Bool | brussBernoulliInd 1 ω = 0}) = 1 := by
    rw [Measure.real, hmeas_inter, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      measureReal_brussBernoulliInd_eq p hp 0,
      measureReal_brussIndicator_zero measurable_brussBernoulliInd
        isBrussIndicator_brussBernoulliInd 1,
      integral_brussBernoulliInd_eq p hp 1]
    norm_num [p]
  have hreal : P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd 1)) =
      1 :=
    le_antisymm measureReal_le_one (hprob1 ▸ measureReal_mono hsub)
  exact ⟨P, p, inferInstance, rfl, integral_brussBernoulliInd_eq p hp, hval, hreal⟩

end BernoulliRealization

end ProbabilityTheory
