module

public import PaperLib.Probability.Distributions.Benford.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Leading-Digit Benford Distributions and Mean Absolute Deviation

Discrete leading-digit Benford probability distributions
(`PaperLib.ProbabilityTheory.benfordDigitProb`, `PaperLib.ProbabilityTheory.benfordBaseDigitDist`,
`PaperLib.ProbabilityTheory.benfordFirstDigit`, `PaperLib.ProbabilityTheory.benfordFirstDigitPMF`),
their exact bridge to the continuous Benford measure `PaperLib.ProbabilityTheory.benfordMeasure`,
the Benford Mean Absolute Deviation statistic (`PaperLib.ProbabilityTheory.benfordMAD`) and its
sharp upper bound over the probability simplex, and Nigrini's conformity classification predicates
(`PaperLib.ProbabilityTheory.IsBenfordClose`, `PaperLib.ProbabilityTheory.IsBenfordAcceptable`,
`PaperLib.ProbabilityTheory.IsBenfordMarginal`,
`PaperLib.ProbabilityTheory.IsBenfordNonconforming`).

## Main declarations

- `PaperLib.ProbabilityTheory.benfordDigitProb`: base-$b$ leading-digit probability
  $\log_b(1 + j^{-1})$, with strict antitonicity on $j \ge 1$, telescoping sum
  `PaperLib.ProbabilityTheory.sum_benfordDigitProb_Icc`, and continuous measure bridge
  `PaperLib.ProbabilityTheory.benfordMeasure_real_Ico_nat`.
- `PaperLib.ProbabilityTheory.benfordBaseDigitDist`,
  `PaperLib.ProbabilityTheory.isProbDist_benfordBaseDigitDist`:
  discrete first-digit probability distribution on $\mathrm{Fin}\,(b - 1)$ for any integer base
  $b \ge 2$.
- `PaperLib.ProbabilityTheory.benfordFirstDigit`,
  `PaperLib.ProbabilityTheory.benfordFirstDigitPMF`,
  `PaperLib.ProbabilityTheory.isProbDist_benfordFirstDigit`,
  `PaperLib.ProbabilityTheory.benfordFirstDigit_strictAnti`:
  standard base-$10$ first-digit Benford distribution on $\mathrm{Fin}\,9$, together with
  high-precision decimal brackets for $B_1 = \log_{10} 2$ and $B_9 = \log_{10}(10/9)$.
- `PaperLib.ProbabilityTheory.benfordMAD`,
  `PaperLib.ProbabilityTheory.benfordMAD_eq_two_ninths_mul_finTvDist`,
  `PaperLib.ProbabilityTheory.benfordMAD_pi_single`,
  `PaperLib.ProbabilityTheory.benfordMAD_le_of_isProbDist`:
  Benford Mean Absolute Deviation on $\mathrm{Fin}\,9$, its factor-$2/9$ identity with total
  variation distance, the exact point-mass formula $\frac{2(1 - B_{j_0})}{9}$, and the sharp
  simplex upper bound $\frac{2(1 - B_9)}{9}$.
- `PaperLib.ProbabilityTheory.IsBenfordClose`,
  `PaperLib.ProbabilityTheory.IsBenfordAcceptable`,
  `PaperLib.ProbabilityTheory.IsBenfordMarginal`,
  `PaperLib.ProbabilityTheory.IsBenfordNonconforming`,
  `PaperLib.ProbabilityTheory.benfordConformity_exhaustive`,
  `PaperLib.ProbabilityTheory.benfordConformity_pairwise_disjoint`: Nigrini conformity ranges
  ($< 0.006$, $[0.006, 0.012)$, $[0.012, 0.015)$, $\ge 0.015$) forming a partition with concrete
  witnesses.

## References

* Roy Cerqueti, Marco Ventura, *Manipulation testing based on Benford's Law for discrete
  scores*, arXiv:2607.13564 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Finset
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ]

/-! ### General Base-`b` Leading-Digit Probabilities -/

section DigitProb

/-- The base-$b$ leading-digit Benford probability $\log_b(1 + j^{-1})$ for digit $j \in \mathbb{N}$
(equal to $0$ at $j = 0$ by totalization of `0⁻¹`). -/
@[expose] noncomputable def benfordDigitProb (b : ℝ) (j : ℕ) : ℝ :=
  Real.logb b (1 + (j : ℝ)⁻¹)

theorem benfordDigitProb_def (b : ℝ) (j : ℕ) :
    benfordDigitProb b j = Real.logb b (1 + (j : ℝ)⁻¹) :=
  rfl

@[simp, grind =]
theorem benfordDigitProb_apply (b : ℝ) (j : ℕ) :
    benfordDigitProb b j = Real.logb b (1 + (j : ℝ)⁻¹) :=
  rfl

theorem benfordDigitProb_zero (b : ℝ) : benfordDigitProb b 0 = 0 := by
  simp

/-- Quotient form $\log_b\bigl((j + 1) / j\bigr)$ for $j \neq 0$. -/
theorem benfordDigitProb_eq_logb_div {b : ℝ} {j : ℕ} (hj : j ≠ 0) :
    benfordDigitProb b j = Real.logb b (((j : ℝ) + 1) / (j : ℝ)) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  rw [benfordDigitProb_apply]
  congr 1
  field_simp

/-- Difference-of-logarithms form $\log_b(j + 1) - \log_b j$ for $j \neq 0$. -/
theorem benfordDigitProb_eq_sub_logb {b : ℝ} {j : ℕ} (hj : j ≠ 0) :
    benfordDigitProb b j = Real.logb b ((j : ℝ) + 1) - Real.logb b (j : ℝ) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  rw [benfordDigitProb_eq_logb_div hj, Real.logb_div (by linarith) hjpos.ne']

/-- For $b > 1$ and $j > 0$, `benfordDigitProb b j` is strictly positive. -/
theorem benfordDigitProb_pos {b : ℝ} (hb : 1 < b) {j : ℕ} (hj : 0 < j) :
    0 < benfordDigitProb b j := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [benfordDigitProb_apply]
  exact Real.logb_pos hb (by linarith [inv_pos.mpr hjpos])

/-- For $b > 1$, `benfordDigitProb b` is strictly decreasing on
$\{j \in \mathbb{N} \mid 0 < j\}$. -/
theorem benfordDigitProb_strictAntiOn {b : ℝ} (hb : 1 < b) :
    StrictAntiOn (benfordDigitProb b) {j : ℕ | 0 < j} := by
  intro i hi j hj hij
  have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [benfordDigitProb_apply, benfordDigitProb_apply]
  refine Real.logb_lt_logb hb (by positivity) ?_
  linarith [inv_strictAnti₀ hipos hij_real]

/-- Telescoping partial sum: $\sum_{j=1}^n \log_b(1 + j^{-1}) = \log_b(n + 1)$. -/
theorem sum_benfordDigitProb_Icc (b : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, benfordDigitProb b j = Real.logb b ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih,
      benfordDigitProb_eq_sub_logb (Nat.succ_ne_zero n)]
    push_cast
    ring

/-- Measure bridge: for $b > 1$ and $0 < j$ with $j + 1 \le b$, the continuous Benford measure
`benfordMeasure b` assigns mass `benfordDigitProb b j` to $[j, j + 1)$. -/
theorem benfordMeasure_real_Ico_nat {b : ℝ} (hb : 1 < b) {j : ℕ} (hj : 0 < j)
    (hjb : (j : ℝ) + 1 ≤ b) :
    (benfordMeasure b).real (Set.Ico (j : ℝ) ((j : ℝ) + 1)) = benfordDigitProb b j := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_le : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hunion : Set.Ico (1 : ℝ) (j : ℝ) ∪ Set.Ico (j : ℝ) ((j : ℝ) + 1) =
      Set.Ico 1 ((j : ℝ) + 1) := Set.Ico_union_Ico_eq_Ico hj1 hj_le
  have hdisj : Disjoint (Set.Ico (1 : ℝ) (j : ℝ)) (Set.Ico (j : ℝ) ((j : ℝ) + 1)) :=
    Set.Ico_disjoint_Ico_same
  have hmeas := measure_union hdisj measurableSet_Ico (μ := benfordMeasure b)
  rw [hunion, benfordMeasure_apply_Ico hb (by linarith) hjb,
    benfordMeasure_apply_Ico hb hj1 (hj_le.trans hjb)] at hmeas
  have hreal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal (Real.logb_nonneg hb (by linarith)),
    ENNReal.toReal_ofReal (Real.logb_nonneg hb hj1)] at hreal
  rw [benfordDigitProb_eq_sub_logb hj.ne']
  exact eq_sub_of_add_eq' hreal.symm

end DigitProb

/-! ### Base-`b` and Standard Base-10 First-Digit Distributions -/

section BaseAndDecimalDistributions

/-- The discrete leading-digit distribution on $\mathrm{Fin}\,(b - 1)$ for integer base
$b \ge 2$, assigning probability $\log_b\bigl(1 + (j + 1)^{-1}\bigr)$ to digit $j + 1$. -/
@[expose] noncomputable def benfordBaseDigitDist (b : ℕ) (j : Fin (b - 1)) : ℝ :=
  benfordDigitProb (b : ℝ) (j.val + 1)

theorem benfordBaseDigitDist_def (b : ℕ) (j : Fin (b - 1)) :
    benfordBaseDigitDist b j = benfordDigitProb (b : ℝ) (j.val + 1) :=
  rfl

@[simp, grind =]
theorem benfordBaseDigitDist_apply (b : ℕ) (j : Fin (b - 1)) :
    benfordBaseDigitDist b j = benfordDigitProb (b : ℝ) (j.val + 1) :=
  rfl

/-- Positivity of every digit probability in `benfordBaseDigitDist b` for $b \ge 2$. -/
theorem benfordBaseDigitDist_pos {b : ℕ} (hb : 1 < b) (j : Fin (b - 1)) :
    0 < benfordBaseDigitDist b j :=
  benfordDigitProb_pos (by exact_mod_cast hb) (Nat.succ_pos j.val)

/-- Strict antitonicity of `benfordBaseDigitDist b` in the leading digit for $b \ge 2$. -/
theorem benfordBaseDigitDist_strictAnti {b : ℕ} (hb : 1 < b) :
    StrictAnti (benfordBaseDigitDist b) := by
  intro i j hij
  exact benfordDigitProb_strictAntiOn (by exact_mod_cast hb) (Nat.succ_pos i.val)
    (Nat.succ_pos j.val) (Nat.succ_lt_succ hij)

/-- Total mass of `benfordBaseDigitDist b` equals $1$ for every integer base $b \ge 2$. -/
theorem sum_benfordBaseDigitDist {b : ℕ} (hb : 1 < b) :
    ∑ j : Fin (b - 1), benfordBaseDigitDist b j = 1 := by
  have hb1 : 1 ≤ b := hb.le
  have hcast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
    rw [Nat.cast_sub hb1]
    ring
  have hsum :
      ∑ j : Fin (b - 1), benfordBaseDigitDist b j =
        ∑ k ∈ Finset.range (b - 1), benfordDigitProb (b : ℝ) (k + 1) := by
    simpa [benfordBaseDigitDist_apply] using
      Fin.sum_univ_eq_sum_range (fun k ↦ benfordDigitProb (b : ℝ) (k + 1)) (b - 1)
  rw [hsum, ← sum_Icc_one_eq_sum_range, sum_benfordDigitProb_Icc, hcast]
  exact Real.logb_self_eq_one (by exact_mod_cast hb)

/-- For every integer base $b \ge 2$, `benfordBaseDigitDist b` is a valid probability distribution
on $\mathrm{Fin}\,(b - 1)$. -/
theorem isProbDist_benfordBaseDigitDist {b : ℕ} (hb : 1 < b) :
    IsProbDist (benfordBaseDigitDist b) :=
  ⟨fun j ↦ (benfordBaseDigitDist_pos hb j).le, sum_benfordBaseDigitDist hb⟩

/-- Standard base-$10$ Benford leading-digit distribution $B_1, \dots, B_9$ indexed by
`j : Fin 9` ($B_{j+1} = \log_{10}(1 + (j + 1)^{-1})$). -/
@[expose] noncomputable def benfordFirstDigit (j : Fin 9) : ℝ :=
  benfordDigitProb 10 (j.val + 1)

theorem benfordFirstDigit_def (j : Fin 9) :
    benfordFirstDigit j = benfordDigitProb 10 (j.val + 1) :=
  rfl

@[simp, grind =]
theorem benfordFirstDigit_apply (j : Fin 9) :
    benfordFirstDigit j = benfordDigitProb 10 (j.val + 1) :=
  rfl

/-- Explicit logarithmic formula `benfordFirstDigit j = Real.logb 10 (1 + ((j : ℝ) + 1)⁻¹)`. -/
theorem benfordFirstDigit_eq_logb (j : Fin 9) :
    benfordFirstDigit j = Real.logb 10 (1 + ((j.val : ℝ) + 1)⁻¹) := by
  simp [benfordDigitProb_apply]

/-- Strict positivity of every base-$10$ Benford leading-digit probability. -/
theorem benfordFirstDigit_pos (j : Fin 9) : 0 < benfordFirstDigit j :=
  benfordDigitProb_pos (by norm_num) (Nat.succ_pos j.val)

/-- Strict antitonicity $B_1 > B_2 > \dots > B_9$ of the base-$10$ Benford distribution. -/
theorem benfordFirstDigit_strictAnti : StrictAnti benfordFirstDigit := by
  intro i j hij
  exact benfordDigitProb_strictAntiOn (by norm_num) (Nat.succ_pos i.val) (Nat.succ_pos j.val)
    (Nat.succ_lt_succ hij)

/-- Unit sum $\sum_{j=0}^8 B_{j+1} = 1$ of the base-$10$ Benford first-digit distribution. -/
theorem sum_benfordFirstDigit : ∑ j : Fin 9, benfordFirstDigit j = 1 := by
  simpa using sum_benfordBaseDigitDist (b := 10) (by norm_num)

/-- `benfordFirstDigit` is a valid probability distribution on $\mathrm{Fin}\,9$. -/
theorem isProbDist_benfordFirstDigit : IsProbDist benfordFirstDigit :=
  ⟨fun j ↦ (benfordFirstDigit_pos j).le, sum_benfordFirstDigit⟩

/-- Every base-$10$ Benford digit probability is strictly less than $1$. -/
theorem benfordFirstDigit_lt_one (j : Fin 9) : benfordFirstDigit j < 1 := by
  have hle : benfordFirstDigit j ≤ benfordFirstDigit 0 :=
    benfordFirstDigit_strictAnti.antitone (Fin.zero_le j)
  have hlt : benfordFirstDigit 0 < 1 := by
    rw [benfordFirstDigit_eq_logb]
    refine (Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)).trans_eq
      (Real.logb_self_eq_one (by norm_num))
  exact hle.trans_lt hlt

/-- Bundled `PMF (Fin 9)` for the standard base-$10$ Benford first-digit distribution. -/
@[expose] noncomputable def benfordFirstDigitPMF : PMF (Fin 9) :=
  isProbDist_benfordFirstDigit.toPMF

theorem benfordFirstDigitPMF_def :
    benfordFirstDigitPMF = isProbDist_benfordFirstDigit.toPMF :=
  rfl

@[simp, grind =]
theorem benfordFirstDigitPMF_apply (j : Fin 9) :
    benfordFirstDigitPMF j = ENNReal.ofReal (benfordFirstDigit j) :=
  rfl

private lemma log_ten_bounds :
    (23025850924 : ℝ) / 10000000000 < Real.log 10 ∧
      Real.log 10 < (23025850935 : ℝ) / 10000000000 := by
  rw [Real.log_ten_eq]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩

/-- Lower decimal bound $B_1 = \log_{10} 2 > 0.30102999$. -/
theorem benfordFirstDigit_zero_gt : (30102999 : ℝ) / 100000000 < benfordFirstDigit 0 := by
  rw [benfordFirstDigit_eq_logb, Real.logb]
  have h12 : (1 + (((0 : Fin 9).val : ℝ) + 1)⁻¹) = 2 := by norm_num
  rw [h12]
  obtain ⟨_, hlog10_hi⟩ := log_ten_bounds
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog10_pos]
  nlinarith [Real.log_two_gt_d9]

/-- Upper decimal bound $B_1 = \log_{10} 2 < 0.30103$. -/
theorem benfordFirstDigit_zero_lt : benfordFirstDigit 0 < (30103 : ℝ) / 100000 := by
  rw [benfordFirstDigit_eq_logb, Real.logb]
  have h12 : (1 + (((0 : Fin 9).val : ℝ) + 1)⁻¹) = 2 := by norm_num
  rw [h12]
  obtain ⟨hlog10_lo, _⟩ := log_ten_bounds
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog10_pos]
  nlinarith [Real.log_two_lt_d9]

/-- Lower decimal bound $B_9 = \log_{10}(10/9) > 0.0457574$. -/
theorem benfordFirstDigit_eight_gt : (457574 : ℝ) / 10000000 < benfordFirstDigit 8 := by
  rw [benfordFirstDigit_eq_logb]
  have h10_9 : (1 + (((8 : Fin 9).val : ℝ) + 1)⁻¹) = 10 / 9 := by norm_num
  rw [h10_9, Real.logb, Real.log_div (by norm_num) (by norm_num)]
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨_, hlog10_hi⟩ := log_ten_bounds
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog10_pos]
  nlinarith [Real.log_three_lt_d9, hlog10_hi]

/-- Upper decimal bound $B_9 = \log_{10}(10/9) < 0.0457575$. -/
theorem benfordFirstDigit_eight_lt : benfordFirstDigit 8 < (457575 : ℝ) / 10000000 := by
  rw [benfordFirstDigit_eq_logb]
  have h10_9 : (1 + (((8 : Fin 9).val : ℝ) + 1)⁻¹) = 10 / 9 := by norm_num
  rw [h10_9, Real.logb, Real.log_div (by norm_num) (by norm_num)]
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hlog10_lo, _⟩ := log_ten_bounds
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog10_pos]
  nlinarith [Real.log_three_gt_d9, hlog10_lo]

end BaseAndDecimalDistributions

/-! ### Benford Mean Absolute Deviation (`benfordMAD`) and Simplex Bounds -/

section BenfordMAD

/-- Benford Mean Absolute Deviation $\mathrm{MAD}(p) = \frac{1}{9} \sum_{j=0}^8 |p_j - B_{j+1}|$
for a $9$-bin distribution `p : Fin 9 → ℝ` against `benfordFirstDigit`. -/
@[expose] noncomputable def benfordMAD (p : Fin 9 → ℝ) : ℝ :=
  PaperLib.Statistics.sampleMAEOn Finset.univ p benfordFirstDigit

theorem benfordMAD_def (p : Fin 9 → ℝ) :
    benfordMAD p = PaperLib.Statistics.sampleMAEOn Finset.univ p benfordFirstDigit :=
  rfl

@[simp, grind =]
theorem benfordMAD_apply (p : Fin 9 → ℝ) :
    benfordMAD p = (∑ j : Fin 9, |p j - benfordFirstDigit j|) / 9 := by
  simp [benfordMAD_def]

/-- Nonnegativity of `benfordMAD`. -/
theorem benfordMAD_nonneg (p : Fin 9 → ℝ) : 0 ≤ benfordMAD p :=
  PaperLib.Statistics.sampleMAEOn_nonneg Finset.univ p benfordFirstDigit

/-- Exact zero characterization: `benfordMAD p = 0` iff `p = benfordFirstDigit`. -/
theorem benfordMAD_eq_zero_iff (p : Fin 9 → ℝ) :
    benfordMAD p = 0 ↔ p = benfordFirstDigit := by
  rw [benfordMAD_def, PaperLib.Statistics.sampleMAEOn_eq_zero_iff Finset.univ_nonempty]
  simp [funext_iff]

/-- Exact total-variation identity: `benfordMAD p = (2 / 9) * finTvDist p benfordFirstDigit`. -/
theorem benfordMAD_eq_two_ninths_mul_finTvDist (p : Fin 9 → ℝ) :
    benfordMAD p = (2 / 9 : ℝ) * finTvDist p benfordFirstDigit := by
  rw [benfordMAD_apply, finTvDist_apply]
  ring

/-- Point-mass MAD formula: for any Dirac unit vector `Pi.single j₀ (1 : ℝ)`
($j_0 \in \mathrm{Fin}\,9$), `benfordMAD (Pi.single j₀ 1) = 2 * (1 - benfordFirstDigit j₀) / 9`. -/
theorem benfordMAD_pi_single (j₀ : Fin 9) :
    benfordMAD (Pi.single j₀ (1 : ℝ)) = 2 * (1 - benfordFirstDigit j₀) / 9 := by
  rw [benfordMAD_apply]
  let e : Fin 9 → ℝ := Pi.single j₀ (1 : ℝ)
  change (∑ j : Fin 9, |e j - benfordFirstDigit j|) / 9 = 2 * (1 - benfordFirstDigit j₀) / 9
  congr 1
  have hsplit :
      ∑ j : Fin 9, |e j - benfordFirstDigit j| =
        |e j₀ - benfordFirstDigit j₀| +
          ∑ j ∈ Finset.univ.erase j₀, |e j - benfordFirstDigit j| :=
    (Finset.add_sum_erase (s := Finset.univ)
      (f := fun j : Fin 9 ↦ |e j - benfordFirstDigit j|) (Finset.mem_univ j₀)).symm
  have he0 : e j₀ = 1 := by simp [e]
  have hdiag : |e j₀ - benfordFirstDigit j₀| = 1 - benfordFirstDigit j₀ := by
    rw [he0, abs_of_pos (sub_pos.mpr (benfordFirstDigit_lt_one j₀))]
  have hoff :
      ∑ j ∈ Finset.univ.erase j₀, |e j - benfordFirstDigit j| =
        ∑ j ∈ Finset.univ.erase j₀, benfordFirstDigit j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hej : e j = 0 := by simp [e, Finset.ne_of_mem_erase hj]
    rw [hej, zero_sub, abs_neg, abs_of_pos (benfordFirstDigit_pos j)]
  have hrest :
      benfordFirstDigit j₀ + ∑ j ∈ Finset.univ.erase j₀, benfordFirstDigit j = 1 := by
    rw [Finset.add_sum_erase (s := Finset.univ) (f := benfordFirstDigit) (Finset.mem_univ j₀),
      sum_benfordFirstDigit]
  rw [hsplit, hdiag, hoff]
  linarith

private lemma abs_sub_eq_add_sub_two_mul_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
    ring

/-- Sharp simplex upper bound: for every probability distribution `p` on $\mathrm{Fin}\,9$,
`benfordMAD p ≤ 2 * (1 - benfordFirstDigit 8) / 9`, with equality at the Dirac mass on digit $9$. -/
theorem benfordMAD_le_of_isProbDist {p : Fin 9 → ℝ} (hp : IsProbDist p) :
    benfordMAD p ≤ 2 * (1 - benfordFirstDigit 8) / 9 := by
  rw [benfordMAD_apply]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hsum_abs :
      ∑ j : Fin 9, |p j - benfordFirstDigit j| =
        2 - 2 * ∑ j : Fin 9, min (p j) (benfordFirstDigit j) := by
    simp_rw [abs_sub_eq_add_sub_two_mul_min, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hp.sum_eq_one, sum_benfordFirstDigit, ← Finset.mul_sum]
    ring
  have hmin_ge :
      benfordFirstDigit 8 ≤ ∑ j : Fin 9, min (p j) (benfordFirstDigit j) := by
    calc
      benfordFirstDigit 8
        = (∑ j : Fin 9, p j) * benfordFirstDigit 8 := by rw [hp.sum_eq_one, one_mul]
      _ = ∑ j : Fin 9, p j * benfordFirstDigit 8 := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin 9, min (p j) (benfordFirstDigit j) := by
        refine Finset.sum_le_sum fun j _ ↦ le_min ?_ ?_
        · exact mul_le_of_le_one_right (hp.nonneg j) (benfordFirstDigit_lt_one 8).le
        · have hb8j : benfordFirstDigit 8 ≤ benfordFirstDigit j :=
            benfordFirstDigit_strictAnti.antitone (Fin.le_last j)
          exact (mul_le_of_le_one_left (benfordFirstDigit_pos 8).le (hp.le_one j)).trans hb8j
  linarith

/-- Point-mass lower bound at leading digit $1$:
$\mathrm{MAD}(\mathbf{e}_1) = \frac{2(1 - \log_{10} 2)}{9} > 0.155326$. -/
theorem benfordMAD_pi_single_zero_gt :
    (155326 : ℝ) / 1000000 < benfordMAD (Pi.single 0 (1 : ℝ)) := by
  rw [benfordMAD_pi_single]
  linarith [benfordFirstDigit_zero_lt]

/-- Point-mass upper bound at leading digit $1$:
$\mathrm{MAD}(\mathbf{e}_1) = \frac{2(1 - \log_{10} 2)}{9} < 0.155327$. -/
theorem benfordMAD_pi_single_zero_lt :
    benfordMAD (Pi.single 0 (1 : ℝ)) < (155327 : ℝ) / 1000000 := by
  rw [benfordMAD_pi_single]
  linarith [benfordFirstDigit_zero_gt]

end BenfordMAD

/-! ### Nigrini Conformity Classification -/

section NigriniConformity

/-- Nigrini's close conformity criterion: $\mathrm{MAD}(p) < 0.006$. -/
@[expose] def IsBenfordClose (p : Fin 9 → ℝ) : Prop :=
  benfordMAD p < 6 / 1000

theorem isBenfordClose_def (p : Fin 9 → ℝ) :
    IsBenfordClose p = (benfordMAD p < 6 / 1000) :=
  rfl

@[simp, grind =]
theorem isBenfordClose_iff {p : Fin 9 → ℝ} :
    IsBenfordClose p ↔ benfordMAD p < 6 / 1000 :=
  Iff.rfl

/-- Nigrini's acceptable conformity criterion: $0.006 \le \mathrm{MAD}(p) < 0.012$. -/
@[expose] def IsBenfordAcceptable (p : Fin 9 → ℝ) : Prop :=
  6 / 1000 ≤ benfordMAD p ∧ benfordMAD p < 12 / 1000

theorem isBenfordAcceptable_def (p : Fin 9 → ℝ) :
    IsBenfordAcceptable p = (6 / 1000 ≤ benfordMAD p ∧ benfordMAD p < 12 / 1000) :=
  rfl

@[simp, grind =]
theorem isBenfordAcceptable_iff {p : Fin 9 → ℝ} :
    IsBenfordAcceptable p ↔ 6 / 1000 ≤ benfordMAD p ∧ benfordMAD p < 12 / 1000 :=
  Iff.rfl

/-- Nigrini's marginally acceptable conformity criterion: $0.012 \le \mathrm{MAD}(p) < 0.015$. -/
@[expose] def IsBenfordMarginal (p : Fin 9 → ℝ) : Prop :=
  12 / 1000 ≤ benfordMAD p ∧ benfordMAD p < 15 / 1000

theorem isBenfordMarginal_def (p : Fin 9 → ℝ) :
    IsBenfordMarginal p = (12 / 1000 ≤ benfordMAD p ∧ benfordMAD p < 15 / 1000) :=
  rfl

@[simp, grind =]
theorem isBenfordMarginal_iff {p : Fin 9 → ℝ} :
    IsBenfordMarginal p ↔ 12 / 1000 ≤ benfordMAD p ∧ benfordMAD p < 15 / 1000 :=
  Iff.rfl

/-- Nigrini's nonconformity criterion: $\mathrm{MAD}(p) \ge 0.015$. -/
@[expose] def IsBenfordNonconforming (p : Fin 9 → ℝ) : Prop :=
  15 / 1000 ≤ benfordMAD p

theorem isBenfordNonconforming_def (p : Fin 9 → ℝ) :
    IsBenfordNonconforming p = (15 / 1000 ≤ benfordMAD p) :=
  rfl

@[simp, grind =]
theorem isBenfordNonconforming_iff {p : Fin 9 → ℝ} :
    IsBenfordNonconforming p ↔ 15 / 1000 ≤ benfordMAD p :=
  Iff.rfl

/-- Exhaustiveness of Nigrini's four MAD conformity ranges: every distribution falls into at least
one of close, acceptable, marginal, or nonconforming. -/
theorem benfordConformity_exhaustive (p : Fin 9 → ℝ) :
    IsBenfordClose p ∨ IsBenfordAcceptable p ∨ IsBenfordMarginal p ∨ IsBenfordNonconforming p := by
  simp only [isBenfordClose_iff, isBenfordAcceptable_iff, isBenfordMarginal_iff,
    isBenfordNonconforming_iff]
  rcases lt_or_ge (benfordMAD p) (6 / 1000) with h1 | h1
  · exact Or.inl h1
  · rcases lt_or_ge (benfordMAD p) (12 / 1000) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · rcases lt_or_ge (benfordMAD p) (15 / 1000) with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr h3))

/-- Alias for `benfordConformity_exhaustive`: every distribution satisfies at least one of
Nigrini's four MAD conformity ranges. -/
theorem benfordConformity_trichotomy (p : Fin 9 → ℝ) :
    IsBenfordClose p ∨ IsBenfordAcceptable p ∨ IsBenfordMarginal p ∨ IsBenfordNonconforming p :=
  benfordConformity_exhaustive p

/-- Pairwise mutual exclusivity of Nigrini's four MAD conformity ranges. -/
theorem benfordConformity_pairwise_disjoint (p : Fin 9 → ℝ) :
    ¬(IsBenfordClose p ∧ IsBenfordAcceptable p) ∧
    ¬(IsBenfordClose p ∧ IsBenfordMarginal p) ∧
    ¬(IsBenfordClose p ∧ IsBenfordNonconforming p) ∧
    ¬(IsBenfordAcceptable p ∧ IsBenfordMarginal p) ∧
    ¬(IsBenfordAcceptable p ∧ IsBenfordNonconforming p) ∧
    ¬(IsBenfordMarginal p ∧ IsBenfordNonconforming p) := by
  simp only [isBenfordClose_iff, isBenfordAcceptable_iff, isBenfordMarginal_iff,
    isBenfordNonconforming_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, _⟩
    linarith
  · rintro ⟨h1, h2, _⟩
    linarith
  · rintro ⟨h1, h2⟩
    linarith
  · rintro ⟨⟨_, h1⟩, h2, _⟩
    linarith
  · rintro ⟨⟨_, h1⟩, h2⟩
    linarith
  · rintro ⟨⟨_, h1⟩, h2⟩
    linarith

/-- Exact Benford probabilities satisfy Nigrini close conformity. -/
theorem isBenfordClose_benfordFirstDigit : IsBenfordClose benfordFirstDigit := by
  rw [isBenfordClose_iff, (benfordMAD_eq_zero_iff _).mpr rfl]
  norm_num

/-- The uniform distribution on $\mathrm{Fin}\,9$ violates Benford conformity under Nigrini's
$0.015$ threshold. -/
theorem isBenfordNonconforming_uniform : IsBenfordNonconforming (fun _ : Fin 9 ↦ (1 / 9 : ℝ)) := by
  rw [isBenfordNonconforming_iff, benfordMAD_apply]
  have h0 :
      |(1 / 9 : ℝ) - benfordFirstDigit 0| ≤
        ∑ j : Fin 9, |(1 / 9 : ℝ) - benfordFirstDigit j| :=
    Finset.single_le_sum (f := fun j : Fin 9 ↦ |(1 / 9 : ℝ) - benfordFirstDigit j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ 0)
  have hb0 := benfordFirstDigit_zero_gt
  have habs0 : (1899 : ℝ) / 10000 ≤ |(1 / 9 : ℝ) - benfordFirstDigit 0| := by
    rw [abs_of_neg (by linarith)]
    linarith
  linarith

/-- Any single-digit Dirac mass on $\mathrm{Fin}\,9$ violates Benford conformity. -/
theorem isBenfordNonconforming_pi_single (j₀ : Fin 9) :
    IsBenfordNonconforming (Pi.single j₀ (1 : ℝ)) := by
  rw [isBenfordNonconforming_iff, benfordMAD_pi_single]
  have hle : benfordFirstDigit j₀ ≤ benfordFirstDigit 0 :=
    benfordFirstDigit_strictAnti.antitone (Fin.zero_le j₀)
  linarith [benfordFirstDigit_zero_lt]

end NigriniConformity

end PaperLib.ProbabilityTheory
