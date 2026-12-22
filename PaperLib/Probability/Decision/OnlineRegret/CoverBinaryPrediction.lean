module

public import Mathlib.Probability.Distributions.Bernoulli
public import PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound
public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax

/-!
# Cover's Sequential Binary Prediction Theory and Minimax Equalizer

This module formalizes T. M. Cover's sequential binary prediction theory under absolute ($\ell_1$)
loss (T. M. Cover (1967), *Behavior of sequential predictors of binary sequences*, Trans. Fourth
Prague Conf. Information Theory, Statistical Decision Functions, Random Processes (1965),
pp. 263--272; N. Cesa-Bianchi and G. Lugosi (2006), *Prediction, Learning, and Games*, Cambridge
University Press, §8.2) under standard Lean axioms:

1. **Sequential absolute loss, hindsight minimum, and regret**: cumulative $\ell_1$ prediction
   loss `binaryPredLoss`, single-parameter hindsight minimum `binaryHindsightMinLoss` with exact
   closed form $\min(S(y), n - S(y))$, and cumulative regret `binaryPredRegret`.
2. **Cover's achievable loss characterization**: dyadic completion averages `dyadicCompletionAvg`,
   martingale recursion, fair-Bernoulli product expectation bridge, Cover's canonical realizing
   predictor `coverRealizingPredictor` (including unique recovery of any causal $[0, 1]$-valued
   predictor from its loss profile), and the necessary and sufficient characterization
   `isAchievableBinaryLoss_iff`.
3. **Minimax equalizer predictor, binomial closed form, and quantitative Stirling asymptotics**:
   minimax regret `coverMinimaxRegret`, exact binomial formula
   $\frac{n}{2^n}\binom{n - 1}{\lfloor n / 2 \rfloor}$, parity identity $V_{2m + 2} = V_{2m + 1}$,
   monotonicity, non-asymptotic Robbins--Stirling bound
   $|V_n - \sqrt{n / (2\pi)}| \le 1 / 4$ with asymptotic ratio limit $1$, Cover's equalizer
   predictor `coverBinaryPredictor`, minimax optimality over all causal $[0, 1]$-valued schedules,
   and unachievability of zero regret for $n \ge 1$.

## Main declarations

- `ProbabilityTheory.binaryBit`, `ProbabilityTheory.binaryPredLoss`,
  `ProbabilityTheory.binaryHindsightMinLoss`,
  `ProbabilityTheory.binaryHindsightMinLoss_eq_min_ones_zeros`,
  `ProbabilityTheory.binaryPredRegret`: binary outcomes, sequential $\ell_1$ loss, hindsight
  minimum, and cumulative regret.
- `ProbabilityTheory.IsAchievableBinaryLoss`, `ProbabilityTheory.dyadicCompletionAvg`,
  `ProbabilityTheory.coverRealizingPredictor`,
  `ProbabilityTheory.binaryPredLoss_coverRealizingPredictor`,
  `ProbabilityTheory.coverRealizingPredictor_binaryPredLoss`,
  `ProbabilityTheory.isAchievableBinaryLoss_iff`,
  `ProbabilityTheory.integral_pi_bernoulliMeasure_half_eq`: Cover's characterization of achievable
  binary loss profiles and fair-Bernoulli expectation bridge.
- `ProbabilityTheory.coverMinimaxRegret`, `ProbabilityTheory.coverMinimaxRegret_eq_choose`,
  `ProbabilityTheory.coverMinimaxRegret_two_mul_add_two`,
  `ProbabilityTheory.coverMinimaxRegret_mono`,
  `ProbabilityTheory.abs_coverMinimaxRegret_sub_sqrt_le`,
  `ProbabilityTheory.tendsto_coverMinimaxRegret_div_sqrt`,
  `ProbabilityTheory.coverBinaryPredictor`,
  `ProbabilityTheory.binaryPredRegret_coverBinaryPredictor`,
  `ProbabilityTheory.exists_seq_coverMinimaxRegret_le_binaryPredRegret`,
  `ProbabilityTheory.not_isAchievableBinaryLoss_binaryHindsightMinLoss`: Cover's equalizer
  predictor, exact minimax regret, closed form, and Stirling asymptotics.

## Source correspondence

- Section:
  - `ProbabilityTheory.binaryBit`,
    `ProbabilityTheory.binaryBit_def`, `ProbabilityTheory.binaryBit_true`,
    `ProbabilityTheory.binaryBit_false`, `ProbabilityTheory.binaryBit_not`,
    `ProbabilityTheory.binaryBit_mem_Icc`,
    `ProbabilityTheory.rademacherSign_eq_two_mul_binaryBit_sub_one`,
    `ProbabilityTheory.sum_binaryBit_eq_card_true`,
    `ProbabilityTheory.sum_rademacherSign_eq_two_mul_card_true_sub`,
    `ProbabilityTheory.binaryPredLoss`, `ProbabilityTheory.binaryPredLoss_def`,
    `ProbabilityTheory.binaryPredLoss_zero`, `ProbabilityTheory.binaryPredLoss_nonneg`,
    `ProbabilityTheory.binaryHindsightMinLoss`, `ProbabilityTheory.binaryHindsightMinLoss_def`,
    `ProbabilityTheory.binaryHindsightMinLoss_zero`, `ProbabilityTheory.binaryPredRegret`,
    `ProbabilityTheory.binaryPredRegret_def`, `ProbabilityTheory.binaryPredRegret_zero`.
  -
    `ProbabilityTheory.binaryHindsightMinLoss_eq_min_ones_zeros`,
    `ProbabilityTheory.binaryPredRegret_eq_sub_min`.
  - `ProbabilityTheory.IsAchievableBinaryLoss`,
    `ProbabilityTheory.isAchievableBinaryLoss_def`,
    `ProbabilityTheory.isAchievableBinaryLoss_iff_exists`,
    `ProbabilityTheory.dyadicCompletionAvg`, `ProbabilityTheory.dyadicCompletionAvg_def`,
    `ProbabilityTheory.dyadicCompletionAvg_zero`, `ProbabilityTheory.dyadicCompletionAvg_of_ge`,
    `ProbabilityTheory.dyadicCompletionAvg_self`, `ProbabilityTheory.dyadicCompletionAvg_congr`,
    `ProbabilityTheory.coverRealizingPredictor`, `ProbabilityTheory.coverRealizingPredictor_def`.
  -
    `ProbabilityTheory.dyadicCompletionAvg_eq_add_div_two`,
    `ProbabilityTheory.isCausalSchedule_coverRealizingPredictor`,
    `ProbabilityTheory.integral_pi_bernoulliMeasure_half_eq`.
  -
    `ProbabilityTheory.binaryPredLoss_coverRealizingPredictor`,
    `ProbabilityTheory.coverRealizingPredictor_binaryPredLoss`,
    `ProbabilityTheory.isAchievableBinaryLoss_iff`.
  - `ProbabilityTheory.coverMinimaxRegret`,
    `ProbabilityTheory.coverMinimaxRegret_def`, `ProbabilityTheory.coverMinimaxRegret_zero`,
    `ProbabilityTheory.coverMinimaxRegret_one`, `ProbabilityTheory.coverBinaryPredictor`,
    `ProbabilityTheory.coverBinaryPredictor_def`.
  -
    `ProbabilityTheory.avg_binaryHindsightMinLoss_add_coverMinimaxRegret`,
    `ProbabilityTheory.coverMinimaxRegret_eq_choose`,
    `ProbabilityTheory.coverMinimaxRegret_two_mul_add_two`,
    `ProbabilityTheory.coverMinimaxRegret_two_mul`, `ProbabilityTheory.coverMinimaxRegret_mono`,
    `ProbabilityTheory.coverMinimaxRegret_ge_half`,
    `ProbabilityTheory.abs_coverMinimaxRegret_sub_sqrt_le`,
    `ProbabilityTheory.tendsto_coverMinimaxRegret_div_sqrt`.
  -
    `ProbabilityTheory.avg_binaryPredRegret_eq_coverMinimaxRegret`,
    `ProbabilityTheory.isCausalSchedule_coverBinaryPredictor`,
    `ProbabilityTheory.coverBinaryPredictor_mem_Icc`,
    `ProbabilityTheory.binaryPredLoss_coverBinaryPredictor`,
    `ProbabilityTheory.binaryPredRegret_coverBinaryPredictor`,
    `ProbabilityTheory.exists_seq_coverMinimaxRegret_le_binaryPredRegret`,
    `ProbabilityTheory.not_isAchievableBinaryLoss_binaryHindsightMinLoss`.

## References

* Siddhartha Banerjee, Alankrita Bhatt, Christina Lee Yu, *The SMART approach to
  instance-optimal online learning*, arXiv:2402.17720 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory
open scoped BigOperators Topology unitInterval

namespace ProbabilityTheory

/-! ### Binary Prediction Loss, Hindsight Minimum, and Regret -/

section LossAndRegret

/-- Numerical $\{0, 1\} \subset \mathbb{R}$ encoding of a Boolean bit (`true` $\mapsto 1$,
`false` $\mapsto 0$). -/
def binaryBit (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional equality for `ProbabilityTheory.binaryBit`. -/
lemma binaryBit_def (b : Bool) : binaryBit b = if b then 1 else 0 := by rfl

/-- Evaluation of `ProbabilityTheory.binaryBit` at `true`. -/
@[simp, grind =]
lemma binaryBit_true : binaryBit true = 1 := by rfl

/-- Evaluation of `ProbabilityTheory.binaryBit` at `false`. -/
@[simp, grind =]
lemma binaryBit_false : binaryBit false = 0 := by rfl

/-- Boolean negation complements `ProbabilityTheory.binaryBit` within $[0, 1]$. -/
@[simp, grind =]
lemma binaryBit_not (b : Bool) : binaryBit (!b) = 1 - binaryBit b := by
  cases b <;> norm_num

/-- Every encoded binary bit lies in $[0, 1]$. -/
lemma binaryBit_mem_Icc (b : Bool) : binaryBit b ∈ Set.Icc 0 1 := by
  cases b <;> simp

/-- Affine relation $\sigma(b) = 2\beta(b) - 1$ between `rademacherSign` and `binaryBit`. -/
lemma rademacherSign_eq_two_mul_binaryBit_sub_one (b : Bool) :
    rademacherSign b = 2 * binaryBit b - 1 := by
  cases b <;> norm_num

/-- Summing `binaryBit (y t)` over `t : Fin n` counts the `true` entries of `y`. -/
lemma sum_binaryBit_eq_card_true {n : ℕ} (y : Fin n → Bool) :
    ∑ t : Fin n, binaryBit (y t) = (#{t : Fin n | y t = true} : ℝ) := by
  simp [binaryBit_def]

/-- Summing `rademacherSign (y t)` over `t : Fin n` equals $2 S(y) - n$. -/
lemma sum_rademacherSign_eq_two_mul_card_true_sub {n : ℕ} (y : Fin n → Bool) :
    ∑ t : Fin n, rademacherSign (y t) = 2 * (#{t : Fin n | y t = true} : ℝ) - n := by
  simp_rw [rademacherSign_eq_two_mul_binaryBit_sub_one, sum_sub_distrib, ← mul_sum,
    sum_binaryBit_eq_card_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma abs_sub_binaryBit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) (b : Bool) :
    |x - binaryBit b| = (1 - x) * binaryBit b + x * (1 - binaryBit b) := by
  rcases hx with ⟨hx0, hx1⟩
  cases b
  · simp [abs_of_nonneg hx0]
  · simp only [binaryBit_true, mul_one, sub_self, mul_zero, add_zero]
    rw [abs_of_nonpos (by linarith)]; ring

/-- Cumulative absolute ($\ell_1$) prediction loss $\sum_{t = 0}^{n - 1} |a_t(y) - \beta(y_t)|$
of a predictor schedule $a$ on a binary sequence $y : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
noncomputable def binaryPredLoss {n : ℕ} (a : Fin n → (Fin n → Bool) → ℝ)
    (y : Fin n → Bool) : ℝ :=
  ∑ t : Fin n, |a t y - binaryBit (y t)|

/-- Definitional equality for `ProbabilityTheory.binaryPredLoss`. -/
lemma binaryPredLoss_def {n : ℕ} (a : Fin n → (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    binaryPredLoss a y = ∑ t : Fin n, |a t y - binaryBit (y t)| := by rfl

/-- Over horizon $0$, cumulative binary prediction loss vanishes. -/
@[simp]
lemma binaryPredLoss_zero (a : Fin 0 → (Fin 0 → Bool) → ℝ) (y : Fin 0 → Bool) :
    binaryPredLoss a y = 0 := by
  simp [binaryPredLoss_def]

/-- Cumulative binary prediction loss is nonnegative. -/
lemma binaryPredLoss_nonneg {n : ℕ} (a : Fin n → (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    0 ≤ binaryPredLoss a y :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Single-parameter hindsight minimum absolute loss
$\inf_{x \in [0, 1]} \sum_{t = 0}^{n - 1} |x - \beta(y_t)|$ on a binary sequence $y$. -/
noncomputable def binaryHindsightMinLoss {n : ℕ} (y : Fin n → Bool) : ℝ :=
  sInf ((fun x : ℝ ↦ ∑ t : Fin n, |x - binaryBit (y t)|) '' Set.Icc 0 1)

/-- Definitional equality for `ProbabilityTheory.binaryHindsightMinLoss`. -/
lemma binaryHindsightMinLoss_def {n : ℕ} (y : Fin n → Bool) :
    binaryHindsightMinLoss y =
      sInf ((fun x : ℝ ↦ ∑ t : Fin n, |x - binaryBit (y t)|) '' Set.Icc 0 1) := by rfl

/-- Exact closed form of the hindsight minimum absolute loss: the minimum of the number of ones
and the number of zeros in $y$. -/
theorem binaryHindsightMinLoss_eq_min_ones_zeros {n : ℕ} (y : Fin n → Bool) :
    binaryHindsightMinLoss y =
      min (#{t : Fin n | y t = true} : ℝ) ((n : ℝ) - (#{t : Fin n | y t = true} : ℝ)) := by
  set S : ℝ := (#{t : Fin n | y t = true} : ℝ)
  let f : ℝ → ℝ := fun x ↦ ∑ t : Fin n, |x - binaryBit (y t)|
  have hf_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = (1 - x) * S + x * ((n : ℝ) - S) := by
    intro x hx
    have hpt : ∀ t : Fin n, |x - binaryBit (y t)| =
        (1 - x) * binaryBit (y t) + x * (1 - binaryBit (y t)) :=
      fun t ↦ abs_sub_binaryBit_of_mem_Icc hx (y t)
    dsimp only [f]
    simp_rw [hpt, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_binaryBit_eq_card_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  have hbdd : BddBelow (f '' Set.Icc 0 1) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  have hne : (f '' Set.Icc 0 1).Nonempty := ⟨f 0, 0, by simp, rfl⟩
  rw [binaryHindsightMinLoss_def]
  change sInf (f '' Set.Icc 0 1) = min S ((n : ℝ) - S)
  refine le_antisymm (le_min ?_ ?_) (le_csInf hne ?_)
  · have h0 : f 0 = S := by rw [hf_eq 0 (by simp)]; ring
    exact h0 ▸ csInf_le hbdd ⟨0, by simp, rfl⟩
  · have h1 : f 1 = (n : ℝ) - S := by rw [hf_eq 1 (by simp)]; ring
    exact h1 ▸ csInf_le hbdd ⟨1, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hf_eq x hx]
    rcases hx with ⟨hx0, hx1⟩
    have hmin1 : min S ((n : ℝ) - S) ≤ S := min_le_left _ _
    have hmin2 : min S ((n : ℝ) - S) ≤ (n : ℝ) - S := min_le_right _ _
    nlinarith

/-- Over horizon $0$, hindsight minimum binary loss vanishes. -/
@[simp]
lemma binaryHindsightMinLoss_zero (y : Fin 0 → Bool) : binaryHindsightMinLoss y = 0 := by
  simp [binaryHindsightMinLoss_eq_min_ones_zeros]

/-- Cumulative prediction regret $L_n(a, y) - L_n^*(y)$ of a predictor schedule $a$ on $y$. -/
noncomputable def binaryPredRegret {n : ℕ} (a : Fin n → (Fin n → Bool) → ℝ)
    (y : Fin n → Bool) : ℝ :=
  binaryPredLoss a y - binaryHindsightMinLoss y

/-- Definitional equality for `ProbabilityTheory.binaryPredRegret`. -/
lemma binaryPredRegret_def {n : ℕ} (a : Fin n → (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    binaryPredRegret a y = binaryPredLoss a y - binaryHindsightMinLoss y := by rfl

/-- Over horizon $0$, cumulative binary prediction regret vanishes. -/
@[simp]
lemma binaryPredRegret_zero (a : Fin 0 → (Fin 0 → Bool) → ℝ) (y : Fin 0 → Bool) :
    binaryPredRegret a y = 0 := by
  simp [binaryPredRegret_def]

/-- Expression for `binaryPredRegret` subtracting $\min(S(y), n - S(y))$ from `binaryPredLoss`. -/
lemma binaryPredRegret_eq_sub_min {n : ℕ} (a : Fin n → (Fin n → Bool) → ℝ)
    (y : Fin n → Bool) :
    binaryPredRegret a y =
      binaryPredLoss a y -
        min (#{t : Fin n | y t = true} : ℝ) ((n : ℝ) - (#{t : Fin n | y t = true} : ℝ)) := by
  rw [binaryPredRegret_def, binaryHindsightMinLoss_eq_min_ones_zeros]

end LossAndRegret

/-! ### Cover's Characterization of Achievable Binary Loss Profiles -/

section AchievableLoss

private lemma sum_univ_bool_fun {n : ℕ} (c : ℝ) :
    (∑ _ : Fin n → Bool, c) = (2 : ℝ) ^ n * c := by
  simp [sum_const, Fintype.card_bool, Fintype.card_fin]

/-- A function $\varphi : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ is an *achievable
binary loss profile* if some causal $[0, 1]$-valued predictor schedule realizes $\varphi$
pointwise under `binaryPredLoss`. -/
def IsAchievableBinaryLoss {n : ℕ} (φ : (Fin n → Bool) → ℝ) : Prop :=
  ∃ a : Fin n → (Fin n → Bool) → ℝ,
    IsCausalSchedule a ∧ (∀ t y, a t y ∈ Set.Icc 0 1) ∧ ∀ y, binaryPredLoss a y = φ y

/-- Definitional equality for `ProbabilityTheory.IsAchievableBinaryLoss`. -/
lemma isAchievableBinaryLoss_def {n : ℕ} (φ : (Fin n → Bool) → ℝ) :
    IsAchievableBinaryLoss φ =
      (∃ a : Fin n → (Fin n → Bool) → ℝ,
        IsCausalSchedule a ∧ (∀ t y, a t y ∈ Set.Icc 0 1) ∧ ∀ y, binaryPredLoss a y = φ y) := by
  rfl

/-- Existential characterization of `ProbabilityTheory.IsAchievableBinaryLoss`. -/
lemma isAchievableBinaryLoss_iff_exists {n : ℕ} {φ : (Fin n → Bool) → ℝ} :
    IsAchievableBinaryLoss φ ↔
      ∃ a : Fin n → (Fin n → Bool) → ℝ,
        IsCausalSchedule a ∧ (∀ t y, a t y ∈ Set.Icc 0 1) ∧ ∀ y, binaryPredLoss a y = φ y := by
  rfl

/-- Dyadic completion average of $\varphi : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$
at prefix length $t$, averaging $\varphi(\varepsilon)$ uniformly over all $\varepsilon$ matching
$y$ on $\{s : \mathrm{Fin}\,n \mid s < t\}$. -/
noncomputable def dyadicCompletionAvg {n : ℕ} (φ : (Fin n → Bool) → ℝ) (t : ℕ)
    (y : Fin n → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ (n - min t n) *
    ∑ ε : Fin n → Bool with ∀ s : Fin n, s.val < t → ε s = y s, φ ε

/-- Definitional equality for `ProbabilityTheory.dyadicCompletionAvg`. -/
lemma dyadicCompletionAvg_def {n : ℕ} (φ : (Fin n → Bool) → ℝ) (t : ℕ) (y : Fin n → Bool) :
    dyadicCompletionAvg φ t y =
      (2 : ℝ)⁻¹ ^ (n - min t n) *
        ∑ ε : Fin n → Bool with ∀ s : Fin n, s.val < t → ε s = y s, φ ε := by rfl

/-- At $t = 0$, `dyadicCompletionAvg` is the full uniform average over $\{0, 1\}^n$. -/
@[simp]
lemma dyadicCompletionAvg_zero {n : ℕ} (φ : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    dyadicCompletionAvg φ 0 y = (2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, φ ε := by
  simp [dyadicCompletionAvg_def]

/-- For $t \ge n$, `dyadicCompletionAvg` evaluates $\varphi$ at $y$. -/
lemma dyadicCompletionAvg_of_ge {n : ℕ} (φ : (Fin n → Bool) → ℝ) {t : ℕ} (ht : n ≤ t)
    (y : Fin n → Bool) : dyadicCompletionAvg φ t y = φ y := by
  have hmin : min t n = n := Nat.min_eq_right ht
  have hfilt : ({ε : Fin n → Bool | ∀ s : Fin n, s.val < t → ε s = y s} : Finset (Fin n → Bool)) =
      {y} := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ funext fun s ↦ h s (lt_of_lt_of_le s.isLt ht), fun h _ _ ↦ h ▸ rfl⟩
  rw [dyadicCompletionAvg_def, hmin, Nat.sub_self, pow_zero, one_mul, hfilt, sum_singleton]

/-- At the full horizon $t = n$, `dyadicCompletionAvg` evaluates $\varphi$ at $y$. -/
@[simp]
lemma dyadicCompletionAvg_self {n : ℕ} (φ : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    dyadicCompletionAvg φ n y = φ y :=
  dyadicCompletionAvg_of_ge φ le_rfl y

/-- Prefix congruence: `dyadicCompletionAvg φ t y` depends on $y$ only through coordinates
$s < t$. -/
lemma dyadicCompletionAvg_congr {n : ℕ} (φ : (Fin n → Bool) → ℝ) (t : ℕ)
    {y y' : Fin n → Bool} (h : ∀ s : Fin n, s.val < t → y s = y' s) :
    dyadicCompletionAvg φ t y = dyadicCompletionAvg φ t y' := by
  rw [dyadicCompletionAvg_def, dyadicCompletionAvg_def]
  congr 2; ext ε
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hε s hs ↦ (hε s hs).trans (h s hs), fun hε s hs ↦ (hε s hs).trans (h s hs).symm⟩

private lemma fin_val_lt_of_lt_succ_of_ne {n t : ℕ} {ht : t < n} {s : Fin n}
    (hs : s.val < t + 1) (hne : s ≠ ⟨t, ht⟩) : s.val < t := by
  have hval : s.val ≠ t := fun h ↦ hne (Fin.ext h)
  omega

private lemma fin_ne_of_val_lt {n t : ℕ} {ht : t < n} {s : Fin n} (hs : s.val < t) :
    s ≠ ⟨t, ht⟩ :=
  fun heq ↦ hs.ne (congrArg Fin.val heq)

private lemma sum_completion_step {n : ℕ} (φ : (Fin n → Bool) → ℝ) {t : ℕ} (ht : t < n)
    (y : Fin n → Bool) :
    (∑ ε : Fin n → Bool with ∀ s : Fin n, s.val < t → ε s = y s, φ ε) =
      (∑ ε : Fin n → Bool with ∀ s : Fin n, s.val < t + 1 →
          ε s = Function.update y ⟨t, ht⟩ false s, φ ε) +
        (∑ ε : Fin n → Bool with ∀ s : Fin n, s.val < t + 1 →
          ε s = Function.update y ⟨t, ht⟩ true s, φ ε) := by
  rw [← sum_filter_add_sum_filter_not
    (s := {ε : Fin n → Bool | ∀ s : Fin n, s.val < t → ε s = y s})
    (p := fun ε ↦ ε ⟨t, ht⟩ = false)]
  congr 1 <;> refine sum_congr ?_ (fun _ _ ↦ rfl) <;> ext ε <;>
    simp only [mem_filter, mem_univ, true_and]
  · constructor
    · rintro ⟨hpre, hfalse⟩ s hs
      rcases eq_or_ne s ⟨t, ht⟩ with rfl | hne
      · simpa using hfalse
      · rw [Function.update_of_ne hne]
        exact hpre s (fin_val_lt_of_lt_succ_of_ne hs hne)
    · intro h
      refine ⟨fun s hs ↦ ?_, by simpa using h ⟨t, ht⟩ (Nat.lt_succ_self t)⟩
      simpa [Function.update_of_ne (fin_ne_of_val_lt hs)] using h s (Nat.lt_succ_of_lt hs)
  · constructor
    · rintro ⟨hpre, htrue⟩ s hs
      rcases eq_or_ne s ⟨t, ht⟩ with rfl | hne
      · simpa using Bool.eq_true_of_not_eq_false htrue
      · rw [Function.update_of_ne hne]
        exact hpre s (fin_val_lt_of_lt_succ_of_ne hs hne)
    · intro h
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · simpa [Function.update_of_ne (fin_ne_of_val_lt hs)] using h s (Nat.lt_succ_of_lt hs)
      · have ht1 : ε ⟨t, ht⟩ = true := by simpa using h ⟨t, ht⟩ (Nat.lt_succ_self t)
        simp [ht1]

/-- Dyadic martingale recursion: for $t < n$, `dyadicCompletionAvg φ t y` is the arithmetic mean
of the two one-step completions updating coordinate $t$ to `false` and `true`. -/
theorem dyadicCompletionAvg_eq_add_div_two {n : ℕ} (φ : (Fin n → Bool) → ℝ) {t : ℕ}
    (ht : t < n) (y : Fin n → Bool) :
    dyadicCompletionAvg φ t y =
      (dyadicCompletionAvg φ (t + 1) (Function.update y ⟨t, ht⟩ false) +
        dyadicCompletionAvg φ (t + 1) (Function.update y ⟨t, ht⟩ true)) / 2 := by
  have hmin0 : min t n = t := Nat.min_eq_left ht.le
  have hmin1 : min (t + 1) n = t + 1 := Nat.min_eq_left ht
  have hpow : (2 : ℝ)⁻¹ ^ (n - t) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - (t + 1)) := by
    have hsub : n - t = (n - (t + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  rw [dyadicCompletionAvg_def, dyadicCompletionAvg_def, dyadicCompletionAvg_def, hmin0, hmin1,
    sum_completion_step φ ht y, hpow]
  ring

private lemma dyadicCompletionAvg_const {n : ℕ} (c : ℝ) (t : ℕ) (y : Fin n → Bool) :
    dyadicCompletionAvg (fun _ ↦ c) t y = c := by
  suffices ∀ k t (y : Fin n → Bool), n - t = k → dyadicCompletionAvg (fun _ ↦ c) t y = c from
    this (n - t) t y rfl
  intro k
  induction k with
  | zero =>
    intro t y hk
    exact dyadicCompletionAvg_of_ge _ (by omega) y
  | succ k ih =>
    intro t y hk
    have ht : t < n := by omega
    rw [dyadicCompletionAvg_eq_add_div_two _ ht y, ih (t + 1) _ (by omega),
      ih (t + 1) _ (by omega)]
    ring

private lemma dyadicCompletionAvg_add {n : ℕ} (φ ψ : (Fin n → Bool) → ℝ) (t : ℕ)
    (y : Fin n → Bool) :
    dyadicCompletionAvg (fun ε ↦ φ ε + ψ ε) t y =
      dyadicCompletionAvg φ t y + dyadicCompletionAvg ψ t y := by
  rw [dyadicCompletionAvg_def, dyadicCompletionAvg_def, dyadicCompletionAvg_def, sum_add_distrib,
    mul_add]

private lemma dyadicCompletionAvg_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → Bool) → ℝ) (t : ℕ) (y : Fin n → Bool) :
    dyadicCompletionAvg (fun ε ↦ ∑ i ∈ s, f i ε) t y =
      ∑ i ∈ s, dyadicCompletionAvg (f i) t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dyadicCompletionAvg_const 0 t y
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    rw [dyadicCompletionAvg_add, ih]

/-- Cover's canonical realizing predictor schedule associated to a target loss profile $\varphi$:
at round $t$, forecasts $(1 + \overline{\varphi}_{t+1}(y[t \coloneqq \mathrm{false}]) -
\overline{\varphi}_{t+1}(y[t \coloneqq \mathrm{true}])) / 2$. -/
noncomputable def coverRealizingPredictor {n : ℕ} (φ : (Fin n → Bool) → ℝ) (t : Fin n)
    (y : Fin n → Bool) : ℝ :=
  (1 + dyadicCompletionAvg φ (t.val + 1) (Function.update y t false) -
    dyadicCompletionAvg φ (t.val + 1) (Function.update y t true)) / 2

/-- Definitional equality for `ProbabilityTheory.coverRealizingPredictor`. -/
lemma coverRealizingPredictor_def {n : ℕ} (φ : (Fin n → Bool) → ℝ) (t : Fin n)
    (y : Fin n → Bool) :
    coverRealizingPredictor φ t y =
      (1 + dyadicCompletionAvg φ (t.val + 1) (Function.update y t false) -
        dyadicCompletionAvg φ (t.val + 1) (Function.update y t true)) / 2 := by rfl

/-- Cover's realizing predictor schedule is causal for every profile $\varphi$. -/
theorem isCausalSchedule_coverRealizingPredictor {n : ℕ} (φ : (Fin n → Bool) → ℝ) :
    IsCausalSchedule (coverRealizingPredictor φ) := by
  rw [isCausalSchedule_iff]
  intro t y y' h
  have hupd : ∀ b : Bool, dyadicCompletionAvg φ (t.val + 1) (Function.update y t b) =
      dyadicCompletionAvg φ (t.val + 1) (Function.update y' t b) := by
    intro b
    refine dyadicCompletionAvg_congr φ (t.val + 1) fun s hs ↦ ?_
    rcases eq_or_ne s t with rfl | hne
    · simp
    · have hslt : s < t := by have := Fin.val_ne_of_ne hne; omega
      simp [Function.update_of_ne hne, h s hslt]
  rw [coverRealizingPredictor_def, coverRealizingPredictor_def, hupd false, hupd true]

/-- Fair-Bernoulli product measure bridge: integrating $\varphi$ against the $n$-fold product of
`bernoulliMeasure true false p` with `(p : ℝ) = 1 / 2` equals the uniform dyadic average
$(1 / 2)^n \sum_\varepsilon \varphi(\varepsilon)$. -/
theorem integral_pi_bernoulliMeasure_half_eq {n : ℕ} {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    (φ : (Fin n → Bool) → ℝ) :
    ∫ ε, φ ε ∂Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false p) =
      (2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, φ ε := by
  set μ := Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false p)
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ ε : Fin n → Bool, μ.real {ε} = (2 : ℝ)⁻¹ ^ n := by
    intro ε
    have hle : #{j : Fin n | ε j = true} ≤ n := by
      simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
    have hpow : (p : ℝ) ^ #{j : Fin n | ε j = true} *
        (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true}) = (2 : ℝ)⁻¹ ^ n := by
      rw [hp, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ← pow_add, Nat.add_sub_of_le hle]
    rw [Measure.real, TauCeti.Probability.pi_bernoulliMeasure_singleton, hpow,
      ENNReal.toReal_ofReal (by positivity)]
  simp_rw [smul_eq_mul, hreal, ← mul_sum]

private def flipCoord {n : ℕ} (s : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun ε := Function.update ε s (!ε s)
  invFun ε := Function.update ε s (!ε s)
  left_inv ε := by ext r; rcases eq_or_ne r s with rfl | hne <;> simp [Function.update_of_ne, *]
  right_inv ε := by ext r; rcases eq_or_ne r s with rfl | hne <;> simp [Function.update_of_ne, *]

private lemma dyadicCompletionAvg_binaryPredLoss {n : ℕ} {a : Fin n → (Fin n → Bool) → ℝ}
    (ha : IsCausalSchedule a) (hIcc : ∀ t y, a t y ∈ Set.Icc 0 1) {k : ℕ} (hk : k ≤ n)
    (y : Fin n → Bool) :
    dyadicCompletionAvg (binaryPredLoss a) k y =
      (∑ s : Fin n with s.val < k, |a s y - binaryBit (y s)|) + ((n - k : ℕ) : ℝ) / 2 := by
  have ha' := isCausalSchedule_iff.mp ha
  have hexpand : binaryPredLoss a = fun ε ↦ ∑ s : Fin n, |a s ε - binaryBit (ε s)| :=
    funext fun ε ↦ binaryPredLoss_def a ε
  rw [hexpand, dyadicCompletionAvg_finset_sum]
  rw [← sum_filter_add_sum_filter_not univ (fun s : Fin n ↦ s.val < k)]
  have hpast : ∀ s : Fin n, s.val < k →
      dyadicCompletionAvg (fun ε ↦ |a s ε - binaryBit (ε s)|) k y =
        |a s y - binaryBit (y s)| := by
    intro s hs
    have hcongr : (∑ ε : Fin n → Bool with ∀ r : Fin n, r.val < k → ε r = y r,
        |a s ε - binaryBit (ε s)|) =
        ∑ ε : Fin n → Bool with ∀ r : Fin n, r.val < k → ε r = y r,
          |a s y - binaryBit (y s)| := by
      refine sum_congr rfl fun ε hε ↦ ?_
      have hpre := (mem_filter.mp hε).2
      have ha_eq : a s ε = a s y := ha' s ε y fun r hr ↦ hpre r (lt_trans hr hs)
      rw [ha_eq, hpre s hs]
    rw [dyadicCompletionAvg_def, hcongr, ← dyadicCompletionAvg_def, dyadicCompletionAvg_const]
  have hfut : ∀ s : Fin n, ¬ s.val < k →
      dyadicCompletionAvg (fun ε ↦ |a s ε - binaryBit (ε s)|) k y = 1 / 2 := by
    intro s hs
    set F : Finset (Fin n → Bool) :=
      {ε : Fin n → Bool | ∀ r : Fin n, r.val < k → ε r = y r}
    let g : (Fin n → Bool) → ℝ := fun ε ↦ |a s ε - binaryBit (ε s)|
    have hbij : ∑ ε ∈ F, g (flipCoord s ε) = ∑ ε ∈ F, g ε := by
      refine sum_bij (fun ε _ ↦ flipCoord s ε) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ε hε
        simp only [F, mem_filter, mem_univ, true_and] at hε ⊢
        intro r hr
        have hne : r ≠ s := fun heq ↦ hs (heq ▸ hr)
        simpa [flipCoord, Function.update_of_ne hne] using hε r hr
      · intro _ _ _ _ h; exact (flipCoord s).injective h
      · intro ε hε
        refine ⟨flipCoord s ε, ?_, (flipCoord s).apply_symm_apply ε⟩
        simp only [F, mem_filter, mem_univ, true_and] at hε ⊢
        intro r hr
        have hne : r ≠ s := fun heq ↦ hs (heq ▸ hr)
        simpa [flipCoord, Function.update_of_ne hne] using hε r hr
    have hpair : ∀ ε : Fin n → Bool, g ε + g (flipCoord s ε) = 1 := by
      intro ε
      have ha_eq : a s (flipCoord s ε) = a s ε :=
        ha' s (flipCoord s ε) ε fun r hr ↦ by simp [flipCoord, Function.update_of_ne hr.ne]
      have hflip_s : flipCoord s ε s = !ε s := by simp [flipCoord]
      dsimp only [g]
      rw [ha_eq, hflip_s, abs_sub_binaryBit_of_mem_Icc (hIcc s ε),
        abs_sub_binaryBit_of_mem_Icc (hIcc s ε), binaryBit_not]
      ring
    have htwo : 2 * dyadicCompletionAvg g k y = 1 := by
      calc
        2 * dyadicCompletionAvg g k y
          = (2 : ℝ)⁻¹ ^ (n - min k n) * (∑ ε ∈ F, g ε + ∑ ε ∈ F, g (flipCoord s ε)) := by
            rw [hbij, dyadicCompletionAvg_def]; ring
        _ = (2 : ℝ)⁻¹ ^ (n - min k n) * ∑ ε ∈ F, (g ε + g (flipCoord s ε)) := by
            rw [sum_add_distrib]
        _ = dyadicCompletionAvg (fun _ ↦ (1 : ℝ)) k y := by
            simp_rw [hpair]; rfl
        _ = 1 := dyadicCompletionAvg_const 1 k y
    linarith
  have hsum1 : (∑ s : Fin n with s.val < k,
      dyadicCompletionAvg (fun ε ↦ |a s ε - binaryBit (ε s)|) k y) =
      ∑ s : Fin n with s.val < k, |a s y - binaryBit (y s)| :=
    sum_congr rfl fun s hs ↦ hpast s (mem_filter.mp hs).2
  have hcard_fut : #{s : Fin n | ¬ s.val < k} = n - k := by
    have hcard_lt : #{s : Fin n | s.val < k} = k :=
      (card_bij (fun s _ ↦ s.val)
        (fun s hs ↦ mem_range.mpr (mem_filter.mp hs).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (mem_range.mp hj) hk⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩)).trans (card_range k)
    have htot : #{s : Fin n | s.val < k} + #{s : Fin n | ¬ s.val < k} = n := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun s : Fin n ↦ s.val < k)
    omega
  have hsum2 : (∑ s : Fin n with ¬ s.val < k,
      dyadicCompletionAvg (fun ε ↦ |a s ε - binaryBit (ε s)|) k y) = ((n - k : ℕ) : ℝ) / 2 := by
    have hc : (∑ s : Fin n with ¬ s.val < k,
        dyadicCompletionAvg (fun ε ↦ |a s ε - binaryBit (ε s)|) k y) =
        ∑ s : Fin n with ¬ s.val < k, (1 / 2 : ℝ) :=
      sum_congr rfl fun s hs ↦ hfut s (mem_filter.mp hs).2
    rw [hc, sum_const, hcard_fut, nsmul_eq_mul]; ring
  rw [hsum1, hsum2]

private lemma dyadicCompletionAvg_binaryPredLoss_sub {n : ℕ} {a : Fin n → (Fin n → Bool) → ℝ}
    (ha : IsCausalSchedule a) (hIcc : ∀ t y, a t y ∈ Set.Icc 0 1) (t : Fin n)
    (y : Fin n → Bool) :
    dyadicCompletionAvg (binaryPredLoss a) (t.val + 1) (Function.update y t false) -
        dyadicCompletionAvg (binaryPredLoss a) (t.val + 1) (Function.update y t true) =
      2 * a t y - 1 := by
  have ha' := isCausalSchedule_iff.mp ha
  set y₀ := Function.update y t false
  set y₁ := Function.update y t true
  rw [dyadicCompletionAvg_binaryPredLoss ha hIcc (k := t.val + 1) (by omega) y₀,
    dyadicCompletionAvg_binaryPredLoss ha hIcc (k := t.val + 1) (by omega) y₁]
  have hsplit : ∀ z : Fin n → Bool,
      (∑ s : Fin n with s.val < t.val + 1, |a s z - binaryBit (z s)|) =
        (∑ s : Fin n with s.val < t.val, |a s z - binaryBit (z s)|) +
          |a t z - binaryBit (z t)| := by
    intro z
    have hfilt : ({s : Fin n | s.val < t.val + 1} : Finset (Fin n)) =
        insert t ({s : Fin n | s.val < t.val} : Finset (Fin n)) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hs
        rcases eq_or_ne s t with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr (by have : s.val ≠ t.val := Fin.val_ne_of_ne hne; omega)
      · rintro (rfl | hs)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt hs
    have hnotmem : t ∉ ({s : Fin n | s.val < t.val} : Finset (Fin n)) := by simp [mem_filter]
    rw [hfilt, sum_insert hnotmem, add_comm]
  have hpre_eq : (∑ s : Fin n with s.val < t.val, |a s y₀ - binaryBit (y₀ s)|) =
      ∑ s : Fin n with s.val < t.val, |a s y₁ - binaryBit (y₁ s)| := by
    refine sum_congr rfl fun s hs ↦ ?_
    have hslt : s < t := (mem_filter.mp hs).2
    have ha_eq : a s y₀ = a s y₁ := ha' s y₀ y₁ fun r hr ↦ by
      have hrlt : r < t := lt_trans hr hslt
      simp [y₀, y₁, Function.update_of_ne hrlt.ne]
    rw [ha_eq]
    simp [y₀, y₁, Function.update_of_ne hslt.ne]
  have ha0 : a t y₀ = a t y := ha' t y₀ y fun r hr ↦ by simp [y₀, Function.update_of_ne hr.ne]
  have ha1 : a t y₁ = a t y := ha' t y₁ y fun r hr ↦ by simp [y₁, Function.update_of_ne hr.ne]
  have hy0 : y₀ t = false := by simp [y₀]
  have hy1 : y₁ t = true := by simp [y₁]
  rcases hIcc t y with ⟨h0, h1⟩
  rw [hsplit y₀, hsplit y₁, hpre_eq, ha0, ha1, hy0, hy1, binaryBit_false, sub_zero,
    abs_of_nonneg h0, binaryBit_true, abs_of_nonpos (by linarith)]
  ring

/-- Every causal $[0, 1]$-valued predictor schedule $a$ is uniquely recovered from its cumulative
loss profile via `coverRealizingPredictor (binaryPredLoss a) = a`. -/
theorem coverRealizingPredictor_binaryPredLoss {n : ℕ} {a : Fin n → (Fin n → Bool) → ℝ}
    (ha : IsCausalSchedule a) (hIcc : ∀ t y, a t y ∈ Set.Icc 0 1) :
    coverRealizingPredictor (binaryPredLoss a) = a := by
  ext t y
  have hsub := dyadicCompletionAvg_binaryPredLoss_sub ha hIcc t y
  rw [coverRealizingPredictor_def]
  linarith

/-- Sufficiency and explicit realization in Cover's characterization: when $\varphi$ has uniform
average $n / 2$ and unit-bounded dyadic completion differences, `coverRealizingPredictor φ` is
causal, takes values in $[0, 1]$, and achieves
`binaryPredLoss (coverRealizingPredictor φ) y = φ y` for every $y$. -/
theorem binaryPredLoss_coverRealizingPredictor {n : ℕ} {φ : (Fin n → Bool) → ℝ}
    (havg : (2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, φ ε = (n : ℝ) / 2)
    (hlip : ∀ (t : Fin n) (y : Fin n → Bool),
      |dyadicCompletionAvg φ (t.val + 1) (Function.update y t false) -
        dyadicCompletionAvg φ (t.val + 1) (Function.update y t true)| ≤ 1) :
    IsCausalSchedule (coverRealizingPredictor φ) ∧
      (∀ t y, coverRealizingPredictor φ t y ∈ Set.Icc 0 1) ∧
      ∀ y, binaryPredLoss (coverRealizingPredictor φ) y = φ y := by
  have hmem : ∀ t y, coverRealizingPredictor φ t y ∈ Set.Icc 0 1 := by
    intro t y
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hlip t y)
    rw [coverRealizingPredictor_def, Set.mem_Icc]
    constructor <;> linarith
  refine ⟨isCausalSchedule_coverRealizingPredictor φ, hmem, fun y ↦ ?_⟩
  have hstep : ∀ t : Fin n, |coverRealizingPredictor φ t y - binaryBit (y t)| =
      1 / 2 + dyadicCompletionAvg φ (t.val + 1) y - dyadicCompletionAvg φ t.val y := by
    intro t
    rcases hmem t y with ⟨ha0, ha1⟩
    have hmart := dyadicCompletionAvg_eq_add_div_two φ t.isLt y
    cases hyt : y t
    · have hupd : Function.update y t false = y := by
        ext s; rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]
      rw [binaryBit_false, sub_zero, abs_of_nonneg ha0, coverRealizingPredictor_def]
      simp only [Fin.eta] at hmart
      rw [hupd] at hmart ⊢
      linarith
    · have hupd : Function.update y t true = y := by
        ext s; rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]
      rw [binaryBit_true, abs_of_nonpos (by linarith), coverRealizingPredictor_def]
      simp only [Fin.eta] at hmart
      rw [hupd] at hmart ⊢
      linarith
  rw [binaryPredLoss_def]
  simp_rw [hstep]
  let f : ℕ → ℝ := fun k ↦ dyadicCompletionAvg φ k y
  have htel : (∑ t : Fin n, (1 / 2 + f (t.val + 1) - f t.val)) =
      (n : ℝ) / 2 + (f n - f 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ 1 / 2 + f (k + 1) - f k) n]
    have hrew : ∀ k : ℕ, 1 / 2 + f (k + 1) - f k = (1 / 2 : ℝ) + (f (k + 1) - f k) :=
      fun _ ↦ by ring
    simp_rw [hrew, sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul]
    ring
  change (∑ t : Fin n, (1 / 2 + f (t.val + 1) - f t.val)) = φ y
  rw [htel]
  dsimp only [f]
  rw [dyadicCompletionAvg_self, dyadicCompletionAvg_zero, havg]
  ring

/-- **Cover's Characterization of Achievable Binary Loss Profiles**: a function
$\varphi : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ is realizable as `binaryPredLoss a`
for some causal $[0, 1]$-valued schedule $a$ if and only if its uniform dyadic average equals
$n / 2$ and all single-bit dyadic completion differences are bounded by $1$ in absolute value. -/
theorem isAchievableBinaryLoss_iff {n : ℕ} {φ : (Fin n → Bool) → ℝ} :
    IsAchievableBinaryLoss φ ↔
      (2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, φ ε = (n : ℝ) / 2 ∧
        ∀ (t : Fin n) (y : Fin n → Bool),
          |dyadicCompletionAvg φ (t.val + 1) (Function.update y t false) -
            dyadicCompletionAvg φ (t.val + 1) (Function.update y t true)| ≤ 1 := by
  constructor
  · rintro ⟨a, ha, hIcc, hloss⟩
    have hφ : φ = binaryPredLoss a := funext fun y ↦ (hloss y).symm
    subst hφ
    refine ⟨?_, fun t y ↦ ?_⟩
    · have h0 := dyadicCompletionAvg_binaryPredLoss ha hIcc (Nat.zero_le n) (fun _ ↦ false)
      rw [dyadicCompletionAvg_zero] at h0
      simpa using h0
    · rw [dyadicCompletionAvg_binaryPredLoss_sub ha hIcc t y, abs_le]
      rcases hIcc t y with ⟨h0, h1⟩
      constructor <;> linarith
  · rintro ⟨havg, hlip⟩
    exact ⟨coverRealizingPredictor φ, binaryPredLoss_coverRealizingPredictor havg hlip⟩

end AchievableLoss

/-! ### Cover's Minimax Optimal Equalizer Predictor and Asymptotics -/

section MinimaxEqualizer

/-- Cover's minimax sequential binary prediction regret over horizon $n$: half the uniform-average
absolute Rademacher walk displacement on $\{0, 1\}^n$. -/
noncomputable def coverMinimaxRegret (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, |∑ t : Fin n, rademacherSign (ε t)|)

/-- Definitional equality for `ProbabilityTheory.coverMinimaxRegret`. -/
lemma coverMinimaxRegret_def (n : ℕ) :
    coverMinimaxRegret n =
      (1 / 2 : ℝ) *
        ((2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, |∑ t : Fin n, rademacherSign (ε t)|) := by rfl

/-- At horizon $0$, Cover's minimax regret vanishes. -/
@[simp]
theorem coverMinimaxRegret_zero : coverMinimaxRegret 0 = 0 := by
  simp [coverMinimaxRegret_def]

/-- At horizon $1$, Cover's minimax regret equals $1 / 2$. -/
@[simp]
theorem coverMinimaxRegret_one : coverMinimaxRegret 1 = 1 / 2 := by
  rw [coverMinimaxRegret_def, pow_one]
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Equiv.sum_comp e, Fintype.sum_bool]
  simp [e]
  norm_num

/-- Complementarity between uniform-average hindsight minimum loss and `coverMinimaxRegret`:
their sum equals $n / 2$. -/
theorem avg_binaryHindsightMinLoss_add_coverMinimaxRegret (n : ℕ) :
    (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, binaryHindsightMinLoss y + coverMinimaxRegret n =
      (n : ℝ) / 2 := by
  have hpt : ∀ y : Fin n → Bool,
      binaryHindsightMinLoss y + (1 / 2 : ℝ) * |∑ t : Fin n, rademacherSign (y t)| =
        (n : ℝ) / 2 := by
    intro y
    rw [binaryHindsightMinLoss_eq_min_ones_zeros, sum_rademacherSign_eq_two_mul_card_true_sub]
    set S : ℝ := (#{t : Fin n | y t = true} : ℝ)
    rcases le_total (2 * S - n) 0 with hle | hge
    · rw [abs_of_nonpos hle, min_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hge, min_eq_right (by linarith)]; ring
  rw [coverMinimaxRegret_def]
  calc
    (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, binaryHindsightMinLoss y +
        (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, |∑ t : Fin n, rademacherSign (ε t)|)
      = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
          (binaryHindsightMinLoss y + (1 / 2 : ℝ) * |∑ t : Fin n, rademacherSign (y t)|) := by
          rw [sum_add_distrib, ← mul_sum]; ring
    _ = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * ((n : ℝ) / 2)) := by
          simp_rw [hpt, sum_univ_bool_fun]
    _ = (n : ℝ) / 2 := by
          rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]

/-- Every causal $[0, 1]$-valued predictor schedule $a$ has uniform-average cumulative regret
equal to `coverMinimaxRegret n`. -/
theorem avg_binaryPredRegret_eq_coverMinimaxRegret {n : ℕ} {a : Fin n → (Fin n → Bool) → ℝ}
    (ha : IsCausalSchedule a) (hIcc : ∀ t y, a t y ∈ Set.Icc 0 1) :
    (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, binaryPredRegret a y = coverMinimaxRegret n := by
  have hach : IsAchievableBinaryLoss (binaryPredLoss a) := ⟨a, ha, hIcc, fun _ ↦ rfl⟩
  have hloss_avg := (isAchievableBinaryLoss_iff.mp hach).1
  have hmin_avg := avg_binaryHindsightMinLoss_add_coverMinimaxRegret n
  simp_rw [binaryPredRegret_def, sum_sub_distrib, mul_sub]
  linarith

private lemma sum_abs_rademacherSign_eq_sum_choose (n : ℕ) :
    (∑ ε : Fin n → Bool, |∑ t : Fin n, rademacherSign (ε t)|) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (k : ℝ) - n| := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun ε ↦ {t : Fin n | ε t = true}
      invFun := fun A t ↦ decide (t ∈ A)
      left_inv := fun ε ↦ by ext t; cases h : ε t <;> simp [h]
      right_inv := fun A ↦ by ext t; simp }
  have he : ∀ ε : Fin n → Bool, |∑ t : Fin n, rademacherSign (ε t)| =
      |2 * (#(e ε) : ℝ) - n| := fun ε ↦ by
    rw [sum_rademacherSign_eq_two_mul_card_true_sub]; rfl
  simp_rw [he]
  rw [Equiv.sum_comp e (fun A : Finset (Fin n) ↦ |2 * (#A : ℝ) - n|)]
  have huniv : (univ : Finset (Finset (Fin n))) = (univ : Finset (Fin n)).powerset := by
    ext A; simp
  rw [huniv, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun A _ ↦ mem_range.mpr (Nat.lt_succ_of_le
      ((card_le_univ A).trans_eq (Fintype.card_fin n))))]
  refine sum_congr rfl fun k _ ↦ ?_
  have hpow : ({A ∈ (univ : Finset (Fin n)).powerset | #A = k} : Finset (Finset (Fin n))) =
      powersetCard k (univ : Finset (Fin n)) := by
    ext A; simp [mem_powersetCard]
  have hcongr : (∑ A ∈ powersetCard k (univ : Finset (Fin n)), |2 * (#A : ℝ) - n|) =
      ∑ _ ∈ powersetCard k (univ : Finset (Fin n)), |2 * (k : ℝ) - n| :=
    sum_congr rfl fun A hA ↦ by rw [(mem_powersetCard.mp hA).2]
  rw [hpow, hcongr, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Binomial closed form for Cover's minimax regret: for $n \ge 1$,
$V_n = \frac{n}{2^n} \binom{n - 1}{\lfloor n / 2 \rfloor}$. -/
theorem coverMinimaxRegret_eq_choose {n : ℕ} (hn : 1 ≤ n) :
    coverMinimaxRegret n = (n : ℝ) / (2 : ℝ) ^ n * ((n - 1).choose (n / 2) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  set L := (m + 1) / 2
  let g : ℕ → ℝ := fun k ↦ ((m + 1).choose k : ℝ) * |2 * (k : ℝ) - ((m + 1 : ℕ) : ℝ)|
  let F : ℕ → ℝ := fun j ↦ if j = 0 then 0 else ((m + 1 : ℕ) : ℝ) * (m.choose (j - 1) : ℝ)
  have hstep : ∀ k ≤ L, g k = F (k + 1) - F k := by
    intro k hk
    have hk2R : 2 * (k : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ 0 := by
      exact_mod_cast (by omega : (2 * k : ℤ) - (m + 1 : ℤ) ≤ 0)
    have habs : |2 * (k : ℝ) - ((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) - 2 * (k : ℝ) := by
      rw [abs_of_nonpos hk2R]; ring
    rcases eq_or_ne k 0 with rfl | hkne
    · dsimp only [g, F]
      rw [habs]
      norm_num
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have habsorb : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        have hnat : (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j :=
          (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq m j).symm
        exact_mod_cast hnat
      have hpasc : ((m + 1).choose (j + 1) : ℝ) =
          (m.choose j : ℝ) + (m.choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m j
      dsimp only [g, F]
      rw [habs]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hmul_pasc : ((m + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) + ((m + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) := by
        rw [hpasc, mul_add]
      push_cast at habsorb hmul_pasc ⊢
      linarith
  have hhalf : ∑ k ∈ range (L + 1), g k = ((m + 1 : ℕ) : ℝ) * (m.choose L : ℝ) := by
    have hcongr : ∑ k ∈ range (L + 1), g k = ∑ k ∈ range (L + 1), (F (k + 1) - F k) :=
      sum_congr rfl fun k hk ↦ hstep k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    rw [hcongr, sum_range_sub]
    simp [F]
  have hsym_g : ∀ k ≤ m + 1, g (m + 1 - k) = g k := by
    intro k hk
    dsimp only [g]
    rw [Nat.choose_symm hk, Nat.cast_sub hk, ← abs_neg]
    congr 2; ring
  have hfull : ∑ k ∈ range (m + 2), g k = 2 * (((m + 1 : ℕ) : ℝ) * (m.choose L : ℝ)) := by
    have hsplit : L + 1 ≤ m + 2 := by omega
    rw [← sum_range_add_sum_Ico g hsplit]
    rcases Nat.even_or_odd (m + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hL : L = q := by omega
      have hgL : g q = 0 := by
        dsimp only [g]; rw [hq]; push_cast
        have hzero : 2 * (q : ℝ) - ((q : ℝ) + (q : ℝ)) = 0 := by ring
        rw [hzero, abs_zero, mul_zero]
      have hupper : ∑ k ∈ Ico (q + 1) (m + 2), g k = ∑ j ∈ range q, g j := by
        refine sum_bij (fun k _ ↦ m + 1 - k)
          (fun k hk ↦ mem_range.mpr (by rw [mem_Ico] at hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [mem_Ico] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨m + 1 - j, mem_Ico.mpr ⟨by rw [mem_range] at hj; omega,
            by rw [mem_range] at hj; omega⟩, by rw [mem_range] at hj; omega⟩)
          (fun k hk ↦ (hsym_g k (by rw [mem_Ico] at hk; omega)).symm)
      rw [hL] at hhalf ⊢
      have hrange_q : ∑ j ∈ range (q + 1), g j = ∑ j ∈ range q, g j + g q := sum_range_succ g q
      linarith
    · have hL : L = q := by omega
      have hupper : ∑ k ∈ Ico (q + 1) (m + 2), g k = ∑ j ∈ range (q + 1), g j := by
        refine sum_bij (fun k _ ↦ m + 1 - k)
          (fun k hk ↦ mem_range.mpr (by rw [mem_Ico] at hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [mem_Ico] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨m + 1 - j, mem_Ico.mpr ⟨by rw [mem_range] at hj; omega,
            by rw [mem_range] at hj; omega⟩, by rw [mem_range] at hj; omega⟩)
          (fun k hk ↦ (hsym_g k (by rw [mem_Ico] at hk; omega)).symm)
      rw [hL] at hhalf ⊢
      linarith
  rw [coverMinimaxRegret_def, sum_abs_rademacherSign_eq_sum_choose]
  change (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ (m + 1) * ∑ k ∈ range (m + 2), g k) =
    ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) * ((m + 1 - 1).choose L : ℝ)
  rw [hfull, Nat.add_sub_cancel, inv_pow]
  ring

/-- Parity identity: consecutive odd and even horizons $2m + 1$ and $2m + 2$ have identical
minimax regret. -/
theorem coverMinimaxRegret_two_mul_add_two (m : ℕ) :
    coverMinimaxRegret (2 * m + 2) = coverMinimaxRegret (2 * m + 1) := by
  rw [coverMinimaxRegret_eq_choose (by omega), coverMinimaxRegret_eq_choose (by omega)]
  have hdiv1 : (2 * m + 2) / 2 = m + 1 := by omega
  have hdiv2 : (2 * m + 1) / 2 = m := by omega
  rw [Nat.add_sub_cancel, show 2 * m + 2 - 1 = 2 * m + 1 by omega, hdiv1, hdiv2]
  have habs : ((m + 1 : ℕ) : ℝ) * ((2 * m + 1).choose (m + 1) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
    have hnat : (2 * m + 1).choose (m + 1) * (m + 1) = (2 * m + 1) * (2 * m).choose m :=
      (Nat.add_one_mul_choose_eq (2 * m) m).symm
    exact_mod_cast (Nat.mul_comm _ _).trans hnat
  have h2m2 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hpow : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) := by rw [pow_succ']
  rw [h2m2, hpow]
  calc
    2 * ((m + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (2 * m + 1)) * ((2 * m + 1).choose (m + 1) : ℝ)
      = (((m + 1 : ℕ) : ℝ) * ((2 * m + 1).choose (m + 1) : ℝ)) / (2 : ℝ) ^ (2 * m + 1) := by ring
    _ = ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m + 1) * ((2 * m).choose m : ℝ) := by
      rw [habs]; ring

/-- Central-binomial formula at even horizons:
$V_{2m} = \frac{m}{2^{2m}} \binom{2m}{m}$ for every $m \in \mathbb{N}$. -/
theorem coverMinimaxRegret_two_mul (m : ℕ) :
    coverMinimaxRegret (2 * m) = (m : ℝ) / (2 : ℝ) ^ (2 * m) * ((2 * m).choose m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2, coverMinimaxRegret_two_mul_add_two k, coverMinimaxRegret_eq_choose (by omega)]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [Nat.add_sub_cancel, hdiv]
    have habs : ((k + 1 : ℕ) : ℝ) * ((2 * k + 2).choose (k + 1) : ℝ) =
        2 * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).choose k : ℝ)) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      have h2' := Nat.add_one_mul_choose_eq (2 * k) k
      rw [← Nat.choose_symm_half k] at h1
      have hnat : (k + 1) * (2 * k + 2).choose (k + 1) =
          2 * ((2 * k + 1) * (2 * k).choose k) := by
        calc
          (k + 1) * (2 * k + 2).choose (k + 1) = (2 * k + 2) * (2 * k + 1).choose (k + 1) := by
            linarith
          _ = 2 * ((2 * k + 1).choose (k + 1) * (k + 1)) := by ring
          _ = 2 * ((2 * k + 1) * (2 * k).choose k) := by rw [← h2']
      exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ (2 * k + 2) = 2 * (2 : ℝ) ^ (2 * k + 1) := by rw [pow_succ']
    rw [hpow]
    calc
      ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k + 1) * ((2 * k).choose k : ℝ)
        = (2 * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).choose k : ℝ))) /
            (2 * (2 : ℝ) ^ (2 * k + 1)) := by ring
      _ = ((k + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (2 * k + 1)) *
            ((2 * k + 2).choose (k + 1) : ℝ) := by
        rw [← habs]; ring

/-- Cover's minimax regret sequence $n \mapsto V_n$ is monotone nondecreasing on $\mathbb{N}$. -/
theorem coverMinimaxRegret_mono : Monotone coverMinimaxRegret := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, rfl⟩
    · have h2m : n = 2 * m := by omega
      subst h2m
      rw [coverMinimaxRegret_two_mul m, coverMinimaxRegret_eq_choose (by omega),
        Nat.add_sub_cancel, show (2 * m + 1) / 2 = m by omega, pow_succ']
      have hle : 2 * (m : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hfac_nonneg : 0 ≤ ((2 * m).choose m : ℝ) / (2 * (2 : ℝ) ^ (2 * m)) := by positivity
      calc
        (m : ℝ) / (2 : ℝ) ^ (2 * m) * ((2 * m).choose m : ℝ)
          = (2 * (m : ℝ)) * (((2 * m).choose m : ℝ) / (2 * (2 : ℝ) ^ (2 * m))) := by ring
        _ ≤ ((2 * m + 1 : ℕ) : ℝ) * (((2 * m).choose m : ℝ) / (2 * (2 : ℝ) ^ (2 * m))) :=
          mul_le_mul_of_nonneg_right hle hfac_nonneg
        _ = ((2 * m + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (2 * m)) * ((2 * m).choose m : ℝ) := by ring
    · exact (coverMinimaxRegret_two_mul_add_two m).symm.le

/-- For every positive horizon $n \ge 1$, Cover's minimax regret is at least $1 / 2$. -/
theorem coverMinimaxRegret_ge_half {n : ℕ} (hn : 1 ≤ n) : 1 / 2 ≤ coverMinimaxRegret n :=
  coverMinimaxRegret_one ▸ coverMinimaxRegret_mono hn

private lemma coverMinimaxRegret_two_mul_eq_stirlingSeq {m : ℕ} (hm : 1 ≤ m) :
    coverMinimaxRegret (2 * m) =
      Real.sqrt ((m : ℝ) / Real.pi) *
        ((Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) /
          (Stirling.stirlingSeq m / Real.sqrt Real.pi) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hchoose : ((2 * m).choose m : ℝ) = ((2 * m).factorial : ℝ) / (m.factorial : ℝ) ^ 2 := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at hnat
    have hcast : (((2 * m).choose m * m.factorial * m.factorial : ℕ) : ℝ) =
        ((2 * m).factorial : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [eq_div_iff (pow_ne_zero 2 hfac_pos.ne')]
    linarith [show ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 =
      ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) by ring]
  have hst_m : ((m.factorial : ℝ)) =
      Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hst_2m : (((2 * m).factorial : ℝ)) = Stirling.stirlingSeq (2 * m) *
      (Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) * (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hpow_2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (2 : ℝ) ^ (2 * m) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    push_cast
    rw [mul_div_assoc, mul_pow, pow_mul' ((m : ℝ) / Real.exp 1) 2 m]
  have hsqrt_4m : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt m := by
    push_cast
    rw [show (2 : ℝ) * (2 * (m : ℝ)) = (2 : ℝ) ^ 2 * (m : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsq_sqrt2m : (Real.sqrt (2 * (m : ℝ))) ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  rw [coverMinimaxRegret_two_mul m, hchoose, hst_2m, hst_m, hpow_2m, hsqrt_4m, mul_pow, mul_pow,
    hsq_sqrt2m]
  have hexp_ne : (((m : ℝ) / Real.exp 1) ^ m) ^ 2 ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hsqrt_div : Real.sqrt ((m : ℝ) / Real.pi) = Real.sqrt m / Real.sqrt Real.pi :=
    Real.sqrt_div hm_pos.le Real.pi
  rw [hsqrt_div]
  field_simp [hm_pos.ne', hpi_pos.ne', hexp_ne, h2pow_ne, Real.pi_pos.ne']

private lemma coverMinimaxRegret_two_mul_bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt ((2 * (m : ℝ)) / (2 * Real.pi)) - 1 / 4 ≤ coverMinimaxRegret (2 * m) ∧
      coverMinimaxRegret (2 * m) ≤ Real.sqrt ((2 * (m : ℝ)) / (2 * Real.pi)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2_cancel : Real.sqrt ((2 * (m : ℝ)) / (2 * Real.pi)) = Real.sqrt ((m : ℝ) / Real.pi) := by
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [h2_cancel]
  set u₂ := Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi
  set u₁ := Stirling.stirlingSeq m / Real.sqrt Real.pi
  have hu₁_ge : 1 ≤ u₁ := (one_le_div hpi_pos).mpr (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hu₂_ge : 1 ≤ u₂ := (one_le_div hpi_pos).mpr (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hu₂_le_u₁ : u₂ ≤ u₁ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hanti : Stirling.stirlingSeq ((2 * k + 1) + 1) ≤ Stirling.stirlingSeq (k + 1) :=
      Stirling.stirlingSeq'_antitone (by omega : k ≤ 2 * k + 1)
    rw [show (2 * k + 1) + 1 = 2 * (k + 1) by ring] at hanti
    exact div_le_div_of_nonneg_right hanti hpi_pos.le
  have hrat_le_one : u₂ / u₁ ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hlog_ge : -(1 / (6 * (m : ℝ))) ≤ Real.log (u₂ / u₁ ^ 2) := by
    have hlog2 := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg (by omega : 1 ≤ 2 * m)
    have hlog1 := Stirling.log_stirlingSeq_div_sqrt_pi_le hm
    change 0 ≤ Real.log u₂ at hlog2
    change Real.log u₁ ≤ 1 / (12 * (m : ℝ)) at hlog1
    have hdiv : 2 * (1 / (12 * (m : ℝ))) = 1 / (6 * (m : ℝ)) := by ring
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith
  have hrat_ge : 1 - 1 / (6 * (m : ℝ)) ≤ u₂ / u₁ ^ 2 := by
    calc
      1 - 1 / (6 * (m : ℝ)) = -(1 / (6 * (m : ℝ))) + 1 := by ring
      _ ≤ Real.exp (-(1 / (6 * (m : ℝ)))) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log (u₂ / u₁ ^ 2)) := Real.exp_le_exp.mpr hlog_ge
      _ = u₂ / u₁ ^ 2 := Real.exp_log (by positivity)
  rw [coverMinimaxRegret_two_mul_eq_stirlingSeq hm]
  change Real.sqrt ((m : ℝ) / Real.pi) - 1 / 4 ≤ Real.sqrt ((m : ℝ) / Real.pi) * (u₂ / u₁ ^ 2) ∧
    Real.sqrt ((m : ℝ) / Real.pi) * (u₂ / u₁ ^ 2) ≤ Real.sqrt ((m : ℝ) / Real.pi)
  refine ⟨?_, mul_le_of_le_one_right (Real.sqrt_nonneg _) hrat_le_one⟩
  have herr_le : Real.sqrt ((m : ℝ) / Real.pi) * (1 / (6 * (m : ℝ))) ≤ 1 / 4 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq : (Real.sqrt ((m : ℝ) / Real.pi) * (1 / (6 * (m : ℝ)))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hden : 0 < 36 * Real.pi * (m : ℝ) := by positivity
      calc
        (m : ℝ) / Real.pi * (1 / (6 * (m : ℝ))) ^ 2
          = 1 / (36 * Real.pi * (m : ℝ)) := by field_simp [hm_pos.ne', Real.pi_pos.ne']; ring
        _ ≤ 1 / 16 := by
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]
          nlinarith
        _ = (1 / 4 : ℝ) ^ 2 := by norm_num
    have hnn : 0 ≤ Real.sqrt ((m : ℝ) / Real.pi) * (1 / (6 * (m : ℝ))) := by positivity
    nlinarith [sq_nonneg (1 / 4 - Real.sqrt ((m : ℝ) / Real.pi) * (1 / (6 * (m : ℝ))))]
  have hmul := mul_le_mul_of_nonneg_left hrat_ge (Real.sqrt_nonneg ((m : ℝ) / Real.pi))
  linarith

/-- **Quantitative Robbins--Stirling approximation for Cover's minimax regret**: for every horizon
$n \in \mathbb{N}$, $|V_n - \sqrt{n / (2\pi)}| \le 1 / 4$. -/
theorem abs_coverMinimaxRegret_sub_sqrt_le (n : ℕ) :
    |coverMinimaxRegret n - Real.sqrt ((n : ℝ) / (2 * Real.pi))| ≤ 1 / 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨k, rfl⟩
    · have hm_pos : 1 ≤ m := by omega
      have h2m : n = 2 * m := by omega
      subst h2m
      obtain ⟨hlo, hhi⟩ := coverMinimaxRegret_two_mul_bounds hm_pos
      push_cast
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · set m := k + 1
      have hm_pos : 1 ≤ m := by omega
      obtain ⟨hlo, hhi⟩ := coverMinimaxRegret_two_mul_bounds hm_pos
      have hpar : coverMinimaxRegret (2 * k + 1) = coverMinimaxRegret (2 * m) := by
        rw [show 2 * m = 2 * k + 2 by dsimp [m]; ring, coverMinimaxRegret_two_mul_add_two]
      set A_even := Real.sqrt ((2 * (m : ℝ)) / (2 * Real.pi))
      set A_odd := Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (2 * Real.pi))
      have hodd_le_even : A_odd ≤ A_even := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
        dsimp [m]; push_cast; linarith
      have heven_le_odd : A_even - 1 / 4 ≤ A_odd := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hodd_ge_third : (1 / 3 : ℝ) ≤ A_odd := by
          have hk1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
          have h19 : (1 / 3 : ℝ) ^ 2 ≤ (((2 * k + 1 : ℕ) : ℝ) / (2 * Real.pi)) := by
            rw [div_pow, le_div_iff₀ (by positivity)]
            linarith
          exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)) ▸ Real.sqrt_le_sqrt h19
        have hsq : A_even ^ 2 ≤ (A_odd + 1 / 4) ^ 2 := by
          have hev_sq : A_even ^ 2 = (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi) := by
            dsimp [A_even, m]
            rw [Real.sq_sqrt (by positivity)]
            congr 1; push_cast; ring
          have hod_sq : A_odd ^ 2 = ((2 * k + 1 : ℕ) : ℝ) / (2 * Real.pi) :=
            Real.sq_sqrt (by positivity)
          have h1_div_2pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
            linarith
          calc
            A_even ^ 2 = A_odd ^ 2 + 1 / (2 * Real.pi) := by rw [hev_sq, hod_sq, add_div]
            _ ≤ A_odd ^ 2 + (2 * (1 / 4) * A_odd + (1 / 4) ^ 2) := by linarith
            _ = (A_odd + 1 / 4) ^ 2 := by ring
        have hnn : 0 ≤ A_odd + 1 / 4 := by positivity
        nlinarith [Real.sqrt_nonneg ((2 * (m : ℝ)) / (2 * Real.pi)),
          sq_nonneg (A_odd + 1 / 4 - A_even)]
      rw [hpar, abs_sub_le_iff]
      constructor <;> linarith

/-- **Asymptotic minimax regret ratio**: $V_n / \sqrt{n / (2\pi)} \to 1$ as $n \to \infty$. -/
theorem tendsto_coverMinimaxRegret_div_sqrt :
    Tendsto (fun n : ℕ ↦ coverMinimaxRegret n / Real.sqrt ((n : ℝ) / (2 * Real.pi)))
      atTop (𝓝 1) := by
  have hlim_zero : Tendsto (fun n : ℕ ↦
      (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) / (2 * Real.pi))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)⁻¹) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi))) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp hlin).congr fun n ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv]
    simpa using tendsto_const_nhds.div_atTop hsqrt_top
  have hsub_zero : Tendsto (fun n : ℕ ↦
      coverMinimaxRegret n / Real.sqrt ((n : ℝ) / (2 * Real.pi)) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hlim_zero
    have hpos : 0 < Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    rw [Real.norm_eq_abs, div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (abs_coverMinimaxRegret_sub_sqrt_le n) hpos.le
  simpa using hsub_zero.add_const (1 : ℝ)

private lemma abs_binaryHindsightMinLoss_update_sub_le {n : ℕ} (ε : Fin n → Bool) (t : Fin n) :
    |binaryHindsightMinLoss (Function.update ε t false) -
      binaryHindsightMinLoss (Function.update ε t true)| ≤ 1 := by
  set k := #{s : Fin n | s ≠ t ∧ ε s = true}
  have hfalse : #{s : Fin n | Function.update ε t false s = true} = k := by
    congr 1; ext s
    simp only [mem_filter, mem_univ, true_and]
    rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]
  have htrue : #{s : Fin n | Function.update ε t true s = true} = k + 1 := by
    have hfilt : univ.filter (fun s : Fin n ↦ Function.update ε t true s = true) =
        insert t (univ.filter (fun s : Fin n ↦ s ≠ t ∧ ε s = true)) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]
    have hnotmem : t ∉ univ.filter (fun s : Fin n ↦ s ≠ t ∧ ε s = true) := by simp [mem_filter]
    rw [hfilt, card_insert_of_notMem hnotmem]
  rw [binaryHindsightMinLoss_eq_min_ones_zeros, binaryHindsightMinLoss_eq_min_ones_zeros,
    hfalse, htrue]
  push_cast
  rcases le_total (k : ℝ) ((n : ℝ) - k) with h1 | h1 <;>
    rcases le_total ((k : ℝ) + 1) ((n : ℝ) - ((k : ℝ) + 1)) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; norm_num
  · rw [min_eq_left h1, min_eq_right h2, abs_le]; constructor <;> linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_le]; constructor <;> linarith
  · rw [min_eq_right h1, min_eq_right h2]; ring_nf; norm_num

/-- Cover's minimax optimal sequential binary predictor over horizon $n$, defined as Cover's
realizing predictor for the constant-regret target profile $y \mapsto L_n^*(y) + V_n$. -/
noncomputable def coverBinaryPredictor (n : ℕ) : Fin n → (Fin n → Bool) → ℝ :=
  coverRealizingPredictor (fun y ↦ binaryHindsightMinLoss y + coverMinimaxRegret n)

/-- Definitional equality for `ProbabilityTheory.coverBinaryPredictor`. -/
lemma coverBinaryPredictor_def (n : ℕ) :
    coverBinaryPredictor n =
      coverRealizingPredictor (fun y ↦ binaryHindsightMinLoss y + coverMinimaxRegret n) := by rfl

private lemma coverBinaryPredictor_spec (n : ℕ) :
    IsCausalSchedule (coverBinaryPredictor n) ∧
      (∀ t y, coverBinaryPredictor n t y ∈ Set.Icc 0 1) ∧
      ∀ y, binaryPredLoss (coverBinaryPredictor n) y =
        binaryHindsightMinLoss y + coverMinimaxRegret n := by
  rw [coverBinaryPredictor_def]
  refine binaryPredLoss_coverRealizingPredictor ?_ ?_
  · have hconst : (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, coverMinimaxRegret n =
        coverMinimaxRegret n := by
      rw [sum_univ_bool_fun, ← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [sum_add_distrib, mul_add, hconst]
    exact avg_binaryHindsightMinLoss_add_coverMinimaxRegret n
  · intro t y
    rw [dyadicCompletionAvg_add, dyadicCompletionAvg_add, dyadicCompletionAvg_const,
      dyadicCompletionAvg_const, add_sub_add_right_eq_sub]
    set F₀ : Finset (Fin n → Bool) :=
      {ε : Fin n → Bool | ∀ s : Fin n, s.val < t.val + 1 → ε s = Function.update y t false s}
    set F₁ : Finset (Fin n → Bool) :=
      {ε : Fin n → Bool | ∀ s : Fin n, s.val < t.val + 1 → ε s = Function.update y t true s}
    have hbij : ∑ ε ∈ F₁, binaryHindsightMinLoss ε =
        ∑ ε ∈ F₀, binaryHindsightMinLoss (flipCoord t ε) := by
      refine (sum_bij (fun ε _ ↦ flipCoord t ε) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro ε hε
        simp only [F₀, F₁, mem_filter, mem_univ, true_and] at hε ⊢
        intro s hs
        obtain rfl | hne := eq_or_ne t s
        · have ht0 : ε t = false := by simpa using hε t (Nat.lt_succ_self _)
          simp [flipCoord, ht0]
        · simpa [flipCoord, Function.update_of_ne hne.symm] using hε s hs
      · intro _ _ _ _ h; exact (flipCoord t).injective h
      · intro ε hε
        refine ⟨flipCoord t ε, ?_, (flipCoord t).apply_symm_apply ε⟩
        simp only [F₀, F₁, mem_filter, mem_univ, true_and] at hε ⊢
        intro s hs
        obtain rfl | hne := eq_or_ne t s
        · have ht1 : ε t = true := by simpa using hε t (Nat.lt_succ_self _)
          simp [flipCoord, ht1]
        · simpa [flipCoord, Function.update_of_ne hne.symm] using hε s hs
    rw [dyadicCompletionAvg_def, dyadicCompletionAvg_def]
    change |(2 : ℝ)⁻¹ ^ (n - min (t.val + 1) n) * ∑ ε ∈ F₀, binaryHindsightMinLoss ε -
      (2 : ℝ)⁻¹ ^ (n - min (t.val + 1) n) * ∑ ε ∈ F₁, binaryHindsightMinLoss ε| ≤ 1
    rw [hbij, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    calc
      (2 : ℝ)⁻¹ ^ (n - min (t.val + 1) n) *
          |∑ ε ∈ F₀, (binaryHindsightMinLoss ε - binaryHindsightMinLoss (flipCoord t ε))|
        ≤ (2 : ℝ)⁻¹ ^ (n - min (t.val + 1) n) *
            ∑ ε ∈ F₀, |binaryHindsightMinLoss ε - binaryHindsightMinLoss (flipCoord t ε)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ (n - min (t.val + 1) n) * ∑ _ ∈ F₀, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun ε hε ↦ ?_) (by positivity)
          have ht0 : ε t = false := by
            have := (mem_filter.mp hε).2 t (Nat.lt_succ_self _)
            simpa using this
          have hupd0 : Function.update ε t false = ε := by
            ext s; rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]
          have hupd1 : flipCoord t ε = Function.update ε t true := by
            ext s
            rcases eq_or_ne s t with rfl | hne <;> simp [flipCoord, Function.update_of_ne, *]
          have heq_abs :
              |binaryHindsightMinLoss ε - binaryHindsightMinLoss (flipCoord t ε)| =
                |binaryHindsightMinLoss (Function.update ε t false) -
                  binaryHindsightMinLoss (Function.update ε t true)| := by
            rw [hupd1]
            nth_rw 1 [← hupd0]
          rw [heq_abs]
          exact abs_binaryHindsightMinLoss_update_sub_le ε t
      _ = dyadicCompletionAvg (fun _ ↦ (1 : ℝ)) (t.val + 1) (Function.update y t false) := rfl
      _ = 1 := dyadicCompletionAvg_const 1 _ _

/-- Cover's binary predictor is a causal schedule. -/
theorem isCausalSchedule_coverBinaryPredictor (n : ℕ) :
    IsCausalSchedule (coverBinaryPredictor n) :=
  (coverBinaryPredictor_spec n).1

/-- Every forecast produced by Cover's binary predictor lies in $[0, 1]$. -/
theorem coverBinaryPredictor_mem_Icc (n : ℕ) (t : Fin n) (y : Fin n → Bool) :
    coverBinaryPredictor n t y ∈ Set.Icc 0 1 :=
  (coverBinaryPredictor_spec n).2.1 t y

/-- Cover's binary predictor realizes cumulative loss $L_n^*(y) + V_n$ on every sequence $y$. -/
theorem binaryPredLoss_coverBinaryPredictor (n : ℕ) (y : Fin n → Bool) :
    binaryPredLoss (coverBinaryPredictor n) y =
      binaryHindsightMinLoss y + coverMinimaxRegret n :=
  (coverBinaryPredictor_spec n).2.2 y

/-- **Equalizer regret property**: Cover's binary predictor achieves exact constant regret
`coverMinimaxRegret n` on every binary sequence $y \in \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
theorem binaryPredRegret_coverBinaryPredictor (n : ℕ) (y : Fin n → Bool) :
    binaryPredRegret (coverBinaryPredictor n) y = coverMinimaxRegret n := by
  rw [binaryPredRegret_def, binaryPredLoss_coverBinaryPredictor, add_sub_cancel_left]

/-- **Exact minimax optimality**: for every causal $[0, 1]$-valued predictor schedule $a$, there
exists a binary sequence $y \in \mathrm{Fin}\,n \to \mathrm{Bool}$ on which `binaryPredRegret a y`
is at least `coverMinimaxRegret n`. -/
theorem exists_seq_coverMinimaxRegret_le_binaryPredRegret {n : ℕ}
    {a : Fin n → (Fin n → Bool) → ℝ} (ha : IsCausalSchedule a)
    (hIcc : ∀ t y, a t y ∈ Set.Icc 0 1) :
    ∃ y : Fin n → Bool, coverMinimaxRegret n ≤ binaryPredRegret a y := by
  by_contra! hlt
  have havg := avg_binaryPredRegret_eq_coverMinimaxRegret ha hIcc
  have hsum_lt : (∑ y : Fin n → Bool, binaryPredRegret a y) <
      ∑ _ : Fin n → Bool, coverMinimaxRegret n :=
    sum_lt_sum_of_nonempty univ_nonempty fun y _ ↦ hlt y
  have hconst : (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, coverMinimaxRegret n =
      coverMinimaxRegret n := by
    rw [sum_univ_bool_fun, ← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
  have hmul_lt : (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, binaryPredRegret a y <
      (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, coverMinimaxRegret n :=
    mul_lt_mul_of_pos_left hsum_lt (by positivity)
  linarith

/-- Concrete non-vacuity witness: for every positive horizon $n \ge 1$, the zero-regret hindsight
minimum loss profile `binaryHindsightMinLoss` is not achievable by any causal $[0, 1]$-valued
predictor schedule. -/
theorem not_isAchievableBinaryLoss_binaryHindsightMinLoss {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAchievableBinaryLoss (binaryHindsightMinLoss (n := n)) := by
  intro hach
  have havg := (isAchievableBinaryLoss_iff.mp hach).1
  have hsum := avg_binaryHindsightMinLoss_add_coverMinimaxRegret n
  have hge := coverMinimaxRegret_ge_half hn
  linarith

end MinimaxEqualizer

end ProbabilityTheory
