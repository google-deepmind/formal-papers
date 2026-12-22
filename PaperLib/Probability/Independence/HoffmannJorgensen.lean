module

public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lévy and Hoffmann–Jørgensen Maximal Inequalities

Moment-free and $L^1$ maximal inequalities for partial sums of mutually independent random vectors
in second-countable Borel-measurable seminormed additive commutative groups, together with
independent-maximum lower tail bounds and sharp Rademacher and non-symmetric witnesses. Countable
empirical-supremum transfers and Montgomery–Smith's i.i.d. maximal inequality are proved in
`PaperLib.Probability.Independence.MontgomerySmith`.

## Main declarations

- `ProbabilityTheory.maxPartialNorm`, `ProbabilityTheory.maxSingleNorm`,
  `ProbabilityTheory.partialSup`, `ProbabilityTheory.maxPartialSup`,
  `ProbabilityTheory.maxSingleSup`: maximal partial-sum and single-coordinate norms and empirical
  suprema, with `@[simp]` comparison characterizations and a.e.-measurability lemmas.
- `ProbabilityTheory.measureReal_maxPartialNorm_gt_le_two_mul`,
  `ProbabilityTheory.measureReal_maxPartialNorm_ge_le_two_mul`,
  `ProbabilityTheory.measureReal_maxSingleNorm_gt_le_two_mul`,
  `ProbabilityTheory.measureReal_maxSingleNorm_ge_le_two_mul`: Lévy's maximal inequalities for
  partial sums and summands of independent symmetric random vectors in real seminormed spaces.
- `ProbabilityTheory.one_sub_exp_neg_one_mul_min_le_measureReal_maxSingleNorm_gt`,
  `ProbabilityTheory.half_min_sum_le_measureReal_maxSingleNorm_gt`,
  `ProbabilityTheory.one_sub_exp_neg_one_mul_min_le_measureReal_maxSingleNorm_ge`,
  `ProbabilityTheory.half_min_sum_le_measureReal_maxSingleNorm_ge`: lower tail bounds for the
  maximum norm of mutually independent random vectors.
- `ProbabilityTheory.measureReal_maxPartialNorm_gt_three_mul_add_le`,
  `ProbabilityTheory.measureReal_maxPartialNorm_gt_two_mul_add_le_of_symm`,
  `ProbabilityTheory.measureReal_norm_sum_gt_two_mul_add_le_of_symm`,
  `ProbabilityTheory.integral_maxPartialNorm_le`,
  `ProbabilityTheory.integral_norm_sum_le`: Hoffmann–Jørgensen tail and $L^1$ maximal inequalities.
- `ProbabilityTheory.exists_rademacher_levy_tight`,
  `ProbabilityTheory.exists_nonsymmetric_indep_levy_counterexample`: tightness of the constant $2$
  and necessity of symmetry in Lévy's maximal inequality.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

section Definitions

/-- Maximal partial-sum norm $\max_{0 \le k \le n} \|\sum_{i < k} X_i(\omega)\|$ of a finite
sequence $X : \mathrm{Fin}\,n \to \Omega \to E$. -/
noncomputable def maxPartialNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
    ‖∑ i : Fin n with i.val < k, X i ω‖

/-- Unfolding definition of `ProbabilityTheory.maxPartialNorm`. -/
theorem maxPartialNorm_def {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) :
    maxPartialNorm X ω = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
      ‖∑ i : Fin n with i.val < k, X i ω‖ := by rfl

@[simp, grind =]
theorem lt_maxPartialNorm_iff {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    {X : Fin n → Ω → E} {ω : Ω} {t : ℝ} :
    t < maxPartialNorm X ω ↔ ∃ k ≤ n, t < ‖∑ i : Fin n with i.val < k, X i ω‖ := by
  simp only [maxPartialNorm_def, Finset.lt_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]

@[simp, grind =]
theorem maxPartialNorm_le_iff {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    {X : Fin n → Ω → E} {ω : Ω} {t : ℝ} :
    maxPartialNorm X ω ≤ t ↔ ∀ k ≤ n, ‖∑ i : Fin n with i.val < k, X i ω‖ ≤ t := by
  simp only [maxPartialNorm_def, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

@[simp, grind =]
theorem le_maxPartialNorm_iff {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    {X : Fin n → Ω → E} {ω : Ω} {t : ℝ} :
    t ≤ maxPartialNorm X ω ↔ ∃ k ≤ n, t ≤ ‖∑ i : Fin n with i.val < k, X i ω‖ := by
  simp only [maxPartialNorm_def, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Every partial-sum norm up to horizon $k \le n$ is bounded by `maxPartialNorm`. -/
theorem norm_sum_lt_le_maxPartialNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) {k : ℕ} (hk : k ≤ n) :
    ‖∑ i : Fin n with i.val < k, X i ω‖ ≤ maxPartialNorm X ω :=
  (maxPartialNorm_le_iff.mp le_rfl) k hk

/-- `maxPartialNorm` is pointwise nonnegative. -/
theorem maxPartialNorm_nonneg {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) : 0 ≤ maxPartialNorm X ω :=
  (norm_nonneg _).trans (norm_sum_lt_le_maxPartialNorm X ω (Nat.zero_le n))

/-- The full-sum norm $\|\sum_{i : \mathrm{Fin}\,n} X_i(\omega)\|$ is bounded by
`maxPartialNorm`. -/
theorem norm_sum_le_maxPartialNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) : ‖∑ i : Fin n, X i ω‖ ≤ maxPartialNorm X ω := by
  have h := norm_sum_lt_le_maxPartialNorm X ω (le_rfl : n ≤ n)
  rwa [Finset.filter_true_of_mem fun i _ ↦ i.isLt] at h

/-- Maximal single-coordinate norm $\max_{i < n} \|X_i(\omega)\|$ (with convention $0$ when
$n = 0$). -/
noncomputable def maxSingleNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) : ℝ :=
  (Finset.univ : Finset (Option (Fin n))).sup' Finset.univ_nonempty
    fun o ↦ o.elim 0 fun i ↦ ‖X i ω‖

/-- Unfolding definition of `ProbabilityTheory.maxSingleNorm`. -/
theorem maxSingleNorm_def {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) :
    maxSingleNorm X ω = (Finset.univ : Finset (Option (Fin n))).sup' Finset.univ_nonempty
      fun o ↦ o.elim 0 fun i ↦ ‖X i ω‖ := by rfl

@[simp, grind =]
theorem maxSingleNorm_le_iff {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    {X : Fin n → Ω → E} {ω : Ω} {t : ℝ} :
    maxSingleNorm X ω ≤ t ↔ 0 ≤ t ∧ ∀ i : Fin n, ‖X i ω‖ ≤ t := by
  rw [maxSingleNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h ↦ ⟨by simpa using h none (Finset.mem_univ _),
      fun i ↦ by simpa using h (some i) (Finset.mem_univ _)⟩,
    fun ⟨ht0, hi⟩ o _ ↦ o.casesOn ht0 hi⟩

/-- `maxSingleNorm` is pointwise nonnegative. -/
theorem maxSingleNorm_nonneg {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) : 0 ≤ maxSingleNorm X ω :=
  (maxSingleNorm_le_iff.mp le_rfl).1

/-- Every coordinate norm $\|X_i(\omega)\|$ is bounded by `maxSingleNorm`. -/
theorem norm_le_maxSingleNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) (i : Fin n) : ‖X i ω‖ ≤ maxSingleNorm X ω :=
  (maxSingleNorm_le_iff.mp le_rfl).2 i

theorem lt_maxSingleNorm_iff {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    {X : Fin n → Ω → E} {ω : Ω} {t : ℝ} (ht : 0 ≤ t) :
    t < maxSingleNorm X ω ↔ ∃ i : Fin n, t < ‖X i ω‖ := by
  rw [← not_iff_not, not_lt, maxSingleNorm_le_iff, not_exists]; simp only [ht, true_and, not_lt]

theorem le_maxSingleNorm_iff {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    {X : Fin n → Ω → E} {ω : Ω} {t : ℝ} (ht : 0 < t) :
    t ≤ maxSingleNorm X ω ↔ ∃ i : Fin n, t ≤ ‖X i ω‖ := by
  rw [maxSingleNorm_def, Finset.le_sup'_iff]
  exact ⟨fun ⟨o, _, hi⟩ ↦ o.casesOn (fun h ↦ absurd h (not_le_of_gt ht)) (fun i h ↦ ⟨i, h⟩) hi,
    fun ⟨i, hi⟩ ↦ ⟨some i, Finset.mem_univ _, hi⟩⟩

/-- Pointwise bound `maxPartialNorm X ω ≤ n * maxSingleNorm X ω`. -/
theorem maxPartialNorm_le_mul_maxSingleNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) :
    maxPartialNorm X ω ≤ (n : ℝ) * maxSingleNorm X ω := by
  rw [maxPartialNorm_le_iff]; intro k _
  calc ‖∑ i : Fin n with i.val < k, X i ω‖
      ≤ ∑ _i : Fin n with _i.val < k, maxSingleNorm X ω :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_le_maxSingleNorm X ω i)
    _ ≤ (n : ℝ) * maxSingleNorm X ω := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
          (maxSingleNorm_nonneg X ω)

private lemma fin_sum_prefix_succ_sub {n : ℕ} {α : Type*} [AddCommGroup α]
    (g : Fin n → α) (i : Fin n) :
    (∑ j : Fin n with j.val < i.val + 1, g j) - (∑ j : Fin n with j.val < i.val, g j) = g i := by
  have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) ⊆
      Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  have hsdiff : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) \
      Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) = {i} := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff, Finset.sum_singleton]

/-- Pointwise bound `maxSingleNorm X ω ≤ 2 * maxPartialNorm X ω`. -/
theorem maxSingleNorm_le_two_mul_maxPartialNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) :
    maxSingleNorm X ω ≤ 2 * maxPartialNorm X ω := by
  rw [maxSingleNorm_le_iff]
  refine ⟨by linarith [maxPartialNorm_nonneg X ω], fun i ↦ ?_⟩
  rw [← fin_sum_prefix_succ_sub (fun j ↦ X j ω) i]
  linarith [norm_sub_le (∑ j : Fin n with j.val < i.val + 1, X j ω)
    (∑ j : Fin n with j.val < i.val, X j ω),
    norm_sum_lt_le_maxPartialNorm X ω (Nat.succ_le_of_lt i.isLt),
    norm_sum_lt_le_maxPartialNorm X ω i.isLt.le]

/-- Empirical supremum $\sup_{j \in \iota} |\sum_{i < k} f_j(X_i(\omega))|$ of partial sums up to
horizon $k$ over an index type $\iota$ (equal to $0$ if $\iota$ is empty or unbounded above). -/
noncomputable def partialSup {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (k : ℕ) (ω : Ω) : ℝ :=
  ⨆ j : ι, |∑ i : Fin n with i.val < k, f j (X i ω)|

/-- Unfolding definition of `ProbabilityTheory.partialSup`. -/
theorem partialSup_def {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (k : ℕ) (ω : Ω) :
    partialSup f X k ω = ⨆ j : ι, |∑ i : Fin n with i.val < k, f j (X i ω)| := by rfl

/-- `partialSup` at horizon $0$ vanishes identically. -/
@[simp, grind =]
theorem partialSup_zero {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) : partialSup f X 0 ω = 0 := by
  simp [partialSup_def]

/-- `partialSup` is pointwise nonnegative. -/
theorem partialSup_nonneg {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (k : ℕ) (ω : Ω) : 0 ≤ partialSup f X k ω :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Maximal empirical partial-sum supremum $\max_{0 \le k \le n} \sup_{j \in \iota}
|\sum_{i < k} f_j(X_i(\omega))|$. -/
noncomputable def maxPartialSup {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ partialSup f X k ω

/-- Unfolding definition of `ProbabilityTheory.maxPartialSup`. -/
theorem maxPartialSup_def {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) :
    maxPartialSup f X ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ partialSup f X k ω := by
  rfl

@[simp, grind =]
theorem lt_maxPartialSup_iff {n : ℕ} {ι Ω S : Type*}
    {f : ι → S → ℝ} {X : Fin n → Ω → S} {ω : Ω} {t : ℝ} :
    t < maxPartialSup f X ω ↔ ∃ k ≤ n, t < partialSup f X k ω := by
  simp only [maxPartialSup_def, Finset.lt_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]

@[simp, grind =]
theorem maxPartialSup_le_iff {n : ℕ} {ι Ω S : Type*}
    {f : ι → S → ℝ} {X : Fin n → Ω → S} {ω : Ω} {t : ℝ} :
    maxPartialSup f X ω ≤ t ↔ ∀ k ≤ n, partialSup f X k ω ≤ t := by
  simp only [maxPartialSup_def, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

@[simp, grind =]
theorem le_maxPartialSup_iff {n : ℕ} {ι Ω S : Type*}
    {f : ι → S → ℝ} {X : Fin n → Ω → S} {ω : Ω} {t : ℝ} :
    t ≤ maxPartialSup f X ω ↔ ∃ k ≤ n, t ≤ partialSup f X k ω := by
  simp only [maxPartialSup_def, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Every prefix supremum up to horizon $k \le n$ is bounded by `maxPartialSup`. -/
theorem partialSup_le_maxPartialSup {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) {k : ℕ} (hk : k ≤ n) :
    partialSup f X k ω ≤ maxPartialSup f X ω :=
  (maxPartialSup_le_iff.mp le_rfl) k hk

/-- `maxPartialSup` is pointwise nonnegative. -/
theorem maxPartialSup_nonneg {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) : 0 ≤ maxPartialSup f X ω :=
  (partialSup_nonneg f X 0 ω).trans (partialSup_le_maxPartialSup f X ω (Nat.zero_le n))

/-- Maximal single-coordinate empirical envelope
$\max_{i < n} \sup_{j \in \iota} |f_j(X_i(\omega))|$ (equal to $0$ when $n = 0$). -/
noncomputable def maxSingleSup {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) : ℝ :=
  (Finset.univ : Finset (Option (Fin n))).sup' Finset.univ_nonempty
    fun o ↦ o.elim 0 fun i ↦ ⨆ j : ι, |f j (X i ω)|

/-- Unfolding definition of `ProbabilityTheory.maxSingleSup`. -/
theorem maxSingleSup_def {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) :
    maxSingleSup f X ω = (Finset.univ : Finset (Option (Fin n))).sup' Finset.univ_nonempty
      fun o ↦ o.elim 0 fun i ↦ ⨆ j : ι, |f j (X i ω)| := by rfl

@[simp, grind =]
theorem maxSingleSup_le_iff {n : ℕ} {ι Ω S : Type*}
    {f : ι → S → ℝ} {X : Fin n → Ω → S} {ω : Ω} {t : ℝ} :
    maxSingleSup f X ω ≤ t ↔ 0 ≤ t ∧ ∀ i : Fin n, (⨆ j : ι, |f j (X i ω)|) ≤ t := by
  rw [maxSingleSup_def, Finset.sup'_le_iff]
  exact ⟨fun h ↦ ⟨by simpa using h none (Finset.mem_univ _),
      fun i ↦ by simpa using h (some i) (Finset.mem_univ _)⟩,
    fun ⟨ht0, hi⟩ o _ ↦ o.casesOn ht0 hi⟩

/-- `maxSingleSup` is pointwise nonnegative. -/
theorem maxSingleSup_nonneg {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) : 0 ≤ maxSingleSup f X ω :=
  (maxSingleSup_le_iff.mp le_rfl).1

theorem lt_maxSingleSup_iff {n : ℕ} {ι Ω S : Type*}
    {f : ι → S → ℝ} {X : Fin n → Ω → S} {ω : Ω} {t : ℝ} (ht : 0 ≤ t) :
    t < maxSingleSup f X ω ↔ ∃ i : Fin n, t < ⨆ j : ι, |f j (X i ω)| := by
  rw [← not_iff_not, not_lt, maxSingleSup_le_iff, not_exists]; simp only [ht, true_and, not_lt]

theorem le_maxSingleSup_iff {n : ℕ} {ι Ω S : Type*}
    {f : ι → S → ℝ} {X : Fin n → Ω → S} {ω : Ω} {t : ℝ} (ht : 0 < t) :
    t ≤ maxSingleSup f X ω ↔ ∃ i : Fin n, t ≤ ⨆ j : ι, |f j (X i ω)| := by
  rw [maxSingleSup_def, Finset.le_sup'_iff]
  exact ⟨fun ⟨o, _, hi⟩ ↦ o.casesOn (fun h ↦ absurd h (not_le_of_gt ht)) (fun i h ↦ ⟨i, h⟩) hi,
    fun ⟨i, hi⟩ ↦ ⟨some i, Finset.mem_univ _, hi⟩⟩

/-- Pointwise bound `maxPartialSup f X ω ≤ n * maxSingleSup f X ω` whenever each coordinate
envelope `j ↦ |f j (X i ω)|` is bounded above. -/
theorem maxPartialSup_le_mul_maxSingleSup {n : ℕ} {ι Ω S : Type*}
    {f : ι → S → ℝ} {X : Fin n → Ω → S} {ω : Ω}
    (hbdd : ∀ i : Fin n, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) :
    maxPartialSup f X ω ≤ (n : ℝ) * maxSingleSup f X ω := by
  rw [maxPartialSup_le_iff]; intro k _; rw [partialSup_def]
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg (Nat.cast_nonneg n) (maxSingleSup_nonneg f X ω))
  calc |∑ i : Fin n with i.val < k, f j (X i ω)|
      ≤ ∑ _i : Fin n with _i.val < k, maxSingleSup f X ω :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (le_ciSup (hbdd i) j).trans ((maxSingleSup_le_iff.mp le_rfl).2 i))
    _ ≤ (n : ℝ) * maxSingleSup f X ω := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
          (maxSingleSup_nonneg f X ω)

private lemma aemeasurable_finset_sup' {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset α} (hs : s.Nonempty) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, AEMeasurable (g a) μ) :
    AEMeasurable (fun ω ↦ s.sup' hs fun a ↦ g a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hse : s.Nonempty
    · have heq : (fun ω ↦ (insert a s).sup' hs fun b ↦ g b ω) =
          fun ω ↦ g a ω ⊔ s.sup' hse fun b ↦ g b ω := by
        ext ω; exact Finset.sup'_insert hse (fun b ↦ g b ω)
      rw [heq]
      exact (hg a (Finset.mem_insert_self a s)).sup
        (ih hse fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    · rcases Finset.not_nonempty_iff_eq_empty.mp hse with rfl
      simpa using hg a (Finset.mem_insert_self a ∅)

/-- `maxPartialNorm X` is a.e.-measurable when each coordinate $X_i$ is a.e.-measurable into a
second-countable Borel-measurable seminormed additive commutative group. -/
theorem aemeasurable_maxPartialNorm {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (maxPartialNorm X) μ :=
  aemeasurable_finset_sup' Finset.nonempty_range_add_one fun k _ ↦
    (continuous_norm.comp
      (continuous_finsetSum (Finset.univ.filter fun i : Fin n ↦ i.val < k)
        fun i _ ↦ continuous_apply i)).measurable.comp_aemeasurable (AEMeasurable.of_eval hX)

/-- `maxSingleNorm X` is a.e.-measurable when each coordinate $X_i$ is a.e.-measurable. -/
theorem aemeasurable_maxSingleNorm {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (maxSingleNorm X) μ :=
  aemeasurable_finset_sup' Finset.univ_nonempty fun o _ ↦
    o.casesOn aemeasurable_const fun i ↦ continuous_norm.measurable.comp_aemeasurable (hX i)

/-- `partialSup f X k` is a.e.-measurable for a countable family of measurable functions. -/
theorem aemeasurable_partialSup {n : ℕ} {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ) (k : ℕ) :
    AEMeasurable (partialSup f X k) μ :=
  AEMeasurable.iSup fun j ↦ continuous_abs.measurable.comp_aemeasurable
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hf j).comp_aemeasurable (hX i))

/-- `maxPartialSup f X` is a.e.-measurable for a countable family of measurable functions. -/
theorem aemeasurable_maxPartialSup {n : ℕ} {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (maxPartialSup f X) μ :=
  aemeasurable_finset_sup' Finset.nonempty_range_add_one fun k _ ↦ aemeasurable_partialSup hf hX k

/-- `maxSingleSup f X` is a.e.-measurable for a countable family of measurable functions. -/
theorem aemeasurable_maxSingleSup {n : ℕ} {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (maxSingleSup f X) μ :=
  aemeasurable_finset_sup' Finset.univ_nonempty fun o _ ↦ o.casesOn aemeasurable_const fun i ↦
    AEMeasurable.iSup fun j ↦
      continuous_abs.measurable.comp_aemeasurable ((hf j).comp_aemeasurable (hX i))

end Definitions

section LevyMaximal

private lemma exists_measurable_ae_eq_fin {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {X : Fin n → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) :
    ∃ X' : Fin n → Ω → α, (∀ i, Measurable (X' i)) ∧ (∀ i, X' i =ᵐ[μ] X i) ∧
      iIndepFun X' μ :=
  ⟨fun i ↦ (hX i).mk (X i), fun i ↦ (hX i).measurable_mk,
    fun i ↦ (hX i).ae_eq_mk.symm, hind.congr fun i ↦ (hX i).ae_eq_mk⟩

/-- Pass from a strict upper-tail comparison $\mu_{\mathbb{R}}(\{g_1 > u\}) \le c\,
\mu_{\mathbb{R}}(\{g_2 > u/a\})$ for all $u \in \mathbb{R}$ to the corresponding weak-tail bound
$\mu_{\mathbb{R}}(\{g_1 \ge t\}) \le c\,\mu_{\mathbb{R}}(\{g_2 \ge t/a\})$. -/
theorem measureReal_le_of_lt_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g₁ g₂ : Ω → ℝ} (hg₁ : AEMeasurable g₁ μ) (hg₂ : AEMeasurable g₂ μ)
    {c a : ℝ} (ha : 0 < a)
    (h : ∀ u : ℝ, μ.real {ω | u < g₁ ω} ≤ c * μ.real {ω | u / a < g₂ ω}) (t : ℝ) :
    μ.real {ω | t ≤ g₁ ω} ≤ c * μ.real {ω | t / a ≤ g₂ ω} := by
  have h_tendsto {g : Ω → ℝ} (hg : AEMeasurable g μ) (r d : ℝ) (hd : 0 < d) :
      Tendsto (fun m : ℕ ↦ μ.real {ω | r - d / ((m : ℝ) + 1) < g ω}) atTop
        (𝓝 (μ.real {ω | r ≤ g ω})) := by
    let g' := hg.mk g
    have hg'_eq : g' =ᵐ[μ] g := hg.ae_eq_mk.symm
    have hcongr (m : ℕ) : μ.real {ω | r - d / ((m : ℝ) + 1) < g ω} =
        μ.real {ω | r - d / ((m : ℝ) + 1) < g' ω} :=
      measureReal_congr (by filter_upwards [hg'_eq] with ω hω; simp only [hω])
    have hcongr_lim : μ.real {ω | r ≤ g ω} = μ.real {ω | r ≤ g' ω} :=
      measureReal_congr (by filter_upwards [hg'_eq] with ω hω; simp only [hω])
    simp_rw [hcongr, hcongr_lim]
    have h_inter : {ω | r ≤ g' ω} = ⋂ m : ℕ, {ω | r - d / ((m : ℝ) + 1) < g' ω} := by
      ext ω
      simp only [mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hle m ↦ by have : (0 : ℝ) < d / ((m : ℝ) + 1) := by positivity
                             linarith,
        fun hlt ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hd)
      have hdm : d / ((m : ℝ) + 1) < ε := by
        have := (mul_lt_mul_iff_right₀ hd).mpr hm
        rwa [mul_one_div, mul_div_cancel₀ _ hd.ne'] at this
      linarith [hlt m]
    rw [h_inter]
    refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop
      (fun m ↦ (measurableSet_lt measurable_const hg.measurable_mk).nullMeasurableSet)
      (fun m₁ m₂ hle ω hω ↦ ?_) ⟨0, measure_ne_top μ _⟩)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hmono : d / ((m₂ : ℝ) + 1) ≤ d / ((m₁ : ℝ) + 1) :=
      div_le_div_of_nonneg_left hd.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hle 1)
    linarith
  refine le_of_tendsto_of_tendsto (h_tendsto hg₁ t a ha)
    ((h_tendsto hg₂ (t / a) 1 one_pos).const_mul c) (Eventually.of_forall fun m ↦ ?_)
  have hdiv : (t - a / ((m : ℝ) + 1)) / a = t / a - 1 / ((m : ℝ) + 1) := by field_simp [ha.ne']
  simpa only [hdiv] using h (t - a / ((m : ℝ) + 1))

private lemma norm_add_self_eq_two_mul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ‖x + x‖ = 2 * ‖x‖ := by
  rw [← two_smul ℝ x, norm_smul, Real.norm_of_nonneg (by norm_num)]

private lemma measurable_sign_flip {n : ℕ} {E : Type*} [MeasurableSpace E] [Neg E]
    (hneg : Measurable (Neg.neg : E → E)) (p : Fin n → Prop) [DecidablePred p] :
    Measurable (fun x : Fin n → E ↦ fun i : Fin n ↦ if p i then x i else -x i) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : p i
  · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
  · simp only [hi, ↓reduceIte]; exact hneg.comp (measurable_pi_apply i)

private lemma pi_sign_flip_mask_eq {n : ℕ} {α : Type*} [MeasurableSpace α] [Neg α]
    (ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (hneg_meas : Measurable (Neg.neg : α → α))
    (h_symm : ∀ i, (ν i).map Neg.neg = ν i) (p : Fin n → Prop) [DecidablePred p] :
    (Measure.pi ν).map (fun x (i : Fin n) ↦ if p i then x i else -x i) = Measure.pi ν := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_sign_flip hneg_meas p) (.univ_pi hs)]
  have hpre : (fun x : Fin n → α ↦ fun i : Fin n ↦ if p i then x i else -x i) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i : Fin n ↦ if p i then s i else Neg.neg ⁻¹' s i) := by
    ext x; simp only [mem_preimage, mem_univ_pi]
    exact forall_congr' fun i ↦ by by_cases hi : p i <;> simp [hi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : p i
  · simp [hi]
  · simp only [hi, ↓reduceIte]; rw [← Measure.map_apply hneg_meas (hs i), h_symm i]

private lemma two_smul_prefix_eq_add_flipped {n : ℕ} {α : Type*} [AddCommGroup α]
    (g : Fin n → α) (k : ℕ) :
    (∑ i : Fin n with i.val < k, g i) + (∑ i : Fin n with i.val < k, g i) =
      (∑ i : Fin n, g i) + (∑ i : Fin n, if i.val < k then g i else -g i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.val < k <;> simp [hi]

private lemma two_smul_coord_eq_add_flipped {n : ℕ} {α : Type*} [AddCommGroup α]
    (g : Fin n → α) (k : Fin n) :
    g k + g k = (∑ i : Fin n, g i) + (∑ i : Fin n, if i = k then g i else -g i) := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n, g i + (if i = k then g i else -g i) = if i = k then g k + g k else 0 :=
    fun i ↦ by by_cases hi : i = k <;> simp [hi]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma levy_reflection_bound {α ι : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {s : Finset ι} {H : ι → Set α} {A : Set α} {flip : ι → α → α}
    (hH_meas : ∀ k ∈ s, MeasurableSet (H k)) (hA_meas : MeasurableSet A)
    (hH_disj : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂))
    (hflip_meas : ∀ k ∈ s, Measurable (flip k)) (hflip_mp : ∀ k ∈ s, P.map (flip k) = P)
    (hpreH : ∀ k ∈ s, flip k ⁻¹' H k = H k)
    (hcover : ∀ k ∈ s, H k ⊆ (H k ∩ A) ∪ (H k ∩ flip k ⁻¹' A)) :
    P.real (⋃ k ∈ s, H k) ≤ 2 * P.real A := by
  rw [measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hH_disj hne) hH_meas]
  have hstep : ∑ k ∈ s, P.real (H k) ≤ ∑ k ∈ s, 2 * P.real (H k ∩ A) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hflip_eq : P.real (H k ∩ flip k ⁻¹' A) = P.real (H k ∩ A) := by
      rw [← hpreH k hk, ← preimage_inter, hpreH k hk, measureReal_def,
        ← Measure.map_apply (hflip_meas k hk) ((hH_meas k hk).inter hA_meas),
        hflip_mp k hk, ← measureReal_def]
    calc P.real (H k)
        ≤ P.real ((H k ∩ A) ∪ (H k ∩ flip k ⁻¹' A)) := measureReal_mono (hcover k hk)
      _ ≤ P.real (H k ∩ A) + P.real (H k ∩ flip k ⁻¹' A) := measureReal_union_le _ _
      _ = 2 * P.real (H k ∩ A) := by rw [hflip_eq, two_mul]
  refine hstep.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ (hH_disj hne).mono inter_subset_left inter_subset_left)
    (fun k hk ↦ (hH_meas k hk).inter hA_meas)]
  exact measureReal_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)

private lemma map_neg_eq_self_of_ae_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [SeminormedAddCommGroup E] [BorelSpace E] {μ : Measure Ω} {f f' : Ω → E}
    (hf' : Measurable f') (hae : f' =ᵐ[μ] f) (hsymm : μ.map f = μ.map (-f)) :
    (μ.map f').map Neg.neg = μ.map f' := by
  have hneg : (Neg.neg ∘ f : Ω → E) = -f := rfl
  rw [Measure.map_map continuous_neg.measurable hf',
    Measure.map_congr (hae.fun_comp Neg.neg), hneg, ← hsymm, Measure.map_congr hae]

private lemma exists_symm_pi_fin {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i)) :
    ∃ (X' : Fin n → Ω → E) (ν : Fin n → Measure E),
      (∀ i, Measurable (X' i)) ∧ (∀ᵐ ω ∂μ, ∀ i, X' i ω = X i ω) ∧ iIndepFun X' μ ∧
      (∀ i, IsProbabilityMeasure (ν i)) ∧ (∀ i, (ν i).map Neg.neg = ν i) ∧
      μ.map (fun ω i ↦ X' i ω) = Measure.pi ν := by
  obtain ⟨X', hX'_meas, hX'_ae, hind'⟩ := exists_measurable_ae_eq_fin hX hind
  let ν : Fin n → Measure E := fun i ↦ μ.map (X' i)
  have hprob : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  exact ⟨X', ν, hX'_meas, ae_all_iff.mpr hX'_ae, hind', hprob,
    fun i ↦ map_neg_eq_self_of_ae_eq (hX'_meas i) (hX'_ae i) (hsymm i),
    hind'.map_fun_eq_pi_map fun i ↦ (hX'_meas i).aemeasurable⟩

/-- **Lévy's Maximal Inequality** (strict tail form) for mutually independent symmetric random
vectors in a second-countable Borel-measurable real seminormed space:
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > t\}) \le
2\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| > t\})$. -/
theorem measureReal_maxPartialNorm_gt_le_two_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i)) (t : ℝ) :
    μ.real {ω : Ω | t < maxPartialNorm X ω} ≤
      2 * μ.real {ω : Ω | t < ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  obtain ⟨X', ν, hX'_meas, h_all, _, _, hν_symm, hmap_pi'⟩ := exists_symm_pi_fin hX hind hsymm
  let P : Measure (Fin n → E) := Measure.pi ν
  have hmap_pi : μ.map (fun ω i ↦ X' i ω) = P := hmap_pi'
  have hcont_part (k : ℕ) : Continuous (fun x : Fin n → E ↦ ‖∑ i : Fin n with i.val < k, x i‖) :=
    continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
  let H : ℕ → Set (Fin n → E) := fun k ↦
    (⋂ j ∈ Finset.range k, {x : Fin n → E | ‖∑ i : Fin n with i.val < j, x i‖ ≤ t}) ∩
      {x : Fin n → E | t < ‖∑ i : Fin n with i.val < k, x i‖}
  let A : Set (Fin n → E) := {x : Fin n → E | t < ‖∑ i : Fin n, x i‖}
  let flip : ℕ → (Fin n → E) → (Fin n → E) := fun k x i ↦ if i.val < k then x i else -x i
  have hH_meas (k : ℕ) : MeasurableSet (H k) :=
    (Finset.measurableSet_biInter _ fun j _ ↦
      (isClosed_le (hcont_part j) continuous_const).measurableSet).inter
      (isOpen_lt continuous_const (hcont_part k)).measurableSet
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i))).measurableSet
  have hH_disj : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun x h₁ h₂ ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ not_lt_of_ge
        (mem_ofPred.mp (mem_iInter₂.mp h₂.1 k₁ (Finset.mem_range.mpr hlt))) (mem_ofPred.mp h₁.2))
      (fun hgt ↦ not_lt_of_ge
        (mem_ofPred.mp (mem_iInter₂.mp h₁.1 k₂ (Finset.mem_range.mpr hgt))) (mem_ofPred.mp h₂.2))
  have h_un : (⋃ k ∈ Finset.range (n + 1), H k) =
      {x : Fin n → E | ∃ k ≤ n, t < ‖∑ i : Fin n with i.val < k, x i‖} := by
    classical
    ext x
    simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop, H, mem_inter_iff,
      mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hk, _, hgt⟩ ↦ ⟨k, hk, hgt⟩, fun hex ↦ ?_⟩
    have hk₀ := Nat.find_spec hex
    refine ⟨Nat.find hex, hk₀.1, ⟨fun j hj ↦ ?_, hk₀.2⟩⟩
    have hmin := Nat.find_min hex hj; push Not at hmin; exact hmin (hj.le.trans hk₀.1)
  have hP_bound : P.real (⋃ k ∈ Finset.range (n + 1), H k) ≤ 2 * P.real A := by
    refine levy_reflection_bound (fun k _ ↦ hH_meas k) hA_meas hH_disj
      (fun k _ ↦ measurable_sign_flip continuous_neg.measurable (fun i ↦ i.val < k))
      (fun k _ ↦ pi_sign_flip_mask_eq ν continuous_neg.measurable hν_symm (fun i ↦ i.val < k))
      (fun k _ ↦ ?_) (fun k _ x hx ↦ ?_)
    · ext x
      have hsum_eq (j : ℕ) (hj : j ≤ k) :
          (∑ i : Fin n with i.val < j, flip k x i) = ∑ i : Fin n with i.val < j, x i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [flip, (Finset.mem_filter.mp hi).2.trans_le hj, ↓reduceIte]
      simp only [H, mem_preimage, mem_inter_iff, mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
      rw [hsum_eq k le_rfl]
      exact and_congr_left fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ by
        rw [hsum_eq j hj.le]
    · by_cases hxA : x ∈ A
      · exact Or.inl ⟨hx, hxA⟩
      · refine Or.inr ⟨hx, ?_⟩
        simp only [A, mem_preimage, Set.mem_ofPred_eq, not_lt] at hxA ⊢
        have hgt : t < ‖∑ i : Fin n with i.val < k, x i‖ := hx.2
        have htri : 2 * ‖∑ i : Fin n with i.val < k, x i‖ ≤
            ‖∑ i : Fin n, x i‖ + ‖∑ i : Fin n, flip k x i‖ := by
          rw [← norm_add_self_eq_two_mul, two_smul_prefix_eq_add_flipped x k]; exact norm_add_le _ _
        linarith
  have h_lhs : μ.real {ω : Ω | t < maxPartialNorm X ω} =
      P.real (⋃ k ∈ Finset.range (n + 1), H k) := by
    rw [measureReal_congr (by filter_upwards [h_all] with ω hω; simp only [lt_maxPartialNorm_iff,
        hω] : ({ω : Ω | t < maxPartialNorm X ω} : Set Ω) =ᵐ[μ]
        {ω : Ω | ∃ k ≤ n, t < ‖∑ i : Fin n with i.val < k, X' i ω‖}),
      measureReal_def, measureReal_def, ← hmap_pi, Measure.map_apply (Measurable.of_eval hX'_meas)
        (Finset.measurableSet_biUnion _ fun k _ ↦ hH_meas k), h_un]; rfl
  have h_rhs : μ.real {ω : Ω | t < ‖∑ i : Fin n, X i ω‖} = P.real A := by
    rw [measureReal_congr (by filter_upwards [h_all] with ω hω; simp only [hω] :
        ({ω : Ω | t < ‖∑ i : Fin n, X i ω‖} : Set Ω) =ᵐ[μ]
        {ω : Ω | t < ‖∑ i : Fin n, X' i ω‖}),
      measureReal_def, measureReal_def, ← hmap_pi,
      Measure.map_apply (Measurable.of_eval hX'_meas) hA_meas]; rfl
  rwa [h_lhs, h_rhs]

/-- **Lévy's Maximal Inequality** (weak tail form):
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| \ge t\}) \le
2\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| \ge t\})$. -/
theorem measureReal_maxPartialNorm_ge_le_two_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i)) (t : ℝ) :
    μ.real {ω : Ω | t ≤ maxPartialNorm X ω} ≤
      2 * μ.real {ω : Ω | t ≤ ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  have hsum : AEMeasurable (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable
      |>.comp_aemeasurable (AEMeasurable.of_eval hX)
  simpa only [div_one] using measureReal_le_of_lt_tail_bound (aemeasurable_maxPartialNorm hX) hsum
    one_pos
    (fun u ↦ by simpa only [div_one] using measureReal_maxPartialNorm_gt_le_two_mul hX hind hsymm u)
    t

/-- **Lévy's Summand Maximal Inequality** (strict tail form) for mutually independent symmetric
random vectors:
$\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| > t\}) \le
2\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| > t\})$. -/
theorem measureReal_maxSingleNorm_gt_le_two_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i)) (t : ℝ) :
    μ.real {ω : Ω | t < maxSingleNorm X ω} ≤
      2 * μ.real {ω : Ω | t < ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le ht (maxSingleNorm_nonneg X ω) :
        {ω : Ω | t < maxSingleNorm X ω} = Set.univ),
      (Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le ht (norm_nonneg _) :
        {ω : Ω | t < ‖∑ i : Fin n, X i ω‖} = Set.univ), probReal_univ]; norm_num
  push Not at ht
  obtain ⟨X', ν, hX'_meas, h_all, _, _, hν_symm, hmap_pi'⟩ := exists_symm_pi_fin hX hind hsymm
  let P : Measure (Fin n → E) := Measure.pi ν
  have hmap_pi : μ.map (fun ω i ↦ X' i ω) = P := hmap_pi'
  let H : Fin n → Set (Fin n → E) := fun k ↦
    (⋂ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), {x : Fin n → E | ‖x j‖ ≤ t}) ∩
      {x : Fin n → E | t < ‖x k‖}
  let A : Set (Fin n → E) := {x : Fin n → E | t < ‖∑ i : Fin n, x i‖}
  let flip : Fin n → (Fin n → E) → (Fin n → E) := fun k x i ↦ if i = k then x i else -x i
  have hH_meas (k : Fin n) : MeasurableSet (H k) :=
    (Finset.measurableSet_biInter _ fun j _ ↦
      (isClosed_le (continuous_norm.comp (continuous_apply j))
        continuous_const).measurableSet).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply k))).measurableSet
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i))).measurableSet
  have hH_disj : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun x h₁ h₂ ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun hlt ↦ not_lt_of_ge
        (mem_ofPred.mp (mem_iInter₂.mp h₂.1 k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)))
        (mem_ofPred.mp h₁.2))
      (fun hgt ↦ not_lt_of_ge
        (mem_ofPred.mp (mem_iInter₂.mp h₁.1 k₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)))
        (mem_ofPred.mp h₂.2))
  have h_un : (⋃ k ∈ (Finset.univ : Finset (Fin n)), H k) =
      {x : Fin n → E | ∃ k : Fin n, t < ‖x k‖} := by
    classical
    ext x
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left, H, mem_inter_iff, mem_iInter,
      Finset.mem_filter, true_and, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, _, hgt⟩ ↦ ⟨k, hgt⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    have hex : ∃ m : ℕ, ∃ hm : m < n, t < ‖x ⟨m, hm⟩‖ := ⟨k.val, k.isLt, hk⟩
    obtain ⟨hm₀, hgt⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, hm₀⟩, ⟨fun j hj ↦ ?_, hgt⟩⟩
    have hmin := Nat.find_min hex hj; push Not at hmin; exact hmin j.isLt
  have hP_bound : P.real (⋃ k ∈ (Finset.univ : Finset (Fin n)), H k) ≤ 2 * P.real A := by
    refine levy_reflection_bound (fun k _ ↦ hH_meas k) hA_meas hH_disj
      (fun k _ ↦ measurable_sign_flip continuous_neg.measurable (fun i ↦ i = k))
      (fun k _ ↦ pi_sign_flip_mask_eq ν continuous_neg.measurable hν_symm (fun i ↦ i = k))
      (fun k _ ↦ ?_) (fun k _ x hx ↦ ?_)
    · ext x
      have hnorm_eq (j : Fin n) : ‖(if j = k then x j else -x j)‖ = ‖x j‖ := by
        by_cases hj : j = k <;> simp [hj]
      simp only [H, mem_preimage, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq, hnorm_eq, ↓reduceIte]
    · by_cases hxA : x ∈ A
      · exact Or.inl ⟨hx, hxA⟩
      · refine Or.inr ⟨hx, ?_⟩
        simp only [A, mem_preimage, Set.mem_ofPred_eq, not_lt] at hxA ⊢
        have hgt : t < ‖x k‖ := hx.2
        have htri : 2 * ‖x k‖ ≤ ‖∑ i : Fin n, x i‖ + ‖∑ i : Fin n, flip k x i‖ := by
          rw [← norm_add_self_eq_two_mul, two_smul_coord_eq_add_flipped x k]; exact norm_add_le _ _
        linarith
  have h_lhs : μ.real {ω : Ω | t < maxSingleNorm X ω} =
      P.real (⋃ k ∈ (Finset.univ : Finset (Fin n)), H k) := by
    rw [measureReal_congr (by filter_upwards [h_all] with ω hω; simp only [lt_maxSingleNorm_iff ht,
        hω] : ({ω : Ω | t < maxSingleNorm X ω} : Set Ω) =ᵐ[μ]
        {ω : Ω | ∃ k : Fin n, t < ‖X' k ω‖}),
      measureReal_def, measureReal_def, ← hmap_pi, Measure.map_apply (Measurable.of_eval hX'_meas)
        (Finset.measurableSet_biUnion _ fun k _ ↦ hH_meas k), h_un]; rfl
  have h_rhs : μ.real {ω : Ω | t < ‖∑ i : Fin n, X i ω‖} = P.real A := by
    rw [measureReal_congr (by filter_upwards [h_all] with ω hω; simp only [hω] :
        ({ω : Ω | t < ‖∑ i : Fin n, X i ω‖} : Set Ω) =ᵐ[μ]
        {ω : Ω | t < ‖∑ i : Fin n, X' i ω‖}),
      measureReal_def, measureReal_def, ← hmap_pi,
      Measure.map_apply (Measurable.of_eval hX'_meas) hA_meas]; rfl
  rwa [h_lhs, h_rhs]

/-- **Lévy's Summand Maximal Inequality** (weak tail form):
$\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| \ge t\}) \le
2\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| \ge t\})$. -/
theorem measureReal_maxSingleNorm_ge_le_two_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i)) (t : ℝ) :
    μ.real {ω : Ω | t ≤ maxSingleNorm X ω} ≤
      2 * μ.real {ω : Ω | t ≤ ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  have hsum : AEMeasurable (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable
      |>.comp_aemeasurable (AEMeasurable.of_eval hX)
  simpa only [div_one] using measureReal_le_of_lt_tail_bound (aemeasurable_maxSingleNorm hX) hsum
    one_pos
    (fun u ↦ by simpa only [div_one] using measureReal_maxSingleNorm_gt_le_two_mul hX hind hsymm u)
    t

private lemma half_le_one_sub_exp_neg_one : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg]
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) h1]

private lemma one_sub_exp_neg_one_mul_min_le_iUnion_preimage {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) {S : Set E} (hS : MeasurableSet S) :
    (1 - Real.exp (-1)) * min (∑ i : Fin n, μ.real {ω : Ω | X i ω ∈ S}) 1 ≤
      μ.real {ω : Ω | ∃ i : Fin n, X i ω ∈ S} := by
  have := hind.isProbabilityMeasure
  obtain ⟨X', hX'_meas, hX'_ae, hind'⟩ := exists_measurable_ae_eq_fin hX hind
  have h_all : ∀ᵐ ω ∂μ, ∀ i, X' i ω = X i ω := ae_all_iff.mpr hX'_ae
  let A : Fin n → Set Ω := fun i ↦ X' i ⁻¹' S
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ hS.preimage (hX'_meas i)
  have hA_indep : iIndepSet A μ := by
    rw [iIndepSet_iff_meas_biInter hA_meas]
    exact fun s ↦ hind'.meas_biInter fun i _ ↦ ⟨S, hS, rfl⟩
  have hbound := hA_indep.one_sub_exp_neg_one_mul_min_le_measureReal_iUnion hA_meas
  rw [min_comm] at hbound
  have hsum_eq : ∑ i : Fin n, μ.real (A i) = ∑ i : Fin n, μ.real {ω : Ω | X i ω ∈ S} :=
    Finset.sum_congr rfl fun i _ ↦ measureReal_congr (by
      filter_upwards [hX'_ae i] with ω hω; simp only [A, mem_preimage, hω])
  have hunion_eq : μ.real (⋃ i : Fin n, A i) = μ.real {ω : Ω | ∃ i : Fin n, X i ω ∈ S} :=
    measureReal_congr (by filter_upwards [h_all] with ω hω
                          simp only [mem_iUnion, A, mem_preimage, hω])
  rwa [hsum_eq, hunion_eq] at hbound

/-- Sharp $(1 - e^{-1})$ lower tail bound for the maximum norm of mutually independent random
vectors (strict tail form):
$(1 - e^{-1}) \min(\sum_{i < n} \mu_{\mathbb{R}}(\{\|X_i\| > t\}), 1) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| > t\})$. -/
theorem one_sub_exp_neg_one_mul_min_le_measureReal_maxSingleNorm_gt {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) (t : ℝ) :
    (1 - Real.exp (-1)) * min (∑ i : Fin n, μ.real {ω : Ω | t < ‖X i ω‖}) 1 ≤
      μ.real {ω : Ω | t < maxSingleNorm X ω} := by
  have := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le ht (maxSingleNorm_nonneg X ω) :
        {ω : Ω | t < maxSingleNorm X ω} = Set.univ), probReal_univ]
    have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [half_le_one_sub_exp_neg_one]
    have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
    have h3 : min (∑ i : Fin n, μ.real {ω : Ω | t < ‖X i ω‖}) 1 ≤ 1 := min_le_right _ _
    nlinarith
  push Not at ht
  simpa only [Set.mem_ofPred_eq, ← lt_maxSingleNorm_iff ht] using
    one_sub_exp_neg_one_mul_min_le_iUnion_preimage hX hind (S := {x : E | t < ‖x‖})
      (isOpen_lt continuous_const continuous_norm).measurableSet

/-- Lower tail bound for the maximum norm of mutually independent random vectors (strict tail form):
$\frac{1}{2} \min(\sum_{i < n} \mu_{\mathbb{R}}(\{\|X_i\| > t\}), 1) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| > t\})$. -/
theorem half_min_sum_le_measureReal_maxSingleNorm_gt {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) (t : ℝ) :
    (1 / 2 : ℝ) * min (∑ i : Fin n, μ.real {ω : Ω | t < ‖X i ω‖}) 1 ≤
      μ.real {ω : Ω | t < maxSingleNorm X ω} :=
  (mul_le_mul_of_nonneg_right half_le_one_sub_exp_neg_one
    (le_min (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) zero_le_one)).trans
    (one_sub_exp_neg_one_mul_min_le_measureReal_maxSingleNorm_gt hX hind t)

/-- Sharp $(1 - e^{-1})$ lower tail bound for the maximum norm of mutually independent random
vectors (weak tail form):
$(1 - e^{-1}) \min(\sum_{i < n} \mu_{\mathbb{R}}(\{\|X_i\| \ge t\}), 1) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| \ge t\})$. -/
theorem one_sub_exp_neg_one_mul_min_le_measureReal_maxSingleNorm_ge {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) (t : ℝ) :
    (1 - Real.exp (-1)) * min (∑ i : Fin n, μ.real {ω : Ω | t ≤ ‖X i ω‖}) 1 ≤
      μ.real {ω : Ω | t ≤ maxSingleNorm X ω} := by
  have := hind.isProbabilityMeasure
  by_cases ht : t ≤ 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ le_trans ht (maxSingleNorm_nonneg X ω) :
        {ω : Ω | t ≤ maxSingleNorm X ω} = Set.univ), probReal_univ]
    have h1 : 0 ≤ 1 - Real.exp (-1) := by linarith [half_le_one_sub_exp_neg_one]
    have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
    have h3 : min (∑ i : Fin n, μ.real {ω : Ω | t ≤ ‖X i ω‖}) 1 ≤ 1 := min_le_right _ _
    nlinarith
  push Not at ht
  simpa only [Set.mem_ofPred_eq, ← le_maxSingleNorm_iff ht] using
    one_sub_exp_neg_one_mul_min_le_iUnion_preimage hX hind (S := {x : E | t ≤ ‖x‖})
      (isClosed_le continuous_const continuous_norm).measurableSet

/-- Lower tail bound for the maximum norm of mutually independent random vectors (weak tail form):
$\frac{1}{2} \min(\sum_{i < n} \mu_{\mathbb{R}}(\{\|X_i\| \ge t\}), 1) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| \ge t\})$. -/
theorem half_min_sum_le_measureReal_maxSingleNorm_ge {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) (t : ℝ) :
    (1 / 2 : ℝ) * min (∑ i : Fin n, μ.real {ω : Ω | t ≤ ‖X i ω‖}) 1 ≤
      μ.real {ω : Ω | t ≤ maxSingleNorm X ω} :=
  (mul_le_mul_of_nonneg_right half_le_one_sub_exp_neg_one
    (le_min (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) zero_le_one)).trans
    (one_sub_exp_neg_one_mul_min_le_measureReal_maxSingleNorm_ge hX hind t)

end LevyMaximal

section HoffmannJorgensen

private lemma sum_fin_split_block {n : ℕ} {α : Type*} [AddCommGroup α] (g : Fin n → α)
    {k m : ℕ} (hkm : k ≤ m) :
    (∑ i : Fin n with i.val < m, g i) =
      (∑ i : Fin n with i.val < k, g i) + (∑ i : Fin n with k ≤ i.val ∧ i.val < m, g i) := by
  have hsub : Finset.univ.filter (fun i : Fin n ↦ i.val < k) ⊆
      Finset.univ.filter (fun i : Fin n ↦ i.val < m) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have hsdiff : Finset.univ.filter (fun i : Fin n ↦ i.val < m) \
      Finset.univ.filter (fun i : Fin n ↦ i.val < k) =
      Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]

private lemma sum_filter_lt_eq_coe {n : ℕ} {E : Type*} [AddCommMonoid E]
    (x : Fin n → E) {j k : ℕ} (hjk : j ≤ k) :
    (∑ i : Fin n with i.val < j, x i) =
      ∑ i : Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        if i.val.val < j then x i.val else 0 := by
  rw [Finset.sum_coe_sort (Finset.univ.filter fun i : Fin n ↦ i.val < k)
    (fun i ↦ if i.val < j then x i else 0), ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma sum_filter_ge_lt_eq_coe {n : ℕ} {E : Type*} [AddCommMonoid E]
    (x : Fin n → E) (k m : ℕ) :
    (∑ i : Fin n with k ≤ i.val ∧ i.val < m, x i) =
      ∑ i : Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k),
        if i.val.val < m then x i.val else 0 := by
  rw [Finset.sum_coe_sort (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < k)
    (fun i ↦ if i.val < m then x i else 0), ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma sum_stopping_measureReal_eq {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i)) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      μ.real {ω : Ω | (∀ j < k, ‖∑ i : Fin n with i.val < j, X i ω‖ ≤ t) ∧
        t < ‖∑ i : Fin n with i.val < k, X i ω‖} =
      μ.real {ω : Ω | t < maxPartialNorm X ω} := by
  let H : ℕ → Set Ω := fun k ↦
    {ω : Ω | (∀ j < k, ‖∑ i : Fin n with i.val < j, X i ω‖ ≤ t) ∧
      t < ‖∑ i : Fin n with i.val < k, X i ω‖}
  have hH_meas (k : ℕ) : MeasurableSet (H k) := by
    have hcont (j : ℕ) : Measurable (fun ω ↦ ‖∑ i : Fin n with i.val < j, X i ω‖) :=
      (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable.comp
        (Measurable.of_eval hX)
    have heq : H k = (⋂ j ∈ Finset.range k, {ω | ‖∑ i : Fin n with i.val < j, X i ω‖ ≤ t}) ∩
        {ω | t < ‖∑ i : Fin n with i.val < k, X i ω‖} := by ext ω; simp [H, Finset.mem_range]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hcont j) measurable_const)
      |>.inter (measurableSet_lt measurable_const (hcont k))
  have hH_disj : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ not_lt_of_ge (h₂.1 k₁ hlt) h₁.2) (fun hgt ↦ not_lt_of_ge (h₁.1 k₂ hgt) h₂.2)
  rw [← measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hH_disj hne) (fun k _ ↦ hH_meas k)]
  congr 1
  classical
  ext ω
  simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop, H, Set.mem_ofPred_eq,
    lt_maxPartialNorm_iff]
  refine ⟨fun ⟨k, hk, _, hgt⟩ ↦ ⟨k, hk, hgt⟩, fun hex ↦ ?_⟩
  have hk₀ := Nat.find_spec hex
  refine ⟨Nat.find hex, hk₀.1, ⟨fun j hj ↦ ?_, hk₀.2⟩⟩
  have hmin := Nat.find_min hex hj; push Not at hmin; exact hmin (hj.le.trans hk₀.1)

private lemma hoffmannJorgensen_of_block_bound {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {t s r c : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hB : ∀ k : ℕ, μ.real {ω : Ω | ∃ m, k ≤ m ∧ m ≤ n ∧
      r < ‖∑ i : Fin n with k ≤ i.val ∧ i.val < m, X i ω‖} ≤
      c * μ.real {ω : Ω | t < maxPartialNorm X ω}) :
    μ.real {ω : Ω | t + s + r < maxPartialNorm X ω} ≤
      μ.real {ω : Ω | s < maxSingleNorm X ω} +
        c * (μ.real {ω : Ω | t < maxPartialNorm X ω}) ^ 2 := by
  have := hind.isProbabilityMeasure
  let S : ℕ → Ω → E := fun k ω ↦ ∑ i : Fin n with i.val < k, X i ω
  let H : ℕ → Set Ω := fun k ↦ {ω : Ω | (∀ j < k, ‖S j ω‖ ≤ t) ∧ t < ‖S k ω‖}
  let B : ℕ → Set Ω := fun k ↦
    {ω : Ω | ∃ m, k ≤ m ∧ m ≤ n ∧ r < ‖∑ i : Fin n with k ≤ i.val ∧ i.val < m, X i ω‖}
  let SH : ∀ k, Set (Finset.univ.filter (fun i : Fin n ↦ i.val < k) → E) := fun k ↦
    (⋂ j ∈ Finset.range k,
      {x | ‖∑ i : Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        if i.val.val < j then x i else 0‖ ≤ t}) ∩
      {x | t < ‖∑ i : Finset.univ.filter (fun i : Fin n ↦ i.val < k), x i‖}
  let SB : ∀ k, Set (Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k) → E) := fun k ↦
    ⋃ m ∈ (Finset.range (n + 1)).filter (fun m ↦ k ≤ m),
      {y | r < ‖∑ i : Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k),
        if i.val.val < m then y i else 0‖}
  have hSH_meas (k : ℕ) : MeasurableSet (SH k) := by
    refine (Finset.measurableSet_biInter _ fun j _ ↦ ?_).inter
      (isOpen_lt continuous_const (continuous_norm.comp
        (continuous_finsetSum _ fun i _ ↦ continuous_apply i))).measurableSet
    refine (isClosed_le (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ ?_))
      continuous_const).measurableSet
    by_cases hij : i.val.val < j
    · simp only [hij, ↓reduceIte]; exact continuous_apply i
    · simp only [hij, ↓reduceIte]; exact continuous_const
  have hSB_meas (k : ℕ) : MeasurableSet (SB k) := by
    refine Finset.measurableSet_biUnion _ fun m _ ↦ (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ ?_))).measurableSet
    by_cases him : i.val.val < m
    · simp only [him, ↓reduceIte]; exact continuous_apply i
    · simp only [him, ↓reduceIte]; exact continuous_const
  have hH_pre (k : ℕ) : H k = (fun ω (i : Finset.univ.filter fun i : Fin n ↦ i.val < k) ↦
      X i.val ω) ⁻¹' SH k := by
    ext ω
    simp only [H, SH, S, mem_preimage, mem_inter_iff, mem_iInter, Finset.mem_range,
      Set.mem_ofPred_eq]
    rw [Finset.sum_coe_sort (Finset.univ.filter fun i : Fin n ↦ i.val < k) (fun i ↦ X i ω)]
    exact and_congr_left fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ by
      rw [sum_filter_lt_eq_coe (fun i ↦ X i ω) hj.le]
  have hB_pre (k : ℕ) : B k = (fun ω (i : Finset.univ.filter fun i : Fin n ↦ ¬ i.val < k) ↦
      X i.val ω) ⁻¹' SB k := by
    ext ω
    simp only [B, SB, mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_ofPred_eq]
    exact exists_congr fun m ↦ by rw [sum_filter_ge_lt_eq_coe (fun i ↦ X i ω) k m]; tauto
  have h_sub : {ω : Ω | t + s + r < maxPartialNorm X ω} ⊆
      {ω : Ω | s < maxSingleNorm X ω} ∪ ⋃ k ∈ Finset.range (n + 1), H k ∩ B k := by
    classical
    intro ω hω
    by_cases hD : s < maxSingleNorm X ω
    · exact Or.inl hD
    push Not at hD; refine Or.inr ?_
    obtain ⟨m, hmn, hmgt⟩ := lt_maxPartialNorm_iff.mp hω
    have hex_t : ∃ k ≤ n, t < ‖S k ω‖ := ⟨m, hmn, by linarith⟩
    let k₀ := Nat.find hex_t
    have hk₀ : k₀ ≤ n ∧ t < ‖S k₀ ω‖ := Nat.find_spec hex_t
    have hHk₀ : ω ∈ H k₀ := ⟨fun j hj ↦ by
      have hmin := Nat.find_min hex_t hj; push Not at hmin; exact hmin (hj.le.trans hk₀.1), hk₀.2⟩
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; have hk0 : k₀ = 0 := by omega
      have hgt0 := hk₀.2; simp only [hk0, S, Nat.not_lt_zero, Finset.filter_false,
        Finset.sum_empty, norm_zero] at hgt0; linarith
    have hk₀_le_m : k₀ ≤ m := by
      by_contra hlt; have hmin := Nat.find_min hex_t (show m < k₀ by omega)
      push Not at hmin; linarith [hmin hmn]
    have hSk₀_prev : ‖S (k₀ - 1) ω‖ ≤ t := hHk₀.1 (k₀ - 1) (by omega)
    let i₀ : Fin n := ⟨k₀ - 1, by omega⟩
    have hXi₀ : ‖X i₀ ω‖ ≤ s := (norm_le_maxSingleNorm X ω i₀).trans hD
    have hSm_eq : S m ω =
        S (k₀ - 1) ω + X i₀ ω + ∑ i : Fin n with k₀ ≤ i.val ∧ i.val < m, X i ω := by
      have h1 := sum_fin_split_block (fun i ↦ X i ω) hk₀_le_m
      have h2 := fin_sum_prefix_succ_sub (fun i ↦ X i ω) i₀
      have hi₀_succ : i₀.val + 1 = k₀ := by simp [i₀]; omega
      simp only [S, hi₀_succ] at h1 h2 ⊢; rw [h1, ← h2]; abel
    have htri : ‖S m ω‖ ≤ ‖S (k₀ - 1) ω‖ + ‖X i₀ ω‖ +
        ‖∑ i : Fin n with k₀ ≤ i.val ∧ i.val < m, X i ω‖ := by
      rw [hSm_eq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀.1), hHk₀,
      ⟨m, hk₀_le_m, hmn, by linarith⟩⟩
  have hind_mul (k : ℕ) : μ.real (H k ∩ B k) = μ.real (H k) * μ.real (B k) := by
    rw [hH_pre k, hB_pre k, measureReal_def, measureReal_def, measureReal_def,
      indepFun_iff_measure_inter_preimage_eq_mul.mp
        (hind.indepFun_finset _ _ (Finset.disjoint_filter_filter_not _ _ _) hX)
        _ _ (hSH_meas k) (hSB_meas k), ENNReal.toReal_mul]
  calc μ.real {ω : Ω | t + s + r < maxPartialNorm X ω}
      ≤ μ.real {ω : Ω | s < maxSingleNorm X ω} +
          μ.real (⋃ k ∈ Finset.range (n + 1), H k ∩ B k) :=
        (measureReal_mono h_sub).trans (measureReal_union_le _ _)
    _ ≤ μ.real {ω : Ω | s < maxSingleNorm X ω} +
          ∑ k ∈ Finset.range (n + 1), μ.real (H k) * μ.real (B k) := by
        refine add_le_add le_rfl ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
        exact Finset.sum_congr rfl fun k _ ↦ hind_mul k
    _ ≤ μ.real {ω : Ω | s < maxSingleNorm X ω} +
          ∑ k ∈ Finset.range (n + 1),
            μ.real (H k) * (c * μ.real {ω : Ω | t < maxPartialNorm X ω}) :=
        add_le_add le_rfl
          (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hB k) measureReal_nonneg)
    _ = μ.real {ω : Ω | s < maxSingleNorm X ω} +
          c * (μ.real {ω : Ω | t < maxPartialNorm X ω}) ^ 2 := by
        rw [← Finset.sum_mul, sum_stopping_measureReal_eq hX t]; ring

/-- **Hoffmann–Jørgensen Tail Inequality** (general non-symmetric form) for mutually independent
random vectors in a second-countable Borel-measurable seminormed additive commutative group:
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > 3t + s\}) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| > s\}) +
\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > t\})^2$. -/
theorem measureReal_maxPartialNorm_gt_three_mul_add_le {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (t s : ℝ) :
    μ.real {ω : Ω | 3 * t + s < maxPartialNorm X ω} ≤
      μ.real {ω : Ω | s < maxSingleNorm X ω} +
        (μ.real {ω : Ω | t < maxPartialNorm X ω}) ^ 2 := by
  have := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le ht (maxPartialNorm_nonneg X ω) :
        {ω : Ω | t < maxPartialNorm X ω} = Set.univ), probReal_univ, one_pow]
    linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | 3 * t + s < maxPartialNorm X ω}),
      measureReal_nonneg (μ := μ) (s := {ω : Ω | s < maxSingleNorm X ω})]
  by_cases hs : s < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le hs (maxSingleNorm_nonneg X ω) :
        {ω : Ω | s < maxSingleNorm X ω} = Set.univ), probReal_univ]
    linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | 3 * t + s < maxPartialNorm X ω}),
      sq_nonneg (μ.real {ω : Ω | t < maxPartialNorm X ω})]
  push Not at ht hs
  obtain ⟨X', hX'_meas, hX'_ae, hind'⟩ := exists_measurable_ae_eq_fin hX hind
  have h_all : ∀ᵐ ω ∂μ, ∀ i, X' i ω = X i ω := ae_all_iff.mpr hX'_ae
  have heq_M (u : ℝ) : μ.real {ω : Ω | u < maxPartialNorm X ω} =
      μ.real {ω : Ω | u < maxPartialNorm X' ω} := measureReal_congr (by
    filter_upwards [h_all] with ω hω; simp only [lt_maxPartialNorm_iff, hω])
  rw [heq_M (3 * t + s), heq_M t, measureReal_congr (by
    filter_upwards [h_all] with ω hω; simp only [lt_maxSingleNorm_iff hs, hω] :
    ({ω : Ω | s < maxSingleNorm X ω} : Set Ω) =ᵐ[μ] {ω : Ω | s < maxSingleNorm X' ω})]
  have hres := hoffmannJorgensen_of_block_bound hX'_meas hind' ht hs (r := 2 * t) (c := 1)
    (by linarith) fun k ↦ by
      rw [one_mul]; refine measureReal_mono fun ω ⟨m, hkm, hmn, hgt⟩ ↦ ?_
      have hdiff : ∑ i : Fin n with k ≤ i.val ∧ i.val < m, X' i ω =
          (∑ i : Fin n with i.val < m, X' i ω) - (∑ i : Fin n with i.val < k, X' i ω) := by
        rw [sum_fin_split_block (fun i ↦ X' i ω) hkm]; abel
      rw [hdiff] at hgt
      exact show t < maxPartialNorm X' ω by
        linarith [norm_sub_le (∑ i : Fin n with i.val < m, X' i ω)
          (∑ i : Fin n with i.val < k, X' i ω), norm_sum_lt_le_maxPartialNorm X' ω hmn,
          norm_sum_lt_le_maxPartialNorm X' ω (hkm.trans hmn)]
  simpa only [one_mul, show t + s + 2 * t = 3 * t + s by ring] using hres

/-- **Hoffmann–Jørgensen Tail Inequality** (symmetric maximal form): for mutually independent
symmetric random vectors in a second-countable Borel-measurable real seminormed space,
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > 2t + s\}) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| > s\}) +
2\,\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > t\})^2$. -/
theorem measureReal_maxPartialNorm_gt_two_mul_add_le_of_symm {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i)) (t s : ℝ) :
    μ.real {ω : Ω | 2 * t + s < maxPartialNorm X ω} ≤
      μ.real {ω : Ω | s < maxSingleNorm X ω} +
        2 * (μ.real {ω : Ω | t < maxPartialNorm X ω}) ^ 2 := by
  have := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le ht (maxPartialNorm_nonneg X ω) :
        {ω : Ω | t < maxPartialNorm X ω} = Set.univ), probReal_univ, one_pow]
    linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | 2 * t + s < maxPartialNorm X ω}),
      measureReal_nonneg (μ := μ) (s := {ω : Ω | s < maxSingleNorm X ω})]
  by_cases hs : s < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le hs (maxSingleNorm_nonneg X ω) :
        {ω : Ω | s < maxSingleNorm X ω} = Set.univ), probReal_univ]
    linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | 2 * t + s < maxPartialNorm X ω}),
      sq_nonneg (μ.real {ω : Ω | t < maxPartialNorm X ω})]
  push Not at ht hs
  obtain ⟨X', ν, hX'_meas, h_all, hind', _, hν_symm, hmap_pi'⟩ := exists_symm_pi_fin hX hind hsymm
  let P : Measure (Fin n → E) := Measure.pi ν
  have hmap_pi : μ.map (fun ω i ↦ X' i ω) = P := hmap_pi'
  have heq_M (u : ℝ) : μ.real {ω : Ω | u < maxPartialNorm X ω} =
      μ.real {ω : Ω | u < maxPartialNorm X' ω} := measureReal_congr (by
    filter_upwards [h_all] with ω hω; simp only [lt_maxPartialNorm_iff, hω])
  rw [heq_M (2 * t + s), heq_M t, measureReal_congr (by
    filter_upwards [h_all] with ω hω; simp only [lt_maxSingleNorm_iff hs, hω] :
    ({ω : Ω | s < maxSingleNorm X ω} : Set Ω) =ᵐ[μ] {ω : Ω | s < maxSingleNorm X' ω})]
  have hres := hoffmannJorgensen_of_block_bound hX'_meas hind' ht hs (r := t) (c := 2) ht fun k ↦ by
    let flip : (Fin n → E) → (Fin n → E) := fun x i ↦ if k ≤ i.val then x i else -x i
    have hflip_meas : Measurable flip :=
      measurable_sign_flip continuous_neg.measurable (fun i ↦ k ≤ i.val)
    have hflip_mp : P.map flip = P :=
      pi_sign_flip_mask_eq ν continuous_neg.measurable hν_symm (fun i ↦ k ≤ i.val)
    let E_B : Set (Fin n → E) := {x | ∃ m, k ≤ m ∧ m ≤ n ∧
      t < ‖∑ i : Fin n with k ≤ i.val ∧ i.val < m, x i‖}
    let E_M : Set (Fin n → E) := {x | ∃ m ≤ n, t < ‖∑ i : Fin n with i.val < m, x i‖}
    have hE_B_meas : MeasurableSet E_B := by
      rw [show E_B = ⋃ m ∈ (Finset.range (n + 1)).filter (fun m ↦ k ≤ m),
          {x : Fin n → E | t < ‖∑ i : Fin n with k ≤ i.val ∧ i.val < m, x i‖} by
        ext x; simp [E_B, Finset.mem_range]; tauto]
      exact Finset.measurableSet_biUnion _ fun m _ ↦
        (isOpen_lt continuous_const (continuous_norm.comp
          (continuous_finsetSum _ fun i _ ↦ continuous_apply i))).measurableSet
    have hE_M_meas : MeasurableSet E_M := by
      rw [show E_M = ⋃ m ∈ Finset.range (n + 1),
          {x : Fin n → E | t < ‖∑ i : Fin n with i.val < m, x i‖} by ext x; simp [E_M]]
      exact Finset.measurableSet_biUnion _ fun m _ ↦
        (isOpen_lt continuous_const (continuous_norm.comp
          (continuous_finsetSum _ fun i _ ↦ continuous_apply i))).measurableSet
    have hsub : E_B ⊆ E_M ∪ flip ⁻¹' E_M := fun x ⟨m, hkm, hmn, hgt⟩ ↦ by
      have hsum_flip : (∑ i : Fin n with i.val < m, x i) + (∑ i : Fin n with i.val < m, flip x i) =
          (∑ i : Fin n with k ≤ i.val ∧ i.val < m, x i) +
            (∑ i : Fin n with k ≤ i.val ∧ i.val < m, x i) := by
        have h1 : (∑ i : Fin n with i.val < k, flip x i) = -(∑ i : Fin n with i.val < k, x i) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i hi ↦ by
            have hk : ¬ k ≤ i.val := not_le.mpr (Finset.mem_filter.mp hi).2
            simp only [flip, hk, ↓reduceIte]
        have h2 : (∑ i : Fin n with k ≤ i.val ∧ i.val < m, flip x i) =
            ∑ i : Fin n with k ≤ i.val ∧ i.val < m, x i :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp only [flip, (Finset.mem_filter.mp hi).2.1, ↓reduceIte]
        rw [sum_fin_split_block x hkm, sum_fin_split_block (flip x) hkm, h1, h2]; abel
      have htri : 2 * ‖∑ i : Fin n with k ≤ i.val ∧ i.val < m, x i‖ ≤
          ‖∑ i : Fin n with i.val < m, x i‖ + ‖∑ i : Fin n with i.val < m, flip x i‖ := by
        rw [← norm_add_self_eq_two_mul, ← hsum_flip]; exact norm_add_le _ _
      exact if h1 : t < ‖∑ i : Fin n with i.val < m, x i‖ then Or.inl ⟨m, hmn, h1⟩
        else Or.inr ⟨m, hmn, by linarith⟩
    have hfp : P.real (flip ⁻¹' E_M) = P.real E_M := by
      rw [measureReal_def, ← Measure.map_apply hflip_meas hE_M_meas, hflip_mp, ← measureReal_def]
    have hL : μ.real {ω : Ω | ∃ m, k ≤ m ∧ m ≤ n ∧
        t < ‖∑ i : Fin n with k ≤ i.val ∧ i.val < m, X' i ω‖} = P.real E_B := by
      rw [measureReal_def, measureReal_def, ← hmap_pi,
        Measure.map_apply (Measurable.of_eval hX'_meas) hE_B_meas]; rfl
    have hR : μ.real {ω : Ω | t < maxPartialNorm X' ω} = P.real E_M := by
      rw [show {ω : Ω | t < maxPartialNorm X' ω} = (fun ω i ↦ X' i ω) ⁻¹' E_M by
        ext ω; simp [E_M, lt_maxPartialNorm_iff], measureReal_def, measureReal_def, ← hmap_pi,
        Measure.map_apply (Measurable.of_eval hX'_meas) hE_M_meas]
    rw [hL, hR]
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hfp, two_mul]))
  simpa only [show t + s + t = 2 * t + s by ring] using hres

/-- **Hoffmann–Jørgensen Tail Inequality** (symmetric full-sum form):
$\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| > 2t + s\}) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \|X_i\| > s\}) +
8\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| > t\})^2$. -/
theorem measureReal_norm_sum_gt_two_mul_add_le_of_symm {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i)) (t s : ℝ) :
    μ.real {ω : Ω | 2 * t + s < ‖∑ i : Fin n, X i ω‖} ≤
      μ.real {ω : Ω | s < maxSingleNorm X ω} +
        8 * (μ.real {ω : Ω | t < ‖∑ i : Fin n, X i ω‖}) ^ 2 := by
  have := hind.isProbabilityMeasure
  have h1 : μ.real {ω : Ω | 2 * t + s < ‖∑ i : Fin n, X i ω‖} ≤
      μ.real {ω : Ω | 2 * t + s < maxPartialNorm X ω} :=
    measureReal_mono fun ω hω ↦ lt_of_lt_of_le (mem_ofPred.mp hω) (norm_sum_le_maxPartialNorm X ω)
  nlinarith [measureReal_maxPartialNorm_gt_two_mul_add_le_of_symm hX hind hsymm t s,
    measureReal_maxPartialNorm_gt_le_two_mul hX hind hsymm t,
    measureReal_nonneg (μ := μ) (s := {ω : Ω | t < maxPartialNorm X ω})]

private lemma antitone_measureReal_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (f : Ω → ℝ) : Antitone (fun u : ℝ ↦ μ.real {ω : Ω | u < f ω}) :=
  fun _ _ hab ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hab hω

private lemma integrableOn_measureReal_gt_Ioi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) :
    IntegrableOn (fun u : ℝ ↦ μ.real {ω : Ω | u < f ω}) (Ioi (0 : ℝ)) volume := by
  refine ⟨(antitone_measureReal_gt f).measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)],
    ← lintegral_eq_lintegral_meas_lt μ hf_nn hf.aemeasurable]
  exact hf.lintegral_lt_top

/-- Layercake expectation bound from a non-symmetric Hoffmann–Jørgensen tail inequality: if
$\mu_{\mathbb{R}}(\{M > t_0\}) \le 1/8$ and $\mu_{\mathbb{R}}(\{M > 3t + s\}) \le
\mu_{\mathbb{R}}(\{N > s\}) + \mu_{\mathbb{R}}(\{M > t\})^2$ for $t, s \ge 0$, then
$\int M\,\mathrm{d}\mu \le 6 t_0 + 8 \int N\,\mathrm{d}\mu$. -/
theorem integral_le_six_mul_add_eight_mul_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N : Ω → ℝ} (hM : Integrable M μ) (hN : Integrable N μ)
    (hM_nn : 0 ≤ᵐ[μ] M) (hN_nn : 0 ≤ᵐ[μ] N) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hp : μ.real {ω | t₀ < M ω} ≤ 1 / 8)
    (htail : ∀ t s, 0 ≤ t → 0 ≤ s →
      μ.real {ω | 3 * t + s < M ω} ≤ μ.real {ω | s < N ω} + (μ.real {ω | t < M ω}) ^ 2) :
    ∫ ω, M ω ∂μ ≤ 6 * t₀ + 8 * ∫ ω, N ω ∂μ := by
  let gM : ℝ → ℝ := fun u ↦ μ.real {ω | u < M ω}
  let gN : ℝ → ℝ := fun u ↦ μ.real {ω | u < N ω}
  have hgM_anti : Antitone gM := antitone_measureReal_gt M
  have hgM_int : IntegrableOn gM (Ioi (0 : ℝ)) volume := integrableOn_measureReal_gt_Ioi hM hM_nn
  have hgN_int : IntegrableOn gN (Ioi (0 : ℝ)) volume := integrableOn_measureReal_gt_Ioi hN hN_nn
  have hM_eq : ∫ ω, M ω ∂μ = ∫ u in Ioi (0 : ℝ), gM u := hM.integral_eq_integral_meas_lt hM_nn
  have hN_eq : ∫ ω, N ω ∂μ = ∫ u in Ioi (0 : ℝ), gN u := hN.integral_eq_integral_meas_lt hN_nn
  have hsplit : ∫ u in Ioi (0 : ℝ), gM u =
      (∫ u in Ioc (0 : ℝ) (3 * t₀), gM u) + ∫ u in Ioi (3 * t₀), gM u := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hgM_int.mono_set Ioc_subset_Ioi_self)
      (hgM_int.mono_set (Ioi_subset_Ioi (by linarith))), Ioc_union_Ioi_eq_Ioi (by linarith)]
  have hpart1 : ∫ u in Ioc (0 : ℝ) (3 * t₀), gM u ≤ 3 * t₀ := by
    have hIoc_fin : volume (Ioc (0 : ℝ) (3 * t₀)) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    calc ∫ u in Ioc (0 : ℝ) (3 * t₀), gM u
        ≤ ∫ _ in Ioc (0 : ℝ) (3 * t₀), (1 : ℝ) :=
          setIntegral_mono_on (hgM_int.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const hIoc_fin.ne) measurableSet_Ioc fun _ _ ↦ measureReal_le_one
      _ = 3 * t₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith),
            sub_zero]
  have hshift : ∫ u in Ioi (3 * t₀), gM u = 4 * ∫ v in Ioi (0 : ℝ), gM (3 * t₀ + 4 * v) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (Set.indicator (Ioi (3 * t₀)) gM) (3 * t₀),
      show (fun w ↦ Set.indicator (Ioi (3 * t₀)) gM (3 * t₀ + w)) =
        Set.indicator (Ioi (0 : ℝ)) (fun w ↦ gM (3 * t₀ + w)) by
        ext w; by_cases hw : (0 : ℝ) < w
        · simp [hw, show 3 * t₀ < 3 * t₀ + w by linarith]
        · simp [hw, show ¬ (3 * t₀ < 3 * t₀ + w) by linarith],
      integral_indicator measurableSet_Ioi]
    simpa [mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' (fun w ↦ gM (3 * t₀ + w))
      (0 : ℝ) (b := (4 : ℝ)) (by norm_num)).symm
  have hcomp_anti : Antitone (fun v : ℝ ↦ gM (3 * t₀ + 4 * v)) :=
    fun _ _ hab ↦ hgM_anti (by linarith)
  have hcomp_int : IntegrableOn (fun v : ℝ ↦ gM (3 * t₀ + 4 * v)) (Ioi (0 : ℝ)) volume :=
    hgM_int.mono' hcomp_anti.measurable.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact hgM_anti (show v ≤ 3 * t₀ + 4 * v by have : 0 < v := hv; linarith)))
  have hpart2 : ∫ v in Ioi (0 : ℝ), gM (3 * t₀ + 4 * v) ≤
      (∫ v in Ioi (0 : ℝ), gN v) + (1 / 8 : ℝ) * ∫ v in Ioi (0 : ℝ), gM v := by
    have hpt : ∀ v ∈ Ioi (0 : ℝ), gM (3 * t₀ + 4 * v) ≤ gN v + (1 / 8 : ℝ) * gM v := fun v hv ↦ by
      have hv0 : 0 ≤ v := le_of_lt hv
      have h1 := htail (t₀ + v) v (by linarith) hv0
      rw [show 3 * (t₀ + v) + v = 3 * t₀ + 4 * v by ring] at h1
      have hsq : gM (t₀ + v) ^ 2 ≤ (1 / 8 : ℝ) * gM v := by
        rw [sq]
        exact mul_le_mul ((hgM_anti (by linarith)).trans hp) (hgM_anti (by linarith))
          measureReal_nonneg (by norm_num)
      exact h1.trans (add_le_add le_rfl hsq)
    calc ∫ v in Ioi (0 : ℝ), gM (3 * t₀ + 4 * v)
        ≤ ∫ v in Ioi (0 : ℝ), (gN v + (1 / 8 : ℝ) * gM v) :=
          setIntegral_mono_on hcomp_int (hgN_int.add (hgM_int.const_mul (1 / 8)))
            measurableSet_Ioi hpt
      _ = (∫ v in Ioi (0 : ℝ), gN v) + (1 / 8 : ℝ) * ∫ v in Ioi (0 : ℝ), gM v := by
          rw [integral_add hgN_int (hgM_int.const_mul (1 / 8)), integral_const_mul]
  linarith

/-- If `maxSingleNorm X` is integrable, then `maxPartialNorm X` is integrable. -/
theorem integrable_maxPartialNorm_of_integrable_maxSingleNorm {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hInt : Integrable (maxSingleNorm X) μ) :
    Integrable (maxPartialNorm X) μ :=
  (hInt.const_mul (n : ℝ)).mono' (aemeasurable_maxPartialNorm hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (maxPartialNorm_nonneg X ω)]
      exact maxPartialNorm_le_mul_maxSingleNorm X ω)

/-- **Hoffmann–Jørgensen $L^1$ Inequality** for mutually independent random vectors: if
$t_0 \ge 0$ satisfies $\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > t_0\}) \le 1/8$,
then $\int \max_{k \le n} \|\sum_{i < k} X_i\|\,\mathrm{d}\mu \le
8\,(t_0 + \int \max_{i < n} \|X_i\|\,\mathrm{d}\mu)$. -/
theorem integral_maxPartialNorm_le {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hInt : Integrable (maxSingleNorm X) μ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hp : μ.real {ω : Ω | t₀ < maxPartialNorm X ω} ≤ 1 / 8) :
    ∫ ω, maxPartialNorm X ω ∂μ ≤ 8 * (t₀ + ∫ ω, maxSingleNorm X ω ∂μ) := by
  have := hind.isProbabilityMeasure
  linarith [integral_le_six_mul_add_eight_mul_of_tail
    (integrable_maxPartialNorm_of_integrable_maxSingleNorm hX hInt) hInt
    (Eventually.of_forall (maxPartialNorm_nonneg X))
    (Eventually.of_forall (maxSingleNorm_nonneg X)) ht₀ hp
    (fun t s _ _ ↦ measureReal_maxPartialNorm_gt_three_mul_add_le hX hind t s)]

/-- **Hoffmann–Jørgensen $L^1$ Inequality** for the full partial sum $\|\sum_{i < n} X_i\|$. -/
theorem integral_norm_sum_le {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hInt : Integrable (maxSingleNorm X) μ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hp : μ.real {ω : Ω | t₀ < maxPartialNorm X ω} ≤ 1 / 8) :
    ∫ ω, ‖∑ i : Fin n, X i ω‖ ∂μ ≤ 8 * (t₀ + ∫ ω, maxSingleNorm X ω ∂μ) := by
  have hsum_meas : AEMeasurable (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable
      |>.comp_aemeasurable (AEMeasurable.of_eval hX)
  have hM_int := integrable_maxPartialNorm_of_integrable_maxSingleNorm hX hInt
  have hsum_int : Integrable (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ :=
    hM_int.mono' hsum_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_le_maxPartialNorm X ω)
  exact (integral_mono hsum_int hM_int (norm_sum_le_maxPartialNorm X)).trans
    (integral_maxPartialNorm_le hX hind hInt ht₀ hp)

end HoffmannJorgensen

section Witnesses

open TauCeti.Probability

/-- **Sharpness of Lévy's constant $2$**: for two independent Rademacher variables on
$(\mathrm{Fin}\,2 \to \mathbb{R}, \mu_{\mathrm{Rad}}^{\otimes 2})$, both the partial-sum maximal
probability $\mu_{\mathbb{R}}(\{\max_{k \le 2} |S_k| \ge 1\}) = 1$ and the summand maximal
probability $\mu_{\mathbb{R}}(\{\max_{i < 2} |X_i| \ge 1\}) = 1$ attain equality in Lévy's
inequalities against $2\,\mu_{\mathbb{R}}(\{|S_2| \ge 1\}) = 2 \cdot (1/2) = 1$. -/
theorem exists_rademacher_levy_tight :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    (∀ i, AEMeasurable (X i) μ) ∧ iIndepFun X μ ∧ (∀ i, μ.map (X i) = μ.map (-X i)) ∧
      μ.real {ω | (1 : ℝ) ≤ maxPartialNorm X ω} = 1 ∧
      μ.real {ω | (1 : ℝ) ≤ maxSingleNorm X ω} = 1 ∧
      μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} = 1 / 2 := by
  intro μ X
  have hmeas : ∀ i : Fin 2, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hproj (i : Fin 2) : μ.map (X i) = rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).map_eq
  have hsymm (i : Fin 2) : μ.map (X i) = μ.map (-X i) := by
    have hneg_eq : (-X i) = Neg.neg ∘ X i := rfl
    rw [hneg_eq, ← Measure.map_map continuous_neg.measurable (hmeas i), hproj i]
    exact rademacherMeasure_map_neg.symm
  have hsupp : ∀ᵐ ω ∂μ, ∀ i : Fin 2, ω i = 1 ∨ ω i = -1 :=
    ae_all_iff.mpr fun i ↦ ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hproj i)
  have hM : μ.real {ω | (1 : ℝ) ≤ maxPartialNorm X ω} = 1 := by
    have hae : ({ω : Fin 2 → ℝ | (1 : ℝ) ≤ maxPartialNorm X ω} : Set (Fin 2 → ℝ)) =ᵐ[μ] univ := by
      filter_upwards [hsupp] with ω hω
      refine ⟨fun _ ↦ trivial, fun _ ↦ le_maxPartialNorm_iff.mpr ⟨1, by decide, ?_⟩⟩
      have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) = {0} := by decide
      have h0 : ‖X 0 ω‖ = 1 := by rcases hω 0 with h | h <;> simp [X, h]
      rw [hf, Finset.sum_singleton]
      exact h0.ge
    rw [measureReal_congr hae, probReal_univ]
  have hS : μ.real {ω | (1 : ℝ) ≤ maxSingleNorm X ω} = 1 := by
    have hae : ({ω : Fin 2 → ℝ | (1 : ℝ) ≤ maxSingleNorm X ω} : Set (Fin 2 → ℝ)) =ᵐ[μ] univ := by
      filter_upwards [hsupp] with ω hω
      refine ⟨fun _ ↦ trivial, fun _ ↦ (le_maxSingleNorm_iff one_pos).mpr ⟨0, ?_⟩⟩
      have h0 : ‖X 0 ω‖ = 1 := by rcases hω 0 with h | h <;> simp [X, h]
      exact h0.ge
    rw [measureReal_congr hae, probReal_univ]
  have hfull : μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} = 1 / 2 := by
    have hae : ({ω : Fin 2 → ℝ | (1 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} : Set (Fin 2 → ℝ)) =ᵐ[μ]
        Set.univ.pi (fun _ ↦ {(-1 : ℝ)}) ∪ Set.univ.pi (fun _ ↦ {(1 : ℝ)}) := by
      filter_upwards [hsupp] with ω hω
      simp only [Fin.sum_univ_two, X, Real.norm_eq_abs, mem_union,
        mem_univ_pi, mem_singleton_iff, Fin.forall_fin_two]
      rcases hω 0 with h0 | h0 <;> rcases hω 1 with h1 | h1 <;>
        norm_num [h0, h1]
    rw [measureReal_congr hae]
    have hdisj : Disjoint (Set.univ.pi (fun _ : Fin 2 ↦ {(-1 : ℝ)}))
        (Set.univ.pi (fun _ : Fin 2 ↦ {(1 : ℝ)})) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        have h10 : ω 0 = -1 := h1 0 trivial
        have h20 : ω 0 = 1 := h2 0 trivial
        linarith
    rw [measureReal_union hdisj (.univ_pi fun _ ↦ measurableSet_singleton _),
      measureReal_def, measureReal_def, Measure.pi_pi, Measure.pi_pi]
    simp [rademacherMeasure_singleton]; norm_num
  exact ⟨fun i ↦ (hmeas i).aemeasurable, hind, hsymm, hM, hS, hfull⟩

/-- **Necessity of symmetry in Lévy's inequality**: deterministic mutually independent real random
variables $X_0 \equiv 1$, $X_1 \equiv -1$ on $(\mathbb{R}, \mu_{\mathrm{Rad}})$ satisfy
$\mu_{\mathbb{R}}(\{\max_{k \le 2} |S_k| > 1/2\}) = 1$ while
$\mu_{\mathbb{R}}(\{|S_2| > 1/2\}) = 0$, violating Lévy's inequality for every constant $C$. -/
theorem exists_nonsymmetric_indep_levy_counterexample :
    ∃ (X : Fin 2 → ℝ → ℝ), (∀ i, Measurable (X i)) ∧ iIndepFun X rademacherMeasure ∧
      rademacherMeasure.real {ω | (1 / 2 : ℝ) < maxPartialNorm X ω} = 1 ∧
      rademacherMeasure.real {ω | (1 / 2 : ℝ) < ‖∑ i : Fin 2, X i ω‖} = 0 := by
  let X : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
  have hmeas : ∀ i, Measurable (X i) := fun i ↦ by fin_cases i <;> exact measurable_const
  have hind : iIndepFun X rademacherMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases hmem : ∀ i ∈ s, X i 0 ∈ sets i
    · have hpre (i : Fin 2) (hi : i ∈ s) : X i ⁻¹' sets i = univ :=
        eq_univ_of_forall fun ω ↦ by fin_cases i <;> simpa [X] using hmem _ hi
      have hinter : (⋂ i ∈ s, X i ⁻¹' sets i) = univ :=
        eq_univ_of_forall fun ω ↦ mem_iInter₂.mpr fun i hi ↦ by rw [hpre i hi]; trivial
      rw [hinter, measure_univ, Finset.prod_eq_one fun i hi ↦ by rw [hpre i hi, measure_univ]]
    · push Not at hmem; obtain ⟨i₀, hi₀, hnot⟩ := hmem
      have hpre : X i₀ ⁻¹' sets i₀ = ∅ :=
        eq_empty_of_forall_notMem fun ω hω ↦ hnot (by fin_cases i₀ <;> simpa [X] using hω)
      have hsub : (⋂ i ∈ s, X i ⁻¹' sets i) ⊆ ∅ :=
        (biInter_subset_of_mem hi₀).trans hpre.subset
      rw [subset_empty_iff.mp hsub, measure_empty, Finset.prod_eq_zero hi₀ (by simp [hpre])]
  refine ⟨X, hmeas, hind, ?_, ?_⟩
  · have hu : {ω : ℝ | (1 / 2 : ℝ) < maxPartialNorm X ω} = univ := eq_univ_of_forall fun ω ↦
      lt_maxPartialNorm_iff.mpr ⟨1, by decide, by
        have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) = {0} := by decide
        rw [hf, Finset.sum_singleton]; simp [X]; norm_num⟩
    rw [hu, probReal_univ]
  · have he : {ω : ℝ | (1 / 2 : ℝ) < ‖∑ i : Fin 2, X i ω‖} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ by simp [Fin.sum_univ_two, X] at hω; linarith
    rw [he, measureReal_empty]

end Witnesses

end ProbabilityTheory
