module

public import PaperLib.Probability.Concentration.EmpiricalBernstein

/-!
# Samuelson's Inequality, Bessel Standard Deviation Bounds, and Bimodal Extreme Deviations

Finite-sample extreme deviation inequalities of Samuelson (1968) / Nair (1948) for both
population-normalized (`ProbabilityTheory.sampleStdDev`) and Bessel-corrected
(`ProbabilityTheory.unbiasedSampleStdDev`) empirical standard deviations over finite real sample
spaces `x: ι → ℝ` (`[Fintype ι]`), together with exact variance-residual decompositions,
equality characterizations, and exact bimodal two-value z-score evaluations.

Under population normalization $\sigma(x) = \sqrt{|\iota|^{-1} \sum_i (x_i - \bar{x})^2}$, each
standardized deviation obeys $|(x_i - \bar{x}) / \sigma(x)| \le \sqrt{|\iota| - 1}$, with equality
achieved iff $|\iota| = 1$ or the remaining $|\iota| - 1$ coordinates are pairwise equal and $x$ is
nonconstant. Under Bessel normalization $s(x) = \sqrt{(|\iota| - 1)^{-1} \sum_i (x_i - \bar{x})^2}$,
the classical Samuelson bound $|(x_i - \bar{x}) / s(x)| \le (|\iota| - 1) / \sqrt{|\iota|}$ holds,
and is strictly smaller than the population-normalized extreme $\sqrt{|\iota| - 1}$ for every
$|\iota| \ge 2$. Totalized real division (`a / 0 = 0`) handles $|\iota| \le 1$ and constant samples
cleanly.

## Main declarations

- `ProbabilityTheory.card_sub_one_mul_unbiasedSampleVariance_eq_card_mul_sampleVariance`,
  `ProbabilityTheory.unbiasedSampleVariance_pos_iff`,
  `ProbabilityTheory.unbiasedSampleStdDev_eq_zero_iff`,
  `ProbabilityTheory.unbiasedSampleStdDev_pos_iff`: unconditional numerator identity and
  constancy/positivity characterizations for `unbiasedSampleVariance` and `unbiasedSampleStdDev`.
- `ProbabilityTheory.card_mul_sq_centerVec_add_sum_sq_diff_erase`: exact quadratic decomposition
  $|\iota| \tilde{x}_{i_0}^2 + \frac{1}{2} \sum_{j, k \ne i_0} (x_j - x_k)^2 =
  (|\iota| - 1) \sum_i \tilde{x}_i^2$.
- `ProbabilityTheory.abs_centerVec_le_sqrt_card_sub_one_mul_sampleStdDev`,
  `ProbabilityTheory.abs_centerVec_div_sampleStdDev_le`: sharp population Samuelson bounds
  $|\tilde{x}_{i_0}| \le \sqrt{|\iota| - 1}\,\sigma(x)$ and $|\tilde{x}_{i_0} / \sigma(x)| \le
  \sqrt{|\iota| - 1}$.
- `ProbabilityTheory.abs_centerVec_le_card_sub_one_div_sqrt_mul_unbiasedSampleStdDev`,
  `ProbabilityTheory.abs_centerVec_div_unbiasedSampleStdDev_le`: sharp Bessel Samuelson bounds
  $|\tilde{x}_{i_0}| \le ((|\iota| - 1) / \sqrt{|\iota|})\,s(x)$ and $|\tilde{x}_{i_0} / s(x)| \le
  (|\iota| - 1) / \sqrt{|\iota|}$.
- `ProbabilityTheory.bimodal_sampleMean_eq`, `ProbabilityTheory.bimodal_sampleVariance_eq`,
  `ProbabilityTheory.bimodal_centerVec_div_sampleStdDev_eq`,
  `ProbabilityTheory.card_sub_one_div_sqrt_lt_sqrt_sub_one`: exact bimodal two-value formulas
  $\sqrt{(n - q) / q}$ and strict separation $(n - 1) / \sqrt{n} < \sqrt{n - 1}$ for $n \ge 2$.

## Source correspondence

Anchored to:

-
  `card_sub_one_mul_unbiasedSampleVariance_eq_card_mul_sampleVariance`,
  `unbiasedSampleVariance_pos_iff`, `unbiasedSampleStdDev_eq_zero_iff`,
  `unbiasedSampleStdDev_pos_iff`.
-
  `card_mul_sq_centerVec_add_sum_sq_diff_erase`,
  `sq_centerVec_add_residual_eq_card_sub_one_mul_sampleVariance`,
  `sq_centerVec_le_card_sub_one_mul_sampleVariance`,
  `sq_centerVec_eq_card_sub_one_mul_sampleVariance_iff`.
- `abs_centerVec_le_sqrt_card_sub_one_mul_sampleStdDev`,
  `abs_centerVec_div_sampleStdDev_le`, `abs_centerVec_div_sampleStdDev_eq_iff`,
  `centerVec_div_sampleStdDev_eq_sqrt_iff`.
- `sq_centerVec_le_unbiasedSampleVariance_factor`,
  `sq_centerVec_eq_unbiasedSampleVariance_factor_iff`,
  `abs_centerVec_le_card_sub_one_div_sqrt_mul_unbiasedSampleStdDev`,
  `abs_centerVec_div_unbiasedSampleStdDev_le`,
  `abs_centerVec_div_unbiasedSampleStdDev_eq_iff`.
- `bimodal_sampleMean_eq`, `bimodal_centerVec_mem_eq`,
  `bimodal_centerVec_not_mem_eq`, `bimodal_sampleVariance_eq`, `bimodal_sampleStdDev_eq`,
  `bimodal_centerVec_div_sampleStdDev_eq`, `card_sub_one_div_sqrt_lt_sqrt_sub_one`.
- `samuelson_fin_two_bimodal_witness`,
  `exists_population_zscore_gt_bessel_bound`, `samuelson_strict_fin_three_witness`,
  `samuelson_const_guard_witness`.

## References

* L. J. K. Timp, N. Yorke-Smith, A. R. M Wolfert, *Solving Highly Constrained Multi-Objective
  Decision Problems with the IMAP-IGS Preference-Guided Metaheuristic Framework*,
  arXiv:2607.17304 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Unconditional Bessel-corrected variance and standard deviation identities -/

section UnbiasedIdentities

variable {ι : Type*} [Fintype ι]

/-- Fundamental numerator identity relating `unbiasedSampleVariance` and `sampleVariance` across
all finite index cardinalities (including $|\iota| \le 1$). -/
theorem card_sub_one_mul_unbiasedSampleVariance_eq_card_mul_sampleVariance (x : ι → ℝ) :
    ((Fintype.card ι - 1 : ℕ) : ℝ) * unbiasedSampleVariance x =
      (Fintype.card ι : ℝ) * sampleVariance x := by
  rcases le_or_gt (Fintype.card ι) 1 with hle | hgt
  · have hsub : Fintype.card ι - 1 = 0 := Nat.sub_eq_zero_of_le hle
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle
    have hconst : ∀ i j : ι, x i = x j := fun i j ↦ congrArg x (Subsingleton.elim i j)
    rw [hsub, Nat.cast_zero, zero_mul, (sampleVariance_eq_zero_iff x).mpr hconst, mul_zero]
  · have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hne1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hgt
      linarith
    rw [hcast, unbiasedSampleVariance_eq_div_mul_sampleVariance, ← mul_assoc,
      mul_div_cancel₀ _ hne1]

/-- `0 < unbiasedSampleVariance x` holds iff $x$ takes at least two distinct values. -/
theorem unbiasedSampleVariance_pos_iff (x : ι → ℝ) :
    0 < unbiasedSampleVariance x ↔ ∃ i j, x i ≠ x j := by
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [unbiasedSampleVariance_of_subsingleton x]
    exact ⟨fun h ↦ False.elim (lt_irrefl 0 h),
      fun ⟨i, j, hne⟩ ↦ False.elim (hne (congrArg x (Subsingleton.elim i j)))⟩
  · have hne : unbiasedSampleVariance x ≠ 0 ↔ ∃ i j, x i ≠ x j := by
      have h := not_congr (unbiasedSampleVariance_eq_zero_iff hge x)
      push Not at h
      exact h
    rw [← hne]
    exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (unbiasedSampleVariance_nonneg x) h.symm⟩

/-- Every sample with `0 < unbiasedSampleVariance x` has at least two elements. -/
lemma two_le_card_of_unbiasedSampleVariance_pos {x : ι → ℝ} (hx : 0 < unbiasedSampleVariance x) :
    2 ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact hx.ne' (unbiasedSampleVariance_of_subsingleton x)

/-- Over an empty index type, `ProbabilityTheory.unbiasedSampleStdDev` equals $0$. -/
@[simp, grind =] lemma unbiasedSampleStdDev_of_isEmpty [IsEmpty ι] (x : ι → ℝ) :
    unbiasedSampleStdDev x = 0 := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_of_isEmpty, Real.sqrt_zero]

/-- Over a subsingleton index type (`|\iota| ≤ 1`), `ProbabilityTheory.unbiasedSampleStdDev`
equals $0$. -/
lemma unbiasedSampleStdDev_of_subsingleton [Subsingleton ι] (x : ι → ℝ) :
    unbiasedSampleStdDev x = 0 := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_of_subsingleton, Real.sqrt_zero]

/-- `ProbabilityTheory.unbiasedSampleStdDev` vanishes on every constant sample. -/
@[simp] lemma unbiasedSampleStdDev_const (c : ℝ) : unbiasedSampleStdDev (fun _ : ι ↦ c) = 0 := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_const, Real.sqrt_zero]

/-- `unbiasedSampleStdDev x = 0` holds iff all coordinates of $x$ are pairwise equal. -/
theorem unbiasedSampleStdDev_eq_zero_iff (x : ι → ℝ) :
    unbiasedSampleStdDev x = 0 ↔ ∀ i j, x i = x j := by
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨fun _ i j ↦ congrArg x (Subsingleton.elim i j),
      fun _ ↦ unbiasedSampleStdDev_of_subsingleton x⟩
  · rw [unbiasedSampleStdDev_def, Real.sqrt_eq_zero (unbiasedSampleVariance_nonneg x),
      unbiasedSampleVariance_eq_zero_iff hge]

/-- `0 < unbiasedSampleStdDev x` holds iff $x$ takes at least two distinct values. -/
theorem unbiasedSampleStdDev_pos_iff (x : ι → ℝ) :
    0 < unbiasedSampleStdDev x ↔ ∃ i j, x i ≠ x j := by
  rw [unbiasedSampleStdDev_def, Real.sqrt_pos, unbiasedSampleVariance_pos_iff]

/-- Equivalence between `0 < unbiasedSampleStdDev x` and `0 < unbiasedSampleVariance x`. -/
lemma unbiasedSampleStdDev_pos_iff_unbiasedSampleVariance_pos (x : ι → ℝ) :
    0 < unbiasedSampleStdDev x ↔ 0 < unbiasedSampleVariance x := by
  rw [unbiasedSampleStdDev_def, Real.sqrt_pos]

end UnbiasedIdentities

/-! ### Exact variance-residual decomposition and Samuelson's inequalities -/

section VarianceResidual

private lemma sum_pairwise_diff_sq_finset {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    ∑ j ∈ s, ∑ k ∈ s, (u j - u k) ^ 2 =
      2 * ((s.card : ℝ) * ∑ j ∈ s, u j ^ 2 - (∑ j ∈ s, u j) ^ 2) := by
  have hexp : ∀ j k : ι, (u j - u k) ^ 2 = u j ^ 2 - 2 * (u j * u k) + u k ^ 2 :=
    fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma card_erase_univ (i₀ : ι) :
    (Finset.univ.erase i₀).card = Fintype.card ι - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]

/-- Exact quadratic decomposition separating a single entry $i_0$ from pairwise differences on
the remaining $|\iota| - 1$ coordinates:
$$|\iota| \tilde{x}_{i_0}^2 + \frac{1}{2} \sum_{j \ne i_0} \sum_{k \ne i_0} (x_j - x_k)^2 =
(|\iota| - 1) \sum_{i \in \iota} \tilde{x}_i^2.$$ -/
theorem card_mul_sq_centerVec_add_sum_sq_diff_erase (x : ι → ℝ) (i₀ : ι) :
    (Fintype.card ι : ℝ) * centerVec x i₀ ^ 2 +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i₀, ∑ k ∈ Finset.univ.erase i₀, (x j - x k) ^ 2 =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ i : ι, centerVec x i ^ 2 := by
  set s := Finset.univ.erase i₀
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hcard : (s.card : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [card_erase_univ i₀]
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hsum_s : ∑ j ∈ s, centerVec x j = -centerVec x i₀ := by
    have h := Finset.add_sum_erase Finset.univ (centerVec x) (Finset.mem_univ i₀)
    rw [sum_centerVec] at h
    linarith
  have hsum_sq : ∑ i : ι, centerVec x i ^ 2 = centerVec x i₀ ^ 2 + ∑ j ∈ s, centerVec x j ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ centerVec x i ^ 2) (Finset.mem_univ i₀)).symm
  have hdiff : ∀ j k : ι, x j - x k = centerVec x j - centerVec x k := fun j k ↦ by
    simp only [centerVec_apply]; ring
  simp_rw [hdiff]
  rw [sum_pairwise_diff_sq_finset s (centerVec x), hcard, hsum_s, hsum_sq, hcast]
  ring

/-- Normalized variance-residual identity dividing out the factor $|\iota| > 0$:
$$\tilde{x}_{i_0}^2 + \frac{1}{2 |\iota|} \sum_{j \ne i_0} \sum_{k \ne i_0} (x_j - x_k)^2 =
(|\iota| - 1)\,\mathrm{Var}(x).$$ -/
theorem sq_centerVec_add_residual_eq_card_sub_one_mul_sampleVariance (x : ι → ℝ) (i₀ : ι) :
    centerVec x i₀ ^ 2 +
        (∑ j ∈ Finset.univ.erase i₀, ∑ k ∈ Finset.univ.erase i₀, (x j - x k) ^ 2) /
          (2 * (Fintype.card ι : ℝ)) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x := by
  have : Nonempty ι := ⟨i₀⟩
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hid := card_mul_sq_centerVec_add_sum_sq_diff_erase x i₀
  rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec]
  field_simp [hcard_ne]
  linarith

end VarianceResidual

section SamuelsonPopulation

variable {ι : Type*} [Fintype ι]

/-- Squared deviation bound for any coordinate $i_0 \in \iota$ under population variance:
$(x_{i_0} - \bar{x})^2 \le (|\iota| - 1)\,\mathrm{Var}(x)$. -/
theorem sq_centerVec_le_card_sub_one_mul_sampleVariance (x : ι → ℝ) (i₀ : ι) :
    centerVec x i₀ ^ 2 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x := by
  classical
  have hres :
      0 ≤ (∑ j ∈ Finset.univ.erase i₀,
            ∑ k ∈ Finset.univ.erase i₀, (x j - x k) ^ 2) /
          (2 * (Fintype.card ι : ℝ)) := by
    refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hid := sq_centerVec_add_residual_eq_card_sub_one_mul_sampleVariance x i₀
  linarith

/-- Characterization of equality in `sq_centerVec_le_card_sub_one_mul_sampleVariance`: equality
holds iff all coordinates $j \ne i_0$ are pairwise equal. -/
theorem sq_centerVec_eq_card_sub_one_mul_sampleVariance_iff (x : ι → ℝ) (i₀ : ι) :
    centerVec x i₀ ^ 2 = ((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x ↔
      ∀ j k : ι, j ≠ i₀ → k ≠ i₀ → x j = x k := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  have hid := sq_centerVec_add_residual_eq_card_sub_one_mul_sampleVariance x i₀
  constructor
  · intro _heq j k hj hk
    have hsum0 :
        ∑ a ∈ Finset.univ.erase i₀, ∑ b ∈ Finset.univ.erase i₀, (x a - x b) ^ 2 = 0 := by
      have hdiv0 :
          (∑ a ∈ Finset.univ.erase i₀, ∑ b ∈ Finset.univ.erase i₀, (x a - x b) ^ 2) /
            (2 * (Fintype.card ι : ℝ)) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv0).resolve_right
        (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrow k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  · intro hconst
    have hsum0 :
        ∑ a ∈ Finset.univ.erase i₀, ∑ b ∈ Finset.univ.erase i₀, (x a - x b) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      rw [hconst a b (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1, sub_self,
        zero_pow two_ne_zero]
    rw [hsum0, zero_div, add_zero] at hid
    exact hid

/-- **Samuelson's inequality (population form, unnormalized)**: for any sample `x : ι → ℝ` and
`i₀ : ι`, $|x_{i_0} - \bar{x}| \le \sqrt{|\iota| - 1}\,\sigma(x)$. -/
theorem abs_centerVec_le_sqrt_card_sub_one_mul_sampleStdDev (x : ι → ℝ) (i₀ : ι) :
    |centerVec x i₀| ≤ √((Fintype.card ι - 1 : ℕ) : ℝ) * sampleStdDev x := by
  have hsq : centerVec x i₀ ^ 2 ≤ (√((Fintype.card ι - 1 : ℕ) : ℝ) * sampleStdDev x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sampleStdDev_sq]
    exact sq_centerVec_le_card_sub_one_mul_sampleVariance x i₀
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (sampleStdDev_nonneg x))

/-- **Samuelson's inequality (population z-score form)**: unconditionally for any `x : ι → ℝ` and
`i₀ : ι`, $|(x_{i_0} - \bar{x}) / \sigma(x)| \le \sqrt{|\iota| - 1}$. -/
theorem abs_centerVec_div_sampleStdDev_le (x : ι → ℝ) (i₀ : ι) :
    |centerVec x i₀ / sampleStdDev x| ≤ √((Fintype.card ι - 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le (sampleStdDev_nonneg x) with h0 | hpos
  · rw [← h0, div_zero, abs_zero]
    exact Real.sqrt_nonneg _
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact abs_centerVec_le_sqrt_card_sub_one_mul_sampleStdDev x i₀

/-- Signed upper bound for the population z-score:
$(x_{i_0} - \bar{x}) / \sigma(x) \le \sqrt{|\iota| - 1}$. -/
theorem centerVec_div_sampleStdDev_le (x : ι → ℝ) (i₀ : ι) :
    centerVec x i₀ / sampleStdDev x ≤ √((Fintype.card ι - 1 : ℕ) : ℝ) :=
  (le_abs_self _).trans (abs_centerVec_div_sampleStdDev_le x i₀)

/-- Equality characterization for `abs_centerVec_div_sampleStdDev_le`: whenever
`0 < sampleVariance x`, $|(x_{i_0} - \bar{x}) / \sigma(x)| = \sqrt{|\iota| - 1}$ iff all
remaining coordinates $j \ne i_0$ are pairwise equal. -/
theorem abs_centerVec_div_sampleStdDev_eq_iff {x : ι → ℝ} (hx : 0 < sampleVariance x) (i₀ : ι) :
    |centerVec x i₀ / sampleStdDev x| = √((Fintype.card ι - 1 : ℕ) : ℝ) ↔
      ∀ j k : ι, j ≠ i₀ → k ≠ i₀ → x j = x k := by
  have hσ_pos : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hdiv :
      (|centerVec x i₀ / sampleStdDev x| = √((Fintype.card ι - 1 : ℕ) : ℝ)) ↔
        (|centerVec x i₀| = √((Fintype.card ι - 1 : ℕ) : ℝ) * sampleStdDev x) := by
    rw [abs_div, abs_of_pos hσ_pos, div_eq_iff hσ_pos.ne']
  have hsq :
      (|centerVec x i₀| = √((Fintype.card ι - 1 : ℕ) : ℝ) * sampleStdDev x) ↔
        (centerVec x i₀ ^ 2 = ((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x) := by
    constructor
    · intro h
      have h2 : |centerVec x i₀| ^ 2 = (√((Fintype.card ι - 1 : ℕ) : ℝ) * sampleStdDev x) ^ 2 := by
        rw [h]
      rwa [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sampleStdDev_sq] at h2
    · intro h
      rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_mul (Nat.cast_nonneg _), ← sampleStdDev_def]
  exact hdiv.trans (hsq.trans (sq_centerVec_eq_card_sub_one_mul_sampleVariance_iff x i₀))

private lemma sum_erase_sub_eq_neg_card_mul_centerVec [DecidableEq ι]
    (x : ι → ℝ) (i₀ : ι) :
    ∑ k ∈ (Finset.univ : Finset ι).erase i₀, (x k - x i₀) =
      -(Fintype.card ι : ℝ) * centerVec x i₀ := by
  have hmean : ∑ k : ι, (x k - x i₀) = -(Fintype.card ι : ℝ) * centerVec x i₀ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      centerVec_apply, sampleMean_apply]
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
    field_simp [hne]
    ring
  have h0 := Finset.add_sum_erase (Finset.univ : Finset ι) (fun k ↦ x k - x i₀) (Finset.mem_univ i₀)
  rw [sub_self, zero_add] at h0
  rw [h0, hmean]

/-- Positive extreme characterization: whenever `0 < sampleVariance x`,
$(x_{i_0} - \bar{x}) / \sigma(x) = \sqrt{|\iota| - 1}$ iff every $j \ne i_0$ shares a common value
strictly below $x_{i_0}$. -/
theorem centerVec_div_sampleStdDev_eq_sqrt_iff {x : ι → ℝ} (hx : 0 < sampleVariance x) (i₀ : ι) :
    centerVec x i₀ / sampleStdDev x = √((Fintype.card ι - 1 : ℕ) : ℝ) ↔
      (∀ j k : ι, j ≠ i₀ → k ≠ i₀ → x j = x k) ∧ ∀ j : ι, j ≠ i₀ → x j < x i₀ := by
  have hσ_pos : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  constructor
  · intro heq
    have habs : |centerVec x i₀ / sampleStdDev x| = √((Fintype.card ι - 1 : ℕ) : ℝ) := by
      rw [heq, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hconst := (abs_centerVec_div_sampleStdDev_eq_iff hx i₀).mp habs
    have hlt_zero : (0 : ℝ) < centerVec x i₀ := by
      have : 2 ≤ Fintype.card ι := by
        by_contra hle
        push Not at hle
        have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact hx.ne' ((sampleVariance_eq_zero_iff x).mpr fun a b ↦
          congrArg x (Subsingleton.elim a b))
      have hsqrt_pos : 0 < √((Fintype.card ι - 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hdiv_pos : 0 < centerVec x i₀ / sampleStdDev x := by rw [heq]; exact hsqrt_pos
      exact (div_pos_iff_of_pos_right hσ_pos).mp hdiv_pos
    refine ⟨hconst, fun j hj ↦ ?_⟩
    classical
    have hsum := sum_erase_sub_eq_neg_card_mul_centerVec x i₀
    have hconst_sum : ∑ k ∈ Finset.univ.erase i₀, (x k - x i₀) =
        ((Fintype.card ι - 1 : ℕ) : ℝ) * (x j - x i₀) := by
      calc ∑ k ∈ Finset.univ.erase i₀, (x k - x i₀)
          = ∑ _k ∈ Finset.univ.erase i₀, (x j - x i₀) :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hconst k j (Finset.mem_erase.mp hk).1 hj]
        _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * (x j - x i₀) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
              nsmul_eq_mul]
    have hneg : ((Fintype.card ι - 1 : ℕ) : ℝ) * (x j - x i₀) < 0 := by
      rw [← hconst_sum, hsum]
      have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
      nlinarith
    have hc_nonneg : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · rintro ⟨hconst, hlt⟩
    have habs := (abs_centerVec_div_sampleStdDev_eq_iff hx i₀).mpr hconst
    obtain ⟨j₀, k₀, hne⟩ := (sampleVariance_pos_iff x).mp hx
    have hex_ne : ∃ j : ι, j ≠ i₀ := by
      by_cases hj : j₀ = i₀
      · refine ⟨k₀, fun hk ↦ hne ?_⟩
        rw [hj, hk]
      · exact ⟨j₀, hj⟩
    obtain ⟨j₁, hj₁⟩ := hex_ne
    have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i₀, j₁, hj₁.symm⟩
    have hpos_center : 0 ≤ centerVec x i₀ := by
      classical
      have hsum := sum_erase_sub_eq_neg_card_mul_centerVec x i₀
      have hle_sum : ∑ k ∈ Finset.univ.erase i₀, (x k - x i₀) < 0 := by
        calc ∑ k ∈ Finset.univ.erase i₀, (x k - x i₀)
            = ∑ _k ∈ Finset.univ.erase i₀, (x j₁ - x i₀) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hconst k j₁ (Finset.mem_erase.mp hk).1 hj₁]
          _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * (x j₁ - x i₀) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, nsmul_eq_mul]
          _ < 0 := by
              have hc : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              exact mul_neg_of_pos_of_neg hc (sub_neg.mpr (hlt j₁ hj₁))
      rw [hsum] at hle_sum
      have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hdiv_nonneg : 0 ≤ centerVec x i₀ / sampleStdDev x :=
      div_nonneg hpos_center hσ_pos.le
    rwa [abs_of_nonneg hdiv_nonneg] at habs

end SamuelsonPopulation

section SamuelsonUnbiased

variable {ι : Type*} [Fintype ι]

private lemma unbiasedSampleVariance_factor_eq (x : ι → ℝ) [Nonempty ι] :
    ((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x =
      (((Fintype.card ι - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card ι : ℝ)) *
        unbiasedSampleVariance x := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrel := card_sub_one_mul_unbiasedSampleVariance_eq_card_mul_sampleVariance x
  have heq :
      ((Fintype.card ι - 1 : ℕ) : ℝ) * ((Fintype.card ι : ℝ) * sampleVariance x) =
        ((Fintype.card ι - 1 : ℕ) : ℝ) *
          (((Fintype.card ι - 1 : ℕ) : ℝ) * unbiasedSampleVariance x) := by
    rw [hrel]
  have hmul :
      (Fintype.card ι : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x) =
        ((Fintype.card ι - 1 : ℕ) : ℝ) ^ 2 * unbiasedSampleVariance x := by
    linarith
  calc
    ((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x
        = ((Fintype.card ι : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * sampleVariance x)) /
            (Fintype.card ι : ℝ) := by field_simp [hcard_pos.ne']
    _ = (((Fintype.card ι - 1 : ℕ) : ℝ) ^ 2 * unbiasedSampleVariance x) /
          (Fintype.card ι : ℝ) := by
          rw [hmul]
    _ = (((Fintype.card ι - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card ι : ℝ)) *
          unbiasedSampleVariance x := by
          ring

/-- Squared deviation bound under Bessel-corrected variance:
$(x_{i_0} - \bar{x})^2 \le \frac{(|\iota| - 1)^2}{|\iota|}\,s(x)^2$. -/
theorem sq_centerVec_le_unbiasedSampleVariance_factor (x : ι → ℝ) (i₀ : ι) :
    centerVec x i₀ ^ 2 ≤
      (((Fintype.card ι - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card ι : ℝ)) *
        unbiasedSampleVariance x := by
  have : Nonempty ι := ⟨i₀⟩
  rw [← unbiasedSampleVariance_factor_eq x]
  exact sq_centerVec_le_card_sub_one_mul_sampleVariance x i₀

/-- Equality characterization in `sq_centerVec_le_unbiasedSampleVariance_factor`: equality holds
iff all remaining coordinates $j \ne i_0$ are pairwise equal. -/
theorem sq_centerVec_eq_unbiasedSampleVariance_factor_iff (x : ι → ℝ) (i₀ : ι) :
    centerVec x i₀ ^ 2 =
        (((Fintype.card ι - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card ι : ℝ)) *
          unbiasedSampleVariance x ↔
      ∀ j k : ι, j ≠ i₀ → k ≠ i₀ → x j = x k := by
  have : Nonempty ι := ⟨i₀⟩
  rw [← unbiasedSampleVariance_factor_eq x]
  exact sq_centerVec_eq_card_sub_one_mul_sampleVariance_iff x i₀

/-- **Samuelson's inequality (Bessel form, unnormalized)**:
$|x_{i_0} - \bar{x}| \le \frac{|\iota| - 1}{\sqrt{|\iota|}}\,s(x)$. -/
theorem abs_centerVec_le_card_sub_one_div_sqrt_mul_unbiasedSampleStdDev (x : ι → ℝ) (i₀ : ι) :
    |centerVec x i₀| ≤
      (((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ)) * unbiasedSampleStdDev x := by
  have hfac_nonneg : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hsq :
      centerVec x i₀ ^ 2 ≤
        ((((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ)) *
          unbiasedSampleStdDev x) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), unbiasedSampleStdDev_sq]
    exact sq_centerVec_le_unbiasedSampleVariance_factor x i₀
  exact abs_le_of_sq_le_sq hsq (mul_nonneg hfac_nonneg (unbiasedSampleStdDev_nonneg x))

/-- **Samuelson's inequality (Bessel z-score form)**: unconditionally for any `x : ι → ℝ` and
`i₀ : ι`, $|(x_{i_0} - \bar{x}) / s(x)| \le (|\iota| - 1) / \sqrt{|\iota|}$. -/
theorem abs_centerVec_div_unbiasedSampleStdDev_le (x : ι → ℝ) (i₀ : ι) :
    |centerVec x i₀ / unbiasedSampleStdDev x| ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ) := by
  rcases eq_or_lt_of_le (unbiasedSampleStdDev_nonneg x) with h0 | hpos
  · rw [← h0, div_zero, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact abs_centerVec_le_card_sub_one_div_sqrt_mul_unbiasedSampleStdDev x i₀

/-- Equality characterization for `abs_centerVec_div_unbiasedSampleStdDev_le`: whenever
`0 < unbiasedSampleVariance x`, $|(x_{i_0} - \bar{x}) / s(x)| = (|\iota| - 1) / \sqrt{|\iota|}$ iff
all remaining coordinates $j \ne i_0$ are pairwise equal. -/
theorem abs_centerVec_div_unbiasedSampleStdDev_eq_iff {x : ι → ℝ}
    (hx : 0 < unbiasedSampleVariance x) (i₀ : ι) :
    |centerVec x i₀ / unbiasedSampleStdDev x| =
        ((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ) ↔
      ∀ j k : ι, j ≠ i₀ → k ≠ i₀ → x j = x k := by
  have hs_pos : 0 < unbiasedSampleStdDev x :=
    (unbiasedSampleStdDev_pos_iff_unbiasedSampleVariance_pos x).mpr hx
  have hdiv :
      (|centerVec x i₀ / unbiasedSampleStdDev x| =
          ((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ)) ↔
        (|centerVec x i₀| =
          (((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ)) *
            unbiasedSampleStdDev x) := by
    rw [abs_div, abs_of_pos hs_pos, div_eq_iff hs_pos.ne']
  have hsq :
      (|centerVec x i₀| =
          (((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ)) *
            unbiasedSampleStdDev x) ↔
        (centerVec x i₀ ^ 2 =
          (((Fintype.card ι - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card ι : ℝ)) *
            unbiasedSampleVariance x) := by
    constructor
    · intro h
      have h2 : |centerVec x i₀| ^ 2 =
          ((((Fintype.card ι - 1 : ℕ) : ℝ) / √(Fintype.card ι : ℝ)) *
            unbiasedSampleStdDev x) ^ 2 := by
        rw [h]
      rwa [sq_abs, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        unbiasedSampleStdDev_sq] at h2
    · intro h
      rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_mul (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), ← unbiasedSampleStdDev_def]
  exact hdiv.trans (hsq.trans (sq_centerVec_eq_unbiasedSampleVariance_factor_iff x i₀))

end SamuelsonUnbiased

/-! ### Exact bimodal evaluation and population-vs-Bessel separation -/

section BimodalEvaluations

variable {ι : Type*} [Fintype ι]

private lemma card_univ_sdiff_eq [DecidableEq ι] (S : Finset ι) :
    ((Finset.univ : Finset ι) \ S).card = Fintype.card ι - S.card := by
  have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset ι) S
  simp only [Finset.card_univ, Finset.univ_inter] at h
  omega

private lemma sum_bimodal_indicator (S : Finset ι) {x : ι → ℝ} (a b : ℝ)
    (hS : ∀ i ∈ S, x i = a) (hSc : ∀ i ∉ S, x i = b) :
    ∑ i : ι, x i = (S.card : ℝ) * a + ((Fintype.card ι - S.card : ℕ) : ℝ) * b := by
  classical
  have hpart : ∑ i : ι, x i = (∑ i ∈ S, x i) + ∑ i ∈ Finset.univ \ S, x i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have h1 : ∑ i ∈ S, x i = (S.card : ℝ) * a := by
    rw [Finset.sum_congr rfl fun i hi ↦ hS i hi, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ Finset.univ \ S, x i = ((Fintype.card ι - S.card : ℕ) : ℝ) * b := by
    rw [Finset.sum_congr rfl fun i hi ↦ hSc i (Finset.mem_sdiff.mp hi).2, Finset.sum_const,
      card_univ_sdiff_eq S, nsmul_eq_mul]
  rw [hpart, h1, h2]

/-- Sample mean of a two-valued bimodal sample taking value $a$ on $S$ and $b$ on $S^c$. -/
theorem bimodal_sampleMean_eq (S : Finset ι) {x : ι → ℝ} (a b : ℝ)
    (hS : ∀ i ∈ S, x i = a) (hSc : ∀ i ∉ S, x i = b) :
    sampleMean x =
      ((S.card : ℝ) * a + ((Fintype.card ι - S.card : ℕ) : ℝ) * b) / (Fintype.card ι : ℝ) := by
  rw [sampleMean_apply, sum_bimodal_indicator S a b hS hSc]

/-- Centered value of a bimodal sample at $i \in S$:
$x_i - \bar{x} = \frac{|\iota| - |S|}{|\iota|} (a - b)$. -/
theorem bimodal_centerVec_mem_eq (S : Finset ι) {x : ι → ℝ} (a b : ℝ)
    (hS : ∀ i ∈ S, x i = a) (hSc : ∀ i ∉ S, x i = b) {i : ι} (hi : i ∈ S) :
    centerVec x i =
      (((Fintype.card ι - S.card : ℕ) : ℝ) * (a - b)) / (Fintype.card ι : ℝ) := by
  have : Nonempty ι := ⟨i⟩
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast : ((Fintype.card ι - S.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (S.card : ℝ) := by
    rw [Nat.cast_sub S.card_le_univ]
  rw [centerVec_apply, hS i hi, bimodal_sampleMean_eq S a b hS hSc, hcast]
  field_simp [hne]
  ring

/-- Centered value of a bimodal sample at $i \notin S$:
$x_i - \bar{x} = -\frac{|S|}{|\iota|} (a - b)$. -/
theorem bimodal_centerVec_not_mem_eq (S : Finset ι) {x : ι → ℝ} (a b : ℝ)
    (hS : ∀ i ∈ S, x i = a) (hSc : ∀ i ∉ S, x i = b) {i : ι} (hi : i ∉ S) :
    centerVec x i = -((S.card : ℝ) * (a - b)) / (Fintype.card ι : ℝ) := by
  have : Nonempty ι := ⟨i⟩
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast : ((Fintype.card ι - S.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (S.card : ℝ) := by
    rw [Nat.cast_sub S.card_le_univ]
  rw [centerVec_apply, hSc i hi, bimodal_sampleMean_eq S a b hS hSc, hcast]
  field_simp [hne]
  ring

/-- Population variance of a bimodal sample taking value $a$ on $S$ and $b$ on $S^c$:
$\mathrm{Var}(x) = \frac{|S|(|\iota| - |S|)}{|\iota|^2} (a - b)^2$. -/
theorem bimodal_sampleVariance_eq (S : Finset ι) {x : ι → ℝ} (a b : ℝ)
    (hS : ∀ i ∈ S, x i = a) (hSc : ∀ i ∉ S, x i = b) :
    sampleVariance x =
      ((S.card : ℝ) * ((Fintype.card ι - S.card : ℕ) : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
        (a - b) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sampleVariance_of_isEmpty]
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcast : ((Fintype.card ι - S.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (S.card : ℝ) := by
      rw [Nat.cast_sub S.card_le_univ]
    have hpart :
        ∑ i : ι, centerVec x i ^ 2 =
          (∑ i ∈ S, centerVec x i ^ 2) + ∑ i ∈ Finset.univ \ S, centerVec x i ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have h1 :
        ∑ i ∈ S, centerVec x i ^ 2 =
          (S.card : ℝ) *
            ((((Fintype.card ι - S.card : ℕ) : ℝ) * (a - b)) / (Fintype.card ι : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [bimodal_centerVec_mem_eq S a b hS hSc hi],
        Finset.sum_const, nsmul_eq_mul]
    have h2 :
        ∑ i ∈ Finset.univ \ S, centerVec x i ^ 2 =
          ((Fintype.card ι - S.card : ℕ) : ℝ) *
            (-((S.card : ℝ) * (a - b)) / (Fintype.card ι : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by
            rw [bimodal_centerVec_not_mem_eq S a b hS hSc (Finset.mem_sdiff.mp hi).2],
        Finset.sum_const, card_univ_sdiff_eq S, nsmul_eq_mul]
    rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, hpart, h1, h2, hcast]
    field_simp [hne]
    ring

/-- Population standard deviation of a bimodal sample taking value $a$ on $S$ and $b$ on $S^c$:
$\sigma(x) = \frac{\sqrt{|S|(|\iota| - |S|)}}{|\iota|} |a - b|$. -/
theorem bimodal_sampleStdDev_eq (S : Finset ι) {x : ι → ℝ} (a b : ℝ)
    (hS : ∀ i ∈ S, x i = a) (hSc : ∀ i ∉ S, x i = b) :
    sampleStdDev x =
      (√((S.card : ℝ) * ((Fintype.card ι - S.card : ℕ) : ℝ)) / (Fintype.card ι : ℝ)) *
        |a - b| := by
  rw [sampleStdDev_def, bimodal_sampleVariance_eq S a b hS hSc,
    Real.sqrt_mul (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)),
    Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]

/-- Exact population z-score $\sqrt{(|\iota| - |S|) / |S|}$ at every high-scoring index $i \in S$
of a bimodal sample when $1 \le |S| < |\iota|$ and $b < a$. -/
theorem bimodal_centerVec_div_sampleStdDev_eq (S : Finset ι) {x : ι → ℝ} {a b : ℝ}
    (hS : ∀ i ∈ S, x i = a) (hSc : ∀ i ∉ S, x i = b)
    (hq_pos : 0 < S.card) (hq_lt : S.card < Fintype.card ι) (hab : b < a)
    {i : ι} (hi : i ∈ S) :
    centerVec x i / sampleStdDev x =
      √(((Fintype.card ι - S.card : ℕ) : ℝ) / (S.card : ℝ)) := by
  have hq_real : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hq_pos
  have hnq_real : (0 : ℝ) < ((Fintype.card ι - S.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hq_lt)
  have hcard_real : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_pos : 0 < a - b := sub_pos.mpr hab
  rw [bimodal_centerVec_mem_eq S a b hS hSc hi, bimodal_sampleStdDev_eq S a b hS hSc,
    abs_of_pos hab_pos, Real.sqrt_mul hq_real.le, Real.sqrt_div hnq_real.le]
  have hsqq : √(S.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_real).ne'
  have hsqnq : √((Fintype.card ι - S.card : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnq_real).ne'
  calc
    (((Fintype.card ι - S.card : ℕ) : ℝ) * (a - b)) / (Fintype.card ι : ℝ) /
        (√(S.card : ℝ) * √((Fintype.card ι - S.card : ℕ) : ℝ) / (Fintype.card ι : ℝ) * (a - b))
        = (√((Fintype.card ι - S.card : ℕ) : ℝ) ^ 2 * (a - b)) / (Fintype.card ι : ℝ) /
            (√(S.card : ℝ) * √((Fintype.card ι - S.card : ℕ) : ℝ) / (Fintype.card ι : ℝ) *
              (a - b)) := by rw [Real.sq_sqrt hnq_real.le]
    _ = √((Fintype.card ι - S.card : ℕ) : ℝ) / √(S.card : ℝ) := by
          field_simp [hcard_real.ne', hab_pos.ne', hsqq, hsqnq]

/-- Strict separation between the Bessel Samuelson bound $(n - 1)/\sqrt{n}$ and the sharp
population Samuelson bound $\sqrt{n - 1}$ for every sample size $n \ge 2$. -/
theorem card_sub_one_div_sqrt_lt_sqrt_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) / √(n : ℝ) < √((n - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrtn1_pos : 0 < √((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
  have hsq : (((n - 1 : ℕ) : ℝ) / √(n : ℝ)) ^ 2 < (√((n - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le, div_lt_iff₀ hn_pos]
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
    have hmul : ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) * (n : ℝ) :=
      mul_lt_mul_of_pos_left hlt hn1_pos
    nlinarith [mul_comm ((n - 1 : ℕ) : ℝ) (n : ℝ)]
  nlinarith [div_nonneg hn1_pos.le hsqrtn_pos.le, hsqrtn1_pos]

end BimodalEvaluations

section Witnesses

/-- Concrete `Fin 2 → ℝ` witness `![100, 10]` attaining the exact population Samuelson extreme
$\sqrt{2 - 1} = 1$, strictly exceeding the Bessel bound $(2 - 1)/\sqrt{2} = 1/\sqrt{2}$. -/
theorem samuelson_fin_two_bimodal_witness :
    let x : Fin 2 → ℝ := ![100, 10]
    0 < sampleVariance x ∧
      centerVec x 0 / sampleStdDev x = 1 ∧
      ((2 - 1 : ℕ) : ℝ) / √(2 : ℝ) < centerVec x 0 / sampleStdDev x ∧
      |centerVec x 0 / unbiasedSampleStdDev x| = ((2 - 1 : ℕ) : ℝ) / √(2 : ℝ) := by
  intro x
  have hm : sampleMean x = 55 := by
    rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [x]
  have hv : sampleVariance x = 2025 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hm, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [x]
  have hsd : sampleStdDev x = 45 := by
    rw [sampleStdDev_def, hv, show (2025 : ℝ) = 45 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbv : unbiasedSampleVariance x = 4050 := by
    rw [unbiasedSampleVariance_def, Fin.sum_univ_two, Fintype.card_fin, hm]
    norm_num [x]
  have hbs : unbiasedSampleStdDev x = 45 * √2 := by
    rw [unbiasedSampleStdDev_def, hbv, show (4050 : ℝ) = 45 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hc0 : centerVec x 0 = 45 := by rw [centerVec_apply, hm]; norm_num [x]
  refine ⟨by rw [hv]; norm_num, by rw [hc0, hsd]; norm_num, ?_, ?_⟩
  · have hlt := card_sub_one_div_sqrt_lt_sqrt_sub_one (n := 2) (by decide)
    rw [hc0, hsd]
    simpa using hlt
  · rw [hc0, hbs]
    have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : (45 : ℝ) / (45 * √2) = 1 / √2 := by
      field_simp [hsqrt2.ne']
    rw [hdiv, abs_of_pos (div_pos zero_lt_one hsqrt2)]
    norm_num

/-- For every sample size $n \ge 2$, the bimodal single-spike vector $q = 1$ realizes the
population z-score $\sqrt{n - 1}$, strictly violating $(n - 1) / \sqrt{n}$. -/
theorem exists_population_zscore_gt_bessel_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, 0 < sampleVariance x ∧
      centerVec x ⟨0, by omega⟩ / sampleStdDev x = √((n - 1 : ℕ) : ℝ) ∧
      ((n - 1 : ℕ) : ℝ) / √(n : ℝ) < centerVec x ⟨0, by omega⟩ / sampleStdDev x := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  let x : Fin n → ℝ := fun i ↦ if i = i₀ then 100 else 10
  have hS : ∀ i ∈ ({i₀} : Finset (Fin n)), x i = 100 := fun i hi ↦ by
    rw [Finset.mem_singleton] at hi
    simp [x, hi]
  have hSc : ∀ i ∉ ({i₀} : Finset (Fin n)), x i = 10 := fun i hi ↦ by
    rw [Finset.mem_singleton] at hi
    simp [x, hi]
  have hvar : 0 < sampleVariance x := by
    rw [sampleVariance_pos_iff]
    refine ⟨i₀, j₀, ?_⟩
    simp [x, i₀, j₀]
  have hz := bimodal_centerVec_div_sampleStdDev_eq ({i₀} : Finset (Fin n)) hS hSc
    (Finset.card_singleton i₀ ▸ Nat.zero_lt_one)
    (by simp only [Finset.card_singleton, Fintype.card_fin]; exact hn)
    (by norm_num : (10 : ℝ) < 100) (Finset.mem_singleton.mpr rfl)
  simp only [Finset.card_singleton, Fintype.card_fin, Nat.cast_one, div_one] at hz
  exact ⟨x, hvar, hz, hz ▸ card_sub_one_div_sqrt_lt_sqrt_sub_one hn⟩

/-- Strict interior witness on `Fin 3 → ℝ`: `![0, 1, 2]` has non-constant remaining coordinates
so both population (`|z| < √2`) and Bessel (`|z| < 2 / √3`) Samuelson bounds are strict. -/
theorem samuelson_strict_fin_three_witness :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    0 < sampleVariance x ∧
      |centerVec x 0 / sampleStdDev x| < √((3 - 1 : ℕ) : ℝ) ∧
      |centerVec x 0 / unbiasedSampleStdDev x| < ((3 - 1 : ℕ) : ℝ) / √(3 : ℝ) := by
  intro x
  have hvar : 0 < sampleVariance x := (sampleVariance_pos_iff x).mpr ⟨0, 1, by norm_num [x]⟩
  have hbvar : 0 < unbiasedSampleVariance x :=
    (unbiasedSampleVariance_pos_iff x).mpr ⟨0, 1, by norm_num [x]⟩
  have hnot : ¬ (∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → x j = x k) := fun h ↦ by
    have h12 := h 1 2 (by decide) (by decide)
    norm_num [x] at h12
  refine ⟨hvar, ?_, ?_⟩
  · exact lt_of_le_of_ne (abs_centerVec_div_sampleStdDev_le x 0) fun heq ↦
      hnot ((abs_centerVec_div_sampleStdDev_eq_iff hvar 0).mp heq)
  · exact lt_of_le_of_ne (abs_centerVec_div_unbiasedSampleStdDev_le x 0) fun heq ↦
      hnot ((abs_centerVec_div_unbiasedSampleStdDev_eq_iff hbvar 0).mp heq)

/-- Sharpness witness for the `0 < sampleVariance x` guard in equality characterizations: on a
constant sample `Fin 2 → ℝ`, remaining coordinates coincide yet `|z| = 0 < 1`. -/
theorem samuelson_const_guard_witness :
    let x : Fin 2 → ℝ := fun _ ↦ 7
    (∀ j k : Fin 2, j ≠ 0 → k ≠ 0 → x j = x k) ∧
      |centerVec x 0 / sampleStdDev x| = 0 ∧
      |centerVec x 0 / unbiasedSampleStdDev x| = 0 := by
  intro x
  exact ⟨fun _ _ _ _ ↦ rfl,
    by rw [centerVec_const, Pi.zero_apply, zero_div, abs_zero],
    by rw [centerVec_const, Pi.zero_apply, zero_div, abs_zero]⟩

end Witnesses

end ProbabilityTheory
