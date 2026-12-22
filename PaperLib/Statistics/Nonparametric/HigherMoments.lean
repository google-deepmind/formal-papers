module

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

/-!
# Empirical Higher Central Moments, Spatial Pair Correlation, and Probability Boxes

Population-normalized finite-sample higher central moments, sample covariance and correlation,
pooled spatial pair correlation over finite index-pair sets, and probability boxes (p-boxes) with
stochastic-dominance empirical CDF envelopes on top of `ProbabilityTheory.sampleMean`,
`ProbabilityTheory.centerVec`, `ProbabilityTheory.centeredL2Norm`, and
`ProbabilityTheory.empiricalCdfOfFintype`.

Totalized real division (`x / 0 = 0`) handles empty index types and constant vectors cleanly; all
skewness, kurtosis, and self-correlation inequalities and equalities carry explicit
positive-variance guards (`0 < sampleVariance x`).

## Main declarations

- `sampleCentralMoment`, `sampleVariance`, `sampleStdDev`, `sampleSkewness`,
  `sampleExcessKurtosis`: population-normalized finite-sample higher moments.
- `sampleExcessKurtosis_sub_sq_add_two_eq`, `sq_sampleSkewness_sub_two_le_sampleExcessKurtosis`,
  `neg_two_le_sampleExcessKurtosis`, `sampleExcessKurtosis_eq_sq_sub_two_iff`: quadratic residual
  identity, Pearson–Klaassen–Mokveld–van Es inequality, `-2 ≤ γ₂`, equality characterization.
- `sampleCovariance`, `empiricalCorrelation`, `abs_sampleCovariance_le`,
  `abs_empiricalCorrelation_le_one`: covariance, Pearson correlation, Cauchy–Schwarz, `|ρ| ≤ 1`.
- `diagPairs`, `exactLagPairs`, `distanceBinPairs`, `empiricalPairCorrelation`: spatial site-pair
  sets and pooled pair correlation (swap symmetry, zero-lag unit normalization, `|ρ| ≤ 1`).
- `ProbBox`, `IsProbBox`, `pBoxLower`, `pBoxUpper`, `probBoxOfFamily`,
  `empiricalIntervalProbBox`, `empiricalCdfOfFintype_anti_of_pointwise_le`: p-boxes, inf/sup
  envelopes, reindexing nesting, first-order stochastic dominance, and interval-sample bridges.
-/

@[expose] public section

namespace ProbabilityTheory

private lemma neg_eq_neg_one_mul {α : Type*} (x : α → ℝ) : (-x) = fun i ↦ (-1 : ℝ) * x i :=
  funext fun i ↦ by simp

/-! ### Population-Normalized Finite-Sample Higher Moments -/

section HigherMomentDefs

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Population-normalized $k$-th central moment $|\iota|^{-1} \sum_i (x_i - \bar{x})^k$. -/
noncomputable def sampleCentralMoment (k : ℕ) (x : ι → ℝ) : ℝ :=
  (∑ i : ι, (x i - sampleMean x) ^ k) / (Fintype.card ι : ℝ)

lemma sampleCentralMoment_def (k : ℕ) (x : ι → ℝ) :
    sampleCentralMoment k x = (∑ i : ι, (x i - sampleMean x) ^ k) / (Fintype.card ι : ℝ) := rfl

lemma sampleCentralMoment_eq_sum_centerVec (k : ℕ) (x : ι → ℝ) :
    sampleCentralMoment k x = (∑ i : ι, centerVec x i ^ k) / (Fintype.card ι : ℝ) := rfl

@[simp, grind =] lemma sampleCentralMoment_of_isEmpty [IsEmpty ι] (k : ℕ) (x : ι → ℝ) :
    sampleCentralMoment k x = 0 := by simp [sampleCentralMoment_def]

@[simp, grind =] lemma sampleCentralMoment_comp_equiv (e : ι' ≃ ι) (k : ℕ) (x : ι → ℝ) :
    sampleCentralMoment k (x ∘ e) = sampleCentralMoment k x := by
  simp only [sampleCentralMoment_eq_sum_centerVec, centerVec_comp_equiv, Function.comp_apply,
    Fintype.card_congr e]; rw [e.sum_comp fun i ↦ centerVec x i ^ k]

@[simp, grind =] lemma sampleCentralMoment_zero [Nonempty ι] (x : ι → ℝ) :
    sampleCentralMoment 0 x = 1 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [sampleCentralMoment_def, h]

@[simp, grind =] lemma sampleCentralMoment_one (x : ι → ℝ) : sampleCentralMoment 1 x = 0 := by
  rw [sampleCentralMoment_eq_sum_centerVec]; simp only [pow_one, sum_centerVec, zero_div]

lemma sampleCentralMoment_const {k : ℕ} (hk : k ≠ 0) (c : ℝ) :
    sampleCentralMoment k (fun _ : ι ↦ c) = 0 := by
  rw [sampleCentralMoment_eq_sum_centerVec, centerVec_const]; simp [zero_pow hk]

@[simp] lemma sampleCentralMoment_add_const (k : ℕ) (x : ι → ℝ) (c : ℝ) :
    sampleCentralMoment k (fun i ↦ x i + c) = sampleCentralMoment k x := by
  simp only [sampleCentralMoment_eq_sum_centerVec, centerVec_add_const]

/-- Scaling equivariance: multiplying $x$ by $c$ scales the $k$-th central moment by $c^k$. -/
theorem sampleCentralMoment_const_mul (k : ℕ) (c : ℝ) (x : ι → ℝ) :
    sampleCentralMoment k (fun i ↦ c * x i) = c ^ k * sampleCentralMoment k x := by
  simp only [sampleCentralMoment_eq_sum_centerVec, centerVec_const_mul, mul_pow, ← Finset.mul_sum,
    mul_div_assoc]

lemma sampleCentralMoment_neg (k : ℕ) (x : ι → ℝ) :
    sampleCentralMoment k (-x) = (-1) ^ k * sampleCentralMoment k x := by
  rw [neg_eq_neg_one_mul x, sampleCentralMoment_const_mul]

/-- Every even-order central moment is nonnegative. -/
theorem sampleCentralMoment_even_nonneg {k : ℕ} (hk : Even k) (x : ι → ℝ) :
    0 ≤ sampleCentralMoment k x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ hk.pow_nonneg _) (Nat.cast_nonneg _)

/-- Population-normalized finite-sample variance $m_2(x)$. -/
noncomputable def sampleVariance (x : ι → ℝ) : ℝ := sampleCentralMoment 2 x

lemma sampleVariance_def (x : ι → ℝ) : sampleVariance x = sampleCentralMoment 2 x := rfl

lemma sampleVariance_eq_centeredL2Norm_sq_div (x : ι → ℝ) :
    sampleVariance x = centeredL2Norm x ^ 2 / (Fintype.card ι : ℝ) := by
  rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, sum_sq_centerVec]

theorem sampleVariance_nonneg (x : ι → ℝ) : 0 ≤ sampleVariance x :=
  sampleCentralMoment_even_nonneg even_two x

@[simp, grind =] lemma sampleVariance_of_isEmpty [IsEmpty ι] (x : ι → ℝ) :
    sampleVariance x = 0 := sampleCentralMoment_of_isEmpty 2 x

@[simp] lemma sampleVariance_const (c : ℝ) : sampleVariance (fun _ : ι ↦ c) = 0 :=
  sampleCentralMoment_const two_ne_zero c

@[simp, grind =] lemma sampleVariance_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleVariance (x ∘ e) = sampleVariance x := sampleCentralMoment_comp_equiv e 2 x

@[simp] lemma sampleVariance_add_const (x : ι → ℝ) (c : ℝ) :
    sampleVariance (fun i ↦ x i + c) = sampleVariance x := sampleCentralMoment_add_const 2 x c

lemma sampleVariance_const_mul (c : ℝ) (x : ι → ℝ) :
    sampleVariance (fun i ↦ c * x i) = c ^ 2 * sampleVariance x :=
  sampleCentralMoment_const_mul 2 c x

@[simp, grind =] lemma sampleVariance_neg (x : ι → ℝ) : sampleVariance (-x) = sampleVariance x := by
  rw [sampleVariance_def, sampleCentralMoment_neg]; simp [sampleVariance_def]

/-- `sampleVariance x = 0` holds iff all coordinates of $x$ are pairwise equal. -/
theorem sampleVariance_eq_zero_iff (x : ι → ℝ) : sampleVariance x = 0 ↔ ∀ i j, x i = x j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sampleVariance_of_isEmpty]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sampleVariance_eq_centeredL2Norm_sq_div, div_eq_zero_iff]
    simp only [hcard, or_false, sq_eq_zero_iff, centeredL2Norm_eq_zero_iff_const]

/-- `0 < sampleVariance x` holds iff $x$ takes at least two distinct values. -/
theorem sampleVariance_pos_iff (x : ι → ℝ) : 0 < sampleVariance x ↔ ∃ i j, x i ≠ x j := by
  have hne : sampleVariance x ≠ 0 ↔ ∃ i j, x i ≠ x j := by
    have h := not_congr (sampleVariance_eq_zero_iff x); push Not at h; exact h
  rw [← hne]; exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (sampleVariance_nonneg x) h.symm⟩

lemma nonempty_of_sampleVariance_pos {x : ι → ℝ} (hx : 0 < sampleVariance x) : Nonempty ι :=
  let ⟨i, _, _⟩ := (sampleVariance_pos_iff x).mp hx; ⟨i⟩

/-- Population-normalized finite-sample standard deviation $\sigma(x) = \sqrt{m_2(x)}$. -/
noncomputable def sampleStdDev (x : ι → ℝ) : ℝ := √(sampleVariance x)

lemma sampleStdDev_def (x : ι → ℝ) : sampleStdDev x = √(sampleVariance x) := rfl

lemma sampleStdDev_nonneg (x : ι → ℝ) : 0 ≤ sampleStdDev x := Real.sqrt_nonneg _

@[simp, grind =] lemma sampleStdDev_sq (x : ι → ℝ) : sampleStdDev x ^ 2 = sampleVariance x :=
  Real.sq_sqrt (sampleVariance_nonneg x)

@[simp, grind =] lemma sampleStdDev_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : sampleStdDev x = 0 := by
  rw [sampleStdDev_def, sampleVariance_of_isEmpty, Real.sqrt_zero]

@[simp] lemma sampleStdDev_const (c : ℝ) : sampleStdDev (fun _ : ι ↦ c) = 0 := by
  rw [sampleStdDev_def, sampleVariance_const, Real.sqrt_zero]

@[simp, grind =] lemma sampleStdDev_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleStdDev (x ∘ e) = sampleStdDev x := by
  rw [sampleStdDev_def, sampleVariance_comp_equiv, sampleStdDev_def]

@[simp] lemma sampleStdDev_add_const (x : ι → ℝ) (c : ℝ) :
    sampleStdDev (fun i ↦ x i + c) = sampleStdDev x := by
  rw [sampleStdDev_def, sampleVariance_add_const, sampleStdDev_def]

/-- Positive homogeneity: scaling $x$ by $c$ scales `sampleStdDev` by $|c|$. -/
theorem sampleStdDev_const_mul (c : ℝ) (x : ι → ℝ) :
    sampleStdDev (fun i ↦ c * x i) = |c| * sampleStdDev x := by
  rw [sampleStdDev_def, sampleVariance_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, sampleStdDev_def]

@[simp, grind =] lemma sampleStdDev_neg (x : ι → ℝ) : sampleStdDev (-x) = sampleStdDev x := by
  rw [sampleStdDev_def, sampleVariance_neg, sampleStdDev_def]

/-- `sampleStdDev x = 0` holds iff all coordinates of $x$ are pairwise equal. -/
theorem sampleStdDev_eq_zero_iff (x : ι → ℝ) : sampleStdDev x = 0 ↔ ∀ i j, x i = x j := by
  rw [sampleStdDev_def, Real.sqrt_eq_zero (sampleVariance_nonneg x), sampleVariance_eq_zero_iff]

/-- `0 < sampleStdDev x` holds iff $x$ takes at least two distinct values. -/
theorem sampleStdDev_pos_iff (x : ι → ℝ) : 0 < sampleStdDev x ↔ ∃ i j, x i ≠ x j := by
  rw [sampleStdDev_def, Real.sqrt_pos, sampleVariance_pos_iff]

lemma sampleStdDev_pos_iff_sampleVariance_pos (x : ι → ℝ) :
    0 < sampleStdDev x ↔ 0 < sampleVariance x := by rw [sampleStdDev_def, Real.sqrt_pos]

/-- Population-normalized finite-sample skewness $\gamma_1(x) = m_3(x) / \sigma(x)^3$. -/
noncomputable def sampleSkewness (x : ι → ℝ) : ℝ := sampleCentralMoment 3 x / sampleStdDev x ^ 3

lemma sampleSkewness_def (x : ι → ℝ) :
    sampleSkewness x = sampleCentralMoment 3 x / sampleStdDev x ^ 3 := rfl

@[simp, grind =] lemma sampleSkewness_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleSkewness (x ∘ e) = sampleSkewness x := by
  rw [sampleSkewness_def, sampleCentralMoment_comp_equiv, sampleStdDev_comp_equiv,
    sampleSkewness_def]

@[simp] lemma sampleSkewness_add_const (x : ι → ℝ) (c : ℝ) :
    sampleSkewness (fun i ↦ x i + c) = sampleSkewness x := by
  rw [sampleSkewness_def, sampleCentralMoment_add_const, sampleStdDev_add_const, sampleSkewness_def]

/-- Positive scaling invariance of `sampleSkewness`. -/
theorem sampleSkewness_const_mul_pos {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    sampleSkewness (fun i ↦ c * x i) = sampleSkewness x := by
  rw [sampleSkewness_def, sampleCentralMoment_const_mul, sampleStdDev_const_mul, abs_of_pos hc,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 3 hc.ne'), sampleSkewness_def]

/-- Negative scaling reverses the sign of `sampleSkewness`. -/
theorem sampleSkewness_const_mul_neg {c : ℝ} (hc : c < 0) (x : ι → ℝ) :
    sampleSkewness (fun i ↦ c * x i) = -sampleSkewness x := by
  rw [sampleSkewness_def, sampleCentralMoment_const_mul, sampleStdDev_const_mul, abs_of_neg hc,
    mul_pow, sampleSkewness_def, show c ^ 3 = -((-c) ^ 3) by ring, neg_mul, neg_div,
    mul_div_mul_left _ _ (pow_ne_zero 3 (neg_pos.mpr hc).ne')]

@[simp, grind =] lemma sampleSkewness_neg (x : ι → ℝ) :
    sampleSkewness (-x) = -sampleSkewness x := by
  rw [neg_eq_neg_one_mul x, sampleSkewness_const_mul_neg (by norm_num)]

/-- Population-normalized finite-sample excess kurtosis $\gamma_2(x) = m_4(x) / m_2(x)^2 - 3$. -/
noncomputable def sampleExcessKurtosis (x : ι → ℝ) : ℝ :=
  sampleCentralMoment 4 x / sampleVariance x ^ 2 - 3

lemma sampleExcessKurtosis_def (x : ι → ℝ) :
    sampleExcessKurtosis x = sampleCentralMoment 4 x / sampleVariance x ^ 2 - 3 := rfl

lemma sampleExcessKurtosis_of_variance_eq_zero {x : ι → ℝ} (hx : sampleVariance x = 0) :
    sampleExcessKurtosis x = -3 := by rw [sampleExcessKurtosis_def, hx]; norm_num

@[simp, grind =] lemma sampleExcessKurtosis_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleExcessKurtosis (x ∘ e) = sampleExcessKurtosis x := by
  rw [sampleExcessKurtosis_def, sampleCentralMoment_comp_equiv, sampleVariance_comp_equiv,
    sampleExcessKurtosis_def]

@[simp] lemma sampleExcessKurtosis_add_const (x : ι → ℝ) (c : ℝ) :
    sampleExcessKurtosis (fun i ↦ x i + c) = sampleExcessKurtosis x := by
  rw [sampleExcessKurtosis_def, sampleCentralMoment_add_const, sampleVariance_add_const,
    sampleExcessKurtosis_def]

/-- Nonzero scaling invariance of `sampleExcessKurtosis`. -/
theorem sampleExcessKurtosis_const_mul {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    sampleExcessKurtosis (fun i ↦ c * x i) = sampleExcessKurtosis x := by
  rw [sampleExcessKurtosis_def, sampleCentralMoment_const_mul, sampleVariance_const_mul,
    mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, mul_div_mul_left _ _ (pow_ne_zero 4 hc),
    sampleExcessKurtosis_def]

@[simp, grind =] lemma sampleExcessKurtosis_neg (x : ι → ℝ) :
    sampleExcessKurtosis (-x) = sampleExcessKurtosis x := by
  rw [neg_eq_neg_one_mul x, sampleExcessKurtosis_const_mul (by norm_num)]

end HigherMomentDefs

section PearsonKurtosisInequality

variable {ι : Type*} [Fintype ι]

/-- Exact quadratic residual identity: for any sample $x$ with `0 < sampleVariance x`, letting
$z_i = (x_i - \bar{x}) / \sigma(x)$,
$\gamma_2(x) - \gamma_1(x)^2 + 2 = |\iota|^{-1} \sum_i (z_i^2 - \gamma_1(x) z_i - 1)^2$. -/
theorem sampleExcessKurtosis_sub_sq_add_two_eq {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    sampleExcessKurtosis x - sampleSkewness x ^ 2 + 2 =
      (∑ i : ι, ((centerVec x i / sampleStdDev x) ^ 2 -
        sampleSkewness x * (centerVec x i / sampleStdDev x) - 1) ^ 2) /
        (Fintype.card ι : ℝ) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set σ : ℝ := sampleStdDev x; set γ₁ : ℝ := sampleSkewness x; set n : ℝ := (Fintype.card ι : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hσ2 : σ ^ 2 = sampleVariance x := sampleStdDev_sq x
  have hsum1 : (∑ i : ι, centerVec x i / σ) / n = 0 := by
    rw [← Finset.sum_div, sum_centerVec, zero_div, zero_div]
  have hsum2 : (∑ i : ι, (centerVec x i / σ) ^ 2) / n = 1 := by
    simp_rw [div_pow, ← Finset.sum_div, div_div, mul_comm (σ ^ 2) n, ← div_div]
    change sampleVariance x / σ ^ 2 = 1; rw [hσ2, div_self hx.ne']
  have hsum3 : (∑ i : ι, (centerVec x i / σ) ^ 3) / n = γ₁ := by
    simp_rw [div_pow, ← Finset.sum_div, div_div, mul_comm (σ ^ 3) n, ← div_div]; rfl
  have hsum4 : (∑ i : ι, (centerVec x i / σ) ^ 4) / n = sampleExcessKurtosis x + 3 := by
    simp_rw [div_pow, ← Finset.sum_div, div_div, mul_comm (σ ^ 4) n, ← div_div]
    rw [sampleExcessKurtosis_def, show σ ^ 4 = sampleVariance x ^ 2 by rw [← hσ2]; ring,
      sampleCentralMoment_eq_sum_centerVec]; ring
  have hexp : ∀ i : ι,
      ((centerVec x i / σ) ^ 2 - γ₁ * (centerVec x i / σ) - 1) ^ 2 =
        (centerVec x i / σ) ^ 4 + (-2 * γ₁) * (centerVec x i / σ) ^ 3 +
          (γ₁ ^ 2 - 2) * (centerVec x i / σ) ^ 2 + (2 * γ₁) * (centerVec x i / σ) + 1 :=
    fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, add_div, mul_div_assoc]
  rw [hsum1, hsum2, hsum3, hsum4, div_self hn_ne]; ring

/-- **Pearson–Klaassen–Mokveld–van Es inequality**: whenever `0 < sampleVariance x`,
$\gamma_1(x)^2 - 2 \le \gamma_2(x)$. -/
theorem sq_sampleSkewness_sub_two_le_sampleExcessKurtosis {x : ι → ℝ}
    (hx : 0 < sampleVariance x) : sampleSkewness x ^ 2 - 2 ≤ sampleExcessKurtosis x := by
  have h : 0 ≤ sampleExcessKurtosis x - sampleSkewness x ^ 2 + 2 := by
    rw [sampleExcessKurtosis_sub_sq_add_two_eq hx]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- Universal lower bound on excess kurtosis: $-2 \le \gamma_2(x)$ when `0 < sampleVariance x`. -/
theorem neg_two_le_sampleExcessKurtosis {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    -2 ≤ sampleExcessKurtosis x := by
  linarith [sq_sampleSkewness_sub_two_le_sampleExcessKurtosis hx, sq_nonneg (sampleSkewness x)]

/-- Equality characterization in the Pearson–Klaassen–Mokveld–van Es inequality: when
`0 < sampleVariance x`, $\gamma_2(x) = \gamma_1(x)^2 - 2$ holds iff every standardized coordinate
$z_i = (x_i - \bar{x}) / \sigma(x)$ satisfies $z_i^2 - \gamma_1(x) z_i - 1 = 0$. -/
theorem sampleExcessKurtosis_eq_sq_sub_two_iff {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    sampleExcessKurtosis x = sampleSkewness x ^ 2 - 2 ↔
      ∀ i : ι, (centerVec x i / sampleStdDev x) ^ 2 -
        sampleSkewness x * (centerVec x i / sampleStdDev x) - 1 = 0 := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (sampleExcessKurtosis x = sampleSkewness x ^ 2 - 2 ↔
      sampleExcessKurtosis x - sampleSkewness x ^ 2 + 2 = 0) from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    sampleExcessKurtosis_sub_sq_add_two_eq hx, div_eq_zero_iff]
  simp only [hn_ne, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

end PearsonKurtosisInequality

section HigherMomentWitnesses

private lemma sq_sampleSkewness_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleSkewness x ^ 2 = sampleCentralMoment 3 x ^ 2 / sampleVariance x ^ 3 := by
  rw [sampleSkewness_def, div_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sampleStdDev_sq]

private lemma fin_three_moments (a b c m : ℝ) (hm : (a + b + c) / 3 = m) :
    sampleVariance (![a, b, c] : Fin 3 → ℝ) = ((a - m) ^ 2 + (b - m) ^ 2 + (c - m) ^ 2) / 3 ∧
      sampleCentralMoment 3 (![a, b, c] : Fin 3 → ℝ) =
        ((a - m) ^ 3 + (b - m) ^ 3 + (c - m) ^ 3) / 3 ∧
      sampleCentralMoment 4 (![a, b, c] : Fin 3 → ℝ) =
        ((a - m) ^ 4 + (b - m) ^ 4 + (c - m) ^ 4) / 3 := by
  have hmean : sampleMean (![a, b, c] : Fin 3 → ℝ) = m := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]; norm_num [hm]
  refine ⟨?_, ?_, ?_⟩
  · rw [sampleVariance_def, sampleCentralMoment_def, hmean, Fin.sum_univ_three, Fintype.card_fin]
    norm_num
  · rw [sampleCentralMoment_def, hmean, Fin.sum_univ_three, Fintype.card_fin]; norm_num
  · rw [sampleCentralMoment_def, hmean, Fin.sum_univ_three, Fintype.card_fin]; norm_num

/-- Sharp symmetric attainment on `Fin 2`: `![0, 1]` has `Var = 1/4`, `γ₁ = 0`, `γ₂ = -2`. -/
theorem sampleMoments_fin_two_zero_one :
    sampleVariance (![0, 1] : Fin 2 → ℝ) = 1 / 4 ∧
      sampleSkewness (![0, 1] : Fin 2 → ℝ) = 0 ∧
      sampleExcessKurtosis (![0, 1] : Fin 2 → ℝ) = -2 := by
  have hmean : sampleMean (![0, 1] : Fin 2 → ℝ) = 1 / 2 := by
    rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num
  have hm2 : sampleVariance (![0, 1] : Fin 2 → ℝ) = 1 / 4 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hmean, Fin.sum_univ_two, Fintype.card_fin]
    norm_num
  have hm3 : sampleCentralMoment 3 (![0, 1] : Fin 2 → ℝ) = 0 := by
    rw [sampleCentralMoment_def, hmean, Fin.sum_univ_two, Fintype.card_fin]; norm_num
  have hm4 : sampleCentralMoment 4 (![0, 1] : Fin 2 → ℝ) = 1 / 16 := by
    rw [sampleCentralMoment_def, hmean, Fin.sum_univ_two, Fintype.card_fin]; norm_num
  exact ⟨hm2, by rw [sampleSkewness_def, hm3, zero_div],
    by rw [sampleExcessKurtosis_def, hm4, hm2]; norm_num⟩

/-- Sharp skewed attainment on `Fin 3`: `![0, 0, 1]` has `γ₁ > 0` (`γ₁² = 1/2`) and attains
exact equality `γ₂ = γ₁² - 2 = -3/2`. -/
theorem exists_skewed_kurtosis_eq :
    ∃ x : Fin 3 → ℝ, 0 < sampleVariance x ∧ 0 < sampleSkewness x ∧
      sampleExcessKurtosis x = sampleSkewness x ^ 2 - 2 := by
  obtain ⟨hm2, hm3, hm4⟩ := fin_three_moments 0 0 1 (1 / 3) (by norm_num)
  have hvar : 0 < sampleVariance (![0, 0, 1] : Fin 3 → ℝ) := by rw [hm2]; norm_num
  refine ⟨![0, 0, 1], hvar, ?_, ?_⟩
  · rw [sampleSkewness_def, hm3]
    exact div_pos (by norm_num) (pow_pos ((sampleStdDev_pos_iff_sampleVariance_pos _).mpr hvar) 3)
  · rw [sampleExcessKurtosis_def, sq_sampleSkewness_eq, hm4, hm3, hm2]; norm_num

/-- Symmetric strict inequality on `Fin 3`: `![0, 1, 2]` has `γ₁ = 0` and `-2 < γ₂ = -3/2`. -/
theorem exists_symmetric_kurtosis_strict :
    ∃ x : Fin 3 → ℝ, 0 < sampleVariance x ∧ sampleSkewness x = 0 ∧
      sampleSkewness x ^ 2 - 2 < sampleExcessKurtosis x := by
  obtain ⟨hm2, hm3, hm4⟩ := fin_three_moments 0 1 2 1 (by norm_num)
  have hm3' : sampleCentralMoment 3 (![0, 1, 2] : Fin 3 → ℝ) = 0 := by rw [hm3]; norm_num
  have hskew : sampleSkewness (![0, 1, 2] : Fin 3 → ℝ) = 0 := by
    rw [sampleSkewness_def, hm3', zero_div]
  refine ⟨![0, 1, 2], by rw [hm2]; norm_num, hskew, ?_⟩
  rw [hskew, sampleExcessKurtosis_def, hm4, hm2]; norm_num

/-- Skewed strict inequality on `Fin 3`: `![0, 1, 5]` has `0 < γ₁` and `γ₁² - 2 < γ₂`. -/
theorem exists_skewed_kurtosis_strict :
    ∃ x : Fin 3 → ℝ, 0 < sampleVariance x ∧ 0 < sampleSkewness x ∧
      sampleSkewness x ^ 2 - 2 < sampleExcessKurtosis x := by
  obtain ⟨hm2, hm3, hm4⟩ := fin_three_moments 0 1 5 2 (by norm_num)
  have hvar : 0 < sampleVariance (![0, 1, 5] : Fin 3 → ℝ) := by rw [hm2]; norm_num
  refine ⟨![0, 1, 5], hvar, ?_, ?_⟩
  · rw [sampleSkewness_def, hm3]
    exact div_pos (by norm_num) (pow_pos ((sampleStdDev_pos_iff_sampleVariance_pos _).mpr hvar) 3)
  · rw [sampleExcessKurtosis_def, sq_sampleSkewness_eq, hm4, hm3, hm2]; norm_num

/-- Guard sharpness witness: a constant sample on `Fin 2 → ℝ` has totalized kurtosis `-3 < -2`. -/
theorem exists_const_sampleExcessKurtosis_eq_neg_three :
    ∃ x : Fin 2 → ℝ, sampleVariance x = 0 ∧ sampleExcessKurtosis x = -3 :=
  ⟨fun _ ↦ 0, sampleVariance_const 0,
    sampleExcessKurtosis_of_variance_eq_zero (sampleVariance_const 0)⟩

end HigherMomentWitnesses

/-! ### Sample Covariance, Empirical Correlation, and Pooled Spatial Pair Correlation -/

section SampleCovarianceAndCorrelation

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- Population-normalized finite-sample covariance
$|\kappa|^{-1} \sum_k (x_k - \bar{x})(y_k - \bar{y})$. -/
noncomputable def sampleCovariance (x y : κ → ℝ) : ℝ :=
  (∑ k : κ, (x k - sampleMean x) * (y k - sampleMean y)) / (Fintype.card κ : ℝ)

lemma sampleCovariance_def (x y : κ → ℝ) :
    sampleCovariance x y =
      (∑ k : κ, (x k - sampleMean x) * (y k - sampleMean y)) / (Fintype.card κ : ℝ) := rfl

lemma sampleCovariance_eq_sum_centerVec (x y : κ → ℝ) :
    sampleCovariance x y = (∑ k : κ, centerVec x k * centerVec y k) / (Fintype.card κ : ℝ) := rfl

@[simp, grind =] lemma sampleCovariance_of_isEmpty [IsEmpty κ] (x y : κ → ℝ) :
    sampleCovariance x y = 0 := by simp [sampleCovariance_def]

/-- Symmetry of `sampleCovariance`. -/
theorem sampleCovariance_comm (x y : κ → ℝ) : sampleCovariance x y = sampleCovariance y x := by
  simp only [sampleCovariance_eq_sum_centerVec, mul_comm]

/-- Self-covariance equals `sampleVariance`. -/
@[simp, grind =] theorem sampleCovariance_self (x : κ → ℝ) :
    sampleCovariance x x = sampleVariance x := by
  simp only [sampleCovariance_eq_sum_centerVec, sampleVariance_def,
    sampleCentralMoment_eq_sum_centerVec, sq]

@[simp, grind =] lemma sampleCovariance_comp_equiv (e : κ' ≃ κ) (x y : κ → ℝ) :
    sampleCovariance (x ∘ e) (y ∘ e) = sampleCovariance x y := by
  simp only [sampleCovariance_eq_sum_centerVec, centerVec_comp_equiv, Function.comp_apply,
    Fintype.card_congr e]; rw [e.sum_comp fun k ↦ centerVec x k * centerVec y k]

@[simp] lemma sampleCovariance_const_left (c : ℝ) (y : κ → ℝ) :
    sampleCovariance (fun _ : κ ↦ c) y = 0 := by
  rw [sampleCovariance_eq_sum_centerVec, centerVec_const]; simp

@[simp] lemma sampleCovariance_const_right (x : κ → ℝ) (c : ℝ) :
    sampleCovariance x (fun _ : κ ↦ c) = 0 := by
  rw [sampleCovariance_comm, sampleCovariance_const_left]

/-- Left shift invariance of `sampleCovariance`. -/
@[simp] theorem sampleCovariance_add_const_left (x y : κ → ℝ) (c : ℝ) :
    sampleCovariance (fun k ↦ x k + c) y = sampleCovariance x y := by
  simp only [sampleCovariance_eq_sum_centerVec, centerVec_add_const]

/-- Right shift invariance of `sampleCovariance`. -/
@[simp] theorem sampleCovariance_add_const_right (x y : κ → ℝ) (c : ℝ) :
    sampleCovariance x (fun k ↦ y k + c) = sampleCovariance x y := by
  rw [sampleCovariance_comm, sampleCovariance_add_const_left, sampleCovariance_comm]

/-- Left linear scaling of `sampleCovariance`. -/
theorem sampleCovariance_const_mul_left (c : ℝ) (x y : κ → ℝ) :
    sampleCovariance (fun k ↦ c * x k) y = c * sampleCovariance x y := by
  simp only [sampleCovariance_eq_sum_centerVec, centerVec_const_mul, mul_assoc, ← Finset.mul_sum,
    mul_div_assoc]

/-- Right linear scaling of `sampleCovariance`. -/
theorem sampleCovariance_const_mul_right (c : ℝ) (x y : κ → ℝ) :
    sampleCovariance x (fun k ↦ c * y k) = c * sampleCovariance x y := by
  rw [sampleCovariance_comm, sampleCovariance_const_mul_left, sampleCovariance_comm]

/-- Left sign antisymmetry of `sampleCovariance`. -/
@[simp, grind =] theorem sampleCovariance_neg_left (x y : κ → ℝ) :
    sampleCovariance (-x) y = -sampleCovariance x y := by
  rw [neg_eq_neg_one_mul x, sampleCovariance_const_mul_left, neg_one_mul]

/-- Right sign antisymmetry of `sampleCovariance`. -/
@[simp, grind =] theorem sampleCovariance_neg_right (x y : κ → ℝ) :
    sampleCovariance x (-y) = -sampleCovariance x y := by
  rw [sampleCovariance_comm, sampleCovariance_neg_left, sampleCovariance_comm]

/-- Unconditional Cauchy–Schwarz inequality $|\mathrm{Cov}_n(x, y)| \le \sigma(x)\,\sigma(y)$. -/
theorem abs_sampleCovariance_le (x y : κ → ℝ) :
    |sampleCovariance x y| ≤ sampleStdDev x * sampleStdDev y := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [sampleCovariance_of_isEmpty, sampleStdDev_of_isEmpty]
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (centerVec x) (centerVec y)
    have hsq : sampleCovariance x y ^ 2 ≤ (sampleStdDev x * sampleStdDev y) ^ 2 := by
      rw [mul_pow, sampleStdDev_sq, sampleStdDev_sq, sampleCovariance_eq_sum_centerVec,
        sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, sampleVariance_def,
        sampleCentralMoment_eq_sum_centerVec, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (sampleStdDev_nonneg x) (sampleStdDev_nonneg y))

/-- Empirical Pearson correlation $\rho(x, y) = \mathrm{Cov}_n(x, y) / (\sigma(x)\,\sigma(y))$. -/
noncomputable def empiricalCorrelation (x y : κ → ℝ) : ℝ :=
  sampleCovariance x y / (sampleStdDev x * sampleStdDev y)

lemma empiricalCorrelation_def (x y : κ → ℝ) :
    empiricalCorrelation x y = sampleCovariance x y / (sampleStdDev x * sampleStdDev y) := rfl

@[simp, grind =] lemma empiricalCorrelation_of_isEmpty [IsEmpty κ] (x y : κ → ℝ) :
    empiricalCorrelation x y = 0 := by simp [empiricalCorrelation_def]

/-- Symmetry of `empiricalCorrelation`. -/
theorem empiricalCorrelation_comm (x y : κ → ℝ) :
    empiricalCorrelation x y = empiricalCorrelation y x := by
  rw [empiricalCorrelation_def, empiricalCorrelation_def, sampleCovariance_comm,
    mul_comm (sampleStdDev x)]

@[simp, grind =] lemma empiricalCorrelation_comp_equiv (e : κ' ≃ κ) (x y : κ → ℝ) :
    empiricalCorrelation (x ∘ e) (y ∘ e) = empiricalCorrelation x y := by
  rw [empiricalCorrelation_def, sampleCovariance_comp_equiv, sampleStdDev_comp_equiv,
    sampleStdDev_comp_equiv, empiricalCorrelation_def]

/-- Self-correlation equals $1$ whenever `0 < sampleVariance x`. -/
theorem empiricalCorrelation_self {x : κ → ℝ} (hx : 0 < sampleVariance x) :
    empiricalCorrelation x x = 1 := by
  rw [empiricalCorrelation_def, sampleCovariance_self, ← sq, sampleStdDev_sq, div_self hx.ne']

/-- Unconditional Cauchy–Schwarz bound $|\rho(x, y)| \le 1$. -/
theorem abs_empiricalCorrelation_le_one (x y : κ → ℝ) : |empiricalCorrelation x y| ≤ 1 := by
  rw [empiricalCorrelation_def]
  set d : ℝ := sampleStdDev x * sampleStdDev y
  rcases eq_or_lt_of_le (mul_nonneg (sampleStdDev_nonneg x) (sampleStdDev_nonneg y)) with hd0 | hd
  · rw [show d = 0 from hd0.symm, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos hd, div_le_one hd]; exact abs_sampleCovariance_le x y

/-- Left shift invariance of `empiricalCorrelation`. -/
@[simp] theorem empiricalCorrelation_add_const_left (x y : κ → ℝ) (c : ℝ) :
    empiricalCorrelation (fun k ↦ x k + c) y = empiricalCorrelation x y := by
  rw [empiricalCorrelation_def, sampleCovariance_add_const_left, sampleStdDev_add_const,
    empiricalCorrelation_def]

/-- Right shift invariance of `empiricalCorrelation`. -/
@[simp] theorem empiricalCorrelation_add_const_right (x y : κ → ℝ) (c : ℝ) :
    empiricalCorrelation x (fun k ↦ y k + c) = empiricalCorrelation x y := by
  rw [empiricalCorrelation_comm, empiricalCorrelation_add_const_left, empiricalCorrelation_comm]

/-- Left positive scaling invariance of `empiricalCorrelation`. -/
theorem empiricalCorrelation_const_mul_pos_left {c : ℝ} (hc : 0 < c) (x y : κ → ℝ) :
    empiricalCorrelation (fun k ↦ c * x k) y = empiricalCorrelation x y := by
  rw [empiricalCorrelation_def, sampleCovariance_const_mul_left, sampleStdDev_const_mul,
    abs_of_pos hc, mul_assoc, mul_div_mul_left _ _ hc.ne', empiricalCorrelation_def]

/-- Right positive scaling invariance of `empiricalCorrelation`. -/
theorem empiricalCorrelation_const_mul_pos_right {c : ℝ} (hc : 0 < c) (x y : κ → ℝ) :
    empiricalCorrelation x (fun k ↦ c * y k) = empiricalCorrelation x y := by
  rw [empiricalCorrelation_comm, empiricalCorrelation_const_mul_pos_left hc,
    empiricalCorrelation_comm]

/-- Left negative scaling flips the sign of `empiricalCorrelation`. -/
theorem empiricalCorrelation_const_mul_neg_left {c : ℝ} (hc : c < 0) (x y : κ → ℝ) :
    empiricalCorrelation (fun k ↦ c * x k) y = -empiricalCorrelation x y := by
  rw [empiricalCorrelation_def, sampleCovariance_const_mul_left, sampleStdDev_const_mul,
    abs_of_neg hc, empiricalCorrelation_def,
    show c * sampleCovariance x y = -((-c) * sampleCovariance x y) by ring,
    mul_assoc (-c), neg_div, mul_div_mul_left _ _ (neg_pos.mpr hc).ne']

/-- Right negative scaling flips the sign of `empiricalCorrelation`. -/
theorem empiricalCorrelation_const_mul_neg_right {c : ℝ} (hc : c < 0) (x y : κ → ℝ) :
    empiricalCorrelation x (fun k ↦ c * y k) = -empiricalCorrelation x y := by
  rw [empiricalCorrelation_comm, empiricalCorrelation_const_mul_neg_left hc,
    empiricalCorrelation_comm]

/-- Left sign antisymmetry of `empiricalCorrelation`. -/
@[simp, grind =] theorem empiricalCorrelation_neg_left (x y : κ → ℝ) :
    empiricalCorrelation (-x) y = -empiricalCorrelation x y := by
  rw [neg_eq_neg_one_mul x, empiricalCorrelation_const_mul_neg_left (by norm_num)]

/-- Right sign antisymmetry of `empiricalCorrelation`. -/
@[simp, grind =] theorem empiricalCorrelation_neg_right (x y : κ → ℝ) :
    empiricalCorrelation x (-y) = -empiricalCorrelation x y := by
  rw [empiricalCorrelation_comm, empiricalCorrelation_neg_left, empiricalCorrelation_comm]

/-- Antiperfect correlation: `empiricalCorrelation x (-x) = -1` when `0 < sampleVariance x`. -/
theorem empiricalCorrelation_self_neg {x : κ → ℝ} (hx : 0 < sampleVariance x) :
    empiricalCorrelation x (-x) = -1 := by
  rw [empiricalCorrelation_neg_right, empiricalCorrelation_self hx]

/-- Sharpness witness on `Fin 3 → ℝ`: `empiricalCorrelation` attains $+1$, $-1$, and $0$. -/
theorem exists_empiricalCorrelation_extremes_and_zero :
    ∃ x y : Fin 3 → ℝ, 0 < sampleVariance x ∧ 0 < sampleVariance y ∧
      empiricalCorrelation x x = 1 ∧ empiricalCorrelation x (-x) = -1 ∧
      empiricalCorrelation x y = 0 := by
  let x : Fin 3 → ℝ := ![-1, 0, 1]; let y : Fin 3 → ℝ := ![1, -2, 1]
  have hxm : sampleMean x = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]; norm_num [x]
  have hym : sampleMean y = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]; norm_num [y]
  have hxv : 0 < sampleVariance x := (sampleVariance_pos_iff x).mpr ⟨0, 1, by norm_num [x]⟩
  have hyv : 0 < sampleVariance y := (sampleVariance_pos_iff y).mpr ⟨0, 1, by norm_num [y]⟩
  have hcov : sampleCovariance x y = 0 := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_three, Fintype.card_fin]; norm_num [x, y]
  exact ⟨x, y, hxv, hyv, empiricalCorrelation_self hxv, empiricalCorrelation_self_neg hxv,
    by rw [empiricalCorrelation_def, hcov, zero_div]⟩

end SampleCovarianceAndCorrelation

section PooledPairSets

variable {ι : Type*} [Fintype ι]

/-- Diagonal index-pair set $\{(i, i) : i \in \iota\}$. -/
def diagPairs : Finset (ι × ι) :=
  Finset.univ.map ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩

lemma diagPairs_def : (diagPairs : Finset (ι × ι)) =
    Finset.univ.map ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := rfl

@[simp, grind =] lemma mem_diagPairs_iff (p : ι × ι) :
    p ∈ (diagPairs : Finset (ι × ι)) ↔ p.1 = p.2 :=
  ⟨fun hp ↦ by rcases Finset.mem_map.mp hp with ⟨_, _, hi⟩; cases hi; rfl,
   fun hp ↦ Finset.mem_map.mpr ⟨p.1, Finset.mem_univ p.1, Prod.ext rfl hp⟩⟩

@[simp, grind =] lemma card_diagPairs : (diagPairs : Finset (ι × ι)).card = Fintype.card ι := by
  rw [diagPairs_def, Finset.card_map, Finset.card_univ]

/-- Ordered site pairs `(i, j)` at exact spatial lag `|pos i - pos j| = r`. -/
noncomputable def exactLagPairs (pos : ι → ℝ) (r : ℝ) : Finset (ι × ι) :=
  @Finset.filter _ (fun p : ι × ι ↦ |pos p.1 - pos p.2| = r) (Classical.decPred _) Finset.univ

lemma exactLagPairs_def (pos : ι → ℝ) (r : ℝ) : exactLagPairs pos r =
    @Finset.filter _ (fun p : ι × ι ↦ |pos p.1 - pos p.2| = r)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_exactLagPairs_iff (pos : ι → ℝ) (r : ℝ) (p : ι × ι) :
    p ∈ exactLagPairs pos r ↔ |pos p.1 - pos p.2| = r := by simp [exactLagPairs_def]

/-- Ordered site pairs `(i, j)` in the distance bin `|(|pos i - pos j| - r)| ≤ δ`. -/
noncomputable def distanceBinPairs (pos : ι → ℝ) (r δ : ℝ) : Finset (ι × ι) :=
  @Finset.filter _ (fun p : ι × ι ↦ |(|pos p.1 - pos p.2| - r)| ≤ δ)
    (Classical.decPred _) Finset.univ

lemma distanceBinPairs_def (pos : ι → ℝ) (r δ : ℝ) : distanceBinPairs pos r δ =
    @Finset.filter _ (fun p : ι × ι ↦ |(|pos p.1 - pos p.2| - r)| ≤ δ)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_distanceBinPairs_iff (pos : ι → ℝ) (r δ : ℝ) (p : ι × ι) :
    p ∈ distanceBinPairs pos r δ ↔ |(|pos p.1 - pos p.2| - r)| ≤ δ := by simp [distanceBinPairs_def]

/-- Every diagonal pair has zero spatial lag. -/
theorem diagPairs_subset_exactLagPairs_zero (pos : ι → ℝ) : diagPairs ⊆ exactLagPairs pos 0 :=
  fun p hp ↦ by rw [mem_diagPairs_iff] at hp; rw [mem_exactLagPairs_iff, hp, sub_self, abs_zero]

/-- For injective site coordinates, `exactLagPairs pos 0 = diagPairs`. -/
theorem exactLagPairs_zero_eq_diagPairs {pos : ι → ℝ} (hpos : Function.Injective pos) :
    exactLagPairs pos 0 = diagPairs := by
  ext p; rw [mem_exactLagPairs_iff, mem_diagPairs_iff, abs_eq_zero, sub_eq_zero]; exact hpos.eq_iff

/-- Exact-lag pairs lie in every nonnegative-width distance bin centered at `r`. -/
theorem exactLagPairs_subset_distanceBinPairs (pos : ι → ℝ) (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    exactLagPairs pos r ⊆ distanceBinPairs pos r δ := fun p hp ↦ by
  rw [mem_exactLagPairs_iff] at hp; rw [mem_distanceBinPairs_iff, hp, sub_self, abs_zero]; exact hδ

/-- A zero-width distance bin coincides with `exactLagPairs`. -/
theorem distanceBinPairs_zero_eq_exactLagPairs (pos : ι → ℝ) (r : ℝ) :
    distanceBinPairs pos r 0 = exactLagPairs pos r := by
  ext p; rw [mem_distanceBinPairs_iff, mem_exactLagPairs_iff, abs_nonpos_iff, sub_eq_zero]

/-- `exactLagPairs` is symmetric under swapping pair coordinates. -/
theorem exactLagPairs_map_swap (pos : ι → ℝ) (r : ℝ) :
    (exactLagPairs pos r).map ⟨Prod.swap, Prod.swap_injective⟩ = exactLagPairs pos r := by
  ext p; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_exactLagPairs_iff]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by simpa [Prod.swap, abs_sub_comm] using hq,
    fun hp ↦ ⟨p.swap, by simpa [Prod.swap, abs_sub_comm] using hp, Prod.swap_swap p⟩⟩

/-- `distanceBinPairs` is symmetric under swapping pair coordinates. -/
theorem distanceBinPairs_map_swap (pos : ι → ℝ) (r δ : ℝ) :
    (distanceBinPairs pos r δ).map ⟨Prod.swap, Prod.swap_injective⟩ = distanceBinPairs pos r δ := by
  ext p; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_distanceBinPairs_iff]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by simpa [Prod.swap, abs_sub_comm] using hq,
    fun hp ↦ ⟨p.swap, by simpa [Prod.swap, abs_sub_comm] using hp, Prod.swap_swap p⟩⟩

end PooledPairSets

section PooledPairCorrelation

variable {κ ι : Type*} [Fintype κ]

/-- Pooled empirical pair correlation of `field : κ → ι → ℝ` over `pairs : Finset (ι × ι)`,
computed as `empiricalCorrelation` over `κ × pairs`. -/
noncomputable def empiricalPairCorrelation (pairs : Finset (ι × ι)) (field : κ → ι → ℝ) : ℝ :=
  empiricalCorrelation (fun p : κ × pairs ↦ field p.1 p.2.val.1)
    (fun p : κ × pairs ↦ field p.1 p.2.val.2)

lemma empiricalPairCorrelation_def (pairs : Finset (ι × ι)) (field : κ → ι → ℝ) :
    empiricalPairCorrelation pairs field =
      empiricalCorrelation (fun p : κ × pairs ↦ field p.1 p.2.val.1)
        (fun p : κ × pairs ↦ field p.1 p.2.val.2) := rfl

/-- Unconditional Cauchy–Schwarz bound: `|empiricalPairCorrelation pairs field| ≤ 1`. -/
theorem abs_empiricalPairCorrelation_le_one (pairs : Finset (ι × ι)) (field : κ → ι → ℝ) :
    |empiricalPairCorrelation pairs field| ≤ 1 := abs_empiricalCorrelation_le_one _ _

@[simp, grind =] lemma empiricalPairCorrelation_empty (field : κ → ι → ℝ) :
    empiricalPairCorrelation (∅ : Finset (ι × ι)) field = 0 := by
  rw [empiricalPairCorrelation_def]; exact empiricalCorrelation_of_isEmpty _ _

/-- Pair-reversal symmetry without `[DecidableEq ι]`. -/
theorem empiricalPairCorrelation_map_swap (pairs : Finset (ι × ι)) (field : κ → ι → ℝ) :
    empiricalPairCorrelation (pairs.map ⟨Prod.swap, Prod.swap_injective⟩) field =
      empiricalPairCorrelation pairs field := by
  let e : (κ × (pairs.map ⟨Prod.swap, Prod.swap_injective⟩)) ≃ (κ × pairs) :=
    Equiv.prodCongr (Equiv.refl κ)
      { toFun := fun q ↦ ⟨q.val.swap, by
          rcases Finset.mem_map.mp q.property with ⟨r, hr, hrq⟩; rw [← hrq]; simpa using hr⟩
        invFun := fun q ↦ ⟨q.val.swap, Finset.mem_map.mpr ⟨q.val, q.property, rfl⟩⟩
        left_inv := fun q ↦ Subtype.ext (Prod.swap_swap q.val)
        right_inv := fun q ↦ Subtype.ext (Prod.swap_swap q.val) }
  rw [empiricalPairCorrelation_def, empiricalPairCorrelation_def, empiricalCorrelation_comm]
  have h1 : (fun p : κ × (pairs.map ⟨Prod.swap, Prod.swap_injective⟩) ↦ field p.1 p.2.val.1) =
      (fun p : κ × pairs ↦ field p.1 p.2.val.2) ∘ e := funext fun ⟨_, _, _⟩ ↦ rfl
  have h2 : (fun p : κ × (pairs.map ⟨Prod.swap, Prod.swap_injective⟩) ↦ field p.1 p.2.val.2) =
      (fun p : κ × pairs ↦ field p.1 p.2.val.1) ∘ e := funext fun ⟨_, _, _⟩ ↦ rfl
  rw [h1, h2, empiricalCorrelation_comp_equiv]

/-- Pair-reversal symmetry via `Finset.image Prod.swap` when `[DecidableEq ι]` is available. -/
theorem empiricalPairCorrelation_image_swap [DecidableEq ι] (pairs : Finset (ι × ι))
    (field : κ → ι → ℝ) :
    empiricalPairCorrelation (pairs.image Prod.swap) field =
      empiricalPairCorrelation pairs field := by
  have heq : pairs.image Prod.swap = pairs.map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext p; simp [Finset.mem_image, Finset.mem_map]
  rw [heq]; exact empiricalPairCorrelation_map_swap pairs field

/-- Any diagonal subset has unit pair correlation whenever its pooled variance is positive. -/
theorem empiricalPairCorrelation_of_subset_diag {pairs : Finset (ι × ι)}
    (hdiag : ∀ q ∈ pairs, q.1 = q.2) (field : κ → ι → ℝ)
    (hvar : 0 < sampleVariance (fun p : κ × pairs ↦ field p.1 p.2.val.1)) :
    empiricalPairCorrelation pairs field = 1 := by
  have heq : (fun p : κ × pairs ↦ field p.1 p.2.val.2) =
    (fun p : κ × pairs ↦ field p.1 p.2.val.1) :=
    funext fun ⟨_, q, hq⟩ ↦ by rw [hdiag q hq]
  rw [empiricalPairCorrelation_def, heq]; exact empiricalCorrelation_self hvar

/-- Zero-lag unit normalization on `diagPairs` when the pooled field has positive variance. -/
theorem empiricalPairCorrelation_diagPairs [Fintype ι] (field : κ → ι → ℝ)
    (hvar : 0 < sampleVariance (fun p : κ × ι ↦ field p.1 p.2)) :
    empiricalPairCorrelation (diagPairs : Finset (ι × ι)) field = 1 := by
  let e : (κ × (diagPairs : Finset (ι × ι))) ≃ (κ × ι) :=
    Equiv.prodCongr (Equiv.refl κ)
      { toFun := fun q ↦ q.val.1
        invFun := fun i ↦ ⟨(i, i), (mem_diagPairs_iff (i, i)).mpr rfl⟩
        left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (Prod.ext rfl ((mem_diagPairs_iff q).mp hq))
        right_inv := fun _ ↦ rfl }
  have hvar' : 0 < sampleVariance
      (fun p : κ × (diagPairs : Finset (ι × ι)) ↦ field p.1 p.2.val.1) := by
    rwa [show (fun p : κ × (diagPairs : Finset (ι × ι)) ↦ field p.1 p.2.val.1) =
      (fun p : κ × ι ↦ field p.1 p.2) ∘ e from rfl, sampleVariance_comp_equiv]
  exact empiricalPairCorrelation_of_subset_diag (fun q hq ↦ (mem_diagPairs_iff q).mp hq) field hvar'

/-- Zero-lag normalization on `exactLagPairs pos 0` for injective site coordinates. -/
theorem empiricalPairCorrelation_exactLagPairs_zero [Fintype ι] {pos : ι → ℝ}
    (hpos : Function.Injective pos) (field : κ → ι → ℝ)
    (hvar : 0 < sampleVariance (fun p : κ × ι ↦ field p.1 p.2)) :
    empiricalPairCorrelation (exactLagPairs pos 0) field = 1 := by
  rw [exactLagPairs_zero_eq_diagPairs hpos]; exact empiricalPairCorrelation_diagPairs field hvar

/-- Shift invariance of `empiricalPairCorrelation`. -/
@[simp] theorem empiricalPairCorrelation_add_const (pairs : Finset (ι × ι)) (field : κ → ι → ℝ)
    (c : ℝ) : empiricalPairCorrelation pairs (fun k i ↦ field k i + c) =
      empiricalPairCorrelation pairs field := by
  rw [empiricalPairCorrelation_def, empiricalCorrelation_add_const_left,
    empiricalCorrelation_add_const_right, empiricalPairCorrelation_def]

/-- Nonzero scaling invariance of `empiricalPairCorrelation`. -/
theorem empiricalPairCorrelation_const_mul (pairs : Finset (ι × ι)) {c : ℝ} (hc : c ≠ 0)
    (field : κ → ι → ℝ) :
    empiricalPairCorrelation pairs (fun k i ↦ c * field k i) =
      empiricalPairCorrelation pairs field := by
  rw [empiricalPairCorrelation_def, empiricalPairCorrelation_def]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [empiricalCorrelation_const_mul_neg_left hc_neg,
      empiricalCorrelation_const_mul_neg_right hc_neg, neg_neg]
  · rw [empiricalCorrelation_const_mul_pos_left hc_pos,
      empiricalCorrelation_const_mul_pos_right hc_pos]

/-- Non-vacuity witness on `Fin 2 × Fin 2` for diagonal pair correlation equal to $1$. -/
theorem exists_empiricalPairCorrelation_diag_eq_one :
    ∃ field : Fin 2 → Fin 2 → ℝ,
      0 < sampleVariance (fun p : Fin 2 × Fin 2 ↦ field p.1 p.2) ∧
      empiricalPairCorrelation (diagPairs : Finset (Fin 2 × Fin 2)) field = 1 := by
  let field : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = 0 ∧ i = 0 then 1 else 0
  have hvar : 0 < sampleVariance (fun p : Fin 2 × Fin 2 ↦ field p.1 p.2) :=
    (sampleVariance_pos_iff _).mpr ⟨(0, 0), (0, 1), by simp [field]⟩
  exact ⟨field, hvar, empiricalPairCorrelation_diagPairs field hvar⟩

end PooledPairCorrelation

/-! ### Probability Boxes, Stochastic Dominance, and Envelope Enclosures -/

section ProbabilityBoxes

/-- A probability box (p-box): a pair of bounding real functions `lower` and `upper` on `ℝ`. -/
@[ext] structure ProbBox where
  /-- Lower bounding distribution function. -/
  lower : ℝ → ℝ
  /-- Upper bounding distribution function. -/
  upper : ℝ → ℝ

/-- Predicate certifying that a `ProbBox` `B` has monotone bounding functions satisfying
$0 \le B.\mathrm{lower}(x) \le B.\mathrm{upper}(x) \le 1$ for every $x \in \mathbb{R}$. -/
class IsProbBox (B : ProbBox) : Prop where
  /-- The lower bounding function is monotone nondecreasing. -/
  mono_lower : Monotone B.lower
  /-- The upper bounding function is monotone nondecreasing. -/
  mono_upper : Monotone B.upper
  /-- The lower bounding function is everywhere nonnegative. -/
  lower_nonneg : ∀ x, 0 ≤ B.lower x
  /-- The lower bound lies pointwise below the upper bound. -/
  lower_le_upper : ∀ x, B.lower x ≤ B.upper x
  /-- The upper bounding function is everywhere bounded above by $1$. -/
  upper_le_one : ∀ x, B.upper x ≤ 1

/-- Equational characterization of `IsProbBox`. -/
@[simp, grind =] theorem isProbBox_iff (B : ProbBox) :
    IsProbBox B ↔ Monotone B.lower ∧ Monotone B.upper ∧ (∀ x, 0 ≤ B.lower x) ∧
      (∀ x, B.lower x ≤ B.upper x) ∧ (∀ x, B.upper x ≤ 1) :=
  ⟨fun h ↦ ⟨h.mono_lower, h.mono_upper, h.lower_nonneg, h.lower_le_upper, h.upper_le_one⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- In any probability box, `B.lower x ≤ 1`. -/
theorem IsProbBox.lower_le_one (B : ProbBox) [IsProbBox B] (x : ℝ) : B.lower x ≤ 1 :=
  (IsProbBox.lower_le_upper x).trans (IsProbBox.upper_le_one x)

/-- In any probability box, `0 ≤ B.upper x`. -/
theorem IsProbBox.upper_nonneg (B : ProbBox) [IsProbBox B] (x : ℝ) : 0 ≤ B.upper x :=
  (IsProbBox.lower_nonneg x).trans (IsProbBox.lower_le_upper x)

/-- Pointwise lower envelope $\underline{F}(x) = \inf_{\theta \in \Theta} F_\theta(x)$. -/
noncomputable def pBoxLower {Θ : Type*} (F : Θ → ℝ → ℝ) (x : ℝ) : ℝ := ⨅ θ, F θ x

lemma pBoxLower_def {Θ : Type*} (F : Θ → ℝ → ℝ) : pBoxLower F = fun x ↦ ⨅ θ, F θ x := rfl

@[simp, grind =] lemma pBoxLower_apply {Θ : Type*} (F : Θ → ℝ → ℝ) (x : ℝ) :
    pBoxLower F x = ⨅ θ, F θ x := rfl

/-- Pointwise upper envelope $\overline{F}(x) = \sup_{\theta \in \Theta} F_\theta(x)$. -/
noncomputable def pBoxUpper {Θ : Type*} (F : Θ → ℝ → ℝ) (x : ℝ) : ℝ := ⨆ θ, F θ x

lemma pBoxUpper_def {Θ : Type*} (F : Θ → ℝ → ℝ) : pBoxUpper F = fun x ↦ ⨆ θ, F θ x := rfl

@[simp, grind =] lemma pBoxUpper_apply {Θ : Type*} (F : Θ → ℝ → ℝ) (x : ℝ) :
    pBoxUpper F x = ⨆ θ, F θ x := rfl

/-- The `ProbBox` formed by the pointwise infimum and supremum envelopes of a family $F$. -/
noncomputable def probBoxOfFamily {Θ : Type*} (F : Θ → ℝ → ℝ) : ProbBox :=
  ⟨pBoxLower F, pBoxUpper F⟩

lemma probBoxOfFamily_def {Θ : Type*} (F : Θ → ℝ → ℝ) :
    probBoxOfFamily F = ⟨pBoxLower F, pBoxUpper F⟩ := rfl

@[simp, grind =] lemma probBoxOfFamily_lower {Θ : Type*} (F : Θ → ℝ → ℝ) :
    (probBoxOfFamily F).lower = pBoxLower F := rfl

@[simp, grind =] lemma probBoxOfFamily_upper {Θ : Type*} (F : Θ → ℝ → ℝ) :
    (probBoxOfFamily F).upper = pBoxUpper F := rfl

/-- Pointwise lower-envelope bound: if $c \le F_\theta(x)$ uniformly, `pBoxLower F x ≤ F θ x`. -/
theorem pBoxLower_le {Θ : Type*} {F : Θ → ℝ → ℝ} {c : ℝ} {x : ℝ}
    (hlow : ∀ θ, c ≤ F θ x) (θ : Θ) : pBoxLower F x ≤ F θ x :=
  ciInf_le ⟨c, fun _ ⟨θ', hθ'⟩ ↦ hθ' ▸ hlow θ'⟩ θ

/-- Pointwise upper-envelope bound: if $F_\theta(x) \le C$ uniformly, `F θ x ≤ pBoxUpper F x`. -/
theorem le_pBoxUpper {Θ : Type*} {F : Θ → ℝ → ℝ} {C : ℝ} {x : ℝ}
    (hhigh : ∀ θ, F θ x ≤ C) (θ : Θ) : F θ x ≤ pBoxUpper F x :=
  le_ciSup ⟨C, fun _ ⟨θ', hθ'⟩ ↦ hθ' ▸ hhigh θ'⟩ θ

/-- Envelope probability-box theorem for a nonempty family of monotone $[0, 1]$-valued functions. -/
theorem isProbBox_probBoxOfFamily {Θ : Type*} [Nonempty Θ] {F : Θ → ℝ → ℝ}
    (hmono : ∀ θ, Monotone (F θ)) (hnonneg : ∀ θ x, 0 ≤ F θ x)
    (hle_one : ∀ θ x, F θ x ≤ 1) : IsProbBox (probBoxOfFamily F) := by
  refine ⟨fun _ _ hxy ↦ le_ciInf fun θ ↦ (pBoxLower_le (fun θ' ↦ hnonneg θ' _) θ).trans
      (hmono θ hxy),
    fun _ _ hxy ↦ ciSup_le fun θ ↦ (hmono θ hxy).trans (le_pBoxUpper (fun θ' ↦ hle_one θ' _) θ),
    fun x ↦ le_ciInf fun θ ↦ hnonneg θ x, ?_, fun x ↦ ciSup_le fun θ ↦ hle_one θ x⟩
  intro x; obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  exact (pBoxLower_le (fun θ ↦ hnonneg θ x) θ₀).trans (le_pBoxUpper (fun θ ↦ hle_one θ x) θ₀)

/-- Pointwise enclosure of every member of a `[0, 1]`-valued family inside `probBoxOfFamily F`. -/
theorem probBoxOfFamily_encloses {Θ : Type*} {F : Θ → ℝ → ℝ}
    (hnonneg : ∀ θ x, 0 ≤ F θ x) (hle_one : ∀ θ x, F θ x ≤ 1) (θ : Θ) (x : ℝ) :
    (probBoxOfFamily F).lower x ≤ F θ x ∧ F θ x ≤ (probBoxOfFamily F).upper x :=
  ⟨pBoxLower_le (fun θ' ↦ hnonneg θ' x) θ, le_pBoxUpper (fun θ' ↦ hle_one θ' x) θ⟩

/-- Nesting of lower envelopes under reindexing `f : Θ₁ → Θ₂`. -/
theorem pBoxLower_le_comp {Θ₁ Θ₂ : Type*} [Nonempty Θ₁] {F : Θ₂ → ℝ → ℝ} {c : ℝ}
    (hlow : ∀ θ x, c ≤ F θ x) (f : Θ₁ → Θ₂) (x : ℝ) : pBoxLower F x ≤ pBoxLower (F ∘ f) x :=
  le_ciInf fun θ ↦ pBoxLower_le (fun θ' ↦ hlow θ' x) (f θ)

/-- Nesting of upper envelopes under reindexing `f : Θ₁ → Θ₂`. -/
theorem pBoxUpper_comp_le {Θ₁ Θ₂ : Type*} [Nonempty Θ₁] {F : Θ₂ → ℝ → ℝ} {C : ℝ}
    (hhigh : ∀ θ x, F θ x ≤ C) (f : Θ₁ → Θ₂) (x : ℝ) : pBoxUpper (F ∘ f) x ≤ pBoxUpper F x :=
  ciSup_le fun θ ↦ le_pBoxUpper (fun θ' ↦ hhigh θ' x) (f θ)

/-- First-order stochastic dominance for `empiricalCdfOfFintype`: if $x_i \le y_i$ for every
$i \in \iota$, then $\hat{F}_y(t) \le \hat{F}_x(t)$ for every $t \in \mathbb{R}$. -/
theorem empiricalCdfOfFintype_anti_of_pointwise_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {x y : ι → ℝ} (hxy : ∀ i, x i ≤ y i) (t : ℝ) :
    empiricalCdfOfFintype y t ≤ empiricalCdfOfFintype x t := by
  rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases hy : y i ≤ t
  · have hx : x i ≤ t := (hxy i).trans hy; simp [hx, hy]
  · by_cases hx : x i ≤ t <;> simp [hx, hy]

/-- Sequence-prefix first-order stochastic dominance for `empiricalCdf`. -/
theorem empiricalCdf_anti_of_pointwise_le {x y : ℕ → ℝ} {n : ℕ}
    (hxy : ∀ i ≤ n, x i ≤ y i) (t : ℝ) : empiricalCdf y n t ≤ empiricalCdf x n t := by
  rw [empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdf_eq_empiricalCdfOfFintype]
  exact empiricalCdfOfFintype_anti_of_pointwise_le
    (fun i : Fin (n + 1) ↦ hxy i.val (Nat.le_of_lt_succ i.isLt)) t

section EmpiricalIntervalBox

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Empirical probability box from pointwise sample bounds `xL ≤ xR`:
lower CDF `empiricalCdfOfFintype xR`, upper CDF `empiricalCdfOfFintype xL`. -/
noncomputable def empiricalIntervalProbBox (xL xR : ι → ℝ) : ProbBox :=
  ⟨empiricalCdfOfFintype xR, empiricalCdfOfFintype xL⟩

lemma empiricalIntervalProbBox_def (xL xR : ι → ℝ) :
    empiricalIntervalProbBox xL xR = ⟨empiricalCdfOfFintype xR, empiricalCdfOfFintype xL⟩ := rfl

@[simp, grind =] lemma empiricalIntervalProbBox_lower (xL xR : ι → ℝ) :
    (empiricalIntervalProbBox xL xR).lower = empiricalCdfOfFintype xR := rfl

@[simp, grind =] lemma empiricalIntervalProbBox_upper (xL xR : ι → ℝ) :
    (empiricalIntervalProbBox xL xR).upper = empiricalCdfOfFintype xL := rfl

/-- If $x_L \le x_R$ coordinatewise, `empiricalIntervalProbBox xL xR` satisfies `IsProbBox`. -/
theorem isProbBox_empiricalIntervalProbBox {xL xR : ι → ℝ} (h : ∀ i, xL i ≤ xR i) :
    IsProbBox (empiricalIntervalProbBox xL xR) :=
  ⟨monotone_empiricalCdfOfFintype xR, monotone_empiricalCdfOfFintype xL,
   empiricalCdfOfFintype_nonneg xR, empiricalCdfOfFintype_anti_of_pointwise_le h,
   empiricalCdfOfFintype_le_one xL⟩

/-- Alpha-cut / interval-sample enclosure: if $x_L \le x \le x_R$ coordinatewise,
`empiricalCdfOfFintype x` lies pointwise inside `empiricalIntervalProbBox xL xR`. -/
theorem empiricalIntervalProbBox_encloses {xL x xR : ι → ℝ} (hL : ∀ i, xL i ≤ x i)
    (hR : ∀ i, x i ≤ xR i) (t : ℝ) :
    (empiricalIntervalProbBox xL xR).lower t ≤ empiricalCdfOfFintype x t ∧
      empiricalCdfOfFintype x t ≤ (empiricalIntervalProbBox xL xR).upper t :=
  ⟨empiricalCdfOfFintype_anti_of_pointwise_le hR t,
   empiricalCdfOfFintype_anti_of_pointwise_le hL t⟩

/-- Family bridge: any nonempty family `x : Θ → ι → ℝ` bounded pointwise in `[xL, xR]` yields a
valid `IsProbBox` nested inside `empiricalIntervalProbBox xL xR`. -/
theorem probBoxOfFamily_empiricalCdf_nested {Θ : Type*} [Nonempty Θ] {xL xR : ι → ℝ}
    {x : Θ → ι → ℝ} (h : ∀ θ i, xL i ≤ x θ i ∧ x θ i ≤ xR i) :
    IsProbBox (probBoxOfFamily fun θ ↦ (empiricalCdfOfFintype (x θ) : ℝ → ℝ)) ∧
      ∀ t : ℝ,
        (empiricalIntervalProbBox xL xR).lower t ≤
          (probBoxOfFamily fun θ ↦ (empiricalCdfOfFintype (x θ) : ℝ → ℝ)).lower t ∧
        (probBoxOfFamily fun θ ↦ (empiricalCdfOfFintype (x θ) : ℝ → ℝ)).upper t ≤
          (empiricalIntervalProbBox xL xR).upper t :=
  ⟨isProbBox_probBoxOfFamily (fun θ ↦ monotone_empiricalCdfOfFintype (x θ))
      (fun θ ↦ empiricalCdfOfFintype_nonneg (x θ)) (fun θ ↦ empiricalCdfOfFintype_le_one (x θ)),
   fun t ↦ ⟨le_ciInf fun θ ↦ empiricalCdfOfFintype_anti_of_pointwise_le (fun i ↦ (h θ i).2) t,
     ciSup_le fun θ ↦ empiricalCdfOfFintype_anti_of_pointwise_le (fun i ↦ (h θ i).1) t⟩⟩

/-- Endpoint attainment equality: if a bounded family realizes both `xL` and `xR`, its envelope
p-box equals `empiricalIntervalProbBox xL xR`. -/
theorem probBoxOfFamily_empiricalCdf_eq_interval {Θ : Type*} {xL xR : ι → ℝ} {x : Θ → ι → ℝ}
    (h : ∀ θ i, xL i ≤ x θ i ∧ x θ i ≤ xR i) {θL θR : Θ} (hθL : x θL = xL) (hθR : x θR = xR) :
    probBoxOfFamily (fun θ ↦ (empiricalCdfOfFintype (x θ) : ℝ → ℝ)) =
      empiricalIntervalProbBox xL xR := by
  have : Nonempty Θ := ⟨θL⟩
  have hnest := (probBoxOfFamily_empiricalCdf_nested h).2
  ext t
  · refine le_antisymm ?_ (hnest t).1
    have hle := pBoxLower_le (F := fun θ ↦ (empiricalCdfOfFintype (x θ) : ℝ → ℝ))
      (fun θ ↦ empiricalCdfOfFintype_nonneg (x θ) t) θR
    simpa [hθR] using hle
  · refine le_antisymm (hnest t).2 ?_
    have hge := le_pBoxUpper (F := fun θ ↦ (empiricalCdfOfFintype (x θ) : ℝ → ℝ))
      (fun θ ↦ empiricalCdfOfFintype_le_one (x θ) t) θL
    simpa [hθL] using hge

end EmpiricalIntervalBox

private lemma empiricalCdf_fin_two_eval_half :
    empiricalCdfOfFintype (![1, 2] : Fin 2 → ℝ) (1 / 2) = 0 ∧
      empiricalCdfOfFintype (![0, 1] : Fin 2 → ℝ) (1 / 2) = 1 / 2 := by
  constructor
  · rw [empiricalCdfOfFintype_apply, Fin.sum_univ_two, Fintype.card_fin,
      Set.indicator_of_notMem (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
      Set.indicator_of_notMem (by norm_num : ¬ (2 : ℝ) ≤ 1 / 2)]; norm_num
  · rw [empiricalCdfOfFintype_apply, Fin.sum_univ_two, Fintype.card_fin,
      Set.indicator_of_mem (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Set.indicator_of_notMem (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]; norm_num

/-- Positive nontrivial witness for `IsProbBox`: `empiricalIntervalProbBox ![0, 1] ![1, 2]` is
non-degenerate with `lower (1 / 2) < upper (1 / 2)`. -/
theorem exists_isProbBox_nontrivial :
    ∃ B : ProbBox, IsProbBox B ∧ ∃ t : ℝ, B.lower t < B.upper t := by
  have hLR : ∀ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i ≤ (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  refine ⟨empiricalIntervalProbBox ![0, 1] ![1, 2], isProbBox_empiricalIntervalProbBox hLR,
    1 / 2, ?_⟩
  obtain ⟨hlow, hup⟩ := empiricalCdf_fin_two_eval_half
  simp only [empiricalIntervalProbBox_lower, empiricalIntervalProbBox_upper, hlow, hup]; norm_num

/-- Negative nontrivial witness for `IsProbBox`: swapping endpoints violates `lower ≤ upper`. -/
theorem exists_not_isProbBox : ∃ B : ProbBox, ¬ IsProbBox B := by
  refine ⟨⟨empiricalCdfOfFintype (![0, 1] : Fin 2 → ℝ),
    empiricalCdfOfFintype (![1, 2] : Fin 2 → ℝ)⟩, fun h ↦ ?_⟩
  have hle := h.lower_le_upper (1 / 2)
  obtain ⟨hlow, hup⟩ := empiricalCdf_fin_two_eval_half
  dsimp only at hle; linarith

end ProbabilityBoxes

end ProbabilityTheory
