module

public import PaperLib.Statistics.Nonparametric.HigherMoments

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.SubGamma
import PaperLib.Probability.LogSobolev.Entropy
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Empirical Bernstein Inequalities and Sample Variance Concentration

This module develops the unbiased finite-sample variance `unbiasedSampleVariance` and standard
deviation `unbiasedSampleStdDev`, proves Maurer--Pontil's self-bounding entropy lower-tail
concentration bound for the sample standard deviation of bounded i.i.d. random variables, and
combines it with the sub-gamma Bernstein quantile bound to establish Maurer--Pontil's one-sided,
two-sided, and essential-oscillation empirical Bernstein inequalities (in Lean with standard
axioms).

## Main declarations

- `ProbabilityTheory.unbiasedSampleVariance`, `ProbabilityTheory.unbiasedSampleStdDev`:
  Bessel-corrected sample variance and standard deviation on finite index types, with full
  invariance, pairwise-difference, measurability, and unbiasedness APIs
  (`integral_unbiasedSampleVariance_eq_variance`).
- `ProbabilityTheory.measureReal_sqrt_variance_sub_unbiasedSampleStdDev_gt_le_exp`,
  `ProbabilityTheory.measureReal_unbiasedSampleStdDev_add_lt_sqrt_variance_le`:
  Maurer--Pontil exponential and quantile lower-tail concentration inequalities for the unbiased
  sample standard deviation of bounded i.i.d. random variables.
- `ProbabilityTheory.measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le`,
  `ProbabilityTheory.measureReal_sampleMean_sub_integral_gt_empiricalBernstein_le`,
  `ProbabilityTheory.measureReal_abs_sampleMean_sub_integral_gt_empiricalBernstein_le`,
  `ProbabilityTheory.measureReal_integral_sub_sampleMean_gt_empiricalBernstein_of_essOsc_le`:
  one-sided, two-sided, and essential-oscillation Maurer--Pontil empirical Bernstein inequalities.
- `ProbabilityTheory.exists_nontrivial_empiricalBernstein_witness`: `[Nontrivial]` Rademacher
  product witness on `Fin 2 → ℝ`.

## References

* Nora Serdyukova, *Finite-sample certification of coverage regret for budgeted document
  selection under adaptive stratified auditing*, arXiv:2610.19207 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Unbiased sample variance and sample standard deviation -/

section UnbiasedSampleVariance

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Unbiased (Bessel-corrected) finite-sample variance
$(|\iota| - 1)^{-1} \sum_{i \in \iota} (x_i - \bar{x})^2$, totalized to $0$ when $|\iota| \le 1$.
-/
noncomputable def unbiasedSampleVariance (x : ι → ℝ) : ℝ :=
  (∑ i : ι, (x i - sampleMean x) ^ 2) / ((Fintype.card ι : ℝ) - 1)

/-- Definitional unfolding of `ProbabilityTheory.unbiasedSampleVariance`. -/
lemma unbiasedSampleVariance_def (x : ι → ℝ) :
    unbiasedSampleVariance x =
      (∑ i : ι, (x i - sampleMean x) ^ 2) / ((Fintype.card ι : ℝ) - 1) := rfl

/-- Over an empty index type, `unbiasedSampleVariance` equals `0`. -/
@[simp, grind =]
lemma unbiasedSampleVariance_of_isEmpty [IsEmpty ι] (x : ι → ℝ) :
    unbiasedSampleVariance x = 0 := by simp [unbiasedSampleVariance_def]

/-- Over a subsingleton index type, `unbiasedSampleVariance` equals `0`. -/
lemma unbiasedSampleVariance_of_subsingleton [Subsingleton ι] (x : ι → ℝ) :
    unbiasedSampleVariance x = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact unbiasedSampleVariance_of_isEmpty x
  · have hcard : Fintype.card ι = 1 :=
      Fintype.card_eq_one_iff_nonempty_unique.mpr
        ⟨uniqueOfSubsingleton (Classical.arbitrary ι)⟩
    simp [unbiasedSampleVariance_def, hcard]

/-- `unbiasedSampleVariance x` is unconditionally nonnegative for every finite index type `ι`. -/
theorem unbiasedSampleVariance_nonneg (x : ι → ℝ) : 0 ≤ unbiasedSampleVariance x := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hden : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
      linarith
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hden.le
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [unbiasedSampleVariance_of_subsingleton]

/-- Every constant sample has zero unbiased sample variance. -/
@[simp]
lemma unbiasedSampleVariance_const (c : ℝ) : unbiasedSampleVariance (fun _ : ι ↦ c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact unbiasedSampleVariance_of_isEmpty _
  · simp [unbiasedSampleVariance_def]

/-- Reindexing along a bijection preserves `unbiasedSampleVariance`. -/
@[simp, grind =]
lemma unbiasedSampleVariance_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    unbiasedSampleVariance (x ∘ e) = unbiasedSampleVariance x := by
  simp only [unbiasedSampleVariance_def, sampleMean_comp_equiv, Function.comp_apply,
    Fintype.card_congr e]
  rw [e.sum_comp fun i ↦ (x i - sampleMean x) ^ 2]

/-- Adding a constant to every coordinate leaves `unbiasedSampleVariance` unchanged. -/
@[simp]
lemma unbiasedSampleVariance_add_const (x : ι → ℝ) (c : ℝ) :
    unbiasedSampleVariance (fun i ↦ x i + c) = unbiasedSampleVariance x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · simp only [unbiasedSampleVariance_def, sampleMean_add_const, add_sub_add_right_eq_sub]

/-- Quadratic scaling equivariance of `unbiasedSampleVariance`. -/
theorem unbiasedSampleVariance_const_mul (c : ℝ) (x : ι → ℝ) :
    unbiasedSampleVariance (fun i ↦ c * x i) = c ^ 2 * unbiasedSampleVariance x := by
  simp only [unbiasedSampleVariance_def, sampleMean_const_mul]
  rw [show (∑ i : ι, (c * x i - c * sampleMean x) ^ 2) =
      c ^ 2 * ∑ i : ι, (x i - sampleMean x) ^ 2 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring, mul_div_assoc]

/-- Negation invariance of `unbiasedSampleVariance`. -/
@[simp, grind =]
lemma unbiasedSampleVariance_neg (x : ι → ℝ) :
    unbiasedSampleVariance (-x) = unbiasedSampleVariance x := by
  have h := unbiasedSampleVariance_const_mul (-1 : ℝ) x
  simpa only [show (fun i ↦ (-1 : ℝ) * x i) = -x from funext fun _ ↦ neg_one_mul _,
    neg_sq, one_pow, one_mul] using h

/-- Relation between `unbiasedSampleVariance` and the population-normalized `sampleVariance`. -/
theorem unbiasedSampleVariance_eq_div_mul_sampleVariance (x : ι → ℝ) :
    unbiasedSampleVariance x =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * sampleVariance x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [unbiasedSampleVariance_def, sampleVariance_def, sampleCentralMoment_def]
    field_simp [hn]

/-- Pairwise-difference U-statistic representation of `unbiasedSampleVariance` for `|ι| ≥ 2`. -/
theorem unbiasedSampleVariance_eq_sum_pairs (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    unbiasedSampleVariance x =
      (∑ i : ι, ∑ j : ι, (x i - x j) ^ 2) /
        (2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hpair : ∑ i : ι, ∑ j : ι, (x i - x j) ^ 2 =
      2 * (Fintype.card ι : ℝ) * ∑ i : ι, (x i - sampleMean x) ^ 2 := by
    set m : ℝ := sampleMean x
    have hsum_c : ∑ i : ι, (x i - m) = 0 := by simpa [centerVec_apply, m] using sum_centerVec x
    have hexp : ∀ i j : ι, (x i - x j) ^ 2 =
        (x i - m) ^ 2 + (x j - m) ^ 2 - 2 * ((x i - m) * (x j - m)) := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_c]
    rw [← Finset.mul_sum]; ring
  rw [unbiasedSampleVariance_def, hpair]; field_simp [hn_pos.ne', hn1_pos.ne']

/-- For `2 ≤ Fintype.card ι`, `unbiasedSampleVariance x = 0` iff all coordinates of `x` agree. -/
theorem unbiasedSampleVariance_eq_zero_iff (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    unbiasedSampleVariance x = 0 ↔ ∀ i j, x i = x j := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  rw [unbiasedSampleVariance_eq_div_mul_sampleVariance, mul_eq_zero,
    or_iff_right (div_ne_zero (by linarith) (by linarith)), sampleVariance_eq_zero_iff]

/-- `unbiasedSampleVariance` is Borel measurable on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_unbiasedSampleVariance :
    Measurable (unbiasedSampleVariance : (ι → ℝ) → ℝ) := by
  have hmean : Measurable (sampleMean : (ι → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).sub hmean).pow_const 2).div_const _

/-- Unbiasedness of `unbiasedSampleVariance`: for mutually independent identically distributed
`L²(μ)` random variables `(X i)_{i ∈ ι}` with `2 ≤ Fintype.card ι`,
`∫ ω, unbiasedSampleVariance (fun i ↦ X i ω) ∂μ = variance (X i₀) μ`. -/
theorem integral_unbiasedSampleVariance_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (hL2 : MemLp (X i₀) 2 μ) :
    ∫ ω, unbiasedSampleVariance (fun i ↦ X i ω) ∂μ = variance (X i₀) μ := by
  classical
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hXi_L2 : ∀ i, MemLp (X i) 2 μ := fun i ↦ (h_ident i).symm.memLp_snd hL2
  have hXi_int : ∀ i, Integrable (X i) μ := fun i ↦ (hXi_L2 i).integrable one_le_two
  have hXi_sq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ := fun i ↦ (hXi_L2 i).integrable_sq
  have hpair_int : ∀ i j : ι, Integrable (fun ω ↦ (X i ω - X j ω) ^ 2) μ := fun i j ↦
    ((hXi_L2 i).sub (hXi_L2 j)).integrable_sq
  have hpair_eq : ∀ i j : ι,
      ∫ ω, (X i ω - X j ω) ^ 2 ∂μ =
        if i = j then 0 else 2 * variance (X i₀) μ := fun i j ↦ by
    split_ifs with hij
    · subst hij; simp
    · have hind := h_indep.indepFun hij
      have hmul_int : Integrable (fun ω ↦ X i ω * X j ω) μ :=
        hind.integrable_mul (hXi_int i) (hXi_int j)
      have hmul_eq : ∫ ω, X i ω * X j ω ∂μ = (∫ ω, X i₀ ω ∂μ) ^ 2 := by
        have h := hind.integral_mul_eq_mul_integral (hXi_int i).aestronglyMeasurable
          (hXi_int j).aestronglyMeasurable
        simpa only [Pi.mul_apply, (h_ident i).integral_eq, (h_ident j).integral_eq, ← sq] using h
      have hsub := integral_sub ((hXi_sq i).add (hXi_sq j)) (hmul_int.const_mul 2)
      have hadd := integral_add (hXi_sq i) (hXi_sq j)
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      rw [show (fun ω ↦ (X i ω - X j ω) ^ 2) =
          fun ω ↦ (X i ω ^ 2 + X j ω ^ 2) - 2 * (X i ω * X j ω)
          from funext fun _ ↦ by ring,
        hsub, hadd, integral_const_mul, (h_ident i).sq.integral_eq,
        (h_ident j).sq.integral_eq, hmul_eq, variance_eq_sub hL2]
      change (∫ ω, X i₀ ω ^ 2 ∂μ) + (∫ ω, X i₀ ω ^ 2 ∂μ) -
          2 * (∫ ω, X i₀ ω ∂μ) ^ 2 =
        2 * ((∫ ω, X i₀ ω ^ 2 ∂μ) - (∫ ω, X i₀ ω ∂μ) ^ 2)
      ring
  simp_rw [unbiasedSampleVariance_eq_sum_pairs hcard]
  rw [integral_div,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j]
  have hsum : ∑ i : ι, ∫ ω, ∑ j : ι, (X i ω - X j ω) ^ 2 ∂μ =
      2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * variance (X i₀) μ := by
    have hinner : ∀ i : ι, ∫ ω, ∑ j : ι, (X i ω - X j ω) ^ 2 ∂μ =
        ((Fintype.card ι : ℝ) - 1) * (2 * variance (X i₀) μ) := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hpair_int i j]
      simp_rw [hpair_eq]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        show (Finset.univ.filter fun j : ι ↦ ¬ i = j) = Finset.univ.erase i by
          ext j; simp [eq_comm],
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hsum, mul_div_cancel_left₀ _ (by positivity)]

/-- Unbiased (Bessel-corrected) finite-sample standard deviation
$\sqrt{\mathrm{unbiasedSampleVariance}(x)}$. -/
noncomputable def unbiasedSampleStdDev (x : ι → ℝ) : ℝ :=
  √(unbiasedSampleVariance x)

/-- Definitional unfolding of `ProbabilityTheory.unbiasedSampleStdDev`. -/
lemma unbiasedSampleStdDev_def (x : ι → ℝ) :
    unbiasedSampleStdDev x = √(unbiasedSampleVariance x) := rfl

/-- `unbiasedSampleStdDev x` is always nonnegative. -/
lemma unbiasedSampleStdDev_nonneg (x : ι → ℝ) : 0 ≤ unbiasedSampleStdDev x :=
  Real.sqrt_nonneg _

/-- Squaring `unbiasedSampleStdDev x` recovers `unbiasedSampleVariance x`. -/
@[simp, grind =]
lemma unbiasedSampleStdDev_sq (x : ι → ℝ) :
    unbiasedSampleStdDev x ^ 2 = unbiasedSampleVariance x :=
  Real.sq_sqrt (unbiasedSampleVariance_nonneg x)

/-- Reindexing along a bijection preserves `unbiasedSampleStdDev`. -/
@[simp, grind =]
lemma unbiasedSampleStdDev_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    unbiasedSampleStdDev (x ∘ e) = unbiasedSampleStdDev x := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_comp_equiv, unbiasedSampleStdDev_def]

/-- Adding a constant to every coordinate leaves `unbiasedSampleStdDev` unchanged. -/
@[simp]
lemma unbiasedSampleStdDev_add_const (x : ι → ℝ) (c : ℝ) :
    unbiasedSampleStdDev (fun i ↦ x i + c) = unbiasedSampleStdDev x := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_add_const, unbiasedSampleStdDev_def]

/-- Positive homogeneity of `unbiasedSampleStdDev`: scaling `x` by `c` scales by `|c|`. -/
theorem unbiasedSampleStdDev_const_mul (c : ℝ) (x : ι → ℝ) :
    unbiasedSampleStdDev (fun i ↦ c * x i) = |c| * unbiasedSampleStdDev x := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, unbiasedSampleStdDev_def]

/-- Negation invariance of `unbiasedSampleStdDev`. -/
@[simp, grind =]
lemma unbiasedSampleStdDev_neg (x : ι → ℝ) :
    unbiasedSampleStdDev (-x) = unbiasedSampleStdDev x := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_neg, unbiasedSampleStdDev_def]

/-- `unbiasedSampleStdDev` is Borel measurable on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_unbiasedSampleStdDev :
    Measurable (unbiasedSampleStdDev : (ι → ℝ) → ℝ) :=
  measurable_unbiasedSampleVariance.sqrt

end UnbiasedSampleVariance

/-! ### 2. Self-bounding entropy lower-tail concentration for sample variance -/

section SampleVarianceConcentration

private def unitClamp (y : ℝ) : ℝ := max 0 (min y 1)

private lemma measurable_unitClamp : Measurable unitClamp :=
  measurable_const.max (measurable_id.min measurable_const)

private lemma unitClamp_mem_Icc (y : ℝ) : unitClamp y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_right y 1)⟩

private lemma unitClamp_eq_of_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : unitClamp y = y := by
  dsimp only [unitClamp]; rw [min_eq_left hy.2, max_eq_right hy.1]

private lemma clampedSS_props {n : ℕ} (hn : 2 ≤ n) :
    let Wc : (Fin n → ℝ) → ℝ :=
      fun x ↦ ∑ i : Fin n, (unitClamp (x i) - sampleMean (fun j ↦ unitClamp (x j))) ^ 2
    Measurable Wc ∧ (∀ x, 0 ≤ Wc x) ∧ (∀ x, Wc x ≤ (n : ℝ)) := by
  intro Wc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcm : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ unitClamp (x i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_unitClamp.comp (measurable_pi_apply i)
  have hmean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
  refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).sub hmean).pow_const 2).comp hcm,
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun x ↦ ?_⟩
  have hmean_mem : sampleMean (fun i ↦ unitClamp (x i)) ∈ Icc (0 : ℝ) 1 := by
    rw [sampleMean_apply, Fintype.card_fin]
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (unitClamp_mem_Icc (x i)).1) hn_pos.le,
      (div_le_one hn_pos).mpr ?_⟩
    calc ∑ i : Fin n, unitClamp (x i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (unitClamp_mem_Icc (x i)).2
      _ = (n : ℝ) := by simp
  calc Wc x ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have habs : |unitClamp (x i) - sampleMean (fun j ↦ unitClamp (x j))| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(unitClamp_mem_Icc (x i)).1, hmean_mem.2],
            by linarith [(unitClamp_mem_Icc (x i)).2, hmean_mem.1]⟩
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) habs
    _ = (n : ℝ) := by simp

private lemma bennettPhi_le_div_mul_bennettPhi {s Δ b : ℝ} (hb : 0 < b)
    (hΔ0 : 0 ≤ Δ) (hΔb : Δ ≤ b) :
    bennettPhi (s * Δ) ≤ (Δ / b) * bennettPhi (s * b) := by
  let θ : ℝ := Δ / b
  have hθ0 : 0 ≤ θ := div_nonneg hΔ0 hb.le
  have hθ1 : θ ≤ 1 := (div_le_one hb).mpr hΔb
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (s * b)) (sub_nonneg.mpr hθ1) hθ0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : θ * (s * b) = s * Δ := by dsimp only [θ]; field_simp [hb.ne']
  rw [harg] at hconv
  rw [bennettPhi_def, bennettPhi_def]
  nlinarith

private lemma leaveOneOut_ss_identities {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (k : Fin n) :
    let W : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i : Fin n, (z i - sampleMean z) ^ 2
    let m_k : ℝ := (∑ j ∈ Finset.univ.erase k, x j) / ((n : ℝ) - 1)
    let W_k : ℝ := ∑ j ∈ Finset.univ.erase k, (x j - m_k) ^ 2
    W x - W_k = ((n : ℝ) - 1) / (n : ℝ) * (x k - m_k) ^ 2 ∧
      W x - W_k = (n : ℝ) / ((n : ℝ) - 1) * (x k - sampleMean x) ^ 2 := by
  intro W m_k W_k
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcard_erase : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set S_k : ℝ := ∑ j ∈ Finset.univ.erase k, x j
  have hS_split : ∑ i : Fin n, x i = x k + S_k :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)).symm
  have hm_eq : sampleMean x - m_k = (x k - m_k) / (n : ℝ) := by
    rw [sampleMean_apply, Fintype.card_fin, hS_split]
    dsimp only [m_k]
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hxk_eq : x k - sampleMean x = (((n : ℝ) - 1) / (n : ℝ)) * (x k - m_k) := by
    rw [show x k - sampleMean x = (x k - m_k) - (sampleMean x - m_k) by ring, hm_eq]
    field_simp [hn_pos.ne']
  have hsum_zero : ∑ j ∈ Finset.univ.erase k, (x j - m_k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    dsimp only [m_k]
    rw [mul_div_cancel₀ _ hn1_pos.ne', sub_self]
  have hW_split : W x = (x k - sampleMean x) ^ 2 +
      ∑ j ∈ Finset.univ.erase k, (x j - sampleMean x) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ (x i - sampleMean x) ^ 2) (Finset.mem_univ k)).symm
  have hshift : ∑ j ∈ Finset.univ.erase k, (x j - sampleMean x) ^ 2 =
      W_k + ((n : ℝ) - 1) * (sampleMean x - m_k) ^ 2 := by
    have hexp : ∀ j : Fin n, (x j - sampleMean x) ^ 2 =
        (x j - m_k) ^ 2 - 2 * (sampleMean x - m_k) * (x j - m_k) +
          (sampleMean x - m_k) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero,
      mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    rfl
  have h1 : W x - W_k = ((n : ℝ) - 1) / (n : ℝ) * (x k - m_k) ^ 2 := by
    rw [hW_split, hshift, hxk_eq, hm_eq]; field_simp [hn_pos.ne']; ring
  exact ⟨h1, by rw [h1, hxk_eq]; field_simp [hn_pos.ne', hn1_pos.ne']⟩

private lemma integrable_exp_neg_and_mul_log {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {M s : ℝ} (hs : 0 < s)
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ M) :
    let g : Ω → ℝ := fun ω ↦ Real.exp (-s * f ω)
    Integrable g μ ∧ Integrable (fun ω ↦ g ω * Real.log (g ω)) μ := by
  intro g
  have hg_meas : Measurable g := (hf_meas.const_mul (-s)).exp
  have hg_le_one : ∀ ω, g ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr (by nlinarith [hf_nn ω])
  refine ⟨Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hg_le_one ω), ?_⟩
  rw [show (fun ω ↦ g ω * Real.log (g ω)) = fun ω ↦ (-s) * (f ω * g ω) from
    funext fun ω ↦ by dsimp only [g]; rw [Real.log_exp]; ring]
  exact (Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
    change ‖f ω * g ω‖ ≤ M
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (Real.exp_nonneg _))]
    calc f ω * g ω ≤ f ω * 1 := mul_le_mul_of_nonneg_left (hg_le_one ω) (hf_nn ω)
      _ ≤ M := by linarith [hf_le ω])).const_mul (-s)

private lemma integral_entropy_update_exp_neg_le {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {Wc W_loo : (Fin n → ℝ) → ℝ} {M b s : ℝ} (k : Fin n)
    (hb : 0 < b) (hs : 0 < s) (hWc_meas : Measurable Wc)
    (hWc_nn : ∀ x, 0 ≤ Wc x) (hWc_le : ∀ x, Wc x ≤ M)
    (hW_loo_upd : ∀ x y, W_loo (Function.update x k y) = W_loo x)
    (hΔ_meas : Measurable (fun x ↦ Wc x - W_loo x))
    (hΔ_nn : ∀ x, 0 ≤ Wc x - W_loo x) (hΔ_le : ∀ x, Wc x - W_loo x ≤ b) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    let g : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-s * Wc x)
    ∫ x, ν.entropy (fun y ↦ g (Function.update x k y)) ∂P ≤
      (bennettPhi (s * b) / b) * ∫ x, g x * (Wc x - W_loo x) ∂P := by
  intro P g
  let Δ : (Fin n → ℝ) → ℝ := fun x ↦ Wc x - W_loo x
  have hg_meas : Measurable g := (hWc_meas.const_mul (-s)).exp
  have hg_le_one : ∀ x, g x ≤ 1 := fun x ↦ Real.exp_le_one_iff.mpr (by nlinarith [hWc_nn x])
  obtain ⟨_, hglog_int⟩ := integrable_exp_neg_and_mul_log P hs hWc_meas hWc_nn hWc_le
  have hterm_int : Integrable (fun x ↦ g x * Δ x) P :=
    Integrable.of_bound (hg_meas.mul hΔ_meas).aestronglyMeasurable b (ae_of_all _ fun x ↦ by
      change ‖g x * Δ x‖ ≤ b
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_nn x))]
      calc g x * Δ x ≤ 1 * b := mul_le_mul (hg_le_one x) (hΔ_le x) (hΔ_nn x) zero_le_one
        _ = b := one_mul b)
  have hlhs_int : Integrable (fun x ↦ ν.entropy (fun y ↦ g (Function.update x k y))) P :=
    (TauCeti.integrable_entropyAlong (fun _ : Fin n ↦ ν)
      hg_meas.aestronglyMeasurable hglog_int k).congr
        (ae_of_all _ fun x ↦ TauCeti.entropyAlong_def _ _ _ x)
  let H : (Fin n → ℝ) × ℝ → ℝ :=
    fun p ↦ g (Function.update p.1 k p.2) * Δ (Function.update p.1 k p.2)
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ↦ ν) k
  have hH_int : Integrable H (P.prod ν) := hmp.integrable_comp_of_integrable hterm_int
  have hpt : ∀ x, ν.entropy (fun y ↦ g (Function.update x k y)) ≤
      (bennettPhi (s * b) / b) * ∫ y, H (x, y) ∂ν := fun x ↦ by
    obtain ⟨hgy_int, hgylog_int⟩ := integrable_exp_neg_and_mul_log ν hs
      (f := fun y ↦ Wc (Function.update x k y)) (hWc_meas.comp (measurable_update x))
      (fun y ↦ hWc_nn (Function.update x k y)) (fun y ↦ hWc_le (Function.update x k y))
    have hdef_le := Measure.entropy_le_integral_entropyDefect (μ := ν)
      (g := fun y ↦ g (Function.update x k y))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hgy_int hgylog_int
      (t := Real.exp (-s * W_loo x)) (Real.exp_pos _)
    have hHy_int : Integrable (fun y ↦ H (x, y)) ν :=
      Integrable.of_bound
        ((hg_meas.comp (measurable_update x)).mul
          (hΔ_meas.comp (measurable_update x))).aestronglyMeasurable b
        (ae_of_all _ fun y ↦ by
          change ‖g (Function.update x k y) * Δ (Function.update x k y)‖ ≤ b
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_nn _))]
          calc g (Function.update x k y) * Δ (Function.update x k y)
              ≤ 1 * b := mul_le_mul (hg_le_one _) (hΔ_le _) (hΔ_nn _) zero_le_one
            _ = b := one_mul b)
    refine hdef_le.trans ((integral_mono (Measure.integrable_entropyDefect hgy_int hgylog_int _)
      (hHy_int.const_mul _) fun y ↦ ?_).trans_eq (integral_const_mul _ _))
    set u := Function.update x k y
    have hdef_eq : entropyDefect (Real.exp (-s * W_loo x)) (g u) =
        g u * bennettPhi (s * Δ u) := by
      rw [entropyDefect_apply, bennettPhi_def]
      dsimp only [g, Δ]; rw [Real.log_exp, Real.log_exp, ← hW_loo_upd x y]
      have hexp : Real.exp (-s * Wc u) * Real.exp (s * (Wc u - W_loo u)) =
          Real.exp (-s * W_loo u) := by rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [hdef_eq]
    calc g u * bennettPhi (s * Δ u)
        ≤ g u * ((Δ u / b) * bennettPhi (s * b)) :=
          mul_le_mul_of_nonneg_left
            (bennettPhi_le_div_mul_bennettPhi hb (hΔ_nn u) (hΔ_le u))
            (Real.exp_nonneg _)
      _ = (bennettPhi (s * b) / b) * H (x, y) := by dsimp only [H, u]; ring
  have hrhs_eq : ∫ x, (∫ y, H (x, y) ∂ν) ∂P = ∫ x, g x * Δ x ∂P := by
    rw [← integral_prod _ hH_int]
    have hmap : ∫ x, g x * Δ x ∂((P.prod ν).map (fun p ↦ Function.update p.1 k p.2)) =
        ∫ p, H p ∂(P.prod ν) :=
      integral_map (measurable_update' (a := k)).aemeasurable
        (by rw [hmp.map_eq]; exact hterm_int.aestronglyMeasurable)
    rw [← hmap, hmp.map_eq]
  calc ∫ x, ν.entropy (fun y ↦ g (Function.update x k y)) ∂P
      ≤ ∫ x, (bennettPhi (s * b) / b) * (∫ y, H (x, y) ∂ν) ∂P :=
        integral_mono hlhs_int (hH_int.integral_prod_left.const_mul _) hpt
    _ = (bennettPhi (s * b) / b) * ∫ x, g x * Δ x ∂P := by rw [integral_const_mul, hrhs_eq]

private lemma entropy_exp_neg_ss_le {n : ℕ} (hn : 2 ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    let W : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, (x i - sampleMean x) ^ 2
    P.entropy (fun x ↦ Real.exp (-s * W x)) ≤
      bennettPhi s * ∫ x, W x * Real.exp (-s * W x) ∂P := by
  intro P W
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set b : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hb_pos : 0 < b := div_pos hn1_pos hn_pos
  have hb_le_one : b ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  let Wc : (Fin n → ℝ) → ℝ := fun x ↦ W (fun i ↦ unitClamp (x i))
  obtain ⟨hWc_meas, hWc_nn, hWc_le⟩ := clampedSS_props hn
  have hWc_ae : Wc =ᵐ[P] W := by
    have hcoord : ∀ i : Fin n, ∀ᵐ x ∂P, unitClamp (x i) = x i := fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae
        (hν.mono fun _ hy ↦ unitClamp_eq_of_mem_Icc hy)
    filter_upwards [(ae_all_iff (ι := Fin n)).mpr hcoord] with x hx
    change W (fun i ↦ unitClamp (x i)) = W x; congr 1; exact funext hx
  have hE_ae : (fun x ↦ Real.exp (-s * Wc x)) =ᵐ[P] fun x ↦ Real.exp (-s * W x) :=
    hWc_ae.mono fun _ hx ↦ by dsimp only; rw [hx]
  have hWE_ae : (fun x ↦ Wc x * Real.exp (-s * Wc x)) =ᵐ[P]
      fun x ↦ W x * Real.exp (-s * W x) :=
    hWc_ae.mono fun _ hx ↦ by dsimp only; rw [hx]
  let g : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-s * Wc x)
  have hg_meas : Measurable g := (hWc_meas.const_mul (-s)).exp
  have hg_le_one : ∀ x, g x ≤ 1 := fun x ↦ Real.exp_le_one_iff.mpr (by nlinarith [hWc_nn x])
  obtain ⟨_, hglog_int⟩ := integrable_exp_neg_and_mul_log P hs hWc_meas hWc_nn hWc_le
  let m_loo : Fin n → (Fin n → ℝ) → ℝ :=
    fun k x ↦ (∑ j ∈ Finset.univ.erase k, unitClamp (x j)) / ((n : ℝ) - 1)
  let W_loo : Fin n → (Fin n → ℝ) → ℝ :=
    fun k x ↦ ∑ j ∈ Finset.univ.erase k, (unitClamp (x j) - m_loo k x) ^ 2
  let Δ : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ Wc x - W_loo k x
  have hW_loo_upd : ∀ (k : Fin n) (x : Fin n → ℝ) (y : ℝ),
      W_loo k (Function.update x k y) = W_loo k x := fun k x y ↦ by
    have hm : m_loo k (Function.update x k y) = m_loo k x := by
      dsimp only [m_loo]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    dsimp only [W_loo]; rw [hm]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hΔ_props : ∀ (k : Fin n) (x : Fin n → ℝ), 0 ≤ Δ k x ∧ Δ k x ≤ b ∧
      Δ k x = (n : ℝ) / ((n : ℝ) - 1) *
        (unitClamp (x k) - sampleMean (fun i ↦ unitClamp (x i))) ^ 2 := fun k x ↦ by
    obtain ⟨h1, h2⟩ := leaveOneOut_ss_identities hn (fun i ↦ unitClamp (x i)) k
    have hm_mem : m_loo k x ∈ Icc (0 : ℝ) 1 := by
      dsimp only [m_loo]
      refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ (unitClamp_mem_Icc (x j)).1) hn1_pos.le,
        (div_le_one hn1_pos).mpr ?_⟩
      calc ∑ j ∈ Finset.univ.erase k, unitClamp (x j)
          ≤ ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ (unitClamp_mem_Icc (x j)).2
        _ = (n : ℝ) - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n),
              Nat.cast_one]
    have hsq_le : (unitClamp (x k) - m_loo k x) ^ 2 ≤ 1 := by
      have habs : |unitClamp (x k) - m_loo k x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(unitClamp_mem_Icc (x k)).1, hm_mem.2],
          by linarith [(unitClamp_mem_Icc (x k)).2, hm_mem.1]⟩
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) habs
    refine ⟨?_, ?_, h2⟩
    · rw [show Δ k x = b * (unitClamp (x k) - m_loo k x) ^ 2 from h1]
      exact mul_nonneg hb_pos.le (sq_nonneg _)
    · rw [show Δ k x = b * (unitClamp (x k) - m_loo k x) ^ 2 from h1]; nlinarith
  have hsum_Δ : ∀ x, ∑ k : Fin n, Δ k x = (1 / b) * Wc x := fun x ↦ by
    calc ∑ k : Fin n, Δ k x
        = ∑ k : Fin n, ((n : ℝ) / ((n : ℝ) - 1) *
            (unitClamp (x k) - sampleMean (fun i ↦ unitClamp (x i))) ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ (hΔ_props k x).2.2
      _ = (n : ℝ) / ((n : ℝ) - 1) * Wc x := by rw [← Finset.mul_sum]
      _ = (1 / b) * Wc x := by dsimp only [b]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hΔ_meas : ∀ k : Fin n, Measurable (Δ k) := fun k ↦ by
    have hcm : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ unitClamp (x i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_unitClamp.comp (measurable_pi_apply i)
    have hmean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
    rw [show Δ k = fun x ↦ (n : ℝ) / ((n : ℝ) - 1) *
        (unitClamp (x k) - sampleMean (fun i ↦ unitClamp (x i))) ^ 2 from
      funext fun x ↦ (hΔ_props k x).2.2]
    exact measurable_const.mul
      (((measurable_unitClamp.comp (measurable_pi_apply k)).sub (hmean.comp hcm)).pow_const 2)
  have hterm_int : ∀ k : Fin n, Integrable (fun x ↦ g x * Δ k x) P := fun k ↦
    Integrable.of_bound (hg_meas.mul (hΔ_meas k)).aestronglyMeasurable b (ae_of_all _ fun x ↦ by
      change ‖g x * Δ k x‖ ≤ b
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_props k x).1)]
      calc g x * Δ k x ≤ 1 * b :=
            mul_le_mul (hg_le_one x) (hΔ_props k x).2.1 (hΔ_props k x).1 zero_le_one
        _ = b := one_mul b)
  have hslice_le : ∀ k : Fin n,
      ∫ x, ν.entropy (fun y ↦ g (Function.update x k y)) ∂P ≤
        (bennettPhi (s * b) / b) * ∫ x, g x * Δ k x ∂P := fun k ↦
    integral_entropy_update_exp_neg_le k hb_pos hs hWc_meas hWc_nn hWc_le (hW_loo_upd k)
      (hΔ_meas k) (fun x ↦ (hΔ_props k x).1) (fun x ↦ (hΔ_props k x).2.1)
  have hphi_bound : bennettPhi (s * b) / b ^ 2 ≤ bennettPhi s := by
    have h := bennettPhi_mul_le_div_sq_mul_bennettPhi (b := 1) (t := s) (x := b)
      zero_lt_one hs.le hb_le_one
    rw [one_pow, div_one, mul_one] at h
    exact (div_le_iff₀ (sq_pos_of_pos hb_pos)).mpr (by linarith)
  have hWE_nn : 0 ≤ ∫ x, Wc x * g x ∂P :=
    integral_nonneg fun x ↦ mul_nonneg (hWc_nn x) (Real.exp_nonneg _)
  rw [← Measure.entropy_congr_ae P hE_ae, ← integral_congr_ae hWE_ae]
  calc P.entropy g
      ≤ ∑ k : Fin n, ∫ x, ν.entropy (fun y ↦ g (Function.update x k y)) ∂P := by
        have h := TauCeti.entropy_pi_le_sum_integral (fun _ : Fin n ↦ ν)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hg_meas.aestronglyMeasurable hglog_int
        simp_rw [TauCeti.entropyAlong_def] at h
        exact h
    _ ≤ ∑ k : Fin n, (bennettPhi (s * b) / b) * ∫ x, g x * Δ k x ∂P :=
        Finset.sum_le_sum fun k _ ↦ hslice_le k
    _ = (bennettPhi (s * b) / b) * ∫ x, ∑ k : Fin n, g x * Δ k x ∂P := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun k _ ↦ hterm_int k]
    _ = (bennettPhi (s * b) / b ^ 2) * ∫ x, Wc x * g x ∂P := by
        simp_rw [← Finset.mul_sum, hsum_Δ, show ∀ x, g x * ((1 / b) * Wc x) =
          (1 / b) * (Wc x * g x) from fun _ ↦ by ring, integral_const_mul]
        field_simp [hb_pos.ne']
    _ ≤ bennettPhi s * ∫ x, Wc x * g x ∂P :=
        mul_le_mul_of_nonneg_right hphi_bound hWE_nn

private lemma log_integral_exp_neg_le_of_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M : ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P)
    {s : ℝ} (hs : 0 ≤ s) :
    Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤ -(1 - Real.exp (-s)) * ∫ ω, W ω ∂P := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  have hE_int : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * (-W ω))) P := fun u ↦
    integrable_exp_mul_of_mem_Icc (a := -M) (b := 0) (X := fun ω ↦ -W ω)
      hW_meas.neg.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨by linarith [hW_le ω], by linarith [hW_nn ω]⟩)
  let φ : ℝ → ℝ := fun u ↦ ∫ ω, Real.exp (-u * W ω) ∂P
  let F : ℝ → ℝ := fun u ↦ Real.log (φ u)
  have hφ_eq : ∀ u : ℝ, φ u = mgf (fun ω ↦ -W ω) P u := fun u ↦ by
    dsimp only [φ, mgf]; congr 1; ext ω; congr 1; ring
  have hφ_pos : ∀ u : ℝ, 0 < φ u := fun u ↦ by
    rw [hφ_eq]; exact integral_exp_pos (hE_int u)
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt F (-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) u := by
    intro u
    have hmem : u ∈ interior (integrableExpSet (fun ω ↦ -W ω) P) := by
      have huniv : integrableExpSet (fun ω ↦ -W ω) P = Set.univ := by
        ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]; exact hE_int t
      rw [huniv, interior_univ]; trivial
    have hd := (hasDerivAt_mgf hmem).log (by rw [← hφ_eq]; exact (hφ_pos u).ne')
    have hfn : (fun t ↦ Real.log (mgf (fun ω ↦ -W ω) P t)) = F :=
      funext fun t ↦ by dsimp only [F]; rw [hφ_eq]
    rw [hfn, ← hφ_eq] at hd
    have hnum : ∫ ω, (-W ω) * Real.exp (u * (-W ω)) ∂P =
        -(∫ ω, W ω * Real.exp (-u * W ω) ∂P) := by
      rw [← integral_neg]; congr 1; ext ω; ring_nf
    rwa [hnum] at hd
  let h : ℝ → ℝ := fun u ↦ F u / (1 - Real.exp (-u))
  have h1e_pos : ∀ u : ℝ, 0 < u → 0 < 1 - Real.exp (-u) := fun u hu ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have hden_deriv : ∀ u : ℝ,
      HasDerivAt (fun t ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    simpa only [neg_neg] using h1.const_sub 1
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt h
        (((-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) * (1 - Real.exp (-u)) -
          F u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u := fun u hu ↦
    (hF_deriv u).div (hden_deriv u) (h1e_pos u hu).ne'
  have hh_deriv_nonpos : ∀ u ∈ Ioi (0 : ℝ), deriv h u ≤ 0 := fun u hu ↦ by
    rw [(hh_deriv u hu).deriv]
    have hent_u := hent u hu
    rw [Measure.entropy_def] at hent_u
    simp_rw [show ∀ ω, Real.exp (-u * W ω) * Real.log (Real.exp (-u * W ω)) =
      (-u) * (W ω * Real.exp (-u * W ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
      integral_const_mul] at hent_u
    set I : ℝ := ∫ ω, W ω * Real.exp (-u * W ω) ∂P
    have hstep : (-I * (Real.exp u - 1)) - φ u * F u ≤ 0 := by
      rw [bennettPhi_def] at hent_u; linarith
    have hrew : (-(I / φ u) * (1 - Real.exp (-u)) - F u * Real.exp (-u)) /
          (1 - Real.exp (-u)) ^ 2 =
        Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u) /
          (φ u * (1 - Real.exp (-u)) ^ 2) := by
      have hexp : Real.exp (-u) * (Real.exp u - 1) = 1 - Real.exp (-u) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h1 : Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u) =
          -I * (1 - Real.exp (-u)) - φ u * F u * Real.exp (-u) := by
        calc Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u)
            = -I * (Real.exp (-u) * (Real.exp u - 1)) - φ u * F u * Real.exp (-u) := by ring
          _ = -I * (1 - Real.exp (-u)) - φ u * F u * Real.exp (-u) := by rw [hexp]
      rw [h1]; field_simp [(hφ_pos u).ne', (h1e_pos u hu).ne']
    rw [neg_div, hrew]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hstep)
      (mul_nonneg (hφ_pos u).le (sq_nonneg _))
  have hh_anti : AntitoneOn h (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ hh_deriv_nonpos u (interior_subset hu))
  have hF0 : F 0 = 0 := by simp [F, φ]
  have hF_d0 : HasDerivAt F (-(∫ ω, W ω ∂P)) 0 := by simpa [φ] using hF_deriv 0
  have hF_div : Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hF_d0).mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ hu ↦ ne_of_gt hu)).congr fun u ↦ by simp [slope_def_field, hF0]
  have hden_div : Tendsto (fun u ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa using hden_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hu ↦ ne_of_gt hu)).congr
      fun u ↦ by simp [slope_def_field]
  have hh_tend : Tendsto h (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) := by
    have hq := hF_div.div hden_div one_ne_zero
    rw [div_one] at hq
    refine hq.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
    change (F u / u) / ((1 - Real.exp (-u)) / u) = F u / (1 - Real.exp (-u))
    field_simp [hu.ne']
  have hhs_le : h s ≤ -(∫ ω, W ω ∂P) := ge_of_tendsto hh_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu ↦ hh_anti hu.1 hs_pos hu.2.le
  have hmul := mul_le_mul_of_nonneg_right hhs_le (h1e_pos s hs_pos).le
  dsimp only [h] at hmul
  rw [div_mul_cancel₀ _ (h1e_pos s hs_pos).ne'] at hmul
  linarith

private lemma tail_sqrt_sub_sqrt_of_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M t : ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω)
    (hW_le : ∀ ω, W ω ≤ M) (ht : 0 ≤ t)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P) :
    P.real {ω | t < √(∫ y, W y ∂P) - √(W ω)} ≤ Real.exp (-t ^ 2 / 2) := by
  set m : ℝ := ∫ y, W y ∂P
  have hm_nn : 0 ≤ m := integral_nonneg hW_nn
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hsub : {ω | t < √m - √(W ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← hm0,
        Real.sqrt_zero, zero_sub]
      linarith [Real.sqrt_nonneg (W ω)]
    rw [hsub, measureReal_empty]; exact Real.exp_nonneg _
  by_cases htm : √m < t
  · have hsub : {ω | t < √m - √(W ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith [Real.sqrt_nonneg (W ω)]
    rw [hsub, measureReal_empty]; exact Real.exp_nonneg _
  push Not at htm
  have hsub : {ω | t < √m - √(W ω)} ⊆ {ω | t * √m ≤ m - W ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq : W ω ≤ (√m - t) ^ 2 := by
      rw [← Real.sq_sqrt (hW_nn ω)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    nlinarith [Real.sq_sqrt hm_nn]
  set s : ℝ := t / √m
  have hs : 0 ≤ s := div_nonneg ht (Real.sqrt_nonneg _)
  have hint_exp : Integrable (fun ω ↦ Real.exp (s * (m - W ω))) P :=
    integrable_exp_mul_of_mem_Icc (a := m - M) (b := m)
      (measurable_const.sub hW_meas).aemeasurable
      (ae_of_all _ fun ω ↦ ⟨by linarith [hW_le ω], by linarith [hW_nn ω]⟩)
  have hlog := log_integral_exp_neg_le_of_entropy_le hW_meas hW_nn hW_le hent hs
  have hint_neg : Integrable (fun ω ↦ Real.exp (-s * W ω)) P :=
    integrable_exp_mul_of_mem_Icc (a := 0) (b := M) (t := -s) hW_meas.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨hW_nn ω, hW_le ω⟩)
  have hE_pos : 0 < ∫ ω, Real.exp (-s * W ω) ∂P := integral_exp_pos hint_neg
  have hmgf_le : mgf (fun ω ↦ m - W ω) P s ≤ Real.exp (s ^ 2 * m / 2) := by
    have h1 : ∫ ω, Real.exp (-s * W ω) ∂P ≤ Real.exp (-(1 - Real.exp (-s)) * m) := by
      rw [← Real.exp_log hE_pos]; exact Real.exp_le_exp.mpr hlog
    have hquad : Real.exp (-s) + s - 1 ≤ s ^ 2 / 2 := by
      let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) + u - 1)
      have hd : ∀ u : ℝ, HasDerivAt g (u + Real.exp (-u) - 1) u := fun u ↦ by
        have h1d : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
          simpa using ((hasDerivAt_id u).pow 2).div_const 2
        have h2d : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + x - 1) (-Real.exp (-u) + 1) u :=
          ((by simpa using (hasDerivAt_id u).neg.exp :
            HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u).add
            (hasDerivAt_id u)).sub_const 1
        exact (h1d.sub h2d).congr_deriv (by ring)
      have hmono : MonotoneOn g (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
          (fun u _ ↦ by rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)])
      have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
      dsimp only [g] at h0; norm_num at h0; linarith
    have heq : mgf (fun ω ↦ m - W ω) P s =
        Real.exp (s * m) * ∫ ω, Real.exp (-s * W ω) ∂P := by
      rw [mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    calc Real.exp (s * m) * ∫ ω, Real.exp (-s * W ω) ∂P
        ≤ Real.exp (s * m) * Real.exp (-(1 - Real.exp (-s)) * m) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Real.exp ((Real.exp (-s) + s - 1) * m) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (s ^ 2 * m / 2) := Real.exp_le_exp.mpr (by nlinarith)
  calc P.real {ω | t < √m - √(W ω)}
      ≤ P.real {ω | t * √m ≤ m - W ω} := measureReal_mono hsub
    _ ≤ Real.exp (-s * (t * √m)) * mgf (fun ω ↦ m - W ω) P s :=
        measure_ge_le_exp_mul_mgf (t * √m) hs hint_exp
    _ ≤ Real.exp (-s * (t * √m)) * Real.exp (s ^ 2 * m / 2) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1
        have hsqrt_ne : √m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        dsimp only [s]; field_simp [hsqrt_ne]; nlinarith [Real.sq_sqrt hm_nn]

private lemma measureReal_sqrt_variance_sub_unbiasedSampleStdDev_gt_unit {n : ℕ} (hn : 2 ≤ n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ ν).real
        {x | t < √(variance id ν) - unbiasedSampleStdDev x} ≤
      Real.exp (-((n : ℝ) - 1) * t ^ 2 / 2) := by
  set P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let W : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, (x i - sampleMean x) ^ 2
  let Wc : (Fin n → ℝ) → ℝ := fun x ↦ W (fun i ↦ unitClamp (x i))
  obtain ⟨hWc_meas, hWc_nn, hWc_le⟩ := clampedSS_props hn
  have hWc_ae : Wc =ᵐ[P] W := by
    have hcoord : ∀ i : Fin n, ∀ᵐ x ∂P, unitClamp (x i) = x i := fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae
        (hν.mono fun _ hy ↦ unitClamp_eq_of_mem_Icc hy)
    filter_upwards [(ae_all_iff (ι := Fin n)).mpr hcoord] with x hx
    change W (fun i ↦ unitClamp (x i)) = W x; congr 1; exact funext hx
  have hent_Wc : ∀ s : ℝ, 0 < s →
      P.entropy (fun x ↦ Real.exp (-s * Wc x)) ≤
        bennettPhi s * ∫ x, Wc x * Real.exp (-s * Wc x) ∂P := fun s hs ↦ by
    have hE_ae : (fun x ↦ Real.exp (-s * Wc x)) =ᵐ[P] fun x ↦ Real.exp (-s * W x) :=
      hWc_ae.mono fun _ hx ↦ by dsimp only; rw [hx]
    have hWE_ae : (fun x ↦ Wc x * Real.exp (-s * Wc x)) =ᵐ[P]
        fun x ↦ W x * Real.exp (-s * W x) :=
      hWc_ae.mono fun _ hx ↦ by dsimp only; rw [hx]
    rw [Measure.entropy_congr_ae P hE_ae, integral_congr_ae hWE_ae]
    exact entropy_exp_neg_ss_le hn hν hs
  have hEW : ∫ x, Wc x ∂P = ((n : ℝ) - 1) * variance id ν := by
    rw [integral_congr_ae hWc_ae]
    have hcoord_indep : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) P :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hcoord_ident : ∀ i : Fin n,
        IdentDistrib (fun x : Fin n → ℝ ↦ x i)
          (fun x : Fin n → ℝ ↦ x ⟨0, by omega⟩) P P :=
      fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply _).aemeasurable, by
        rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq,
          (measurePreserving_eval (fun _ : Fin n ↦ ν) ⟨0, by omega⟩).map_eq]⟩
    have hL2_id : MemLp (id : ℝ → ℝ) 2 ν :=
      MemLp.of_bound aestronglyMeasurable_id 1 (hν.mono fun y hy ↦ by
        rw [Real.norm_eq_abs, id_eq, abs_le]; exact ⟨by linarith [hy.1], hy.2⟩)
    have hL2_0 : MemLp (fun x : Fin n → ℝ ↦ x ⟨0, by omega⟩) 2 P :=
      hL2_id.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ ν) ⟨0, by omega⟩)
    have hunb := integral_unbiasedSampleVariance_eq_variance
      (hcard := by simpa using hn) ⟨0, by omega⟩ hcoord_indep hcoord_ident hL2_0
    have hvar_eq : variance (fun x : Fin n → ℝ ↦ x ⟨0, by omega⟩) P = variance id ν :=
      IdentDistrib.variance_eq ⟨(measurable_pi_apply _).aemeasurable, aemeasurable_id, by
        rw [Measure.map_id]
        exact (measurePreserving_eval (fun _ : Fin n ↦ ν) ⟨0, by omega⟩).map_eq⟩
    have hW_eq : ∀ x : Fin n → ℝ,
        W x = ((n : ℝ) - 1) * unbiasedSampleVariance x := fun x ↦ by
      rw [unbiasedSampleVariance_def, Fintype.card_fin, mul_div_cancel₀ _ hn1_pos.ne']
    simp_rw [hW_eq, integral_const_mul, hunb, hvar_eq]
  have htail := tail_sqrt_sub_sqrt_of_entropy_le hWc_meas hWc_nn hWc_le
    (t := √((n : ℝ) - 1) * t) (mul_nonneg (Real.sqrt_nonneg _) ht) hent_Wc
  have hae_set : P.real {x | t < √(variance id ν) - unbiasedSampleStdDev x} =
      P.real {x | √((n : ℝ) - 1) * t < √(∫ y, Wc y ∂P) - √(Wc x)} := by
    refine measureReal_congr ?_
    filter_upwards [hWc_ae] with x hx
    simp only [hEW, Real.sqrt_mul hn1_pos.le]
    have hWx : √(Wc x) = √((n : ℝ) - 1) * unbiasedSampleStdDev x := by
      rw [hx, unbiasedSampleStdDev_def, unbiasedSampleVariance_def, Fintype.card_fin,
        Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn1_pos).ne']
    rw [hWx, ← mul_sub, mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr hn1_pos)]
  rw [hae_set]
  refine htail.trans_eq ?_
  congr 1; rw [mul_pow, Real.sq_sqrt hn1_pos.le]; ring

/-- **Maurer--Pontil exponential lower-tail concentration for unbiased sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` with `a < b`, and every `t ≥ 0`,
`μ.real {ω | t < √(variance (Y i₀) μ) - unbiasedSampleStdDev (fun i ↦ Y i ω)} ≤
  exp (-((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2))`. -/
theorem measureReal_sqrt_variance_sub_unbiasedSampleStdDev_gt_le_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b t : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a < b)
    (ht : 0 ≤ t) (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | t < √(variance (Y i₀) μ) - unbiasedSampleStdDev (fun i ↦ Y i ω)} ≤
      Real.exp (-((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun y ↦ (y - a) / (b - a)
  have hφ_meas : Measurable φ := (measurable_id.sub measurable_const).div_const (b - a)
  let Z : ι → Ω → ℝ := fun i ω ↦ φ (Y i ω)
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (h_ident i).aemeasurable_fst
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ hφ_meas.comp_aemeasurable (hY_meas i)
  have hZ_indep : iIndepFun Z μ := h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z i₀) μ μ := fun i ↦ (h_ident i).comp hφ_meas
  let ν : Measure ℝ := μ.map (Z i₀)
  have : IsProbabilityMeasure ν :=
    ⟨by rw [show ν = μ.map (Z i₀) from rfl, Measure.map_apply_of_aemeasurable (hZ_meas i₀)
      MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_mem : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1 := by
    have hpre : ∀ᵐ ω ∂μ, Z i₀ ω ∈ Icc (0 : ℝ) 1 := h_mem.mono fun ω hω ↦
      ⟨div_nonneg (sub_nonneg.mpr hω.1) hba.le, (div_le_one hba).mpr (by linarith [hω.2])⟩
    exact (ae_map_iff (hZ_meas i₀) measurableSet_Icc).mpr hpre
  let n : ℕ := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let Φ : Ω → (Fin n → ℝ) := fun ω k ↦ Z (e k) ω
  have hΦ_meas : AEMeasurable Φ μ := aemeasurable_pi_iff.mpr fun k ↦ hZ_meas (e k)
  have hΦ_map : μ.map Φ = Measure.pi (fun _ : Fin n ↦ ν) := by
    have hind_e : iIndepFun (fun k : Fin n ↦ Z (e k)) μ := hZ_indep.precomp e.injective
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun k : Fin n ↦ hZ_meas (e k))).mp hind_e
    rw [hmap]
    exact congrArg Measure.pi (funext fun k ↦ (hZ_ident (e k)).map_eq)
  have hvar_Z : variance (Y i₀) μ = (b - a) ^ 2 * variance id ν := by
    have h1 : variance id ν = variance (Z i₀) μ :=
      IdentDistrib.variance_eq ⟨aemeasurable_id, hZ_meas i₀, by simp [ν]⟩
    rw [h1]
    have hZeq : Z i₀ = fun ω ↦ (b - a)⁻¹ * Y i₀ ω + (-(a / (b - a))) :=
      funext fun ω ↦ by dsimp only [Z, φ]; field_simp [hba.ne']; ring
    rw [hZeq, variance_add_const ((hY_meas i₀).aestronglyMeasurable.const_mul _),
      variance_const_mul]
    field_simp [hba.ne']
  have hstd_Z : ∀ ω, unbiasedSampleStdDev (fun i ↦ Y i ω) =
      (b - a) * unbiasedSampleStdDev (Φ ω) := fun ω ↦ by
    rw [show unbiasedSampleStdDev (Φ ω) = unbiasedSampleStdDev (fun i ↦ Z i ω) from
      unbiasedSampleStdDev_comp_equiv e (fun i ↦ Z i ω)]
    have hZeq : (fun i ↦ Z i ω) = fun i ↦ (b - a)⁻¹ * (Y i ω + (-a)) :=
      funext fun i ↦ by dsimp only [Z, φ]; field_simp [hba.ne']; ring
    rw [hZeq, unbiasedSampleStdDev_const_mul, unbiasedSampleStdDev_add_const,
      abs_of_pos (inv_pos.mpr hba), mul_inv_cancel_left₀ hba.ne']
  let S : Set (Fin n → ℝ) := {x | t / (b - a) < √(variance id ν) - unbiasedSampleStdDev x}
  have hset_eq : {ω | t < √(variance (Y i₀) μ) - unbiasedSampleStdDev (fun i ↦ Y i ω)} =
      Φ ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, hvar_Z, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hba.le, hstd_Z ω, ← mul_sub, div_lt_iff₀' hba]
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_unbiasedSampleStdDev)
  rw [hset_eq, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ_meas hS_meas,
    ← measureReal_def, hΦ_map]
  refine (measureReal_sqrt_variance_sub_unbiasedSampleStdDev_gt_unit hcard hν_mem
    (div_nonneg ht hba.le)).trans_eq ?_
  congr 1; field_simp [hba.ne']

/-- **Maurer--Pontil quantile lower-tail concentration for unbiased sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` (`a ≤ b`), and every confidence parameter `0 < δ ≤ 1`,
`μ.real {ω | unbiasedSampleStdDev (fun i ↦ Y i ω) +
    (b - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1)) <
      √(variance (Y i₀) μ)} ≤ δ`. -/
theorem measureReal_unbiasedSampleStdDev_add_lt_sqrt_variance_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | unbiasedSampleStdDev (fun i ↦ Y i ω) +
        (b - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1)) <
          √(variance (Y i₀) μ)} ≤ δ := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hconst : Y i₀ =ᵐ[μ] fun _ ↦ a := h_mem.mono fun ω hω ↦ le_antisymm hω.2 hω.1
    have hvar0 : variance (Y i₀) μ = 0 := by
      rw [variance_congr hconst,
        show (fun _ : Ω ↦ a) = (fun _ : Ω ↦ (0 : ℝ) + a) by ext; simp,
        variance_add_const aestronglyMeasurable_const]
      exact variance_zero μ
    have hsub : {ω | unbiasedSampleStdDev (fun i ↦ Y i ω) +
        (a - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1)) <
          √(variance (Y i₀) μ)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, sub_self,
        zero_mul, add_zero, hvar0, Real.sqrt_zero]
      exact unbiasedSampleStdDev_nonneg _
    rw [hsub, measureReal_empty]; exact hδ0.le
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  set t : ℝ := (b - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1))
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hab_lt.le) (Real.sqrt_nonneg _)
  have hset : {ω | unbiasedSampleStdDev (fun i ↦ Y i ω) + t < √(variance (Y i₀) μ)} =
      {ω | t < √(variance (Y i₀) μ) - unbiasedSampleStdDev (fun i ↦ Y i ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  refine (measureReal_sqrt_variance_sub_unbiasedSampleStdDev_gt_le_exp hcard i₀ hab_lt ht
    h_indep h_ident h_mem).trans_eq ?_
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hexp_eq : -((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2) =
      -Real.log (1 / δ) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn1_pos.ne', hba.ne']
  rw [hexp_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]

end SampleVarianceConcentration

/-! ### 3. Maurer--Pontil Empirical Bernstein Inequalities -/

section EmpiricalBernstein

private lemma empiricalBernstein_coeff_le {n : ℕ} (hn : 2 ≤ n) :
    2 / √((n : ℝ) * ((n : ℝ) - 1)) + 1 / (3 * (n : ℝ)) ≤ 7 / (3 * ((n : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrt : (n : ℝ) - 1 ≤ √((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [Real.le_sqrt hn1_pos.le (by positivity)]; nlinarith
  have h1 : 2 / √((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 / ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_left zero_le_two hn1_pos hsqrt
  have h2' : 1 / (3 * (n : ℝ)) ≤ 1 / (3 * ((n : ℝ) - 1)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  linarith [show 2 / ((n : ℝ) - 1) + 1 / (3 * ((n : ℝ) - 1)) = 7 / (3 * ((n : ℝ) - 1)) by
    field_simp [hn1_pos.ne']; ring]

/-- **Maurer--Pontil lower-tail empirical Bernstein inequality**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` (`a ≤ b`) and confidence parameter `0 < δ ≤ 1`,
`μ.real {ω | √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (2 / δ) /
    (Fintype.card ι : ℝ)) +
    7 * (b - a) * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
      ∫ y, Y i₀ y ∂μ - sampleMean (fun i ↦ Y i ω)} ≤ δ`. -/
theorem measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω |
        √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (2 / δ) /
            (Fintype.card ι : ℝ)) +
          7 * (b - a) * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
        (∫ y, Y i₀ y ∂μ) - sampleMean (fun i ↦ Y i ω)} ≤ δ := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  set m : ℝ := ∫ y, Y i₀ y ∂μ
  have hY_mem : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Icc a b := fun i ↦
    (h_ident i).symm.ae_mem_snd measurableSet_Icc h_mem
  have hY_L2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦
    MemLp.of_bound (h_ident i).aemeasurable_fst.aestronglyMeasurable (max |a| |b|)
      ((hY_mem i).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hω.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hω.2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = m := fun i ↦ (h_ident i).integral_eq
  have hm_mem : m ∈ Icc a b := by
    refine ⟨?_, ?_⟩
    · simpa [integral_const] using integral_mono_ae (integrable_const a)
        ((hY_L2 i₀).integrable one_le_two) (h_mem.mono fun _ hω ↦ hω.1)
    · simpa [integral_const] using integral_mono_ae ((hY_L2 i₀).integrable one_le_two)
        (integrable_const b) (h_mem.mono fun _ hω ↦ hω.2)
  let X : ι → Ω → ℝ := fun i ω ↦ (m - Y i ω) / (Fintype.card ι : ℝ)
  have hX_indep : iIndepFun X μ :=
    h_indep.comp (fun _ y ↦ (m - y) / (Fintype.card ι : ℝ))
      (fun _ ↦ (measurable_const.sub measurable_id).div_const _)
  set c_i : ℝ≥0 := ⟨(b - a) / (Fintype.card ι : ℝ), div_nonneg hba_nn hn_pos.le⟩
  set v_i : ℝ≥0 := ⟨variance (Y i₀) μ / (Fintype.card ι : ℝ) ^ 2,
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)⟩
  have hX_sg : ∀ i : ι, HasSubGammaMGF (X i) v_i (c_i / 3) μ := fun i ↦ by
    have hXi_L2 : MemLp (X i) 2 μ := by
      rw [show X i = fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * (m - Y i ω) from
        funext fun _ ↦ by dsimp only [X]; ring]
      exact ((memLp_const m).sub (hY_L2 i)).const_mul _
    have hXi_mean : μ[X i] = 0 := by
      dsimp only [X]
      rw [integral_div, integral_sub (integrable_const m) ((hY_L2 i).integrable one_le_two),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hY_mean i, sub_self, zero_div]
    have hXi_le : ∀ᵐ ω ∂μ, X i ω ≤ (c_i : ℝ) := (hY_mem i).mono fun ω hω ↦ by
      dsimp only [X, c_i]
      exact div_le_div_of_nonneg_right (by linarith [hm_mem.2, hω.1]) hn_pos.le
    have hsg := hasSubGammaMGF_of_memLp_of_ae_le hXi_L2 hXi_mean hXi_le
    have hv_eq : Real.toNNReal (∫ ω, X i ω ^ 2 ∂μ) = v_i := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
      change ∫ ω, ((m - Y i ω) / (Fintype.card ι : ℝ)) ^ 2 ∂μ =
        variance (Y i₀) μ / (Fintype.card ι : ℝ) ^ 2
      simp_rw [div_pow, integral_div]; congr 1
      rw [← (h_ident i).variance_eq, variance_eq_integral (h_ident i).aemeasurable_fst, hY_mean i]
      congr 1; ext ω; ring
    rwa [hv_eq] at hsg
  have hsum_sg := HasSubGammaMGF.sum_of_iIndepFun hX_indep (s := Finset.univ)
    (fun i _ ↦ hX_sg i)
  have hsum_eq : (fun ω ↦ ∑ i : ι, X i ω) =
      fun ω ↦ m - sampleMean (fun i ↦ Y i ω) := by
    ext ω; dsimp only [X]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_pos.ne', sampleMean_apply]
  rw [hsum_eq] at hsum_sg
  have hbern := hsum_sg.measureReal_gt_quantile_le (s := Real.log (2 / δ)) hlog_nn
  have hv_sum : ((∑ _i : ι, v_i : ℝ≥0) : ℝ) =
      variance (Y i₀) μ / (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    change (Fintype.card ι : ℝ) * (variance (Y i₀) μ / (Fintype.card ι : ℝ) ^ 2) = _
    field_simp [hn_pos.ne']
  have hc_sup : ((Finset.univ.sup (fun _ : ι ↦ c_i / 3) : ℝ≥0) : ℝ) =
      (b - a) / (3 * (Fintype.card ι : ℝ)) := by
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rw [Finset.sup_const Finset.univ_nonempty]
    change ((b - a) / (Fintype.card ι : ℝ)) / 3 = _; ring
  rw [hv_sum, hc_sup, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div] at hbern
  have hstd := measureReal_unbiasedSampleStdDev_add_lt_sqrt_variance_le hcard i₀ hab
    (half_pos hδ0) (by linarith) h_indep h_ident h_mem
  rw [show 1 / (δ / 2) = 2 / δ by field_simp [hδ0.ne']] at hstd
  let E₁ : Set Ω := {ω |
    √(2 * (variance (Y i₀) μ / (Fintype.card ι : ℝ)) * Real.log (2 / δ)) +
      (b - a) / (3 * (Fintype.card ι : ℝ)) * Real.log (2 / δ) <
      m - sampleMean (fun i ↦ Y i ω)}
  let E₂ : Set Ω := {ω |
    unbiasedSampleStdDev (fun i ↦ Y i ω) +
      (b - a) * √(2 * Real.log (2 / δ) / ((Fintype.card ι : ℝ) - 1)) <
      √(variance (Y i₀) μ)}
  have hsub : {ω |
      √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (2 / δ) /
          (Fintype.card ι : ℝ)) +
        7 * (b - a) * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
      m - sampleMean (fun i ↦ Y i ω)} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or, E₁, E₂, Set.mem_ofPred_eq, not_lt] at hnot
    obtain ⟨h1, h2'⟩ := hnot
    simp only [Set.mem_ofPred_eq] at hω
    have hcoeff := empiricalBernstein_coeff_le hcard
    have hsqrt_var : √(2 * (variance (Y i₀) μ / (Fintype.card ι : ℝ)) * Real.log (2 / δ)) =
        √(2 * Real.log (2 / δ) / (Fintype.card ι : ℝ)) * √(variance (Y i₀) μ) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hsqrt_emp : √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (2 / δ) /
          (Fintype.card ι : ℝ)) =
        √(2 * Real.log (2 / δ) / (Fintype.card ι : ℝ)) *
          unbiasedSampleStdDev (fun i ↦ Y i ω) := by
      rw [unbiasedSampleStdDev_def, ← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hprod_sqrt : √(2 * Real.log (2 / δ) / (Fintype.card ι : ℝ)) *
          √(2 * Real.log (2 / δ) / ((Fintype.card ι : ℝ) - 1)) =
        2 * Real.log (2 / δ) / √((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * Real.log (2 / δ) / (Fintype.card ι : ℝ) *
          (2 * Real.log (2 / δ) / ((Fintype.card ι : ℝ) - 1)) =
          (2 * Real.log (2 / δ)) ^ 2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) by
            field_simp [hn_pos.ne', hn1_pos.ne'],
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hmul2 := mul_le_mul_of_nonneg_left h2'
      (Real.sqrt_nonneg (2 * Real.log (2 / δ) / (Fintype.card ι : ℝ)))
    rw [mul_add, ← hsqrt_emp, ← hsqrt_var, mul_left_comm, hprod_sqrt] at hmul2
    have hcomb := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hba_nn hlog_nn)
    have halg1 : (b - a) * Real.log (2 / δ) *
          (2 / √((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) +
            1 / (3 * (Fintype.card ι : ℝ))) =
        (b - a) * (2 * Real.log (2 / δ) /
            √((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) +
          (b - a) / (3 * (Fintype.card ι : ℝ)) * Real.log (2 / δ) := by ring
    have halg2 : (b - a) * Real.log (2 / δ) * (7 / (3 * ((Fintype.card ι : ℝ) - 1))) =
        7 * (b - a) * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) := by ring
    rw [halg1, halg2] at hcomb
    linarith
  calc μ.real _
      ≤ μ.real (E₁ ∪ E₂) := measureReal_mono hsub
    _ ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ δ / 2 + δ / 2 := add_le_add hbern hstd
    _ = δ := add_halves δ

/-- **Maurer--Pontil upper-tail empirical Bernstein inequality**:
opposite one-sided empirical Bernstein bound for `sampleMean Y - ∫ Y i₀`. -/
theorem measureReal_sampleMean_sub_integral_gt_empiricalBernstein_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω |
        √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (2 / δ) /
            (Fintype.card ι : ℝ)) +
          7 * (b - a) * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
        sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ} ≤ δ := by
  have hneg := measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le
    (Y := fun i ω ↦ -Y i ω) (a := -b) (b := -a) hcard i₀ (neg_le_neg hab) hδ0 hδ1
    (h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
    (fun i ↦ (h_ident i).comp measurable_neg)
    (h_mem.mono fun ω hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
  refine hneg.trans_eq' ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, integral_neg]
  have hvar : unbiasedSampleVariance (fun i ↦ -Y i ω) =
      unbiasedSampleVariance (fun i ↦ Y i ω) := unbiasedSampleVariance_neg (fun i ↦ Y i ω)
  have hmean : sampleMean (fun i ↦ -Y i ω) = -sampleMean (fun i ↦ Y i ω) := by
    simpa only [neg_one_mul] using sampleMean_const_mul (-1 : ℝ) (fun i ↦ Y i ω)
  rw [hvar, hmean, show -a - -b = b - a by ring,
    show -(∫ y, Y i₀ y ∂μ) - -sampleMean (fun i ↦ Y i ω) =
      sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ by ring]

/-- **Maurer--Pontil two-sided empirical Bernstein inequality**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` (`a ≤ b`) and confidence parameter `0 < δ ≤ 1`,
`μ.real {ω | √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (4 / δ) /
    (Fintype.card ι : ℝ)) +
    7 * (b - a) * Real.log (4 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
      |sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ|} ≤ δ`. -/
theorem measureReal_abs_sampleMean_sub_integral_gt_empiricalBernstein_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω |
        √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (4 / δ) /
            (Fintype.card ι : ℝ)) +
          7 * (b - a) * Real.log (4 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
        |sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ|} ≤ δ := by
  have h1 := measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le hcard i₀ hab
    (half_pos hδ0) (by linarith) h_indep h_ident h_mem
  have h2 := measureReal_sampleMean_sub_integral_gt_empiricalBernstein_le hcard i₀ hab
    (half_pos hδ0) (by linarith) h_indep h_ident h_mem
  have h4 : 2 / (δ / 2) = 4 / δ := by field_simp [hδ0.ne']; norm_num
  rw [h4] at h1 h2
  set q : Ω → ℝ := fun ω ↦
    √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (4 / δ) /
        (Fintype.card ι : ℝ)) +
      7 * (b - a) * Real.log (4 / δ) / (3 * ((Fintype.card ι : ℝ) - 1))
  have hsub : {ω | q ω < |sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ|} ⊆
      {ω | q ω < sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ} ∪
        {ω | q ω < (∫ y, Y i₀ y ∂μ) - sampleMean (fun i ↦ Y i ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    rcases lt_abs.mp hω with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by linarith)
  calc μ.real _
      ≤ μ.real ({ω | q ω < sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ} ∪
          {ω | q ω < (∫ y, Y i₀ y ∂μ) - sampleMean (fun i ↦ Y i ω)}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | q ω < sampleMean (fun i ↦ Y i ω) - ∫ y, Y i₀ y ∂μ} +
          μ.real {ω | q ω < (∫ y, Y i₀ y ∂μ) - sampleMean (fun i ↦ Y i ω)} :=
        measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h2 h1
    _ = δ := add_halves δ

/-- **Essential-oscillation Maurer--Pontil empirical Bernstein inequality**:
when `Y i₀` is essentially bounded above and below with essential oscillation
`essSup (Y i₀) μ - essInf (Y i₀) μ ≤ B`, the Maurer--Pontil empirical Bernstein inequality
holds with `B` in place of `b - a`. -/
theorem measureReal_integral_sub_sampleMean_gt_empiricalBernstein_of_essOsc_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {B δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (hbdd_up : Filter.IsBoundedUnder (· ≤ ·) (ae μ) (Y i₀))
    (hbdd_lo : Filter.IsBoundedUnder (· ≥ ·) (ae μ) (Y i₀))
    (hosc : essSup (Y i₀) μ - essInf (Y i₀) μ ≤ B) :
    μ.real {ω |
        √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (2 / δ) /
            (Fintype.card ι : ℝ)) +
          7 * B * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
        (∫ y, Y i₀ y ∂μ) - sampleMean (fun i ↦ Y i ω)} ≤ δ := by
  have hae_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc (essInf (Y i₀) μ) (essSup (Y i₀) μ) :=
    (ae_essInf_le hbdd_lo).and (ae_le_essSup hbdd_up)
  have hle : essInf (Y i₀) μ ≤ essSup (Y i₀) μ := by
    obtain ⟨ω, h1, h2⟩ := hae_mem.exists
    exact h1.trans h2
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hbase :=
    measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le hcard i₀ hle hδ0 hδ1
      h_indep h_ident hae_mem
  refine (measureReal_mono fun ω hω ↦ ?_).trans hbase
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hterm : 7 * (essSup (Y i₀) μ - essInf (Y i₀) μ) * Real.log (2 / δ) /
        (3 * ((Fintype.card ι : ℝ) - 1)) ≤
      7 * B * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlog_nn) (by positivity)
  linarith

end EmpiricalBernstein

/-! ### 4. Domain-authentic `[Nontrivial]` witness -/

section Witnesses

/-- Active `[Nontrivial]` Rademacher product witness on `Fin 2 → ℝ` for the empirical Bernstein
inequality and unbiasedness of `unbiasedSampleVariance`: under
`Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)`, the coordinate projections
are i.i.d. in `[-1, 1]` with variance `1`, unbiased sample variance expectation `1`, and satisfy
Maurer--Pontil's empirical Bernstein bound at `δ = 1 / 2 < 1`. -/
theorem exists_nontrivial_empiricalBernstein_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Y : Fin 2 → Ω → ℝ),
      iIndepFun Y μ ∧ (∀ i, IdentDistrib (Y i) (Y 0) μ μ) ∧
      (∀ᵐ ω ∂μ, Y 0 ω ∈ Icc (-1 : ℝ) 1) ∧
      variance (Y 0) μ = 1 ∧
      ∫ ω, unbiasedSampleVariance (fun i ↦ Y i ω) ∂μ = 1 ∧
      μ.real {ω |
          √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (2 / (1 / 2 : ℝ)) /
              (Fintype.card (Fin 2) : ℝ)) +
            7 * ((1 : ℝ) - (-1)) * Real.log (2 / (1 / 2 : ℝ)) /
              (3 * ((Fintype.card (Fin 2) : ℝ) - 1)) <
          (∫ y, Y 0 y ∂μ) - sampleMean (fun i ↦ Y i ω)} ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < 1 := by
  let Q := TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ Q
  let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  have hind : iIndepFun Y P := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hident : ∀ i : Fin 2, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 2 ↦ Q) i).map_eq,
        (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).map_eq]⟩
  have hae_Q : ∀ᵐ y ∂Q, y ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := Q) (ε := id) Measure.map_id] with y hy
    rcases hy with rfl | rfl <;> constructor <;> norm_num
  have hmem : ∀ᵐ x ∂P, Y 0 x ∈ Icc (-1 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).quasiMeasurePreserving.ae hae_Q
  have hL2_0 : MemLp (Y 0) 2 P :=
    MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1 (hmem.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact hx)
  have hvar0 : variance (Y 0) P = 1 := by
    have hid : IdentDistrib (Y 0) id P Q :=
      ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, by
        rw [Measure.map_id]; exact (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).map_eq⟩
    rw [hid.variance_eq, TauCeti.Probability.variance_id_rademacherMeasure]
  have hunb : ∫ x, unbiasedSampleVariance (fun i ↦ Y i x) ∂P = 1 := by
    rw [integral_unbiasedSampleVariance_eq_variance (by simp) 0 hind hident hL2_0, hvar0]
  have htail := measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le
    (by simp) 0 (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hind hident hmem
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, inferInstance, Y,
    hind, hident, hmem, hvar0, hunb, htail, by norm_num⟩

end Witnesses

end ProbabilityTheory
