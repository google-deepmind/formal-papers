module

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Median-of-Means Estimator, Exponential Concentration, and Heavy-Tailed Moment Bounds

This module develops the Median-of-Means (MoM) estimator `ProbabilityTheory.medianOfMeans` on top
of `ProbabilityTheory.centralSampleMedian` (`PaperLib.Statistics.Nonparametric.SampleMedian`)
and `ProbabilityTheory.sampleMean` (`PaperLib.Statistics.Clustering.Standardization`), together
with its deterministic majority-deviation lemma, exponential Hoeffding concentration bound,
binomial union bound, and $L^1$ and $L^{1 + \delta}$ moment bounds under heavy-tailed block means.

## Main declarations

- `ProbabilityTheory.medianOfMeans`, `ProbabilityTheory.medianOfMeans_def`,
  `ProbabilityTheory.medianOfMeans_apply`: the Median-of-Means estimator of a `K`-by-`b` block
  array of real observations (`[NeZero K]`).
- `ProbabilityTheory.medianOfMeans_const`, `ProbabilityTheory.medianOfMeans_zero_right`,
  `ProbabilityTheory.medianOfMeans_comp_perm`, `ProbabilityTheory.medianOfMeans_mono`,
  `ProbabilityTheory.medianOfMeans_affine`, `ProbabilityTheory.medianOfMeans_add_const`,
  `ProbabilityTheory.medianOfMeans_smul`, `ProbabilityTheory.medianOfMeans_neg`,
  `ProbabilityTheory.le_medianOfMeans_of_forall_le`,
  `ProbabilityTheory.medianOfMeans_le_of_forall_le`,
  `ProbabilityTheory.measurable_sampleMean_fin`, `ProbabilityTheory.measurable_medianOfMeans`:
  structural equivariance, monotonicity, range bracketing, and Borel measurability.
- `ProbabilityTheory.lt_abs_centralSampleMedian_sub_imp_card_le`,
  `ProbabilityTheory.lt_abs_medianOfMeans_sub_imp_card_le`: deterministic majority-exceedance
  characterizations showing that deviation `t < |centralSampleMedian y - μ|` forces at least
  `⌈K / 2⌉` coordinates to deviate by more than `t`.
- `ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le`: exponential concentration
  `P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ Real.exp (-(K : ℝ) / 8)` for
  independent block means with individual exceedance probability at most `p₀ ≤ 1 / 4`.
- `ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow`,
  `ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_rpow`,
  `ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow_half`: binomial
  union bounds `2 ^ K * (min 1 p₀) ^ ((K + 1) / 2)`, `2 ^ K * (min 1 p₀) ^ ((K : ℝ) / 2)`, and
  `2 ^ K * (min 1 p₀) ^ (K / 2)`.
- `ProbabilityTheory.integrable_abs_medianOfMeans_sub`,
  `ProbabilityTheory.integrable_abs_medianOfMeans_sub_rpow`,
  `ProbabilityTheory.integral_abs_medianOfMeans_sub_le`,
  `ProbabilityTheory.integral_abs_medianOfMeans_sub_rpow_le`: $L^1$ and $L^{1 + \delta}$
  integrability and moment bounds for `K ≥ 4` under a uniform power-tail bound
  `P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)`.
- `ProbabilityTheory.exists_medianOfMeans_outlier_resistance`,
  `ProbabilityTheory.exists_nontrivial_medianOfMeans_bernoulli_witness`: `[Nontrivial]`
  deterministic outlier-resistance and active Bernoulli product-space witnesses.

## References

* Li Tuobang, *Robust estimations from distribution structures: III. Invariant Moments*,
  arXiv:2403.16039 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Definition and structural API of the Median-of-Means estimator -/

section MedianOfMeansDef

/-- The **Median-of-Means (MoM) estimator** of `K` blocks of size `b`, defined as the central
order-statistic sample median `ProbabilityTheory.centralSampleMedian` of the block sample means
`j ↦ ProbabilityTheory.sampleMean (x j)`. When `b = 0`, every block mean evaluates to `0` by
totalized division, so `medianOfMeans x = 0`. -/
noncomputable def medianOfMeans {K b : ℕ} [NeZero K] (x : Fin K → Fin b → ℝ) : ℝ :=
  centralSampleMedian (fun j ↦ sampleMean (x j))

/-- Unfolding lemma for `ProbabilityTheory.medianOfMeans`. -/
lemma medianOfMeans_def {K b : ℕ} [NeZero K] :
    (medianOfMeans : (Fin K → Fin b → ℝ) → ℝ) =
      fun x ↦ centralSampleMedian (fun j ↦ sampleMean (x j)) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.medianOfMeans`. -/
@[simp, grind =]
lemma medianOfMeans_apply {K b : ℕ} [NeZero K] (x : Fin K → Fin b → ℝ) :
    medianOfMeans x = centralSampleMedian (fun j ↦ sampleMean (x j)) :=
  rfl

/-- On nonempty blocks (`[NeZero K] [NeZero b]`), `ProbabilityTheory.medianOfMeans` preserves
constants. -/
lemma medianOfMeans_const {K b : ℕ} [NeZero K] [NeZero b] (c : ℝ) :
    medianOfMeans (fun (_ : Fin K) (_ : Fin b) ↦ c) = c := by
  rw [medianOfMeans_apply]
  have hmean : (fun _ : Fin K ↦ sampleMean (fun _ : Fin b ↦ c)) = fun _ ↦ c := by
    ext j
    exact sampleMean_const c
  rw [hmean, centralSampleMedian_const]

/-- When the block size is `b = 0`, every block mean is totalized to `0`, so
`ProbabilityTheory.medianOfMeans` vanishes identically. -/
lemma medianOfMeans_zero_right {K : ℕ} [NeZero K] (x : Fin K → Fin 0 → ℝ) :
    medianOfMeans x = 0 := by
  have hzero : (fun j : Fin K ↦ sampleMean (x j)) = fun _ ↦ 0 := by
    ext j
    exact sampleMean_of_isEmpty (x j)
  rw [medianOfMeans_apply, hzero, centralSampleMedian_const]

/-- Permuting the `K` blocks leaves `ProbabilityTheory.medianOfMeans` invariant. -/
lemma medianOfMeans_comp_perm {K b : ℕ} [NeZero K] (x : Fin K → Fin b → ℝ)
    (σ : Equiv.Perm (Fin K)) :
    medianOfMeans (x ∘ σ) = medianOfMeans x := by
  rw [medianOfMeans_apply, medianOfMeans_apply]
  exact centralSampleMedian_comp_perm (fun j ↦ sampleMean (x j)) σ

/-- Coordinatewise monotonicity of `ProbabilityTheory.medianOfMeans`. -/
theorem medianOfMeans_mono {K b : ℕ} [NeZero K] {x y : Fin K → Fin b → ℝ}
    (h : ∀ j i, x j i ≤ y j i) : medianOfMeans x ≤ medianOfMeans y := by
  rw [medianOfMeans_apply, medianOfMeans_apply]
  exact centralSampleMedian_mono fun j ↦ sampleMean_mono (h j)

/-- Positive affine equivariance of `ProbabilityTheory.medianOfMeans` on nonempty blocks
(`[NeZero K] [NeZero b]`): for `0 ≤ a` and `c ∈ ℝ`, applying `t ↦ a * t + c` entrywise transforms
`medianOfMeans` by `a * · + c`. -/
theorem medianOfMeans_affine {K b : ℕ} [NeZero K] [NeZero b] {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    (x : Fin K → Fin b → ℝ) :
    medianOfMeans (fun j i ↦ a * x j i + c) = a * medianOfMeans x + c := by
  have hmean : ∀ j : Fin K, sampleMean (fun i ↦ a * x j i + c) = a * sampleMean (x j) + c :=
    fun j ↦ by rw [sampleMean_add_const, sampleMean_const_mul]
  rw [medianOfMeans_apply, medianOfMeans_apply]
  simp_rw [hmean]
  exact centralSampleMedian_affine ha c (fun j ↦ sampleMean (x j))

/-- Translation equivariance of `ProbabilityTheory.medianOfMeans` on nonempty blocks. -/
theorem medianOfMeans_add_const {K b : ℕ} [NeZero K] [NeZero b] (x : Fin K → Fin b → ℝ) (c : ℝ) :
    medianOfMeans (fun j i ↦ x j i + c) = medianOfMeans x + c := by
  simpa using medianOfMeans_affine (zero_le_one (α := ℝ)) c x

/-- Positive homogeneity of `ProbabilityTheory.medianOfMeans` under nonnegative scaling (valid
for all block sizes `b`, including `b = 0`). -/
theorem medianOfMeans_smul {K b : ℕ} [NeZero K] {a : ℝ} (ha : 0 ≤ a) (x : Fin K → Fin b → ℝ) :
    medianOfMeans (fun j i ↦ a * x j i) = a * medianOfMeans x := by
  rw [medianOfMeans_apply, medianOfMeans_apply]
  simp_rw [sampleMean_const_mul]
  exact centralSampleMedian_smul ha (fun j ↦ sampleMean (x j))

/-- Sign antisymmetry of `ProbabilityTheory.medianOfMeans`. -/
theorem medianOfMeans_neg {K b : ℕ} [NeZero K] (x : Fin K → Fin b → ℝ) :
    medianOfMeans (-x) = -medianOfMeans x := by
  rw [medianOfMeans_apply, medianOfMeans_apply]
  have hneg : (fun j : Fin K ↦ sampleMean ((-x) j)) = -fun j : Fin K ↦ sampleMean (x j) := by
    ext j
    exact sampleMean_neg (x j)
  rw [hneg, centralSampleMedian_neg]

/-- Uniform lower bound for `ProbabilityTheory.medianOfMeans` on nonempty blocks. -/
theorem le_medianOfMeans_of_forall_le {K b : ℕ} [NeZero K] [NeZero b] {c : ℝ}
    {x : Fin K → Fin b → ℝ} (h : ∀ j i, c ≤ x j i) : c ≤ medianOfMeans x := by
  rw [← medianOfMeans_const (K := K) (b := b) c]
  exact medianOfMeans_mono h

/-- Uniform upper bound for `ProbabilityTheory.medianOfMeans` on nonempty blocks. -/
theorem medianOfMeans_le_of_forall_le {K b : ℕ} [NeZero K] [NeZero b] {c : ℝ}
    {x : Fin K → Fin b → ℝ} (h : ∀ j i, x j i ≤ c) : medianOfMeans x ≤ c := by
  rw [← medianOfMeans_const (K := K) (b := b) c]
  exact medianOfMeans_mono h

/-- Borel measurability of `ProbabilityTheory.sampleMean` on `Fin b → ℝ`. -/
@[fun_prop]
theorem measurable_sampleMean_fin {b : ℕ} : Measurable (sampleMean : (Fin b → ℝ) → ℝ) := by
  have hrepr : (sampleMean : (Fin b → ℝ) → ℝ) = fun x ↦ (∑ i : Fin b, x i) / (b : ℝ) := by
    ext x
    simp [sampleMean_apply, Fintype.card_fin]
  rw [hrepr]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const (b : ℝ)

/-- Borel measurability of `ProbabilityTheory.medianOfMeans` on `Fin K → Fin b → ℝ`. -/
@[fun_prop]
theorem measurable_medianOfMeans {K b : ℕ} [NeZero K] :
    Measurable (medianOfMeans : (Fin K → Fin b → ℝ) → ℝ) := by
  have hvec : Measurable (fun (x : Fin K → Fin b → ℝ) (j : Fin K) ↦ sampleMean (x j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_sampleMean_fin.comp (measurable_pi_apply j)
  change Measurable fun x : Fin K → Fin b → ℝ ↦ centralSampleMedian (fun j ↦ sampleMean (x j))
  exact measurable_centralSampleMedian.comp hvec

end MedianOfMeansDef

/-! ### Deterministic majority-deviation lemmas -/

section MajorityDeviation

private lemma half_succ_le_card_of_lt_centralSampleMedian
    {K : ℕ} [NeZero K] (y : Fin K → ℝ) (a : ℝ) (h : a < centralSampleMedian y) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ a < y j).card := by
  rw [centralSampleMedian_def] at h
  set k₁ : Fin K := ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩
  set k₂ : Fin K := ⟨K / 2, by have := NeZero.pos K; omega⟩
  have hk₁₂ : k₁ ≤ k₂ := by
    change (K - 1) / 2 ≤ K / 2
    omega
  have hord : TauCeti.orderStatistic k₁ y ≤ TauCeti.orderStatistic k₂ y := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort y hk₁₂
  have ha_lt : a < TauCeti.orderStatistic k₂ y := by linarith
  have hle_count : (Finset.univ.filter fun j : Fin K ↦ y j ≤ a).card ≤ K / 2 := by
    by_contra hgt
    push Not at hgt
    have hle : TauCeti.orderStatistic k₂ y ≤ a := (TauCeti.orderStatistic_le_iff k₂ y a).mpr hgt
    linarith
  have hcompl :
      (Finset.univ.filter fun j : Fin K ↦ y j ≤ a).card +
        (Finset.univ.filter fun j : Fin K ↦ a < y j).card = K := by
    have hnot : (Finset.univ.filter fun j : Fin K ↦ a < y j) =
        Finset.univ.filter fun j : Fin K ↦ ¬ y j ≤ a := by
      ext j
      simp [not_le]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun j : Fin K ↦ y j ≤ a)
  omega

/-- Sharp natural-number majority lemma: if `t < |centralSampleMedian y - μ|`, then at least
`(K + 1) / 2` (i.e., `⌈K / 2⌉`) coordinates `j : Fin K` satisfy `t < |y j - μ|`. -/
theorem half_succ_le_card_lt_abs_of_lt_abs_centralSampleMedian_sub
    {K : ℕ} [NeZero K] (y : Fin K → ℝ) (μ t : ℝ) (h : t < |centralSampleMedian y - μ|) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ t < |y j - μ|).card := by
  rcases lt_abs.mp h with hpos | hneg
  · have hmaj := half_succ_le_card_of_lt_centralSampleMedian y (μ + t) (by linarith)
    refine hmaj.trans (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le (by linarith) (le_abs_self (y j - μ))
  · have hmaj := half_succ_le_card_of_lt_centralSampleMedian (-y) (-μ + t) (by
      rw [centralSampleMedian_neg]
      linarith)
    refine hmaj.trans (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply] at hj ⊢
    exact lt_of_lt_of_le (by linarith) (neg_le_abs (y j - μ))

/-- Majority exceedance bound for `ProbabilityTheory.centralSampleMedian`: if
`t < |centralSampleMedian y - μ|`, then at least `K / 2` (in `ℝ`) coordinates `j : Fin K`
satisfy `t < |y j - μ|`. -/
theorem lt_abs_centralSampleMedian_sub_imp_card_le
    {K : ℕ} [NeZero K] (y : Fin K → ℝ) (μ t : ℝ) (h : t < |centralSampleMedian y - μ|) :
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin K ↦ t < |y j - μ|).card : ℝ) := by
  have hnat := half_succ_le_card_lt_abs_of_lt_abs_centralSampleMedian_sub y μ t h
  have hK : K ≤ 2 * ((K + 1) / 2) := by omega
  have hKr : (K : ℝ) ≤ 2 * ((Finset.univ.filter fun j : Fin K ↦ t < |y j - μ|).card : ℝ) := by
    exact_mod_cast hK.trans (Nat.mul_le_mul_left 2 hnat)
  linarith

/-- Majority exceedance bound for `ProbabilityTheory.medianOfMeans`: if
`t < |medianOfMeans x - μ|`, then at least `K / 2` (in `ℝ`) block means satisfy
`t < |sampleMean (x j) - μ|`. -/
theorem lt_abs_medianOfMeans_sub_imp_card_le
    {K b : ℕ} [NeZero K] (x : Fin K → Fin b → ℝ) (μ t : ℝ) (h : t < |medianOfMeans x - μ|) :
    (K : ℝ) / 2 ≤
      ((Finset.univ.filter fun j : Fin K ↦ t < |sampleMean (x j) - μ|).card : ℝ) := by
  rw [medianOfMeans_apply] at h
  exact lt_abs_centralSampleMedian_sub_imp_card_le (fun j ↦ sampleMean (x j)) μ t h

end MajorityDeviation

/-! ### Exponential concentration and binomial union bounds for Median-of-Means -/

section Concentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Lifting block-level independence `iIndepFun X P` to independence of block means
`j ↦ ω ↦ sampleMean (X j ω)`. -/
theorem iIndepFun.sampleMean {K b : ℕ} {X : Fin K → Ω → Fin b → ℝ} (hIndep : iIndepFun X P) :
    iIndepFun (fun j ω ↦ sampleMean (X j ω)) P :=
  hIndep.comp (fun _ ↦ ProbabilityTheory.sampleMean) (fun _ ↦ measurable_sampleMean_fin)

private lemma measurableSet_abs_sub_gt (μ t : ℝ) : MeasurableSet {y : ℝ | t < |y - μ|} :=
  (continuous_abs.comp (continuous_id.sub continuous_const)).isOpen_preimage _ isOpen_Ioi
    |>.measurableSet

private lemma aemeasurable_abs_medianOfMeans_sub {K b : ℕ} [NeZero K]
    {X : Fin K → Ω → Fin b → ℝ} (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (μ : ℝ) :
    AEMeasurable (fun ω ↦ |medianOfMeans (fun j ↦ X j ω) - μ|) P := by
  have hvec : AEMeasurable (fun ω (j : Fin K) ↦ sampleMean (X j ω)) P :=
    aemeasurable_pi_iff.mpr hMeas
  have hmed : AEMeasurable (fun ω ↦ medianOfMeans (fun j ↦ X j ω)) P := by
    change AEMeasurable (fun ω ↦ centralSampleMedian (fun j ↦ sampleMean (X j ω))) P
    exact measurable_centralSampleMedian.comp_aemeasurable hvec
  exact (continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp_aemeasurable
    hmed

/-- **Exponential concentration inequality for Median-of-Means**: if `X : Fin K → Ω → Fin b → ℝ`
(`K ≥ 1`) has mutually independent, a.e. measurable block means `j ↦ ω ↦ sampleMean (X j ω)`
under a probability measure `P`, and every block mean satisfies
`P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ p₀` with `p₀ ≤ 1 / 4`, then
`P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ Real.exp (-(K : ℝ) / 8)`. -/
theorem measureReal_lt_abs_medianOfMeans_sub_le [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ t p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ p₀)
    (hp₀_le : p₀ ≤ 1 / 4) :
    P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ Real.exp (-(K : ℝ) / 8) := by
  let g : ℝ → ℝ := fun y ↦ if t < |y - μ| then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_abs_sub_gt μ t) measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (sampleMean (X j ω))
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hMeas j)
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all P fun ω ↦ by
      dsimp only [Z, g]
      split_ifs <;> norm_num
  have hZ_int : ∀ j, ∫ ω, Z j ω ∂P ≤ p₀ := fun j ↦ by
    have hint_eq : ∫ ω, Z j ω ∂P = P.real {ω | t < |sampleMean (X j ω) - μ|} := by
      have hset_eq : Z j =
          {ω | t < |sampleMean (X j ω) - μ|}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
      have hnull : NullMeasurableSet {ω | t < |sampleMean (X j ω) - μ|} P :=
        (hMeas j).nullMeasurable (measurableSet_abs_sub_gt μ t)
      rw [hset_eq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_eq]
    exact hp₀ j
  let W : Fin K → Ω → ℝ := fun j ω ↦ Z j ω - P[Z j]
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun j ω ↦ (fun x : ℝ ↦ x - P[Z j]) (Z j ω)) P
    exact hZ_indep.comp (fun j (x : ℝ) ↦ x - P[Z j]) (fun _ ↦ measurable_id.sub measurable_const)
  have hW_subG : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (W j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (hZ_meas j) (hZ_Icc j)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsub : {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ⊆
      {ω | (K : ℝ) / 4 ≤ ∑ j : Fin K, W j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard := lt_abs_medianOfMeans_sub_imp_card_le (fun j ↦ X j ω) μ t hω
    have hsumZ : ((Finset.univ.filter fun j : Fin K ↦ t < |sampleMean (X j ω) - μ|).card : ℝ) =
        ∑ j : Fin K, Z j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Z, g]
      split_ifs <;> simp
    have hsum_int : ∑ j : Fin K, P[Z j] ≤ (K : ℝ) * (1 / 4) := by
      calc
        ∑ j : Fin K, P[Z j] ≤ ∑ _j : Fin K, p₀ := Finset.sum_le_sum fun j _ ↦ hZ_int j
        _ = (K : ℝ) * p₀ := by simp
        _ ≤ (K : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hp₀_le hK_pos.le
    have hsumW : ∑ j : Fin K, W j ω = ∑ j : Fin K, Z j ω - ∑ j : Fin K, P[Z j] := by
      simp only [W, Finset.sum_sub_distrib]
    linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.univ)
    (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)) hW_subG (ε := (K : ℝ) / 4) (by positivity)
  have hexp_eq : -((K : ℝ) / 4) ^ 2 /
      (2 * ((∑ _j : Fin K, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) = -(K : ℝ) / 8 := by
    have hconst : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      norm_num
    rw [NNReal.coe_sum]
    simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']
    ring
  rw [hexp_eq] at hhoeff
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff

/-- **Binomial union bound for Median-of-Means (sharp `(K + 1) / 2` exponent)**: under
independence of the block means, if
`∀ j, P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ p₀`, then
`P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ (2 : ℝ) ^ K * (min 1 p₀) ^ ((K + 1) / 2)`.
-/
theorem measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ t p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ p₀) :
    P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤
      (2 : ℝ) ^ K * (min 1 p₀) ^ ((K + 1) / 2) := by
  let E : Fin K → Set Ω := fun j ↦ {ω | t < |sampleMean (X j ω) - μ|}
  let m : ℕ := (K + 1) / 2
  let families : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard m
  have hsub : {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ⊆
      ⋃ s ∈ families, ⋂ j ∈ s, E j := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rw [medianOfMeans_apply] at hω
    have hcard := half_succ_le_card_lt_abs_of_lt_abs_centralSampleMedian_sub
      (fun j ↦ sampleMean (X j ω)) μ t hω
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
    refine Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
      Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    have hj' := Finset.mem_filter.mp (hs_sub hj)
    exact hj'.2
  have hE_mem : ∀ j : Fin K,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ sampleMean (X j ω)) inferInstance] (E j) :=
    fun j ↦ ⟨{y : ℝ | t < |y - μ|}, measurableSet_abs_sub_gt μ t, rfl⟩
  have hIndepSets : iIndepSets
      (fun j ↦ {s | MeasurableSet[MeasurableSpace.comap
        (fun ω ↦ sampleMean (X j ω)) inferInstance] s}) P :=
    hIndep.iIndepSets'
  have hE_bound : ∀ j, P.real (E j) ≤ min 1 p₀ := fun j ↦
    le_min measureReal_le_one (hp₀ j)
  have hmin_nn : 0 ≤ min 1 p₀ :=
    le_min zero_le_one (measureReal_nonneg.trans (hp₀ 0))
  have hinter_bound : ∀ s ∈ families, P.real (⋂ j ∈ s, E j) ≤ (min 1 p₀) ^ m := by
    intro s hs
    have hs_card : s.card = m := (Finset.mem_powersetCard.mp hs).2
    have hmeas_inter : P (⋂ j ∈ s, E j) = ∏ j ∈ s, P (E j) :=
      hIndepSets.meas_biInter s fun j _ ↦ hE_mem j
    have hreal_inter : P.real (⋂ j ∈ s, E j) = ∏ j ∈ s, P.real (E j) := by
      simp only [measureReal_def, hmeas_inter]
      exact ENNReal.toReal_prod s fun j ↦ P (E j)
    rw [hreal_inter]
    calc
      ∏ j ∈ s, P.real (E j)
        ≤ ∏ _j ∈ s, min 1 p₀ :=
          Finset.prod_le_prod₀ (fun j _ ↦ measureReal_nonneg) fun j _ ↦ hE_bound j
      _ = (min 1 p₀) ^ m := by simp [hs_card]
  have hunion := measureReal_biUnion_finset_le (μ := P) families (fun s ↦ ⋂ j ∈ s, E j)
  have hfam_card : (families.card : ℝ) ≤ (2 : ℝ) ^ K := by
    have hsub_pow : families ⊆ (Finset.univ : Finset (Fin K)).powerset :=
      fun s hs ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    have hnat_card : families.card ≤ 2 ^ K := by
      simpa [Finset.card_powerset, Fintype.card_fin] using Finset.card_le_card hsub_pow
    exact_mod_cast hnat_card
  calc
    P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|}
      ≤ P.real (⋃ s ∈ families, ⋂ j ∈ s, E j) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ s ∈ families, P.real (⋂ j ∈ s, E j) := hunion
    _ ≤ ∑ _s ∈ families, (min 1 p₀) ^ m := Finset.sum_le_sum hinter_bound
    _ = (families.card : ℝ) * (min 1 p₀) ^ m := by simp
    _ ≤ (2 : ℝ) ^ K * (min 1 p₀) ^ m :=
        mul_le_mul_of_nonneg_right hfam_card (pow_nonneg hmin_nn m)

/-- Real-exponent binomial union bound for Median-of-Means:
`P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ (2 : ℝ) ^ K * (min 1 p₀) ^ ((K : ℝ) / 2)`.
-/
theorem measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_rpow [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ t p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ p₀) :
    P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤
      (2 : ℝ) ^ K * (min 1 p₀) ^ ((K : ℝ) / 2) := by
  refine (measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow hIndep hp₀).trans ?_
  have hmin_nn : 0 ≤ min 1 p₀ := le_min zero_le_one (measureReal_nonneg.trans (hp₀ 0))
  have hmin_le1 : min 1 p₀ ≤ 1 := min_le_left 1 p₀
  have hK_pos : 0 < (K : ℝ) / 2 := by
    have : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
    linarith
  have hexp_le : (K : ℝ) / 2 ≤ (((K + 1) / 2 : ℕ) : ℝ) := by
    have hnat : K ≤ 2 * ((K + 1) / 2) := by omega
    have hr : (K : ℝ) ≤ 2 * (((K + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast]
  rcases hmin_nn.eq_or_lt with hzero | hpos
  · have hposK : 0 < K := NeZero.pos K
    have hm_ne : (((K + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hzero, Real.zero_rpow hm_ne, Real.zero_rpow hK_pos.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hmin_le1 hexp_le

/-- Natural-division binomial union bound for Median-of-Means:
`P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ (2 : ℝ) ^ K * (min 1 p₀) ^ (K / 2)`. -/
theorem measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow_half [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ t p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ p₀) :
    P.real {ω | t < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤
      (2 : ℝ) ^ K * (min 1 p₀) ^ (K / 2) := by
  refine (measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow hIndep hp₀).trans ?_
  have hmin_nn : 0 ≤ min 1 p₀ := le_min zero_le_one (measureReal_nonneg.trans (hp₀ 0))
  have hmin_le1 : min 1 p₀ ≤ 1 := min_le_left 1 p₀
  have hexp : K / 2 ≤ (K + 1) / 2 := by omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hmin_nn hmin_le1 hexp) (by positivity)

end Concentration

/-! ### Moment bounds ($L^1$ and $L^{1 + \delta}$) under power-tail block means -/

section MomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma lintegral_abs_medianOfMeans_sub_rpow_le_of_power_tail
    [IsProbabilityMeasure P] {K b : ℕ} [NeZero K] (hK : 4 ≤ K)
    {X : Fin K → Ω → Fin b → ℝ} {μ δ c p : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hp_pos : 0 < p)
    (hp_lt : p < (1 + δ) * ((K : ℝ) / 2))
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (htail : ∀ j, ∀ t : ℝ, 0 < t →
      P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)) :
    ∫⁻ ω, ENNReal.ofReal (|medianOfMeans (fun j ↦ X j ω) - μ| ^ p) ∂P ≤
      ENNReal.ofReal (((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - p) *
        ((4 * c) ^ (1 / (1 + δ))) ^ p) := by
  let Y : Ω → ℝ := fun ω ↦ |medianOfMeans (fun j ↦ X j ω) - μ|
  have hY_meas : AEMeasurable Y P := aemeasurable_abs_medianOfMeans_sub hMeas μ
  have hY_nn : 0 ≤ᵐ[P] Y := ae_of_all P fun ω ↦ abs_nonneg _
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul P hY_nn hY_meas hp_pos
  change ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P =
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))
    at hlayer
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hzero : ∀ t : ℝ, 0 < t → P {ω | t < Y ω} = 0 := fun t ht ↦ by
      have hreal : P.real {ω | t < Y ω} ≤ 0 := by
        have h := measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow hIndep
          (fun j ↦ by simpa using htail j t ht)
        have hmin : min (1 : ℝ) 0 = 0 := by norm_num
        have hmpos : 0 < (K + 1) / 2 := by omega
        change P.real {ω | t < Y ω} ≤ (2 : ℝ) ^ K * (min 1 0) ^ ((K + 1) / 2) at h
        simpa [hmin, zero_pow hmpos.ne'] using h
      have hreal0 : P.real {ω | t < Y ω} = 0 := le_antisymm hreal measureReal_nonneg
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
      exact hreal0.resolve_right (measure_ne_top P _)
    have hae : (fun t : ℝ ↦ P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) =ᵐ[
        volume.restrict (Set.Ioi 0)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [hzero t ht]
    rw [hlayer, lintegral_congr_ae hae]
    simp
  · let α : ℝ := (1 + δ) * ((K : ℝ) / 2)
    have hα_gt : p < α := hp_lt
    let T : ℝ := (4 * c) ^ (1 / (1 + δ))
    have h1d_pos : 0 < 1 + δ := by linarith
    have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
    have hT_pow : T ^ (1 + δ) = 4 * c := by
      dsimp only [T]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1d_pos.ne', Real.rpow_one]
    have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)) =
        (∫⁻ t in Set.Ioo (0 : ℝ) T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) +
          (∫⁻ t in Set.Ioi T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T :=
        (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
      rw [hunion, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
        restrict_Ioo_eq_restrict_Ioc]
    have hleft : ∫⁻ t in Set.Ioo (0 : ℝ) T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (T ^ p / p) := by
      calc
        ∫⁻ t in Set.Ioo (0 : ℝ) T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (t ^ (p - 1)) := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t _ ↦ ?_)
            calc
              P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))
                ≤ 1 * ENNReal.ofReal (t ^ (p - 1)) := by
                  gcongr
                  exact prob_le_one
              _ = ENNReal.ofReal (t ^ (p - 1)) := one_mul _
        _ = ENNReal.ofReal (T ^ p / p) := by
            have hIoo := TauCeti.lintegral_ofReal_rpow_Ioo (s := p - 1) (by linarith) hT_pos.le
            simpa [sub_add_cancel] using hIoo
    have htail_Y : ∀ t : ℝ, T < t → P.real {ω | t < Y ω} ≤ (T / t) ^ α := by
      intro t ht
      have ht_pos : 0 < t := hT_pos.trans ht
      have hunion_bd := measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_rpow hIndep
        (fun j ↦ htail j t ht_pos)
      have hmin_nn : 0 ≤ min 1 (c / t ^ (1 + δ)) := le_min zero_le_one (by positivity)
      have hmin_le : (min 1 (c / t ^ (1 + δ))) ^ ((K : ℝ) / 2) ≤
          (c / t ^ (1 + δ)) ^ ((K : ℝ) / 2) :=
        Real.rpow_le_rpow hmin_nn (min_le_right _ _) (by positivity)
      have h2K : (2 : ℝ) ^ K = (4 : ℝ) ^ ((K : ℝ) / 2) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
        congr 1
        ring
      calc
        P.real {ω | t < Y ω}
          ≤ (2 : ℝ) ^ K * (min 1 (c / t ^ (1 + δ))) ^ ((K : ℝ) / 2) := hunion_bd
        _ ≤ (2 : ℝ) ^ K * (c / t ^ (1 + δ)) ^ ((K : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = (4 : ℝ) ^ ((K : ℝ) / 2) * (c / t ^ (1 + δ)) ^ ((K : ℝ) / 2) := by rw [h2K]
        _ = (4 * c / t ^ (1 + δ)) ^ ((K : ℝ) / 2) := by
            rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_assoc']
        _ = ((T / t) ^ (1 + δ)) ^ ((K : ℝ) / 2) := by
            rw [← hT_pow, Real.div_rpow hT_pos.le ht_pos.le]
        _ = (T / t) ^ α := by rw [← Real.rpow_mul (by positivity)]
    have hright : ∫⁻ t in Set.Ioi T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (T ^ p / (α - p)) := by
      have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioi T)),
          P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
            ENNReal.ofReal (T ^ α) * ENNReal.ofReal (t ^ (p - 1 - α)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htT : T < t := ht
        have ht_pos : 0 < t := hT_pos.trans htT
        have hP_eq : P {ω | t < Y ω} = ENNReal.ofReal (P.real {ω | t < Y ω}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        have hP_le : P {ω | t < Y ω} ≤ ENNReal.ofReal ((T / t) ^ α) := by
          rw [hP_eq]
          exact ENNReal.ofReal_le_ofReal (htail_Y t htT)
        have hid : (T / t) ^ α * t ^ (p - 1) = T ^ α * t ^ (p - 1 - α) := by
          rw [Real.div_rpow hT_pos.le ht_pos.le, div_mul_eq_mul_div, mul_div_assoc]
          have hsub : t ^ (p - 1) / t ^ α = t ^ (p - 1 - α) :=
            (Real.rpow_sub ht_pos (p - 1) α).symm
          rw [hsub]
        calc
          P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))
            ≤ ENNReal.ofReal ((T / t) ^ α) * ENNReal.ofReal (t ^ (p - 1)) := by gcongr
          _ = ENNReal.ofReal ((T / t) ^ α * t ^ (p - 1)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal (T ^ α * t ^ (p - 1 - α)) := by rw [hid]
          _ = ENNReal.ofReal (T ^ α) * ENNReal.ofReal (t ^ (p - 1 - α)) :=
              ENNReal.ofReal_mul (by positivity)
      have hIoi := TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (s := p - 1 - α)
        (by linarith) hT_pos
      have hexp_eq : p - 1 - α + 1 = p - α := by ring
      have hneg_div : -T ^ (p - α) / (p - α) = T ^ (p - α) / (α - p) := by
        have hne1 : p - α ≠ 0 := by linarith
        have hne2 : α - p ≠ 0 := by linarith
        field_simp [hne1, hne2]
        ring
      have hprod_eq : T ^ α * (T ^ (p - α) / (α - p)) = T ^ p / (α - p) := by
        rw [mul_div_assoc', ← Real.rpow_add hT_pos]
        congr 2
        ring
      calc
        ∫⁻ t in Set.Ioi T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ∫⁻ t in Set.Ioi T, ENNReal.ofReal (T ^ α) * ENNReal.ofReal (t ^ (p - 1 - α)) :=
            lintegral_mono_ae hpt
        _ = ENNReal.ofReal (T ^ α) * ∫⁻ t in Set.Ioi T, ENNReal.ofReal (t ^ (p - 1 - α)) :=
            lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (T ^ α) * ENNReal.ofReal (T ^ (p - α) / (α - p)) := by
            rw [hIoi, hexp_eq, hneg_div]
        _ = ENNReal.ofReal (T ^ p / (α - p)) := by
            rw [← ENNReal.ofReal_mul (by positivity), hprod_eq]
    have hαp_pos : 0 < α - p := sub_pos.mpr hα_gt
    have hsum_bd :
        (∫⁻ t in Set.Ioo (0 : ℝ) T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) +
          (∫⁻ t in Set.Ioi T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) ≤
          ENNReal.ofReal (T ^ p / p + T ^ p / (α - p)) := by
      rw [ENNReal.ofReal_add (by positivity) (div_nonneg (by positivity) hαp_pos.le)]
      exact add_le_add hleft hright
    have halg : p * (T ^ p / p + T ^ p / (α - p)) = α / (α - p) * T ^ p := by
      field_simp [hp_pos.ne', hαp_pos.ne']
      ring
    calc
      ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P
        = ENNReal.ofReal p *
            ((∫⁻ t in Set.Ioo (0 : ℝ) T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) +
              (∫⁻ t in Set.Ioi T, P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)))) := by
          rw [hlayer, hsplit]
      _ ≤ ENNReal.ofReal p * ENNReal.ofReal (T ^ p / p + T ^ p / (α - p)) := by gcongr
      _ = ENNReal.ofReal (α / (α - p) * T ^ p) := by
          rw [← ENNReal.ofReal_mul hp_pos.le, halg]

private lemma integrable_and_integral_rpow_le_of_lintegral_le
    {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P) (hY_nn : 0 ≤ᵐ[P] Y) (p B : ℝ)
    (hB : 0 ≤ B)
    (hlint : ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ Y ω ^ p) P ∧ ∫ ω, Y ω ^ p ∂P ≤ B := by
  have hYp_meas : AEStronglyMeasurable (fun ω ↦ Y ω ^ p) P :=
    (hY_meas.pow_const p).aestronglyMeasurable
  have hYp_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω ^ p := hY_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p
  have hfin : HasFiniteIntegral (fun ω ↦ Y ω ^ p) P := by
    rw [hasFiniteIntegral_iff_ofReal hYp_nn]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ Y ω ^ p) P := ⟨hYp_meas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hYp_nn hYp_meas]
  exact ENNReal.toReal_le_of_le_ofReal hB hlint

/-- **$L^1$ integrability of Median-of-Means under power-tail block means**: for `K ≥ 4`,
independent a.e. measurable block means satisfying a uniform power-tail bound
`P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)` (`0 < δ`, `0 ≤ c`), the deviation
`|medianOfMeans (fun j ↦ X j ω) - μ|` is `P`-integrable. -/
theorem integrable_abs_medianOfMeans_sub [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] (hK : 4 ≤ K) {X : Fin K → Ω → Fin b → ℝ} {μ δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c)
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (htail : ∀ j, ∀ t : ℝ, 0 < t →
      P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)) :
    Integrable (fun ω ↦ |medianOfMeans (fun j ↦ X j ω) - μ|) P := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) / 2 := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1lt : (1 : ℝ) < (1 + δ) * ((K : ℝ) / 2) := by nlinarith
  have hlint := lintegral_abs_medianOfMeans_sub_rpow_le_of_power_tail hK hδ hc zero_lt_one h1lt
    hIndep hMeas htail
  let B : ℝ := ((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - 1) *
    ((4 * c) ^ (1 / (1 + δ))) ^ (1 : ℝ)
  have hres := integrable_and_integral_rpow_le_of_lintegral_le
    (aemeasurable_abs_medianOfMeans_sub hMeas μ) (ae_of_all P fun _ ↦ abs_nonneg _)
    1 B (by dsimp only [B]; positivity) hlint
  simpa only [Real.rpow_one] using hres.1

/-- **$L^{1 + \delta}$ integrability of Median-of-Means under power-tail block means**: for
`K ≥ 4`, independent a.e. measurable block means satisfying
`P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)` (`0 < δ`, `0 ≤ c`), the
`(1 + δ)`-th absolute deviation `|medianOfMeans (fun j ↦ X j ω) - μ| ^ (1 + δ)` is
`P`-integrable. -/
theorem integrable_abs_medianOfMeans_sub_rpow [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] (hK : 4 ≤ K) {X : Fin K → Ω → Fin b → ℝ} {μ δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c)
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (htail : ∀ j, ∀ t : ℝ, 0 < t →
      P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)) :
    Integrable (fun ω ↦ |medianOfMeans (fun j ↦ X j ω) - μ| ^ (1 + δ)) P := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) / 2 := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1d_lt : 1 + δ < (1 + δ) * ((K : ℝ) / 2) := by nlinarith
  have hlint := lintegral_abs_medianOfMeans_sub_rpow_le_of_power_tail hK hδ hc h1d_pos h1d_lt
    hIndep hMeas htail
  let B : ℝ := ((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - (1 + δ)) *
    ((4 * c) ^ (1 / (1 + δ))) ^ (1 + δ)
  have hres := integrable_and_integral_rpow_le_of_lintegral_le
    (aemeasurable_abs_medianOfMeans_sub hMeas μ) (ae_of_all P fun _ ↦ abs_nonneg _)
    (1 + δ) B (by dsimp only [B]; positivity) hlint
  exact hres.1

/-- **$L^1$ moment bound for Median-of-Means**: for `K ≥ 4`, independent a.e. measurable block
means satisfying the uniform power-tail bound
`P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)` (`0 < δ`, `0 ≤ c`),
`∫ ω, |medianOfMeans (fun j ↦ X j ω) - μ| ∂P ≤ 2 * (4 * c) ^ (1 / (1 + δ))`. -/
theorem integral_abs_medianOfMeans_sub_le [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] (hK : 4 ≤ K) {X : Fin K → Ω → Fin b → ℝ} {μ δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c)
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (htail : ∀ j, ∀ t : ℝ, 0 < t →
      P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)) :
    ∫ ω, |medianOfMeans (fun j ↦ X j ω) - μ| ∂P ≤ 2 * (4 * c) ^ (1 / (1 + δ)) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) / 2 := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1lt : (1 : ℝ) < (1 + δ) * ((K : ℝ) / 2) := by nlinarith
  have hlint := lintegral_abs_medianOfMeans_sub_rpow_le_of_power_tail hK hδ hc zero_lt_one h1lt
    hIndep hMeas htail
  let B : ℝ := ((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - 1) *
    ((4 * c) ^ (1 / (1 + δ))) ^ (1 : ℝ)
  have hres := integrable_and_integral_rpow_le_of_lintegral_le
    (aemeasurable_abs_medianOfMeans_sub hMeas μ) (ae_of_all P fun _ ↦ abs_nonneg _)
    1 B (by dsimp only [B]; positivity) hlint
  have hsharp : ∫ ω, |medianOfMeans (fun j ↦ X j ω) - μ| ∂P ≤ B := by
    simpa [Real.rpow_one] using hres.2
  have hpref : ((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hB_le : B ≤ 2 * (4 * c) ^ (1 / (1 + δ)) := by
    dsimp only [B]
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg (by positivity) _)
  exact hsharp.trans hB_le

/-- **$L^{1 + \delta}$ moment bound for Median-of-Means**: for `K ≥ 4`, independent a.e.
measurable block means satisfying the uniform power-tail bound
`P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)` (`0 < δ`, `0 ≤ c`),
`∫ ω, |medianOfMeans (fun j ↦ X j ω) - μ| ^ (1 + δ) ∂P ≤ 8 * c`. -/
theorem integral_abs_medianOfMeans_sub_rpow_le [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] (hK : 4 ≤ K) {X : Fin K → Ω → Fin b → ℝ} {μ δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c)
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (htail : ∀ j, ∀ t : ℝ, 0 < t →
      P.real {ω | t < |sampleMean (X j ω) - μ|} ≤ c / t ^ (1 + δ)) :
    ∫ ω, |medianOfMeans (fun j ↦ X j ω) - μ| ^ (1 + δ) ∂P ≤ 8 * c := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) / 2 := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1d_lt : 1 + δ < (1 + δ) * ((K : ℝ) / 2) := by nlinarith
  have hlint := lintegral_abs_medianOfMeans_sub_rpow_le_of_power_tail hK hδ hc h1d_pos h1d_lt
    hIndep hMeas htail
  let B : ℝ := ((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - (1 + δ)) *
    ((4 * c) ^ (1 / (1 + δ))) ^ (1 + δ)
  have hres := integrable_and_integral_rpow_le_of_lintegral_le
    (aemeasurable_abs_medianOfMeans_sub hMeas μ) (ae_of_all P fun _ ↦ abs_nonneg _)
    (1 + δ) B (by dsimp only [B]; positivity) hlint
  have hT_pow : ((4 * c) ^ (1 / (1 + δ))) ^ (1 + δ) = 4 * c := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1d_pos.ne', Real.rpow_one]
  have hpref : ((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - (1 + δ)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : (1 + δ) * ((K : ℝ) / 2) - (1 + δ) = (1 + δ) * ((K : ℝ) / 2 - 1) := by ring
    nlinarith
  calc
    ∫ ω, |medianOfMeans (fun j ↦ X j ω) - μ| ^ (1 + δ) ∂P
      ≤ B := hres.2
    _ = ((1 + δ) * ((K : ℝ) / 2)) / ((1 + δ) * ((K : ℝ) / 2) - (1 + δ)) * (4 * c) := by
        dsimp only [B]; rw [hT_pow]
    _ ≤ 2 * (4 * c) := mul_le_mul_of_nonneg_right hpref (by positivity)
    _ = 8 * c := by ring

end MomentBounds

/-! ### `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

private lemma centralSampleMedian_fin3_eq_mid {x : Fin 3 → ℝ} {v : ℝ}
    {i j : Fin 3} (hij : i ≠ j) (hi : x i ≤ v) (hj : x j ≤ v)
    {k : Fin 3} (hk : ∀ l : Fin 3, x l < v → l = k) :
    centralSampleMedian x = v := by
  rw [centralSampleMedian_two_mul_add_one 1 x]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun l : Fin 3 ↦ x l ≤ v := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [hi, hj]
    have hcard : 2 ≤ Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l ≤ v) := by
      simpa [Finset.card_pair hij] using Finset.card_le_card hsub
    exact lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hcard
  · refine not_lt.mp fun h ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at h
    have hsub : (Finset.univ.filter fun l : Fin 3 ↦ x l < v) ⊆ {k} := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [hk l hl]
    have hcard : Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l < v) ≤ 1 := by
      simpa using Finset.card_le_card hsub
    exact not_lt_of_ge hcard h

/-- **Deterministic outlier-resistance and majority-breakdown witness on `Fin 3 → Fin 2 → ℝ`**:
on `[Nontrivial (Fin 3 → Fin 2 → ℝ)]`, corrupting a single block to `![0, 100]` keeps
`medianOfMeans x = 0` while the global mean of block means exceeds `1`, whereas corrupting two
blocks to `![0, 6]` shifts `medianOfMeans y = 3 ≠ 0`, witnessing sharpness of the strict majority
condition in `lt_abs_medianOfMeans_sub_imp_card_le`. -/
theorem exists_medianOfMeans_outlier_resistance :
    Nontrivial (Fin 3 → Fin 2 → ℝ) ∧
      ∃ x y : Fin 3 → Fin 2 → ℝ,
        medianOfMeans x = 0 ∧
        1 < sampleMean (fun j ↦ sampleMean (x j)) ∧
        medianOfMeans y = 3 ∧
        (Finset.univ.filter fun j : Fin 3 ↦ 1 < |sampleMean (y j) - 0|).card = 2 := by
  let x : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 0], ![0, 100]]
  let y : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 6], ![0, 6]]
  have hx_means : (fun j : Fin 3 ↦ sampleMean (x j)) = ![0, 0, 50] := by
    ext j
    fin_cases j <;> simp [x, sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num
  have hy_means : (fun j : Fin 3 ↦ sampleMean (y j)) = ![0, 3, 3] := by
    ext j
    fin_cases j <;> simp [y, sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin] <;> norm_num
  have hx_med : medianOfMeans x = 0 := by
    rw [medianOfMeans_apply, hx_means]
    exact centralSampleMedian_fin3_eq_mid (i := 0) (j := 1) (k := 0) (by decide)
      (by norm_num) (by norm_num) fun l hl ↦ by fin_cases l <;> norm_num at hl
  have hx_mean : 1 < sampleMean (fun j ↦ sampleMean (x j)) := by
    rw [hx_means, sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num
  have hy_med : medianOfMeans y = 3 := by
    rw [medianOfMeans_apply, hy_means]
    exact centralSampleMedian_fin3_eq_mid (i := 1) (j := 2) (k := 0) (by decide)
      (by norm_num) (by norm_num) fun l hl ↦ by
        fin_cases l
        · rfl
        · norm_num at hl
        · norm_num at hl
  have hy_card : (Finset.univ.filter fun j : Fin 3 ↦ 1 < |sampleMean (y j) - 0|).card = 2 := by
    have hflt : (Finset.univ.filter fun j : Fin 3 ↦ 1 < |sampleMean (y j) - 0|) = {1, 2} := by
      ext j
      have hj : sampleMean (y j) = (![0, 3, 3] : Fin 3 → ℝ) j := congrFun hy_means j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hj]
      fin_cases j <;> simp
    rw [hflt]
    decide
  exact ⟨inferInstance, x, y, hx_med, hx_mean, hy_med, hy_card⟩

/-- **Active `[Nontrivial]` Bernoulli product-space witness**: on `Ω = Fin 4 → ℕ` equipped with
`P = Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, 1 / 8)` and unit-size blocks `X j ω _ = (ω j : ℝ)`,
all hypotheses of the exponential concentration bound (`t = 1 / 4`, `p₀ = 1 / 8 ≤ 1 / 4`), binomial
union bound, and $L^1$ and $L^2$ (`δ = 1`, `c = 1 / 8`) moment bounds hold simultaneously with
strictly positive exceedance probability and strictly positive moments. -/
theorem exists_nontrivial_medianOfMeans_bernoulli_witness :
    ∃ p : unitInterval,
      let P : Measure (Fin 4 → ℕ) := Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, p)
      let X : Fin 4 → (Fin 4 → ℕ) → Fin 1 → ℝ := fun j ω _ ↦ (ω j : ℝ)
      Nontrivial (Fin 4 → ℕ) ∧
        IsProbabilityMeasure P ∧
        (p : ℝ) = 1 / 8 ∧
        iIndepFun (fun j ω ↦ sampleMean (X j ω)) P ∧
        (∀ j, P.real {ω | 1 / 4 < |sampleMean (X j ω) - 0|} = 1 / 8) ∧
        (∀ j, ∀ t : ℝ, 0 < t →
          P.real {ω | t < |sampleMean (X j ω) - 0|} ≤ (1 / 8) / t ^ (1 + 1 : ℝ)) ∧
        0 < P.real {ω | 1 / 4 < |medianOfMeans (fun j ↦ X j ω) - 0|} ∧
        P.real {ω | 1 / 4 < |medianOfMeans (fun j ↦ X j ω) - 0|} ≤ Real.exp (-(4 : ℝ) / 8) ∧
        P.real {ω | 1 / 4 < |medianOfMeans (fun j ↦ X j ω) - 0|} ≤
          (2 : ℝ) ^ 4 * (min 1 (1 / 8 : ℝ)) ^ ((4 + 1) / 2) ∧
        0 < ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ∂P ∧
        ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ∂P ≤ 2 * (4 * (1 / 8 : ℝ)) ^ (1 / (1 + 1 : ℝ)) ∧
        0 < ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ^ (1 + 1 : ℝ) ∂P ∧
        ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ^ (1 + 1 : ℝ) ∂P ≤ 8 * (1 / 8 : ℝ) := by
  let p : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let P : Measure (Fin 4 → ℕ) := Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, p)
  let X : Fin 4 → (Fin 4 → ℕ) → Fin 1 → ℝ := fun j ω _ ↦ (ω j : ℝ)
  have hp_val : (p : ℝ) = 1 / 8 := rfl
  have : IsProbabilityMeasure P := inferInstance
  have hmean_eq : ∀ j ω, sampleMean (X j ω) = (ω j : ℝ) := fun j ω ↦ by
    simp [X, sampleMean_apply]
  have hindep_nat : iIndepFun (fun (j : Fin 4) (ω : Fin 4 → ℕ) ↦ ω j) P :=
    iIndepFun_eval_pi_bernoulliMeasure (Fin 4) p
  have hindep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P := by
    simpa [hmean_eq, Function.comp_def] using
      hindep_nat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P := fun j ↦ by
    simp_rw [hmean_eq]
    exact (Measurable.of_discrete.comp (measurable_pi_apply j)).aemeasurable
  have hlaw : ∀ j : Fin 4, HasLaw (fun ω : Fin 4 → ℕ ↦ ω j) Ber((1 : ℕ), 0, p) P :=
    hasLaw_eval_pi_bernoulliMeasure p
  have hae_01 : ∀ j : Fin 4, ∀ᵐ ω ∂P, ω j = 0 ∨ ω j = 1 := fun j ↦ by
    rw [(hlaw j).ae_iff (Measurable.of_discrete : Measurable fun n : ℕ ↦ n = 0 ∨ n = 1)]
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (x := (1 : ℕ)) (y := (0 : ℕ)) p
      MeasurableSet.of_discrete (by simp) (by simp)
  have hcoord_eq : ∀ j, P.real {ω | 1 / 4 < |sampleMean (X j ω) - 0|} = 1 / 8 := fun j ↦ by
    have hset : {ω : Fin 4 → ℕ | 1 / 4 < |sampleMean (X j ω) - 0|} =ᵐ[P]
        {ω : Fin 4 → ℕ | ω j = 1} := by
      filter_upwards [hae_01 j] with ω hω
      simp only [hmean_eq, sub_zero]
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1]; norm_num
    rw [measureReal_congr hset, measureReal_eq_one_of_hasLaw_bernoulliMeasure (hlaw j), hp_val]
  have htail : ∀ j, ∀ t : ℝ, 0 < t →
      P.real {ω | t < |sampleMean (X j ω) - 0|} ≤ (1 / 8) / t ^ (1 + 1 : ℝ) := fun j t ht ↦ by
    have h11 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h11, Real.rpow_two]
    by_cases ht1 : t < 1
    · have hsub : {ω : Fin 4 → ℕ | t < |sampleMean (X j ω) - 0|} ≤ᵐ[P]
          {ω : Fin 4 → ℕ | ω j = 1} := by
        filter_upwards [hae_01 j] with ω hω hlt
        simp only [hmean_eq, sub_zero] at hlt ⊢
        rcases hω with h0 | h1
        · rw [h0] at hlt; simp at hlt; linarith
        · exact h1
      have hm1 : P.real {ω | t < |sampleMean (X j ω) - 0|} ≤ 1 / 8 := by
        have hm_enn : P {ω : Fin 4 → ℕ | t < |sampleMean (X j ω) - 0|} ≤
            P {ω : Fin 4 → ℕ | ω j = 1} := measure_mono_ae hsub
        have hm_real : P.real {ω | t < |sampleMean (X j ω) - 0|} ≤ P.real {ω | ω j = 1} := by
          simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top P _) hm_enn
        rwa [measureReal_eq_one_of_hasLaw_bernoulliMeasure (hlaw j), hp_val] at hm_real
      have ht2 : t ^ 2 < 1 := by nlinarith
      have hdiv_ge : (1 / 8 : ℝ) ≤ (1 / 8) / t ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ht)]
        nlinarith
      exact hm1.trans hdiv_ge
    · push Not at ht1
      have hnull : P {ω : Fin 4 → ℕ | t < |sampleMean (X j ω) - 0|} = 0 := by
        refine measure_mono_null_ae ?_ (ae_iff.mp (hae_01 j))
        filter_upwards [hae_01 j] with ω hω hlt
        simp only [hmean_eq, sub_zero] at hlt
        rcases hω with h0 | h1
        · rw [h0] at hlt; simp at hlt; linarith
        · rw [h1] at hlt; simp at hlt; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      positivity
  let ω₁ : Fin 4 → ℕ := fun _ ↦ 1
  have hP_ω₁_pos : 0 < P.real {ω₁} := by
    have hpi : P {ω₁} = ∏ j : Fin 4, Ber((1 : ℕ), 0, p) {ω₁ j} := by
      simp [P]
    have hBer1 : Ber((1 : ℕ), 0, p).real {1} = 1 / 8 := by
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem (x := (1 : ℕ)) (y := (0 : ℕ)) p
        (measurableSet_singleton 1) rfl (by simp), hp_val]
    have hmeas_eq : P.real {ω₁} = ∏ j : Fin 4, Ber((1 : ℕ), 0, p).real {ω₁ j} := by
      rw [measureReal_def, hpi, ENNReal.toReal_prod]
      rfl
    rw [hmeas_eq]
    simp only [ω₁, hBer1, Finset.prod_const, Finset.card_fin]
    positivity
  have hMoM_ω₁ : medianOfMeans (fun j ↦ X j ω₁) = 1 := by
    have hconst : (fun j : Fin 4 ↦ sampleMean (X j ω₁)) = fun _ ↦ 1 := by
      ext j
      rw [hmean_eq]
      simp [ω₁]
    rw [medianOfMeans_apply, hconst, centralSampleMedian_const]
  have htail_pos : 0 < P.real {ω | 1 / 4 < |medianOfMeans (fun j ↦ X j ω) - 0|} := by
    refine hP_ω₁_pos.trans_le (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
    rcases Set.mem_singleton_iff.mp hω with rfl
    simp only [Set.mem_ofPred_eq, hMoM_ω₁, sub_zero]
    norm_num
  have hL1_int : Integrable (fun ω ↦ |medianOfMeans (fun j ↦ X j ω) - 0|) P :=
    integrable_abs_medianOfMeans_sub (le_refl 4) zero_lt_one (by norm_num) hindep hmeas htail
  have hL1_pos : 0 < ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ∂P := by
    have hmono : ∫ ω in ({ω₁} : Set (Fin 4 → ℕ)), |medianOfMeans (fun j ↦ X j ω) - 0| ∂P ≤
        ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ∂P :=
      setIntegral_le_integral hL1_int (ae_of_all P fun _ ↦ abs_nonneg _)
    have hsing : ∫ ω in ({ω₁} : Set (Fin 4 → ℕ)), |medianOfMeans (fun j ↦ X j ω) - 0| ∂P =
        P.real {ω₁} := by
      rw [integral_singleton]
      simp only [hMoM_ω₁, sub_zero, abs_one, smul_eq_mul, mul_one, measureReal_def]
    linarith
  have hL2_int : Integrable (fun ω ↦ |medianOfMeans (fun j ↦ X j ω) - 0| ^ (1 + 1 : ℝ)) P :=
    integrable_abs_medianOfMeans_sub_rpow (le_refl 4) zero_lt_one (by norm_num) hindep hmeas htail
  have hL2_pos : 0 < ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ^ (1 + 1 : ℝ) ∂P := by
    have hmono :
        ∫ ω in ({ω₁} : Set (Fin 4 → ℕ)), |medianOfMeans (fun j ↦ X j ω) - 0| ^ (1 + 1 : ℝ) ∂P ≤
          ∫ ω, |medianOfMeans (fun j ↦ X j ω) - 0| ^ (1 + 1 : ℝ) ∂P :=
      setIntegral_le_integral hL2_int (ae_of_all P fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hsing :
        ∫ ω in ({ω₁} : Set (Fin 4 → ℕ)), |medianOfMeans (fun j ↦ X j ω) - 0| ^ (1 + 1 : ℝ) ∂P =
          P.real {ω₁} := by
      rw [integral_singleton]
      simp only [hMoM_ω₁, sub_zero, abs_one, Real.one_rpow, smul_eq_mul, mul_one, measureReal_def]
    linarith
  refine ⟨p, inferInstance, inferInstance, hp_val, hindep, hcoord_eq, htail, htail_pos, ?_, ?_,
    hL1_pos, ?_, hL2_pos, ?_⟩
  · exact measureReal_lt_abs_medianOfMeans_sub_le hindep hmeas
      (fun j ↦ (hcoord_eq j).le) (by norm_num)
  · exact measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_pow hindep
      (fun j ↦ (hcoord_eq j).le)
  · exact integral_abs_medianOfMeans_sub_le (le_refl 4) zero_lt_one (by norm_num) hindep hmeas htail
  · exact integral_abs_medianOfMeans_sub_rpow_le (le_refl 4) zero_lt_one (by norm_num)
      hindep hmeas htail

end Witnesses

end ProbabilityTheory
