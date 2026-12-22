module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.Moments.SubGaussian

/-!
# Empirical $\ell_1$ Concentration, Dobrushin $W_1$ Coupling, and Uniform Hoeffding Bounds

Finite-support empirical frequency concentration (Scheffé's dual subset identity and Weissman's
$\ell_1$ tail and confidence bounds), Dobrushin's optimal overlap coupling and finite-support
$1$-Wasserstein diameter–$\ell_1$ bounds, uniform two-sided Hoeffding bounds over finite families
of bounded observables, and concrete witnesses on `Bool` and `Fin 2`.

## Main declarations

- `ProbabilityTheory.empiricalFreq`, `ProbabilityTheory.isWeightVec_empiricalFreq`,
  `ProbabilityTheory.finiteProbMeasure_id_empiricalFreq`, `ProbabilityTheory.empiricalL1Dist`.
- `ProbabilityTheory.l1Dist_eq_two_mul_sum_filter`, `ProbabilityTheory.two_mul_sum_sub_le_l1Dist`,
  `ProbabilityTheory.exists_finset_l1Dist_eq_two_mul_sum`,
  `ProbabilityTheory.le_l1Dist_iff_exists_finset`.
- `ProbabilityTheory.weissman_l1_tail_le`, `ProbabilityTheory.weissman_l1_confidence`.
- `ProbabilityTheory.discreteDobrushinCoupling`,
  `ProbabilityTheory.isDiscreteCoupling_discreteDobrushinCoupling`,
  `ProbabilityTheory.exists_isDiscreteCoupling_cost_le_half_diam_mul_l1`,
  `ProbabilityTheory.wassersteinEDist_one_finiteProbMeasure_toReal_le_half_diam_mul_l1`,
  `ProbabilityTheory.weissman_wasserstein_confidence`.
- `ProbabilityTheory.measureReal_abs_inv_mul_sum_sub_integral_gt_le`,
  `ProbabilityTheory.uniform_hoeffding_finset_tail_le`,
  `ProbabilityTheory.uniform_hoeffding_confidence`.

## References

* Irina Wang, Cole Becker, Bart Van Parys, Bartolomeo Stellato, *Mean Robust Optimization*,
  arXiv:2207.10820 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Empirical frequencies and empirical $\ell_1$ distance -/

section EmpiricalFreqBasic

variable {N : ℕ} {Ω S : Type*} [DecidableEq S]

/-- Empirical frequency of state `s : S` across a finite sample `X : Fin N → Ω → S` at outcome
`ω : Ω`, defined as `(N : ℝ)⁻¹ * ∑ k : Fin N, if X k ω = s then 1 else 0` (equal to `0` when
`N = 0`). -/
@[expose] def empiricalFreq (X : Fin N → Ω → S) (ω : Ω) (s : S) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, if X k ω = s then (1 : ℝ) else 0

/-- Definitional equation for `ProbabilityTheory.empiricalFreq`. -/
theorem empiricalFreq_def (X : Fin N → Ω → S) (ω : Ω) (s : S) :
    empiricalFreq X ω s = (N : ℝ)⁻¹ * ∑ k : Fin N, if X k ω = s then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem empiricalFreq_zero (X : Fin 0 → Ω → S) (ω : Ω) (s : S) :
    empiricalFreq X ω s = 0 := by simp [empiricalFreq_def]

@[simp]
theorem empiricalFreq_const (hN : 0 < N) (s₀ : S) (ω : Ω) (s : S) :
    empiricalFreq (fun (_ : Fin N) (_ : Ω) ↦ s₀) ω s = if s₀ = s then 1 else 0 := by
  rw [empiricalFreq_def]
  by_cases hs : s₀ = s <;> simp [hs, Nat.cast_ne_zero.mpr hN.ne']

/-- Every empirical frequency is nonnegative. -/
theorem empiricalFreq_nonneg (X : Fin N → Ω → S) (ω : Ω) (s : S) :
    0 ≤ empiricalFreq X ω s := by
  rw [empiricalFreq_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Every empirical frequency is bounded above by `1`. -/
theorem empiricalFreq_le_one (X : Fin N → Ω → S) (ω : Ω) (s : S) :
    empiricalFreq X ω s ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [empiricalFreq_def, inv_mul_le_iff₀ (Nat.cast_pos.mpr hN), mul_one]
    exact (Finset.sum_le_sum fun k _ ↦
      (by split_ifs <;> norm_num : (if X k ω = s then (1 : ℝ) else 0) ≤ 1)).trans_eq (by simp)

/-- Summing `empiricalFreq X ω` over any finite subset `A : Finset S` yields the sample average of
the indicator of `A`. -/
theorem sum_finset_empiricalFreq (X : Fin N → Ω → S) (ω : Ω) (A : Finset S) :
    ∑ s ∈ A, empiricalFreq X ω s = (N : ℝ)⁻¹ * ∑ k : Fin N, if X k ω ∈ A then (1 : ℝ) else 0 := by
  simp_rw [empiricalFreq_def, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]

@[fun_prop]
theorem measurable_empiricalFreq [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] {X : Fin N → Ω → S} (hX : ∀ k, Measurable (X k)) (s : S) :
    Measurable (fun ω ↦ empiricalFreq X ω s) := by
  simp_rw [empiricalFreq_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have heq : (fun ω ↦ if X k ω = s then (1 : ℝ) else 0) =
      (X k ⁻¹' {s}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : X k ω = s <;> simp [h]
  rw [heq]; exact measurable_const.indicator ((hX k) (measurableSet_singleton s))

end EmpiricalFreqBasic

section EmpiricalL1

variable {N : ℕ} {Ω S : Type*} [Fintype S] [DecidableEq S]

/-- Over a finite state space `S` and positive sample size `0 < N`, empirical frequencies sum to
`1`. -/
@[simp, grind =]
theorem sum_empiricalFreq (hN : 0 < N) (X : Fin N → Ω → S) (ω : Ω) :
    ∑ s : S, empiricalFreq X ω s = 1 := by
  rw [sum_finset_empiricalFreq]; simp [Nat.cast_ne_zero.mpr hN.ne']

/-- For `0 < N`, `empiricalFreq X ω` is a probability weight vector
(`MeasureTheory.IsWeightVec`). -/
theorem isWeightVec_empiricalFreq (hN : 0 < N) (X : Fin N → Ω → S) (ω : Ω) :
    MeasureTheory.IsWeightVec (empiricalFreq X ω) :=
  ⟨empiricalFreq_nonneg X ω, sum_empiricalFreq hN X ω⟩

/-- The finite probability measure weighted by `empiricalFreq X ω` on `S` coincides with the
uniform empirical measure supported on `fun k ↦ X k ω`. -/
theorem finiteProbMeasure_id_empiricalFreq [MeasurableSpace S] (X : Fin N → Ω → S) (ω : Ω) :
    MeasureTheory.finiteProbMeasure id (empiricalFreq X ω) =
      MeasureTheory.uniformProbMeasure (fun k ↦ X k ω) := by
  rw [MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_def,
    MeasureTheory.finiteProbMeasure_def]
  simp only [Fintype.card_fin, id_eq]
  have hsum : ∀ s : S, ENNReal.ofReal (empiricalFreq X ω s) • Measure.dirac s =
      ∑ k : Fin N, if X k ω = s then ENNReal.ofReal (N : ℝ)⁻¹ • Measure.dirac (X k ω) else 0 := by
    intro s
    rw [empiricalFreq_def, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num)), Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hks : X k ω = s <;> simp [hks]
  simp_rw [hsum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Total $\ell_1$ distance `∑ s : S, |empiricalFreq X ω s - p₀ s|` between `empiricalFreq X ω` and
a target vector `p₀ : S → ℝ`. -/
@[expose] def empiricalL1Dist (X : Fin N → Ω → S) (p₀ : S → ℝ) (ω : Ω) : ℝ :=
  ∑ s : S, |empiricalFreq X ω s - p₀ s|

/-- Definitional equation for `ProbabilityTheory.empiricalL1Dist`. -/
theorem empiricalL1Dist_def (X : Fin N → Ω → S) (p₀ : S → ℝ) (ω : Ω) :
    empiricalL1Dist X p₀ ω = ∑ s : S, |empiricalFreq X ω s - p₀ s| := rfl

/-- The empirical $\ell_1$ distance is nonnegative. -/
theorem empiricalL1Dist_nonneg (X : Fin N → Ω → S) (p₀ : S → ℝ) (ω : Ω) :
    0 ≤ empiricalL1Dist X p₀ ω :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem empiricalL1Dist_self (X : Fin N → Ω → S) (ω : Ω) :
    empiricalL1Dist X (empiricalFreq X ω) ω = 0 := by simp [empiricalL1Dist_def]

@[simp, grind =]
theorem empiricalL1Dist_eq_zero_iff (X : Fin N → Ω → S) (p₀ : S → ℝ) (ω : Ω) :
    empiricalL1Dist X p₀ ω = 0 ↔ empiricalFreq X ω = p₀ := by
  rw [empiricalL1Dist_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, abs_eq_zero, sub_eq_zero, forall_true_left, funext_iff]

@[fun_prop]
theorem measurable_empiricalL1Dist [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] {X : Fin N → Ω → S} (hX : ∀ k, Measurable (X k)) (p₀ : S → ℝ) :
    Measurable (empiricalL1Dist X p₀) :=
  Finset.measurable_sum Finset.univ fun s _ ↦
    continuous_abs.measurable.comp ((measurable_empiricalFreq hX s).sub measurable_const)

end EmpiricalL1

/-! ### 2. Scheffé's dual subset identity for weight vectors -/

section DualSubsetIdentity

variable {S : Type*} [Fintype S]

/-- **Scheffé's dual subset identity (equal-mass form).** For any two vectors `p q : S → ℝ` on a
finite type with `∑ s, p s = ∑ s, q s`, `∑ s, |q s - p s|` equals twice the positive excess over
`{s | p s ≤ q s}`. -/
theorem l1Dist_eq_two_mul_sum_filter_of_sum_eq {p q : S → ℝ} (hsum : ∑ s : S, p s = ∑ s : S, q s) :
    ∑ s : S, |q s - p s| = 2 * ∑ s ∈ Finset.univ.filter (fun s ↦ p s ≤ q s), (q s - p s) := by
  have hzero : ∑ s : S, (q s - p s) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit_zero := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
    (fun s ↦ p s ≤ q s) (fun s ↦ q s - p s)
  rw [hzero] at hsplit_zero
  have hsplit_abs := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
    (fun s ↦ p s ≤ q s) (fun s ↦ |q s - p s|)).symm
  have hpos : ∑ s ∈ Finset.univ.filter (fun s ↦ p s ≤ q s), |q s - p s| =
      ∑ s ∈ Finset.univ.filter (fun s ↦ p s ≤ q s), (q s - p s) :=
    Finset.sum_congr rfl fun s hs ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hs).2)
  have hneg : ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ p s ≤ q s), |q s - p s| =
      -∑ s ∈ Finset.univ.filter (fun s ↦ ¬ p s ≤ q s), (q s - p s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s hs ↦
      abs_of_neg (sub_neg.mpr (lt_of_not_ge (Finset.mem_filter.mp hs).2))
  rw [hsplit_abs, hpos, hneg]; linarith

/-- **Scheffé's dual subset identity for weight vectors.** -/
theorem l1Dist_eq_two_mul_sum_filter {p q : S → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) :
    ∑ s : S, |q s - p s| = 2 * ∑ s ∈ Finset.univ.filter (fun s ↦ p s ≤ q s), (q s - p s) :=
  l1Dist_eq_two_mul_sum_filter_of_sum_eq (hp.sum_eq_one.trans hq.sum_eq_one.symm)

/-- **Dual subset upper bound (equal-mass form).** When `∑ s, p s = ∑ s, q s`, every subset
`A : Finset S` satisfies `2 * ∑ s ∈ A, (q s - p s) ≤ ∑ s, |q s - p s|`. -/
theorem two_mul_sum_sub_le_l1Dist_of_sum_eq {p q : S → ℝ}
    (hsum : ∑ s : S, p s = ∑ s : S, q s) (A : Finset S) :
    2 * ∑ s ∈ A, (q s - p s) ≤ ∑ s : S, |q s - p s| := by
  classical
  have hzero : ∑ s : S, (q s - p s) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsdiff := Finset.sum_sdiff (Finset.subset_univ A) (f := fun s ↦ q s - p s)
  rw [hzero] at hsdiff
  have hneg : ∑ s ∈ Finset.univ \ A, (p s - q s) = -∑ s ∈ Finset.univ \ A, (q s - p s) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have habs_sdiff := (Finset.sum_sdiff (Finset.subset_univ A) (f := fun s ↦ |q s - p s|)).symm
  have hleA : ∑ s ∈ A, (q s - p s) ≤ ∑ s ∈ A, |q s - p s| :=
    Finset.sum_le_sum fun _ _ ↦ le_abs_self _
  have hleC : ∑ s ∈ Finset.univ \ A, (p s - q s) ≤ ∑ s ∈ Finset.univ \ A, |q s - p s| :=
    Finset.sum_le_sum fun _ _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
  linarith

/-- **Dual subset upper bound for weight vectors.** -/
theorem two_mul_sum_sub_le_l1Dist {p q : S → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) (A : Finset S) :
    2 * ∑ s ∈ A, (q s - p s) ≤ ∑ s : S, |q s - p s| :=
  two_mul_sum_sub_le_l1Dist_of_sum_eq (hp.sum_eq_one.trans hq.sum_eq_one.symm) A

/-- **Attainment of the $\ell_1$ dual subset representation.** For any weight vectors `p` and `q`,
there exists `A : Finset S` such that `∑ s, |q s - p s| = 2 * ∑ s ∈ A, (q s - p s)`. -/
theorem exists_finset_l1Dist_eq_two_mul_sum {p q : S → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) :
    ∃ A : Finset S, ∑ s : S, |q s - p s| = 2 * ∑ s ∈ A, (q s - p s) :=
  ⟨Finset.univ.filter (fun s ↦ p s ≤ q s), l1Dist_eq_two_mul_sum_filter hp hq⟩

/-- Threshold characterization of $\ell_1$ distance between weight vectors via finite subsets. -/
theorem le_l1Dist_iff_exists_finset {p q : S → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) (ε : ℝ) :
    ε ≤ ∑ s : S, |q s - p s| ↔ ∃ A : Finset S, ε / 2 ≤ ∑ s ∈ A, (q s - p s) :=
  ⟨fun hε ↦ ⟨Finset.univ.filter (fun s ↦ p s ≤ q s),
      by linarith [l1Dist_eq_two_mul_sum_filter hp hq]⟩,
    fun ⟨A, hA⟩ ↦ by linarith [two_mul_sum_sub_le_l1Dist hp hq A]⟩

end DualSubsetIdentity

/-! ### 3. Weissman's $\ell_1$ empirical concentration inequality -/

section Weissman

private lemma measurable_of_finite_measurableSingleton {S β : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace β] (g : S → β) :
    Measurable g :=
  fun t _ ↦ (Set.toFinite (g ⁻¹' t)).measurableSet

private lemma integral_ite_eq_measureReal {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] {μ : Measure Ω}
    {Y : Ω → S} (hY : AEMeasurable Y μ) (s : S) :
    (∫ ω, if Y ω = s then (1 : ℝ) else 0 ∂μ) = μ.real {ω | Y ω = s} := by
  have hfun_ae :
      (fun ω ↦ if Y ω = s then (1 : ℝ) else 0) =ᵐ[μ] (hY.mk Y ⁻¹' {s}).indicator 1 := by
    filter_upwards [hY.ae_eq_mk] with ω hω
    by_cases hs : hY.mk Y ω = s <;> simp [hω, hs]
  have hset_ae : ({ω | Y ω = s} : Set Ω) =ᵐ[μ] hY.mk Y ⁻¹' {s} := by
    filter_upwards [hY.ae_eq_mk] with ω hω; simp [hω]
  rw [integral_congr_ae hfun_ae,
    integral_indicator_one (hY.measurable_mk (measurableSet_singleton s)),
    measureReal_congr hset_ae]

private lemma isWeightVec_of_law {N : ℕ} (hN : 0 < N) {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin N → Ω → S} (hX : ∀ k, AEMeasurable (X k) μ)
    {p₀ : S → ℝ} (hlaw : ∀ k s, μ.real {ω | X k ω = s} = p₀ s) :
    MeasureTheory.IsWeightVec p₀ := by
  classical
  let k₀ : Fin N := ⟨0, hN⟩
  refine ⟨fun s ↦ hlaw k₀ s ▸ measureReal_nonneg, ?_⟩
  simp_rw [← hlaw k₀, ← integral_ite_eq_measureReal (hX k₀)]
  have hint : ∀ s ∈ (Finset.univ : Finset S),
      Integrable (fun ω ↦ if X k₀ ω = s then (1 : ℝ) else 0) μ := fun s _ ↦
    Integrable.of_mem_Icc 0 1
      ((measurable_of_finite_measurableSingleton
        (fun x : S ↦ if x = s then (1 : ℝ) else 0)).comp_aemeasurable (hX k₀))
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  rw [← integral_finsetSum Finset.univ hint]; simp

private lemma measureReal_compl_ge_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G B : Set Ω} {α : ℝ} (hsub : Gᶜ ⊆ B) (hB : μ.real B ≤ α) :
    1 - α ≤ μ.real G := by
  have huniv : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self G]; exact measureReal_union_le G Gᶜ
  linarith [(measureReal_mono hsub).trans hB]

/-- **Weissman's $\ell_1$ empirical concentration inequality.** For `0 < N` mutually independent
`AEMeasurable` random variables `X : Fin N → Ω → S` on a finite state space `S` with measurable
singletons and common marginal law `p₀`, and any `ε ≥ 0`,
`μ.real {ω | ε ≤ empiricalL1Dist X p₀ ω} ≤ Real.exp (-(N : ℝ) * ε ^ 2 / 2 + |S| * Real.log 2)`. -/
theorem weissman_l1_tail_le {N : ℕ} (hN : 0 < N) {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → S}
    (hX : ∀ k, AEMeasurable (X k) μ) (h_indep : iIndepFun X μ) {p₀ : S → ℝ}
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = p₀ s) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ empiricalL1Dist X p₀ ω} ≤
      Real.exp (-(N : ℝ) * ε ^ 2 / 2 + (Fintype.card S : ℝ) * Real.log 2) := by
  have hp₀ : MeasureTheory.IsWeightVec p₀ := isWeightVec_of_law hN hX hlaw
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hset_eq : {ω | ε ≤ empiricalL1Dist X p₀ ω} =
      ⋃ A : Finset S, {ω | ε / 2 ≤ ∑ s ∈ A, (empiricalFreq X ω s - p₀ s)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, empiricalL1Dist_def]
    exact le_l1Dist_iff_exists_finset hp₀ (isWeightVec_empiricalFreq hN X ω) ε
  have hsubset_tail : ∀ A : Finset S,
      μ.real {ω | ε / 2 ≤ ∑ s ∈ A, (empiricalFreq X ω s - p₀ s)} ≤
        Real.exp (-(N : ℝ) * ε ^ 2 / 2) := fun A ↦ by
    let pA : ℝ := ∑ s ∈ A, p₀ s
    let φ : S → ℝ := fun s ↦ (if s ∈ A then (1 : ℝ) else 0) - pA
    let Z : Fin N → Ω → ℝ := fun k ↦ φ ∘ X k
    have hφ_meas : Measurable φ := measurable_of_finite_measurableSingleton φ
    have hZ_indep : iIndepFun Z μ := h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hZ_subG : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        HasSubgaussianMGF (Z k) ((‖(1 - pA) - (-pA)‖₊ / 2) ^ 2) μ := fun k _ ↦ by
      refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hφ_meas.comp_aemeasurable (hX k))
        (ae_of_all _ fun ω ↦ by
          dsimp only [Z, Function.comp_apply, φ]; by_cases hmem : X k ω ∈ A <;> simp [hmem]) ?_
      have hdecomp : ∀ ω, Z k ω = (∑ s ∈ A, if X k ω = s then (1 : ℝ) else 0) - pA := fun ω ↦ by
        dsimp only [Z, Function.comp_apply, φ]; rw [Finset.sum_ite_eq]
      simp_rw [hdecomp]
      have hint_ind : ∀ s ∈ A, Integrable (fun ω ↦ if X k ω = s then (1 : ℝ) else 0) μ :=
        fun s _ ↦ Integrable.of_mem_Icc 0 1 ((measurable_of_finite_measurableSingleton
          (fun x : S ↦ if x = s then (1 : ℝ) else 0)).comp_aemeasurable (hX k))
          (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
      rw [integral_sub (integrable_finsetSum A hint_ind) (integrable_const pA),
        integral_finsetSum A hint_ind]
      simp [pA, integral_ite_eq_measureReal (hX k), hlaw k]
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
      (ε := (N : ℝ) * (ε / 2)) (by positivity)
    have hevent : {ω | ε / 2 ≤ ∑ s ∈ A, (empiricalFreq X ω s - p₀ s)} =
        {ω | (N : ℝ) * (ε / 2) ≤ ∑ k : Fin N, Z k ω} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      have hsumZ : ∑ k : Fin N, Z k ω = (N : ℝ) * ∑ s ∈ A, (empiricalFreq X ω s - p₀ s) := by
        dsimp only [Z, Function.comp_apply, φ]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_finset_empiricalFreq]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pA]
        field_simp [hN_ne]
      rw [hsumZ, mul_le_mul_iff_right₀ hN_pos]
    rw [hevent]; refine hhoeff.trans_eq ?_; congr 1
    have hc : (‖(1 - pA) - (-pA)‖₊ : ℝ) = 1 := by
      rw [show (1 - pA) - (-pA) = (1 : ℝ) by ring]; simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hc]
    field_simp [hN_ne]
  calc
    μ.real {ω | ε ≤ empiricalL1Dist X p₀ ω}
        ≤ ∑ A : Finset S, μ.real {ω | ε / 2 ≤ ∑ s ∈ A, (empiricalFreq X ω s - p₀ s)} := by
          rw [hset_eq]; exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _A : Finset S, Real.exp (-(N : ℝ) * ε ^ 2 / 2) :=
          Finset.sum_le_sum fun A _ ↦ hsubset_tail A
    _ = ((2 : ℝ) ^ Fintype.card S) * Real.exp (-(N : ℝ) * ε ^ 2 / 2) := by
          simp [Fintype.card_finset]
    _ = Real.exp (-(N : ℝ) * ε ^ 2 / 2 + (Fintype.card S : ℝ) * Real.log 2) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < 2), ← Real.exp_natCast_mul, Real.log_exp,
            ← Real.exp_add, add_comm]

/-- **Weissman's high-probability $\ell_1$ confidence bound.** For `0 < N` and `0 < α ≤ 1`,
`empiricalL1Dist X p₀ ω ≤ √(2 * (|S| * log 2 + log (1 / α)) / N)` holds with probability at least
`1 - α`. -/
theorem weissman_l1_confidence {N : ℕ} (hN : 0 < N) {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → S}
    (hX : ∀ k, AEMeasurable (X k) μ) (h_indep : iIndepFun X μ) {p₀ : S → ℝ}
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = p₀ s) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ μ.real {ω | empiricalL1Dist X p₀ ω ≤
      Real.sqrt (2 * ((Fintype.card S : ℝ) * Real.log 2 + Real.log (1 / α)) / (N : ℝ))} := by
  let ε : ℝ := Real.sqrt (2 * ((Fintype.card S : ℝ) * Real.log 2 + Real.log (1 / α)) / (N : ℝ))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα0 hα1)
  have hS_nn : 0 ≤ (Fintype.card S : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hrad_nn : 0 ≤ 2 * ((Fintype.card S : ℝ) * Real.log 2 + Real.log (1 / α)) / (N : ℝ) :=
    div_nonneg (by linarith) hN_pos.le
  have htail := weissman_l1_tail_le hN hX h_indep hlaw (ε := ε) (Real.sqrt_nonneg _)
  have hexp : Real.exp (-(N : ℝ) * ε ^ 2 / 2 + (Fintype.card S : ℝ) * Real.log 2) = α := by
    have hsq : ε ^ 2 = 2 * ((Fintype.card S : ℝ) * Real.log 2 + Real.log (1 / α)) / (N : ℝ) :=
      Real.sq_sqrt hrad_nn
    have hexp_arg : -(N : ℝ) * ε ^ 2 / 2 + (Fintype.card S : ℝ) * Real.log 2 = Real.log α := by
      rw [hsq, one_div, Real.log_inv]; field_simp [hN_pos.ne']; ring
    rw [hexp_arg, Real.exp_log hα0]
  rw [hexp] at htail
  refine measureReal_compl_ge_of_subset (fun ω hω ↦ ?_) htail
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω.le

end Weissman

/-! ### 4. Dobrushin overlap coupling and finite-support $W_1$ bounds -/

section DobrushinHelpers

variable {S : Type*} [Fintype S]

private lemma sum_sub_min_left_right {p q : S → ℝ} (hsum : ∑ s : S, p s = ∑ s : S, q s) :
    (∑ s : S, (p s - min (p s) (q s)) = (1 / 2 : ℝ) * ∑ s : S, |p s - q s|) ∧
      (∑ s : S, (q s - min (p s) (q s)) = (1 / 2 : ℝ) * ∑ s : S, |p s - q s|) := by
  have hpt_add : ∀ s : S, (p s - min (p s) (q s)) + (q s - min (p s) (q s)) = |p s - q s| := by
    intro s; rcases le_total (p s) (q s) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum_add : (∑ s : S, (p s - min (p s) (q s))) + ∑ s : S, (q s - min (p s) (q s)) =
      ∑ s : S, |p s - q s| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ hpt_add s
  have hpt_sub : ∀ s ∈ (Finset.univ : Finset S),
      (p s - min (p s) (q s)) - (q s - min (p s) (q s)) = p s - q s := fun _ _ ↦ by ring
  have hsum_sub : (∑ s : S, (p s - min (p s) (q s))) - ∑ s : S, (q s - min (p s) (q s)) = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hpt_sub, Finset.sum_sub_distrib, hsum,
      sub_self]
  constructor <;> linarith

private lemma eq_of_sum_abs_sub_eq_zero {p q : S → ℝ} (hl1 : ∑ t : S, |p t - q t| = 0) : p = q := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hl1
  ext t; exact sub_eq_zero.mp (abs_eq_zero.mp (hl1 t (Finset.mem_univ t)))

end DobrushinHelpers

section DobrushinExplicit

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Dobrushin's optimal overlap coupling matrix** between `p : S → ℝ` and `q : S → ℝ` on a finite
state space `S`, retaining `min (p s) (q s)` along the diagonal and distributing residual mass as
`(p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / ((1 / 2) * ∑ t, |p t - q t|)` (equal to
the diagonal matrix when `p = q`). -/
@[expose] def discreteDobrushinCoupling (p q : S → ℝ) (s s' : S) : ℝ :=
  (if s = s' then min (p s) (q s) else 0) +
    (p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / ((1 / 2 : ℝ) * ∑ t : S, |p t - q t|)

/-- Definitional equation for `ProbabilityTheory.discreteDobrushinCoupling`. -/
theorem discreteDobrushinCoupling_def (p q : S → ℝ) (s s' : S) :
    discreteDobrushinCoupling p q s s' = (if s = s' then min (p s) (q s) else 0) +
      (p s - min (p s) (q s)) * (q s' - min (p s') (q s')) /
        ((1 / 2 : ℝ) * ∑ t : S, |p t - q t|) := rfl

@[simp, grind =]
theorem discreteDobrushinCoupling_self (p : S → ℝ) (s s' : S) :
    discreteDobrushinCoupling p p s s' = if s = s' then p s else 0 := by
  simp [discreteDobrushinCoupling_def]

@[simp, grind =]
theorem discreteDobrushinCoupling_diag (p q : S → ℝ) (s : S) :
    discreteDobrushinCoupling p q s s = min (p s) (q s) := by
  rw [discreteDobrushinCoupling_def]; rcases le_total (p s) (q s) with h | h
  · simp [min_eq_left h]
  · simp [min_eq_right h]

theorem discreteDobrushinCoupling_of_ne (p q : S → ℝ) {s s' : S} (h : s ≠ s') :
    discreteDobrushinCoupling p q s s' =
      (p s - min (p s) (q s)) * (q s' - min (p s') (q s')) /
        ((1 / 2 : ℝ) * ∑ t : S, |p t - q t|) := by simp [discreteDobrushinCoupling_def, h]

/-- For any weight vectors `p` and `q`, `discreteDobrushinCoupling p q` is a discrete coupling of
`p` and `q`. -/
theorem isDiscreteCoupling_discreteDobrushinCoupling {p q : S → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) :
    MeasureTheory.IsDiscreteCoupling p q (discreteDobrushinCoupling p q) := by
  set T : ℝ := (1 / 2 : ℝ) * ∑ t : S, |p t - q t| with hT_def
  have hT_nn : 0 ≤ T := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨hu_sum, hv_sum⟩ := sum_sub_min_left_right (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  rcases hT_nn.eq_or_lt with hT0 | hT_pos
  · have hpq : p = q := eq_of_sum_abs_sub_eq_zero (by linarith [hT_def]); subst hpq
    have hself : discreteDobrushinCoupling p p = fun i j ↦ if i = j then p i else 0 := by
      ext i j; simp
    rw [hself]; exact MeasureTheory.isDiscreteCoupling_diag hp.nonneg
  · have hT_ne : T ≠ 0 := hT_pos.ne'
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_, fun s' ↦ ?_⟩
    · rw [discreteDobrushinCoupling_def, ← hT_def]
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
        (sub_nonneg.mpr (min_le_right _ _))) hT_nn)
      by_cases hs : s = s' <;> simp [hs, hp.nonneg, hq.nonneg]
    · simp_rw [discreteDobrushinCoupling_def, ← hT_def]; rw [Finset.sum_add_distrib]
      have hdiag : (∑ s' : S, if s = s' then min (p s) (q s) else 0) = min (p s) (q s) := by simp
      have hres : (∑ s' : S, (p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / T) =
          p s - min (p s) (q s) := by
        simp_rw [← Finset.sum_div, ← Finset.mul_sum]
        rw [hv_sum, ← hT_def, mul_div_cancel_right₀ _ hT_ne]
      linarith
    · simp_rw [discreteDobrushinCoupling_def, ← hT_def]; rw [Finset.sum_add_distrib]
      have hdiag : (∑ s : S, if s = s' then min (p s) (q s) else 0) = min (p s') (q s') := by simp
      have hres : (∑ s : S, (p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / T) =
          q s' - min (p s') (q s') := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul]
        rw [hu_sum, ← hT_def, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hT_ne, one_mul]
      linarith

/-- **Dobrushin coupling cost bound.** Under `d s s = 0` and `d s s' ≤ D_max`, the transport cost
of `discreteDobrushinCoupling p q` is at most `(D_max / 2) * ∑ s, |p s - q s|`. -/
theorem sum_mul_discreteDobrushinCoupling_le_half_diam_mul_l1 {p q : S → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q)
    {d : S → S → ℝ} {D_max : ℝ} (hd_diag : ∀ s, d s s = 0) (hd_le : ∀ s s', d s s' ≤ D_max) :
    ∑ s, ∑ s', d s s' * discreteDobrushinCoupling p q s s' ≤ (D_max / 2) * ∑ s, |p s - q s| := by
  set T : ℝ := (1 / 2 : ℝ) * ∑ t : S, |p t - q t| with hT_def
  have hT_nn : 0 ≤ T := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨hu_sum, hv_sum⟩ := sum_sub_min_left_right (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  rcases hT_nn.eq_or_lt with hT0 | hT_pos
  · have hpq : p = q := eq_of_sum_abs_sub_eq_zero (by linarith [hT_def]); subst hpq
    have hcost0 : (∑ s : S, ∑ s' : S, d s s' * discreteDobrushinCoupling p p s s') = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ by
        rw [discreteDobrushinCoupling_self]; by_cases hs : s = s' <;> simp [hs, hd_diag]
    rw [hcost0]; simp
  · have hT_ne : T ≠ 0 := hT_pos.ne'
    have hterm : ∀ s s' : S, d s s' * discreteDobrushinCoupling p q s s' ≤
        D_max * ((p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / T) := fun s s' ↦ by
      rw [discreteDobrushinCoupling_def, ← hT_def, mul_add]
      have hdiag0 : d s s' * (if s = s' then min (p s) (q s) else 0) = 0 := by
        by_cases hs : s = s' <;> simp [hs, hd_diag]
      rw [hdiag0, zero_add]
      exact mul_le_mul_of_nonneg_right (hd_le s s')
        (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
          (sub_nonneg.mpr (min_le_right _ _))) hT_nn)
    calc
      ∑ s, ∑ s', d s s' * discreteDobrushinCoupling p q s s'
          ≤ ∑ s, ∑ s', D_max * ((p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / T) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ hterm s s'
      _ = D_max * ∑ s, ∑ s', (p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / T := by
            simp_rw [← Finset.mul_sum]
      _ = D_max * T := by
            have hinner : ∀ s : S,
                (∑ s' : S, (p s - min (p s) (q s)) * (q s' - min (p s') (q s')) / T) =
                  p s - min (p s) (q s) := fun s ↦ by
              simp_rw [← Finset.sum_div, ← Finset.mul_sum]
              rw [hv_sum, ← hT_def, mul_div_cancel_right₀ _ hT_ne]
            simp_rw [hinner, hu_sum, ← hT_def]
      _ = (D_max / 2) * ∑ s, |p s - q s| := by rw [hT_def]; ring

end DobrushinExplicit

section DobrushinWasserstein

/-- **Finite-support $W_1$ / $\ell_1$ discrete coupling bound.** For any weight vectors
`p q : S → ℝ` (`MeasureTheory.IsWeightVec p`, `MeasureTheory.IsWeightVec q`) and ground cost
`d : S → S → ℝ` satisfying `∀ s, d s s = 0` and `∀ s s', d s s' ≤ D_max`, there exists a discrete
coupling `θ : S → S → ℝ` (`MeasureTheory.IsDiscreteCoupling p q θ`) whose transport cost satisfies
`∑ s, ∑ s', d s s' * θ s s' ≤ (D_max / 2) * ∑ s, |p s - q s|`. -/
theorem exists_isDiscreteCoupling_cost_le_half_diam_mul_l1 {S : Type*} [Fintype S]
    {p q : S → ℝ} (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q)
    {d : S → S → ℝ} {D_max : ℝ} (hd_diag : ∀ s, d s s = 0) (hd_le : ∀ s s', d s s' ≤ D_max) :
    ∃ θ : S → S → ℝ, MeasureTheory.IsDiscreteCoupling p q θ ∧
      ∑ s, ∑ s', d s s' * θ s s' ≤ (D_max / 2) * ∑ s, |p s - q s| := by
  classical
  exact ⟨discreteDobrushinCoupling p q, isDiscreteCoupling_discreteDobrushinCoupling hp hq,
    sum_mul_discreteDobrushinCoupling_le_half_diam_mul_l1 hp hq hd_diag hd_le⟩

/-- **Metric $1$-Wasserstein diameter–$\ell_1$ inequality on finite support.** On a pseudometric
space `S` with measurable singletons and diameter bounded by `D_max`, the `1`-Wasserstein distance
between `finiteProbMeasure id p` and `finiteProbMeasure id q` is bounded by
`(D_max / 2) * ∑ s, |p s - q s|`. -/
theorem wassersteinEDist_one_finiteProbMeasure_toReal_le_half_diam_mul_l1
    {S : Type*} [Fintype S] [PseudoMetricSpace S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {p q : S → ℝ} (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q)
    {D_max : ℝ} (hd_le : ∀ s s' : S, dist s s' ≤ D_max) :
    (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure id p)
      (MeasureTheory.finiteProbMeasure id q)).toReal ≤ (D_max / 2) * ∑ s : S, |p s - q s| := by
  obtain ⟨θ, hθ, hcost⟩ :=
    exists_isDiscreteCoupling_cost_le_half_diam_mul_l1 hp hq dist_self hd_le
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    one_ne_zero ENNReal.one_ne_top id id hθ
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, id_eq, edist_dist] at hle
  have hrhs_eq : (∑ s : S, ∑ s' : S, ENNReal.ofReal (θ s s') * ENNReal.ofReal (dist s s')) =
      ENNReal.ofReal (∑ s : S, ∑ s' : S, dist s s' * θ s s') := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ Finset.sum_nonneg fun s' _ ↦
      mul_nonneg dist_nonneg (hθ.nonneg s s'))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ mul_nonneg dist_nonneg (hθ.nonneg s s'))]
    exact Finset.sum_congr rfl fun s' _ ↦ by
      rw [mul_comm (dist s s'), ENNReal.ofReal_mul (hθ.nonneg s s')]
  rw [hrhs_eq] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦
    mul_nonneg dist_nonneg (hθ.nonneg s s'))] at hreal
  exact hreal.trans hcost

/-- **Finite-support Wasserstein-1 concentration confidence bound.** Under the hypotheses of
`weissman_l1_confidence` and a ground cost `d : S → S → ℝ` satisfying `0 ≤ D_max`, `d s s = 0`, and
`d s s' ≤ D_max`, with probability at least `1 - α` there exists a discrete coupling `θ` between
`empiricalFreq X ω` and `p₀` of transport cost at most `(D_max / 2) * ε_N(α)`. -/
theorem weissman_wasserstein_confidence {N : ℕ} (hN : 0 < N) {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → S}
    (hX : ∀ k, AEMeasurable (X k) μ) (h_indep : iIndepFun X μ) {p₀ : S → ℝ}
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = p₀ s)
    {d : S → S → ℝ} {D_max : ℝ} (hD_max : 0 ≤ D_max) (hd_diag : ∀ s, d s s = 0)
    (hd_le : ∀ s s', d s s' ≤ D_max) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ μ.real {ω | ∃ θ : S → S → ℝ,
      MeasureTheory.IsDiscreteCoupling (empiricalFreq X ω) p₀ θ ∧
        ∑ s, ∑ s', d s s' * θ s s' ≤
          (D_max / 2) *
            Real.sqrt (2 * ((Fintype.card S : ℝ) * Real.log 2 + Real.log (1 / α)) / (N : ℝ))} := by
  have hp₀ : MeasureTheory.IsWeightVec p₀ := isWeightVec_of_law hN hX hlaw
  refine (weissman_l1_confidence hN hX h_indep hlaw hα0 hα1).trans (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨θ, hθ, hcost⟩ := exists_isDiscreteCoupling_cost_le_half_diam_mul_l1
    (isWeightVec_empiricalFreq hN X ω) hp₀ hd_diag hd_le
  refine ⟨θ, hθ, hcost.trans ?_⟩
  rw [← empiricalL1Dist_def]; exact mul_le_mul_of_nonneg_left hω (by positivity)

end DobrushinWasserstein

/-! ### 5. Uniform Hoeffding deviation over finite function families -/

section UniformHoeffding

variable {N : ℕ} [NeZero N] {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Two-sided Hoeffding inequality for a bounded i.i.d. sample average.** For `N ≥ 1`
(`[NeZero N]`), mutually independent identically distributed random variables `X : Fin N → Ω → Ξ`,
a measurable observable `g : Ξ → ℝ` taking values in `[0, c_bar]`, and `t ≥ 0`,
`μ.real {ω | c_bar * t < |N⁻¹ * ∑ k, g (X k ω) - ∫ ω', g (X 0 ω') ∂μ|} ≤ 2 * exp (-2 * N * t^2)`.
-/
theorem measureReal_abs_inv_mul_sum_sub_integral_gt_le {X : Fin N → Ω → Ξ}
    (h_indep : iIndepFun X μ) (h_ident : ∀ k : Fin N, IdentDistrib (X k) (X 0) μ μ)
    {g : Ξ → ℝ} (hg_meas : Measurable g) {c_bar : ℝ}
    (hg_mem : ∀ ξ, g ξ ∈ Set.Icc 0 c_bar) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | c_bar * t < |((N : ℝ)⁻¹ * ∑ k : Fin N, g (X k ω)) - ∫ ω', g (X 0 ω') ∂μ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * t ^ 2) := by
  have hΩ : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have huniv := probReal_univ (μ := μ)
    simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)] at huniv
  obtain ⟨ω₀⟩ := hΩ
  have hc_bar : 0 ≤ c_bar := (hg_mem (X 0 ω₀)).1.trans (hg_mem (X 0 ω₀)).2
  rcases hc_bar.eq_or_lt with rfl | hc_pos
  · have hg0 : ∀ ξ, g ξ = 0 := fun ξ ↦ le_antisymm (hg_mem ξ).2 (hg_mem ξ).1
    simp only [hg0, zero_mul, Finset.sum_const_zero, mul_zero, integral_zero, sub_self, abs_zero,
      lt_self_iff_false, Set.ofPred_false, measureReal_empty]
    positivity
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    let m : ℝ := ∫ ω', g (X 0 ω') ∂μ
    let φ : Ξ → ℝ := fun ξ ↦ g ξ - m
    let Z : Fin N → Ω → ℝ := fun k ↦ φ ∘ X k
    have hφ_meas : Measurable φ := hg_meas.sub_const m
    have hZ_indep : iIndepFun Z μ := h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hZneg_indep : iIndepFun (fun k ω ↦ -Z k ω) μ :=
      h_indep.comp (fun _ ξ ↦ -φ ξ) (fun _ ↦ hφ_meas.neg)
    let cSub : ℝ≥0 := (‖(c_bar - m) - (-m)‖₊ / 2) ^ 2
    have hZ_subG : ∀ k : Fin N, HasSubgaussianMGF (Z k) cSub μ := fun k ↦ by
      have hgX_meas : AEMeasurable (fun ω ↦ g (X k ω)) μ :=
        hg_meas.comp_aemeasurable (h_ident k).aemeasurable_fst
      have hgX_int : Integrable (fun ω ↦ g (X k ω)) μ :=
        Integrable.of_mem_Icc 0 c_bar hgX_meas (ae_of_all _ fun ω ↦ hg_mem (X k ω))
      have hmean_k : ∫ ω, g (X k ω) ∂μ = m := ((h_ident k).comp hg_meas).integral_eq
      refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hgX_meas.sub_const m)
        (ae_of_all _ fun ω ↦ ?_) ?_
      · dsimp only [Z, Function.comp_apply, φ]
        exact ⟨by linarith [(hg_mem (X k ω)).1], by linarith [(hg_mem (X k ω)).2]⟩
      · dsimp only [Z, Function.comp_apply, φ]
        rw [integral_sub hgX_int (integrable_const m), hmean_k, integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self]
    have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep
      (s := Finset.univ) (fun k _ ↦ hZ_subG k) (ε := (N : ℝ) * (c_bar * t)) (by positivity)
    have hlow := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZneg_indep
      (s := Finset.univ) (fun k _ ↦ (hZ_subG k).neg) (ε := (N : ℝ) * (c_bar * t)) (by positivity)
    have hexp_eq :
        Real.exp (-((N : ℝ) * (c_bar * t)) ^ 2 / (2 * ∑ _k : Fin N, (cSub : ℝ))) =
          Real.exp (-2 * (N : ℝ) * t ^ 2) := by
      congr 1
      have hcSub : (cSub : ℝ) = (c_bar / 2) ^ 2 := by
        dsimp only [cSub]; rw [show (c_bar - m) - (-m) = c_bar by ring]
        simp [Real.norm_of_nonneg hc_pos.le]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcSub]
      field_simp [hN_ne, hc_pos.ne']
    have hsub_union :
        {ω | c_bar * t < |((N : ℝ)⁻¹ * ∑ k : Fin N, g (X k ω)) - m|} ⊆
          {ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, Z k ω} ∪
            {ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, -Z k ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      have havg : ((N : ℝ)⁻¹ * ∑ k : Fin N, g (X k ω)) - m =
          (N : ℝ)⁻¹ * ∑ k : Fin N, Z k ω := by
        dsimp only [Z, Function.comp_apply, φ]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; field_simp [hN_ne]
      rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)] at hω
      have hle_abs : (N : ℝ) * (c_bar * t) ≤ |∑ k : Fin N, Z k ω| := by
        have hlt := (mul_lt_mul_iff_right₀ hN_pos).mpr hω
        have hrhs : (N : ℝ) * ((N : ℝ)⁻¹ * |∑ k : Fin N, Z k ω|) = |∑ k : Fin N, Z k ω| := by
          rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
        linarith
      rcases le_abs.mp hle_abs with h1 | h2
      · exact Or.inl h1
      · rw [Finset.sum_neg_distrib]; exact Or.inr h2
    have hup' : μ.real {ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, Z k ω} ≤
        Real.exp (-2 * (N : ℝ) * t ^ 2) := by
      refine hup.trans_eq ?_; simpa [NNReal.coe_sum] using hexp_eq
    have hlow' : μ.real {ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, -Z k ω} ≤
        Real.exp (-2 * (N : ℝ) * t ^ 2) := by
      refine hlow.trans_eq ?_; simpa [NNReal.coe_sum] using hexp_eq
    calc
      μ.real {ω | c_bar * t < |((N : ℝ)⁻¹ * ∑ k : Fin N, g (X k ω)) - m|}
          ≤ μ.real ({ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, Z k ω} ∪
              {ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, -Z k ω}) :=
            measureReal_mono hsub_union
      _ ≤ μ.real {ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, Z k ω} +
            μ.real {ω | (N : ℝ) * (c_bar * t) ≤ ∑ k : Fin N, -Z k ω} :=
            measureReal_union_le _ _
      _ ≤ Real.exp (-2 * (N : ℝ) * t ^ 2) + Real.exp (-2 * (N : ℝ) * t ^ 2) :=
            add_le_add hup' hlow'
      _ = 2 * Real.exp (-2 * (N : ℝ) * t ^ 2) := by ring

/-- **Uniform Hoeffding tail bound over a finite family of bounded observables.** For `N ≥ 1`
(`[NeZero N]`), i.i.d. random variables `X : Fin N → Ω → Ξ`, a finite family `f : Y → Ξ → ℝ` of
measurable functions taking values in `[0, c_bar]`, and any `t ≥ 0`,
`μ.real {ω | ∃ y, c_bar * t < |N⁻¹ * ∑ k, f y (X k ω) - ∫ ω', f y (X 0 ω') ∂μ|} ≤
  2 * |Y| * exp (-2 * N * t^2)`. -/
theorem uniform_hoeffding_finset_tail_le {Y : Type*} [Fintype Y] {X : Fin N → Ω → Ξ}
    (h_indep : iIndepFun X μ) (h_ident : ∀ k : Fin N, IdentDistrib (X k) (X 0) μ μ)
    {f : Y → Ξ → ℝ} (hf_meas : ∀ y, Measurable (f y)) {c_bar : ℝ}
    (hf_mem : ∀ y ξ, f y ξ ∈ Set.Icc 0 c_bar) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ y : Y,
        c_bar * t < |((N : ℝ)⁻¹ * ∑ k : Fin N, f y (X k ω)) - ∫ ω', f y (X 0 ω') ∂μ|} ≤
      2 * (Fintype.card Y : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2) := by
  have hunion : {ω | ∃ y : Y,
      c_bar * t < |((N : ℝ)⁻¹ * ∑ k : Fin N, f y (X k ω)) - ∫ ω', f y (X 0 ω') ∂μ|} =
      ⋃ y : Y, {ω | c_bar * t <
        |((N : ℝ)⁻¹ * ∑ k : Fin N, f y (X k ω)) - ∫ ω', f y (X 0 ω') ∂μ|} := by ext ω; simp
  calc
    μ.real {ω | ∃ y : Y,
        c_bar * t < |((N : ℝ)⁻¹ * ∑ k : Fin N, f y (X k ω)) - ∫ ω', f y (X 0 ω') ∂μ|}
        ≤ ∑ y : Y, μ.real {ω | c_bar * t <
            |((N : ℝ)⁻¹ * ∑ k : Fin N, f y (X k ω)) - ∫ ω', f y (X 0 ω') ∂μ|} := by
          rw [hunion]; exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _y : Y, 2 * Real.exp (-2 * (N : ℝ) * t ^ 2) := Finset.sum_le_sum fun y _ ↦
          measureReal_abs_inv_mul_sum_sub_integral_gt_le h_indep h_ident (hf_meas y) (hf_mem y) ht
    _ = 2 * (Fintype.card Y : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Uniform Hoeffding high-probability confidence bound over a nonempty finite family.** For
`N ≥ 1` (`[NeZero N]`), nonempty finite `Y`, and `0 < α ≤ 1`, setting
`t_N(α) = √(log (2 * |Y| / α) / (2 * N))` yields simultaneous deviation at most `c_bar * t_N(α)`
across all `y : Y` with probability at least `1 - α`. -/
theorem uniform_hoeffding_confidence {Y : Type*} [Fintype Y] [Nonempty Y] {X : Fin N → Ω → Ξ}
    (h_indep : iIndepFun X μ) (h_ident : ∀ k : Fin N, IdentDistrib (X k) (X 0) μ μ)
    {f : Y → Ξ → ℝ} (hf_meas : ∀ y, Measurable (f y)) {c_bar : ℝ}
    (hf_mem : ∀ y ξ, f y ξ ∈ Set.Icc 0 c_bar) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ μ.real {ω | ∀ y : Y,
      |((N : ℝ)⁻¹ * ∑ k : Fin N, f y (X k ω)) - ∫ ω', f y (X 0 ω') ∂μ| ≤
        c_bar * Real.sqrt (Real.log (2 * (Fintype.card Y : ℝ) / α) / (2 * (N : ℝ)))} := by
  let t : ℝ := Real.sqrt (Real.log (2 * (Fintype.card Y : ℝ) / α) / (2 * (N : ℝ)))
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hY_pos : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := by linarith
  have hratio_ge_one : 1 ≤ 2 * (Fintype.card Y : ℝ) / α := (le_div_iff₀ hα0).mpr (by linarith)
  have hrad_nn : 0 ≤ Real.log (2 * (Fintype.card Y : ℝ) / α) / (2 * (N : ℝ)) :=
    div_nonneg (Real.log_nonneg hratio_ge_one) (by positivity)
  have htail := uniform_hoeffding_finset_tail_le h_indep h_ident hf_meas hf_mem
    (t := t) (Real.sqrt_nonneg _)
  have hrhs_eq : 2 * (Fintype.card Y : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2) = α := by
    have hsq : t ^ 2 = Real.log (2 * (Fintype.card Y : ℝ) / α) / (2 * (N : ℝ)) :=
      Real.sq_sqrt hrad_nn
    have hcancel : -2 * (N : ℝ) * (Real.log (2 * (Fintype.card Y : ℝ) / α) / (2 * (N : ℝ))) =
        -Real.log (2 * (Fintype.card Y : ℝ) / α) := by field_simp [hN_ne]
    rw [show -2 * (N : ℝ) * t ^ 2 = Real.log (α / (2 * (Fintype.card Y : ℝ))) by
      rw [hsq, hcancel, ← Real.log_inv, inv_div], Real.exp_log (div_pos hα0 (by linarith))]
    field_simp [hY_ne]
  rw [hrhs_eq] at htail
  refine measureReal_compl_ge_of_subset (fun ω hω ↦ ?_) htail
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω ⊢; exact hω

end UniformHoeffding

/-! ### 6. Nontrivial positive and negative witnesses on `Bool` and `Fin 2` -/

section Witnesses

/-- **Nontrivial active witness on `Bool` (`N = 2` fair coin flips).** Exhibits a product
probability space on `Fin 2 → Bool` where two independent coordinates have uniform law `1 / 2`,
realize both zero and positive empirical $\ell_1$ deviations (`0` and `1`), have strictly positive
tail probability, and satisfy Weissman's tail inequality. -/
private theorem exists_nontrivial_weissman_witness_bool :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → (Fin 2 → Bool) → Bool) (p₀ : Bool → ℝ),
      iIndepFun X μ ∧ (∀ k s, μ.real {ω | X k ω = s} = p₀ s) ∧
      (∃ ω₁, empiricalL1Dist X p₀ ω₁ = 0) ∧ (∃ ω₂, empiricalL1Dist X p₀ ω₂ = 1) ∧
      0 < μ.real {ω | 1 ≤ empiricalL1Dist X p₀ ω} ∧
      μ.real {ω | 1 ≤ empiricalL1Dist X p₀ ω} ≤
        Real.exp (-(2 : ℝ) * 1 ^ 2 / 2 + (Fintype.card Bool : ℝ) * Real.log 2) := by
  let ν : Measure Bool := MeasureTheory.uniformProbMeasure id
  have hν_prob : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_uniformProbMeasure id
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ ν)
  let X : Fin 2 → (Fin 2 → Bool) → Bool := fun k ω ↦ ω k
  let p₀ : Bool → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hν_sing : ∀ b : Bool, ν.real {b} = 1 / 2 := fun b ↦ by
    dsimp only [ν]; rw [measureReal_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    cases b <;> simp
  have hX_meas : ∀ k : Fin 2, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun X μ := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ (k : Fin 2) (s : Bool), μ.real {ω | X k ω = s} = p₀ s := fun k s ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ν) k
    have hpre : ({ω : Fin 2 → Bool | X k ω = s} : Set (Fin 2 → Bool)) = (X k) ⁻¹' {s} := rfl
    rw [hpre, measureReal_def, hmp.measure_preimage (measurableSet_singleton s).nullMeasurableSet,
      ← measureReal_def, hν_sing s]
  have hω_tt_dist : empiricalL1Dist X p₀ (fun _ ↦ true) = 1 := by
    rw [empiricalL1Dist_def, Fintype.sum_bool, empiricalFreq_def, empiricalFreq_def,
      Fin.sum_univ_two, Fin.sum_univ_two]; dsimp only [X, p₀]; norm_num
  refine ⟨μ, inferInstance, X, p₀, hindep, hlaw, ?_, ⟨fun _ ↦ true, hω_tt_dist⟩, ?_, ?_⟩
  · refine ⟨fun i ↦ if i = 0 then true else false, ?_⟩
    rw [empiricalL1Dist_def, Fintype.sum_bool, empiricalFreq_def, empiricalFreq_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [X, p₀, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, reduceCtorEq]; norm_num
  · let ω_tt : Fin 2 → Bool := fun _ ↦ true
    have hmem : ({ω_tt} : Set (Fin 2 → Bool)) ⊆ {ω | 1 ≤ empiricalL1Dist X p₀ ω} := by
      intro ω hω; rw [Set.mem_singleton_iff.mp hω]; exact hω_tt_dist.ge
    have hsing_pos : 0 < μ.real {ω_tt} := by
      have hprod : ({ω_tt} : Set (Fin 2 → Bool)) = Set.univ.pi (fun _ : Fin 2 ↦ {true}) := by
        ext ω; simp [funext_iff, Fin.forall_fin_two, ω_tt]
      rw [measureReal_def, hprod, Measure.pi_pi, Fin.prod_univ_two]
      have ht : ν {true} = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν {true}), ← measureReal_def, hν_sing true]
      rw [ht, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
    exact hsing_pos.trans_le (measureReal_mono hmem)
  · exact weissman_l1_tail_le (by decide) (fun k ↦ (hX_meas k).aemeasurable) hindep hlaw zero_le_one

/-- **Strict optimality of Dobrushin's overlap coupling on `Fin 2`.** For `p = ![3/4, 1/4]` and
`q = ![1/2, 1/2]` under the discrete metric `d i j = if i = j then 0 else 1` (`D_max = 1`),
`discreteDobrushinCoupling p q` attains `(D_max / 2) * ∑ s, |p s - q s| = 1 / 4` with equality,
strictly beating the independent product coupling (`1 / 2`). -/
theorem exists_discreteDobrushinCoupling_strict_lt_product_finTwo :
    ∃ (p q : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ),
      MeasureTheory.IsWeightVec p ∧ MeasureTheory.IsWeightVec q ∧
      (∀ s, d s s = 0) ∧ (∀ s s', d s s' ≤ 1) ∧
      MeasureTheory.IsDiscreteCoupling p q (discreteDobrushinCoupling p q) ∧
      ∑ s, ∑ s', d s s' * discreteDobrushinCoupling p q s s' = (1 / 2 : ℝ) * ∑ s, |p s - q s| ∧
      ∑ s, ∑ s', d s s' * discreteDobrushinCoupling p q s s' <
        ∑ s, ∑ s', d s s' * (p s * q s') := by
  let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 4
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let d : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  have hp : MeasureTheory.IsWeightVec p :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hq : MeasureTheory.IsWeightVec q := ⟨fun _ ↦ by norm_num [q], by simp [q]⟩
  refine ⟨p, q, d, hp, hq, fun s ↦ by simp [d],
    fun s s' ↦ by dsimp only [d]; split_ifs <;> norm_num,
    isDiscreteCoupling_discreteDobrushinCoupling hp hq, ?_, ?_⟩ <;>
  · simp [Fin.sum_univ_two, discreteDobrushinCoupling_def, p, q, d]; norm_num

/-- **Negative witness on `Fin 2` (necessity of `d s s = 0`).** Without `∀ s, d s s = 0`, no
discrete coupling can satisfy the diameter–$\ell_1$ transport inequality at `p = q`. -/
theorem exists_no_coupling_le_half_diam_mul_l1_without_zero_diag_finTwo :
    ∃ (p : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ),
      MeasureTheory.IsWeightVec p ∧ (∀ s s', 0 ≤ d s s' ∧ d s s' ≤ 1) ∧
      ¬ ∃ θ : Fin 2 → Fin 2 → ℝ, MeasureTheory.IsDiscreteCoupling p p θ ∧
          ∑ s, ∑ s', d s s' * θ s s' ≤ (1 / 2 : ℝ) * ∑ s, |p s - p s| := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hp : MeasureTheory.IsWeightVec p := ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  refine ⟨p, d, hp, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun ⟨θ, hθ, hle⟩ ↦ ?_⟩
  have hsum1 : ∑ s, ∑ s', d s s' * θ s s' = 1 := by
    simp only [d, one_mul]; exact hθ.sum_sum_eq_one hp
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, hsum1] at hle; linarith

/-- **Negative witness on `Fin 2` (necessity of equal total mass in Scheffé's identity).** -/
theorem exists_l1Dist_ne_two_mul_sum_filter_of_sum_ne_finTwo :
    ∃ p q : Fin 2 → ℝ, (∀ s, 0 ≤ p s) ∧ (∀ s, 0 ≤ q s) ∧
      ∑ s : Fin 2, |q s - p s| ≠
        2 * ∑ s ∈ Finset.univ.filter (fun s ↦ p s ≤ q s), (q s - p s) := by
  refine ⟨fun _ ↦ 0, fun i ↦ if i = 0 then 1 else 0, fun _ ↦ le_rfl,
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hfilt : Finset.univ.filter (fun s : Fin 2 ↦ (0 : ℝ) ≤ (if s = 0 then 1 else 0)) =
      Finset.univ := by ext s; fin_cases s <;> simp
  rw [hfilt]; simp [Fin.sum_univ_two]

end Witnesses

end ProbabilityTheory
