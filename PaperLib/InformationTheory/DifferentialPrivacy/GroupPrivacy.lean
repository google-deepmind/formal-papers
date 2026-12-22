module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability

/-!
# Discrete Bridges, Randomized-Response Witnesses, and Multi-Step Group Privacy

This module establishes the discrete-to-measure bridges for $n$-sample differential privacy,
constructs the `[DecidableEq]`-free binary randomized-response mechanism together with
dataset-dependent private witnesses on nontrivial carriers, and develops $k$-step,
`hammingDist`-step, and full $n$-sample group privacy together with Kullback--Leibler divergence,
signed-measure total variation (`MeasureTheory.tvDist`), and finite-outcome singleton $\ell_1$ and
`ProbabilityTheory.finTvDist` bounds:

1. **Hamming-distance-one equivalence and discrete Markov kernel bridges**: equivalence of
   $(\alpha, \beta)$-differential privacy under `AdjacentDatasets` and `HammingDistOne` for
   finite-measure rules ($\alpha, \beta \ge 0$), finiteness of $\sigma$-finite measures on finite
   outcome spaces, and exact equivalences between `IsDifferentiallyPrivate` and `IsApproxDP` for
   both `IsDiscreteMarkovKernel.toMeasure` and singleton mass kernels $y \mapsto A(S)(\{y\})$.
2. **Binary randomized-response mechanism and dataset-dependent witnesses**: the indicator-defined
   binary randomized-response kernel `bernoulliRandomizedResponse` (requiring no `DecidableEq`
   assumption on the sample domain), its Markov kernel and sharp $\alpha$-pure differential privacy
   guarantees, and dataset-dependent `[Nontrivial]` witnesses for `IsSeedDifferentiallyPrivate` and
   `IsDifferentiallyPrivate`.
3. **Multi-step, Hamming-distance, and full $n$-sample group privacy**: pure $(k \alpha, 0)$ and
   approximate $(k \alpha, k e^{k \alpha} \beta)$ group privacy along $k$-step `AdjChain`s,
   `hammingDist`-step and $n$-step dataset chain connectivity, and full $n$-sample KL divergence,
   dimension-free `MeasureTheory.tvDist`, singleton $\ell_1$, and `ProbabilityTheory.finTvDist`
   bounds.

## Main declarations

- `InformationTheory.isDifferentiallyPrivate_iff_hammingDistOne`,
  `InformationTheory.isDifferentiallyPrivate_toMeasure_iff`,
  `InformationTheory.isDifferentiallyPrivate_iff_isApproxDP_measureReal_singleton`: bridges between
  measure-theoretic differential privacy, `HammingDistOne`, and discrete `IsApproxDP`.
- `InformationTheory.bernoulliRandomizedResponse`,
  `InformationTheory.isDiscreteMarkovKernel_bernoulliRandomizedResponse`,
  `InformationTheory.isPureDP_bernoulliRandomizedResponse`,
  `InformationTheory.exists_isSeedDifferentiallyPrivate`,
  `InformationTheory.exists_isDifferentiallyPrivate`: binary randomized-response mechanism and
  dataset-dependent private witnesses on nontrivial sample and outcome spaces.
- `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain`,
  `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain_approx`,
  `InformationTheory.adjChain_adjacentDatasets_hammingDist`,
  `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_hammingDist_zero`,
  `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_hammingDist`: $k$-step and
  `hammingDist`-step group privacy.
- `InformationTheory.adjChain_adjacentDatasets_full`,
  `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_all`,
  `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_all_zero`,
  `InformationTheory.IsDifferentiallyPrivate.klDiv_all_le`,
  `InformationTheory.IsDifferentiallyPrivate.tvDist_all_le`,
  `InformationTheory.IsDifferentiallyPrivate.sum_abs_measureReal_singleton_sub_le`,
  `InformationTheory.IsDifferentiallyPrivate.finTvDist_measureReal_singleton_le`: full $n$-sample
  group privacy and divergence/total-variation bounds across arbitrary dataset pairs.

## References

* Achraf Azize, Yulian Wu, Junya Honda, Francesco Orabona, Shinji Ito, et al., *Optimal Regret
  of Bernoulli Bandits under Global Differential Privacy*, arXiv:2505.05613 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Hamming-distance-one equivalence and discrete Markov kernel bridges -/

section HammingOneBridge

variable {Z R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y] {n : ℕ}

/-- For $\alpha, \beta \ge 0$ and a finite-measure-valued learning rule $A$ on $Z^n$,
$(\alpha, \beta)$-differential privacy under `AdjacentDatasets` is equivalent to
$(\alpha, \beta)$-indistinguishability across all dataset pairs at exact Hamming distance $1$
(`HammingDistOne`). -/
theorem isDifferentiallyPrivate_iff_hammingDistOne {A : (Fin n → Z) → Measure Y}
    [∀ S, IsFiniteMeasure (A S)] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsDifferentiallyPrivate A α β ↔
      ∀ S S' : Fin n → Z, HammingDistOne S S' →
        IsApproxIndistinguishable α β (A S) (A S') := by
  rw [isDifferentiallyPrivate_iff]
  refine ⟨fun h S S' hHam ↦ h S S' hHam.adjacentDatasets, fun h S S' hAdj ↦ ?_⟩
  rcases hAdj.eq_or_hammingDistOne with rfl | hHam
  · exact isApproxIndistinguishable_refl (A S) hα hβ
  · exact h S S' hHam

/-- For $\alpha, \beta \ge 0$ and a seed-based learning rule $A : Z^n \times R \to Y$ with
measurable dataset fibers under a finite seed measure $\mu_R$, `IsSeedDifferentiallyPrivate` is
equivalent to $(\alpha, \beta)$-indistinguishability across `HammingDistOne` dataset pairs. -/
theorem isSeedDifferentiallyPrivate_iff_hammingDistOne {A : (Fin n → Z) → R → Y}
    {μR : Measure R} [IsFiniteMeasure μR] (hA : ∀ S, Measurable (A S))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsSeedDifferentiallyPrivate A μR α β ↔
      ∀ S S' : Fin n → Z, HammingDistOne S S' →
        IsApproxIndistinguishable α β (μR.map (A S)) (μR.map (A S')) := by
  have : ∀ S, IsFiniteMeasure (μR.map (A S)) := fun S ↦ ⟨by
    rw [Measure.map_apply (hA S) MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top _ _⟩
  rw [isSeedDifferentiallyPrivate_iff, isDifferentiallyPrivate_iff_hammingDistOne hα hβ]

end HammingOneBridge

section DiscreteKernelBridges

variable {Z Y : Type*} {n : ℕ}

/-- Bridge equating measure-theoretic $(\alpha, \beta)$-differential privacy of the induced
probability-measure kernel `IsDiscreteMarkovKernel.toMeasure` with discrete
$(\alpha, \beta)$-differential privacy (`IsApproxDP`) of a discrete Markov kernel $M$ on a finite
measurable space $Y$ with measurable singletons. -/
theorem isDifferentiallyPrivate_toMeasure_iff [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {M : (Fin n → Z) → Y → ℝ} (hM : IsDiscreteMarkovKernel M)
    (α β : ℝ) :
    IsDifferentiallyPrivate hM.toMeasure α β ↔ IsApproxDP AdjacentDatasets M α β := by
  rw [isDifferentiallyPrivate_iff, isApproxDP_iff]
  refine ⟨fun h S S' hAdj T ↦ ?_, fun h S S' hAdj ↦ ?_⟩
  · have hT := ((h S S' hAdj).approxIndistinguishableReal T.measurableSet).1
    rwa [hM.measureReal_toMeasure_finset, hM.measureReal_toMeasure_finset] at hT
  · classical
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    let T : Finset Y := Finset.univ.filter (· ∈ E)
    have hE : E = (T : Set Y) := by ext y; simp [T]
    rw [hE, hM.measureReal_toMeasure_finset, hM.measureReal_toMeasure_finset,
      approxIndistinguishableReal_iff]
    exact ⟨h hAdj T, h hAdj.symm T⟩

/-- Lifting a discrete $(\alpha, \beta)$-differentially private Markov kernel $M$ via
`IsDiscreteMarkovKernel.toMeasure` yields a measure-theoretically
$(\alpha, \beta)$-differentially private learning rule. -/
theorem IsApproxDP.isDifferentiallyPrivate_toMeasure [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {M : (Fin n → Z) → Y → ℝ} {α β : ℝ}
    (hDP : IsApproxDP AdjacentDatasets M α β) (hM : IsDiscreteMarkovKernel M) :
    IsDifferentiallyPrivate hM.toMeasure α β :=
  (isDifferentiallyPrivate_toMeasure_iff hM α β).mpr hDP

/-- Lifting a discrete $\alpha$-pure differentially private Markov kernel $M$ via
`IsDiscreteMarkovKernel.toMeasure` yields a measure-theoretically $(\alpha, 0)$-differentially
private learning rule. -/
theorem IsPureDP.isDifferentiallyPrivate_toMeasure [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {M : (Fin n → Z) → Y → ℝ} {α : ℝ}
    (hDP : IsPureDP AdjacentDatasets M α) (hM : IsDiscreteMarkovKernel M) :
    IsDifferentiallyPrivate hM.toMeasure α 0 :=
  (isDifferentiallyPrivate_toMeasure_iff hM α 0).mpr (isPureDP_iff.mp hDP)

/-- Every $\sigma$-finite measure on a finite measurable space is a finite measure. -/
lemma isFiniteMeasure_of_finite_sigmaFinite [Finite Y] [MeasurableSpace Y] (P : Measure Y)
    [SigmaFinite P] : IsFiniteMeasure P := by
  cases nonempty_fintype Y
  have hex : ∀ y : Y, ∃ i : ℕ, y ∈ spanningSets P i := fun y ↦
    Set.mem_iUnion.mp ((iUnion_spanningSets P).symm ▸ Set.mem_univ y)
  choose idx hidx using hex
  have hsub : (Set.univ : Set Y) ⊆ ⋃ y : Y, spanningSets P (idx y) :=
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hidx y⟩
  refine ⟨lt_of_le_of_lt (measure_mono hsub) ?_⟩
  refine lt_of_le_of_lt (measure_iUnion_fintype_le P _) ?_
  exact ENNReal.sum_lt_top.mpr fun y _ ↦ measure_spanningSets_lt_top P (idx y)

/-- On a finite measurable space $Y$ with measurable singletons, a measure-valued learning rule $A$
on $Z^n$ with $\sigma$-finite output measures satisfies `IsDifferentiallyPrivate` at
$(\alpha, \beta)$ if and only if its real singleton kernel $(S, y) \mapsto A(S)(\{y\})$ satisfies
discrete `IsApproxDP` under `AdjacentDatasets`. -/
theorem isDifferentiallyPrivate_iff_isApproxDP_measureReal_singleton
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (A : (Fin n → Z) → Measure Y) [∀ S, SigmaFinite (A S)] (α β : ℝ) :
    IsDifferentiallyPrivate A α β ↔
      IsApproxDP AdjacentDatasets (fun S y ↦ (A S).real {y}) α β := by
  cases nonempty_fintype Y
  rw [isDifferentiallyPrivate_iff, isApproxDP_iff]
  refine ⟨fun h S S' hAdj E ↦ ?_, fun h S S' hAdj ↦ ?_⟩
  · rw [MeasureTheory.sum_measureReal_singleton, MeasureTheory.sum_measureReal_singleton]
    exact ((h S S' hAdj).approxIndistinguishableReal E.measurableSet).1
  · classical
    have : IsFiniteMeasure (A S) := isFiniteMeasure_of_finite_sigmaFinite (A S)
    have : IsFiniteMeasure (A S') := isFiniteMeasure_of_finite_sigmaFinite (A S')
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    let T : Finset Y := Finset.univ.filter (· ∈ E)
    have hE : E = (T : Set Y) := by ext y; simp [T]
    rw [hE, measureReal_finset_eq_sum_singleton (A S) T,
      measureReal_finset_eq_sum_singleton (A S') T, approxIndistinguishableReal_iff]
    exact ⟨h hAdj T, h hAdj.symm T⟩

/-- On a finite measurable space $Y$ with measurable singletons, $(\alpha, 0)$-differential privacy
of a $\sigma$-finite measure-valued rule $A$ is equivalent to discrete `IsPureDP` of its singleton
mass kernel $(S, y) \mapsto A(S)(\{y\})$. -/
theorem isDifferentiallyPrivate_zero_iff_isPureDP_measureReal_singleton
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (A : (Fin n → Z) → Measure Y) [∀ S, SigmaFinite (A S)] (α : ℝ) :
    IsDifferentiallyPrivate A α 0 ↔
      IsPureDP AdjacentDatasets (fun S y ↦ (A S).real {y}) α := by
  rw [isPureDP_iff, isDifferentiallyPrivate_iff_isApproxDP_measureReal_singleton]

end DiscreteKernelBridges

/-! ### Binary randomized-response kernel and dataset-dependent private witnesses -/

section RandomizedResponse

variable {Z Y : Type*} {n : ℕ}

/-- Dataset-dependent binary randomized-response kernel on $n$-sample datasets ($n \ge 1$) without
requiring `DecidableEq Z`: assigns probability $e^\alpha / (1 + e^\alpha)$ to the truth value
$b \in \mathrm{Bool}$ matching $S(0) = z_0$ and $1 / (1 + e^\alpha)$ to the opposite truth value. -/
noncomputable def bernoulliRandomizedResponse [NeZero n] (z₀ : Z) (α : ℝ)
    (S : Fin n → Z) (b : Bool) : ℝ :=
  {b' : Bool | b' = true ↔ S 0 = z₀}.indicator (fun _ ↦ Real.exp α / (1 + Real.exp α)) b +
    {b' : Bool | ¬ (b' = true ↔ S 0 = z₀)}.indicator (fun _ ↦ 1 / (1 + Real.exp α)) b

/-- Unfolding formula for `InformationTheory.bernoulliRandomizedResponse`. -/
lemma bernoulliRandomizedResponse_def [NeZero n] (z₀ : Z) (α : ℝ) :
    bernoulliRandomizedResponse (n := n) z₀ α =
      fun S b ↦
        {b' : Bool | b' = true ↔ S 0 = z₀}.indicator (fun _ ↦ Real.exp α / (1 + Real.exp α)) b +
          {b' : Bool | ¬ (b' = true ↔ S 0 = z₀)}.indicator (fun _ ↦ 1 / (1 + Real.exp α)) b :=
  by rfl

/-- Pointwise evaluation of `InformationTheory.bernoulliRandomizedResponse`. -/
@[grind =]
lemma bernoulliRandomizedResponse_apply [NeZero n] (z₀ : Z) (α : ℝ) (S : Fin n → Z) (b : Bool) :
    bernoulliRandomizedResponse z₀ α S b =
      {b' : Bool | b' = true ↔ S 0 = z₀}.indicator (fun _ ↦ Real.exp α / (1 + Real.exp α)) b +
        {b' : Bool | ¬ (b' = true ↔ S 0 = z₀)}.indicator (fun _ ↦ 1 / (1 + Real.exp α)) b :=
  by rfl

/-- Evaluation of `bernoulliRandomizedResponse` when
$b = \mathrm{true} \leftrightarrow S(0) = z_0$. -/
lemma bernoulliRandomizedResponse_of_iff [NeZero n] {z₀ : Z} (α : ℝ) {S : Fin n → Z} {b : Bool}
    (h : b = true ↔ S 0 = z₀) :
    bernoulliRandomizedResponse z₀ α S b = Real.exp α / (1 + Real.exp α) := by
  rw [bernoulliRandomizedResponse_apply, Set.indicator_of_mem h,
    Set.indicator_of_notMem (not_not.mpr h), add_zero]

/-- Evaluation of `bernoulliRandomizedResponse` when
$\neg(b = \mathrm{true} \leftrightarrow S(0) = z_0)$. -/
lemma bernoulliRandomizedResponse_of_not_iff [NeZero n] {z₀ : Z} (α : ℝ) {S : Fin n → Z} {b : Bool}
    (h : ¬ (b = true ↔ S 0 = z₀)) :
    bernoulliRandomizedResponse z₀ α S b = 1 / (1 + Real.exp α) := by
  rw [bernoulliRandomizedResponse_apply, Set.indicator_of_notMem h,
    Set.indicator_of_mem h, zero_add]

/-- On the constant dataset $S \equiv z_0$, `bernoulliRandomizedResponse` assigns probability
$e^\alpha / (1 + e^\alpha)$ to `true`. -/
@[simp, grind =]
lemma bernoulliRandomizedResponse_const_true [NeZero n] (z₀ : Z) (α : ℝ) :
    bernoulliRandomizedResponse z₀ α (fun _ : Fin n ↦ z₀) true =
      Real.exp α / (1 + Real.exp α) :=
  bernoulliRandomizedResponse_of_iff α ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- On the constant dataset $S \equiv z_0$, `bernoulliRandomizedResponse` assigns probability
$1 / (1 + e^\alpha)$ to `false`. -/
@[simp, grind =]
lemma bernoulliRandomizedResponse_const_false [NeZero n] (z₀ : Z) (α : ℝ) :
    bernoulliRandomizedResponse z₀ α (fun _ : Fin n ↦ z₀) false = 1 / (1 + Real.exp α) :=
  bernoulliRandomizedResponse_of_not_iff α (by simp)

/-- Conditional expression for `InformationTheory.bernoulliRandomizedResponse` when $Z$ has
decidable equality. -/
lemma bernoulliRandomizedResponse_eq_ite [DecidableEq Z] [NeZero n] (z₀ : Z) (α : ℝ)
    (S : Fin n → Z) (b : Bool) :
    bernoulliRandomizedResponse z₀ α S b =
      if b = decide (S 0 = z₀) then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α) := by
  by_cases hS : S 0 = z₀ <;> cases b
  · simpa [hS] using bernoulliRandomizedResponse_of_not_iff α (by simp [hS])
  · simpa [hS] using bernoulliRandomizedResponse_of_iff α (by simp [hS])
  · simpa [hS] using bernoulliRandomizedResponse_of_iff α (by simp [hS])
  · simpa [hS] using bernoulliRandomizedResponse_of_not_iff α (by simp [hS])

/-- The binary randomized-response mechanism `bernoulliRandomizedResponse` is a discrete Markov
kernel for every parameter $\alpha \in \mathbb{R}$. -/
lemma isDiscreteMarkovKernel_bernoulliRandomizedResponse [NeZero n] (z₀ : Z) (α : ℝ) :
    IsDiscreteMarkovKernel (bernoulliRandomizedResponse (n := n) z₀ α) := by
  classical
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun S b ↦ ?_, fun S ↦ ?_⟩
  · rw [bernoulliRandomizedResponse_eq_ite]
    split_ifs <;> positivity
  · rw [Fintype.sum_bool, bernoulliRandomizedResponse_eq_ite, bernoulliRandomizedResponse_eq_ite]
    by_cases hS : S 0 = z₀
    · simp only [hS, decide_true, Bool.false_eq_true, ↓reduceIte]
      field_simp [hden.ne']
      ring
    · simp only [hS, decide_false, Bool.true_eq_false, ↓reduceIte]
      field_simp [hden.ne']

/-- For $\alpha \ge 0$, `bernoulliRandomizedResponse` satisfies discrete pure $\alpha$-differential
privacy (`IsPureDP`) under `AdjacentDatasets`. -/
lemma isPureDP_bernoulliRandomizedResponse [NeZero n] (z₀ : Z) {α : ℝ} (hα : 0 ≤ α) :
    IsPureDP AdjacentDatasets (bernoulliRandomizedResponse (n := n) z₀ α) α := by
  classical
  rw [isPureDP_iff, isApproxDP_iff]
  intro S S' _ T
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  have hp_eq : Real.exp α / (1 + Real.exp α) = Real.exp α * (1 / (1 + Real.exp α)) := by ring
  have hq_le : 1 / (1 + Real.exp α) ≤ Real.exp α / (1 + Real.exp α) :=
    div_le_div_of_nonneg_right (Real.one_le_exp hα) hden.le
  have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα
  rw [add_zero, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [bernoulliRandomizedResponse_eq_ite, bernoulliRandomizedResponse_eq_ite]
  split_ifs <;> nlinarith

/-- Sharpness and negative witness on a nontrivial sample domain $Z$: for $n \ge 1$ and any
$\alpha' < \alpha$, `bernoulliRandomizedResponse` with parameter $\alpha$ is not $\alpha'$-pure
differentially private under `AdjacentDatasets`. -/
lemma not_isPureDP_bernoulliRandomizedResponse_of_lt [Nontrivial Z] [NeZero n] (z₀ : Z)
    {α α' : ℝ} (hlt : α' < α) :
    ¬ IsPureDP AdjacentDatasets (bernoulliRandomizedResponse (n := n) z₀ α) α' := by
  classical
  obtain ⟨z₁, hz₁⟩ := exists_ne z₀
  rw [isPureDP_iff, isApproxDP_iff]
  intro hDP
  let S : Fin n → Z := fun _ ↦ z₀
  let S' : Fin n → Z := Function.update S 0 z₁
  have h := hDP (adjacentDatasets_update S 0 z₁) ({true} : Finset Bool)
  simp only [Finset.sum_singleton, add_zero] at h
  rw [bernoulliRandomizedResponse_eq_ite, bernoulliRandomizedResponse_eq_ite] at h
  simp only [S, Function.update_self, hz₁, decide_true, decide_false, Bool.true_eq_false,
    ↓reduceIte] at h
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  have hexp_le : Real.exp α ≤ Real.exp α' := by
    have hmul := mul_le_mul_of_nonneg_right h hden.le
    have h1 : Real.exp α / (1 + Real.exp α) * (1 + Real.exp α) = Real.exp α :=
      div_mul_cancel₀ _ hden.ne'
    have h2 : Real.exp α' * (1 / (1 + Real.exp α)) * (1 + Real.exp α) = Real.exp α' := by
      field_simp [hden.ne']
    linarith
  exact not_le.mpr hlt (Real.exp_le_exp.mp hexp_le)

/-- Over nontrivial sample and outcome spaces with measurable singletons and $n \ge 1$, for every
$\alpha > 0$ and $\beta \ge 0$ there exist a Bernoulli seed probability measure $\mu_R$ on `Bool`
and a dataset-dependent seed-based rule $A : Z^n \times \mathrm{Bool} \to Y$ (producing distinct
output distributions across datasets) satisfying `IsSeedDifferentiallyPrivate`. -/
lemma exists_isSeedDifferentiallyPrivate [Nontrivial Z] [Nontrivial Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [NeZero n] {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∃ (μR : Measure Bool) (A : (Fin n → Z) → Bool → Y) (S₁ S₂ : Fin n → Z),
      IsProbabilityMeasure μR ∧ μR.map (A S₁) ≠ μR.map (A S₂) ∧
        IsSeedDifferentiallyPrivate A μR α β := by
  classical
  obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne Z
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let hM := isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := n) z₀ α
  let hP : IsProbDist (bernoulliRandomizedResponse (n := n) z₀ α (fun _ ↦ z₀)) :=
    isDiscreteMarkovKernel_iff.mp hM (fun _ ↦ z₀)
  let μR : Measure Bool := hP.toPMF.toMeasure
  let A₀ : (Fin n → Z) → Bool → Bool :=
    fun S r ↦ if r then decide (S 0 = z₀) else !decide (S 0 = z₀)
  let f : Bool → Y := fun b ↦ if b then y₀ else y₁
  have hf : Measurable f := measurable_of_finite f
  have hMapEq : ∀ S, μR.map (A₀ S) = hM.toMeasure S := fun S ↦ by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal]
    congr 1
    rw [map_measureReal_apply (measurable_of_finite _) (MeasurableSet.singleton b),
      hM.measureReal_toMeasure_singleton, hP.measureReal_toMeasure_toPMF_eq_sum, Fintype.sum_bool,
      bernoulliRandomizedResponse_eq_ite]
    by_cases hS : S 0 = z₀ <;> cases b <;>
      simp [A₀, hS, Set.indicator, bernoulliRandomizedResponse_const_true,
        bernoulliRandomizedResponse_const_false]
  have hPure := isPureDP_bernoulliRandomizedResponse (n := n) z₀ hα.le
  have hSeed₀ : IsSeedDifferentiallyPrivate A₀ μR α β := by
    rw [isSeedDifferentiallyPrivate_iff, funext hMapEq]
    exact (hPure.isDifferentiallyPrivate_toMeasure hM).mono le_rfl hβ
  refine ⟨μR, fun S r ↦ f (A₀ S r), fun _ ↦ z₀, fun _ ↦ z₁, inferInstance, fun hEq ↦ ?_,
    hSeed₀.map (fun _ ↦ measurable_of_finite _) hf⟩
  have hval := congrArg (fun μ : Measure Y ↦ μ.real {y₀}) hEq
  have hcomp : ∀ T, μR.map (fun r ↦ f (A₀ T r)) = (hM.toMeasure T).map f := fun T ↦ by
    rw [← Function.comp_def f (A₀ T), ← Measure.map_map hf (measurable_of_finite _), hMapEq]
  dsimp only at hval
  rw [hcomp (fun _ ↦ z₀), hcomp (fun _ ↦ z₁),
    map_measureReal_apply hf (MeasurableSet.singleton y₀),
    map_measureReal_apply hf (MeasurableSet.singleton y₀)] at hval
  have hpre : f ⁻¹' ({y₀} : Set Y) = ({true} : Set Bool) := by
    ext b; cases b <;> simp [f, hy.symm]
  rw [hpre, hM.measureReal_toMeasure_singleton, hM.measureReal_toMeasure_singleton,
    bernoulliRandomizedResponse_eq_ite, bernoulliRandomizedResponse_eq_ite] at hval
  simp only [hz.symm, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte] at hval
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  linarith [(div_left_inj₀ hden.ne').mp hval, Real.one_lt_exp_iff.mpr hα]

/-- Over nontrivial sample and outcome spaces with measurable singletons and $n \ge 1$, for every
$\alpha > 0$ and $\beta \ge 0$ there exists a dataset-dependent probability-measure-valued learning
rule on $Z^n$ taking values in `Measure Y` that satisfies `IsDifferentiallyPrivate`. -/
lemma exists_isDifferentiallyPrivate [Nontrivial Z] [Nontrivial Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [NeZero n] {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∃ (A : (Fin n → Z) → Measure Y) (S₁ S₂ : Fin n → Z),
      (∀ S, IsProbabilityMeasure (A S)) ∧ A S₁ ≠ A S₂ ∧ IsDifferentiallyPrivate A α β := by
  obtain ⟨μR, A₀, S₁, S₂, hProb, hNe, hSeed⟩ :=
    exists_isSeedDifferentiallyPrivate (Z := Z) (Y := Y) (n := n) hα hβ
  refine ⟨fun S ↦ μR.map (A₀ S), S₁, S₂, fun S ↦ ⟨?_⟩, hNe,
    (isSeedDifferentiallyPrivate_iff A₀ μR α β).mp hSeed⟩
  rw [Measure.map_apply (measurable_of_finite (A₀ S)) MeasurableSet.univ,
    Set.preimage_univ, @measure_univ _ _ μR hProb]

end RandomizedResponse

/-! ### Multi-step, Hamming-distance, and full $n$-sample group privacy -/

section MultiStepGroupPrivacy

variable {Z R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y] {n : ℕ}

/-- Group privacy for pure $(\alpha, 0)$-differential privacy along a $k$-step adjacency chain: if
$A$ is $(\alpha, 0)$-differentially private and $S, S' \in Z^n$ are connected by a $k$-step
`AdjacentDatasets` chain with $A(S)$ finite, then $A(S) \approx_{k \alpha, 0} A(S')$. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain
    {A : (Fin n → Z) → Measure Y} {α : ℝ} (hA : IsDifferentiallyPrivate A α 0)
    {k : ℕ} {S S' : Fin n → Z} [IsFiniteMeasure (A S)]
    (hChain : AdjChain AdjacentDatasets k S S') :
    IsApproxIndistinguishable (k * α) 0 (A S) (A S') := by
  have hFin : IsFiniteMeasure (A S) := inferInstance
  revert hFin
  induction hChain with
  | zero x =>
    intro hFin
    have : IsFiniteMeasure (A x) := hFin
    simp only [Nat.cast_zero, zero_mul]
    exact isApproxIndistinguishable_zero_zero_refl (A x)
  | @succ k x₀ xₖ x' _ hAdj ih =>
    intro hFin
    replace ih := ih hFin
    have hStep := (isDifferentiallyPrivate_iff A α 0).mp hA xₖ x' hAdj
    have hTrans := ih.trans_zero hStep
    push_cast
    simpa [add_mul] using hTrans

/-- Group privacy for approximate $(\alpha, \beta)$-differential privacy along a $k$-step adjacency
chain: if $A$ is $(\alpha, \beta)$-differentially private with $\alpha, \beta \ge 0$ and
$S, S' \in Z^n$ are connected by a $k$-step `AdjacentDatasets` chain with $A(S)$ finite, then
$A(S) \approx_{k \alpha,\, k e^{k \alpha} \beta} A(S')$. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain_approx
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {k : ℕ} {S S' : Fin n → Z} [IsFiniteMeasure (A S)]
    (hChain : AdjChain AdjacentDatasets k S S') :
    IsApproxIndistinguishable (k * α) (k * Real.exp (k * α) * β) (A S) (A S') := by
  have hFin : IsFiniteMeasure (A S) := inferInstance
  revert hFin
  induction hChain with
  | zero x =>
    intro hFin
    have : IsFiniteMeasure (A x) := hFin
    simp only [Nat.cast_zero, zero_mul]
    exact isApproxIndistinguishable_zero_zero_refl (A x)
  | @succ k x₀ xₖ x' _ hAdj ih =>
    intro hFin
    replace ih := ih hFin
    have hStep := (isDifferentiallyPrivate_iff A α β).mp hA xₖ x' hAdj
    rw [isApproxIndistinguishable_iff]
    refine ⟨ih.measure_univ_ne_top_left, hStep.measure_univ_ne_top_right, fun E hE ↦ ?_⟩
    have h1 := (ih.approxIndistinguishableReal hE).le_exp_add_mul_add
      (hStep.approxIndistinguishableReal hE)
    have h2 := (hStep.approxIndistinguishableReal hE).symm.le_exp_add_mul_add
      (ih.approxIndistinguishableReal hE).symm
    have hexp_le : Real.exp ((k : ℝ) * α) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * α) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    have hexp_one : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * α) := Real.one_le_exp (by positivity)
    have hexp_add : Real.exp ((k : ℝ) * α) * Real.exp α = Real.exp (((k + 1 : ℕ) : ℝ) * α) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have hk_add : (k : ℝ) * α + α = ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring
    have hk_add' : α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring
    rw [hk_add] at h1
    rw [hk_add'] at h2
    have hexp_α_eq : Real.exp α * ((k : ℝ) * Real.exp ((k : ℝ) * α) * β) =
        (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * α) * β := by
      linear_combination (k : ℝ) * β * hexp_add
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
    rw [approxIndistinguishableReal_iff]
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · linear_combination ((k : ℝ) + 1) * β * hexp_le -
        Real.exp (((k + 1 : ℕ) : ℝ) * α) * β * hk_cast
    · linear_combination hexp_α_eq + β * hexp_one -
        Real.exp (((k + 1 : ℕ) : ℝ) * α) * β * hk_cast

/-- Any two $n$-sample datasets $S, S' \in Z^n$ over a domain with decidable equality are connected
by a `hammingDist`-step `AdjacentDatasets` chain. -/
theorem adjChain_adjacentDatasets_hammingDist [DecidableEq Z] (S S' : Fin n → Z) :
    AdjChain AdjacentDatasets (hammingDist S S') S S' := by
  generalize hk : hammingDist S S' = k
  induction k generalizing S S' with
  | zero =>
    rw [hammingDist_eq_zero] at hk
    subst hk
    exact AdjChain.zero S
  | succ k ih =>
    have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ S i ≠ S' i).card := by
      rw [← hammingDist, hk]
      exact Nat.succ_pos k
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    have hne : S i₀ ≠ S' i₀ := (Finset.mem_filter.mp hi₀).2
    let T : Fin n → Z := Function.update S' i₀ (S i₀)
    have hfilter : (Finset.univ.filter fun i : Fin n ↦ S i ≠ S' i) =
        insert i₀ (Finset.univ.filter fun i : Fin n ↦ S i ≠ T i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, T]
      by_cases hi : i = i₀
      · subst hi; simp [hne]
      · simp [hi]
    have hnotMem : i₀ ∉ Finset.univ.filter fun i : Fin n ↦ S i ≠ T i := by simp [T]
    have hcard : hammingDist S T = k := by
      have h1 : hammingDist S S' = hammingDist S T + 1 := by
        simp only [hammingDist]
        rw [hfilter, Finset.card_insert_of_notMem hnotMem]
      omega
    exact AdjChain.succ (ih S T hcard) ((adjacentDatasets_update S' i₀ (S i₀)).symm)

/-- Sharp `hammingDist`-step group privacy for pure $(\alpha, 0)$-differential privacy: for any
$S, S' \in Z^n$ with $A(S)$ finite, $A(S) \approx_{d_H(S, S') \alpha, 0} A(S')$. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_hammingDist_zero [DecidableEq Z]
    {A : (Fin n → Z) → Measure Y} {α : ℝ}
    (hA : IsDifferentiallyPrivate A α 0) (S S' : Fin n → Z) [IsFiniteMeasure (A S)] :
    IsApproxIndistinguishable (hammingDist S S' * α) 0 (A S) (A S') :=
  hA.isApproxIndistinguishable_of_adjChain (adjChain_adjacentDatasets_hammingDist S S')

/-- Sharp `hammingDist`-step group privacy for $(\alpha, \beta)$-differential privacy
($\alpha, \beta \ge 0$): for any $S, S' \in Z^n$ with $A(S)$ finite,
$A(S) \approx_{d_H(S, S') \alpha,\, d_H(S, S') e^{d_H(S, S') \alpha} \beta} A(S')$. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_hammingDist [DecidableEq Z]
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (S S' : Fin n → Z)
    [IsFiniteMeasure (A S)] :
    IsApproxIndistinguishable (hammingDist S S' * α)
      (hammingDist S S' * Real.exp (hammingDist S S' * α) * β) (A S) (A S') :=
  hA.isApproxIndistinguishable_of_adjChain_approx hα hβ
    (adjChain_adjacentDatasets_hammingDist S S')

/-- `hammingDist`-step Kullback--Leibler divergence bound for pure $(\alpha, 0)$-differential
privacy: if $A(S)$ and $A(S')$ are probability measures, then
$\mathrm{KL}(A(S) \Vert A(S')) \le d_H(S, S') \alpha$ in $[0, \infty]$. -/
theorem IsDifferentiallyPrivate.klDiv_hammingDist_le [DecidableEq Z]
    {A : (Fin n → Z) → Measure Y} {α : ℝ}
    (hA : IsDifferentiallyPrivate A α 0) (S S' : Fin n → Z)
    [IsProbabilityMeasure (A S)] [IsProbabilityMeasure (A S')] :
    klDiv (A S) (A S') ≤ ENNReal.ofReal (hammingDist S S' * α) :=
  (hA.isApproxIndistinguishable_hammingDist_zero S S').klDiv_le

/-- `hammingDist`-step signed-measure total variation bound for $(\alpha, \beta)$-differential
privacy ($\alpha, \beta \ge 0$): for probability measures $A(S), A(S')$ at $d = d_H(S, S')$,
$\mathrm{tvDist}(A(S), A(S')) \le 2\bigl((e^{d \alpha} - 1) + d e^{d \alpha} \beta\bigr)$. -/
theorem IsDifferentiallyPrivate.tvDist_hammingDist_le [DecidableEq Z]
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (S S' : Fin n → Z)
    [IsProbabilityMeasure (A S)] [IsProbabilityMeasure (A S')] :
    MeasureTheory.tvDist (A S) (A S') ≤
      2 * ((Real.exp (hammingDist S S' * α) - 1) +
        hammingDist S S' * Real.exp (hammingDist S S' * α) * β) :=
  (hA.isApproxIndistinguishable_hammingDist hα hβ S S').tvDist_le
    (mul_nonneg (Nat.cast_nonneg _) hα) (by positivity)

/-- If two datasets $S, S' \in Z^n$ agree on all coordinates $i \ge k$ (for $k \le n$), then they
are connected by a $k$-step `AdjacentDatasets` chain. -/
lemma adjChain_adjacentDatasets_of_forall_ge {k : ℕ} (hk : k ≤ n) (S S' : Fin n → Z)
    (hEq : ∀ i : Fin n, k ≤ i.val → S i = S' i) :
    AdjChain AdjacentDatasets k S S' := by
  induction k generalizing S S' with
  | zero =>
    have hSame : S = S' := funext fun i ↦ hEq i (Nat.zero_le i.val)
    subst hSame
    exact AdjChain.zero S
  | succ k ih =>
    let i₀ : Fin n := ⟨k, hk⟩
    let T : Fin n → Z := Function.update S' i₀ (S i₀)
    have hST : AdjChain AdjacentDatasets k S T := by
      refine ih (Nat.le_of_succ_le hk) S T fun i hi ↦ ?_
      rcases eq_or_lt_of_le hi with hki | hki
      · have hi₀ : i = i₀ := Fin.ext hki.symm
        subst hi₀
        simp [T]
      · have hne : i ≠ i₀ := fun h ↦ by
          have := congrArg Fin.val h
          dsimp [i₀] at this
          omega
        dsimp only [T]
        rw [Function.update_of_ne hne (S i₀) S']
        exact hEq i hki
    exact AdjChain.succ hST ((adjacentDatasets_update S' i₀ (S i₀)).symm)

/-- Any two $n$-sample datasets $S, S' \in Z^n$ are connected by an $n$-step `AdjacentDatasets`
chain without requiring decidable equality on $Z$. -/
theorem adjChain_adjacentDatasets_full (S S' : Fin n → Z) :
    AdjChain AdjacentDatasets n S S' :=
  adjChain_adjacentDatasets_of_forall_ge le_rfl S S' fun i hi ↦ absurd i.isLt (not_lt.mpr hi)

/-- Full $n$-sample group privacy for $(\alpha, \beta)$-differential privacy
($\alpha, \beta \ge 0$):
for any two datasets $S, S' \in Z^n$ with $A(S)$ finite,
$A(S) \approx_{n \alpha,\, n e^{n \alpha} \beta} A(S')$. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_all
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (S S' : Fin n → Z)
    [IsFiniteMeasure (A S)] :
    IsApproxIndistinguishable (n * α) (n * Real.exp (n * α) * β) (A S) (A S') :=
  hA.isApproxIndistinguishable_of_adjChain_approx hα hβ (adjChain_adjacentDatasets_full S S')

/-- Full $n$-sample group privacy for pure $(\alpha, 0)$-differential privacy: for any two datasets
$S, S' \in Z^n$ with $A(S)$ finite, $A(S) \approx_{n \alpha, 0} A(S')$. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_all_zero
    {A : (Fin n → Z) → Measure Y} {α : ℝ}
    (hA : IsDifferentiallyPrivate A α 0) (S S' : Fin n → Z) [IsFiniteMeasure (A S)] :
    IsApproxIndistinguishable (n * α) 0 (A S) (A S') :=
  hA.isApproxIndistinguishable_of_adjChain (adjChain_adjacentDatasets_full S S')

/-- Full $n$-sample Kullback--Leibler divergence bound for pure $(\alpha, 0)$-differential privacy:
for any two datasets $S, S' \in Z^n$ whose outputs $A(S), A(S')$ are probability measures,
$\mathrm{KL}(A(S) \Vert A(S')) \le n \alpha$ in $[0, \infty]$. -/
theorem IsDifferentiallyPrivate.klDiv_all_le
    {A : (Fin n → Z) → Measure Y} {α : ℝ}
    (hA : IsDifferentiallyPrivate A α 0) (S S' : Fin n → Z)
    [IsProbabilityMeasure (A S)] [IsProbabilityMeasure (A S')] :
    klDiv (A S) (A S') ≤ ENNReal.ofReal (n * α) :=
  (hA.isApproxIndistinguishable_all_zero S S').klDiv_le

/-- Dimension-free full $n$-sample signed-measure total variation bound: if $A$ is
$(\alpha, \beta)$-differentially private ($\alpha, \beta \ge 0$) and $A(S), A(S')$ are probability
measures on $Y$, then
$\mathrm{tvDist}(A(S), A(S')) \le 2\bigl((e^{n \alpha} - 1) + n e^{n \alpha} \beta\bigr)$. -/
theorem IsDifferentiallyPrivate.tvDist_all_le
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (S S' : Fin n → Z)
    [IsProbabilityMeasure (A S)] [IsProbabilityMeasure (A S')] :
    MeasureTheory.tvDist (A S) (A S') ≤
      2 * ((Real.exp (n * α) - 1) + n * Real.exp (n * α) * β) :=
  (hA.isApproxIndistinguishable_all hα hβ S S').tvDist_le
    (mul_nonneg (Nat.cast_nonneg n) hα) (by positivity)

/-- Full $n$-sample group privacy for seed-based $(\alpha, \beta)$-differential privacy
($\alpha, \beta \ge 0$) when $A(S)$ is measurable under a finite seed measure $\mu_R$. -/
theorem IsSeedDifferentiallyPrivate.isApproxIndistinguishable_all
    {A : (Fin n → Z) → R → Y} {μR : Measure R} [IsFiniteMeasure μR] {α β : ℝ}
    (hSeed : IsSeedDifferentiallyPrivate A μR α β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (S S' : Fin n → Z) (hAS : Measurable (A S)) :
    IsApproxIndistinguishable (n * α) (n * Real.exp (n * α) * β)
      (μR.map (A S)) (μR.map (A S')) := by
  have : IsFiniteMeasure (μR.map (A S)) := ⟨by
    rw [Measure.map_apply hAS MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top _ _⟩
  exact ((isSeedDifferentiallyPrivate_iff A μR α β).mp hSeed).isApproxIndistinguishable_all
    hα hβ S S'

/-- Full $n$-sample signed-measure total variation bound for seed-based
$(\alpha, \beta)$-differential privacy ($\alpha, \beta \ge 0$) under a probability seed measure
$\mu_R$. -/
theorem IsSeedDifferentiallyPrivate.tvDist_all_le
    {A : (Fin n → Z) → R → Y} {μR : Measure R} [IsProbabilityMeasure μR] {α β : ℝ}
    (hSeed : IsSeedDifferentiallyPrivate A μR α β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (S S' : Fin n → Z) (hAS : Measurable (A S)) (hAS' : Measurable (A S')) :
    MeasureTheory.tvDist (μR.map (A S)) (μR.map (A S')) ≤
      2 * ((Real.exp (n * α) - 1) + n * Real.exp (n * α) * β) := by
  have : IsProbabilityMeasure (μR.map (A S)) :=
    ⟨by rw [Measure.map_apply hAS MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μR.map (A S')) :=
    ⟨by rw [Measure.map_apply hAS' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ((isSeedDifferentiallyPrivate_iff A μR α β).mp hSeed).tvDist_all_le hα hβ S S'

end MultiStepGroupPrivacy

section FiniteOutcomeGroupPrivacy

variable {Z Y : Type*} {n : ℕ}

/-- Full $n$-sample singleton $\ell_1$ bound on a finite measurable space $Y$ with measurable
singletons: if $A$ is $(\alpha, \beta)$-differentially private ($\alpha, \beta \ge 0$) and $A(S)$
is a probability measure, then for every $S' \in Z^n$,
$\sum_{y \in Y} |A(S)(\{y\}) - A(S')(\{y\})| \le (e^{n \alpha} - 1) + |Y| n e^{n \alpha} \beta$. -/
theorem IsDifferentiallyPrivate.sum_abs_measureReal_singleton_sub_le
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (S S' : Fin n → Z) [IsProbabilityMeasure (A S)] :
    ∑ y : Y, |(A S).real {y} - (A S').real {y}| ≤
      (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) :=
  (hA.isApproxIndistinguishable_all hα hβ S S').sum_abs_measureReal_singleton_sub_le
    (mul_nonneg (Nat.cast_nonneg n) hα)

/-- Full $n$-sample discrete total variation bound (`ProbabilityTheory.finTvDist`) on a finite
measurable space $Y$ with measurable singletons: if $A$ is $(\alpha, \beta)$-differentially private
($\alpha, \beta \ge 0$) and $A(S)$ is a probability measure, then for every $S' \in Z^n$,
$d_{\mathrm{TV}}(y \mapsto A(S)(\{y\}), y \mapsto A(S')(\{y\})) \le
\frac{1}{2}\bigl((e^{n \alpha} - 1) + |Y| n e^{n \alpha} \beta\bigr)$. -/
theorem IsDifferentiallyPrivate.finTvDist_measureReal_singleton_le
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (S S' : Fin n → Z) [IsProbabilityMeasure (A S)] :
    finTvDist (fun y ↦ (A S).real {y}) (fun y ↦ (A S').real {y}) ≤
      (1 / 2 : ℝ) * ((Real.exp (n * α) - 1) +
        (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β)) :=
  (hA.isApproxIndistinguishable_all hα hβ S S').finTvDist_measureReal_singleton_le
    (mul_nonneg (Nat.cast_nonneg n) hα)

end FiniteOutcomeGroupPrivacy

end InformationTheory
