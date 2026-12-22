module

public import PaperLib.Probability.Independence.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shell-Indexed Quasi-Independence on Average, Allen–Ramírez Criterion, and Dyadic Inner Covering

This module develops shell-indexed second-moment quasi-independence on average (QIA) on finite
measure spaces, the shell-indexed Kochen–Stone limsup inequality, the abstract Allen–Ramírez
full-measure criterion via local lower bounds on open sets, and a dyadic open-cube inner
approximation lemma for finite-volume open sets in $\mathbb{R}^\kappa$:

- **Shell-indexed correlation ratios and QIA** (`ProbabilityTheory.shellIndexBall`,
  `ProbabilityTheory.shellLimsup`, `ProbabilityTheory.shellMeasureSum`,
  `ProbabilityTheory.shellPairMeasureSum`, `ProbabilityTheory.shellCorrelationRatio`,
  `ProbabilityTheory.IsShellQuasiIndepOnAverage`): finite-ball unions of shells, shell-indexed
  $\limsup$ sets, first- and second-moment shell sums, Chung–Erdős ratio bounds, and the
  asymptotic QIA predicate.
- **Shell Kochen–Stone inequality and divergence Borel–Cantelli**
  (`ProbabilityTheory.limsup_shellCorrelationRatio_le_measureReal_shellLimsup`,
  `ProbabilityTheory.measure_shellLimsup_pos_of_isShellQuasiIndepOnAverage`,
  `ProbabilityTheory.inv_le_limsup_shellCorrelationRatio_of_eventually_le`,
  `ProbabilityTheory.isShellQuasiIndepOnAverage_of_eventually_pairSum_le`,
  `ProbabilityTheory.limsup_shellCorrelationRatio_inter_ge`): positivity of the shell $\limsup$
  measure under divergence and QIA, together with preservation of QIA under intersection with a
  measurable set satisfying an eventual proportional lower bound.
- **Abstract Allen–Ramírez full-measure criterion**
  (`ProbabilityTheory.measure_shellLimsup_eq_of_isShellQuasiIndepOnAverage_of_local_lower_bound`,
  `ProbabilityTheory.measure_shellLimsup_eq_of_local_lower_bound_subset`): upgrades positive
  measure from QIA to full measure on a finite-measure Borel set $S$ via outer regularity and
  local proportional lower bounds on open sets (and on open subsets of $S$ when
  $\mu(S \setminus \mathrm{int}(S)) = 0$).
- **Dyadic open-cube inner approximation**
  (`MeasureTheory.exists_finset_disjoint_openBalls_subset_of_isOpen`): every open set
  $U \subseteq \mathbb{R}^\kappa$ of finite Lebesgue measure contains a finite family of pairwise
  disjoint open $\ell^\infty$-balls whose total volume is at least $\theta \, \mathrm{vol}(U)$ for
  any $\theta < 1$.
- **Non-vacuity and sharpness witnesses** on `Bool` under the fair Bernoulli probability measure.

## Main declarations

- `ProbabilityTheory.shellIndexBall`, `ProbabilityTheory.shellLimsup`,
  `ProbabilityTheory.shellMeasureSum`, `ProbabilityTheory.shellPairMeasureSum`,
  `ProbabilityTheory.shellCorrelationRatio`, `ProbabilityTheory.IsShellQuasiIndepOnAverage`.
- `ProbabilityTheory.limsup_shellCorrelationRatio_le_measureReal_shellLimsup`,
  `ProbabilityTheory.measure_shellLimsup_pos_of_isShellQuasiIndepOnAverage`,
  `ProbabilityTheory.inv_le_limsup_shellCorrelationRatio_of_eventually_le`,
  `ProbabilityTheory.isShellQuasiIndepOnAverage_of_eventually_pairSum_le`,
  `ProbabilityTheory.limsup_shellCorrelationRatio_inter_ge`.
- `ProbabilityTheory.measure_shellLimsup_eq_of_isShellQuasiIndepOnAverage_of_local_lower_bound`,
  `ProbabilityTheory.measure_shellLimsup_eq_of_local_lower_bound_subset`.
- `MeasureTheory.exists_finset_disjoint_openBalls_subset_of_isOpen`.
- `ProbabilityTheory.limsup_shellCorrelationRatio_bernoulli_const_true`,
  `ProbabilityTheory.isShellQuasiIndepOnAverage_bernoulli_const_true`,
  `ProbabilityTheory.not_isShellQuasiIndepOnAverage_bernoulli_empty`,
  `ProbabilityTheory.exists_isShellQuasiIndepOnAverage`,
  `ProbabilityTheory.exists_not_isShellQuasiIndepOnAverage`.

## References

* Seongmin Kim, *Inhomogeneous Khintchine-Groshev theorem without monotonicity*,
  arXiv:2411.07932 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Shell-Indexed Quasi-Independence on Average -/

section ShellDefs

variable {Ω ι : Type*}

/-- Finite union of the first `Q` shells `shells 1, ..., shells Q` (empty when `Q = 0`). -/
@[expose] def shellIndexBall [DecidableEq ι] (shells : ℕ → Finset ι) (Q : ℕ) : Finset ι :=
  (Finset.Icc 1 Q).biUnion shells

lemma shellIndexBall_def [DecidableEq ι] (shells : ℕ → Finset ι) (Q : ℕ) :
    shellIndexBall shells Q = (Finset.Icc 1 Q).biUnion shells := rfl

@[simp, grind =]
lemma mem_shellIndexBall [DecidableEq ι] {shells : ℕ → Finset ι} {Q : ℕ} {i : ι} :
    i ∈ shellIndexBall shells Q ↔ ∃ q ∈ Finset.Icc 1 Q, i ∈ shells q := by simp [shellIndexBall]

@[simp, grind =]
lemma shellIndexBall_zero [DecidableEq ι] (shells : ℕ → Finset ι) :
    shellIndexBall shells 0 = ∅ := by simp [shellIndexBall]

/-- Monotonicity of `ProbabilityTheory.shellIndexBall` in the horizon `Q`. -/
theorem shellIndexBall_mono [DecidableEq ι] (shells : ℕ → Finset ι) :
    Monotone (shellIndexBall shells) := fun _ _ hle ↦
  Finset.biUnion_subset_biUnion_of_subset_left shells (Finset.Icc_subset_Icc_right hle)

/-- Shell-indexed $\limsup$ set: points lying in `B i` for some `i ∈ shells q` at arbitrarily
large positive shell levels `q ≥ 1`. -/
@[expose] def shellLimsup (shells : ℕ → Finset ι) (B : ι → Set Ω) : Set Ω :=
  ⋂ Q : ℕ, ⋃ q ≥ Q + 1, ⋃ i ∈ shells q, B i

lemma shellLimsup_def (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    shellLimsup shells B = ⋂ Q : ℕ, ⋃ q ≥ Q + 1, ⋃ i ∈ shells q, B i := rfl

@[simp, grind =]
lemma mem_shellLimsup {shells : ℕ → Finset ι} {B : ι → Set Ω} {ω : Ω} :
    ω ∈ shellLimsup shells B ↔ ∀ Q : ℕ, ∃ q ≥ Q + 1, ∃ i ∈ shells q, ω ∈ B i := by
  simp [shellLimsup]

/-- Identification of `ProbabilityTheory.shellLimsup` with `Filter.limsup` of shifted shell unions
`q ↦ ⋃ i ∈ shells (q + 1), B i`. -/
theorem shellLimsup_eq_limsup (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    shellLimsup shells B = Filter.limsup (fun q : ℕ ↦ ⋃ i ∈ shells (q + 1), B i) atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  ext ω
  simp only [mem_shellLimsup, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  refine ⟨fun h Q ↦ ?_, fun h Q ↦ ?_⟩
  · obtain ⟨q, hq, i, hi, hω⟩ := h Q
    exact ⟨q - 1, Nat.le_sub_one_of_lt hq, i, by rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hq)], hω⟩
  · obtain ⟨q, hq, i, hi, hω⟩ := h Q
    exact ⟨q + 1, Nat.succ_le_succ hq, i, hi, hω⟩

/-- Measurability of `ProbabilityTheory.shellLimsup` when every event in shells `q ≥ 1` is
measurable. -/
theorem measurableSet_shellLimsup [MeasurableSpace Ω] {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i)) :
    MeasurableSet (shellLimsup shells B) :=
  MeasurableSet.iInter fun Q ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦
    (shells q).measurableSet_biUnion fun i hi ↦ hB q (le_trans (Nat.le_add_left 1 Q) hq) i hi

end ShellDefs

section ShellCorrelations

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- First-moment shell sum `∑ i ∈ shellIndexBall shells Q, μ.real (B i)` on a finite measure space
(`[IsFiniteMeasure μ]` guards against the totalized default `μ.real ⊤ = 0`). -/
@[expose, nolint unusedArguments]
noncomputable def shellMeasureSum [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) : ℝ :=
  ∑ i ∈ shellIndexBall shells Q, μ.real (B i)

lemma shellMeasureSum_def [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) :
    shellMeasureSum μ shells B Q = ∑ i ∈ shellIndexBall shells Q, μ.real (B i) := rfl

@[simp, grind =]
lemma shellMeasureSum_zero [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    shellMeasureSum μ shells B 0 = 0 := by simp [shellMeasureSum]

/-- Nonnegativity `0 ≤ shellMeasureSum μ shells B Q`. -/
theorem shellMeasureSum_nonneg [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) :
    0 ≤ shellMeasureSum μ shells B Q :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Monotonicity of `ProbabilityTheory.shellMeasureSum` in the horizon `Q`. -/
theorem shellMeasureSum_mono [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    Monotone (shellMeasureSum μ shells B) := fun _ _ hle ↦
  Finset.sum_le_sum_of_subset_of_nonneg (shellIndexBall_mono shells hle)
    fun _ _ _ ↦ measureReal_nonneg

/-- Second-moment shell pair-correlation sum
`∑ i ∈ shellIndexBall shells Q, ∑ j ∈ shellIndexBall shells Q, μ.real (B i ∩ B j)` on a finite
measure space (`[IsFiniteMeasure μ]` guards against `μ.real ⊤ = 0`). -/
@[expose, nolint unusedArguments]
noncomputable def shellPairMeasureSum [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) : ℝ :=
  ∑ i ∈ shellIndexBall shells Q, ∑ j ∈ shellIndexBall shells Q, μ.real (B i ∩ B j)

lemma shellPairMeasureSum_def [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) :
    shellPairMeasureSum μ shells B Q =
      ∑ i ∈ shellIndexBall shells Q, ∑ j ∈ shellIndexBall shells Q, μ.real (B i ∩ B j) := rfl

@[simp, grind =]
lemma shellPairMeasureSum_zero [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    shellPairMeasureSum μ shells B 0 = 0 := by simp [shellPairMeasureSum]

/-- Nonnegativity `0 ≤ shellPairMeasureSum μ shells B Q`. -/
theorem shellPairMeasureSum_nonneg [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) :
    0 ≤ shellPairMeasureSum μ shells B Q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Diagonal dominance `shellMeasureSum μ shells B Q ≤ shellPairMeasureSum μ shells B Q`. -/
theorem shellMeasureSum_le_shellPairMeasureSum [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) :
    shellMeasureSum μ shells B Q ≤ shellPairMeasureSum μ shells B Q :=
  Finset.sum_le_sum fun i hi ↦ by
    simpa only [Set.inter_self] using
      Finset.single_le_sum (f := fun j ↦ μ.real (B i ∩ B j)) (fun _ _ ↦ measureReal_nonneg) hi

/-- Shell correlation ratio `(shellMeasureSum μ shells B Q) ^ 2 / shellPairMeasureSum μ shells B Q`
on a finite measure space. -/
@[expose] noncomputable def shellCorrelationRatio [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) : ℝ :=
  (shellMeasureSum μ shells B Q) ^ 2 / shellPairMeasureSum μ shells B Q

lemma shellCorrelationRatio_def [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) :
    shellCorrelationRatio μ shells B Q =
      (shellMeasureSum μ shells B Q) ^ 2 / shellPairMeasureSum μ shells B Q := rfl

@[simp, grind =]
lemma shellCorrelationRatio_zero [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    shellCorrelationRatio μ shells B 0 = 0 := by simp [shellCorrelationRatio]

/-- Nonnegativity `0 ≤ shellCorrelationRatio μ shells B Q`. -/
theorem shellCorrelationRatio_nonneg [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) (Q : ℕ) :
    0 ≤ shellCorrelationRatio μ shells B Q :=
  div_nonneg (sq_nonneg _) (shellPairMeasureSum_nonneg μ shells B Q)

/-- Finite Chung–Erdős upper bound:
`shellCorrelationRatio μ shells B Q ≤ μ.real (⋃ i ∈ shellIndexBall shells Q, B i)`. -/
theorem shellCorrelationRatio_le_measureReal_biUnion [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω} {Q : ℕ}
    (hB : ∀ q ∈ Finset.Icc 1 Q, ∀ i ∈ shells q, MeasurableSet (B i)) :
    shellCorrelationRatio μ shells B Q ≤ μ.real (⋃ i ∈ shellIndexBall shells Q, B i) := by
  by_cases h0 : shellMeasureSum μ shells B Q = 0
  · rw [shellCorrelationRatio_def, h0, zero_pow two_ne_zero, zero_div]; exact measureReal_nonneg
  · exact div_le_measureReal_biUnion_of_sum_pos μ (shellIndexBall shells Q) B
      (fun i hi ↦ let ⟨q, hq, hiq⟩ := mem_shellIndexBall.mp hi; hB q hq i hiq)
      (lt_of_le_of_ne (shellMeasureSum_nonneg μ shells B Q) (Ne.symm h0))

/-- Global upper bound `shellCorrelationRatio μ shells B Q ≤ μ.real Set.univ` for measurable
shell events. -/
theorem shellCorrelationRatio_le_measureReal_univ [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω} {Q : ℕ}
    (hB : ∀ q ∈ Finset.Icc 1 Q, ∀ i ∈ shells q, MeasurableSet (B i)) :
    shellCorrelationRatio μ shells B Q ≤ μ.real Set.univ :=
  (shellCorrelationRatio_le_measureReal_biUnion μ hB).trans
    (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _))

/-- Boundedness above of `shellCorrelationRatio μ shells B` along `atTop` for measurable shell
events. -/
theorem isBoundedUnder_le_shellCorrelationRatio [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i)) :
    IsBoundedUnder (· ≤ ·) atTop (shellCorrelationRatio μ shells B) :=
  ⟨μ.real Set.univ, eventually_map.mpr <| Eventually.of_forall fun _ ↦
    shellCorrelationRatio_le_measureReal_univ μ fun q hq i hi ↦
      hB q (Finset.mem_Icc.mp hq).1 i hi⟩

/-- `shellCorrelationRatio μ shells B` is cobounded under eventual upper bounds along `atTop`. -/
theorem isCoboundedUnder_le_shellCorrelationRatio [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    IsCoboundedUnder (· ≤ ·) atTop (shellCorrelationRatio μ shells B) :=
  isCoboundedUnder_le_of_le atTop (shellCorrelationRatio_nonneg μ shells B)

/-- A shell-indexed family of events `(shells, B)` on a finite measure space `(Ω, μ)` is
*quasi-independent on average (QIA)* if the upper limit of `shellCorrelationRatio μ shells B` is
strictly positive. -/
@[expose] def IsShellQuasiIndepOnAverage [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) : Prop :=
  0 < Filter.limsup (shellCorrelationRatio μ shells B) atTop

lemma isShellQuasiIndepOnAverage_def [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (shells : ℕ → Finset ι) (B : ι → Set Ω) :
    IsShellQuasiIndepOnAverage μ shells B =
      (0 < Filter.limsup (shellCorrelationRatio μ shells B) atTop) := rfl

@[simp, grind =]
lemma isShellQuasiIndepOnAverage_iff [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {shells : ℕ → Finset ι} {B : ι → Set Ω} :
    IsShellQuasiIndepOnAverage μ shells B ↔
      0 < Filter.limsup (shellCorrelationRatio μ shells B) atTop := Iff.rfl

end ShellCorrelations

/-! ### Shell Kochen–Stone Inequality and Intersection Persistence -/

section ShellKochenStone

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma tendsto_one_div_natCast_add_two :
    Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma mem_shellIndexBall_sdiff_imp [DecidableEq ι] {shells : ℕ → Finset ι} {M Q : ℕ} {i : ι}
    (hi : i ∈ shellIndexBall shells Q \ shellIndexBall shells M) :
    ∃ q, M + 1 ≤ q ∧ q ≤ Q ∧ i ∈ shells q := by
  rw [Finset.mem_sdiff, mem_shellIndexBall, mem_shellIndexBall] at hi
  obtain ⟨⟨q, hq, hiq⟩, hnot⟩ := hi
  rw [Finset.mem_Icc] at hq
  refine ⟨q, ?_, hq.2, hiq⟩
  by_contra! hlt
  exact hnot ⟨q, Finset.mem_Icc.mpr ⟨hq.1, Nat.le_of_lt_succ hlt⟩, hiq⟩

private lemma sum_measureReal_le_sum_inter_finset {μ : Measure Ω} (s : Finset ι) (B : ι → Set Ω) :
    ∑ i ∈ s, μ.real (B i) ≤ ∑ i ∈ s, ∑ j ∈ s, μ.real (B i ∩ B j) := by
  classical
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simpa only [Set.inter_self] using
    Finset.single_le_sum (f := fun j ↦ μ.real (B i ∩ B j)) (fun _ _ ↦ measureReal_nonneg) hi

private lemma le_measureReal_shellLimsup_of_forall_le_tail {μ : Measure Ω} [IsFiniteMeasure μ]
    {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i)) {c : ℝ}
    (hc : ∀ M : ℕ, c ≤ μ.real (⋃ q ≥ M + 1, ⋃ i ∈ shells q, B i)) :
    c ≤ μ.real (shellLimsup shells B) := by
  have h_eq : μ (shellLimsup shells B) = ⨅ M : ℕ, μ (⋃ q ≥ M + 1, ⋃ i ∈ shells q, B i) :=
    Antitone.measure_iInter
      (fun _ _ hM ↦ iUnion₂_mono' fun q hq ↦
        ⟨q, (Nat.add_le_add_right hM 1).trans hq, Subset.rfl⟩)
      (fun M ↦ (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦
        (shells q).measurableSet_biUnion fun i hi ↦
          hB q (le_trans (Nat.le_add_left 1 M) hq) i hi).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _), h_eq]
  refine le_iInf fun M ↦ ?_
  rw [← ofReal_measureReal (h := measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (hc M)

private lemma mul_shellCorrelationRatio_le_measureReal_tail [DecidableEq ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i)) {M Q : ℕ} (hMQ : M ≤ Q)
    (hlt : shellMeasureSum μ shells B M < shellMeasureSum μ shells B Q) :
    (1 - shellMeasureSum μ shells B M / shellMeasureSum μ shells B Q) ^ 2 *
      shellCorrelationRatio μ shells B Q ≤ μ.real (⋃ q ≥ M + 1, ⋃ i ∈ shells q, B i) := by
  set T : Finset ι := shellIndexBall shells Q \ shellIndexBall shells M
  set SM : ℝ := shellMeasureSum μ shells B M
  set SQ : ℝ := shellMeasureSum μ shells B Q
  set ST : ℝ := ∑ i ∈ T, μ.real (B i)
  set VT : ℝ := ∑ i ∈ T, ∑ j ∈ T, μ.real (B i ∩ B j)
  set VQ : ℝ := shellPairMeasureSum μ shells B Q
  have hT_sub : T ⊆ shellIndexBall shells Q := Finset.sdiff_subset
  have hsplit : SM + ST = SQ := by
    have hsd := Finset.sum_sdiff (shellIndexBall_mono shells hMQ) (f := fun i ↦ μ.real (B i))
    have hSM : SM = ∑ i ∈ shellIndexBall shells M, μ.real (B i) := rfl
    have hSQ : SQ = ∑ i ∈ shellIndexBall shells Q, μ.real (B i) := rfl
    linarith
  have hSQ_ne : SQ ≠ 0 := ((shellMeasureSum_nonneg μ shells B M).trans_lt hlt).ne'
  have hST_pos : 0 < ST := by linarith
  have hident : (1 - SM / SQ) ^ 2 * shellCorrelationRatio μ shells B Q = ST ^ 2 / VQ := by
    have hcr : shellCorrelationRatio μ shells B Q = SQ ^ 2 / VQ := rfl
    rw [hcr, one_sub_div hSQ_ne, show SQ - SM = ST by linarith]; field_simp [hSQ_ne]
  have hV_le : VT ≤ VQ :=
    (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hT_sub
      fun _ _ _ ↦ measureReal_nonneg).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hT_meas : ∀ i ∈ T, MeasurableSet (B i) := fun i hi ↦
    let ⟨q, hq1, _, hiq⟩ := mem_shellIndexBall_sdiff_imp hi
    hB q (le_trans (Nat.le_add_left 1 M) hq1) i hiq
  have hT_union_sub : (⋃ i ∈ T, B i) ⊆ ⋃ q ≥ M + 1, ⋃ i ∈ shells q, B i :=
    iUnion₂_subset fun i hi ↦
      let ⟨q, hq1, _, hiq⟩ := mem_shellIndexBall_sdiff_imp hi
      subset_iUnion₂_of_subset q hq1 (subset_iUnion₂_of_subset i hiq Subset.rfl)
  calc (1 - SM / SQ) ^ 2 * shellCorrelationRatio μ shells B Q
      = ST ^ 2 / VQ := hident
    _ ≤ ST ^ 2 / VT := div_le_div_of_nonneg_left (sq_nonneg _)
        (hST_pos.trans_le (sum_measureReal_le_sum_inter_finset T B)) hV_le
    _ ≤ μ.real (⋃ i ∈ T, B i) := div_le_measureReal_biUnion_of_sum_pos μ T B hT_meas hST_pos
    _ ≤ μ.real (⋃ q ≥ M + 1, ⋃ i ∈ shells q, B i) :=
        measureReal_mono hT_union_sub (measure_ne_top μ _)

/-- **Shell-indexed Kochen–Stone limsup inequality** on a finite measure space: if shells
carry measurable events whose cumulative measure sum diverges, then
`Filter.limsup (shellCorrelationRatio μ shells B) atTop ≤ μ.real (shellLimsup shells B)`. -/
theorem limsup_shellCorrelationRatio_le_measureReal_shellLimsup [DecidableEq ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i))
    (hdiv : Tendsto (shellMeasureSum μ shells B) atTop atTop) :
    Filter.limsup (shellCorrelationRatio μ shells B) atTop ≤ μ.real (shellLimsup shells B) := by
  refine le_measureReal_shellLimsup_of_forall_le_tail hB fun M ↦ ?_
  set u : ℝ := μ.real (⋃ q ≥ M + 1, ⋃ i ∈ shells q, B i)
  have hfac_lim : Tendsto
      (fun Q ↦ (1 - shellMeasureSum μ shells B M / shellMeasureSum μ shells B Q) ^ 2)
      atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := shellMeasureSum μ shells B M)).div_atTop hdiv)).pow 2)
  have hbound_r : ∀ r : ℕ,
      (1 - 1 / ((r : ℝ) + 2)) * Filter.limsup (shellCorrelationRatio μ shells B) atTop ≤ u :=
    fun r ↦ by
      set c : ℝ := 1 - 1 / ((r : ℝ) + 2)
      have hc_lt : c < 1 := sub_lt_self 1 (one_div_pos.mpr (by positivity))
      have hc_pos : 0 < c := by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
          (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)] : (2 : ℝ) ≤ (r : ℝ) + 2)]
      have hev : ∀ᶠ Q in atTop, shellCorrelationRatio μ shells B Q ≤ u / c := by
        filter_upwards [eventually_ge_atTop M,
          hdiv.eventually_gt_atTop (shellMeasureSum μ shells B M),
          hfac_lim.eventually (Ioi_mem_nhds hc_lt)] with Q hMQ hlt hfac
        exact (le_div_iff₀' hc_pos).mpr
          ((mul_le_mul_of_nonneg_right (le_of_lt hfac)
            (shellCorrelationRatio_nonneg μ shells B Q)).trans
            (mul_shellCorrelationRatio_le_measureReal_tail hB hMQ hlt))
      exact (le_div_iff₀' hc_pos).mp
        (Filter.limsup_le_of_le (isCoboundedUnder_le_shellCorrelationRatio μ shells B) hev)
  have hlim_r : Tendsto
      (fun r : ℕ ↦ (1 - 1 / ((r : ℝ) + 2)) *
        Filter.limsup (shellCorrelationRatio μ shells B) atTop)
      atTop (𝓝 (Filter.limsup (shellCorrelationRatio μ shells B) atTop)) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_natCast_add_two).mul
        (tendsto_const_nhds (x := Filter.limsup (shellCorrelationRatio μ shells B) atTop))
  exact le_of_tendsto hlim_r (Eventually.of_forall hbound_r)

/-- Positivity of the shell $\limsup$ measure under divergence and shell quasi-independence on
average. -/
theorem measure_shellLimsup_pos_of_isShellQuasiIndepOnAverage [DecidableEq ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i))
    (hdiv : Tendsto (shellMeasureSum μ shells B) atTop atTop)
    (hQIA : IsShellQuasiIndepOnAverage μ shells B) :
    0 < μ (shellLimsup shells B) :=
  (ENNReal.toReal_pos_iff.mp
    (hQIA.trans_le (limsup_shellCorrelationRatio_le_measureReal_shellLimsup hB hdiv))).1

/-- Lower bound `C⁻¹ ≤ Filter.limsup (shellCorrelationRatio μ shells B) atTop` when
`shellPairMeasureSum μ shells B Q ≤ C * (shellMeasureSum μ shells B Q) ^ 2` holds eventually
(`0 < C`) and `shellMeasureSum μ shells B` diverges. -/
theorem inv_le_limsup_shellCorrelationRatio_of_eventually_le [DecidableEq ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω} {C : ℝ}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i))
    (hdiv : Tendsto (shellMeasureSum μ shells B) atTop atTop) (hC : 0 < C)
    (hpair : ∀ᶠ Q in atTop,
      shellPairMeasureSum μ shells B Q ≤ C * (shellMeasureSum μ shells B Q) ^ 2) :
    C⁻¹ ≤ Filter.limsup (shellCorrelationRatio μ shells B) atTop := by
  have hev : (fun _ : ℕ ↦ C⁻¹) ≤ᶠ[atTop] shellCorrelationRatio μ shells B := by
    filter_upwards [hdiv.eventually_gt_atTop 0, hpair] with Q hS_pos hV_le
    have hV_pos : 0 < shellPairMeasureSum μ shells B Q :=
      hS_pos.trans_le (shellMeasureSum_le_shellPairMeasureSum μ shells B Q)
    rw [shellCorrelationRatio_def, le_div_iff₀ hV_pos]
    have hmul := mul_le_mul_of_nonneg_left hV_le (inv_nonneg.mpr hC.le)
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hmul
    linarith
  have hlim_const : Filter.limsup (fun _ : ℕ ↦ C⁻¹) atTop = C⁻¹ := limsup_const C⁻¹
  rw [← hlim_const]
  exact Filter.limsup_le_limsup hev (isCoboundedUnder_le_of_le atTop fun _ ↦ le_rfl)
    (isBoundedUnder_le_shellCorrelationRatio μ hB)

/-- Corollary: an eventual quadratic bound on `shellPairMeasureSum` (`0 < C`) with divergent
`shellMeasureSum` implies `IsShellQuasiIndepOnAverage`. -/
theorem isShellQuasiIndepOnAverage_of_eventually_pairSum_le [DecidableEq ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {shells : ℕ → Finset ι} {B : ι → Set Ω} {C : ℝ}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i))
    (hdiv : Tendsto (shellMeasureSum μ shells B) atTop atTop) (hC : 0 < C)
    (hpair : ∀ᶠ Q in atTop,
      shellPairMeasureSum μ shells B Q ≤ C * (shellMeasureSum μ shells B Q) ^ 2) :
    IsShellQuasiIndepOnAverage μ shells B :=
  (inv_pos.mpr hC).trans_le
    (inv_le_limsup_shellCorrelationRatio_of_eventually_le hB hdiv hC hpair)

/-- Intersecting a shell-indexed family with a measurable set `U` satisfying an eventual
proportional lower bound `c * μ.real (B i) ≤ μ.real (B i ∩ U)` (`0 < c`) preserves divergence of
`shellMeasureSum` and multiplies `limsup (shellCorrelationRatio ...)` by at least `c ^ 2`. -/
theorem limsup_shellCorrelationRatio_inter_ge [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {shells : ℕ → Finset ι} {B : ι → Set Ω} {U : Set Ω} {c : ℝ} {Q₀ : ℕ}
    (hU : MeasurableSet U) (hc : 0 < c)
    (hloc : ∀ q ≥ Q₀, ∀ i ∈ shells q, c * μ.real (B i) ≤ μ.real (B i ∩ U))
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i))
    (hdiv : Tendsto (shellMeasureSum μ shells B) atTop atTop) :
    Tendsto (shellMeasureSum μ shells (fun i ↦ B i ∩ U)) atTop atTop ∧
      c ^ 2 * Filter.limsup (shellCorrelationRatio μ shells B) atTop ≤
        Filter.limsup (shellCorrelationRatio μ shells (fun i ↦ B i ∩ U)) atTop := by
  let BU : ι → Set Ω := fun i ↦ B i ∩ U
  have hBU_meas : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (BU i) := fun q hq i hi ↦
    (hB q hq i hi).inter hU
  have htail_le : ∀ Q ≥ Q₀,
      c * (shellMeasureSum μ shells B Q - shellMeasureSum μ shells B Q₀) ≤
        shellMeasureSum μ shells BU Q := fun Q hQ ↦ by
    set T : Finset ι := shellIndexBall shells Q \ shellIndexBall shells Q₀
    have hdiff : ∑ i ∈ T, μ.real (B i) =
        shellMeasureSum μ shells B Q - shellMeasureSum μ shells B Q₀ := by
      have hsd := Finset.sum_sdiff (shellIndexBall_mono shells hQ) (f := fun i ↦ μ.real (B i))
      have h1 : shellMeasureSum μ shells B Q₀ = ∑ i ∈ shellIndexBall shells Q₀, μ.real (B i) := rfl
      have h2 : shellMeasureSum μ shells B Q = ∑ i ∈ shellIndexBall shells Q, μ.real (B i) := rfl
      linarith
    calc c * (shellMeasureSum μ shells B Q - shellMeasureSum μ shells B Q₀)
        = ∑ i ∈ T, c * μ.real (B i) := by rw [← hdiff, Finset.mul_sum]
      _ ≤ ∑ i ∈ T, μ.real (BU i) := Finset.sum_le_sum fun i hi ↦
          let ⟨q, hq1, _, hiq⟩ := mem_shellIndexBall_sdiff_imp hi
          hloc q (le_trans (Nat.le_succ Q₀) hq1) i hiq
      _ ≤ shellMeasureSum μ shells BU Q :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ measureReal_nonneg
  have hdiv_U : Tendsto (shellMeasureSum μ shells BU) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop Q₀).mono htail_le)
      (Tendsto.const_mul_atTop hc (hdiv.atTop_add tendsto_const_nhds))
  refine ⟨hdiv_U, ?_⟩
  have hpair_le : ∀ Q : ℕ, shellPairMeasureSum μ shells BU Q ≤ shellPairMeasureSum μ shells B Q :=
    fun Q ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      measureReal_mono (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left)
        (measure_ne_top μ _)
  set L : ℝ := Filter.limsup (shellCorrelationRatio μ shells B) atTop
  set LU : ℝ := Filter.limsup (shellCorrelationRatio μ shells BU) atTop
  have hfac_lim : Tendsto
      (fun Q ↦ (1 - shellMeasureSum μ shells B Q₀ / shellMeasureSum μ shells B Q) ^ 2)
      atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := shellMeasureSum μ shells B Q₀)).div_atTop hdiv)).pow 2)
  have hstep : ∀ r : ℕ, (1 - 1 / ((r : ℝ) + 2)) * (c ^ 2 * L) ≤ LU := fun r ↦ by
    set η : ℝ := 1 - 1 / ((r : ℝ) + 2)
    have hη_lt : η < 1 := sub_lt_self 1 (one_div_pos.mpr (by positivity))
    have hη_pos : 0 < η := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)] : (2 : ℝ) ≤ (r : ℝ) + 2)]
    have hev : (fun Q ↦ (η * c ^ 2) * shellCorrelationRatio μ shells B Q) ≤ᶠ[atTop]
        shellCorrelationRatio μ shells BU := by
      filter_upwards [eventually_ge_atTop Q₀,
        hdiv.eventually_gt_atTop (shellMeasureSum μ shells B Q₀),
        hdiv_U.eventually_gt_atTop 0,
        hfac_lim.eventually (Ioi_mem_nhds hη_lt)] with Q hQ hS_gt hSU_pos hfac
      set SQ : ℝ := shellMeasureSum μ shells B Q
      set SQ0 : ℝ := shellMeasureSum μ shells B Q₀
      have hSQ_pos : 0 < SQ := (shellMeasureSum_nonneg μ shells B Q₀).trans_lt hS_gt
      have hVU_pos : 0 < shellPairMeasureSum μ shells BU Q :=
        hSU_pos.trans_le (shellMeasureSum_le_shellPairMeasureSum μ shells BU Q)
      have hVQ_pos : 0 < shellPairMeasureSum μ shells B Q := hVU_pos.trans_le (hpair_le Q)
      have hsq_le : (c * (SQ - SQ0)) ^ 2 ≤ (shellMeasureSum μ shells BU Q) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc.le (by linarith)) (htail_le Q hQ) 2
      have hident : (1 - SQ0 / SQ) ^ 2 * c ^ 2 * shellCorrelationRatio μ shells B Q =
          (c * (SQ - SQ0)) ^ 2 / shellPairMeasureSum μ shells B Q := by
        have hcr : shellCorrelationRatio μ shells B Q = SQ ^ 2 / shellPairMeasureSum μ shells B Q :=
          rfl
        rw [hcr, one_sub_div hSQ_pos.ne']; field_simp [hSQ_pos.ne', hVQ_pos.ne']
      calc (η * c ^ 2) * shellCorrelationRatio μ shells B Q
          ≤ ((1 - SQ0 / SQ) ^ 2 * c ^ 2) * shellCorrelationRatio μ shells B Q := by
            gcongr; exact shellCorrelationRatio_nonneg μ shells B Q
        _ = (c * (SQ - SQ0)) ^ 2 / shellPairMeasureSum μ shells B Q := hident
        _ ≤ (shellMeasureSum μ shells BU Q) ^ 2 / shellPairMeasureSum μ shells B Q :=
            div_le_div_of_nonneg_right hsq_le hVQ_pos.le
        _ ≤ shellCorrelationRatio μ shells BU Q :=
            div_le_div_of_nonneg_left (sq_nonneg _) hVU_pos (hpair_le Q)
    have hpos : 0 < η * c ^ 2 := by positivity
    have hmul_le : (η * c ^ 2) * L ≤ LU :=
      le_limsup_of_le (isBoundedUnder_le_shellCorrelationRatio μ hBU_meas) fun b hb ↦
        (le_div_iff₀' hpos).mp <|
          Filter.limsup_le_of_le (isCoboundedUnder_le_shellCorrelationRatio μ shells B)
            (by filter_upwards [hev, hb] with Q h1 h2; exact (le_div_iff₀' hpos).mpr (h1.trans h2))
    linarith
  have hlim_r : Tendsto (fun r : ℕ ↦ (1 - 1 / ((r : ℝ) + 2)) * (c ^ 2 * L)) atTop
      (𝓝 (c ^ 2 * L)) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_natCast_add_two).mul
        (tendsto_const_nhds (x := c ^ 2 * L))
  exact le_of_tendsto hlim_r (Eventually.of_forall hstep)

end ShellKochenStone

/-! ### Abstract Allen–Ramírez Full-Measure Criterion -/

section AllenRamirez

variable {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- **Abstract Allen–Ramírez full-measure criterion**: on a Borel space with an outer regular
measure `μ`, let `S` be a set of finite measure (`[IsFiniteMeasure (μ.restrict S)]`). If a shell
family of measurable events `B i ⊆ S` has divergent measure sum, satisfies
`IsShellQuasiIndepOnAverage` with respect to `μ.restrict S`, and obeys a uniform local lower bound
`c * μ.real (B i) * μ.real (U ∩ S) ≤ μ.real (B i ∩ U)` on every open set `U` for all sufficiently
large shell levels, then `μ (shellLimsup shells B) = μ S`. -/
theorem measure_shellLimsup_eq_of_isShellQuasiIndepOnAverage_of_local_lower_bound [DecidableEq ι]
    {μ : Measure Ω} [Measure.OuterRegular μ] {S : Set Ω} [IsFiniteMeasure (μ.restrict S)]
    {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i) ∧ B i ⊆ S)
    (hdiv : Tendsto (shellMeasureSum (μ.restrict S) shells B) atTop atTop)
    (hQIA : IsShellQuasiIndepOnAverage (μ.restrict S) shells B)
    (hloc : ∃ c > 0, ∀ U : Set Ω, IsOpen U → ∃ Q₀ : ℕ, ∀ q ≥ Q₀, ∀ i ∈ shells q,
      c * μ.real (B i) * μ.real (U ∩ S) ≤ μ.real (B i ∩ U)) :
    μ (shellLimsup shells B) = μ S := by
  have hS_fin : μ S ≠ ∞ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict S) Set.univ
  set ν : Measure Ω := μ.restrict S
  set W : Set Ω := shellLimsup shells B
  have hB_meas : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i) := fun q hq i hi ↦ (hB q hq i hi).1
  have hW_meas : MeasurableSet W := measurableSet_shellLimsup hB_meas
  have hW_sub : W ⊆ S := fun _ hω ↦
    let ⟨q, hq, i, hi, hωi⟩ := mem_shellLimsup.mp hω 0; (hB q hq i hi).2 hωi
  refine le_antisymm (measure_mono hW_sub) ?_
  by_contra hlt
  have hdiff_pos : 0 < μ (S \ W) := by
    have hadd : μ (S \ W) + μ W = μ S := by
      simpa [Set.inter_eq_right.mpr hW_sub] using measure_sdiff_add_inter (μ := μ) S hW_meas
    by_contra h0
    rw [nonpos_iff_eq_zero.mp (le_of_not_gt h0), zero_add] at hadd
    exact hlt hadd.ge
  have hdiff_fin : μ (S \ W) ≠ ∞ := ne_top_of_le_ne_top hS_fin (measure_mono Set.sdiff_subset)
  have hdiff_real_pos : 0 < μ.real (S \ W) :=
    ENNReal.toReal_pos_iff.mpr ⟨hdiff_pos, hdiff_fin.lt_top⟩
  obtain ⟨c, hc_pos, hloc_open⟩ := hloc
  set L : ℝ := Filter.limsup (shellCorrelationRatio ν shells B) atTop
  have hL_pos : 0 < L := hQIA
  have h_open_lower : ∀ U : Set Ω, IsOpen U → 0 < μ.real (U ∩ S) →
      (c * μ.real (U ∩ S)) ^ 2 * L ≤ μ.real (W ∩ U) := fun U hU hUS_pos ↦ by
    obtain ⟨Q₀, hQ₀⟩ := hloc_open U hU
    have hloc_ν : ∀ q ≥ max 1 Q₀, ∀ i ∈ shells q,
        (c * μ.real (U ∩ S)) * ν.real (B i) ≤ ν.real (B i ∩ U) := fun q hq i hi ↦ by
      have hq1 : 1 ≤ q := (le_max_left 1 Q₀).trans hq
      have h1 : ν.real (B i) = μ.real (B i) := by
        rw [measureReal_restrict_apply (hB q hq1 i hi).1, Set.inter_eq_left.mpr (hB q hq1 i hi).2]
      have h2 : ν.real (B i ∩ U) = μ.real (B i ∩ U) := by
        rw [measureReal_restrict_apply ((hB q hq1 i hi).1.inter hU.measurableSet),
          Set.inter_eq_left.mpr (Set.inter_subset_left.trans (hB q hq1 i hi).2)]
      rw [h1, h2]; linarith [hQ₀ q ((le_max_right 1 Q₀).trans hq) i hi]
    have ⟨hdiv_U, hlim_U⟩ := limsup_shellCorrelationRatio_inter_ge (μ := ν) hU.measurableSet
      (mul_pos hc_pos hUS_pos) hloc_ν hB_meas hdiv
    have hsub_lim : shellLimsup shells (fun i ↦ B i ∩ U) ⊆ W ∩ U := fun _ hω ↦ by
      rw [mem_shellLimsup] at hω
      exact ⟨mem_shellLimsup.mpr fun Q ↦
        let ⟨q, hq, i, hi, hωB, _⟩ := hω Q; ⟨q, hq, i, hi, hωB⟩,
        let ⟨_, _, _, _, _, hωU⟩ := hω 0; hωU⟩
    have hν_WU : ν.real (W ∩ U) = μ.real (W ∩ U) := by
      rw [measureReal_restrict_apply (hW_meas.inter hU.measurableSet),
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans hW_sub)]
    calc (c * μ.real (U ∩ S)) ^ 2 * L
        ≤ Filter.limsup (shellCorrelationRatio ν shells (fun i ↦ B i ∩ U)) atTop := hlim_U
      _ ≤ ν.real (shellLimsup shells (fun i ↦ B i ∩ U)) :=
          limsup_shellCorrelationRatio_le_measureReal_shellLimsup (μ := ν)
            (fun q hq i hi ↦ (hB_meas q hq i hi).inter hU.measurableSet) hdiv_U
      _ ≤ ν.real (W ∩ U) := measureReal_mono hsub_lim (measure_ne_top ν _)
      _ = μ.real (W ∩ U) := hν_WU
  set d : ℝ := μ.real (S \ W)
  set ε : ℝ := min (d / 2) ((c * d) ^ 2 * L / 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨U, hSW_sub_U, hU_open, hμU_lt⟩ :=
    (S \ W).exists_isOpen_lt_add hdiff_fin (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hadd_lt : μ (S \ W) + ENNReal.ofReal ε < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hdiff_fin.lt_top, ENNReal.ofReal_lt_top⟩
  have hμU_fin : μ U ≠ ∞ := ne_top_of_lt (hμU_lt.trans hadd_lt)
  have hU_real_lt : μ.real U < d + ε := by
    have hlt' := ENNReal.toReal_strict_mono hadd_lt.ne hμU_lt
    rwa [ENNReal.toReal_add hdiff_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε_pos.le] at hlt'
  have hUS_ge : d ≤ μ.real (U ∩ S) := measureReal_mono
    (Set.subset_inter hSW_sub_U Set.sdiff_subset)
    (ne_top_of_le_ne_top hS_fin (measure_mono Set.inter_subset_right))
  have hWU_ge : (c * d) ^ 2 * L ≤ μ.real (W ∩ U) :=
    (by gcongr : (c * d) ^ 2 * L ≤ (c * μ.real (U ∩ S)) ^ 2 * L).trans
      (h_open_lower U hU_open (hdiff_real_pos.trans_le hUS_ge))
  have hdisj_UW : Disjoint (S \ W) (W ∩ U) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hsum_le : d + μ.real (W ∩ U) ≤ μ.real U := by
    rw [← measureReal_union hdisj_UW (hW_meas.inter hU_open.measurableSet) hdiff_fin
      (ne_top_of_le_ne_top hμU_fin (measure_mono Set.inter_subset_right))]
    exact measureReal_mono (Set.union_subset hSW_sub_U Set.inter_subset_right) hμU_fin
  have hε_le : ε ≤ (c * d) ^ 2 * L / 2 := min_le_right _ _
  linarith

/-- Variant of the abstract Allen–Ramírez full-measure criterion where the local lower bound is
only required on open subsets `U ⊆ S`, assuming `μ (S \ interior S) = 0`. -/
theorem measure_shellLimsup_eq_of_local_lower_bound_subset [DecidableEq ι]
    {μ : Measure Ω} [Measure.OuterRegular μ] {S : Set Ω} [IsFiniteMeasure (μ.restrict S)]
    (hbdry : μ (S \ interior S) = 0) {shells : ℕ → Finset ι} {B : ι → Set Ω}
    (hB : ∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i) ∧ B i ⊆ S)
    (hdiv : Tendsto (shellMeasureSum (μ.restrict S) shells B) atTop atTop)
    (hQIA : IsShellQuasiIndepOnAverage (μ.restrict S) shells B)
    (hloc : ∃ c > 0, ∀ U : Set Ω, IsOpen U → U ⊆ S → ∃ Q₀ : ℕ, ∀ q ≥ Q₀, ∀ i ∈ shells q,
      c * μ.real (B i) * μ.real U ≤ μ.real (B i ∩ U)) :
    μ (shellLimsup shells B) = μ S := by
  have hS_fin : μ S ≠ ∞ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict S) Set.univ
  obtain ⟨c, hc, hloc_sub⟩ := hloc
  refine measure_shellLimsup_eq_of_isShellQuasiIndepOnAverage_of_local_lower_bound
    hB hdiv hQIA ⟨c, hc, fun U hU ↦ ?_⟩
  obtain ⟨Q₀, hQ₀⟩ := hloc_sub (U ∩ interior S) (hU.inter isOpen_interior)
    (Set.inter_subset_right.trans interior_subset)
  refine ⟨max 1 Q₀, fun q hq i hi ↦ ?_⟩
  have hμ_eq : μ.real (U ∩ S) = μ.real (U ∩ interior S) := by
    have hsub1 : U ∩ interior S ⊆ U ∩ S := Set.inter_subset_inter_right U interior_subset
    have hdiff_sub : (U ∩ S) \ (U ∩ interior S) ⊆ S \ interior S :=
      fun _ ⟨⟨hxU, hxS⟩, hnot⟩ ↦ ⟨hxS, fun hxint ↦ hnot ⟨hxU, hxint⟩⟩
    have hdiff_zero : μ ((U ∩ S) \ (U ∩ interior S)) = 0 := measure_mono_null hdiff_sub hbdry
    have hms : MeasurableSet (U ∩ interior S) :=
      hU.measurableSet.inter isOpen_interior.measurableSet
    have hadd : μ ((U ∩ S) \ (U ∩ interior S)) + μ (U ∩ interior S) = μ (U ∩ S) := by
      simpa [Set.inter_eq_right.mpr hsub1] using measure_sdiff_add_inter (μ := μ) (U ∩ S) hms
    rw [hdiff_zero, zero_add] at hadd
    simp only [measureReal_def, hadd]
  rw [hμ_eq]
  exact (hQ₀ q ((le_max_right 1 Q₀).trans hq) i hi).trans
    (measureReal_mono (Set.inter_subset_inter_right (B i) Set.inter_subset_left)
      (ne_top_of_le_ne_top hS_fin
        (measure_mono (Set.inter_subset_left.trans (hB q ((le_max_left 1 Q₀).trans hq) i hi).2))))

end AllenRamirez

end ProbabilityTheory

/-! ### Dyadic Open-Cube Inner Approximation -/

namespace MeasureTheory

section DyadicInnerApprox

variable {κ : Type*} [Fintype κ]

private noncomputable def dyadicCenter (n : ℕ) (k : κ → ℤ) : κ → ℝ :=
  fun j ↦ ((k j : ℝ) + 1 / 2) / (2 : ℝ) ^ n

private noncomputable def dyadicRadius (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (n + 1)

private noncomputable def dyadicOpenCube (n : ℕ) (k : κ → ℤ) : Set (κ → ℝ) :=
  Metric.ball (dyadicCenter n k) (dyadicRadius n)

private lemma dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := by
  unfold dyadicRadius; positivity

private lemma mem_dyadicOpenCube_iff (n : ℕ) (k : κ → ℤ) (x : κ → ℝ) :
    x ∈ dyadicOpenCube n k ↔
      ∀ j : κ, (k j : ℝ) / (2 : ℝ) ^ n < x j ∧ x j < ((k j : ℝ) + 1) / (2 : ℝ) ^ n := by
  rw [dyadicOpenCube, ball_pi _ (dyadicRadius_pos n)]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_ball, Real.dist_eq,
    dyadicCenter, dyadicRadius, abs_sub_lt_iff]
  refine forall_congr' fun j ↦ ?_
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  have hrad : (1 : ℝ) / (2 : ℝ) ^ (n + 1) = (1 / 2) / (2 : ℝ) ^ n := by rw [hpow]; ring
  have hlo : ((k j : ℝ) + 1 / 2) / (2 : ℝ) ^ n - 1 / (2 : ℝ) ^ (n + 1) =
      (k j : ℝ) / (2 : ℝ) ^ n := by rw [hrad]; ring
  have hhi : ((k j : ℝ) + 1 / 2) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ (n + 1) =
      ((k j : ℝ) + 1) / (2 : ℝ) ^ n := by rw [hrad]; ring
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma dyadicOpenCube_subset_of_le {n m : ℕ} (hnm : n ≤ m) {k l : κ → ℤ}
    (hne : (dyadicOpenCube n k ∩ dyadicOpenCube m l).Nonempty) :
    dyadicOpenCube m l ⊆ dyadicOpenCube n k := by
  obtain ⟨x, hx1, hx2⟩ := hne
  rw [mem_dyadicOpenCube_iff] at hx1 hx2
  intro y hy; rw [mem_dyadicOpenCube_iff] at hy ⊢; intro j
  obtain ⟨h1a, h1b⟩ := hx1 j; obtain ⟨h2a, h2b⟩ := hx2 j; obtain ⟨hya, hyb⟩ := hy j
  have hpn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  set d : ℕ := m - n
  have hpow_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ n * (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hnm]
  have hlt1 : (k j : ℝ) * (2 : ℝ) ^ d < (l j : ℝ) + 1 := by
    have ha := h1a.trans h2b; rw [div_lt_div_iff₀ hpn hpm, hpow_eq] at ha; nlinarith
  have hlt2 : (l j : ℝ) < ((k j : ℝ) + 1) * (2 : ℝ) ^ d := by
    have hb := h2a.trans h1b; rw [div_lt_div_iff₀ hpm hpn, hpow_eq] at hb; nlinarith
  have hi1 : (k j * (2 : ℤ) ^ d : ℤ) < l j + 1 := by exact_mod_cast hlt1
  have hi2 : l j < (k j + 1) * (2 : ℤ) ^ d := by exact_mod_cast hlt2
  have hr1 : (k j : ℝ) * (2 : ℝ) ^ d ≤ (l j : ℝ) := by
    exact_mod_cast (show k j * 2 ^ d ≤ l j by omega)
  have hr2 : (l j : ℝ) + 1 ≤ ((k j : ℝ) + 1) * (2 : ℝ) ^ d := by
    exact_mod_cast (show l j + 1 ≤ (k j + 1) * 2 ^ d by omega)
  exact ⟨(show (k j : ℝ) / (2 : ℝ) ^ n ≤ (l j : ℝ) / (2 : ℝ) ^ m by
      rw [div_le_div_iff₀ hpn hpm, hpow_eq]; nlinarith).trans_lt hya,
    hyb.trans_le (show ((l j : ℝ) + 1) / (2 : ℝ) ^ m ≤ ((k j : ℝ) + 1) / (2 : ℝ) ^ n by
      rw [div_le_div_iff₀ hpm hpn, hpow_eq]; nlinarith)⟩

private lemma dyadicOpenCube_disjoint_of_ne_same_level {n : ℕ} {k l : κ → ℤ} (hkl : k ≠ l) :
    Disjoint (dyadicOpenCube n k) (dyadicOpenCube n l) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hxk, hxl⟩
  rw [mem_dyadicOpenCube_iff] at hxk hxl
  apply hkl; ext j
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hi1 : k j < l j + 1 := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hpow).mp ((hxk j).1.trans (hxl j).2))
  have hi2 : l j < k j + 1 := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hpow).mp ((hxl j).1.trans (hxk j).2))
  omega

private lemma volume_dyadicHyperplanes_eq_zero :
    volume {x : κ → ℝ | ∃ (j : κ) (n : ℕ) (k : ℤ), x j = (k : ℝ) / (2 : ℝ) ^ n} = 0 := by
  have hset : {x : κ → ℝ | ∃ (j : κ) (n : ℕ) (k : ℤ), x j = (k : ℝ) / (2 : ℝ) ^ n} =
      ⋃ (j : κ), ⋃ (n : ℕ), ⋃ (k : ℤ), {x : κ → ℝ | x j = (k : ℝ) / (2 : ℝ) ^ n} := by
    ext x; simp
  rw [hset]
  refine measure_iUnion_null fun j ↦ measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦ ?_
  classical
  have hpi : {x : κ → ℝ | x j = (k : ℝ) / (2 : ℝ) ^ n} =
      Set.univ.pi (Function.update (fun _ : κ ↦ (Set.univ : Set ℝ)) j {(k : ℝ) / (2 : ℝ) ^ n}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h i ↦ ?_, fun h ↦ by simpa using h j⟩
    by_cases hij : i = j
    · subst hij; simp [h]
    · simp [Function.update_of_ne hij]
  rw [hpi, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma exists_dyadicOpenCube_subset_of_isOpen {U : Set (κ → ℝ)} (hU : IsOpen U) {x : κ → ℝ}
    (hxU : x ∈ U) (hxH : x ∉ {y : κ → ℝ | ∃ (j : κ) (n : ℕ) (k : ℤ), y j = (k : ℝ) / (2 : ℝ) ^ n}) :
    ∃ n : ℕ, ∃ k : κ → ℤ, x ∈ dyadicOpenCube n k ∧ dyadicOpenCube n k ⊆ U := by
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hr_pos)).exists
  have hn' : 1 / (2 : ℝ) ^ n < r := by simpa [one_div, inv_pow] using hn
  let k : κ → ℤ := fun j ↦ ⌊x j * (2 : ℝ) ^ n⌋
  have hx_in : x ∈ dyadicOpenCube n k := by
    rw [mem_dyadicOpenCube_iff]; intro j
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hne : (k j : ℝ) ≠ x j * (2 : ℝ) ^ n := fun heq ↦
      hxH ⟨j, n, k j, by rw [heq, mul_div_cancel_right₀ _ hpow.ne']⟩
    exact ⟨(div_lt_iff₀ hpow).mpr (lt_of_le_of_ne (Int.floor_le _) hne),
      (lt_div_iff₀ hpow).mpr (Int.lt_floor_add_one _)⟩
  refine ⟨n, k, hx_in, fun y hy ↦ hball_sub ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; intro j
  rw [mem_dyadicOpenCube_iff] at hx_in hy
  obtain ⟨hx1, hx2⟩ := hx_in j; obtain ⟨hy1, hy2⟩ := hy j
  rw [Real.dist_eq, abs_lt]
  have hdiff : ((k j : ℝ) + 1) / (2 : ℝ) ^ n - (k j : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring
  constructor <;> linarith

/-- Every open set `U ⊆ κ → ℝ` (`[Fintype κ]`) of finite Lebesgue measure can be approximated
from within to arbitrary fraction `θ < 1` by a finite collection of pairwise disjoint open
$\ell^\infty$-balls `Metric.ball w.1 w.2 ⊆ U` of positive radii. -/
theorem exists_finset_disjoint_openBalls_subset_of_isOpen {U : Set (κ → ℝ)} (hU : IsOpen U)
    (hU_fin : volume U ≠ ∞) {θ : ℝ} (hθ : θ < 1) :
    ∃ F : Finset ((κ → ℝ) × ℝ),
      (∀ w ∈ F, 0 < w.2) ∧
      (∀ w ∈ F, Metric.ball w.1 w.2 ⊆ U) ∧
      (F : Set ((κ → ℝ) × ℝ)).PairwiseDisjoint (fun w ↦ Metric.ball w.1 w.2) ∧
      θ * volume.real U ≤ ∑ w ∈ F, volume.real (Metric.ball w.1 w.2) := by
  classical
  by_cases hU0 : volume.real U = 0
  · exact ⟨∅, by simp, by simp, by simp, by simp [hU0]⟩
  have hU_pos : 0 < volume.real U := lt_of_le_of_ne measureReal_nonneg (Ne.symm hU0)
  by_cases hκ : IsEmpty κ
  · have hU_ne : U.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hU0
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have hball_eq : Metric.ball x₀ 1 = U := by
      ext y; rw [Subsingleton.elim y x₀]; simp [hx₀]
    refine ⟨{(x₀, 1)}, by simp, ?_, by simp, by simp [hball_eq]; nlinarith⟩
    intro w hw; rw [Finset.mem_singleton] at hw; subst hw; exact hball_eq.subset
  have : Nonempty κ := not_isEmpty_iff.mp hκ
  let M : Set (ℕ × (κ → ℤ)) := {p | dyadicOpenCube p.1 p.2 ⊆ U ∧
    ∀ m < p.1, ∀ l : κ → ℤ,
      (dyadicOpenCube m l ∩ dyadicOpenCube p.1 p.2).Nonempty → ¬ dyadicOpenCube m l ⊆ U}
  have hM_disj : M.PairwiseDisjoint (fun p ↦ dyadicOpenCube p.1 p.2) := by
    intro p hp q hq hpq
    rw [Function.onFun]; by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact hq.2 p.1 hlt p.2 hnd hp.1
    · have hdisj := dyadicOpenCube_disjoint_of_ne_same_level (κ := κ) (n := p.1)
        (fun hk ↦ hpq (Prod.ext heq hk))
      rw [← heq] at hnd
      exact hnd.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hdisj)
    · exact hp.2 q.1 hgt q.2 (by rwa [Set.inter_comm]) hq.1
  let H : Set (κ → ℝ) := {x : κ → ℝ | ∃ (j : κ) (n : ℕ) (k : ℤ), x j = (k : ℝ) / (2 : ℝ) ^ n}
  have hcover : U \ H ⊆ ⋃ p ∈ M, dyadicOpenCube p.1 p.2 := fun x ⟨hxU, hxH⟩ ↦ by
    have hex := exists_dyadicOpenCube_subset_of_isOpen hU hxU hxH
    set n₀ : ℕ := Nat.find hex
    obtain ⟨k₀, hx_in₀, hsub₀⟩ := Nat.find_spec hex
    exact Set.mem_biUnion (x := (n₀, k₀))
      ⟨hsub₀, fun m hm l hne hml_sub ↦
        Nat.find_min hex hm ⟨l, dyadicOpenCube_subset_of_le hm.le hne hx_in₀, hml_sub⟩⟩ hx_in₀
  have hvol_eq : volume (⋃ p ∈ M, dyadicOpenCube p.1 p.2) = volume U := by
    refine le_antisymm (measure_mono (Set.iUnion₂_subset fun _ hp ↦ hp.1)) ?_
    have hU_le : volume U ≤ volume (U \ H) + volume H :=
      (measure_mono fun x hx ↦ by
        by_cases hxH : x ∈ H <;> [exact Or.inr hxH; exact Or.inl ⟨hx, hxH⟩]).trans
        (measure_union_le _ _)
    rw [volume_dyadicHyperplanes_eq_zero, add_zero] at hU_le
    exact hU_le.trans (measure_mono hcover)
  have htsum_eq : ∑' p : M, volume (dyadicOpenCube p.val.1 p.val.2) = volume U := by
    have hbiUnion : (⋃ p ∈ M, dyadicOpenCube p.1 p.2) =
      ⋃ p : M, dyadicOpenCube p.val.1 p.val.2 := by
      ext x; simp
    rw [← hvol_eq, hbiUnion, measure_iUnion]
    · intro p q hpq; exact hM_disj p.property q.property (Subtype.coe_ne_coe.mpr hpq)
    · intro _; exact Metric.isOpen_ball.measurableSet
  have hreal_sum : Summable (fun p : M ↦ volume.real (dyadicOpenCube p.val.1 p.val.2)) :=
    ENNReal.summable_toReal (htsum_eq ▸ hU_fin)
  have hreal_tsum : ∑' p : M, volume.real (dyadicOpenCube p.val.1 p.val.2) = volume.real U := by
    rw [measureReal_def, ← htsum_eq,
      ENNReal.tsum_toReal_eq fun p ↦ ne_top_of_le_ne_top hU_fin (measure_mono p.property.1)]; rfl
  have hlt_tsum : θ * volume.real U < ∑' p : M, volume.real (dyadicOpenCube p.val.1 p.val.2) := by
    rw [hreal_tsum]; nlinarith
  obtain ⟨s, hs⟩ := (hreal_sum.hasSum.eventually (Ioi_mem_nhds hlt_tsum)).exists
  let g : M → (κ → ℝ) × ℝ := fun p ↦ (dyadicCenter p.val.1 p.val.2, dyadicRadius p.val.1)
  have hg_inj : Function.Injective g := fun p q hgpq ↦ by
    have hcent : dyadicCenter p.val.1 p.val.2 = dyadicCenter q.val.1 q.val.2 :=
      congrArg Prod.fst hgpq
    have hrad : dyadicRadius p.val.1 = dyadicRadius q.val.1 := congrArg Prod.snd hgpq
    have hball_eq : dyadicOpenCube p.val.1 p.val.2 = dyadicOpenCube q.val.1 q.val.2 := by
      simp only [dyadicOpenCube, hcent, hrad]
    by_contra hpq
    have hdisj := hM_disj p.property q.property (Subtype.coe_ne_coe.mpr hpq)
    rw [Function.onFun, hball_eq, disjoint_self] at hdisj
    exact (Metric.nonempty_ball.mpr (dyadicRadius_pos q.val.1)).ne_empty hdisj
  refine ⟨s.image g, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, ?_⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw; exact dyadicRadius_pos p.val.1
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw; exact p.property.1
  · rw [Finset.mem_coe, Finset.mem_image] at hw₁ hw₂
    obtain ⟨p₁, _, rfl⟩ := hw₁; obtain ⟨p₂, _, rfl⟩ := hw₂
    exact hM_disj p₁.property p₂.property (Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg g h))
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]; exact le_of_lt hs

end DyadicInnerApprox

end MeasureTheory

/-! ### Non-Vacuity and Sharpness Witnesses on `Bool` -/

namespace ProbabilityTheory

section BernoulliWitnesses

/-- On `Bool` with the fair Bernoulli probability measure, the singleton shell family
`q ↦ {q}` with constant event `{true}` has `shellCorrelationRatio` identically `1 / 2` for
`Q ≥ 1`, hence `Filter.limsup (shellCorrelationRatio ...) atTop = 1 / 2`. -/
theorem limsup_shellCorrelationRatio_bernoulli_const_true :
    Filter.limsup (shellCorrelationRatio
      (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (fun q : ℕ ↦ ({q} : Finset ℕ))
      (fun _ : ℕ ↦ ({true} : Set Bool))) atTop = 1 / 2 := by
  have heq : ∀ Q ≥ 1,
      shellCorrelationRatio (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
        (fun q : ℕ ↦ ({q} : Finset ℕ)) (fun _ : ℕ ↦ ({true} : Set Bool)) Q = 1 / 2 := fun Q hQ ↦ by
    have hball : shellIndexBall (fun q : ℕ ↦ ({q} : Finset ℕ)) Q = Finset.Icc 1 Q := by ext n; simp
    have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hQ)
    have hval : (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool) =
        1 / 2 :=
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
        (measurableSet_singleton true) (mem_singleton true) (by decide)
    rw [shellCorrelationRatio_def, shellMeasureSum_def, shellPairMeasureSum_def, hball]
    simp only [Set.inter_self, hval, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    field_simp [hQ_ne]
  exact ((tendsto_const_nhds (x := (1 / 2 : ℝ))).congr'
    ((eventually_ge_atTop 1).mono fun Q hQ ↦ (heq Q hQ).symm)).limsup_eq

/-- Positive witness on the nontrivial carrier `Bool`: the constant event `{true}` under the fair
Bernoulli measure with singleton shells satisfies `IsShellQuasiIndepOnAverage`. -/
theorem isShellQuasiIndepOnAverage_bernoulli_const_true :
    IsShellQuasiIndepOnAverage (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (fun q : ℕ ↦ ({q} : Finset ℕ)) (fun _ : ℕ ↦ ({true} : Set Bool)) := by
  rw [isShellQuasiIndepOnAverage_iff, limsup_shellCorrelationRatio_bernoulli_const_true]; norm_num

/-- Negative witness on the nontrivial carrier `Bool`: the empty event family under the fair
Bernoulli measure fails `IsShellQuasiIndepOnAverage`. -/
theorem not_isShellQuasiIndepOnAverage_bernoulli_empty :
    ¬ IsShellQuasiIndepOnAverage (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (fun q : ℕ ↦ ({q} : Finset ℕ)) (fun _ : ℕ ↦ (∅ : Set Bool)) := by
  rw [isShellQuasiIndepOnAverage_iff]
  have hzero : shellCorrelationRatio (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (fun q : ℕ ↦ ({q} : Finset ℕ)) (fun _ : ℕ ↦ (∅ : Set Bool)) = fun _ ↦ 0 := by
    ext Q; simp [shellCorrelationRatio, shellMeasureSum]
  rw [hzero, limsup_const]
  exact lt_irrefl 0

/-- Non-vacuity witness on the nontrivial carrier `Bool`: there exist a probability measure `μ`,
pairwise disjoint shells, and measurable events satisfying `IsShellQuasiIndepOnAverage`. -/
theorem exists_isShellQuasiIndepOnAverage :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (shells : ℕ → Finset ℕ) (B : ℕ → Set Bool),
      Pairwise (Disjoint on shells) ∧
      (∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i)) ∧
      IsShellQuasiIndepOnAverage μ shells B :=
  ⟨bernoulliMeasure true false ⟨1 / 2, by norm_num⟩, inferInstance,
    fun q ↦ {q}, fun _ ↦ {true},
    fun _ _ h ↦ Finset.disjoint_singleton.mpr h,
    fun _ _ _ _ ↦ measurableSet_singleton true,
    isShellQuasiIndepOnAverage_bernoulli_const_true⟩

/-- Non-tautology witness on the nontrivial carrier `Bool`: there exist a probability measure `μ`,
pairwise disjoint shells, and measurable events failing `IsShellQuasiIndepOnAverage`. -/
theorem exists_not_isShellQuasiIndepOnAverage :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (shells : ℕ → Finset ℕ) (B : ℕ → Set Bool),
      Pairwise (Disjoint on shells) ∧
      (∀ q ≥ 1, ∀ i ∈ shells q, MeasurableSet (B i)) ∧
      ¬ IsShellQuasiIndepOnAverage μ shells B :=
  ⟨bernoulliMeasure true false ⟨1 / 2, by norm_num⟩, inferInstance,
    fun q ↦ {q}, fun _ ↦ ∅,
    fun _ _ h ↦ Finset.disjoint_singleton.mpr h,
    fun _ _ _ _ ↦ MeasurableSet.empty,
    not_isShellQuasiIndepOnAverage_bernoulli_empty⟩

end BernoulliWitnesses

end ProbabilityTheory
