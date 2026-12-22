module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# Discrete Renewal Kernels, Bonferroni Maximum-Gap Bounds, and Hazard Factorizations

This module formalizes discrete renewal kernels (`ProbabilityTheory.IsDiscreteRenewalKernel` and
`ProbabilityTheory.IsProperDiscreteRenewalKernel`), $k$-fold discrete renewal convolutions
(`ProbabilityTheory.discreteRenewalConv`), truncated kernels and pinned large-gap sums, the bridge
to $k$-fold additive measure convolution powers (`MeasureTheory.Measure.convolutionPower`),
first- and second-moment Bonferroni bounds and Doney's subcritical relative-error inequality, and
discrete renewal survival sequences (`ProbabilityTheory.discreteRenewalSurvival`), conditional
hazard rates (`ProbabilityTheory.discreteRenewalHazard`), their universal hazard product
factorizations, and the shifted geometric renewal law (`ProbabilityTheory.shiftedGeometricSeq`).

## Main declarations

- `ProbabilityTheory.IsDiscreteRenewalKernel`, `ProbabilityTheory.IsProperDiscreteRenewalKernel`,
  `ProbabilityTheory.isDiscreteRenewalKernel_iff_isSubProbWeightSeq`,
  `ProbabilityTheory.IsProperDiscreteRenewalKernel.isProbWeightSeq`,
  `ProbabilityTheory.isProperDiscreteRenewalKernel_iff_isProbWeightSeq`,
  `ProbabilityTheory.probWeightSeqEquivPMF`,
  `ProbabilityTheory.properDiscreteRenewalKernelEquivPMF`: defective and proper discrete renewal
  kernels on $\mathbb{N}$, positive-index and weight-sequence characterizations, and canonical
  equivalences with `PMF ℕ` and probability mass functions $q : \mathrm{PMF}\,\mathbb{N}$
  satisfying $q(0) = 0$.
- `ProbabilityTheory.exists_isProperDiscreteRenewalKernel`,
  `ProbabilityTheory.exists_isDiscreteRenewalKernel`,
  `ProbabilityTheory.exists_not_isDiscreteRenewalKernel`: non-vacuity and non-tautology witnesses.
- `ProbabilityTheory.discreteRenewalConv`, `ProbabilityTheory.truncatedRenewalKernel`,
  `ProbabilityTheory.pinnedBoundedGapMass`, `ProbabilityTheory.pinnedLargeGapMass`,
  `ProbabilityTheory.singleLargeGapSum`, `ProbabilityTheory.doubleLargeGapSum`: $k$-fold discrete
  renewal convolution, threshold truncation, and pinned bounded-gap and large-gap convolution sums.
- `ProbabilityTheory.discreteRenewalMeasure`,
  `ProbabilityTheory.convolutionPower_discreteRenewalMeasure_real_singleton`,
  `ProbabilityTheory.isFiniteMeasure_and_convolutionPower_discreteRenewalMeasure`: atomic measure
  associated to a discrete kernel and agreement of its $k$-fold measure convolution power with
  `ProbabilityTheory.discreteRenewalConv`.
- `ProbabilityTheory.pinnedLargeGapMass_le_mul_singleLargeGapSum`,
  `ProbabilityTheory.sub_choose_two_doubleLargeGapSum_le_pinnedLargeGapMass`,
  `ProbabilityTheory.abs_pinnedLargeGapMass_sub_le`,
  `ProbabilityTheory.abs_discreteRenewalConv_div_sub_one_le`: summability-free Bonferroni
  single-gap and double-gap bounds and Doney's subcritical large-jump relative-error bound.
- `ProbabilityTheory.discreteRenewalSurvival`, `ProbabilityTheory.discreteRenewalHazard`,
  `ProbabilityTheory.shiftedGeometricSeq`,
  `ProbabilityTheory.IsProperDiscreteRenewalKernel.discreteRenewalSurvival_eq_prod`,
  `ProbabilityTheory.IsProperDiscreteRenewalKernel.apply_eq_hazard_mul_prod`,
  `ProbabilityTheory.isProperDiscreteRenewalKernel_shiftedGeometricSeq`: discrete renewal survival
  and hazard sequences, universal hazard product factorizations, and shifted geometric law.
-/

public section

open MeasureTheory
open scoped BigOperators MeasureTheory

namespace ProbabilityTheory

/-! ### Subsection 1.1: Discrete renewal kernels, convolutions, and Bonferroni large-gap bounds -/

/-- A real-valued sequence $p : \mathbb{N} \to \mathbb{R}$ is a discrete renewal kernel (possibly
defective) if $p(0) = 0$, $0 \le p(n)$ for all $n \in \mathbb{N}$, $p$ is summable, and
$\sum_{n=0}^\infty p(n) \le 1$. -/
def IsDiscreteRenewalKernel (p : ℕ → ℝ) : Prop :=
  p 0 = 0 ∧ (∀ n, 0 ≤ p n) ∧ Summable p ∧ ∑' n, p n ≤ 1

/-- Characterization of `ProbabilityTheory.IsDiscreteRenewalKernel`. -/
@[simp, grind =] lemma isDiscreteRenewalKernel_iff {p : ℕ → ℝ} :
    IsDiscreteRenewalKernel p ↔ p 0 = 0 ∧ (∀ n, 0 ≤ p n) ∧ Summable p ∧ ∑' n, p n ≤ 1 := Iff.rfl

/-- Every discrete renewal kernel vanishes at $0$. -/
lemma IsDiscreteRenewalKernel.zero_eq {p : ℕ → ℝ} (hp : IsDiscreteRenewalKernel p) : p 0 = 0 :=
  hp.1

/-- Every discrete renewal kernel is nonnegative at every $n \in \mathbb{N}$. -/
lemma IsDiscreteRenewalKernel.nonneg {p : ℕ → ℝ} (hp : IsDiscreteRenewalKernel p) (n : ℕ) :
    0 ≤ p n := hp.2.1 n

/-- Every discrete renewal kernel is summable. -/
lemma IsDiscreteRenewalKernel.summable {p : ℕ → ℝ} (hp : IsDiscreteRenewalKernel p) : Summable p :=
  hp.2.2.1

/-- Every discrete renewal kernel has total mass at most $1$. -/
lemma IsDiscreteRenewalKernel.tsum_le_one {p : ℕ → ℝ} (hp : IsDiscreteRenewalKernel p) :
    ∑' n, p n ≤ 1 := hp.2.2.2

/-- Positive-index characterization of `ProbabilityTheory.IsDiscreteRenewalKernel`: $p(0) = 0$ and
the positive-step restriction $n \mapsto p(n + 1)$ is nonnegative and summable with total sum at
most $1$. -/
lemma isDiscreteRenewalKernel_iff_succ {p : ℕ → ℝ} :
    IsDiscreteRenewalKernel p ↔
      p 0 = 0 ∧ (∀ n, 0 ≤ p (n + 1)) ∧ Summable (fun n ↦ p (n + 1)) ∧ ∑' n, p (n + 1) ≤ 1 := by
  rw [isDiscreteRenewalKernel_iff]
  refine ⟨fun ⟨hp0, hnn, hsum, hle⟩ ↦ ⟨hp0, fun n ↦ hnn (n + 1),
      (_root_.summable_nat_add_iff 1).mpr hsum, by linarith [hsum.tsum_eq_zero_add]⟩,
    fun ⟨hp0, hnn, hsum, hle⟩ ↦ ⟨hp0, fun n ↦ ?_, (_root_.summable_nat_add_iff 1).mp hsum,
      by linarith [((_root_.summable_nat_add_iff 1).mp hsum).tsum_eq_zero_add]⟩⟩
  cases n with
  | zero => exact hp0.symm.le
  | succ k => exact hnn k

/-- A sequence $p : \mathbb{N} \to \mathbb{R}$ is a discrete renewal kernel if and only if
$p(0) = 0$ and $p$ is a sub-probability weight sequence (`ProbabilityTheory.IsSubProbWeightSeq`). -/
theorem isDiscreteRenewalKernel_iff_isSubProbWeightSeq {p : ℕ → ℝ} :
    IsDiscreteRenewalKernel p ↔ p 0 = 0 ∧ IsSubProbWeightSeq p := by
  rw [isDiscreteRenewalKernel_iff, isSubProbWeightSeq_iff]

/-- A sequence $p : \mathbb{N} \to \mathbb{R}$ is a proper discrete renewal kernel if it is a
discrete renewal kernel whose total mass $\sum_{n=0}^\infty p(n)$ equals $1$. -/
def IsProperDiscreteRenewalKernel (p : ℕ → ℝ) : Prop :=
  IsDiscreteRenewalKernel p ∧ ∑' n, p n = 1

/-- Characterization of `ProbabilityTheory.IsProperDiscreteRenewalKernel`. -/
@[simp, grind =] lemma isProperDiscreteRenewalKernel_iff {p : ℕ → ℝ} :
    IsProperDiscreteRenewalKernel p ↔ IsDiscreteRenewalKernel p ∧ ∑' n, p n = 1 := Iff.rfl

/-- Every proper discrete renewal kernel is a discrete renewal kernel. -/
lemma IsProperDiscreteRenewalKernel.isDiscreteRenewalKernel {p : ℕ → ℝ}
    (hp : IsProperDiscreteRenewalKernel p) : IsDiscreteRenewalKernel p := hp.1

/-- Every proper discrete renewal kernel vanishes at $0$. -/
lemma IsProperDiscreteRenewalKernel.zero_eq {p : ℕ → ℝ}
    (hp : IsProperDiscreteRenewalKernel p) : p 0 = 0 := hp.1.zero_eq

/-- Every proper discrete renewal kernel is nonnegative at every $n \in \mathbb{N}$. -/
lemma IsProperDiscreteRenewalKernel.nonneg {p : ℕ → ℝ}
    (hp : IsProperDiscreteRenewalKernel p) (n : ℕ) : 0 ≤ p n := hp.1.nonneg n

/-- Every proper discrete renewal kernel is summable. -/
lemma IsProperDiscreteRenewalKernel.summable {p : ℕ → ℝ}
    (hp : IsProperDiscreteRenewalKernel p) : Summable p := hp.1.summable

/-- Every proper discrete renewal kernel has total mass equal to $1$. -/
lemma IsProperDiscreteRenewalKernel.tsum_eq_one {p : ℕ → ℝ}
    (hp : IsProperDiscreteRenewalKernel p) : ∑' n, p n = 1 := hp.2

/-- Every proper discrete renewal kernel is a probability weight sequence on $\mathbb{N}$. -/
theorem IsProperDiscreteRenewalKernel.isProbWeightSeq {p : ℕ → ℝ}
    (hp : IsProperDiscreteRenewalKernel p) : IsProbWeightSeq p :=
  ⟨⟨hp.nonneg, hp.summable, hp.tsum_eq_one.le⟩, hp.tsum_eq_one⟩

/-- A sequence $p : \mathbb{N} \to \mathbb{R}$ is a proper discrete renewal kernel if and only if
$p(0) = 0$ and $p$ is a probability weight sequence (`ProbabilityTheory.IsProbWeightSeq`). -/
theorem isProperDiscreteRenewalKernel_iff_isProbWeightSeq {p : ℕ → ℝ} :
    IsProperDiscreteRenewalKernel p ↔ p 0 = 0 ∧ IsProbWeightSeq p := by
  rw [isProperDiscreteRenewalKernel_iff, isDiscreteRenewalKernel_iff_isSubProbWeightSeq,
    isProbWeightSeq_iff]
  exact and_assoc

private lemma hasSum_ofReal_of_isProbWeightSeq {q : ℕ → ℝ} (hq : IsProbWeightSeq q) :
    HasSum (fun n ↦ ENNReal.ofReal (q n)) 1 := by
  have htsum : ∑' n, ENNReal.ofReal (q n) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hq.isSubProbWeightSeq.nonneg
      hq.isSubProbWeightSeq.summable, hq.tsum_eq_one, ENNReal.ofReal_one]
  exact htsum ▸ CompleteLattice.summable.hasSum

private lemma isProbWeightSeq_toReal_pmf (p : PMF ℕ) :
    IsProbWeightSeq (fun n ↦ (p n).toReal) := by
  have hsum : Summable (fun n ↦ (p n).toReal) := ENNReal.summable_toReal p.tsum_coe_ne_top
  have htsum : ∑' n, (p n).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
  exact ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, hsum, htsum.le⟩, htsum⟩

/-- Canonical bijection between bundled countable probability mass sequences
`{q : ℕ → ℝ // IsProbWeightSeq q}` and probability mass functions `PMF ℕ`, given pointwise by
`ENNReal.ofReal` and `ENNReal.toReal`. -/
noncomputable def probWeightSeqEquivPMF :
    {q : ℕ → ℝ // IsProbWeightSeq q} ≃ PMF ℕ where
  toFun q := ⟨fun n ↦ ENNReal.ofReal (q.val n), hasSum_ofReal_of_isProbWeightSeq q.property⟩
  invFun p := ⟨fun n ↦ (p n).toReal, isProbWeightSeq_toReal_pmf p⟩
  left_inv q := Subtype.ext <| funext fun n ↦
    ENNReal.toReal_ofReal (q.property.isSubProbWeightSeq.nonneg n)
  right_inv p := PMF.ext fun n ↦ ENNReal.ofReal_toReal (p.apply_ne_top n)

/-- Forward evaluation of `ProbabilityTheory.probWeightSeqEquivPMF`. -/
@[simp, grind =] lemma probWeightSeqEquivPMF_apply
    (q : {q : ℕ → ℝ // IsProbWeightSeq q}) (n : ℕ) :
    probWeightSeqEquivPMF q n = ENNReal.ofReal (q.val n) := (rfl)

/-- Inverse evaluation of `ProbabilityTheory.probWeightSeqEquivPMF`. -/
@[simp, grind =] lemma probWeightSeqEquivPMF_symm_apply (p : PMF ℕ) (n : ℕ) :
    (probWeightSeqEquivPMF.symm p : ℕ → ℝ) n = (p n).toReal := (rfl)

/-- Canonical bijection between bundled proper discrete renewal kernels
`{p : ℕ → ℝ // IsProperDiscreteRenewalKernel p}` and probability mass functions on $\mathbb{N}$
vanishing at $0$, given pointwise by `ENNReal.ofReal` and `ENNReal.toReal`. -/
noncomputable def properDiscreteRenewalKernelEquivPMF :
    {p : ℕ → ℝ // IsProperDiscreteRenewalKernel p} ≃ {q : PMF ℕ // q 0 = 0} where
  toFun p := ⟨probWeightSeqEquivPMF ⟨p.val, p.property.isProbWeightSeq⟩, by
    rw [probWeightSeqEquivPMF_apply, p.property.zero_eq, ENNReal.ofReal_zero]⟩
  invFun q := ⟨(probWeightSeqEquivPMF.symm q.val).val,
    isProperDiscreteRenewalKernel_iff_isProbWeightSeq.mpr
      ⟨by rw [probWeightSeqEquivPMF_symm_apply, q.property, ENNReal.toReal_zero],
        (probWeightSeqEquivPMF.symm q.val).property⟩⟩
  left_inv p := Subtype.ext <|
    congrArg (Subtype.val (p := IsProbWeightSeq))
      (probWeightSeqEquivPMF.symm_apply_apply ⟨p.val, p.property.isProbWeightSeq⟩)
  right_inv q := Subtype.ext <| probWeightSeqEquivPMF.apply_symm_apply q.val

/-- Forward evaluation of `ProbabilityTheory.properDiscreteRenewalKernelEquivPMF`. -/
@[simp, grind =] lemma properDiscreteRenewalKernelEquivPMF_apply
    (p : {p : ℕ → ℝ // IsProperDiscreteRenewalKernel p}) (n : ℕ) :
    (properDiscreteRenewalKernelEquivPMF p : PMF ℕ) n = ENNReal.ofReal (p.val n) := (rfl)

/-- Inverse evaluation of `ProbabilityTheory.properDiscreteRenewalKernelEquivPMF`. -/
@[simp, grind =] lemma properDiscreteRenewalKernelEquivPMF_symm_apply
    (q : {q : PMF ℕ // q 0 = 0}) (n : ℕ) :
    (properDiscreteRenewalKernelEquivPMF.symm q : ℕ → ℝ) n = (q.val n).toReal := (rfl)

/-- The $k$-fold discrete renewal convolution $p^{*k}(N)$ of $p : \mathbb{N} \to \mathbb{R}$,
defined recursively by $p^{*0}(N) = \mathbf{1}_{\{N = 0\}}$ and
$p^{*(k+1)}(N) = \sum_{n=1}^N p(n)\,p^{*k}(N - n)$. -/
def discreteRenewalConv (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, N => if N = 0 then 1 else 0
  | k + 1, N => ∑ n ∈ Finset.Icc 1 N, p n * discreteRenewalConv p k (N - n)

/-- Base case $p^{*0}(N) = \mathbf{1}_{\{N = 0\}}$ of `ProbabilityTheory.discreteRenewalConv`. -/
@[simp, grind =] lemma discreteRenewalConv_zero (p : ℕ → ℝ) (N : ℕ) :
    discreteRenewalConv p 0 N = if N = 0 then 1 else 0 := (rfl)

/-- Step recursion $p^{*(k+1)}(N) = \sum_{n=1}^N p(n)\,p^{*k}(N - n)$ of
`ProbabilityTheory.discreteRenewalConv`. -/
@[simp, grind =] lemma discreteRenewalConv_succ (p : ℕ → ℝ) (k N : ℕ) :
    discreteRenewalConv p (k + 1) N = ∑ n ∈ Finset.Icc 1 N, p n * discreteRenewalConv p k (N - n) :=
  (rfl)

/-- If $p$ is pointwise nonnegative, then every $k$-fold discrete renewal convolution $p^{*k}(N)$
is nonnegative. -/
lemma discreteRenewalConv_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (k N : ℕ) :
    0 ≤ discreteRenewalConv p k N := by
  induction k generalizing N with
  | zero => rw [discreteRenewalConv_zero]; split_ifs <;> norm_num
  | succ k ih =>
    rw [discreteRenewalConv_succ]
    exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (hp n) (ih (N - n))

/-- Pointwise monotonicity of $k$-fold discrete renewal convolution for nonnegative sequences. -/
lemma discreteRenewalConv_mono {p q : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hpq : ∀ n, p n ≤ q n)
    (k N : ℕ) : discreteRenewalConv p k N ≤ discreteRenewalConv q k N := by
  have hq : ∀ n, 0 ≤ q n := fun n ↦ (hp n).trans (hpq n)
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    simp only [discreteRenewalConv_succ]
    exact Finset.sum_le_sum fun n _ ↦
      mul_le_mul (hpq n) (ih (N - n)) (discreteRenewalConv_nonneg hp k (N - n)) (hq n)

/-- The truncated renewal kernel $p_{\le A}(n) = \mathbf{1}_{\{n \le A\}} p(n)$ at real threshold
$A \in \mathbb{R}$. -/
noncomputable def truncatedRenewalKernel (p : ℕ → ℝ) (A : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ A then p n else 0

/-- Pointwise evaluation of `ProbabilityTheory.truncatedRenewalKernel`. -/
@[simp, grind =] lemma truncatedRenewalKernel_apply (p : ℕ → ℝ) (A : ℝ) (n : ℕ) :
    truncatedRenewalKernel p A n = if (n : ℝ) ≤ A then p n else 0 := (rfl)

/-- If $p(0) = 0$, then its truncation $p_{\le A}$ vanishes at $0$ for every $A \in \mathbb{R}$. -/
lemma truncatedRenewalKernel_zero {p : ℕ → ℝ} (hp0 : p 0 = 0) (A : ℝ) :
    truncatedRenewalKernel p A 0 = 0 := by simp [hp0]

/-- Nonnegativity of `ProbabilityTheory.truncatedRenewalKernel` for a nonnegative sequence $p$. -/
lemma truncatedRenewalKernel_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (A : ℝ) (n : ℕ) :
    0 ≤ truncatedRenewalKernel p A n := by
  rw [truncatedRenewalKernel_apply]; split_ifs; exacts [hp n, le_rfl]

/-- Pointwise upper bound $p_{\le A}(n) \le p(n)$ for a nonnegative sequence $p$. -/
lemma truncatedRenewalKernel_le {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (A : ℝ) (n : ℕ) :
    truncatedRenewalKernel p A n ≤ p n := by
  rw [truncatedRenewalKernel_apply]; split_ifs; exacts [le_rfl, hp n]

/-- The pinned bounded-gap mass $Q_{\le A}(M, N) = (p_{\le A})^{*M}(N)$. -/
noncomputable def pinnedBoundedGapMass (p : ℕ → ℝ) (A : ℝ) (M N : ℕ) : ℝ :=
  discreteRenewalConv (truncatedRenewalKernel p A) M N

/-- Evaluation of `ProbabilityTheory.pinnedBoundedGapMass`. -/
@[simp, grind =] lemma pinnedBoundedGapMass_apply (p : ℕ → ℝ) (A : ℝ) (M N : ℕ) :
    pinnedBoundedGapMass p A M N = discreteRenewalConv (truncatedRenewalKernel p A) M N := (rfl)

/-- Nonnegativity of `ProbabilityTheory.pinnedBoundedGapMass` for a nonnegative sequence $p$. -/
lemma pinnedBoundedGapMass_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (A : ℝ) (M N : ℕ) :
    0 ≤ pinnedBoundedGapMass p A M N :=
  discreteRenewalConv_nonneg (truncatedRenewalKernel_nonneg hp A) M N

/-- The pinned large-gap mass $Q_{> A}(M, N) = p^{*M}(N) - (p_{\le A})^{*M}(N)$. -/
noncomputable def pinnedLargeGapMass (p : ℕ → ℝ) (A : ℝ) (M N : ℕ) : ℝ :=
  discreteRenewalConv p M N - discreteRenewalConv (truncatedRenewalKernel p A) M N

/-- Evaluation of `ProbabilityTheory.pinnedLargeGapMass`. -/
@[simp, grind =] lemma pinnedLargeGapMass_apply (p : ℕ → ℝ) (A : ℝ) (M N : ℕ) :
    pinnedLargeGapMass p A M N =
      discreteRenewalConv p M N - discreteRenewalConv (truncatedRenewalKernel p A) M N := (rfl)

/-- Nonnegativity of `ProbabilityTheory.pinnedLargeGapMass` for a nonnegative sequence $p$. -/
lemma pinnedLargeGapMass_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (A : ℝ) (M N : ℕ) :
    0 ≤ pinnedLargeGapMass p A M N :=
  sub_nonneg.mpr <| discreteRenewalConv_mono
    (truncatedRenewalKernel_nonneg hp A) (truncatedRenewalKernel_le hp A) M N

/-- The single-large-gap convolution sum
$S_1(k, N; A) = \sum_{1 \le n \le N,\, n > A} p(n)\,p^{*k}(N - n)$. -/
noncomputable def singleLargeGapSum (p : ℕ → ℝ) (A : ℝ) (k N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ A < (n : ℝ)), p n * discreteRenewalConv p k (N - n)

/-- Evaluation of `ProbabilityTheory.singleLargeGapSum`. -/
@[simp, grind =] lemma singleLargeGapSum_apply (p : ℕ → ℝ) (A : ℝ) (k N : ℕ) :
    singleLargeGapSum p A k N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ A < (n : ℝ)),
        p n * discreteRenewalConv p k (N - n) := (rfl)

/-- Nonnegativity of `ProbabilityTheory.singleLargeGapSum` for a nonnegative sequence $p$. -/
lemma singleLargeGapSum_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (A : ℝ) (k N : ℕ) :
    0 ≤ singleLargeGapSum p A k N :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (hp n) (discreteRenewalConv_nonneg hp k (N - n))

/-- The double-large-gap convolution sum
$S_2(k, N; A) = \sum_{1 \le n_1 \le N,\, n_1 > A} p(n_1)\,S_1(k, N - n_1; A)$. -/
noncomputable def doubleLargeGapSum (p : ℕ → ℝ) (A : ℝ) (k N : ℕ) : ℝ :=
  ∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n₁ : ℕ ↦ A < (n₁ : ℝ)),
    p n₁ * singleLargeGapSum p A k (N - n₁)

/-- Evaluation of `ProbabilityTheory.doubleLargeGapSum`. -/
@[simp, grind =] lemma doubleLargeGapSum_apply (p : ℕ → ℝ) (A : ℝ) (k N : ℕ) :
    doubleLargeGapSum p A k N =
      ∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n₁ : ℕ ↦ A < (n₁ : ℝ)),
        p n₁ * singleLargeGapSum p A k (N - n₁) := (rfl)

/-- Nonnegativity of `ProbabilityTheory.doubleLargeGapSum` for a nonnegative sequence $p$. -/
lemma doubleLargeGapSum_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (A : ℝ) (k N : ℕ) :
    0 ≤ doubleLargeGapSum p A k N :=
  Finset.sum_nonneg fun n₁ _ ↦ mul_nonneg (hp n₁) (singleLargeGapSum_nonneg hp A k (N - n₁))

/-! #### Measure-convolution bridge, witnesses, and truncation closure -/

/-- The atomic measure $\mu_p = \sum_{n=0}^\infty \mathrm{ofReal}(p(n))\,\delta_n$ on $\mathbb{N}$
associated to a real weight sequence $p : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def discreteRenewalMeasure (p : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (p n) • Measure.dirac n

/-- Unfolding formula for `ProbabilityTheory.discreteRenewalMeasure`. -/
lemma discreteRenewalMeasure_def (p : ℕ → ℝ) :
    discreteRenewalMeasure p = Measure.sum fun n ↦ ENNReal.ofReal (p n) • Measure.dirac n := (rfl)

/-- The atomic measure `ProbabilityTheory.discreteRenewalMeasure` is always $s$-finite. -/
instance instSFiniteDiscreteRenewalMeasure (p : ℕ → ℝ) : SFinite (discreteRenewalMeasure p) := by
  rw [discreteRenewalMeasure_def]; infer_instance

/-- Singleton evaluation of `ProbabilityTheory.discreteRenewalMeasure` in $[0, \infty]$. -/
@[simp, grind =] lemma discreteRenewalMeasure_singleton (p : ℕ → ℝ) (n : ℕ) :
    discreteRenewalMeasure p {n} = ENNReal.ofReal (p n) := by
  rw [discreteRenewalMeasure_def, Measure.sum_smul_dirac_singleton]

/-- If $p : \mathbb{N} \to \mathbb{R}$ is summable, then `ProbabilityTheory.discreteRenewalMeasure`
is a finite measure on $\mathbb{N}$. -/
theorem isFiniteMeasure_discreteRenewalMeasure {p : ℕ → ℝ} (hsum : Summable p) :
    IsFiniteMeasure (discreteRenewalMeasure p) := by
  refine ⟨?_⟩
  rw [discreteRenewalMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact hsum.tsum_ofReal_lt_top

/-- For a nonnegative sequence $p$, the real measure of $\{n\}$ under
`ProbabilityTheory.discreteRenewalMeasure` equals $p(n)$. -/
theorem discreteRenewalMeasure_real_singleton {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (n : ℕ) :
    (discreteRenewalMeasure p).real {n} = p n := by
  rw [Measure.real_def, discreteRenewalMeasure_singleton, ENNReal.toReal_ofReal (hp n)]

private lemma conv_discreteRenewalMeasure_singleton (ν : Measure ℕ) [SFinite ν]
    {p : ℕ → ℝ} (hp0 : p 0 = 0) (N : ℕ) :
    (ν ∗ discreteRenewalMeasure p) {N} =
      ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (p n) * ν {N - n} := by
  rw [Measure.conv_comm, Measure.conv_apply_singleton_nat]
  simp_rw [discreteRenewalMeasure_singleton]
  symm
  refine Finset.sum_subset
    (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)) ?_
  intro n hn hnot
  have hn0 : n = 0 := by
    simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc, not_and] at hnot; omega
  subst hn0; simp [hp0]

private lemma convolutionPower_discreteRenewalMeasure_singleton {p : ℕ → ℝ}
    (hp0 : p 0 = 0) (hp : ∀ n, 0 ≤ p n) (k N : ℕ) :
    (discreteRenewalMeasure p).convolutionPower k {N} =
      ENNReal.ofReal (discreteRenewalConv p k N) := by
  induction k generalizing N with
  | zero =>
    rw [Measure.convolutionPower_zero, discreteRenewalConv_zero,
      Measure.dirac_apply' _ (measurableSet_singleton N)]
    split_ifs with hN
    · subst hN; simp
    · simp [Set.mem_singleton_iff, Ne.symm hN]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, conv_discreteRenewalMeasure_singleton _ hp0,
      discreteRenewalConv_succ,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hp n) (discreteRenewalConv_nonneg hp k _)]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [ih (N - n), ENNReal.ofReal_mul (hp n)]

/-- If $p(0) = 0$ and $p$ is pointwise nonnegative, then the real singleton mass of the $k$-fold
additive convolution power of `ProbabilityTheory.discreteRenewalMeasure` at $N$ agrees with
$p^{*k}(N)$. -/
theorem convolutionPower_discreteRenewalMeasure_real_singleton {p : ℕ → ℝ}
    (hp0 : p 0 = 0) (hp : ∀ n, 0 ≤ p n) (k N : ℕ) :
    ((discreteRenewalMeasure p).convolutionPower k).real {N} = discreteRenewalConv p k N := by
  rw [Measure.real_def, convolutionPower_discreteRenewalMeasure_singleton hp0 hp,
    ENNReal.toReal_ofReal (discreteRenewalConv_nonneg hp k N)]

/-- If $p(0) = 0$, $p \ge 0$, and $p$ is summable, then $\mu_p$ is a finite measure with singleton
masses $\mu_p(\{n\}) = p(n)$ whose $k$-fold measure convolution powers satisfy
$\mu_p^{*k}(\{N\}) = p^{*k}(N)$ in real measure. -/
theorem isFiniteMeasure_and_convolutionPower_discreteRenewalMeasure {p : ℕ → ℝ}
    (hp0 : p 0 = 0) (hp : ∀ n, 0 ≤ p n) (hsum : Summable p) :
    IsFiniteMeasure (discreteRenewalMeasure p) ∧
      (∀ n, (discreteRenewalMeasure p).real {n} = p n) ∧
      ∀ k N, ((discreteRenewalMeasure p).convolutionPower k).real {N} =
        discreteRenewalConv p k N :=
  ⟨isFiniteMeasure_discreteRenewalMeasure hsum, discreteRenewalMeasure_real_singleton hp,
    convolutionPower_discreteRenewalMeasure_real_singleton hp0 hp⟩

/-- The constant-one sequence on $\mathbb{N}$ is not a discrete renewal kernel. -/
theorem not_isDiscreteRenewalKernel_const_one :
    ¬ IsDiscreteRenewalKernel (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isDiscreteRenewalKernel_iff]; norm_num

/-- The zero sequence on $\mathbb{N}$ is a discrete renewal kernel. -/
theorem isDiscreteRenewalKernel_zero : IsDiscreteRenewalKernel 0 :=
  isDiscreteRenewalKernel_iff.mpr ⟨rfl, fun _ ↦ le_rfl, summable_zero, by simp⟩

/-- The zero sequence on $\mathbb{N}$ is not a proper discrete renewal kernel. -/
theorem not_isProperDiscreteRenewalKernel_zero : ¬ IsProperDiscreteRenewalKernel 0 := by
  rw [isProperDiscreteRenewalKernel_iff]; simp

/-- The zero sequence is a discrete renewal kernel that is not proper. -/
theorem isDiscreteRenewalKernel_zero_and_not_proper :
    IsDiscreteRenewalKernel 0 ∧ ¬ IsProperDiscreteRenewalKernel 0 :=
  ⟨isDiscreteRenewalKernel_zero, not_isProperDiscreteRenewalKernel_zero⟩

/-- The unit-step indicator sequence $n \mapsto \mathbf{1}_{\{n = 1\}}$ is a proper discrete
renewal kernel. -/
theorem isProperDiscreteRenewalKernel_ite_one :
    IsProperDiscreteRenewalKernel (fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0) := by
  have hhas : HasSum (fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (1 : ℕ) (1 : ℝ)
  refine ⟨⟨by norm_num, fun n ↦ ?_, hhas.summable, hhas.tsum_eq.le⟩, hhas.tsum_eq⟩
  dsimp only; split_ifs <;> norm_num

/-- Non-vacuity witness: there exists a proper discrete renewal kernel on $\mathbb{N}$. -/
theorem exists_isProperDiscreteRenewalKernel : ∃ p : ℕ → ℝ, IsProperDiscreteRenewalKernel p :=
  ⟨_, isProperDiscreteRenewalKernel_ite_one⟩

/-- Non-tautology separation witness: there exists a nonzero defective discrete renewal kernel on
$\mathbb{N}$ that is not proper. -/
theorem exists_not_isProperDiscreteRenewalKernel :
    ∃ p : ℕ → ℝ, IsDiscreteRenewalKernel p ∧ ¬ IsProperDiscreteRenewalKernel p := by
  refine ⟨fun n : ℕ ↦ if n = 1 then (1 / 2 : ℝ) else 0, ?_, ?_⟩
  · have hhas : HasSum (fun n : ℕ ↦ if n = 1 then (1 / 2 : ℝ) else 0) (1 / 2) := by
      simpa using hasSum_ite_eq (1 : ℕ) (1 / 2 : ℝ)
    refine ⟨by norm_num, fun n ↦ ?_, hhas.summable, by linarith [hhas.tsum_eq]⟩
    dsimp only; split_ifs <;> norm_num
  · intro hp
    have hhas : HasSum (fun n : ℕ ↦ if n = 1 then (1 / 2 : ℝ) else 0) (1 / 2) := by
      simpa using hasSum_ite_eq (1 : ℕ) (1 / 2 : ℝ)
    linarith [hp.tsum_eq_one, hhas.tsum_eq]

/-- Non-vacuity witness: there exists a discrete renewal kernel on $\mathbb{N}$. -/
theorem exists_isDiscreteRenewalKernel : ∃ p : ℕ → ℝ, IsDiscreteRenewalKernel p :=
  ⟨_, isProperDiscreteRenewalKernel_ite_one.isDiscreteRenewalKernel⟩

/-- Non-tautology witness: there exists a sequence on $\mathbb{N}$ that is not a discrete renewal
kernel. -/
theorem exists_not_isDiscreteRenewalKernel : ∃ p : ℕ → ℝ, ¬ IsDiscreteRenewalKernel p :=
  ⟨_, not_isDiscreteRenewalKernel_const_one⟩

/-- Truncating a discrete renewal kernel at any real threshold $A \in \mathbb{R}$ yields another
discrete renewal kernel. -/
theorem IsDiscreteRenewalKernel.truncatedRenewalKernel {p : ℕ → ℝ}
    (hp : IsDiscreteRenewalKernel p) (A : ℝ) :
    IsDiscreteRenewalKernel (ProbabilityTheory.truncatedRenewalKernel p A) := by
  have hnn := truncatedRenewalKernel_nonneg hp.nonneg A
  have hle := truncatedRenewalKernel_le hp.nonneg A
  have hsum := Summable.of_nonneg_of_le hnn hle hp.summable
  exact ⟨truncatedRenewalKernel_zero hp.zero_eq A, hnn, hsum,
    (hsum.tsum_le_tsum hle hp.summable).trans hp.tsum_le_one⟩

/-! #### First- and second-moment Bonferroni inequalities and Doney's large-jump bound -/

private lemma pinnedLargeGapMass_succ (p : ℕ → ℝ) (A : ℝ) (k N : ℕ) :
    pinnedLargeGapMass p A (k + 1) N =
      singleLargeGapSum p A k N +
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℝ) ≤ A),
          p n * pinnedLargeGapMass p A k (N - n) := by
  rw [pinnedLargeGapMass_apply, discreteRenewalConv_succ, discreteRenewalConv_succ,
    ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n : ℕ ↦ A < (n : ℝ))]
  congr 1
  · rw [singleLargeGapSum_apply]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnotle : ¬ ((n : ℝ) ≤ A) := not_le.mpr (Finset.mem_filter.mp hn).2
    simp [truncatedRenewalKernel_apply, hnotle]
  · rw [Finset.filter_congr fun (n : ℕ) _ ↦ (not_lt : ¬ A < (n : ℝ) ↔ (n : ℝ) ≤ A)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : (n : ℝ) ≤ A := (Finset.mem_filter.mp hn).2
    simp only [truncatedRenewalKernel_apply, hle, ↓reduceIte, pinnedLargeGapMass_apply]; ring

private lemma sum_Icc_one_sub_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n), F n m) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 (N - m), F n m := by
  have hinner (a : ℕ) (ha : a ∈ Finset.Icc 1 N) (G : ℕ → ℝ) :
      (∑ b ∈ Finset.Icc 1 (N - a), G b) =
        ∑ b ∈ Finset.Icc 1 N, if a + b ≤ N then G b else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_Icc, Finset.mem_filter]
    have ha1 := (Finset.mem_Icc.mp ha).1; have ha2 := (Finset.mem_Icc.mp ha).2; omega
  calc
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n), F n m)
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, if n + m ≤ N then F n m else 0 :=
        Finset.sum_congr rfl fun n hn ↦ hinner n hn (F n)
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if m + n ≤ N then F n m else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by rw [Nat.add_comm]
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 (N - m), F n m :=
        Finset.sum_congr rfl fun m hm ↦ (hinner m hm fun n ↦ F n m).symm

private lemma sum_Icc_mul_filter_gt (p f : ℕ → ℝ) (A : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N,
        p n * ∑ m ∈ (Finset.Icc 1 (N - n)).filter (fun m : ℕ ↦ A < (m : ℝ)),
          p m * f (N - n - m)) =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ ↦ A < (m : ℝ)),
        p m * ∑ n ∈ Finset.Icc 1 (N - m), p n * f (N - m - n) := by
  simp only [Finset.sum_filter, Finset.mul_sum]
  calc
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n),
        p n * if A < (m : ℝ) then p m * f (N - n - m) else 0)
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n),
          if A < (m : ℝ) then p m * (p n * f (N - m - n)) else 0 :=
        Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
          split_ifs
          · rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm n m]; ring
          · ring
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 (N - m),
          if A < (m : ℝ) then p m * (p n * f (N - m - n)) else 0 :=
        sum_Icc_one_sub_swap N _
    _ = ∑ m ∈ Finset.Icc 1 N,
          if A < (m : ℝ) then ∑ n ∈ Finset.Icc 1 (N - m), p m * (p n * f (N - m - n)) else 0 :=
        Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

private lemma sum_mul_singleLargeGapSum (p : ℕ → ℝ) (A : ℝ) (k N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, p n * singleLargeGapSum p A k (N - n)) =
      singleLargeGapSum p A (k + 1) N := by
  simpa only [singleLargeGapSum_apply, discreteRenewalConv_succ] using
    sum_Icc_mul_filter_gt p (discreteRenewalConv p k) A N

private lemma sum_mul_doubleLargeGapSum (p : ℕ → ℝ) (A : ℝ) (j N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, p n * doubleLargeGapSum p A j (N - n)) =
      doubleLargeGapSum p A (j + 1) N := by
  simp only [doubleLargeGapSum_apply]
  rw [sum_Icc_mul_filter_gt p (singleLargeGapSum p A j) A N]
  exact Finset.sum_congr rfl fun n₁ _ ↦ by rw [sum_mul_singleLargeGapSum]

/-- First-moment Bonferroni upper bound on the pinned large-gap mass: for any pointwise nonnegative
sequence $p : \mathbb{N} \to \mathbb{R}$ (without requiring summability),
$Q_{> A}(M, N) \le M\,S_1(\max(M - 1, 0), N; A)$. -/
theorem pinnedLargeGapMass_le_mul_singleLargeGapSum {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (A : ℝ) (M N : ℕ) :
    pinnedLargeGapMass p A M N ≤ (M : ℝ) * singleLargeGapSum p A (M - 1) N := by
  cases M with
  | zero => simp
  | succ m =>
    induction m generalizing N with
    | zero => rw [pinnedLargeGapMass_succ]; simp
    | succ k ih =>
      rw [pinnedLargeGapMass_succ, Nat.add_sub_cancel]
      have hsub :
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℝ) ≤ A),
              p n * pinnedLargeGapMass p A (k + 1) (N - n)
            ≤ ∑ n ∈ Finset.Icc 1 N, p n * pinnedLargeGapMass p A (k + 1) (N - n) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦
          mul_nonneg (hp n) (pinnedLargeGapMass_nonneg hp A (k + 1) (N - n))
      have hstep :
          ∑ n ∈ Finset.Icc 1 N, p n * pinnedLargeGapMass p A (k + 1) (N - n)
            ≤ ((k + 1 : ℕ) : ℝ) * singleLargeGapSum p A (k + 1) N := by
        calc
          ∑ n ∈ Finset.Icc 1 N, p n * pinnedLargeGapMass p A (k + 1) (N - n)
            ≤ ∑ n ∈ Finset.Icc 1 N,
                p n * (((k + 1 : ℕ) : ℝ) * singleLargeGapSum p A k (N - n)) :=
              Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (ih (N - n)) (hp n)
          _ = ((k + 1 : ℕ) : ℝ) * singleLargeGapSum p A (k + 1) N := by
              rw [← sum_mul_singleLargeGapSum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hlin : ((k + 1 + 1 : ℕ) : ℝ) * singleLargeGapSum p A (k + 1) N =
          singleLargeGapSum p A (k + 1) N +
            ((k + 1 : ℕ) : ℝ) * singleLargeGapSum p A (k + 1) N := by push_cast; ring
      linarith

/-- Second-moment Bonferroni lower bound on the pinned large-gap mass: for any pointwise
nonnegative sequence $p : \mathbb{N} \to \mathbb{R}$ (without requiring summability),
$M\,S_1(\max(M - 1, 0), N; A) - \binom{M}{2} S_2(\max(M - 2, 0), N; A) \le Q_{> A}(M, N)$. -/
theorem sub_choose_two_doubleLargeGapSum_le_pinnedLargeGapMass {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (A : ℝ) (M N : ℕ) :
    (M : ℝ) * singleLargeGapSum p A (M - 1) N -
        (M.choose 2 : ℝ) * doubleLargeGapSum p A (M - 2) N ≤
      pinnedLargeGapMass p A M N := by
  cases M with
  | zero => simp
  | succ m =>
    induction m generalizing N with
    | zero => rw [pinnedLargeGapMass_succ]; simp
    | succ k ih =>
      rw [pinnedLargeGapMass_succ, show k + 1 + 1 - 1 = k + 1 by omega,
        show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 = k + 2 from rfl]
      have hpart :
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℝ) ≤ A),
              p n * pinnedLargeGapMass p A (k + 1) (N - n)
            = (∑ n ∈ Finset.Icc 1 N, p n * pinnedLargeGapMass p A (k + 1) (N - n)) -
                ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ A < (n : ℝ)),
                  p n * pinnedLargeGapMass p A (k + 1) (N - n) := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n : ℕ ↦ A < (n : ℝ))
          (fun n ↦ p n * pinnedLargeGapMass p A (k + 1) (N - n))
        rw [Finset.filter_congr fun (n : ℕ) _ ↦ (not_lt : ¬ A < (n : ℝ) ↔ (n : ℝ) ≤ A)] at h
        linarith
      have hupper_tail :
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ A < (n : ℝ)),
              p n * pinnedLargeGapMass p A (k + 1) (N - n)
            ≤ ((k + 1 : ℕ) : ℝ) * doubleLargeGapSum p A k N := by
        calc
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ A < (n : ℝ)),
              p n * pinnedLargeGapMass p A (k + 1) (N - n)
            ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ A < (n : ℝ)),
                p n * (((k + 1 : ℕ) : ℝ) * singleLargeGapSum p A k (N - n)) :=
              Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
                (pinnedLargeGapMass_le_mul_singleLargeGapSum hp A (k + 1) (N - n)) (hp n)
          _ = ((k + 1 : ℕ) : ℝ) * doubleLargeGapSum p A k N := by
              rw [doubleLargeGapSum_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hlower_full :
          ((k + 1 : ℕ) : ℝ) * singleLargeGapSum p A (k + 1) N -
              (((k + 1).choose 2 : ℕ) : ℝ) * doubleLargeGapSum p A k N
            ≤ ∑ n ∈ Finset.Icc 1 N, p n * pinnedLargeGapMass p A (k + 1) (N - n) := by
        cases k with
        | zero =>
          have h1 : ∀ M', singleLargeGapSum p A 0 M' ≤ pinnedLargeGapMass p A 1 M' :=
            fun M' ↦ by simpa using ih M'
          calc
            ((1 : ℕ) : ℝ) * singleLargeGapSum p A 1 N -
                (((1 : ℕ).choose 2 : ℕ) : ℝ) * doubleLargeGapSum p A 0 N
              = ∑ n ∈ Finset.Icc 1 N, p n * singleLargeGapSum p A 0 (N - n) := by
                  rw [sum_mul_singleLargeGapSum]; norm_num
            _ ≤ ∑ n ∈ Finset.Icc 1 N, p n * pinnedLargeGapMass p A 1 (N - n) :=
                Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (h1 (N - n)) (hp n)
        | succ j =>
          calc
            ((j + 1 + 1 : ℕ) : ℝ) * singleLargeGapSum p A (j + 1 + 1) N -
                (((j + 1 + 1).choose 2 : ℕ) : ℝ) * doubleLargeGapSum p A (j + 1) N
              = ∑ n ∈ Finset.Icc 1 N, p n *
                  (((j + 1 + 1 : ℕ) : ℝ) * singleLargeGapSum p A (j + 1) (N - n) -
                    (((j + 1 + 1).choose 2 : ℕ) : ℝ) * doubleLargeGapSum p A j (N - n)) := by
                  rw [← sum_mul_singleLargeGapSum, ← sum_mul_doubleLargeGapSum,
                    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun n _ ↦ by ring
            _ ≤ ∑ n ∈ Finset.Icc 1 N, p n * pinnedLargeGapMass p A (j + 1 + 1) (N - n) :=
                Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (ih (N - n)) (hp n)
      have hs1 : ((k + 2 : ℕ) : ℝ) * singleLargeGapSum p A (k + 1) N =
          singleLargeGapSum p A (k + 1) N +
            ((k + 1 : ℕ) : ℝ) * singleLargeGapSum p A (k + 1) N := by push_cast; ring
      have hs2 : ((k + 2).choose 2 : ℝ) * doubleLargeGapSum p A k N =
          ((k + 1).choose 2 : ℝ) * doubleLargeGapSum p A k N +
            ((k + 1 : ℕ) : ℝ) * doubleLargeGapSum p A k N := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
        push_cast; ring
      linarith

/-- Quantitative Bonferroni approximation bound: for any pointwise nonnegative sequence
$p : \mathbb{N} \to \mathbb{R}$,
$\lvert Q_{> A}(M, N) - M\,S_1(\max(M - 1, 0), N; A)\rvert \le M^2 S_2(\max(M - 2, 0), N; A)$. -/
theorem abs_pinnedLargeGapMass_sub_le {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (A : ℝ) (M N : ℕ) :
    |pinnedLargeGapMass p A M N - (M : ℝ) * singleLargeGapSum p A (M - 1) N| ≤
      (M : ℝ) ^ 2 * doubleLargeGapSum p A (M - 2) N := by
  have hup := pinnedLargeGapMass_le_mul_singleLargeGapSum hp A M N
  have hlow := sub_choose_two_doubleLargeGapSum_le_pinnedLargeGapMass hp A M N
  have hs2 : 0 ≤ doubleLargeGapSum p A (M - 2) N := doubleLargeGapSum_nonneg hp A (M - 2) N
  have hchoose : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast (show M.choose 2 ≤ M ^ 2 by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left M (Nat.sub_le M 1)))
  have habs :
      |pinnedLargeGapMass p A M N - (M : ℝ) * singleLargeGapSum p A (M - 1) N| ≤
        (M.choose 2 : ℝ) * doubleLargeGapSum p A (M - 2) N :=
    abs_le.mpr ⟨by linarith, by linarith [mul_nonneg (Nat.cast_nonneg (M.choose 2)) hs2]⟩
  exact habs.trans (mul_le_mul_of_nonneg_right hchoose hs2)

/-- Doney's subcritical large-jump relative-error bound: for any pointwise nonnegative sequence
$p : \mathbb{N} \to \mathbb{R}$, step count $k \ge 1$, site $m \in \mathbb{N}$, cutoff
$A \in \mathbb{R}$, and normalizing scale $s > 0$,
$\lvert p^{*k}(m) / (k s) - 1\rvert \le \lvert S_1(k - 1, m; A) / s - 1\rvert
+ k\,S_2(\max(k - 2, 0), m; A) / s + Q_{\le A}(k, m) / (k s)$. -/
theorem abs_discreteRenewalConv_div_sub_one_le {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    |discreteRenewalConv p k m / ((k : ℝ) * s) - 1| ≤
      |singleLargeGapSum p A (k - 1) m / s - 1| +
        (k : ℝ) * doubleLargeGapSum p A (k - 2) m / s +
        pinnedBoundedGapMass p A k m / ((k : ℝ) * s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hks_pos : 0 < (k : ℝ) * s := mul_pos hk_pos hs
  have hsplit :
      discreteRenewalConv p k m / ((k : ℝ) * s) - 1 =
        (singleLargeGapSum p A (k - 1) m / s - 1) +
          (pinnedLargeGapMass p A k m - (k : ℝ) * singleLargeGapSum p A (k - 1) m) /
            ((k : ℝ) * s) +
          pinnedBoundedGapMass p A k m / ((k : ℝ) * s) := by
    rw [pinnedLargeGapMass_apply, pinnedBoundedGapMass_apply]; field_simp; ring
  rw [hsplit]
  have htri1 := abs_add_le
    ((singleLargeGapSum p A (k - 1) m / s - 1) +
      (pinnedLargeGapMass p A k m - (k : ℝ) * singleLargeGapSum p A (k - 1) m) / ((k : ℝ) * s))
    (pinnedBoundedGapMass p A k m / ((k : ℝ) * s))
  have htri2 := abs_add_le
    (singleLargeGapSum p A (k - 1) m / s - 1)
    ((pinnedLargeGapMass p A k m - (k : ℝ) * singleLargeGapSum p A (k - 1) m) / ((k : ℝ) * s))
  have hmid :
      |(pinnedLargeGapMass p A k m - (k : ℝ) * singleLargeGapSum p A (k - 1) m) /
          ((k : ℝ) * s)| ≤
        (k : ℝ) * doubleLargeGapSum p A (k - 2) m / s := by
    rw [abs_div, abs_of_pos hks_pos]
    calc
      |pinnedLargeGapMass p A k m - (k : ℝ) * singleLargeGapSum p A (k - 1) m| / ((k : ℝ) * s)
        ≤ ((k : ℝ) ^ 2 * doubleLargeGapSum p A (k - 2) m) / ((k : ℝ) * s) :=
          div_le_div_of_nonneg_right (abs_pinnedLargeGapMass_sub_le hp A k m) hks_pos.le
      _ = (k : ℝ) * doubleLargeGapSum p A (k - 2) m / s := by field_simp
  have htail :
      |pinnedBoundedGapMass p A k m / ((k : ℝ) * s)| =
        pinnedBoundedGapMass p A k m / ((k : ℝ) * s) :=
    abs_of_nonneg (div_nonneg (pinnedBoundedGapMass_nonneg hp A k m) hks_pos.le)
  linarith

/-! ### Subsection 1.2: Discrete renewal survival sequences and hazard product factorizations -/

/-- The discrete renewal survival probability $\Phi^{(0)}(t) = \sum_{r=0}^\infty \psi(t + 1 + r)$
past step $t \in \mathbb{N}$ (taking value $0$ if $\psi$ is not summable). -/
noncomputable def discreteRenewalSurvival (ψ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' r : ℕ, ψ (t + 1 + r)

/-- Evaluation of `ProbabilityTheory.discreteRenewalSurvival`. -/
@[simp, grind =] lemma discreteRenewalSurvival_apply (ψ : ℕ → ℝ) (t : ℕ) :
    discreteRenewalSurvival ψ t = ∑' r : ℕ, ψ (t + 1 + r) := (rfl)

/-- The discrete renewal hazard rate $\alpha_t = \psi(t) / \sum_{r=0}^\infty \psi(t + r)$ at step
$t \in \mathbb{N}$ (taking value $0$ when the denominator vanishes). -/
noncomputable def discreteRenewalHazard (ψ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ψ t / ∑' r : ℕ, ψ (t + r)

/-- Evaluation of `ProbabilityTheory.discreteRenewalHazard`. -/
@[simp, grind =] lemma discreteRenewalHazard_apply (ψ : ℕ → ℝ) (t : ℕ) :
    discreteRenewalHazard ψ t = ψ t / ∑' r : ℕ, ψ (t + r) := (rfl)

/-- The shifted geometric sequence $g_p : \mathbb{N} \to \mathbb{R}$ defined by $g_p(0) = 0$ and
$g_p(k + 1) = p(1 - p)^k$ for $k \in \mathbb{N}$. -/
def shiftedGeometricSeq (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => p * (1 - p) ^ k

/-- Evaluation of `ProbabilityTheory.shiftedGeometricSeq` at $0$. -/
@[simp, grind =] lemma shiftedGeometricSeq_zero (p : ℝ) : shiftedGeometricSeq p 0 = 0 := (rfl)

/-- Evaluation of `ProbabilityTheory.shiftedGeometricSeq` at $k + 1$. -/
@[simp, grind =] lemma shiftedGeometricSeq_succ (p : ℝ) (k : ℕ) :
    shiftedGeometricSeq p (k + 1) = p * (1 - p) ^ k := (rfl)

/-- For $t \ge 1$, the discrete renewal hazard rate satisfies
$\alpha_t = \psi(t) / \Phi^{(0)}(t - 1)$. -/
theorem discreteRenewalHazard_eq_div_survival {ψ : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    discreteRenewalHazard ψ t = ψ t / discreteRenewalSurvival ψ (t - 1) := by
  rw [discreteRenewalHazard_apply, discreteRenewalSurvival_apply, Nat.sub_add_cancel ht]

private lemma discreteRenewalSurvival_sub_succ {ψ : ℕ → ℝ} (hψ : Summable ψ) (k : ℕ) :
    discreteRenewalSurvival ψ k - discreteRenewalSurvival ψ (k + 1) = ψ (k + 1) := by
  have hshift : Summable (fun r : ℕ ↦ ψ (k + 1 + r)) :=
    hψ.comp_injective (add_right_injective (k + 1))
  have hsplit := hshift.tsum_eq_zero_add
  have hrew : (∑' r : ℕ, ψ (k + 1 + (r + 1))) = ∑' r : ℕ, ψ (k + 1 + 1 + r) :=
    tsum_congr fun r ↦ congrArg ψ (by omega)
  rw [discreteRenewalSurvival_apply, discreteRenewalSurvival_apply, ← hrew]
  linarith

/-- If $\psi : \mathbb{N} \to \mathbb{R}$ is summable, then
$\Phi^{(0)}(t - 1) - \Phi^{(0)}(t) = \psi(t)$ for every $t \ge 1$. -/
theorem discreteRenewalSurvival_sub_eq {ψ : ℕ → ℝ} (hψ : Summable ψ) {t : ℕ} (ht : 1 ≤ t) :
    discreteRenewalSurvival ψ (t - 1) - discreteRenewalSurvival ψ t = ψ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht
  simpa using discreteRenewalSurvival_sub_succ hψ k

/-- If $\psi$ is pointwise nonnegative, then $\Phi^{(0)}(t) \ge 0$ for all $t \in \mathbb{N}$. -/
theorem discreteRenewalSurvival_nonneg {ψ : ℕ → ℝ} (hψ : ∀ n, 0 ≤ ψ n) (t : ℕ) :
    0 ≤ discreteRenewalSurvival ψ t := tsum_nonneg fun r ↦ hψ (t + 1 + r)

/-- If $\psi$ is pointwise nonnegative, then $\alpha_t \ge 0$ for all $t \in \mathbb{N}$. -/
theorem discreteRenewalHazard_nonneg {ψ : ℕ → ℝ} (hψ : ∀ n, 0 ≤ ψ n) (t : ℕ) :
    0 ≤ discreteRenewalHazard ψ t := div_nonneg (hψ t) (tsum_nonneg fun r ↦ hψ (t + r))

/-- If $\psi$ is pointwise nonnegative and summable, then $\alpha_t \le 1$ for all
$t \in \mathbb{N}$. -/
theorem discreteRenewalHazard_le_one {ψ : ℕ → ℝ} (hψ : ∀ n, 0 ≤ ψ n) (hsum : Summable ψ)
    (t : ℕ) : discreteRenewalHazard ψ t ≤ 1 := by
  rw [discreteRenewalHazard_apply]
  have hshift : Summable (fun r : ℕ ↦ ψ (t + r)) := hsum.comp_injective (add_right_injective t)
  have hden_nonneg : 0 ≤ ∑' r : ℕ, ψ (t + r) := tsum_nonneg fun r ↦ hψ (t + r)
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · rw [div_le_iff₀ hpos, one_mul]; simpa using hshift.le_tsum 0 fun r _ ↦ hψ (t + r)

/-- For a proper discrete renewal kernel $\psi$, $\Phi^{(0)}(0) = 1$. -/
theorem IsProperDiscreteRenewalKernel.discreteRenewalSurvival_zero {ψ : ℕ → ℝ}
    (hψ : IsProperDiscreteRenewalKernel ψ) : discreteRenewalSurvival ψ 0 = 1 := by
  have hsplit := hψ.summable.tsum_eq_zero_add
  rw [hψ.tsum_eq_one, hψ.zero_eq, zero_add] at hsplit
  rw [discreteRenewalSurvival_apply]
  simpa [Nat.add_comm] using hsplit.symm

/-- For a proper discrete renewal kernel $\psi$,
$\Phi^{(0)}(t) = 1 - \sum_{r=1}^t \psi(r)$ for every $t \in \mathbb{N}$. -/
theorem IsProperDiscreteRenewalKernel.discreteRenewalSurvival_eq_one_sub_sum {ψ : ℕ → ℝ}
    (hψ : IsProperDiscreteRenewalKernel ψ) (t : ℕ) :
    discreteRenewalSurvival ψ t = 1 - ∑ r ∈ Finset.Icc 1 t, ψ r := by
  induction t with
  | zero => simpa using hψ.discreteRenewalSurvival_zero
  | succ k ih =>
    have hrec := discreteRenewalSurvival_sub_succ hψ.summable k
    have hsum := Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) ψ
    linarith

/-- Universal discrete hazard product factorization of survival: for any proper discrete renewal
kernel $\psi$ and every $t \in \mathbb{N}$,
$\Phi^{(0)}(t) = \prod_{r=1}^t (1 - \alpha_r)$. -/
theorem IsProperDiscreteRenewalKernel.discreteRenewalSurvival_eq_prod {ψ : ℕ → ℝ}
    (hψ : IsProperDiscreteRenewalKernel ψ) (t : ℕ) :
    discreteRenewalSurvival ψ t = ∏ r ∈ Finset.Icc 1 t, (1 - discreteRenewalHazard ψ r) := by
  induction t with
  | zero => simpa using hψ.discreteRenewalSurvival_zero
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 k), ← ih,
      discreteRenewalHazard_eq_div_survival (Nat.le_add_left 1 k), Nat.add_sub_cancel]
    have hrec := discreteRenewalSurvival_sub_succ hψ.summable k
    by_cases h0 : discreteRenewalSurvival ψ k = 0
    · have hnn1 := discreteRenewalSurvival_nonneg hψ.nonneg (k + 1)
      have hnn2 := hψ.nonneg (k + 1)
      have hnext0 : discreteRenewalSurvival ψ (k + 1) = 0 := by linarith
      rw [h0, hnext0, zero_mul]
    · calc
        discreteRenewalSurvival ψ (k + 1)
          = discreteRenewalSurvival ψ k - ψ (k + 1) := by linarith
        _ = discreteRenewalSurvival ψ k * (1 - ψ (k + 1) / discreteRenewalSurvival ψ k) := by
            field_simp

/-- Universal discrete hazard product factorization of point masses: for any proper discrete
renewal kernel $\psi$ and every $t \ge 1$,
$\psi(t) = \alpha_t \prod_{r=1}^{t-1} (1 - \alpha_r)$. -/
theorem IsProperDiscreteRenewalKernel.apply_eq_hazard_mul_prod {ψ : ℕ → ℝ}
    (hψ : IsProperDiscreteRenewalKernel ψ) {t : ℕ} (ht : 1 ≤ t) :
    ψ t =
      discreteRenewalHazard ψ t * ∏ r ∈ Finset.Icc 1 (t - 1), (1 - discreteRenewalHazard ψ r) := by
  rw [← hψ.discreteRenewalSurvival_eq_prod (t - 1), discreteRenewalHazard_eq_div_survival ht]
  have hrec := discreteRenewalSurvival_sub_eq hψ.summable ht
  by_cases h0 : discreteRenewalSurvival ψ (t - 1) = 0
  · have hnn_surv := discreteRenewalSurvival_nonneg hψ.nonneg t
    have hnn_pt := hψ.nonneg t
    have hpt0 : ψ t = 0 := by linarith
    rw [h0, hpt0, mul_zero]
  · exact (div_mul_cancel₀ (ψ t) h0).symm

private lemma hasSum_shiftedGeometricSeq_succ {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasSum (fun k : ℕ ↦ p * (1 - p) ^ k) 1 := by
  have hgeom := hasSum_geometric_of_lt_one (r := 1 - p) (by linarith [hp.2]) (by linarith [hp.1])
  simpa [sub_sub_cancel, mul_inv_cancel₀ hp.1.ne'] using hgeom.mul_left p

/-- For $p \in (0, 1)$, the shifted geometric sequence $g_p$ is a proper discrete renewal
kernel. -/
theorem isProperDiscreteRenewalKernel_shiftedGeometricSeq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsProperDiscreteRenewalKernel (shiftedGeometricSeq p) := by
  have hsucc : HasSum (fun k : ℕ ↦ shiftedGeometricSeq p (k + 1)) 1 :=
    hasSum_shiftedGeometricSeq_succ hp
  have hsum : Summable (shiftedGeometricSeq p) :=
    (_root_.summable_nat_add_iff 1).mp hsucc.summable
  have htsum : ∑' n, shiftedGeometricSeq p n = 1 := by
    rw [hsum.tsum_eq_zero_add, shiftedGeometricSeq_zero, zero_add, hsucc.tsum_eq]
  refine ⟨⟨rfl, fun n ↦ ?_, hsum, htsum.le⟩, htsum⟩
  cases n with
  | zero => exact le_rfl
  | succ k =>
    rw [shiftedGeometricSeq_succ]
    exact mul_nonneg hp.1.le (pow_nonneg (by linarith [hp.2]) k)

/-- For $p \in (0, 1)$, the survival sequence of the shifted geometric law $g_p$ is
$\Phi^{(0)}(t) = (1 - p)^t$ for all $t \in \mathbb{N}$. -/
theorem discreteRenewalSurvival_shiftedGeometricSeq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (t : ℕ) :
    discreteRenewalSurvival (shiftedGeometricSeq p) t = (1 - p) ^ t := by
  rw [discreteRenewalSurvival_apply]
  have hrew :
      (fun r : ℕ ↦ shiftedGeometricSeq p (t + 1 + r)) =
        fun r : ℕ ↦ (1 - p) ^ t * (p * (1 - p) ^ r) := by
    ext r; rw [show t + 1 + r = (t + r) + 1 by omega, shiftedGeometricSeq_succ, pow_add]; ring
  rw [hrew]
  have hhas := (hasSum_shiftedGeometricSeq_succ hp).mul_left ((1 - p) ^ t)
  rw [mul_one] at hhas
  exact hhas.tsum_eq

/-- For $p \in (0, 1)$, the discrete renewal hazard rate of the shifted geometric law $g_p$ is
constant and equal to $p$ for all $t \ge 1$. -/
theorem discreteRenewalHazard_shiftedGeometricSeq {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {t : ℕ} (ht : 1 ≤ t) :
    discreteRenewalHazard (shiftedGeometricSeq p) t = p := by
  rw [discreteRenewalHazard_eq_div_survival ht, discreteRenewalSurvival_shiftedGeometricSeq hp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht
  rw [Nat.add_sub_cancel, shiftedGeometricSeq_succ]
  have h1p : 1 - p ≠ 0 := by linarith [hp.2]
  exact mul_div_cancel_right₀ p (pow_ne_zero k h1p)

end ProbabilityTheory
end
