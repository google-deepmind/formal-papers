module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Feedforward

import Mathlib.Topology.Order.Basic

/-!
# Hard-Threshold Activation Pruning, Sparsity, and Complexity Reduction

This module develops hard-thresholded scalar activations
`ThresholdPruning.hardThresholdActivation σ ε`, the thresholded rectified linear unit
`ThresholdPruning.thresholdReLU ε`, finite-vector sparsity counts and sparsity ratios,
active-support matrix-vector evaluation, and multilayer threshold-pruned feedforward networks
`FeedforwardNet.evalThresholdLayer`. It proves exact sparsity monotonicity and strict sparsity
gains, reduction of active scalar multiplications relative to the dense weight count
`FeedforwardNet.weightCount`, vanishing of parameter derivatives on pruned neurons, and uniform
multilayer approximation-error bounds for threshold-pruned ReLU networks. All results are proved
under standard Lean axioms.

## Main definitions

* `PaperLib.NeuralNetwork.ThresholdPruning.relu`: rectified linear unit `x ↦ max 0 x`.
* `PaperLib.NeuralNetwork.ThresholdPruning.hardThresholdActivation`: pruned activation setting
  inputs `x ≤ ε` to `0` and retaining `σ x` for `x > ε`.
* `PaperLib.NeuralNetwork.ThresholdPruning.thresholdReLU`: thresholded ReLU
  `hardThresholdActivation id ε`.
* `PaperLib.NeuralNetwork.ThresholdPruning.zeroSupport`,
  `PaperLib.NeuralNetwork.ThresholdPruning.activeSupport`,
  `PaperLib.NeuralNetwork.ThresholdPruning.zeroCount`,
  `PaperLib.NeuralNetwork.ThresholdPruning.activeCount`,
  `PaperLib.NeuralNetwork.ThresholdPruning.sparsityRatio`: zero and nonzero index sets, counts,
  and sparsity fraction of a finite real vector.
* `PaperLib.NeuralNetwork.ThresholdPruning.activeEdgeSupport`,
  `PaperLib.NeuralNetwork.ThresholdPruning.activeEdgeCount`: set and count of nonzero scalar
  products `W j u * a u` in a dense matrix-vector multiplication.
* `PaperLib.NeuralNetwork.ThresholdPruning.thresholdLayer`: single affine layer followed by
  neuronwise hard-thresholded activation.
* `PaperLib.NeuralNetwork.FeedforwardNet.evalThresholdLayer`,
  `PaperLib.NeuralNetwork.FeedforwardNet.preActivationThreshold`,
  `PaperLib.NeuralNetwork.FeedforwardNet.evalThreshold`,
  `PaperLib.NeuralNetwork.FeedforwardNet.evalThresholdFrom`,
  `PaperLib.NeuralNetwork.FeedforwardNet.activeMulCount`: multilayer threshold-pruned forward pass
  and total active scalar weight-activation multiplication count.

## Main results

* `PaperLib.NeuralNetwork.ThresholdPruning.abs_relu_sub_thresholdReLU_le`,
  `PaperLib.NeuralNetwork.ThresholdPruning.relu_sub_thresholdReLU_self`: sharp uniform error bound
  `|relu x - thresholdReLU ε x| ≤ ε`, attained at `x = ε`.
* `PaperLib.NeuralNetwork.ThresholdPruning.abs_sub_hardThresholdActivation_le`: uniform bound
  `|σ x - hardThresholdActivation σ ε x| ≤ σ ε` for monotone activations nonnegative on `(-∞, ε]`.
* `PaperLib.NeuralNetwork.ThresholdPruning.hasDerivAt_hardThresholdActivation_of_lt`,
  `PaperLib.NeuralNetwork.ThresholdPruning.hasDerivAt_hardThresholdActivation_of_gt`,
  `PaperLib.NeuralNetwork.ThresholdPruning.not_continuousAt_hardThresholdActivation`: local
  derivatives off the threshold `ε` and jump discontinuity at `ε` when `σ ε ≠ 0`.
* `PaperLib.NeuralNetwork.ThresholdPruning.zeroCount_thresholdLayer_mono`,
  `PaperLib.NeuralNetwork.ThresholdPruning.zeroCount_thresholdLayer_lt`,
  `PaperLib.NeuralNetwork.ThresholdPruning.zeroCount_thresholdLayer_sigmoid_pos`: threshold
  monotonicity and strict sparsity increase for pruned layers (and over unpruned ReLU and sigmoid
  layers).
* `PaperLib.NeuralNetwork.FeedforwardNet.activeMulCount_add_pruned_le_weightCount`,
  `PaperLib.NeuralNetwork.FeedforwardNet.activeMulCount_lt_weightCount_of_pruned_activation`:
  multilayer active-multiplication upper bound and strict computational complexity reduction.
* `PaperLib.NeuralNetwork.FeedforwardNet.abs_evalThresholdLayer_uniform_relu_sub_le`,
  `PaperLib.NeuralNetwork.FeedforwardNet.exists_pos_threshold_uniform_relu_approx`: explicit
  Lipschitz error propagation and arbitrary uniform accuracy preservation for threshold-pruned
  multilayer ReLU networks.

## References

* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 2009, ISBN 978-0-521-11862-0.
* T. Hoefler, D. Alistarh, T. Ben-Nun, N. Dryden, and A. Peste, *Sparsity in Deep Learning:
  Pruning and Growth for Efficient Inference and Training in Neural Networks*, Journal of Machine
  Learning Research 22 (2021), no. 241, 1–124.
* Mee Seong Im, Venkat R. Dasari, *Computational complexity reduction of deep neural networks*,
  arXiv:2207.14620 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Topology
open scoped BigOperators

namespace PaperLib
namespace NeuralNetwork

namespace ThresholdPruning

section ScalarActivations

/-- Standard rectified linear unit `relu x = max 0 x`, returning `0` for `x ≤ 0` and `x` for
`x > 0`. -/
def relu (x : ℝ) : ℝ :=
  max 0 x

theorem relu_of_le {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_left hx

theorem relu_of_gt {x : ℝ} (hx : 0 < x) : relu x = x :=
  max_eq_right hx.le

theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x :=
  max_eq_right hx

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x :=
  le_max_left 0 x

theorem self_le_relu (x : ℝ) : x ≤ relu x :=
  le_max_right 0 x

@[simp]
theorem relu_zero : relu 0 = 0 :=
  max_self 0

@[simp]
theorem relu_idem (x : ℝ) : relu (relu x) = relu x :=
  relu_of_nonneg (relu_nonneg x)

theorem monotone_relu : Monotone relu :=
  fun _ _ h ↦ max_le_max_left 0 h

/-- The rectified linear unit is `1`-Lipschitz: `|relu x - relu y| ≤ |x - y|`. -/
theorem abs_relu_sub_relu_le (x y : ℝ) : |relu x - relu y| ≤ |x - y| := by
  simp only [relu]
  rw [max_comm 0 x, max_comm 0 y]
  exact abs_max_sub_max_le_abs x y 0

/-- Coordinatewise `relu` coincides identically with `TauCeti.Neuromanifold.reluActivation`. -/
theorem activation_relu_eq_reluActivation {ι : Type*} :
    TauCeti.Neuromanifold.activation (ι := ι) relu = TauCeti.Neuromanifold.reluActivation :=
  TauCeti.Neuromanifold.reluActivation_def.symm

/-- Hard-thresholded scalar activation returning `0` when `x ≤ ε` and `σ x` when `x > ε`. -/
noncomputable def hardThresholdActivation (σ : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  if x ≤ ε then 0 else σ x

theorem hardThresholdActivation_of_le (σ : ℝ → ℝ) {ε x : ℝ} (hx : x ≤ ε) :
    hardThresholdActivation σ ε x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

theorem hardThresholdActivation_of_gt (σ : ℝ → ℝ) {ε x : ℝ} (hx : ε < x) :
    hardThresholdActivation σ ε x = σ x :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim

/-- When `σ` has no zeros strictly above `ε`, `hardThresholdActivation σ ε x = 0 ↔ x ≤ ε`. -/
theorem hardThresholdActivation_eq_zero_iff {σ : ℝ → ℝ} {ε x : ℝ}
    (hσ : ∀ z, ε < z → σ z ≠ 0) :
    hardThresholdActivation σ ε x = 0 ↔ x ≤ ε := by
  by_cases hx : x ≤ ε
  · simp only [hardThresholdActivation_of_le σ hx, hx]
  · have hgt : ε < x := lt_of_not_ge hx
    simp only [hardThresholdActivation_of_gt σ hgt, hσ x hgt, hx]

/-- Hard-thresholding the logistic sigmoid maps `ℝ` into `[0, 1)`. -/
theorem hardThresholdActivation_sigmoid_mem_Ico (ε x : ℝ) :
    hardThresholdActivation Real.sigmoid ε x ∈ Set.Ico (0 : ℝ) 1 := by
  by_cases hx : x ≤ ε
  · rw [hardThresholdActivation_of_le _ hx]
    exact ⟨le_rfl, zero_lt_one⟩
  · rw [hardThresholdActivation_of_gt _ (lt_of_not_ge hx)]
    exact ⟨(Real.sigmoid_pos x).le, Real.sigmoid_lt_one x⟩

/-- Hard-thresholded logistic sigmoid vanishes if and only if `x ≤ ε`. -/
theorem hardThresholdActivation_sigmoid_eq_zero_iff (ε x : ℝ) :
    hardThresholdActivation Real.sigmoid ε x = 0 ↔ x ≤ ε :=
  hardThresholdActivation_eq_zero_iff fun z _ ↦ (Real.sigmoid_pos z).ne'

/-- For any monotone activation `σ` nonnegative on `(-∞, ε]`, hard-thresholding at `ε` alters `σ x`
by at most `σ ε` uniformly over all `x : ℝ`. -/
theorem abs_sub_hardThresholdActivation_le {σ : ℝ → ℝ} {ε : ℝ} (hmono : Monotone σ)
    (hnonneg : ∀ z ≤ ε, 0 ≤ σ z) (x : ℝ) :
    |σ x - hardThresholdActivation σ ε x| ≤ σ ε := by
  by_cases hx : x ≤ ε
  · rw [hardThresholdActivation_of_le σ hx, sub_zero, abs_of_nonneg (hnonneg x hx)]
    exact hmono hx
  · rw [hardThresholdActivation_of_gt σ (lt_of_not_ge hx), sub_self, abs_zero]
    exact hnonneg ε le_rfl

/-- The uniform bound `σ ε` for `σ x - hardThresholdActivation σ ε x` is attained at `x = ε`. -/
@[simp]
theorem sub_hardThresholdActivation_self (σ : ℝ → ℝ) (ε : ℝ) :
    σ ε - hardThresholdActivation σ ε ε = σ ε := by
  rw [hardThresholdActivation_of_le σ le_rfl, sub_zero]

/-- Strictly below the threshold `ε`, `hardThresholdActivation σ ε` is locally constant with
derivative `0`. -/
theorem hasDerivAt_hardThresholdActivation_of_lt (σ : ℝ → ℝ) {ε x : ℝ} (hx : x < ε) :
    HasDerivAt (hardThresholdActivation σ ε) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hx] with z hz
  exact hardThresholdActivation_of_le σ hz.le

/-- Strictly above the threshold `ε`, `hardThresholdActivation σ ε` agrees locally with `σ` and
inherits its derivative. -/
theorem hasDerivAt_hardThresholdActivation_of_gt {σ : ℝ → ℝ} {ε x s : ℝ} (hx : ε < x)
    (hσ : HasDerivAt σ s x) :
    HasDerivAt (hardThresholdActivation σ ε) s x := by
  refine hσ.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with z hz
  exact hardThresholdActivation_of_gt σ hz

/-- Whenever `σ` is continuous at `ε` with `σ ε ≠ 0`, `hardThresholdActivation σ ε` has a jump
discontinuity at `ε`. -/
theorem not_continuousAt_hardThresholdActivation {σ : ℝ → ℝ} {ε : ℝ}
    (hcont : ContinuousAt σ ε) (hne : σ ε ≠ 0) :
    ¬ ContinuousAt (hardThresholdActivation σ ε) ε := by
  intro hc
  have hright1 : Tendsto (hardThresholdActivation σ ε) (𝓝[>] ε) (𝓝 0) := by
    have h : Tendsto (hardThresholdActivation σ ε) (𝓝[>] ε)
        (𝓝 (hardThresholdActivation σ ε ε)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hardThresholdActivation_of_le σ le_rfl] at h
  have hright2 : Tendsto (hardThresholdActivation σ ε) (𝓝[>] ε) (𝓝 (σ ε)) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z (hz : ε < z)
          exact (hardThresholdActivation_of_gt σ hz).symm)
  have : (𝓝[>] ε).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hne (tendsto_nhds_unique hright2 hright1)

/-- Thresholded rectified linear unit (`thresholdReLU ε x`), returning `0` if `x ≤ ε` and `x` if
`x > ε`. -/
noncomputable def thresholdReLU (ε x : ℝ) : ℝ :=
  hardThresholdActivation id ε x

theorem thresholdReLU_of_le {ε x : ℝ} (hx : x ≤ ε) : thresholdReLU ε x = 0 :=
  hardThresholdActivation_of_le id hx

theorem thresholdReLU_of_gt {ε x : ℝ} (hx : ε < x) : thresholdReLU ε x = x :=
  hardThresholdActivation_of_gt id hx

/-- At threshold `ε = 0`, `thresholdReLU 0` coincides identically with standard `relu`. -/
@[simp]
theorem thresholdReLU_zero (x : ℝ) : thresholdReLU 0 x = relu x := by
  by_cases hx : x ≤ 0
  · rw [thresholdReLU_of_le hx, relu_of_le hx]
  · have hgt : 0 < x := lt_of_not_ge hx
    rw [thresholdReLU_of_gt hgt, relu_of_gt hgt]

/-- For `ε ≥ 0`, thresholding the identity equals thresholding `relu`. -/
theorem thresholdReLU_eq_hardThresholdActivation_relu {ε : ℝ} (hε : 0 ≤ ε) :
    thresholdReLU ε = hardThresholdActivation relu ε := by
  funext x
  by_cases hx : x ≤ ε
  · rw [thresholdReLU_of_le hx, hardThresholdActivation_of_le relu hx]
  · have hgt : ε < x := lt_of_not_ge hx
    rw [thresholdReLU_of_gt hgt, hardThresholdActivation_of_gt relu hgt,
      relu_of_gt (hε.trans_lt hgt)]

theorem thresholdReLU_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : 0 ≤ thresholdReLU ε x := by
  by_cases hx : x ≤ ε
  · rw [thresholdReLU_of_le hx]
  · rw [thresholdReLU_of_gt (lt_of_not_ge hx)]
    exact hε.trans (lt_of_not_ge hx).le

theorem thresholdReLU_eq_zero_iff {ε x : ℝ} (hε : 0 ≤ ε) :
    thresholdReLU ε x = 0 ↔ x ≤ ε :=
  hardThresholdActivation_eq_zero_iff fun _ hz ↦ (hε.trans_lt hz).ne'

theorem thresholdReLU_le_relu {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    thresholdReLU ε x ≤ relu x := by
  by_cases hx : x ≤ ε
  · rw [thresholdReLU_of_le hx]
    exact relu_nonneg x
  · have hgt : ε < x := lt_of_not_ge hx
    rw [thresholdReLU_of_gt hgt, relu_of_gt (hε.trans_lt hgt)]

/-- Idempotence of `thresholdReLU ε` for `ε ≥ 0`. -/
@[simp]
theorem thresholdReLU_idem {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    thresholdReLU ε (thresholdReLU ε x) = thresholdReLU ε x := by
  by_cases hx : x ≤ ε
  · rw [thresholdReLU_of_le hx, thresholdReLU_of_le hε]
  · have hgt : ε < x := lt_of_not_ge hx
    rw [thresholdReLU_of_gt hgt, thresholdReLU_of_gt hgt]

/-- For `ε ≥ 0`, `thresholdReLU ε` is monotone in its input `x`. -/
theorem monotone_thresholdReLU {ε : ℝ} (hε : 0 ≤ ε) : Monotone (thresholdReLU ε) := by
  intro x y hxy
  by_cases hx : x ≤ ε
  · rw [thresholdReLU_of_le hx]
    exact thresholdReLU_nonneg hε y
  · have hgx : ε < x := lt_of_not_ge hx
    rw [thresholdReLU_of_gt hgx, thresholdReLU_of_gt (hgx.trans_le hxy)]
    exact hxy

/-- Increasing a nonnegative threshold `0 ≤ ε₁ ≤ ε₂` pointwise shrinks `thresholdReLU`. -/
@[gcongr]
theorem thresholdReLU_anti_threshold {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) (x : ℝ) :
    thresholdReLU ε₂ x ≤ thresholdReLU ε₁ x := by
  by_cases hx : x ≤ ε₂
  · rw [thresholdReLU_of_le hx]
    exact thresholdReLU_nonneg hε₁ x
  · have hgt : ε₂ < x := lt_of_not_ge hx
    rw [thresholdReLU_of_gt hgt, thresholdReLU_of_gt (h₁₂.trans_lt hgt)]

/-- Uniform pointwise accuracy bound: `0 ≤ relu x - thresholdReLU ε x ≤ ε` for all `ε ≥ 0`. -/
theorem relu_sub_thresholdReLU_bounds {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    0 ≤ relu x - thresholdReLU ε x ∧ relu x - thresholdReLU ε x ≤ ε := by
  refine ⟨sub_nonneg.mpr (thresholdReLU_le_relu hε x), ?_⟩
  rw [thresholdReLU_eq_hardThresholdActivation_relu hε]
  have h := abs_sub_hardThresholdActivation_le (ε := ε) monotone_relu
    (fun z _ ↦ relu_nonneg z) x
  rw [relu_of_nonneg hε] at h
  exact (le_abs_self _).trans h

/-- Uniform absolute deviation bound `|relu x - thresholdReLU ε x| ≤ ε` for all `ε ≥ 0` and `x`. -/
theorem abs_relu_sub_thresholdReLU_le {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    |relu x - thresholdReLU ε x| ≤ ε := by
  rw [thresholdReLU_eq_hardThresholdActivation_relu hε]
  exact (abs_sub_hardThresholdActivation_le (ε := ε) monotone_relu
    (fun z _ ↦ relu_nonneg z) x).trans_eq (relu_of_nonneg hε)

/-- Sharpness of the uniform bound `ε`: `relu ε - thresholdReLU ε ε = ε` for every `ε ≥ 0`. -/
theorem relu_sub_thresholdReLU_self {ε : ℝ} (hε : 0 ≤ ε) :
    relu ε - thresholdReLU ε ε = ε := by
  rw [relu_of_nonneg hε, thresholdReLU_of_le le_rfl, sub_zero]

/-- Derivative of `thresholdReLU ε` for `x < ε` is `0`, and for `x > ε` is `1`. -/
theorem hasDerivAt_thresholdReLU_of_lt {ε x : ℝ} (hx : x < ε) :
    HasDerivAt (thresholdReLU ε) 0 x :=
  hasDerivAt_hardThresholdActivation_of_lt id hx

theorem hasDerivAt_thresholdReLU_of_gt {ε x : ℝ} (hx : ε < x) :
    HasDerivAt (thresholdReLU ε) 1 x :=
  hasDerivAt_hardThresholdActivation_of_gt hx (hasDerivAt_id x)

/-- For every `ε > 0`, `thresholdReLU ε` is discontinuous at `x = ε`. -/
theorem not_continuousAt_thresholdReLU {ε : ℝ} (hε : 0 < ε) :
    ¬ ContinuousAt (thresholdReLU ε) ε :=
  not_continuousAt_hardThresholdActivation continuousAt_id hε.ne'

end ScalarActivations

section Sparsity

/-- Finite set of coordinates at which a vector `v : ι → ℝ` vanishes. -/
noncomputable def zeroSupport {ι : Type*} [Fintype ι] (v : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ v i = 0

/-- Finite set of active (nonzero) coordinates of a vector `v : ι → ℝ`. -/
noncomputable def activeSupport {ι : Type*} [Fintype ι] (v : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ v i ≠ 0

/-- Number of zero coordinates in `v : ι → ℝ`. -/
noncomputable def zeroCount {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℕ :=
  (zeroSupport v).card

/-- Number of active (nonzero) coordinates in `v : ι → ℝ`. -/
noncomputable def activeCount {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℕ :=
  (activeSupport v).card

/-- Fraction of zero coordinates `(zeroCount v : ℝ) / Fintype.card ι` in `v : ι → ℝ`. -/
noncomputable def sparsityRatio {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  (zeroCount v : ℝ) / Fintype.card ι

@[simp]
theorem mem_zeroSupport_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} {i : ι} :
    i ∈ zeroSupport v ↔ v i = 0 := by
  classical simp only [zeroSupport, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem mem_activeSupport_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} {i : ι} :
    i ∈ activeSupport v ↔ v i ≠ 0 := by
  classical simp only [activeSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact complementary partition `zeroCount v + activeCount v = Fintype.card ι`. -/
theorem zeroCount_add_activeCount {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    zeroCount v + activeCount v = Fintype.card ι := by
  classical
  simp only [zeroCount, activeCount, zeroSupport, activeSupport]
  exact Finset.card_filter_add_card_filter_not (fun i ↦ v i = 0)

theorem zeroCount_le_card {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    zeroCount v ≤ Fintype.card ι :=
  Nat.le.intro (zeroCount_add_activeCount v)

/-- On any nonempty index type, `sparsityRatio v ∈ [0, 1]`. -/
theorem sparsityRatio_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    sparsityRatio v ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
  exact_mod_cast zeroCount_le_card v

theorem zeroCount_mono_of_imp {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : ∀ i, u i = 0 → v i = 0) :
    zeroCount u ≤ zeroCount v := by
  refine Finset.card_le_card fun i hi ↦ ?_
  exact mem_zeroSupport_iff.mpr (h i (mem_zeroSupport_iff.mp hi))

theorem zeroCount_lt_of_imp_of_exists {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : ∀ i, u i = 0 → v i = 0) (hex : ∃ i, u i ≠ 0 ∧ v i = 0) :
    zeroCount u < zeroCount v := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro i hi
    exact mem_zeroSupport_iff.mpr (h i (mem_zeroSupport_iff.mp hi))
  · rcases hex with ⟨i, hui, hvi⟩
    intro heq
    have : i ∈ zeroSupport u := heq ▸ mem_zeroSupport_iff.mpr hvi
    exact hui (mem_zeroSupport_iff.mp this)

theorem activeCount_le_of_zeroCount_le {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : zeroCount u ≤ zeroCount v) :
    activeCount v ≤ activeCount u := by
  have hu := zeroCount_add_activeCount u
  have hv := zeroCount_add_activeCount v
  omega

theorem sparsityRatio_le_of_zeroCount_le {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : zeroCount u ≤ zeroCount v) :
    sparsityRatio u ≤ sparsityRatio v :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem sparsityRatio_lt_of_zeroCount_lt {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : zeroCount u < zeroCount v) :
    sparsityRatio u < sparsityRatio v := by
  have hcard : 0 < Fintype.card ι :=
    lt_of_le_of_lt (Nat.zero_le _) (h.trans_le (zeroCount_le_card v))
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (Nat.cast_pos.mpr hcard)

/-- An unthresholded logistic-sigmoid vector never vanishes and therefore has zero sparsity. -/
@[simp]
theorem zeroCount_sigmoid {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    zeroCount (fun i ↦ Real.sigmoid (z i)) = 0 := by
  simp only [zeroCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have hz : Real.sigmoid (z i) = 0 := mem_zeroSupport_iff (v := fun i ↦ Real.sigmoid (z i)).mp hi
  exact (Real.sigmoid_pos (z i)).ne' hz

@[simp]
theorem sparsityRatio_sigmoid {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    sparsityRatio (fun i ↦ Real.sigmoid (z i)) = 0 := by
  simp only [sparsityRatio, zeroCount_sigmoid, Nat.cast_zero, zero_div]

/-- A weighted sum `w ⬝ᵥ a` restricts exactly to the active support `activeSupport a`, skipping all
zero coordinates. -/
theorem dotProduct_eq_sum_activeSupport {ι : Type*} [Fintype ι] (w a : ι → ℝ) :
    w ⬝ᵥ a = ∑ i ∈ activeSupport a, w i * a i := by
  classical
  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (activeSupport a))]
  intro i _ hi
  have haz : a i = 0 := not_not.mp fun hne ↦ hi (mem_activeSupport_iff.mpr hne)
  rw [haz, mul_zero]

/-- Perturbation bound for a weighted sum when pruning negligible `relu` activations with per-entry
thresholds `ε i ≥ 0`: the error is bounded by `∑ i, |w i| * ε i`. -/
theorem abs_dotProduct_relu_sub_thresholdReLU_le {ι : Type*} [Fintype ι] (w z ε : ι → ℝ)
    (hε : ∀ i, 0 ≤ ε i) :
    |w ⬝ᵥ (fun i ↦ relu (z i)) - w ⬝ᵥ (fun i ↦ thresholdReLU (ε i) (z i))| ≤
      ∑ i : ι, |w i| * ε i := by
  simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_relu_sub_thresholdReLU_le (hε i) (z i)) (abs_nonneg (w i))

/-- Finite set of active weight-activation index pairs `(j, u)` with `W j u ≠ 0` and `a u ≠ 0` in
the matrix-vector product `W *ᵥ a`. -/
noncomputable def activeEdgeSupport {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (a : Fin n → ℝ) :
    Finset (Fin m × Fin n) := by
  classical exact Finset.univ.filter fun p ↦ W p.1 p.2 ≠ 0 ∧ a p.2 ≠ 0

/-- Number of nontrivial scalar multiplications `W j u * a u` (both factors nonzero) needed to
evaluate `W *ᵥ a`. -/
noncomputable def activeEdgeCount {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (a : Fin n → ℝ) : ℕ :=
  (activeEdgeSupport W a).card

/-- Matrix-vector multiplication evaluates coordinate `j` by summing solely over active inputs
`u ∈ activeSupport a` with nonzero edge weight `W j u ≠ 0`. -/
theorem mulVec_eq_sum_active {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (a : Fin n → ℝ)
    (j : Fin m) :
    (W *ᵥ a) j = ∑ u ∈ activeSupport a with W j u ≠ 0, W j u * a u := by
  classical
  rw [mulVec, dotProduct_eq_sum_activeSupport,
    ← Finset.sum_subset (Finset.filter_subset (fun u ↦ W j u ≠ 0) (activeSupport a))]
  intro u hu hnot
  rw [Finset.mem_filter] at hnot
  have hwz : W j u = 0 := not_not.mp fun hne ↦ hnot ⟨hu, hne⟩
  rw [hwz, zero_mul]

/-- The active multiplication count of `W *ᵥ a` is bounded by `activeCount a * m`. -/
theorem activeEdgeCount_le_activeCount_mul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin n → ℝ) :
    activeEdgeCount W a ≤ activeCount a * m := by
  classical
  have hsub : activeEdgeSupport W a ⊆ (Finset.univ : Finset (Fin m)) ×ˢ activeSupport a := by
    intro p hp
    simp only [activeEdgeSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ p.1, mem_activeSupport_iff.mpr hp.2⟩
  calc
    activeEdgeCount W a ≤ ((Finset.univ : Finset (Fin m)) ×ˢ activeSupport a).card :=
      Finset.card_le_card hsub
    _ = m * activeCount a := by rw [Finset.card_product, Finset.card_fin, activeCount]
    _ = activeCount a * m := Nat.mul_comm _ _

/-- Exact complexity savings per pruned input neuron:
`activeEdgeCount W a + zeroCount a * m ≤ n * m`. -/
theorem activeEdgeCount_add_zeroCount_mul_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin n → ℝ) :
    activeEdgeCount W a + zeroCount a * m ≤ n * m := by
  calc
    activeEdgeCount W a + zeroCount a * m
      ≤ activeCount a * m + zeroCount a * m :=
        Nat.add_le_add_right (activeEdgeCount_le_activeCount_mul W a) _
    _ = (zeroCount a + activeCount a) * m := by rw [← Nat.add_mul, Nat.add_comm]
    _ = n * m := by rw [zeroCount_add_activeCount, Fintype.card_fin]

/-- Any single pruned edge weight `W j u = 0` strictly lowers `activeEdgeCount W a < n * m`. -/
theorem activeEdgeCount_lt_of_zero_weight {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin n → ℝ) {j : Fin m} {u : Fin n} (hw : W j u = 0) :
    activeEdgeCount W a < n * m := by
  classical
  have hlt : (activeEdgeSupport W a).card < (Finset.univ : Finset (Fin m × Fin n)).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
    intro heq
    have hmem : (j, u) ∈ activeEdgeSupport W a := heq ▸ Finset.mem_univ (j, u)
    simp only [activeEdgeSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.1 hw
  simpa only [activeEdgeCount, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm m n] using hlt

/-! ### Single threshold-pruned neural layer -/

/-- Single threshold-pruned feedforward layer returning `0` at neuron `j` when the affine
pre-activation `(W *ᵥ a + b) j ≤ ε j` and `σ ((W *ᵥ a + b) j)` when `(W *ᵥ a + b) j > ε j`. -/
noncomputable def thresholdLayer {m n : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (b ε : Fin m → ℝ) (a : Fin n → ℝ) : Fin m → ℝ :=
  fun j ↦ hardThresholdActivation σ (ε j) (TauCeti.Neuromanifold.dense (W, b) a j)

/-- Coordinate formula for `thresholdLayer`. -/
theorem thresholdLayer_coord {m n : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (b ε : Fin m → ℝ) (a : Fin n → ℝ) (j : Fin m) :
    thresholdLayer σ W b ε a j =
      hardThresholdActivation σ (ε j) (TauCeti.Neuromanifold.dense (W, b) a j) := (rfl)

/-- Increasing the neuronwise threshold vector `ε₁ ≤ ε₂` monotonically increases the zero count of
`thresholdLayer σ W b ε a`. -/
theorem zeroCount_thresholdLayer_mono {m n : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {ε₁ ε₂ : Fin m → ℝ} (hε : ∀ j, ε₁ j ≤ ε₂ j) (a : Fin n → ℝ) :
    zeroCount (thresholdLayer σ W b ε₁ a) ≤ zeroCount (thresholdLayer σ W b ε₂ a) := by
  refine zeroCount_mono_of_imp fun j hj ↦ ?_
  by_cases hx : TauCeti.Neuromanifold.dense (W, b) a j ≤ ε₂ j
  · exact hardThresholdActivation_of_le σ hx
  · have hgt₂ : ε₂ j < TauCeti.Neuromanifold.dense (W, b) a j := lt_of_not_ge hx
    have hgt₁ : ε₁ j < TauCeti.Neuromanifold.dense (W, b) a j := (hε j).trans_lt hgt₂
    simpa only [thresholdLayer, hardThresholdActivation_of_gt σ hgt₁,
      hardThresholdActivation_of_gt σ hgt₂] using hj

/-- Increasing thresholds monotonically increases `sparsityRatio` of `thresholdLayer`. -/
theorem sparsityRatio_thresholdLayer_mono {m n : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {ε₁ ε₂ : Fin m → ℝ} (hε : ∀ j, ε₁ j ≤ ε₂ j) (a : Fin n → ℝ) :
    sparsityRatio (thresholdLayer σ W b ε₁ a) ≤ sparsityRatio (thresholdLayer σ W b ε₂ a) :=
  sparsityRatio_le_of_zeroCount_le (zeroCount_thresholdLayer_mono σ W b hε a)

/-- Increasing thresholds monotonically decreases `activeCount` of `thresholdLayer`. -/
theorem activeCount_thresholdLayer_anti {m n : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {ε₁ ε₂ : Fin m → ℝ} (hε : ∀ j, ε₁ j ≤ ε₂ j) (a : Fin n → ℝ) :
    activeCount (thresholdLayer σ W b ε₂ a) ≤ activeCount (thresholdLayer σ W b ε₁ a) :=
  activeCount_le_of_zeroCount_le (zeroCount_thresholdLayer_mono σ W b hε a)

/-- Strict sparsity gain: if `ε₁ ≤ ε₂` and some neuron `j` has `ε₁ j < z_j ≤ ε₂ j` with
`σ z_j ≠ 0`, then `thresholdLayer` with `ε₂` has strictly more zeros than with `ε₁`. -/
theorem zeroCount_thresholdLayer_lt {m n : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {ε₁ ε₂ : Fin m → ℝ} (hε : ∀ j, ε₁ j ≤ ε₂ j) (a : Fin n → ℝ)
    (hex : ∃ j : Fin m,
      ε₁ j < TauCeti.Neuromanifold.dense (W, b) a j ∧
        TauCeti.Neuromanifold.dense (W, b) a j ≤ ε₂ j ∧
        σ (TauCeti.Neuromanifold.dense (W, b) a j) ≠ 0) :
    zeroCount (thresholdLayer σ W b ε₁ a) < zeroCount (thresholdLayer σ W b ε₂ a) := by
  refine zeroCount_lt_of_imp_of_exists (fun j hj ↦ ?_) ?_
  · by_cases hx : TauCeti.Neuromanifold.dense (W, b) a j ≤ ε₂ j
    · exact hardThresholdActivation_of_le σ hx
    · have hgt₂ := lt_of_not_ge hx
      simpa only [thresholdLayer, hardThresholdActivation_of_gt σ ((hε j).trans_lt hgt₂),
        hardThresholdActivation_of_gt σ hgt₂] using hj
  · rcases hex with ⟨j, hgt₁, hle₂, hne⟩
    exact ⟨j, by simpa only [thresholdLayer, hardThresholdActivation_of_gt σ hgt₁] using hne,
      hardThresholdActivation_of_le σ hle₂⟩

/-- Strict sparsity increase of a threshold-pruned ReLU layer over standard ReLU whenever at least
one pre-activation lies in `(0, ε j]`. -/
theorem zeroCount_relu_lt_thresholdReLU_layer {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b ε : Fin m → ℝ) (a : Fin n → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hex : ∃ j : Fin m,
      0 < TauCeti.Neuromanifold.dense (W, b) a j ∧
        TauCeti.Neuromanifold.dense (W, b) a j ≤ ε j) :
    zeroCount (fun j ↦ relu (TauCeti.Neuromanifold.dense (W, b) a j)) <
      zeroCount (fun j ↦ thresholdReLU (ε j) (TauCeti.Neuromanifold.dense (W, b) a j)) := by
  have h0 : (fun j ↦ relu (TauCeti.Neuromanifold.dense (W, b) a j)) =
      thresholdLayer id W b 0 a := by
    funext j
    simp only [thresholdLayer, Pi.zero_apply, ← thresholdReLU_zero, thresholdReLU]
  rw [h0]
  refine zeroCount_thresholdLayer_lt id W b hε a ?_
  rcases hex with ⟨j, hpos, hle⟩
  exact ⟨j, hpos, hle, hpos.ne'⟩

/-- A threshold-pruned logistic-sigmoid layer achieves strictly positive sparsity (strictly greater
than the zero sparsity of the unpruned sigmoid layer) whenever some neuron satisfies `z_j ≤ ε_j`.
-/
theorem zeroCount_thresholdLayer_sigmoid_pos {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b ε : Fin m → ℝ) (a : Fin n → ℝ)
    (hex : ∃ j : Fin m, TauCeti.Neuromanifold.dense (W, b) a j ≤ ε j) :
    0 < zeroCount (thresholdLayer Real.sigmoid W b ε a) := by
  rcases hex with ⟨j, hj⟩
  refine Finset.card_pos.mpr ⟨j, mem_zeroSupport_iff.mpr ?_⟩
  exact hardThresholdActivation_of_le Real.sigmoid hj

end Sparsity

end ThresholdPruning

namespace FeedforwardNet

open ThresholdPruning

section ThresholdNetwork

variable {k : ℕ}

/-- Per-neuron activation thresholds `ε ℓ j` assigned to every post-input neuron `(ℓ, j)` of `A`.
-/
abbrev Thresholds (A : FeedforwardNet ℝ k) : Type :=
  (ℓ : Fin k) → Fin (A.width ℓ.succ) → ℝ

/-- Single threshold-pruned layer transition at `ℓ : Fin k`. -/
noncomputable def stepThresholdLayer (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (ℓ : Fin k) (a : Fin (A.width ℓ.castSucc) → ℝ) :
    Fin (A.width ℓ.succ) → ℝ :=
  thresholdLayer (A.activation ℓ) (θ ℓ).1 (θ ℓ).2 (ε ℓ) a

/-- Layerwise activations of the threshold-pruned network across layers `0, 1, …, k`. -/
noncomputable def evalThresholdLayer (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) :
    (m : Fin (k + 1)) → Fin (A.width m) → ℝ :=
  Fin.induction a₀ (A.stepThresholdLayer θ ε)

/-- Affine pre-activation vector `x^{(ℓ+1)} = W^{(ℓ)} a_red^{(ℓ)} + b^{(ℓ)}` in the
threshold-pruned forward pass. -/
noncomputable def preActivationThreshold (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) :
    Fin (A.width ℓ.succ) → ℝ :=
  TauCeti.Neuromanifold.dense (θ ℓ) (A.evalThresholdLayer θ ε a₀ ℓ.castSucc)

/-- Final output vector `a_red^{(k)}` of the threshold-pruned network. -/
noncomputable def evalThreshold (A : FeedforwardNet ℝ k) (θ : A.Parameters) (ε : A.Thresholds)
    (a₀ : Fin (A.width 0) → ℝ) : Fin (A.width (Fin.last k)) → ℝ :=
  A.evalThresholdLayer θ ε a₀ (Fin.last k)

/-- Suffix evaluation of the threshold-pruned network starting from layer `m`. -/
noncomputable def evalThresholdFrom (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) :
    (m : Fin (k + 1)) → (Fin (A.width m) → ℝ) → Fin (A.width (Fin.last k)) → ℝ :=
  Fin.reverseInduction id fun ℓ cont a ↦ cont (A.stepThresholdLayer θ ε ℓ a)

/-- Total count of nontrivial scalar weight-activation products across all layers during the
threshold-pruned forward pass. -/
noncomputable def activeMulCount (A : FeedforwardNet ℝ k) (θ : A.Parameters) (ε : A.Thresholds)
    (a₀ : Fin (A.width 0) → ℝ) : ℕ :=
  ∑ ℓ : Fin k, activeEdgeCount (θ ℓ).1 (A.evalThresholdLayer θ ε a₀ ℓ.castSucc)

@[simp]
theorem evalThresholdLayer_zero (A : FeedforwardNet ℝ k) (θ : A.Parameters) (ε : A.Thresholds)
    (a₀ : Fin (A.width 0) → ℝ) :
    A.evalThresholdLayer θ ε a₀ 0 = a₀ :=
  Fin.induction_zero ..

/-- Coordinate recursion of the threshold-pruned network:
`a_j^{(ℓ+1)} = 0` if `x_j^{(ℓ+1)} ≤ ε_j^{(ℓ+1)}`, and `σ_{ℓ+1}(x_j^{(ℓ+1)})` otherwise. -/
theorem evalThresholdLayer_succ_coord (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) :
    A.evalThresholdLayer θ ε a₀ ℓ.succ j =
      hardThresholdActivation (A.activation ℓ) (ε ℓ j)
        (A.preActivationThreshold θ ε a₀ ℓ j) := by
  change (A.stepThresholdLayer θ ε ℓ (A.evalThresholdLayer θ ε a₀ ℓ.castSucc)) j = _
  rfl

/-- Expression of `preActivationThreshold` via `TauCeti.Neuromanifold.dense`. -/
theorem preActivationThreshold_eq_dense (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) :
    A.preActivationThreshold θ ε a₀ ℓ =
      TauCeti.Neuromanifold.dense (θ ℓ) (A.evalThresholdLayer θ ε a₀ ℓ.castSucc) := (rfl)

/-- Expression of `evalThreshold` as the final layer of `evalThresholdLayer`. -/
theorem evalThreshold_eq_evalThresholdLayer_last (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) :
    A.evalThreshold θ ε a₀ = A.evalThresholdLayer θ ε a₀ (Fin.last k) := (rfl)

@[simp]
theorem evalThresholdFrom_last (A : FeedforwardNet ℝ k) (θ : A.Parameters) (ε : A.Thresholds)
    (a : Fin (A.width (Fin.last k)) → ℝ) :
    A.evalThresholdFrom θ ε (Fin.last k) a = a := by
  simp only [evalThresholdFrom, Fin.reverseInduction_last, id_eq]

@[simp]
theorem evalThresholdFrom_castSucc (A : FeedforwardNet ℝ k) (θ : A.Parameters) (ε : A.Thresholds)
    (ℓ : Fin k) (a : Fin (A.width ℓ.castSucc) → ℝ) :
    A.evalThresholdFrom θ ε ℓ.castSucc a =
      A.evalThresholdFrom θ ε ℓ.succ (A.stepThresholdLayer θ ε ℓ a) := by
  simp only [evalThresholdFrom, Fin.reverseInduction_castSucc]

/-- Prefix-suffix factorization of threshold-pruned forward propagation. -/
@[simp]
theorem evalThresholdFrom_evalThresholdLayer (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) (m : Fin (k + 1)) :
    A.evalThresholdFrom θ ε m (A.evalThresholdLayer θ ε a₀ m) = A.evalThreshold θ ε a₀ := by
  induction m using Fin.reverseInduction with
  | last => rw [evalThresholdFrom_last, evalThreshold_eq_evalThresholdLayer_last]
  | cast ℓ ih =>
    rw [evalThresholdFrom_castSucc]
    exact ih

/-- At zero thresholds `ε = 0`, threshold-pruning a uniform ReLU network reproduces the unpruned
forward pass identically. -/
@[simp]
theorem evalThresholdLayer_uniform_relu_zero (width : Fin (k + 1) → ℕ)
    (θ : (uniform width relu).Parameters) (a₀ : Fin (width 0) → ℝ) (m : Fin (k + 1)) :
    (uniform width relu).evalThresholdLayer θ 0 a₀ m =
      (uniform width relu).evalLayer θ a₀ m := by
  let A := uniform width relu
  let aA : Fin (A.width 0) → ℝ := a₀
  change A.evalThresholdLayer θ 0 aA m = A.evalLayer θ aA m
  induction m using Fin.induction with
  | zero => rw [A.evalThresholdLayer_zero θ 0 aA, A.evalLayer_zero θ aA]
  | succ ℓ ih =>
    funext j
    rw [A.evalThresholdLayer_succ_coord, A.evalLayer_succ_coord,
      A.preActivationThreshold_eq_dense, A.preActivation_eq_dense, ih]
    change hardThresholdActivation relu 0 _ = relu _
    rw [← thresholdReLU_eq_hardThresholdActivation_relu le_rfl, thresholdReLU_zero]

/-- Exact multilayer complexity reduction inequality: the active multiplications plus the skipped
products from every pruned neuron never exceed the dense weight count `A.weightCount`. -/
theorem activeMulCount_add_pruned_le_weightCount (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) :
    A.activeMulCount θ ε a₀ +
      ∑ ℓ : Fin k, zeroCount (A.evalThresholdLayer θ ε a₀ ℓ.castSucc) * A.width ℓ.succ ≤
      A.weightCount := by
  rw [activeMulCount, weightCount_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ℓ _ ↦
    activeEdgeCount_add_zeroCount_mul_le (θ ℓ).1 (A.evalThresholdLayer θ ε a₀ ℓ.castSucc)

/-- The active scalar multiplications never exceed the total dense weight count `A.weightCount`. -/
theorem activeMulCount_le_weightCount (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) :
    A.activeMulCount θ ε a₀ ≤ A.weightCount :=
  le_trans (Nat.le_add_right _ _) (A.activeMulCount_add_pruned_le_weightCount θ ε a₀)

/-- Strict computational complexity reduction: whenever any layer `ℓ` with positive output width
`0 < A.width ℓ.succ` has at least one pruned input neuron `a_u^{(ℓ)} = 0`, the active
multiplication count is strictly smaller than `A.weightCount`. -/
theorem activeMulCount_lt_weightCount_of_pruned_activation (A : FeedforwardNet ℝ k)
    (θ : A.Parameters) (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) {ℓ : Fin k}
    {u : Fin (A.width ℓ.castSucc)} (hu : A.evalThresholdLayer θ ε a₀ ℓ.castSucc u = 0)
    (hw : 0 < A.width ℓ.succ) :
    A.activeMulCount θ ε a₀ < A.weightCount := by
  have hzc : 0 < zeroCount (A.evalThresholdLayer θ ε a₀ ℓ.castSucc) :=
    Finset.card_pos.mpr ⟨u, mem_zeroSupport_iff.mpr hu⟩
  have hterm : 0 < zeroCount (A.evalThresholdLayer θ ε a₀ ℓ.castSucc) * A.width ℓ.succ :=
    Nat.mul_pos hzc hw
  have hsum : 0 <
      ∑ i : Fin k, zeroCount (A.evalThresholdLayer θ ε a₀ i.castSucc) * A.width i.succ :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum
        (f := fun i : Fin k ↦ zeroCount (A.evalThresholdLayer θ ε a₀ i.castSucc) * A.width i.succ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ))
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hsum)
    (A.activeMulCount_add_pruned_le_weightCount θ ε a₀)

/-- Strict computational complexity reduction from any single zero weight `W_{j,u}^{(ℓ)} = 0`. -/
theorem activeMulCount_lt_weightCount_of_zero_weight (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ) {ℓ : Fin k} {j : Fin (A.width ℓ.succ)}
    {u : Fin (A.width ℓ.castSucc)} (hw : (θ ℓ).1 j u = 0) :
    A.activeMulCount θ ε a₀ < A.weightCount := by
  rw [activeMulCount, weightCount_eq_sum]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨ℓ, Finset.mem_univ ℓ,
    activeEdgeCount_lt_of_zero_weight (θ ℓ).1 _ hw⟩
  exact le_trans (Nat.le_add_right _ _)
    (activeEdgeCount_add_zeroCount_mul_le (θ i).1 (A.evalThresholdLayer θ ε a₀ i.castSucc))

/-- Backward sparsity on strictly pruned neurons: if pre-activation `x_j^{(ℓ+1)} < ε_j^{(ℓ+1)}`,
then the threshold-pruned output is locally constant in every incoming weight `w_{j,u}^{(ℓ)}`, so
its derivative vanishes identically. -/
theorem hasDerivAt_evalThreshold_weight_zero_of_lt (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (a₀ : Fin (A.width 0) → ℝ)
    (L : (Fin (A.width (Fin.last k)) → ℝ) → ℝ) {ℓ : Fin k} {j : Fin (A.width ℓ.succ)}
    (u : Fin (A.width ℓ.castSucc)) (hlt : A.preActivationThreshold θ ε a₀ ℓ j < ε ℓ j) :
    HasDerivAt (fun t ↦ L (A.evalThreshold (A.updateWeight θ ℓ j u t) ε a₀)) 0
      ((θ ℓ).1 j u) := by
  have hprefix : ∀ t (m : Fin (k + 1)), m ≤ ℓ.castSucc →
      A.evalThresholdLayer (A.updateWeight θ ℓ j u t) ε a₀ m =
        A.evalThresholdLayer θ ε a₀ m := by
    intro t m hm
    induction m using Fin.induction with
    | zero => simp only [evalThresholdLayer_zero]
    | succ i ih =>
      have hilt : i < ℓ := Fin.castSucc_lt_castSucc_iff.mp (i.castSucc_lt_succ.trans_le hm)
      have hprev := ih (le_of_lt (i.castSucc_lt_succ.trans_le hm))
      funext r
      rw [evalThresholdLayer_succ_coord, evalThresholdLayer_succ_coord]
      simp only [preActivationThreshold, hprev, A.updateWeight_of_ne_layer θ j u t hilt.ne]
  have hpre : ∀ t, A.preActivationThreshold (A.updateWeight θ ℓ j u t) ε a₀ ℓ j =
      A.preActivationThreshold θ ε a₀ ℓ j +
        (t - (θ ℓ).1 j u) * A.evalThresholdLayer θ ε a₀ ℓ.castSucc u := by
    classical
    intro t
    simp only [preActivationThreshold, TauCeti.Neuromanifold.dense_apply, Pi.add_apply, mulVec,
      dotProduct, hprefix t ℓ.castSucc le_rfl, A.updateWeight_snd]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _
        (fun u' ↦ (θ ℓ).1 j u' * A.evalThresholdLayer θ ε a₀ ℓ.castSucc u')
        (Finset.mem_univ u), A.updateWeight_fst_same]
    have hs :
        ∑ u' ∈ Finset.univ.erase u,
            (A.updateWeight θ ℓ j u t ℓ).1 j u' * A.evalThresholdLayer θ ε a₀ ℓ.castSucc u' =
          ∑ u' ∈ Finset.univ.erase u,
            (θ ℓ).1 j u' * A.evalThresholdLayer θ ε a₀ ℓ.castSucc u' := by
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      rw [A.updateWeight_fst_of_ne θ ℓ j j u u' t
        (fun h ↦ (Finset.ne_of_mem_erase hu') (Prod.mk.inj h).2)]
    rw [hs, sub_mul]
    abel
  have hcont : Continuous fun t : ℝ ↦
      A.preActivationThreshold (A.updateWeight θ ℓ j u t) ε a₀ ℓ j := by
    simp only [hpre]
    exact continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have hev : ∀ᶠ t : ℝ in 𝓝 ((θ ℓ).1 j u),
      A.preActivationThreshold (A.updateWeight θ ℓ j u t) ε a₀ ℓ j < ε ℓ j := by
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa only [A.updateWeight_self θ ℓ j u] using hlt
  refine (hasDerivAt_const ((θ ℓ).1 j u) (L (A.evalThreshold θ ε a₀))).congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  have hsucc : A.evalThresholdLayer (A.updateWeight θ ℓ j u t) ε a₀ ℓ.succ =
      A.evalThresholdLayer θ ε a₀ ℓ.succ := by
    funext j'
    rw [evalThresholdLayer_succ_coord, evalThresholdLayer_succ_coord]
    by_cases hj : j' = j
    · subst hj
      rw [hardThresholdActivation_of_le _ ht.le, hardThresholdActivation_of_le _ hlt.le]
    · congr 1
      simp only [preActivationThreshold, TauCeti.Neuromanifold.dense_apply, Pi.add_apply, mulVec,
        dotProduct, hprefix t ℓ.castSucc le_rfl, A.updateWeight_snd]
      congr 1
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [A.updateWeight_fst_of_ne θ ℓ j j' u u' t (fun h ↦ hj (Prod.mk.inj h).1)]
  have hall : ∀ m : Fin (k + 1), ℓ.succ ≤ m →
      A.evalThresholdLayer (A.updateWeight θ ℓ j u t) ε a₀ m =
        A.evalThresholdLayer θ ε a₀ m := by
    intro m hm
    induction m using Fin.induction with
    | zero => exact (Fin.succ_ne_zero ℓ (le_antisymm hm (Fin.zero_le _))).elim
    | succ i ih =>
      rcases eq_or_lt_of_le (Fin.succ_le_succ_iff.mp hm) with rfl | hgt
      · exact hsucc
      · have hprev := ih (Fin.succ_le_castSucc_iff.mpr hgt)
        funext r
        rw [evalThresholdLayer_succ_coord, evalThresholdLayer_succ_coord]
        simp only [preActivationThreshold, hprev, A.updateWeight_of_ne_layer θ j u t hgt.ne']
  exact congrArg L (hall (Fin.last k) (Fin.le_last _))

/-! ### Uniform multilayer accuracy preservation for threshold-pruned ReLU networks -/

/-- Upper bound `∑ u, |W j u|` summed over rows `j`, bounding the `ℓ_∞ → ℓ_∞` operator norm of `W`
without empty-type edge cases. -/
def matrixAbsSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin m, ∑ u : Fin n, |W j u|

theorem matrixAbsSum_nonneg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixAbsSum W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem row_abs_sum_le_matrixAbsSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    ∑ u : Fin n, |W j u| ≤ matrixAbsSum W :=
  Finset.single_le_sum (f := fun r : Fin m ↦ ∑ u : Fin n, |W r u|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-- Recursive Lipschitz error amplification factor `c_0 = 0`,
`c_{ℓ+1} = matrixAbsSum W^{(ℓ)} * c_ℓ + 1` across layers of a feedforward network. -/
def pruningErrorFactor (A : FeedforwardNet ℝ k) (θ : A.Parameters) : Fin (k + 1) → ℝ :=
  Fin.induction 0 fun ℓ c ↦ matrixAbsSum (θ ℓ).1 * c + 1

theorem pruningErrorFactor_nonneg (A : FeedforwardNet ℝ k) (θ : A.Parameters) (m : Fin (k + 1)) :
    0 ≤ A.pruningErrorFactor θ m := by
  induction m using Fin.induction with
  | zero => exact le_rfl
  | succ ℓ ih =>
    change 0 ≤ matrixAbsSum (θ ℓ).1 * A.pruningErrorFactor θ ℓ.castSucc + 1
    exact add_nonneg (mul_nonneg (matrixAbsSum_nonneg _) ih) zero_le_one

/-- Uniform layerwise approximation bound for a threshold-pruned multilayer ReLU network: if every
neuron threshold satisfies `0 ≤ ε ℓ j ≤ εMax`, then at every layer `m` and neuron `j`,
`|a_red^{(m)}_j - a^{(m)}_j| ≤ A.pruningErrorFactor θ m * εMax`, uniformly over all inputs `a₀`. -/
theorem abs_evalThresholdLayer_uniform_relu_sub_le (width : Fin (k + 1) → ℕ)
    (θ : (uniform width relu).Parameters) (ε : (uniform width relu).Thresholds) {εMax : ℝ}
    (hεMax : 0 ≤ εMax) (hε : ∀ ℓ j, 0 ≤ ε ℓ j ∧ ε ℓ j ≤ εMax) (a₀ : Fin (width 0) → ℝ)
    (m : Fin (k + 1)) (j : Fin (width m)) :
    |(uniform width relu).evalThresholdLayer θ ε a₀ m j -
        (uniform width relu).evalLayer θ a₀ m j| ≤
      (uniform width relu).pruningErrorFactor θ m * εMax := by
  let A := uniform width relu
  let aA : Fin (A.width 0) → ℝ := a₀
  revert j
  change ∀ j : Fin (A.width m),
    |A.evalThresholdLayer θ ε aA m j - A.evalLayer θ aA m j| ≤
      A.pruningErrorFactor θ m * εMax
  induction m using Fin.induction with
  | zero =>
    intro j
    rw [A.evalThresholdLayer_zero θ ε aA, A.evalLayer_zero θ aA, sub_self, abs_zero]
    change (0 : ℝ) ≤ 0 * εMax
    rw [zero_mul]
  | succ ℓ ih =>
    intro j
    set zRed := A.preActivationThreshold θ ε aA ℓ j
    set zOrig := A.preActivation θ aA ℓ j
    -- Step 1: Bound the pre-activation shift `|zRed - zOrig|`.
    have hz :
        |zRed - zOrig| ≤ matrixAbsSum (θ ℓ).1 * (A.pruningErrorFactor θ ℓ.castSucc * εMax) :=
      calc
        |zRed - zOrig|
          = |∑ u : Fin (A.width ℓ.castSucc),
              (θ ℓ).1 j u *
                (A.evalThresholdLayer θ ε aA ℓ.castSucc u - A.evalLayer θ aA ℓ.castSucc u)| := by
            have h1 : zRed =
                ∑ u, (θ ℓ).1 j u * A.evalThresholdLayer θ ε aA ℓ.castSucc u + (θ ℓ).2 j :=
              TauCeti.Neuromanifold.dense_apply_apply _ _ _ j
            have h2 : zOrig = ∑ u, (θ ℓ).1 j u * A.evalLayer θ aA ℓ.castSucc u + (θ ℓ).2 j :=
              A.preActivation_coord θ aA ℓ j
            rw [h1, h2, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun u _ ↦ (mul_sub ..).symm
        _ ≤ ∑ u : Fin (A.width ℓ.castSucc),
              |(θ ℓ).1 j u| * (A.pruningErrorFactor θ ℓ.castSucc * εMax) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (ih u) (abs_nonneg _)
        _ = (∑ u : Fin (A.width ℓ.castSucc), |(θ ℓ).1 j u|) *
              (A.pruningErrorFactor θ ℓ.castSucc * εMax) := (Finset.sum_mul ..).symm
        _ ≤ matrixAbsSum (θ ℓ).1 * (A.pruningErrorFactor θ ℓ.castSucc * εMax) :=
            mul_le_mul_of_nonneg_right (row_abs_sum_le_matrixAbsSum (θ ℓ).1 j)
              (mul_nonneg (A.pruningErrorFactor_nonneg θ ℓ.castSucc) hεMax)
    -- Step 2: Split the activation deviation into local thresholding error and `1`-Lipschitz shift.
    rw [A.evalThresholdLayer_succ_coord, A.evalLayer_succ_coord]
    change |hardThresholdActivation relu (ε ℓ j) zRed - relu zOrig| ≤ _
    rw [← thresholdReLU_eq_hardThresholdActivation_relu (hε ℓ j).1]
    have hsplit : |thresholdReLU (ε ℓ j) zRed - relu zOrig| ≤
        |thresholdReLU (ε ℓ j) zRed - relu zRed| + |relu zRed - relu zOrig| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (thresholdReLU (ε ℓ j) zRed - relu zRed) (relu zRed - relu zOrig)
    have hthr : |thresholdReLU (ε ℓ j) zRed - relu zRed| ≤ εMax := by
      rw [abs_sub_comm]
      exact (abs_relu_sub_thresholdReLU_le (hε ℓ j).1 zRed).trans (hε ℓ j).2
    have hlip : |relu zRed - relu zOrig| ≤
        matrixAbsSum (θ ℓ).1 * (A.pruningErrorFactor θ ℓ.castSucc * εMax) :=
      (abs_relu_sub_relu_le zRed zOrig).trans hz
    change _ ≤ (matrixAbsSum (θ ℓ).1 * A.pruningErrorFactor θ ℓ.castSucc + 1) * εMax
    linarith

/-- Arbitrary uniform accuracy preservation: for every multilayer ReLU network, parameter choice
`θ`, and target accuracy tolerance `δ > 0`, there exists a strictly positive threshold ceiling
`ε₀ > 0` such that every neuronwise threshold profile `0 ≤ ε ℓ j ≤ ε₀` preserves every output
coordinate within `δ` across all inputs `a₀`. -/
theorem exists_pos_threshold_uniform_relu_approx (width : Fin (k + 1) → ℕ)
    (θ : (uniform width relu).Parameters) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : (uniform width relu).Thresholds,
      (∀ ℓ j, 0 ≤ ε ℓ j ∧ ε ℓ j ≤ ε₀) →
      ∀ (a₀ : Fin (width 0) → ℝ) (j : Fin (width (Fin.last k))),
        |(uniform width relu).evalThreshold θ ε a₀ j - (uniform width relu).eval θ a₀ j| ≤ δ := by
  let A := uniform width relu
  set C := A.pruningErrorFactor θ (Fin.last k)
  have hC : 0 ≤ C := A.pruningErrorFactor_nonneg θ (Fin.last k)
  refine ⟨δ / (C + 1), div_pos hδ (by linarith), fun ε hε a₀ j ↦ ?_⟩
  have h1 : A.evalThreshold θ ε a₀ j = A.evalThresholdLayer θ ε a₀ (Fin.last k) j := rfl
  have h2 : A.eval θ a₀ j = A.evalLayer θ a₀ (Fin.last k) j :=
    congrFun (A.eval_eq_evalLayer_last θ a₀) j
  change |A.evalThreshold θ ε a₀ j - A.eval θ a₀ j| ≤ δ
  rw [h1, h2]
  have hbound := abs_evalThresholdLayer_uniform_relu_sub_le width θ ε
    (div_pos hδ (by linarith)).le hε a₀ (Fin.last k) j
  refine hbound.trans ?_
  have hle : C * (δ / (C + 1)) ≤ (C + 1) * (δ / (C + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_pos hδ (by linarith)).le
  rwa [mul_div_cancel₀ _ (by linarith)] at hle

end ThresholdNetwork

end FeedforwardNet

end NeuralNetwork
end PaperLib
