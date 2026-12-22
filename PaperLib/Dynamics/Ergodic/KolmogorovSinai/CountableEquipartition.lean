/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountablePartition

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Martingale.Convergence
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Countable Shannon–McMillan–Breiman Theorem (Chung 1961)

This module develops information functions, conditional information functions, and future
$\sigma$-algebra filtrations for countable measurable partitions, and proves Chung's countable
Shannon–McMillan–Breiman theorem unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `MeasureTheory.countableInfoFun`, `MeasureTheory.countableCondInfoFun`, and
  `MeasureTheory.countableFutureSigma`: the partition information function
  $I_\mu(\xi)(x) = -\log \mu_{\mathbb{R}}(\xi(x))$, the clamped conditional information function
  $I_\mu(\xi \mid \mathcal{G})(x)$, and the $n$-step future filtration
  $\mathcal{F}_n(T, \xi) = \bigvee_{k=0}^{n-1} T^{-(k+1)} \sigma(\xi)$.
- `MeasureTheory.countableInfoFun_inf_ae_eq` and
  `MeasureTheory.MeasurePreserving.countableInfoFun_dynamicalRefinement_ae_eq`: almost-everywhere
  chain rule and telescoping identity for countable dynamical refinements.
- `MeasureTheory.lintegral_sup_countableCondInfoFun_le`: Chung's sharp maximal $L^1$ bound
  $\int \sup_n I_\mu(\xi \mid \mathcal{F}_n(T, \xi))\,d\mu \le H_\mu(\xi) + 1$ via a per-atom
  exponential maximal tail inequality and the layer-cake formula.
- `MeasureTheory.ae_tendsto_countableCondInfoFun_futureSigma`: Lévy upward convergence of
  conditional information functions.
- `MeasureTheory.countable_shannon_mcmillan_breiman`: the ergodic countable Shannon–McMillan–Breiman
  theorem $-\frac{1}{n} \log \mu_{\mathbb{R}}(\xi_T^{(n)}(x)) \to h_\mu(T, \xi)$ almost
  everywhere whenever $H_\mu(\xi) < \infty$.

## Main definitions

- `MeasureTheory.countableInfoFun`, `MeasureTheory.countableCondInfoFun`,
  `MeasureTheory.countableFutureSigma`

## Main results

- `MeasureTheory.lintegral_countableInfoFun`, `MeasureTheory.integrable_countableInfoFun`,
  `MeasureTheory.integral_countableInfoFun_eq`
- `MeasureTheory.countableInfoFun_inf_ae_eq`,
  `MeasureTheory.MeasurePreserving.countableInfoFun_dynamicalRefinement_ae_eq`
- `MeasureTheory.lintegral_sup_countableCondInfoFun_le`,
  `MeasureTheory.ae_tendsto_countableCondInfoFun_futureSigma`
- `MeasureTheory.countable_shannon_mcmillan_breiman`

## References

* K. L. Chung, *A note on the ergodic theorem of information theory*,
  Annals of Mathematical Statistics 32 (1961), no. 2, 612–614.
* Meijie Zhao, Xiao Wen, *Topological and Metric Pressure for Singular Flows*, arXiv:2510.27216
  (2025) (source licensed under CC BY 4.0).

## Tags

ergodic theory, Kolmogorov-Sinai entropy, Shannon-McMillan-Breiman, countable partition,
maximal inequality
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section CountableInfoFunctions

variable {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω}

/-- Information function $I_\mu(\xi)(x) = -\log \mu_{\mathbb{R}}(\xi(x))$ of a countable
partition $\xi$. -/
noncomputable def countableInfoFun (μ : Measure[m₀] Ω) (ξ : CountablePartition Ω) (x : Ω) : ℝ :=
  -Real.log (μ.real (ξ.cell x))

/-- Definitional expansion of `MeasureTheory.countableInfoFun`. -/
lemma countableInfoFun_def (μ : Measure[m₀] Ω) (ξ : CountablePartition Ω) (x : Ω) :
    countableInfoFun μ ξ x = -Real.log (μ.real (ξ.cell x)) := by rfl

/-- On any probability space, `countableInfoFun μ ξ` is everywhere nonnegative. -/
lemma countableInfoFun_nonneg (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (ξ : CountablePartition Ω) (x : Ω) : 0 ≤ countableInfoFun μ ξ x := by
  rw [countableInfoFun_def]
  have hle : μ.real (ξ.cell x) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := ξ.cell x)) with h0 | hpos
  · rw [← h0, Real.log_zero, neg_zero]
  · exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle)

/-- Measurability of `countableInfoFun μ ξ` when `ξ` is measurable. -/
lemma measurable_countableInfoFun (μ : Measure[m₀] Ω)
    {ξ : CountablePartition Ω} (hξ : @CountablePartition.IsMeasurable Ω m₀ ξ) :
    Measurable[m₀] (countableInfoFun μ ξ) := by
  have heq : countableInfoFun μ ξ = (fun n : ℕ ↦ -Real.log (μ.real (ξ.parts n))) ∘ ξ.indexOf :=
    funext fun x ↦ by rw [countableInfoFun_def, CountablePartition.cell_def]; rfl
  rw [heq]
  exact (measurable_of_countable _).comp (@CountablePartition.measurable_indexOf Ω m₀ ξ hξ)

/-- The Lebesgue integral of `countableInfoFun μ ξ` equals `countablePartitionEntropy μ ξ`. -/
theorem lintegral_countableInfoFun (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : @CountablePartition.IsMeasurable Ω m₀ ξ) :
    ∫⁻ x, ENNReal.ofReal (countableInfoFun μ ξ x) ∂μ = countablePartitionEntropy μ ξ := by
  have hξm : ∀ n, MeasurableSet[m₀] (ξ.parts n) :=
    (@CountablePartition.isMeasurable_iff Ω m₀ ξ).mp hξ
  rw [← setLIntegral_univ, ← ξ.iUnion_eq,
    lintegral_iUnion hξm ξ.pairwiseDisjoint, countablePartitionEntropy_def]
  refine tsum_congr fun n ↦ ?_
  have hcongr : ∀ x ∈ ξ.parts n,
      ENNReal.ofReal (countableInfoFun μ ξ x) = ENNReal.ofReal (-Real.log (μ.real (ξ.parts n))) :=
    fun x hx ↦ by rw [countableInfoFun_def, ξ.cell_eq_of_mem hx]
  rw [setLIntegral_congr_fun (hξm n) hcongr, setLIntegral_const]
  by_cases h0 : μ.real (ξ.parts n) = 0
  · have hμ0 : μ (ξ.parts n) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ _)
    simp [h0, hμ0]
  · have hpos : 0 < μ.real (ξ.parts n) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hle : μ.real (ξ.parts n) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hlog_nn : 0 ≤ -Real.log (μ.real (ξ.parts n)) :=
      neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
    rw [← ofReal_measureReal (s := ξ.parts n), ← ENNReal.ofReal_mul hlog_nn, Real.negMulLog]
    congr 1; ring

/-- Integrability of `countableInfoFun μ ξ` when `countablePartitionEntropy μ ξ < ⊤`. -/
theorem integrable_countableInfoFun (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : @CountablePartition.IsMeasurable Ω m₀ ξ)
    (hfin : countablePartitionEntropy μ ξ < ⊤) : Integrable (countableInfoFun μ ξ) μ := by
  refine ⟨(measurable_countableInfoFun μ hξ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (countableInfoFun_nonneg μ ξ)),
    lintegral_countableInfoFun μ hξ]
  exact hfin

/-- Integrating `countableInfoFun μ ξ` recovers `(countablePartitionEntropy μ ξ).toReal`. -/
theorem integral_countableInfoFun_eq (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : @CountablePartition.IsMeasurable Ω m₀ ξ)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    ∫ x, countableInfoFun μ ξ x ∂μ = (countablePartitionEntropy μ ξ).toReal := by
  have hint := integrable_countableInfoFun μ hξ hfin
  have hnn : 0 ≤ᵐ[μ] countableInfoFun μ ξ := Eventually.of_forall (countableInfoFun_nonneg μ ξ)
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_countableInfoFun μ hξ] at hof
  rw [← hof, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Conditional information function $I_\mu(\xi \mid \mathcal{G})(x) =
-\log \max(0, \min(1, \mu[\mathbf{1}_{\xi(x)} \mid \mathcal{G}](x)))$ of a countable partition
$\xi$ given a sub-$\sigma$-algebra $\mathcal{G}$. -/
noncomputable def countableCondInfoFun (𝒢 : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (ξ : CountablePartition Ω) (x : Ω) : ℝ :=
  -Real.log (max 0 (min 1 (μ[(ξ.parts (ξ.indexOf x)).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x)))

/-- Definitional expansion of `MeasureTheory.countableCondInfoFun`. -/
lemma countableCondInfoFun_def (𝒢 : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (ξ : CountablePartition Ω) (x : Ω) :
    countableCondInfoFun 𝒢 μ ξ x =
      -Real.log (max 0 (min 1 (μ[(ξ.parts (ξ.indexOf x)).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x))) :=
  by rfl

/-- `countableCondInfoFun` is everywhere nonnegative. -/
lemma countableCondInfoFun_nonneg (𝒢 : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (ξ : CountablePartition Ω) (x : Ω) : 0 ≤ countableCondInfoFun 𝒢 μ ξ x := by
  rw [countableCondInfoFun_def]
  set c := max 0 (min 1 (μ[(ξ.parts (ξ.indexOf x)).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x))
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rcases eq_or_lt_of_le hc0 with h0 | hpos
  · rw [← h0, Real.log_zero, neg_zero]
  · exact neg_nonneg.mpr (Real.log_nonpos hpos.le hc1)

/-- Measurability of `countableCondInfoFun` when `ξ` is measurable and `𝒢 ≤ m₀`. -/
lemma measurable_countableCondInfoFun (μ : Measure[m₀] Ω)
    {ξ : CountablePartition Ω} (hξ : @CountablePartition.IsMeasurable Ω m₀ ξ) (h𝒢 : 𝒢 ≤ m₀) :
    Measurable[m₀] (countableCondInfoFun 𝒢 μ ξ) := by
  intro s hs
  have hpre : countableCondInfoFun 𝒢 μ ξ ⁻¹' s =
      ⋃ n : ℕ, ξ.parts n ∩
        ((fun x ↦ -Real.log (max 0 (min 1 (μ[(ξ.parts n).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x))))
          ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx; exact ⟨ξ.indexOf x, ξ.mem_parts_indexOf x, hx⟩
    · rintro ⟨n, hxn, hxs⟩
      have hidx : ξ.indexOf x = n := (ξ.indexOf_eq_iff x n).mpr hxn
      simpa [countableCondInfoFun_def, hidx] using hxs
  rw [hpre]
  have hξm : ∀ n, MeasurableSet[m₀] (ξ.parts n) :=
    (@CountablePartition.isMeasurable_iff Ω m₀ ξ).mp hξ
  refine @MeasurableSet.iUnion Ω ℕ m₀ _ _ fun n ↦ @MeasurableSet.inter Ω m₀ _ _ (hξm n) ?_
  have hce : Measurable[m₀] (μ[(ξ.parts n).indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) :=
    (stronglyMeasurable_condExp.mono h𝒢).measurable
  exact ((measurable_const.max (measurable_const.min hce)).log.neg) hs

private lemma condExp_indicator_ae_mem_Icc' (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    ∀ᵐ x ∂μ, 0 ≤ μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x ∧
      μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x ≤ 1 := by
  have h0 : 0 ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] :=
    condExp_nonneg (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have h1 : μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ≤ᵐ[μ] μ[fun _ : Ω ↦ (1 : ℝ) | 𝒢] :=
    condExp_mono ((integrable_const (1 : ℝ)).indicator hA) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun x ↦ by by_cases h : x ∈ A <;> simp [h])
  have hc : μ[fun _ : Ω ↦ (1 : ℝ) | 𝒢] = fun _ ↦ (1 : ℝ) := condExp_const (μ := μ) h𝒢 (1 : ℝ)
  filter_upwards [h0, h1] with x hx0 hx1
  exact ⟨hx0, by rwa [hc] at hx1⟩

private lemma condExp_indicator_ae_pos_of_mem' (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    ∀ᵐ x ∂μ, x ∈ A → 0 < μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x := by
  set S : Set Ω := {x : Ω | μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x ≤ 0}
  have hS_𝒢 : MeasurableSet[𝒢] S := by
    have hce : Measurable[𝒢] (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) :=
      stronglyMeasurable_condExp.measurable
    exact hce measurableSet_Iic
  have hint_eq : ∫ x in S, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
      ∫ x in S, μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x ∂μ :=
    (setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator hA) hS_𝒢).symm
  have hint_nonpos : ∫ x in S, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ ≤ 0 := by
    rw [hint_eq]; exact setIntegral_nonpos (h𝒢 S hS_𝒢) fun _ hx ↦ hx
  have hAS_zero : μ (A ∩ S) = 0 := by
    have hreal : μ.real (A ∩ S) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have h1 : μ.real (A ∩ S) = ∫ x in S, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      linarith
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top μ _)
  have hae : ∀ᵐ x ∂μ, x ∉ A ∩ S := by rw [ae_iff]; simpa using hAS_zero
  filter_upwards [hae] with x hx hxA
  by_contra hle; exact hx ⟨hxA, not_lt.mp hle⟩

end CountableInfoFunctions

section CountableFutureSigma

variable {Ω : Type*}

/-- The $n$-step future $\sigma$-algebra $\mathcal{F}_n(T, \xi) =
\bigvee_{k=0}^{n-1} T^{-(k+1)} \sigma(\xi)$ for a countable partition $\xi$. -/
@[instance_reducible]
def countableFutureSigma (T : Ω → Ω) (ξ : CountablePartition Ω) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ Finset.range n,
    (MeasurableSpace.generateFrom (Set.range ξ.parts)).comap (T^[k + 1])

/-- Definitional expansion of `MeasureTheory.countableFutureSigma`. -/
lemma countableFutureSigma_def (T : Ω → Ω) (ξ : CountablePartition Ω) (n : ℕ) :
    countableFutureSigma T ξ n =
      ⨆ k ∈ Finset.range n,
        (MeasurableSpace.generateFrom (Set.range ξ.parts)).comap (T^[k + 1]) := by rfl

/-- At `n = 0`, `countableFutureSigma` is trivial (`⊥`). -/
@[simp, grind =]
lemma countableFutureSigma_zero (T : Ω → Ω) (ξ : CountablePartition Ω) :
    countableFutureSigma T ξ 0 = ⊥ := by simp [countableFutureSigma_def]

/-- Monotonicity of `countableFutureSigma` in the horizon `n`. -/
lemma countableFutureSigma_mono (T : Ω → Ω) (ξ : CountablePartition Ω) :
    Monotone (countableFutureSigma T ξ) := fun _ _ hmn ↦
  biSup_mono fun _ hk ↦ Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn)

/-- Every `countableFutureSigma T ξ n` is a sub-$\sigma$-algebra of the ambient measurable space. -/
lemma countableFutureSigma_le [MeasurableSpace Ω] {T : Ω → Ω} {ξ : CountablePartition Ω}
    (hξ : ξ.IsMeasurable) (hT : Measurable T) (n : ℕ) :
    countableFutureSigma T ξ n ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun k _ ↦
    (MeasurableSpace.comap_mono (MeasurableSpace.generateFrom_le (by
      rintro _ ⟨i, rfl⟩; exact ξ.isMeasurable_iff.mp hξ i))).trans (hT.iterate (k + 1)).comap_le

private lemma generateFrom_parts_eq_comap_indexOf (η : CountablePartition Ω) :
    MeasurableSpace.generateFrom (Set.range η.parts) =
      MeasurableSpace.comap η.indexOf (inferInstance : MeasurableSpace ℕ) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨{j}, MeasurableSet.of_discrete, η.preimage_indexOf_singleton j⟩
  · rintro _ ⟨U, -, rfl⟩
    have hpre : η.indexOf ⁻¹' U = ⋃ j ∈ U, η.parts j := by
      ext x; simp [← CountablePartition.indexOf_eq_iff]
    rw [hpre]
    exact @MeasurableSet.biUnion Ω ℕ (MeasurableSpace.generateFrom (Set.range η.parts)) _ _
      (Set.to_countable U) fun j _ ↦ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩

private lemma generateFrom_parts_top_eq_bot' :
    MeasurableSpace.generateFrom (Set.range (CountablePartition.top : CountablePartition Ω).parts) =
      ⊥ := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) bot_le
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => rw [CountablePartition.top_parts_zero]; exact @MeasurableSet.univ Ω ⊥
  | succ _ => rw [CountablePartition.top_parts_succ]; exact @MeasurableSet.empty Ω ⊥

private lemma generateFrom_parts_preimage_eq_comap' (η : CountablePartition Ω) (f : Ω → Ω) :
    MeasurableSpace.generateFrom (Set.range (η.preimage f).parts) =
      (MeasurableSpace.generateFrom (Set.range η.parts)).comap f := by
  rw [MeasurableSpace.comap_generateFrom]
  congr 1; ext s; simp [CountablePartition.parts_preimage]

private lemma generateFrom_parts_inf_eq_sup' (ξ η : CountablePartition Ω) :
    MeasurableSpace.generateFrom (Set.range (ξ.inf η).parts) =
      MeasurableSpace.generateFrom (Set.range ξ.parts) ⊔
        MeasurableSpace.generateFrom (Set.range η.parts) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (sup_le ?_ ?_)
  · rintro _ ⟨m, rfl⟩
    have hL : MeasurableSpace.generateFrom (Set.range ξ.parts) ≤
        MeasurableSpace.generateFrom (Set.range ξ.parts) ⊔
          MeasurableSpace.generateFrom (Set.range η.parts) := le_sup_left
    have hR : MeasurableSpace.generateFrom (Set.range η.parts) ≤
        MeasurableSpace.generateFrom (Set.range ξ.parts) ⊔
          MeasurableSpace.generateFrom (Set.range η.parts) := le_sup_right
    rw [CountablePartition.parts_inf]
    exact @MeasurableSet.inter Ω (MeasurableSpace.generateFrom (Set.range ξ.parts) ⊔
        MeasurableSpace.generateFrom (Set.range η.parts)) _ _
      (hL _ (MeasurableSpace.measurableSet_generateFrom ⟨(Nat.unpair m).1, rfl⟩))
      (hR _ (MeasurableSpace.measurableSet_generateFrom ⟨(Nat.unpair m).2, rfl⟩))
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a, rfl⟩
    have hu : ξ.parts a = ⋃ b : ℕ, (ξ.inf η).parts (Nat.pair a b) := by
      ext x
      simp only [CountablePartition.parts_inf, Nat.unpair_pair, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hx ↦ ⟨η.indexOf x, hx, η.mem_parts_indexOf x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [hu]
    exact @MeasurableSet.iUnion Ω ℕ (MeasurableSpace.generateFrom (Set.range (ξ.inf η).parts))
      _ _ fun b ↦ MeasurableSpace.measurableSet_generateFrom ⟨Nat.pair a b, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨b, rfl⟩
    have hu : η.parts b = ⋃ a : ℕ, (ξ.inf η).parts (Nat.pair a b) := by
      ext x
      simp only [CountablePartition.parts_inf, Nat.unpair_pair, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hx ↦ ⟨ξ.indexOf x, ξ.mem_parts_indexOf x, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [hu]
    exact @MeasurableSet.iUnion Ω ℕ (MeasurableSpace.generateFrom (Set.range (ξ.inf η).parts))
      _ _ fun a ↦ MeasurableSpace.measurableSet_generateFrom ⟨Nat.pair a b, rfl⟩

private lemma generateFrom_preimage_dynamicalRefinement_eq (T : Ω → Ω)
    (ξ : CountablePartition Ω) (n : ℕ) :
    MeasurableSpace.generateFrom (Set.range ((ξ.dynamicalRefinement T n).preimage T).parts) =
      countableFutureSigma T ξ n := by
  induction n with
  | zero =>
    rw [CountablePartition.dynamicalRefinement_zero, generateFrom_parts_preimage_eq_comap',
      generateFrom_parts_top_eq_bot', MeasurableSpace.comap_bot, countableFutureSigma_zero]
  | succ n ih =>
    rw [CountablePartition.dynamicalRefinement_succ, generateFrom_parts_preimage_eq_comap',
      generateFrom_parts_inf_eq_sup', MeasurableSpace.comap_sup,
      ← generateFrom_parts_preimage_eq_comap', ih]
    have hshift : (countableFutureSigma T ξ n).comap T =
        ⨆ k ∈ Finset.range n,
          (MeasurableSpace.generateFrom (Set.range ξ.parts)).comap (T^[k + 2]) := by
      rw [countableFutureSigma_def, MeasurableSpace.comap_iSup]
      refine iSup_congr fun k ↦ ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_congr fun _ ↦ ?_
      rw [MeasurableSpace.comap_comp, ← Function.iterate_succ]
    rw [hshift, generateFrom_parts_preimage_eq_comap', countableFutureSigma_def]
    refine le_antisymm (sup_le ?_ (iSup₂_le fun k hk ↦ ?_)) (iSup₂_le fun k hk ↦ ?_)
    · exact le_iSup₂_of_le 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
        (by rw [Function.iterate_one])
    · exact le_iSup₂_of_le (k + 1)
        (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk))) le_rfl
    · cases k with
      | zero => exact le_sup_of_le_left (by rw [Function.iterate_one])
      | succ k =>
        exact le_sup_of_le_right
          (le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)))
            le_rfl)

end CountableFutureSigma

section CountableShannonMcMillan

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma condExp_indicator_generateFrom_countable_ae_eq {μ : Measure Ω}
    [IsProbabilityMeasure μ] {η : CountablePartition Ω} (hη : η.IsMeasurable)
    {A : Set Ω} (hA : MeasurableSet A) :
    μ[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.generateFrom (Set.range η.parts)] =ᵐ[μ]
      fun x ↦ μ.real (A ∩ η.cell x) / μ.real (η.cell x) := by
  have hηm : ∀ j, MeasurableSet (η.parts j) := η.isMeasurable_iff.mp hη
  have h𝒢 : MeasurableSpace.generateFrom (Set.range η.parts) ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le (by rintro _ ⟨j, rfl⟩; exact hηm j)
  let g : Ω → ℝ := fun x ↦ μ.real (A ∩ η.cell x) / μ.real (η.cell x)
  have hg_sm : StronglyMeasurable[MeasurableSpace.generateFrom (Set.range η.parts)] g := by
    have heq : g = (fun j : ℕ ↦ μ.real (A ∩ η.parts j) / μ.real (η.parts j)) ∘ η.indexOf :=
      funext fun x ↦ by dsimp only [g, Function.comp_apply]; rw [CountablePartition.cell_def]
    rw [heq]
    have hidx_m : Measurable[MeasurableSpace.generateFrom (Set.range η.parts)] η.indexOf := by
      rw [generateFrom_parts_eq_comap_indexOf]
      exact Measurable.of_comap_le le_rfl
    exact ((measurable_of_countable _).comp hidx_m).stronglyMeasurable
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound (hg_sm.mono h𝒢).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
    exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right) measureReal_nonneg
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 ((integrable_const (1 : ℝ)).indicator hA)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rw [generateFrom_parts_eq_comap_indexOf] at hs
  obtain ⟨U, -, rfl⟩ := hs
  have hs_eq : η.indexOf ⁻¹' U = ⋃ j : U, η.parts j.val := by
    ext x; simp [← CountablePartition.indexOf_eq_iff]
  have hdisj : Pairwise (Disjoint on fun j : U ↦ η.parts j.val) :=
    fun i j hij ↦ η.pairwiseDisjoint (Subtype.coe_ne_coe.mpr hij)
  have hmeas_u : ∀ j : U, MeasurableSet (η.parts j.val) := fun j ↦ hηm j.val
  rw [hs_eq, integral_iUnion hmeas_u hdisj hg_int.integrableOn,
    integral_iUnion hmeas_u hdisj ((integrable_const (1 : ℝ)).indicator hA).integrableOn]
  refine tsum_congr fun j ↦ ?_
  have hg_on : ∀ x ∈ η.parts j.val, g x = μ.real (A ∩ η.parts j.val) / μ.real (η.parts j.val) :=
    fun x hx ↦ by dsimp only [g]; rw [η.cell_eq_of_mem hx]
  rw [setIntegral_congr_fun (hηm j.val) hg_on, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  by_cases h0 : μ.real (η.parts j.val) = 0
  · have hA0 : μ.real (η.parts j.val ∩ A) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq h0) measureReal_nonneg
    rw [h0, hA0, zero_mul]
  · exact mul_div_cancel₀ _ h0

/-- **Chain rule for countable partition information functions**:
$I_\mu(\xi \vee \eta) = I_\mu(\eta) + I_\mu(\xi \mid \sigma(\eta))$ almost everywhere. -/
theorem countableInfoFun_inf_ae_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ η : CountablePartition Ω} (hξ : ξ.IsMeasurable) (hη : η.IsMeasurable) :
    countableInfoFun μ (ξ.inf η) =ᵐ[μ] fun x ↦
      countableInfoFun μ η x +
        countableCondInfoFun (MeasurableSpace.generateFrom (Set.range η.parts)) μ ξ x := by
  have hce : ∀ᵐ x ∂μ, ∀ i : ℕ,
      μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Set.range η.parts)] x =
        μ.real (ξ.parts i ∩ η.cell x) / μ.real (η.cell x) :=
    ae_all_iff.mpr fun i ↦
      condExp_indicator_generateFrom_countable_ae_eq hη (ξ.isMeasurable_iff.mp hξ i)
  have hnull : ∀ᵐ x ∂μ, ∀ m : ℕ, x ∈ (ξ.inf η).parts m → 0 < μ.real ((ξ.inf η).parts m) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    by_cases h0 : μ.real ((ξ.inf η).parts m) = 0
    · have hμ0 : μ ((ξ.inf η).parts m) = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top μ _)
      have hae : ∀ᵐ x ∂μ, x ∉ (ξ.inf η).parts m := by rw [ae_iff]; simpa using hμ0
      filter_upwards [hae] with x hx hmem using absurd hmem hx
    · exact Eventually.of_forall fun _ _ ↦ lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  filter_upwards [hce, hnull] with x hce_x hnull_x
  rw [countableInfoFun_def, countableInfoFun_def, countableCondInfoFun_def,
    CountablePartition.cell_inf, hce_x (ξ.indexOf x), ← CountablePartition.cell_def]
  have hpos_inter : 0 < μ.real (ξ.cell x ∩ η.cell x) := by
    have hpos := hnull_x ((ξ.inf η).indexOf x) ((ξ.inf η).mem_parts_indexOf x)
    rwa [← CountablePartition.cell_def, CountablePartition.cell_inf] at hpos
  have hle_eta : μ.real (ξ.cell x ∩ η.cell x) ≤ μ.real (η.cell x) :=
    measureReal_mono Set.inter_subset_right
  have hpos_eta : 0 < μ.real (η.cell x) := hpos_inter.trans_le hle_eta
  have hdiv_nn : 0 ≤ μ.real (ξ.cell x ∩ η.cell x) / μ.real (η.cell x) :=
    div_nonneg hpos_inter.le hpos_eta.le
  have hdiv_le : μ.real (ξ.cell x ∩ η.cell x) / μ.real (η.cell x) ≤ 1 :=
    (div_le_one hpos_eta).mpr hle_eta
  rw [min_eq_right hdiv_le, max_eq_right hdiv_nn, Real.log_div hpos_inter.ne' hpos_eta.ne']
  ring

private lemma MeasurePreserving.countableInfoFun_preimage {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {η : CountablePartition Ω} (hη : η.IsMeasurable)
    (x : Ω) : countableInfoFun μ (η.preimage T) x = countableInfoFun μ η (T x) := by
  rw [countableInfoFun_def, countableInfoFun_def, CountablePartition.cell_preimage,
    hT.measureReal_preimage (η.measurableSet_cell hη (T x)).nullMeasurableSet]

/-- **Telescoping identity for countable dynamical information**:
$I_\mu(\xi_T^{(n)})(x) = \sum_{k=0}^{n-1} I_\mu(\xi \mid \mathcal{F}_{n-1-k}(T, \xi))(T^k x)$
almost everywhere. -/
theorem MeasurePreserving.countableInfoFun_dynamicalRefinement_ae_eq {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) (n : ℕ) :
    countableInfoFun μ (ξ.dynamicalRefinement T n) =ᵐ[μ] fun x ↦
      ∑ k ∈ Finset.range n,
        countableCondInfoFun (countableFutureSigma T ξ (n - 1 - k)) μ ξ (T^[k] x) := by
  induction n with
  | zero =>
    filter_upwards with x
    simp [countableInfoFun_def, probReal_univ]
  | succ n ih =>
    have hηn : (ξ.dynamicalRefinement T n).IsMeasurable :=
      ξ.isMeasurable_dynamicalRefinement hξ hT.measurable n
    have hchain := countableInfoFun_inf_ae_eq (μ := μ) hξ
      (CountablePartition.isMeasurable_preimage hηn hT.measurable)
    rw [generateFrom_preimage_dynamicalRefinement_eq] at hchain
    have hcomp := hT.quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [hchain, hcomp] with x hx hxcomp
    rw [CountablePartition.dynamicalRefinement_succ, hx, hT.countableInfoFun_preimage hηn x]
    dsimp only [Function.comp_apply] at hxcomp
    rw [hxcomp, Finset.sum_range_succ']
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega, Function.iterate_succ_apply]

private lemma chung_maximal_tail_part {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ)
    (hℱ_le : ∀ n, ℱ n ≤ ‹MeasurableSpace Ω›) {A : Set Ω} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    μ (A ∩ {x : Ω | ∃ n : ℕ,
      t < -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x)))}) ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  -- Step 1: Form the first-hitting decomposition `D n = disjointed B n` in `ℱ n`.
  let B : ℕ → Set Ω := fun n ↦
    {x : Ω | t < -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x)))}
  have hB_meas (n : ℕ) : MeasurableSet[ℱ n] (B n) := by
    have hce : Measurable[ℱ n] (μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n]) :=
      stronglyMeasurable_condExp.measurable
    exact ((measurable_const.max (measurable_const.min hce)).log.neg) measurableSet_Ioi
  let D : ℕ → Set Ω := disjointed B
  have hD_meas (n : ℕ) : MeasurableSet[ℱ n] (D n) := by
    dsimp only [D]; rw [disjointed_eq_inter_compl]
    exact (hB_meas n).inter (MeasurableSet.biInter (Set.to_countable (Set.Iio n)) fun k hk ↦
      (hℱ_mono (Nat.le_of_lt hk) _ (hB_meas k)).compl)
  -- Step 2: Bound `μ (A ∩ D n) ≤ exp (-t) * μ (D n)` via conditional expectation on `D n`.
  have hD_step (n : ℕ) : μ (A ∩ D n) ≤ ENNReal.ofReal (Real.exp (-t)) * μ (D n) := by
    have hDn_m : MeasurableSet (D n) := hℱ_le n _ (hD_meas n)
    have hle_on : ∀ x ∈ D n, μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x ≤ Real.exp (-t) := by
      intro x hx
      have hxB : x ∈ B n := disjointed_subset B n hx
      set c := μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x
      set cl := max 0 (min 1 c)
      have hlt : t < -Real.log cl := hxB
      have hcl_pos : 0 < cl := by
        by_contra hle
        have h0 : cl = 0 := le_antisymm (not_lt.mp hle) (le_max_left _ _)
        rw [h0, Real.log_zero, neg_zero] at hlt; linarith
      have hcl_lt_one : cl < 1 := by
        by_contra hge
        have h1 : cl = 1 := le_antisymm (max_le zero_le_one (min_le_left _ _)) (not_lt.mp hge)
        rw [h1, Real.log_one, neg_zero] at hlt; linarith
      have hcl_eq : cl = c := by
        have hmin : min 1 c = c := by
          rcases le_or_gt 1 c with h1c | hc1
          · exfalso
            have hcl1 : cl = 1 := by
              dsimp only [cl]; rw [min_eq_left h1c, max_eq_right zero_le_one]
            linarith
          · exact min_eq_right hc1.le
        have h0c : 0 ≤ c := by
          by_contra hcneg
          have h0 : cl = 0 := by dsimp only [cl]; rw [hmin, max_eq_left (le_of_not_ge hcneg)]
          linarith
        dsimp only [cl]; rw [hmin, max_eq_right h0c]
      rw [hcl_eq] at hlt hcl_pos
      exact ((Real.log_lt_iff_lt_exp hcl_pos).mp (by linarith)).le
    have hint_real : μ.real (A ∩ D n) ≤ Real.exp (-t) * μ.real (D n) := by
      have h1 : μ.real (A ∩ D n) = ∫ x in D n, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      rw [h1, ← setIntegral_condExp (hℱ_le n)
        ((integrable_const (1 : ℝ)).indicator hA) (hD_meas n)]
      calc ∫ x in D n, μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x ∂μ
          ≤ ∫ _ in D n, Real.exp (-t) ∂μ :=
            setIntegral_mono_on integrable_condExp.integrableOn (integrable_const _).integrableOn
              hDn_m hle_on
        _ = Real.exp (-t) * μ.real (D n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hof := ENNReal.ofReal_le_ofReal hint_real
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal, ofReal_measureReal] at hof
    exact hof
  -- Step 3: Sum over the pairwise disjoint sets `D n` and use `μ (⋃ n, D n) ≤ 1`.
  have hunion : A ∩ {x : Ω | ∃ n : ℕ,
      t < -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x)))} =
      ⋃ n : ℕ, A ∩ D n := by
    rw [← Set.inter_iUnion, iUnion_disjointed]; ext x; simp [B]
  rw [hunion, measure_iUnion (fun i j hij ↦ (disjoint_disjointed B hij).mono
      Set.inter_subset_right Set.inter_subset_right)
    fun n ↦ hA.inter (hℱ_le n _ (hD_meas n))]
  calc ∑' n : ℕ, μ (A ∩ D n)
      ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-t)) * μ (D n) := tsum_le_tsum hD_step
    _ = ENNReal.ofReal (Real.exp (-t)) * ∑' n : ℕ, μ (D n) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (Real.exp (-t)) * μ (⋃ n : ℕ, D n) := by
        rw [measure_iUnion (disjoint_disjointed B) fun n ↦ hℱ_le n _ (hD_meas n)]
    _ ≤ ENNReal.ofReal (Real.exp (-t)) * 1 := by
        gcongr; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    _ = ENNReal.ofReal (Real.exp (-t)) := mul_one _

private lemma lintegral_part_sup_condInfoFun_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : Measurable T) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) (i : ℕ) :
    ∫⁻ x in ξ.parts i,
        (⨆ n : ℕ, ENNReal.ofReal
          (countableCondInfoFun (countableFutureSigma T ξ n) μ ξ x)) ∂μ ≤
      ENNReal.ofReal (Real.negMulLog (μ.real (ξ.parts i))) + μ (ξ.parts i) := by
  set A := ξ.parts i
  have hA : MeasurableSet A := ξ.isMeasurable_iff.mp hξ i
  let Mi : Ω → ℝ≥0∞ := fun x ↦
    ⨆ n : ℕ, ENNReal.ofReal
      (-Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) |
        countableFutureSigma T ξ n] x))))
  have hMi_meas : Measurable Mi :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      ((measurable_const.max (measurable_const.min
        (stronglyMeasurable_condExp.mono
          (countableFutureSigma_le hξ hT n)).measurable)).log.neg)
  have hM_eq : ∀ x ∈ A,
      (⨆ n : ℕ, ENNReal.ofReal
        (countableCondInfoFun (countableFutureSigma T ξ n) μ ξ x)) = Mi x :=
    fun x hx ↦ by
      have hidx : ξ.indexOf x = i := (ξ.indexOf_eq_iff x i).mpr hx
      simp [Mi, countableCondInfoFun_def, hidx, A]
  rw [setLIntegral_congr_fun hA hM_eq]
  by_cases hA0 : μ A = 0
  · rw [Measure.restrict_eq_zero.mpr hA0, lintegral_zero_measure]; exact zero_le
  -- Step 1: Bound the tail `(μ.restrict A) {Mi > ofReal t} ≤ min (μ A) (exp (-t))`.
  have htail_bound (t : ℝ) (ht : 0 ≤ t) :
      (μ.restrict A) {x : Ω | ENNReal.ofReal t < Mi x} ≤
        min (μ A) (ENNReal.ofReal (Real.exp (-t))) := by
    rw [Measure.restrict_apply' hA, Set.inter_comm]
    refine le_min (measure_mono Set.inter_subset_left) ?_
    have hset : {x : Ω | ENNReal.ofReal t < Mi x} =
        {x : Ω | ∃ n : ℕ, t < -Real.log (max 0 (min 1
          (μ[A.indicator (fun _ ↦ (1 : ℝ)) | countableFutureSigma T ξ n] x)))} := by
      ext x
      simp only [Set.mem_ofPred_eq, Mi, lt_iSup_iff]
      refine exists_congr fun n ↦ ⟨fun h ↦ ?_, fun h ↦
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht h)).mpr h⟩
      by_contra hle
      exact (ENNReal.ofReal_le_ofReal (not_lt.mp hle)).not_gt h
    rw [hset]
    exact chung_maximal_tail_part (countableFutureSigma_mono T ξ)
      (countableFutureSigma_le hξ hT) hA ht
  -- Step 2: Deduce `Mi < ⊤` a.e. on `A` and switch to the layer-cake integral of `(Mi x).toReal`.
  have hMi_top : (μ.restrict A) {x : Ω | Mi x = ⊤} = 0 := by
    have hlim0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-(k : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun k ↦ ?_) zero_le
    have hsub : {x : Ω | Mi x = ⊤} ⊆ {x : Ω | ENNReal.ofReal (k : ℝ) < Mi x} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢; rw [hx]; exact ENNReal.ofReal_lt_top
    exact (measure_mono hsub).trans
      ((htail_bound k (Nat.cast_nonneg k)).trans (min_le_right _ _))
  have hMi_ae : Mi =ᵐ[μ.restrict A] fun x ↦ ENNReal.ofReal (Mi x).toReal := by
    have hfin : ∀ᵐ x ∂μ.restrict A, Mi x ≠ ⊤ := by rw [ae_iff]; simpa using hMi_top
    filter_upwards [hfin] with x hx
    exact (ENNReal.ofReal_toReal hx).symm
  rw [lintegral_congr_ae hMi_ae,
    lintegral_eq_lintegral_meas_lt (μ.restrict A)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (ENNReal.measurable_toReal.comp hMi_meas).aemeasurable]
  -- Step 3: Split `(0, ∞)` at `c = -log (μ.real A)` and integrate the two regimes.
  have hp_pos : 0 < μ.real A := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hp_le : μ.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  set c : ℝ := -Real.log (μ.real A)
  have hc_nn : 0 ≤ c := neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le)
  have hmeas_lt_le (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      (μ.restrict A) {x : Ω | t < (Mi x).toReal} ≤
        min (μ A) (ENNReal.ofReal (Real.exp (-t))) := by
    refine (measure_mono fun x hx ↦ ?_).trans (htail_bound t (le_of_lt ht))
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_cases htop : Mi x = ⊤
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht hx)).mpr hx
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 c ∪ Set.Ioi c :=
    (Set.Ioc_union_Ioi_eq_Ioi hc_nn).symm
  have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) c, (μ.restrict A) {x : Ω | t < (Mi x).toReal} ≤
      ENNReal.ofReal (Real.negMulLog (μ.real A)) := by
    calc ∫⁻ t in Set.Ioc (0 : ℝ) c, (μ.restrict A) {x : Ω | t < (Mi x).toReal}
        ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) c, μ A :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (Eventually.of_forall fun t ht ↦ (hmeas_lt_le t ht.1).trans (min_le_left _ _))
      _ = μ A * volume (Set.Ioc (0 : ℝ) c) := setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.negMulLog (μ.real A)) := by
          rw [Real.volume_Ioc, sub_zero, ← ofReal_measureReal (s := A),
            ← ENNReal.ofReal_mul measureReal_nonneg, Real.negMulLog]
          congr 1; simp [c]
  have hpart2 : ∫⁻ t in Set.Ioi c, (μ.restrict A) {x : Ω | t < (Mi x).toReal} ≤ μ A := by
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi c) volume :=
      integrableOn_exp_neg_Ioi c
    calc ∫⁻ t in Set.Ioi c, (μ.restrict A) {x : Ω | t < (Mi x).toReal}
        ≤ ∫⁻ t in Set.Ioi c, ENNReal.ofReal (Real.exp (-t)) :=
          setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp measurable_neg)).aemeasurable
            (Eventually.of_forall fun t ht ↦
              (hmeas_lt_le t (hc_nn.trans_lt ht)).trans (min_le_right _ _))
      _ = ENNReal.ofReal (∫ t in Set.Ioi c, Real.exp (-t)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_exp
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal (Real.exp (-c)) := by rw [integral_exp_neg_Ioi]
      _ = μ A := by
          simp only [c, neg_neg, Real.exp_log hp_pos]; exact ofReal_measureReal
  rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  exact add_le_add hpart1 hpart2

/-- **Chung's sharp $L^1$ maximal bound for countable partitions**:
$\int \sup_n I_\mu(\xi \mid \mathcal{F}_n(T, \xi))\,d\mu \le H_\mu(\xi) + 1$. -/
theorem lintegral_sup_countableCondInfoFun_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : Measurable T) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) :
    ∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal
        (countableCondInfoFun (countableFutureSigma T ξ n) μ ξ x)) ∂μ ≤
      countablePartitionEntropy μ ξ + 1 := by
  have hξm : ∀ i, MeasurableSet (ξ.parts i) := ξ.isMeasurable_iff.mp hξ
  let M : Ω → ℝ≥0∞ := fun x ↦
    ⨆ n : ℕ, ENNReal.ofReal (countableCondInfoFun (countableFutureSigma T ξ n) μ ξ x)
  calc ∫⁻ x, M x ∂μ
      = ∫⁻ x in ⋃ i : ℕ, ξ.parts i, M x ∂μ := by rw [ξ.iUnion_eq, setLIntegral_univ]
    _ = ∑' i : ℕ, ∫⁻ x in ξ.parts i, M x ∂μ := lintegral_iUnion hξm ξ.pairwiseDisjoint M
    _ ≤ ∑' i : ℕ, (ENNReal.ofReal (Real.negMulLog (μ.real (ξ.parts i))) + μ (ξ.parts i)) :=
        tsum_le_tsum (lintegral_part_sup_condInfoFun_le hT hξ)
    _ = countablePartitionEntropy μ ξ + ∑' i : ℕ, μ (ξ.parts i) := by
        rw [tsum_add, countablePartitionEntropy_def]
    _ = countablePartitionEntropy μ ξ + 1 := by
        rw [← measure_iUnion ξ.pairwiseDisjoint hξm, ξ.iUnion_eq, measure_univ]

/-- **Lévy upward convergence of countable conditional information functions**:
$I_\mu(\xi \mid \mathcal{F}_n(T, \xi)) \to I_\mu(\xi \mid \bigvee_n \mathcal{F}_n(T, \xi))$
almost everywhere. -/
theorem ae_tendsto_countableCondInfoFun_futureSigma {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : Measurable T) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ countableCondInfoFun (countableFutureSigma T ξ n) μ ξ x) atTop
      (𝓝 (countableCondInfoFun (⨆ n : ℕ, countableFutureSigma T ξ n) μ ξ x)) := by
  have hξm : ∀ i, MeasurableSet (ξ.parts i) := ξ.isMeasurable_iff.mp hξ
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨countableFutureSigma T ξ, countableFutureSigma_mono T ξ, countableFutureSigma_le hξ hT⟩
  have hℱ_sup : (⨆ n : ℕ, countableFutureSigma T ξ n) ≤ ‹MeasurableSpace Ω› :=
    iSup_le (countableFutureSigma_le hξ hT)
  have hlevy : ∀ᵐ x ∂μ, ∀ i : ℕ,
      Tendsto (fun n : ℕ ↦ μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) |
          countableFutureSigma T ξ n] x) atTop
        (𝓝 (μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) |
          ⨆ n : ℕ, countableFutureSigma T ξ n] x)) :=
    ae_all_iff.mpr fun i ↦ tendsto_ae_condExp (ℱ := ℱ) (μ := μ) _
  have hpos : ∀ᵐ x ∂μ, ∀ i : ℕ, x ∈ ξ.parts i →
      0 < μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, countableFutureSigma T ξ n] x :=
    ae_all_iff.mpr fun i ↦ condExp_indicator_ae_pos_of_mem' μ hℱ_sup (hξm i)
  have hIcc : ∀ᵐ x ∂μ, ∀ i : ℕ,
      0 ≤ μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, countableFutureSigma T ξ n] x ∧
      μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, countableFutureSigma T ξ n] x ≤ 1 :=
    ae_all_iff.mpr fun i ↦ condExp_indicator_ae_mem_Icc' μ hℱ_sup (hξm i)
  filter_upwards [hlevy, hpos, hIcc] with x hx_levy hx_pos hx_Icc
  set i := ξ.indexOf x
  have hlim_pos : 0 < max 0 (min 1 (μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) |
      ⨆ n : ℕ, countableFutureSigma T ξ n] x)) := by
    rw [min_eq_right (hx_Icc i).2, max_eq_right (hx_Icc i).1]
    exact hx_pos i (ξ.mem_parts_indexOf x)
  have hclamp : Tendsto (fun n : ℕ ↦ max 0 (min 1 (μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) |
      countableFutureSigma T ξ n] x))) atTop
      (𝓝 (max 0 (min 1 (μ[(ξ.parts i).indicator (fun _ ↦ (1 : ℝ)) |
        ⨆ n : ℕ, countableFutureSigma T ξ n] x)))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.min (hx_levy i))
  exact ((Real.continuousAt_log hlim_pos.ne').tendsto.comp hclamp).neg

private lemma tendsto_cesaro_of_tendsto' {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, u k) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  let S : ℝ := ∑ k ∈ Finset.range N, |u k - L|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max (N + 1) (M + 1), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_le : N ≤ n := by omega
  have h1 : (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, u k - L =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (u k - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
  rw [Real.dist_eq, h1, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
  have hsplit : ∑ k ∈ Finset.range n, (u k - L) =
      (∑ k ∈ Finset.range N, (u k - L)) + ∑ k ∈ Finset.Ico N n, (u k - L) :=
    (Finset.sum_range_add_sum_Ico _ hN_le).symm
  have hhead : |∑ k ∈ Finset.range N, (u k - L)| ≤ S := Finset.abs_sum_le_sum_abs _ _
  have htail : |∑ k ∈ Finset.Ico N n, (u k - L)| ≤ ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ k ∈ Finset.Ico N n, (u k - L)|
        ≤ ∑ k ∈ Finset.Ico N n, |u k - L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico N n, (ε / 2) := Finset.sum_le_sum fun k hk ↦
          (hN k (Finset.mem_Ico.mp hk).1).le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hSn : (1 / (n : ℝ)) * S < ε / 2 := by
    have hM_lt : (M : ℝ) < n := Nat.cast_lt.mpr (by omega)
    have h2Sn : 2 * S < n * ε := (div_lt_iff₀ hε).mp (hM.trans hM_lt)
    rw [one_div, inv_mul_lt_iff₀ hn_pos]; linarith
  have htail_le : (1 / (n : ℝ)) * (((n - N : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have hle : ((n - N : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n N)
    rw [one_div, inv_mul_le_iff₀ hn_pos]; nlinarith
  calc (1 / (n : ℝ)) * |∑ k ∈ Finset.range n, (u k - L)|
      ≤ (1 / (n : ℝ)) *
          (|∑ k ∈ Finset.range N, (u k - L)| + |∑ k ∈ Finset.Ico N n, (u k - L)|) := by
        rw [hsplit]; gcongr; exact abs_add_le _ _
    _ ≤ (1 / (n : ℝ)) * (S + ((n - N : ℕ) : ℝ) * (ε / 2)) := by gcongr
    _ = (1 / (n : ℝ)) * S + (1 / (n : ℝ)) * (((n - N : ℕ) : ℝ) * (ε / 2)) := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma integral_countableCondInfoFun_iSup_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {ξ : CountablePartition Ω} (hξm : ξ.IsMeasurable)
    (hξfin : countablePartitionEntropy μ ξ < ⊤) {M : Ω → ℝ≥0∞}
    (hM_int : Integrable (fun x ↦ (M x).toReal) μ)
    (hdom : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ‖countableCondInfoFun (countableFutureSigma T ξ n) μ ξ x‖ ≤ (M x).toReal) :
    ∫ x, countableCondInfoFun (⨆ n : ℕ, countableFutureSigma T ξ n) μ ξ x ∂μ =
      countableDynamicalEntropy T μ ξ := by
  let f : ℕ → Ω → ℝ := fun n ↦ countableCondInfoFun (countableFutureSigma T ξ n) μ ξ
  let fInf : Ω → ℝ := countableCondInfoFun (⨆ n : ℕ, countableFutureSigma T ξ n) μ ξ
  have hf_meas (n : ℕ) : Measurable (f n) :=
    measurable_countableCondInfoFun μ hξm (countableFutureSigma_le hξm hT.measurable n)
  have hf_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 (fInf x)) :=
    ae_tendsto_countableCondInfoFun_futureSigma hT.measurable hξm
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, fInf x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (M x).toReal)
      (fun n ↦ (hf_meas n).aestronglyMeasurable) hM_int hdom hf_ae
  have hces := tendsto_cesaro_of_tendsto' hlim_int
  have hseq : ∀ n : ℕ, (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ∫ x, f k x ∂μ =
      (countablePartitionEntropy μ (ξ.dynamicalRefinement T n)).toReal / (n : ℝ) := fun n ↦ by
    have hfin_n := countablePartitionEntropy_dynamicalRefinement_lt_top hT hξm hξfin n
    rw [← integral_countableInfoFun_eq μ (ξ.isMeasurable_dynamicalRefinement hξm hT.measurable n)
        hfin_n,
      integral_congr_ae (hT.countableInfoFun_dynamicalRefinement_ae_eq hξm n),
      integral_finsetSum (Finset.range n) (f := fun k x ↦ f (n - 1 - k) (T^[k] x)) fun k _ ↦
        (hT.iterate k).integrable_comp_of_integrable
          (hM_int.mono' (hf_meas _).aestronglyMeasurable (hdom _))]
    have hcomp (k : ℕ) : ∫ x, f (n - 1 - k) (T^[k] x) ∂μ = ∫ x, f (n - 1 - k) x ∂μ := by
      have hmpk := hT.iterate k
      have hm : AEStronglyMeasurable (f (n - 1 - k)) (μ.map (T^[k])) :=
        hmpk.map_eq.symm ▸ (hf_meas _).aestronglyMeasurable
      rw [← integral_map hmpk.aemeasurable hm, hmpk.map_eq]
    simp_rw [hcomp]
    rw [one_div, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
    congr 1
    exact (Finset.sum_range_reflect (fun k ↦ ∫ x, f k x ∂μ) n).symm
  exact tendsto_nhds_unique (hces.congr hseq)
    (hT.tendsto_countablePartitionEntropy_dynamicalRefinement_div hξm hξfin)

omit [MeasurableSpace Ω] in
private lemma abs_sum_condInfoFun_sub_le (f : ℕ → Ω → ℝ) (fInf : Ω → ℝ) (T : Ω → Ω)
    (gEnn : ℕ → Ω → ℝ≥0∞)
    (hgEnn : ∀ N x, gEnn N x = ⨆ m : ℕ, ENNReal.ofReal |f (N + m) x - fInf x|)
    {x : Ω} {N n : ℕ} (hnN : N ≤ n) (hfin_x : ∀ N' k : ℕ, gEnn N' (T^[k] x) < ⊤) :
    |∑ k ∈ Finset.range n, (f (n - 1 - k) (T^[k] x) - fInf (T^[k] x))| ≤
      birkhoffSum T (fun y ↦ (gEnn N y).toReal) n x +
        (birkhoffSum T (fun y ↦ (gEnn 0 y).toReal) n x -
          birkhoffSum T (fun y ↦ (gEnn 0 y).toReal) (n - N) x) := by
  let g : ℕ → Ω → ℝ := fun M y ↦ (gEnn M y).toReal
  have hle_sum : |∑ k ∈ Finset.range n, (f (n - 1 - k) (T^[k] x) - fInf (T^[k] x))| ≤
      ∑ k ∈ Finset.range n, |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsplit : ∑ k ∈ Finset.range n, |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)| =
      (∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)|) +
      ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)| :=
    (Finset.sum_range_add_sum_Ico _ (Nat.sub_le n N)).symm
  have hhead_le : ∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)| ≤
      birkhoffSum T (g N) n x := by
    have hle1 : ∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)| ≤
        ∑ k ∈ Finset.range (n - N), g N (T^[k] x) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < n - N := Finset.mem_range.mp hk
      have hidx : n - 1 - k = N + (n - 1 - k - N) := by omega
      rw [hidx, ← ENNReal.toReal_ofReal (abs_nonneg _)]
      exact ENNReal.toReal_mono (hfin_x N k).ne
        (hgEnn N (T^[k] x) ▸ le_iSup
          (fun m ↦ ENNReal.ofReal |f (N + m) (T^[k] x) - fInf (T^[k] x)|) (n - 1 - k - N))
    exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le n N)) fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have htail_le : ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)| ≤
      birkhoffSum T (g 0) n x - birkhoffSum T (g 0) (n - N) x := by
    have hle2 : ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] x) - fInf (T^[k] x)| ≤
        ∑ k ∈ Finset.Ico (n - N) n, g 0 (T^[k] x) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← ENNReal.toReal_ofReal (abs_nonneg _), show n - 1 - k = 0 + (n - 1 - k) by omega]
      exact ENNReal.toReal_mono (hfin_x 0 k).ne
        (hgEnn 0 (T^[k] x) ▸ le_iSup
          (fun m ↦ ENNReal.ofReal |f (0 + m) (T^[k] x) - fInf (T^[k] x)|) (n - 1 - k))
    have hico : ∑ k ∈ Finset.Ico (n - N) n, g 0 (T^[k] x) =
        birkhoffSum T (g 0) n x - birkhoffSum T (g 0) (n - N) x := by
      rw [birkhoffSum, birkhoffSum, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le n N),
        add_sub_cancel_left]
    exact hle2.trans_eq hico
  exact hle_sum.trans (hsplit ▸ add_le_add hhead_le htail_le)

/-- **Countable Shannon–McMillan–Breiman Theorem** (Chung 1961): for an ergodic transformation
$T$ of a probability space $(\Omega, \mu)$ and a measurable countable partition $\xi$ with finite
Shannon entropy $H_\mu(\xi) < \infty$,
$-\frac{1}{n} \log \mu(\xi_T^{(n)}(x)) \to h_\mu(T, \xi)$ for $\mu$-almost every $x \in \Omega$. -/
theorem countable_shannon_mcmillan_breiman {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hErg : Ergodic T μ) (ξ : CountablePartition Ω)
    (hξm : ξ.IsMeasurable) (hξfin : countablePartitionEntropy μ ξ < ⊤) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell T n x)))
      atTop (𝓝 (countableDynamicalEntropy T μ ξ)) := by
  have hT : MeasurePreserving T μ μ := hErg.toMeasurePreserving
  let f : ℕ → Ω → ℝ := fun n ↦ countableCondInfoFun (countableFutureSigma T ξ n) μ ξ
  let fInf : Ω → ℝ := countableCondInfoFun (⨆ n : ℕ, countableFutureSigma T ξ n) μ ξ
  let M : Ω → ℝ≥0∞ := fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (f n x)
  -- Step 1: Dominated integrability of `f`, `fInf`, and `M`, and identification of `∫ fInf`.
  have hf_meas (n : ℕ) : Measurable (f n) :=
    measurable_countableCondInfoFun μ hξm (countableFutureSigma_le hξm hT.measurable n)
  have hfInf_meas : Measurable fInf :=
    measurable_countableCondInfoFun μ hξm (iSup_le (countableFutureSigma_le hξm hT.measurable))
  have hM_meas : Measurable M :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (hf_meas n)
  have hM_lint : ∫⁻ x, M x ∂μ < ⊤ :=
    (lintegral_sup_countableCondInfoFun_le hT.measurable hξm).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hξfin, ENNReal.one_lt_top⟩)
  have hM_lt_top : ∀ᵐ x ∂μ, M x < ⊤ := ae_lt_top hM_meas hM_lint.ne
  have hM_int : Integrable (fun x ↦ (M x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hM_meas.aemeasurable hM_lint.ne
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ (M x).toReal := by
    filter_upwards [hM_lt_top] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (countableCondInfoFun_nonneg _ μ ξ x),
      ← ENNReal.toReal_ofReal (countableCondInfoFun_nonneg _ μ ξ x)]
    exact ENNReal.toReal_mono hx.ne (le_iSup (fun k ↦ ENNReal.ofReal (f k x)) n)
  have hf_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 (fInf x)) :=
    ae_tendsto_countableCondInfoFun_futureSigma hT.measurable hξm
  have hfInf_int : Integrable fInf μ := by
    refine hM_int.mono' hfInf_meas.aestronglyMeasurable ?_
    filter_upwards [hf_ae, hM_lt_top] with x hx htop
    rw [Real.norm_eq_abs, abs_of_nonneg (countableCondInfoFun_nonneg _ μ ξ x)]
    refine le_of_tendsto hx (Eventually.of_forall fun n ↦ ?_)
    dsimp only [f]
    rw [← ENNReal.toReal_ofReal (countableCondInfoFun_nonneg _ μ ξ x)]
    exact ENNReal.toReal_mono htop.ne (le_iSup (fun k ↦ ENNReal.ofReal (f k x)) n)
  have hfInf_integral : ∫ x, fInf x ∂μ = countableDynamicalEntropy T μ ξ :=
    integral_countableCondInfoFun_iSup_eq hT hξm hξfin hM_int hdom
  -- Step 2: Define the tail envelopes `g N` and prove `∫ g N → 0` by dominated convergence.
  let gEnn : ℕ → Ω → ℝ≥0∞ := fun N x ↦ ⨆ m : ℕ, ENNReal.ofReal |f (N + m) x - fInf x|
  let g : ℕ → Ω → ℝ := fun N x ↦ (gEnn N x).toReal
  have hgEnn_meas (N : ℕ) : Measurable (gEnn N) :=
    Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hf_meas (N + m)).sub hfInf_meas))
  have hg_meas (N : ℕ) : Measurable (g N) := ENNReal.measurable_toReal.comp (hgEnn_meas N)
  have hgEnn_le (N : ℕ) (x : Ω) : gEnn N x ≤ M x + ENNReal.ofReal (fInf x) :=
    iSup_le fun m ↦ by
      have h1 : 0 ≤ f (N + m) x := countableCondInfoFun_nonneg _ μ ξ x
      have h2 : 0 ≤ fInf x := countableCondInfoFun_nonneg _ μ ξ x
      calc ENNReal.ofReal |f (N + m) x - fInf x|
          ≤ ENNReal.ofReal (f (N + m) x + fInf x) :=
            ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)
        _ = ENNReal.ofReal (f (N + m) x) + ENNReal.ofReal (fInf x) := ENNReal.ofReal_add h1 h2
        _ ≤ M x + ENNReal.ofReal (fInf x) :=
            add_le_add (le_iSup (fun k ↦ ENNReal.ofReal (f k x)) (N + m)) le_rfl
  have hgEnn_lt_top (N : ℕ) : ∀ᵐ x ∂μ, gEnn N x < ⊤ := by
    filter_upwards [hM_lt_top] with x hx
    exact (hgEnn_le N x).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, ENNReal.ofReal_lt_top⟩)
  have hg_bound (N : ℕ) : ∀ᵐ x ∂μ, ‖g N x‖ ≤ (M x).toReal + fInf x := by
    filter_upwards [hM_lt_top] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsum_top : M x + ENNReal.ofReal (fInf x) ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨hx, ENNReal.ofReal_lt_top⟩).ne
    calc (gEnn N x).toReal
        ≤ (M x + ENNReal.ofReal (fInf x)).toReal := ENNReal.toReal_mono hsum_top (hgEnn_le N x)
      _ = (M x).toReal + fInf x := by
          rw [ENNReal.toReal_add hx.ne ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (countableCondInfoFun_nonneg _ _ _ _)]
  have hg_int (N : ℕ) : Integrable (g N) μ :=
    (hM_int.add hfInf_int).mono' (hg_meas N).aestronglyMeasurable (hg_bound N)
  have hg_zero : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ g N x) atTop (𝓝 0) := by
    filter_upwards [hf_ae, hM_lt_top] with x hx _
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : gEnn n x ≤ ENNReal.ofReal (ε / 2) :=
      iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (by
        simpa [Real.dist_eq] using (hN (n + m) (by omega)).le)
    linarith [ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle]
  have hg_int_zero : Tendsto (fun N : ℕ ↦ ∫ x, g N x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun x ↦ (M x).toReal + fInf x)
        (fun N ↦ (hg_meas N).aestronglyMeasurable) (hM_int.add hfInf_int) hg_bound hg_zero
  -- Step 3: Intersect the telescoping, Birkhoff, and orbit-finiteness a.e. events.
  have htel : ∀ᵐ x ∂μ, ∀ n : ℕ, countableInfoFun μ (ξ.dynamicalRefinement T n) x =
      ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] x) :=
    ae_all_iff.mpr fun n ↦ hT.countableInfoFun_dynamicalRefinement_ae_eq hξm n
  have hbirk_fInf := hErg.ae_tendsto_birkhoffAverage_integral hfInf_int
  have hbirk_g : ∀ᵐ x ∂μ, ∀ N : ℕ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (g N) n x) atTop (𝓝 (∫ y, g N y ∂μ)) :=
    ae_all_iff.mpr fun N ↦ hErg.ae_tendsto_birkhoffAverage_integral (hg_int N)
  have horb_fin : ∀ᵐ x ∂μ, ∀ (N k : ℕ), gEnn N (T^[k] x) < ⊤ :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦
      (hT.iterate k).quasiMeasurePreserving.ae (hgEnn_lt_top N)
  filter_upwards [htel, hbirk_fInf, hbirk_g, horb_fin]
    with x htel_x hbirk_x hbirk_gx hfin_x
  rw [hfInf_integral] at hbirk_x
  have hrew : (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell T n x))) =
      fun n : ℕ ↦ (1 / (n : ℝ)) * countableInfoFun μ (ξ.dynamicalRefinement T n) x := by
    ext n; rw [countableInfoFun_def, CountablePartition.cell_dynamicalRefinement]; ring
  rw [hrew]
  -- Step 4: Bound the difference between the dynamical info rate and `birkhoffAverage ℝ T fInf`.
  suffices hdiff : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * countableInfoFun μ (ξ.dynamicalRefinement T n) x -
        birkhoffAverage ℝ T fInf n x) atTop (𝓝 0) by
    simpa only [zero_add, sub_add_cancel] using hdiff.add hbirk_x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN_int⟩ := eventually_atTop.mp
    (hg_int_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  have hN_lt : ∫ y, g N y ∂μ < ε / 3 := hN_int N le_rfl
  have hlim_gN := hbirk_gx N
  have hlim_g0 := hbirk_gx 0
  have htail_zero : Tendsto (fun n : ℕ ↦
      birkhoffAverage ℝ T (g 0) n x -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) x) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - (N : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h0
      refine h0.congr' ((eventually_ge_atTop (N + 1)).mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Nat.cast_sub (by omega), sub_div, div_self hn_ne]
    simpa only [Function.comp_def, one_mul, sub_self] using
      hlim_g0.sub (hratio.mul (hlim_g0.comp (tendsto_sub_atTop_nat N)))
  have hev1 : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T (g N) n x < 2 * ε / 3 :=
    hlim_gN.eventually (Iio_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n : ℕ in atTop,
      birkhoffAverage ℝ T (g 0) n x -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) x < ε / 3 :=
    htail_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and (hev2.and (eventually_ge_atTop (N + 1))))
  refine ⟨M₀, fun n hn ↦ ?_⟩
  obtain ⟨h1n, h2n, hnN⟩ := hM₀ n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, htel_x n, birkhoffAverage, birkhoffSum, smul_eq_mul, one_div,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have htail_avg : (n : ℝ)⁻¹ * (birkhoffSum T (g 0) n x - birkhoffSum T (g 0) (n - N) x) =
      birkhoffAverage ℝ T (g 0) n x -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) x := by
    have hnN_ne : ((n - N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [birkhoffAverage, smul_eq_mul, mul_sub]
    congr 1; field_simp
  calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (f (n - 1 - k) (T^[k] x) - fInf (T^[k] x))|
      ≤ (n : ℝ)⁻¹ * (birkhoffSum T (g N) n x +
          (birkhoffSum T (g 0) n x - birkhoffSum T (g 0) (n - N) x)) := by
        gcongr
        exact abs_sum_condInfoFun_sub_le f fInf T gEnn (fun _ _ ↦ rfl) (by omega) hfin_x
    _ = birkhoffAverage ℝ T (g N) n x +
        (birkhoffAverage ℝ T (g 0) n x -
          (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) x) := by
        rw [mul_add, ← htail_avg]; rfl
    _ < 2 * ε / 3 + ε / 3 := add_lt_add h1n h2n
    _ = ε := by ring

end CountableShannonMcMillan

end MeasureTheory
