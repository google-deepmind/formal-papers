/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.CramerDistance
public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Operations
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distributional Bellman Operators, Contractions, and Categorical Projection

Operator-theoretic and optimal-transport foundations for infinite-horizon discounted
distributional dynamic programming on finite state and action spaces, built on `PMF`,
`Measure ℝ`, `TauCeti.wassersteinEDist`, `MeasureTheory.cramerDist`,
`MeasureTheory.cramerEDist`, `MeasureTheory.gridProjMeasure`, and
`PaperLib.ProbabilityTheory.MDP.trajMeasure`:

1. **Operators**: `distStateLaw`, `distBellmanOp`, `projDistBellmanOp`, and mixture linearity of
   `MeasureTheory.gridProjMeasure`.
2. **Supremum metrics**: `supWassersteinEDist`, `supCramerEDist`, and `supCramerDist`.
3. **Contractions**: mixture Wasserstein bound (`1 ≤ p ≤ ∞`), Bellemare–Dabney–Munos
   $\gamma$-contraction in `supWassersteinEDist`, and Rowland et al. $\sqrt{\gamma}$-contractions
   in `supCramerEDist` and `supCramerDist`.
4. **Exact return law**: `distReturnLaw`, Markov shift, fixed-point identity, moments, uniqueness.
5. **Projected fixed point**: `projDistReturnLaw`, Pythagorean error bound, and `Fin 2` witnesses.

## Main declarations

- `ProbabilityTheory.distStateLaw`, `ProbabilityTheory.distBellmanOp`,
  `ProbabilityTheory.projDistBellmanOp`, `ProbabilityTheory.gridProjMeasure_finset_sum_smul`.
- `ProbabilityTheory.supWassersteinEDist`, `ProbabilityTheory.supCramerEDist`,
  `ProbabilityTheory.supCramerDist`.
- `ProbabilityTheory.wassersteinEDist_pmf_sum_smul_le`,
  `ProbabilityTheory.supWassersteinEDist_distBellmanOp_le`,
  `ProbabilityTheory.supCramerDist_distBellmanOp_le`,
  `ProbabilityTheory.supCramerDist_projDistBellmanOp_le`.
- `ProbabilityTheory.distReturnLaw`, `ProbabilityTheory.distBellmanOp_distReturnLaw`,
  `ProbabilityTheory.distReturnLaw_unique`.
- `ProbabilityTheory.projDistReturnLaw`, `ProbabilityTheory.projDistBellmanOp_projDistReturnLaw`,
  `ProbabilityTheory.projDistReturnLaw_supCramerDistSq_le`.

## References

* Xian Yu, Minheng Xiao, Lei Ying, *On the Approximation and Convergence of Distributional
  Policy Gradient Algorithms for Risk-Sensitive Reinforcement Learning*, arXiv:2405.14749 (2024)
  (source licensed under CC BY 4.0).
-/

namespace ProbabilityTheory

public section

noncomputable section

open Filter MeasureTheory Set
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. State and State-Action Distributional Bellman Operators -/

section Operators

private lemma prob_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
private lemma pmf_sum_eq_one {ι : Type*} [Fintype ι] (w : PMF ι) : ∑ i : ι, w i = 1 :=
  (tsum_fintype fun i ↦ w i).symm.trans w.tsum_coe

/-- Real-valued weights `(w i).toReal` of a finite `PMF` form a `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_pmf_toReal {ι : Type*} [Fintype ι] (w : PMF ι) :
    MeasureTheory.IsWeightVec (fun i : ι ↦ (w i).toReal) :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one w⟩

/-- Rewrites a `PMF`-weighted finite sum of measures using `ENNReal.ofReal (w i).toReal`. -/
theorem pmf_sum_smul_eq_ofReal {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : PMF ι) (μ : ι → Measure α) :
    ∑ i : ι, w i • μ i = ∑ i : ι, ENNReal.ofReal (w i).toReal • μ i :=
  Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_toReal (w.apply_ne_top i)]

/-- A finite `PMF`-weighted mixture of probability measures on `ℝ` is a probability measure. -/
theorem isProbabilityMeasure_pmf_sum_smul {ι : Type*} [Fintype ι] (w : PMF ι)
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (∑ i : ι, w i • μ i) := by
  rw [pmf_sum_smul_eq_ofReal]
  exact MeasureTheory.isProbabilityMeasure_finset_sum_smul (isWeightVec_pmf_toReal w) μ

private lemma map_finset_sum_smul {ι α β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] (a : ι → ℝ≥0∞) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i : ι, a i • μ i).map f = ∑ i : ι, a i • (μ i).map f := by
  ext E hE; simp [Measure.map_apply hf hE]
private lemma finset_sum_smul_eq_zero {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (a : ι → ℝ≥0∞) {μ : ι → Measure α} {E : Set α} (h : ∀ i, μ i E = 0) :
    (∑ i : ι, a i • μ i) E = 0 := by simp [h]

/-- State return distribution `∑ a : A, π s a • η (s, a)` under policy `π` and family `η`. -/
def distStateLaw {S A : Type*} [Fintype A] (π : S → PMF A) (η : S × A → Measure ℝ)
    (s : S) : Measure ℝ := ∑ a : A, π s a • η (s, a)
/-- Definitional equation for `ProbabilityTheory.distStateLaw`. -/
theorem distStateLaw_def {S A : Type*} [Fintype A] (π : S → PMF A) (η : S × A → Measure ℝ) :
    distStateLaw π η = fun s ↦ ∑ a : A, π s a • η (s, a) := by rfl
/-- Pointwise evaluation of `ProbabilityTheory.distStateLaw`. -/
@[simp, grind =] theorem distStateLaw_apply {S A : Type*} [Fintype A] (π : S → PMF A)
    (η : S × A → Measure ℝ) (s : S) : distStateLaw π η s = ∑ a : A, π s a • η (s, a) := by rfl

/-- `ProbabilityTheory.distStateLaw` preserves probability measures. -/
theorem isProbabilityMeasure_distStateLaw {S A : Type*} [Fintype A] (π : S → PMF A)
    (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] (s : S) :
    IsProbabilityMeasure (distStateLaw π η s) :=
  isProbabilityMeasure_pmf_sum_smul (π s) fun a ↦ η (s, a)

/-- `ProbabilityTheory.distStateLaw` preserves support in `Set.Icc zMin zMax`. -/
theorem distStateLaw_compl_Icc_eq_zero {S A : Type*} [Fintype A] (π : S → PMF A)
    {η : S × A → Measure ℝ} {zMin zMax : ℝ} (hη : ∀ sa, η sa (Icc zMin zMax)ᶜ = 0) (s : S) :
    distStateLaw π η s (Icc zMin zMax)ᶜ = 0 := finset_sum_smul_eq_zero _ fun a ↦ hη (s, a)

section FiniteSA

variable {S A : Type*} [Fintype S] [Fintype A]

/-- State-action distributional Bellman evaluation operator. -/
def distBellmanOp (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (η : S × A → Measure ℝ) (sa : S × A) : Measure ℝ :=
  ∑ s' : S, P sa.1 sa.2 s' •
    ∑ a' : A, π s' a' • (η (s', a')).map (fun z : ℝ ↦ c sa.1 sa.2 + γ * z)
/-- Definitional equation for `ProbabilityTheory.distBellmanOp`. -/
theorem distBellmanOp_def (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (η : S × A → Measure ℝ) : distBellmanOp P c γ π η = fun sa ↦ ∑ s' : S, P sa.1 sa.2 s' •
      ∑ a' : A, π s' a' • (η (s', a')).map (fun z : ℝ ↦ c sa.1 sa.2 + γ * z) := by rfl
/-- Pointwise evaluation of `ProbabilityTheory.distBellmanOp`. -/
@[simp, grind =] theorem distBellmanOp_apply (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) (η : S × A → Measure ℝ) (sa : S × A) :
    distBellmanOp P c γ π η sa = ∑ s' : S, P sa.1 sa.2 s' •
      ∑ a' : A, π s' a' • (η (s', a')).map (fun z : ℝ ↦ c sa.1 sa.2 + γ * z) := by rfl

/-- `ProbabilityTheory.distBellmanOp` preserves families of probability measures. -/
theorem isProbabilityMeasure_distBellmanOp (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] (sa : S × A) :
    IsProbabilityMeasure (distBellmanOp P c γ π η sa) := by
  let f : ℝ → ℝ := fun z ↦ c sa.1 sa.2 + γ * z
  have : ∀ s' a', IsProbabilityMeasure ((η (s', a')).map f) :=
    fun s' a' ↦ prob_map (η (s', a')) (by fun_prop)
  have : ∀ s', IsProbabilityMeasure (∑ a' : A, π s' a' • (η (s', a')).map f) :=
    fun s' ↦ isProbabilityMeasure_pmf_sum_smul (π s') _
  exact isProbabilityMeasure_pmf_sum_smul (P sa.1 sa.2) _

/-- Factorization of `ProbabilityTheory.distBellmanOp` via `ProbabilityTheory.distStateLaw`. -/
@[grind =] theorem distBellmanOp_eq_sum_map_distStateLaw (P : S → A → PMF S) (c : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (η : S × A → Measure ℝ) (sa : S × A) :
    distBellmanOp P c γ π η sa =
      ∑ s' : S, P sa.1 sa.2 s' • (distStateLaw π η s').map (fun z : ℝ ↦ c sa.1 sa.2 + γ * z) := by
  rw [distBellmanOp_apply]
  exact Finset.sum_congr rfl fun s' _ ↦ congrArg (P sa.1 sa.2 s' • ·)
    (map_finset_sum_smul (fun a' ↦ π s' a') (fun a' ↦ η (s', a')) (by fun_prop)).symm

/-- Support invariance of `ProbabilityTheory.distBellmanOp` on `[zMin, zMax]`. -/
theorem distBellmanOp_compl_Icc_eq_zero (P : S → A → PMF S) (c : S → A → ℝ) {γ zMin zMax : ℝ}
    (hγ : 0 ≤ γ) (π : S → PMF A) {η : S × A → Measure ℝ} (sa : S × A)
    (hlo : zMin ≤ c sa.1 sa.2 + γ * zMin) (hhi : c sa.1 sa.2 + γ * zMax ≤ zMax)
    (hη : ∀ sa', η sa' (Icc zMin zMax)ᶜ = 0) :
    distBellmanOp P c γ π η sa (Icc zMin zMax)ᶜ = 0 := by
  refine finset_sum_smul_eq_zero _ fun s' ↦ finset_sum_smul_eq_zero _ fun a' ↦ ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  refine measure_mono_null (t := (Icc zMin zMax)ᶜ) (fun z hz hz_in ↦ hz ⟨?_, ?_⟩) (hη (s', a'))
  · linarith [mul_le_mul_of_nonneg_left hz_in.1 hγ]
  · linarith [mul_le_mul_of_nonneg_left hz_in.2 hγ]

/-- Categorical projected distributional Bellman operator `Π_C (T^π η)(s, a)`. -/
def projDistBellmanOp (zMin zMax : ℝ) (N : ℕ) (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) (η : S × A → Measure ℝ) (sa : S × A) : Measure ℝ :=
  MeasureTheory.gridProjMeasure zMin zMax N (distBellmanOp P c γ π η sa)
/-- Definitional equation for `ProbabilityTheory.projDistBellmanOp`. -/
theorem projDistBellmanOp_def (zMin zMax : ℝ) (N : ℕ) (P : S → A → PMF S) (c : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (η : S × A → Measure ℝ) : projDistBellmanOp zMin zMax N P c γ π η =
      fun sa ↦ MeasureTheory.gridProjMeasure zMin zMax N (distBellmanOp P c γ π η sa) := by rfl
/-- Pointwise evaluation of `ProbabilityTheory.projDistBellmanOp`. -/
@[simp, grind =] theorem projDistBellmanOp_apply (zMin zMax : ℝ) (N : ℕ) (P : S → A → PMF S)
    (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A) (η : S × A → Measure ℝ) (sa : S × A) :
    projDistBellmanOp zMin zMax N P c γ π η sa =
      MeasureTheory.gridProjMeasure zMin zMax N (distBellmanOp P c γ π η sa) := by rfl

/-- `projDistBellmanOp` preserves probability measures (`2 ≤ N`, `zMin < zMax`). -/
theorem isProbabilityMeasure_projDistBellmanOp {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] (sa : S × A) :
    IsProbabilityMeasure (projDistBellmanOp zMin zMax N P c γ π η sa) := by
  have := isProbabilityMeasure_distBellmanOp P c γ π η sa
  exact MeasureTheory.isProbabilityMeasure_gridProjMeasure hN hz _

/-- `projDistBellmanOp` is supported on `Set.range (gridNode zMin zMax N)`. -/
theorem projDistBellmanOp_compl_range_eq_zero (zMin zMax : ℝ) (N : ℕ) (P : S → A → PMF S)
    (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A) (η : S × A → Measure ℝ) (sa : S × A) :
    projDistBellmanOp zMin zMax N P c γ π η sa
      (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ = 0 :=
  MeasureTheory.gridProjMeasure_compl_range_eq_zero zMin zMax N _

/-- `projDistBellmanOp` is supported on `Icc zMin zMax` (`2 ≤ N`, `zMin ≤ zMax`). -/
theorem projDistBellmanOp_compl_Icc_eq_zero {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin ≤ zMax) (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (η : S × A → Measure ℝ) (sa : S × A) :
    projDistBellmanOp zMin zMax N P c γ π η sa (Icc zMin zMax)ᶜ = 0 :=
  MeasureTheory.gridProjMeasure_compl_Icc_eq_zero hN hz _

/-- Linearity of `MeasureTheory.gridProjMeasure` across finite nonnegative mixtures. -/
theorem gridProjMeasure_finset_sum_smul {ι : Type*} [Fintype ι] {zMin zMax : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    MeasureTheory.gridProjMeasure zMin zMax N (∑ i : ι, ENNReal.ofReal (w i) • μ i) =
      ∑ i : ι, ENNReal.ofReal (w i) • MeasureTheory.gridProjMeasure zMin zMax N (μ i) := by
  let wt := MeasureTheory.gridProjWeights zMin zMax N
  have hw_int : ∀ k : Fin N, wt (∑ i : ι, ENNReal.ofReal (w i) • μ i) k =
      ∑ i : ι, w i * wt (μ i) k := fun k ↦ by
    simp only [wt, MeasureTheory.gridProjWeights_apply]
    rw [integral_finsetSum_measure fun i _ ↦ (MeasureTheory.integrable_gridProjPointWeight
      hN hz (μ i) k).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  have hwt_nn : ∀ (i : ι) (k : Fin N), 0 ≤ wt (μ i) k := fun i k ↦ by
    rw [show wt (μ i) k = _ from MeasureTheory.gridProjWeights_apply zMin zMax N (μ i) k]
    exact integral_nonneg fun y ↦ MeasureTheory.gridProjPointWeight_nonneg zMin zMax N y k
  simp only [MeasureTheory.gridProjMeasure_def, MeasureTheory.finiteProbMeasure_def]
  change ∑ k : Fin N, ENNReal.ofReal (wt (∑ i : ι, ENNReal.ofReal (w i) • μ i) k) •
      Measure.dirac (MeasureTheory.gridNode zMin zMax N k) = _
  simp_rw [hw_int]
  have hexp : ∀ k : Fin N, ENNReal.ofReal (∑ i : ι, w i * wt (μ i) k) •
      Measure.dirac (MeasureTheory.gridNode zMin zMax N k) = ∑ i : ι, ENNReal.ofReal (w i) •
        (ENNReal.ofReal (wt (μ i) k) • Measure.dirac (MeasureTheory.gridNode zMin zMax N k)) :=
    fun k ↦ by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw i) (hwt_nn i k)]
      ext E hE; simp [ENNReal.ofReal_mul (hw _), Finset.sum_mul, mul_assoc]
  simp_rw [hexp]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm

/-- Linearity of `MeasureTheory.gridProjMeasure` across finite `PMF`-weighted mixtures. -/
theorem gridProjMeasure_pmf_sum_smul {ι : Type*} [Fintype ι] {zMin zMax : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (w : PMF ι) (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    MeasureTheory.gridProjMeasure zMin zMax N (∑ i : ι, w i • μ i) =
      ∑ i : ι, w i • MeasureTheory.gridProjMeasure zMin zMax N (μ i) := by
  rw [pmf_sum_smul_eq_ofReal, gridProjMeasure_finset_sum_smul hN hz
    (fun _ ↦ ENNReal.toReal_nonneg) μ, ← pmf_sum_smul_eq_ofReal]

/-- Mixture expansion of `ProbabilityTheory.projDistBellmanOp` into projected pushforwards. -/
theorem projDistBellmanOp_eq_sum_gridProjMeasure {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] (sa : S × A) :
    projDistBellmanOp zMin zMax N P c γ π η sa = ∑ s' : S, P sa.1 sa.2 s' • ∑ a' : A, π s' a' •
      MeasureTheory.gridProjMeasure zMin zMax N
        ((η (s', a')).map (fun z : ℝ ↦ c sa.1 sa.2 + γ * z)) := by
  let f : ℝ → ℝ := fun z ↦ c sa.1 sa.2 + γ * z
  have : ∀ s' a', IsProbabilityMeasure ((η (s', a')).map f) :=
    fun s' a' ↦ prob_map (η (s', a')) (by fun_prop)
  have : ∀ s', IsProbabilityMeasure (∑ a' : A, π s' a' • (η (s', a')).map f) :=
    fun s' ↦ isProbabilityMeasure_pmf_sum_smul (π s') _
  rw [projDistBellmanOp_apply, distBellmanOp_apply,
    gridProjMeasure_pmf_sum_smul hN hz (P sa.1 sa.2)]
  exact Finset.sum_congr rfl fun s' _ ↦
    congrArg (P sa.1 sa.2 s' • ·) (gridProjMeasure_pmf_sum_smul hN hz (π s') _)

end FiniteSA

end Operators

/-! ### 2. Supremum Wasserstein and Cramér Metrics -/

section SupremumMetrics

variable {S A : Type*}

/-- Supremum extended `p`-Wasserstein distance over state-action pairs `sa : S × A`. -/
def supWassersteinEDist (p : ℝ≥0∞) (η ν : S × A → Measure ℝ) : ℝ≥0∞ :=
  ⨆ sa : S × A, TauCeti.wassersteinEDist p (η sa) (ν sa)
/-- Definitional equation for `ProbabilityTheory.supWassersteinEDist`. -/
theorem supWassersteinEDist_def (p : ℝ≥0∞) (η ν : S × A → Measure ℝ) :
    supWassersteinEDist p η ν = ⨆ sa : S × A, TauCeti.wassersteinEDist p (η sa) (ν sa) := by rfl
/-- Zero self-distance for `ProbabilityTheory.supWassersteinEDist`. -/
@[simp] theorem supWassersteinEDist_self (p : ℝ≥0∞) (η : S × A → Measure ℝ) :
    supWassersteinEDist p η η = 0 := by
  simp [supWassersteinEDist_def, TauCeti.wassersteinEDist_self]
/-- Symmetry of `ProbabilityTheory.supWassersteinEDist`. -/
theorem supWassersteinEDist_comm (p : ℝ≥0∞) (η ν : S × A → Measure ℝ) :
    supWassersteinEDist p η ν = supWassersteinEDist p ν η := by
  simp_rw [supWassersteinEDist_def, TauCeti.wassersteinEDist_comm measurable_edist]
/-- Pointwise bound by `ProbabilityTheory.supWassersteinEDist`. -/
theorem wassersteinEDist_le_supWassersteinEDist (p : ℝ≥0∞) (η ν : S × A → Measure ℝ)
    (sa : S × A) : TauCeti.wassersteinEDist p (η sa) (ν sa) ≤ supWassersteinEDist p η ν :=
  le_iSup (fun sa' : S × A ↦ TauCeti.wassersteinEDist p (η sa') (ν sa')) sa
/-- Supremum upper-bound characterization for `ProbabilityTheory.supWassersteinEDist`. -/
theorem supWassersteinEDist_le_iff {p r : ℝ≥0∞} {η ν : S × A → Measure ℝ} :
    supWassersteinEDist p η ν ≤ r ↔ ∀ sa, TauCeti.wassersteinEDist p (η sa) (ν sa) ≤ r :=
  iSup_le_iff
/-- Triangle inequality for `ProbabilityTheory.supWassersteinEDist` when `1 ≤ p`. -/
theorem supWassersteinEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) (η ν ρ : S × A → Measure ℝ)
    [∀ sa, IsFiniteMeasure (ν sa)] :
    supWassersteinEDist p η ρ ≤ supWassersteinEDist p η ν + supWassersteinEDist p ν ρ :=
  iSup_le fun sa ↦ (TauCeti.wassersteinEDist_triangle measurable_edist hp (η sa) (ν sa)
    (ρ sa)).trans (add_le_add (wassersteinEDist_le_supWassersteinEDist p η ν sa)
      (wassersteinEDist_le_supWassersteinEDist p ν ρ sa))
/-- Separation of finite-measure families by `ProbabilityTheory.supWassersteinEDist` (`p ≠ 0`). -/
theorem supWassersteinEDist_eq_zero_iff {p : ℝ≥0∞} (hp0 : p ≠ 0) (η ν : S × A → Measure ℝ)
    [∀ sa, IsFiniteMeasure (η sa)] : supWassersteinEDist p η ν = 0 ↔ η = ν := by
  rw [supWassersteinEDist_def, ENNReal.iSup_eq_zero, funext_iff]; refine forall_congr' fun sa ↦ ?_
  by_cases hp : p = ∞
  · subst hp; exact TauCeti.wassersteinEDist_top_eq_zero_iff (η sa) (ν sa)
  · exact TauCeti.wassersteinEDist_eq_zero_iff hp0 hp (η sa) (ν sa)

/-- Supremum extended Cramér ($L^2$-CDF) distance over state-action pairs `sa : S × A`. -/
def supCramerEDist (η ν : S × A → Measure ℝ) : ℝ≥0∞ :=
  ⨆ sa : S × A, MeasureTheory.cramerEDist (η sa) (ν sa)
/-- Definitional equation for `ProbabilityTheory.supCramerEDist`. -/
theorem supCramerEDist_def (η ν : S × A → Measure ℝ) :
    supCramerEDist η ν = ⨆ sa : S × A, MeasureTheory.cramerEDist (η sa) (ν sa) := by rfl
/-- Zero self-distance for `ProbabilityTheory.supCramerEDist`. -/
@[simp] theorem supCramerEDist_self (η : S × A → Measure ℝ) : supCramerEDist η η = 0 := by
  simp [supCramerEDist_def]
/-- Symmetry of `ProbabilityTheory.supCramerEDist`. -/
theorem supCramerEDist_comm (η ν : S × A → Measure ℝ) :
    supCramerEDist η ν = supCramerEDist ν η := by
  simp_rw [supCramerEDist_def, MeasureTheory.cramerEDist_comm]
/-- Pointwise bound by `ProbabilityTheory.supCramerEDist`. -/
theorem cramerEDist_le_supCramerEDist (η ν : S × A → Measure ℝ) (sa : S × A) :
    MeasureTheory.cramerEDist (η sa) (ν sa) ≤ supCramerEDist η ν :=
  le_iSup (fun sa' : S × A ↦ MeasureTheory.cramerEDist (η sa') (ν sa')) sa
/-- Supremum upper-bound characterization for `ProbabilityTheory.supCramerEDist`. -/
theorem supCramerEDist_le_iff {r : ℝ≥0∞} {η ν : S × A → Measure ℝ} :
    supCramerEDist η ν ≤ r ↔ ∀ sa, MeasureTheory.cramerEDist (η sa) (ν sa) ≤ r := iSup_le_iff
/-- Triangle inequality for `ProbabilityTheory.supCramerEDist`. -/
theorem supCramerEDist_triangle (η ν ρ : S × A → Measure ℝ) :
    supCramerEDist η ρ ≤ supCramerEDist η ν + supCramerEDist ν ρ :=
  iSup_le fun sa ↦ (MeasureTheory.cramerEDist_triangle (η sa) (ν sa) (ρ sa)).trans
    (add_le_add (cramerEDist_le_supCramerEDist η ν sa) (cramerEDist_le_supCramerEDist ν ρ sa))
/-- Separation of probability-measure families by `ProbabilityTheory.supCramerEDist`. -/
theorem supCramerEDist_eq_zero_iff (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] :
    supCramerEDist η ν = 0 ↔ η = ν := by
  simp_rw [supCramerEDist_def, ENNReal.iSup_eq_zero, MeasureTheory.cramerEDist_eq_zero_iff,
    funext_iff]

/-- Real-valued supremum Cramér ($L^2$-CDF) distance over `S × A`. -/
def supCramerDist (η ν : S × A → Measure ℝ) : ℝ :=
  sSup (insert 0 (Set.range fun sa : S × A ↦ MeasureTheory.cramerDist (η sa) (ν sa)))
/-- Definitional equation for `ProbabilityTheory.supCramerDist`. -/
theorem supCramerDist_def (η ν : S × A → Measure ℝ) : supCramerDist η ν =
    sSup (insert 0 (Set.range fun sa : S × A ↦ MeasureTheory.cramerDist (η sa) (ν sa))) := by rfl
/-- Zero self-distance for `ProbabilityTheory.supCramerDist`. -/
@[simp] theorem supCramerDist_self (η : S × A → Measure ℝ) : supCramerDist η η = 0 := by
  have hsub : insert (0 : ℝ) (Set.range fun sa : S × A ↦ MeasureTheory.cramerDist (η sa) (η sa)) =
      {0} := by ext x; simp [eq_comm]
  rw [supCramerDist_def, hsub, csSup_singleton]
/-- Symmetry of `ProbabilityTheory.supCramerDist`. -/
theorem supCramerDist_comm (η ν : S × A → Measure ℝ) : supCramerDist η ν = supCramerDist ν η := by
  simp_rw [supCramerDist_def, MeasureTheory.cramerDist_comm]

section FiniteCramer
variable [Finite S] [Finite A]
private lemma finite_insert_range_cramerDist (η ν : S × A → Measure ℝ) :
    (insert (0 : ℝ) (Set.range fun sa ↦ MeasureTheory.cramerDist (η sa) (ν sa))).Finite :=
  (Set.finite_range _).insert 0
/-- Nonnegativity of `ProbabilityTheory.supCramerDist`. -/
theorem supCramerDist_nonneg (η ν : S × A → Measure ℝ) : 0 ≤ supCramerDist η ν := by
  rw [supCramerDist_def]
  exact le_csSup (finite_insert_range_cramerDist η ν).bddAbove (Set.mem_insert 0 _)
/-- Pointwise bound by `ProbabilityTheory.supCramerDist`. -/
theorem cramerDist_le_supCramerDist (η ν : S × A → Measure ℝ) (sa : S × A) :
    MeasureTheory.cramerDist (η sa) (ν sa) ≤ supCramerDist η ν := by
  rw [supCramerDist_def]
  exact le_csSup (finite_insert_range_cramerDist η ν).bddAbove (Set.mem_insert_of_mem 0 ⟨sa, rfl⟩)
/-- Upper-bound characterization of `ProbabilityTheory.supCramerDist` for `0 ≤ r`. -/
theorem supCramerDist_le_iff {η ν : S × A → Measure ℝ} {r : ℝ} (hr : 0 ≤ r) :
    supCramerDist η ν ≤ r ↔ ∀ sa, MeasureTheory.cramerDist (η sa) (ν sa) ≤ r := by
  rw [supCramerDist_def,
    csSup_le_iff (finite_insert_range_cramerDist η ν).bddAbove (Set.insert_nonempty 0 _)]
  refine ⟨fun h sa ↦ h _ (Set.mem_insert_of_mem 0 ⟨sa, rfl⟩), ?_⟩
  rintro h x (rfl | ⟨sa, rfl⟩); · exact hr
  · exact h sa
/-- Identification of `ProbabilityTheory.supCramerDist` with `Finset.sup'` on nonempty `S, A`. -/
theorem supCramerDist_eq_sup' {S' A' : Type*} [Fintype S'] [Fintype A'] [Nonempty S']
    [Nonempty A'] (η ν : S' × A' → Measure ℝ) : supCramerDist η ν = Finset.univ.sup'
      Finset.univ_nonempty (fun sa : S' × A' ↦ MeasureTheory.cramerDist (η sa) (ν sa)) := by
  obtain ⟨s₀⟩ := ‹Nonempty S'›; obtain ⟨a₀⟩ := ‹Nonempty A'›
  let f : S' × A' → ℝ := fun sa ↦ MeasureTheory.cramerDist (η sa) (ν sa)
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty f :=
    (MeasureTheory.cramerDist_nonneg _ _).trans (Finset.le_sup' f (Finset.mem_univ (s₀, a₀)))
  exact le_antisymm ((supCramerDist_le_iff hnn).2 fun sa ↦ Finset.le_sup' f (Finset.mem_univ sa))
    (Finset.sup'_le _ _ fun sa _ ↦ cramerDist_le_supCramerDist η ν sa)
/-- Bridge identifying `supCramerEDist` with `ENNReal.ofReal (supCramerDist η ν)`. -/
theorem supCramerEDist_eq_ofReal_supCramerDist {η ν : S × A → Measure ℝ}
    (hint : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η sa) x - cdf (ν sa) x) ^ 2)) :
    supCramerEDist η ν = ENNReal.ofReal (supCramerDist η ν) := by
  cases nonempty_fintype S; cases nonempty_fintype A
  refine le_antisymm (iSup_le fun sa ↦ ?_) ?_
  · rw [MeasureTheory.cramerEDist_eq_ofReal_cramerDist (hint sa)]
    exact ENNReal.ofReal_le_ofReal (cramerDist_le_supCramerDist η ν sa)
  · rcases isEmpty_or_nonempty (S × A) with hE | ⟨⟨s₀, a₀⟩⟩
    · simp [le_antisymm ((supCramerDist_le_iff le_rfl).2 fun sa ↦ hE.elim sa)
        (supCramerDist_nonneg η ν)]
    · have : Nonempty S := ⟨s₀⟩; have : Nonempty A := ⟨a₀⟩
      obtain ⟨sa, -, hsa⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun sa' : S × A ↦ MeasureTheory.cramerDist (η sa') (ν sa'))
      rw [supCramerDist_eq_sup', hsa, ← MeasureTheory.cramerEDist_eq_ofReal_cramerDist (hint sa)]
      exact cramerEDist_le_supCramerEDist η ν sa
/-- Triangle inequality for `ProbabilityTheory.supCramerDist` under square-integrability. -/
theorem supCramerDist_triangle {η ν ρ : S × A → Measure ℝ}
    (hην : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η sa) x - cdf (ν sa) x) ^ 2))
    (hνρ : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (ν sa) x - cdf (ρ sa) x) ^ 2)) :
    supCramerDist η ρ ≤ supCramerDist η ν + supCramerDist ν ρ :=
  (supCramerDist_le_iff (add_nonneg (supCramerDist_nonneg η ν) (supCramerDist_nonneg ν ρ))).2
    fun sa ↦ (MeasureTheory.cramerDist_triangle (hην sa) (hνρ sa)).trans
      (add_le_add (cramerDist_le_supCramerDist η ν sa) (cramerDist_le_supCramerDist ν ρ sa))
/-- Triangle inequality for `ProbabilityTheory.supCramerDist` on compactly supported families. -/
theorem supCramerDist_triangle_of_compl_Icc_eq_zero {η ν ρ : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    [∀ sa, IsProbabilityMeasure (ρ sa)] {a b : ℝ}
    (hη : ∀ sa, η sa (Icc a b)ᶜ = 0) (hν : ∀ sa, ν sa (Icc a b)ᶜ = 0)
    (hρ : ∀ sa, ρ sa (Icc a b)ᶜ = 0) :
    supCramerDist η ρ ≤ supCramerDist η ν + supCramerDist ν ρ :=
  supCramerDist_triangle
    (fun sa ↦ MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero (hη sa) (hν sa))
    (fun sa ↦ MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero (hν sa) (hρ sa))
/-- Separation of probability-measure families by `ProbabilityTheory.supCramerDist`. -/
theorem supCramerDist_eq_zero_iff {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hint : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η sa) x - cdf (ν sa) x) ^ 2)) :
    supCramerDist η ν = 0 ↔ η = ν := by
  refine ⟨fun h0 ↦ (supCramerEDist_eq_zero_iff η ν).1 ?_, fun h ↦ h ▸ supCramerDist_self η⟩
  rw [supCramerEDist_eq_ofReal_supCramerDist hint, h0, ENNReal.ofReal_zero]
/-- Separation of compactly supported probability-measure families by `supCramerDist`. -/
theorem supCramerDist_eq_zero_iff_of_compl_Icc_eq_zero {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] {a b : ℝ}
    (hη : ∀ sa, η sa (Icc a b)ᶜ = 0) (hν : ∀ sa, ν sa (Icc a b)ᶜ = 0) :
    supCramerDist η ν = 0 ↔ η = ν :=
  supCramerDist_eq_zero_iff
    (fun sa ↦ MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero (hη sa) (hν sa))
end FiniteCramer
end SupremumMetrics

/-! ### 3. Wasserstein and Cramér Contractions -/

section Contractions

/-- **Mixture supremum bound for `TauCeti.wassersteinEDist`** over all `1 ≤ p ≤ ∞`. -/
theorem wassersteinEDist_pmf_sum_smul_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (w : PMF ι) (μ ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    TauCeti.wassersteinEDist p (∑ i : ι, w i • μ i) (∑ i : ι, w i • ν i) ≤
      ⨆ i : ι, TauCeti.wassersteinEDist p (μ i) (ν i) := by
  by_cases hp_top : p = ∞
  · subst hp_top
    exact (TauCeti.wassersteinEDist_top_finset_sum_smul_le Finset.univ (fun i ↦ w i) μ ν
      (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ by simp)).trans
      (iSup₂_le fun i _ ↦ iSup_le fun _ ↦
        le_iSup (fun j : ι ↦ TauCeti.wassersteinEDist ∞ (μ j) (ν j)) i)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let M : ℝ≥0∞ := ⨆ i : ι, TauCeti.wassersteinEDist p (μ i) (ν i)
    refine (ENNReal.rpow_le_rpow_iff hr).1 ((TauCeti.wassersteinEDist_finset_sum_smul_rpow_le
      measurable_edist hp0 hp_top Finset.univ (fun i _ ↦ w.apply_ne_top i) μ ν).trans ?_)
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow (le_iSup (fun j ↦ TauCeti.wassersteinEDist p (μ j) (ν j)) i) hr.le)
      zero_le).trans_eq ?_
    rw [← Finset.sum_mul, pmf_sum_eq_one w, one_mul]

/-- Affine pushforward contraction for `TauCeti.wassersteinEDist` along `z ↦ c₀ + γ * z`. -/
theorem wassersteinEDist_map_affine_le {p : ℝ≥0∞} (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c₀ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    TauCeti.wassersteinEDist p (μ.map fun z : ℝ ↦ c₀ + γ * z)
      (ν.map fun z : ℝ ↦ c₀ + γ * z) ≤ ENNReal.ofReal γ * TauCeti.wassersteinEDist p μ ν := by
  let K : ℝ≥0 := ⟨γ, hγ⟩
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal γ := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hLip : LipschitzWith K (fun z : ℝ ↦ c₀ + γ * z) := fun x y ↦ by
    rw [hK, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_of_nonneg hγ, ENNReal.ofReal_mul hγ]
  simpa only [hK] using
    TauCeti.wassersteinEDist_map_le_mul (p := p) measurable_edist (by fun_prop) hLip μ ν

/-- Non-expansiveness of `ProbabilityTheory.distStateLaw` in `TauCeti.wassersteinEDist`. -/
theorem wassersteinEDist_distStateLaw_le {S A : Type*} [Fintype A] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (π : S → PMF A) (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] (s : S) :
    TauCeti.wassersteinEDist p (distStateLaw π η s) (distStateLaw π ν s) ≤
      supWassersteinEDist p η ν :=
  (wassersteinEDist_pmf_sum_smul_le hp (π s) (fun a ↦ η (s, a)) (fun a ↦ ν (s, a))).trans
    (iSup_le fun a ↦ wassersteinEDist_le_supWassersteinEDist p η ν (s, a))

/-- Mixture supremum bound for `MeasureTheory.cramerEDist` over finite `PMF`-weighted mixtures. -/
theorem cramerEDist_pmf_sum_smul_le {ι : Type*} [Fintype ι] (w : PMF ι)
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasureTheory.cramerEDist (∑ i : ι, w i • μ i) (∑ i : ι, w i • ν i) ≤
      ⨆ i : ι, MeasureTheory.cramerEDist (μ i) (ν i) := by
  let M : ℝ≥0∞ := ⨆ i : ι, MeasureTheory.cramerEDist (μ i) (ν i)
  refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 ?_
  rw [pmf_sum_smul_eq_ofReal w μ, pmf_sum_smul_eq_ofReal w ν]
  refine (MeasureTheory.cramerEDist_finset_sum_sq_le (isWeightVec_pmf_toReal w) μ ν).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, pmf_sum_eq_one w, one_mul])
  rw [ENNReal.ofReal_toReal (w.apply_ne_top i)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (le_iSup (fun j ↦ MeasureTheory.cramerEDist (μ j) (ν j)) i)
      (by norm_num)) zero_le

/-- Non-expansiveness of `ProbabilityTheory.distStateLaw` in `MeasureTheory.cramerEDist`. -/
theorem cramerEDist_distStateLaw_le {S A : Type*} [Fintype A] (π : S → PMF A)
    (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] (s : S) :
    MeasureTheory.cramerEDist (distStateLaw π η s) (distStateLaw π ν s) ≤ supCramerEDist η ν :=
  (cramerEDist_pmf_sum_smul_le (π s) (fun a ↦ η (s, a)) (fun a ↦ ν (s, a))).trans
    (iSup_le fun a ↦ cramerEDist_le_supCramerEDist η ν (s, a))

private lemma prob_map_distStateLaw {S A : Type*} [Fintype A] (c : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) (μ : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (μ sa)]
    (sa : S × A) (s' : S) :
    IsProbabilityMeasure ((distStateLaw π μ s').map fun z : ℝ ↦ c sa.1 sa.2 + γ * z) := by
  have := isProbabilityMeasure_distStateLaw π μ s'
  exact prob_map (distStateLaw π μ s') (by fun_prop)

section FiniteContractions

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Bellemare–Dabney–Munos Wasserstein $\gamma$-contraction of `distBellmanOp`.** -/
theorem supWassersteinEDist_distBellmanOp_le {p : ℝ≥0∞} (hp : 1 ≤ p) (P : S → A → PMF S)
    (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (π : S → PMF A) (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] :
    supWassersteinEDist p (distBellmanOp P c γ π η) (distBellmanOp P c γ π ν) ≤
      ENNReal.ofReal γ * supWassersteinEDist p η ν := by
  have := isProbabilityMeasure_distStateLaw π η; have := isProbabilityMeasure_distStateLaw π ν
  have := prob_map_distStateLaw c γ π η; have := prob_map_distStateLaw c γ π ν
  refine iSup_le fun sa ↦ ?_
  rw [distBellmanOp_eq_sum_map_distStateLaw, distBellmanOp_eq_sum_map_distStateLaw]
  exact (wassersteinEDist_pmf_sum_smul_le hp (P sa.1 sa.2) _ _).trans (iSup_le fun s' ↦
    (wassersteinEDist_map_affine_le _ _ (c sa.1 sa.2) hγ).trans
      (mul_le_mul_of_nonneg_left (wassersteinEDist_distStateLaw_le hp π η ν s') zero_le))

/-- **Extended Cramér $\sqrt{\gamma}$-contraction of `ProbabilityTheory.distBellmanOp`.** -/
theorem supCramerEDist_distBellmanOp_le (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : S → PMF A) (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] :
    supCramerEDist (distBellmanOp P c γ π η) (distBellmanOp P c γ π ν) ≤
      ENNReal.ofReal (Real.sqrt γ) * supCramerEDist η ν := by
  have := isProbabilityMeasure_distStateLaw π η; have := isProbabilityMeasure_distStateLaw π ν
  have := prob_map_distStateLaw c γ π η; have := prob_map_distStateLaw c γ π ν
  refine iSup_le fun sa ↦ ?_
  rw [distBellmanOp_eq_sum_map_distStateLaw, distBellmanOp_eq_sum_map_distStateLaw]
  refine (cramerEDist_pmf_sum_smul_le (P sa.1 sa.2) _ _).trans (iSup_le fun s' ↦ ?_)
  rw [MeasureTheory.cramerEDist_map_affine _ _ (c sa.1 sa.2) hγ]
  exact mul_le_mul_of_nonneg_left (cramerEDist_distStateLaw_le π η ν s') zero_le

/-- **Real Cramér $\sqrt{\gamma}$-contraction of `ProbabilityTheory.distBellmanOp`.** -/
theorem supCramerDist_distBellmanOp_le (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : S → PMF A) {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hint : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η sa) x - cdf (ν sa) x) ^ 2)) :
    supCramerDist (distBellmanOp P c γ π η) (distBellmanOp P c γ π ν) ≤
      Real.sqrt γ * supCramerDist η ν := by
  have he := supCramerEDist_distBellmanOp_le P c hγ π η ν
  rw [supCramerEDist_eq_ofReal_supCramerDist hint,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg γ)] at he
  have hint_T : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (distBellmanOp P c γ π η sa) x - cdf (distBellmanOp P c γ π ν sa) x) ^ 2) := fun sa ↦
    (MeasureTheory.cramerEDist_ne_top_iff_integrable _ _).1
      (((cramerEDist_le_supCramerEDist _ _ sa).trans he).trans_lt ENNReal.ofReal_lt_top).ne
  rw [supCramerEDist_eq_ofReal_supCramerDist hint_T] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg γ) (supCramerDist_nonneg η ν))).1 he

/-- Real Cramér $\sqrt{\gamma}$-contraction of `distBellmanOp` on compactly supported families. -/
theorem supCramerDist_distBellmanOp_le_of_compl_Icc_eq_zero {a b : ℝ} (P : S → A → PMF S)
    (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (π : S → PMF A) {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hη : ∀ sa, η sa (Icc a b)ᶜ = 0) (hν : ∀ sa, ν sa (Icc a b)ᶜ = 0) :
    supCramerDist (distBellmanOp P c γ π η) (distBellmanOp P c γ π ν) ≤
      Real.sqrt γ * supCramerDist η ν :=
  supCramerDist_distBellmanOp_le P c hγ π
    (fun sa ↦ MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero (hη sa) (hν sa))

/-- **Rowland et al. extended Cramér $\sqrt{\gamma}$-contraction of `projDistBellmanOp`.** -/
theorem supCramerEDist_projDistBellmanOp_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : S → PMF A) (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] :
    supCramerEDist (projDistBellmanOp zMin zMax N P c γ π η)
      (projDistBellmanOp zMin zMax N P c γ π ν) ≤
      ENNReal.ofReal (Real.sqrt γ) * supCramerEDist η ν := by
  have := isProbabilityMeasure_distBellmanOp P c γ π η
  have := isProbabilityMeasure_distBellmanOp P c γ π ν
  refine (iSup_le fun sa ↦ ?_).trans (supCramerEDist_distBellmanOp_le P c hγ π η ν)
  exact (MeasureTheory.cramerEDist_gridProjMeasure_le hN hz _ _).trans
    (cramerEDist_le_supCramerEDist _ _ sa)

/-- **Rowland et al. real Cramér $\sqrt{\gamma}$-contraction of `projDistBellmanOp`.** -/
theorem supCramerDist_projDistBellmanOp_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : S → PMF A) {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hint : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η sa) x - cdf (ν sa) x) ^ 2)) :
    supCramerDist (projDistBellmanOp zMin zMax N P c γ π η)
      (projDistBellmanOp zMin zMax N P c γ π ν) ≤ Real.sqrt γ * supCramerDist η ν := by
  let T := projDistBellmanOp zMin zMax N P c γ π
  have := isProbabilityMeasure_projDistBellmanOp hN hz P c γ π η
  have := isProbabilityMeasure_projDistBellmanOp hN hz P c γ π ν
  have hint_P : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (T η sa) x - cdf (T ν sa) x) ^ 2) := fun sa ↦
    MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero
      (projDistBellmanOp_compl_Icc_eq_zero hN hz.le P c γ π η sa)
      (projDistBellmanOp_compl_Icc_eq_zero hN hz.le P c γ π ν sa)
  have he := supCramerEDist_projDistBellmanOp_le hN hz P c hγ π η ν
  rw [supCramerEDist_eq_ofReal_supCramerDist hint_P, supCramerEDist_eq_ofReal_supCramerDist hint,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg γ)] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg γ) (supCramerDist_nonneg η ν))).1 he

/-- Real Cramér $\sqrt{\gamma}$-contraction of `projDistBellmanOp` on compactly supported
probability-measure families. -/
theorem supCramerDist_projDistBellmanOp_le_of_compl_Icc_eq_zero {zMin zMax a b : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : S → PMF A) {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hη : ∀ sa, η sa (Icc a b)ᶜ = 0) (hν : ∀ sa, ν sa (Icc a b)ᶜ = 0) :
    supCramerDist (projDistBellmanOp zMin zMax N P c γ π η)
      (projDistBellmanOp zMin zMax N P c γ π ν) ≤ Real.sqrt γ * supCramerDist η ν :=
  supCramerDist_projDistBellmanOp_le hN hz P c hγ π
    (fun sa ↦ MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero (hη sa) (hν sa))

end FiniteContractions

end Contractions

/-! ### 4. Exact Return-Law Fixed Point -/

section ExactReturnLaw

universe u
private def finiteCostBound {S' A' : Type u} [Fintype S'] [Fintype A'] (c : S' → A' → ℝ) : ℝ :=
  ∑ s : S', ∑ a : A', |c s a|
private lemma finiteCostBound_nonneg {S' A' : Type u} [Fintype S'] [Fintype A']
    (c : S' → A' → ℝ) : 0 ≤ finiteCostBound c :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
private lemma abs_cost_le_finiteCostBound {S' A' : Type u} [Fintype S'] [Fintype A']
    (c : S' → A' → ℝ) (s : S') (a : A') : |c s a| ≤ finiteCostBound c :=
  (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (c s a')) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ abs_nonneg (c s' a'))
      (Finset.mem_univ s))
private lemma measurable_discountedReturn_finite {S' A' : Type u} [Finite S'] [Finite A']
    [MeasurableSpace S'] [MeasurableSpace A'] [MeasurableSingletonClass S']
    [MeasurableSingletonClass A'] (c : S' → A' → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Measurable (MDP.discountedReturn c γ) := by
  cases nonempty_fintype S'; cases nonempty_fintype A'
  exact MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ (abs_cost_le_finiteCostBound c)

variable {S A : Type u} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- Exact infinite-horizon state-action return distribution starting from `sa : S × A`. -/
def distReturnLaw (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (sa : S × A) : Measure ℝ :=
  ∑ s' : S, P sa.1 sa.2 s' •
    (MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s').map
      (fun ω ↦ c sa.1 sa.2 + γ * MDP.discountedReturn c γ ω)
/-- Definitional equation for `ProbabilityTheory.distReturnLaw`. -/
theorem distReturnLaw_def (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A) :
    distReturnLaw P c γ π = fun sa ↦ ∑ s' : S, P sa.1 sa.2 s' •
      (MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s').map
        (fun ω ↦ c sa.1 sa.2 + γ * MDP.discountedReturn c γ ω) := by rfl
/-- Pointwise evaluation of `ProbabilityTheory.distReturnLaw`. -/
@[simp, grind =] theorem distReturnLaw_apply (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) (sa : S × A) : distReturnLaw P c γ π sa = ∑ s' : S, P sa.1 sa.2 s' •
      (MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s').map
        (fun ω ↦ c sa.1 sa.2 + γ * MDP.discountedReturn c γ ω) := by rfl
/-- `ProbabilityTheory.distReturnLaw` is a probability measure for `0 ≤ γ < 1`. -/
theorem isProbabilityMeasure_distReturnLaw (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (sa : S × A) :
    IsProbabilityMeasure (distReturnLaw P c γ π sa) := by
  have hf := measurable_discountedReturn_finite c hγ₀ hγ₁
  have : ∀ s' : S, IsProbabilityMeasure
      ((MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s').map
        (fun ω ↦ c sa.1 sa.2 + γ * MDP.discountedReturn c γ ω)) :=
    fun _ ↦ prob_map _ (by fun_prop)
  exact isProbabilityMeasure_pmf_sum_smul (P sa.1 sa.2) _
private lemma pmf_toMeasure_bind_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (p : PMF α) (μ : α → Measure β) :
    p.toMeasure.bind μ = ∑ a : α, p a • μ a := by
  ext E hE
  rw [Measure.bind_apply hE (measurable_of_countable _).aemeasurable, lintegral_fintype]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
private lemma pmf_bind_toMeasure_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (p : PMF α) (q : α → PMF β) :
    (p.bind q).toMeasure = ∑ a : α, p a • (q a).toMeasure := by
  ext E hE
  rw [PMF.toMeasure_bind, Measure.bind_apply hE (Kernel.ofPMF q).aemeasurable, lintegral_fintype]
  simp [Kernel.ofPMF_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mul_comm]
/-- Measure-bind representation of `ProbabilityTheory.distReturnLaw` for `0 ≤ γ < 1`. -/
theorem distReturnLaw_eq_bind (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (sa : S × A) :
    distReturnLaw P c γ π sa = (P sa.1 sa.2).toMeasure.bind fun s' ↦
      ((MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s').map
        (MDP.discountedReturn c γ)).map (fun z : ℝ ↦ c sa.1 sa.2 + γ * z) := by
  have hf := measurable_discountedReturn_finite c hγ₀ hγ₁
  rw [pmf_toMeasure_bind_eq_sum, distReturnLaw_apply]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (P sa.1 sa.2 s' • ·) ?_
  rw [Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ c sa.1 sa.2 + γ * z) hf]; rfl
private def histPartialReturn {S' A' : Type u} (c : S' → A' → ℝ) (γ : ℝ) :
    ∀ T : ℕ, MDP.History S' A' T → ℝ
  | 0, _ => 0
  | T + 1, (h, a, _) => histPartialReturn c γ T h + γ ^ T * c (MDP.History.lastState h) a
private lemma lastState_trajToHistory {S' A' : Type u} :
    ∀ (t : ℕ) (ω : ℕ → S' × A'), MDP.History.lastState (MDP.trajToHistory t ω) = (ω t).1
  | 0, _ => rfl
  | _ + 1, _ => rfl
private lemma histPartialReturn_trajToHistory {S' A' : Type u} (c : S' → A' → ℝ) (γ : ℝ) :
    ∀ (T : ℕ) (ω : ℕ → S' × A'), histPartialReturn c γ T (MDP.trajToHistory T ω) =
        ∑ k ∈ Finset.range T, γ ^ k * c (ω k).1 (ω k).2
  | 0, _ => by simp [histPartialReturn]
  | T + 1, ω => by
      change histPartialReturn c γ T (MDP.trajToHistory T ω) +
          γ ^ T * c (MDP.History.lastState (MDP.trajToHistory T ω)) (ω T).2 =
        ∑ k ∈ Finset.range (T + 1), γ ^ k * c (ω k).1 (ω k).2
      rw [histPartialReturn_trajToHistory c γ T ω, lastState_trajToHistory, Finset.sum_range_succ]
private def prependHistoryStep {S' A' : Type u} (s : S') (a : A') :
    ∀ {T : ℕ}, MDP.History S' A' T → MDP.History S' A' (T + 1)
  | 0, s' => (s, a, s')
  | _ + 1, (h, a', s'') => (prependHistoryStep s a h, a', s'')
private lemma lastState_prependHistoryStep {S' A' : Type u} (s : S') (a : A') :
    ∀ {T : ℕ} (h : MDP.History S' A' T),
      MDP.History.lastState (prependHistoryStep s a h) = MDP.History.lastState h
  | 0, _ => rfl
  | _ + 1, (_, _, _) => rfl
private lemma histPartialReturn_prependHistoryStep {S' A' : Type u} (c : S' → A' → ℝ) (γ : ℝ)
    (s : S') (a : A') : ∀ {T : ℕ} (h : MDP.History S' A' T),
      histPartialReturn c γ (T + 1) (prependHistoryStep s a h) =
        c s a + γ * histPartialReturn c γ T h
  | 0, _ => by change 0 + γ ^ 0 * c s a = c s a + γ * 0; ring
  | T + 1, (h, a', _) => by
      let h0 : MDP.History S' A' T := h
      have ih := histPartialReturn_prependHistoryStep c γ s a h0
      have hls : (prependHistoryStep s a h0).lastState = h0.lastState :=
        lastState_prependHistoryStep s a h0
      change histPartialReturn c γ (T + 1) (prependHistoryStep s a h0) +
          γ ^ (T + 1) * c (prependHistoryStep s a h0).lastState a' =
        c s a + γ * (histPartialReturn c γ T h0 + γ ^ T * c h0.lastState a')
      rw [ih, hls, pow_succ']; ring
private lemma prefixPMF_stationary_succ {S' A' : Type u} (P : S' → A' → PMF S')
    (π : S' → PMF A') (s : S') :
    ∀ T : ℕ, MDP.prefixPMF P (MDP.StationaryPolicy.toHistoryPolicy π) s (T + 1) =
      (π s).bind fun a ↦ (P s a).bind fun s' ↦
        (MDP.prefixPMF P (MDP.StationaryPolicy.toHistoryPolicy π) s' T).map
          (prependHistoryStep s a)
  | 0 => by
      let H := MDP.History S' A'
      let πH := MDP.StationaryPolicy.toHistoryPolicy π
      refine (@PMF.pure_bind (H 0) (H 1) s fun h ↦ (πH 0 h).bind fun a ↦
        @PMF.map S' (H 1) (fun s' ↦ (h, a, s')) (P h.lastState a)).trans
        (congrArg (PMF.bind (π s)) (funext fun a ↦
          ((@PMF.bind_pure_comp S' (H 1) (fun s' ↦ ((s, a, s') : H 1)) (P s a)).symm.trans
            (congrArg (PMF.bind (P s a)) (funext fun s' ↦
              ((@PMF.bind_pure_comp (H 0) (H 1) (prependHistoryStep s a) (PMF.pure s')).trans
                (@PMF.pure_bind (H 0) (H 1) s' _)).symm)))))
  | T + 1 => by
      let H := MDP.History S' A'
      let πH := MDP.StationaryPolicy.toHistoryPolicy π
      let step : ∀ t : ℕ, H t → PMF (H (t + 1)) := fun t h ↦ (πH t h).bind fun a' ↦
        @PMF.map S' (H (t + 1)) (fun s'' ↦ ((h, a', s'') : H (t + 1))) (P h.lastState a')
      change (MDP.prefixPMF P πH s (T + 1)).bind (step (T + 1)) = (π s).bind fun a ↦
        (P s a).bind fun s' ↦ @PMF.map (H (T + 1)) (H (T + 2)) (prependHistoryStep s a)
          ((MDP.prefixPMF P πH s' T).bind (step T))
      rw [prefixPMF_stationary_succ P π s T, @PMF.bind_bind A' (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind (π s)) (funext fun a ↦ ?_)
      rw [@PMF.bind_bind S' (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind (P s a)) (funext fun s' ↦ ?_)
      rw [@PMF.bind_map (H T) (H (T + 1)) (H (T + 2)),
        @PMF.map_bind (H T) (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
      have hπ1 : πH (T + 1) (prependHistoryStep s a h) = π h.lastState := by
        dsimp only [πH]
        rw [MDP.StationaryPolicy.toHistoryPolicy_apply, lastState_prependHistoryStep]
      have hπ0 : πH T h = π h.lastState := MDP.StationaryPolicy.toHistoryPolicy_apply π T h
      have hls : (prependHistoryStep s a h).lastState = h.lastState :=
        lastState_prependHistoryStep s a h
      change step (T + 1) (prependHistoryStep s a h) =
        @PMF.map (H (T + 1)) (H (T + 2)) (prependHistoryStep s a) (step T h)
      dsimp only [step]
      rw [hπ1, hπ0, hls, @PMF.map_bind A' (H (T + 1)) (H (T + 2))]
      exact congrArg (PMF.bind _) (funext fun a' ↦
        (@PMF.map_comp S' (H (T + 1)) (H (T + 2)) (fun s'' ↦ ((h, a', s'') : H (T + 1)))
          (P h.lastState a') (prependHistoryStep s a)).symm)

private lemma map_partialSum_trajMeasure_succ (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) (s : S) (T : ℕ) :
    (MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s).map
      (fun ω ↦ ∑ k ∈ Finset.range (T + 1), γ ^ k * c (ω k).1 (ω k).2) =
      ∑ a : A, π s a • ∑ s' : S, P s a s' •
        ((MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s').map
          (fun ω ↦ ∑ k ∈ Finset.range T, γ ^ k * c (ω k).1 (ω k).2)).map
          (fun z : ℝ ↦ c s a + γ * z) := by
  let πH := MDP.StationaryPolicy.toHistoryPolicy π
  have hpartial : ∀ (t : ℕ) (x : S), (MDP.trajMeasure P πH x).map
      (fun ω ↦ ∑ k ∈ Finset.range t, γ ^ k * c (ω k).1 (ω k).2) =
      (MDP.prefixPMF P πH x t).toMeasure.map (histPartialReturn c γ t) := fun t x ↦ by
    have hcomp : (fun ω : ℕ → S × A ↦ ∑ k ∈ Finset.range t, γ ^ k * c (ω k).1 (ω k).2) =
        histPartialReturn c γ t ∘ MDP.trajToHistory t :=
      funext fun ω ↦ (histPartialReturn_trajToHistory c γ t ω).symm
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) (MDP.measurable_trajToHistory t),
      MDP.map_trajMeasure_eq_prefixPMF]
  rw [hpartial (T + 1) s, prefixPMF_stationary_succ, pmf_bind_toMeasure_eq_sum,
    map_finset_sum_smul _ _ (measurable_of_countable _)]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (π s a • ·) ?_
  rw [pmf_bind_toMeasure_eq_sum, map_finset_sum_smul _ _ (measurable_of_countable _)]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (P s a s' • ·) ?_
  rw [hpartial T s', ← PMF.toMeasure_map _ _ (measurable_of_countable (prependHistoryStep s a)),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (by fun_prop) (measurable_of_countable _)]
  congr 1; ext h; exact histPartialReturn_prependHistoryStep c γ s a h

private lemma wassersteinEDist_one_partialSum_discountedReturn_le (P : S → A → PMF S)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (T : ℕ) :
    TauCeti.wassersteinEDist 1 ((MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s).map
        (fun ω ↦ ∑ k ∈ Finset.range T, γ ^ k * c (ω k).1 (ω k).2))
      ((MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s).map
        (MDP.discountedReturn c γ)) ≤
      ENNReal.ofReal (γ ^ T * (finiteCostBound c / (1 - γ))) := by
  let μ := MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s
  let fT : (ℕ → S × A) → ℝ := fun ω ↦ ∑ k ∈ Finset.range T, γ ^ k * c (ω k).1 (ω k).2
  let f : (ℕ → S × A) → ℝ := MDP.discountedReturn c γ
  have hfT : Measurable fT := Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_of_countable (Function.uncurry c)).comp
      (measurable_pi_apply k))
  have hf : Measurable f := measurable_discountedReturn_finite c hγ₀ hγ₁
  have htail : ∀ ω : ℕ → S × A, |fT ω - f ω| ≤ γ ^ T * (finiteCostBound c / (1 - γ)) := fun ω ↦ by
    have hsplit := (MDP.summable_discountedReturn hγ₀ hγ₁ (abs_cost_le_finiteCostBound c) ω
      ).sum_add_tsum_nat_add T
    have hshift : (∑' k : ℕ, γ ^ (k + T) * c (ω (k + T)).1 (ω (k + T)).2) =
        γ ^ T * MDP.discountedReturn c γ (fun k ↦ ω (k + T)) := by
      have hterm : (fun k : ℕ ↦ γ ^ (k + T) * c (ω (k + T)).1 (ω (k + T)).2) =
          fun k : ℕ ↦ γ ^ T * (γ ^ k * c (ω (k + T)).1 (ω (k + T)).2) :=
        funext fun k ↦ by rw [pow_add]; ring
      rw [hterm, tsum_mul_left, MDP.discountedReturn_apply]
    have hdiff : fT ω - f ω = -(γ ^ T * MDP.discountedReturn c γ (fun k ↦ ω (k + T))) := by
      change (∑ k ∈ Finset.range T, γ ^ k * c (ω k).1 (ω k).2) - MDP.discountedReturn c γ ω = _
      rw [MDP.discountedReturn_apply, ← hsplit, hshift]; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ T)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ T)
    simpa [max_eq_left (finiteCostBound_nonneg c)] using
      MDP.abs_discountedReturn_le hγ₀ hγ₁ (abs_cost_le_finiteCostBound c) (fun k ↦ ω (k + T))
  have hcoupl := TauCeti.isCoupling_map_prodMk_of_aemeasurable (γ := μ)
    hfT.aemeasurable hf.aemeasurable rfl rfl
  refine (TauCeti.wassersteinEDist_le hcoupl 1).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hfT.prodMk hf).aemeasurable,
    eLpNorm_one_eq_lintegral_eNorm (measurable_edist.comp (hfT.prodMk hf)).aestronglyMeasurable]
  calc
    ∫⁻ ω, ‖((fun p : ℝ × ℝ ↦ edist p.1 p.2) ∘ fun a ↦ (fT a, f a)) ω‖ₑ ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (γ ^ T * (finiteCostBound c / (1 - γ))) ∂μ :=
        lintegral_mono fun ω ↦ by
          simp only [Function.comp_apply, eNorm_eq_self, edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (htail ω)
    _ = ENNReal.ofReal (γ ^ T * (finiteCostBound c / (1 - γ))) := by simp [μ]

/-- **Markov shift law for stationary infinite-horizon discounted returns.** -/
theorem map_discountedReturn_trajMeasure_eq_distStateLaw (P : S → A → PMF S) (c : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    (MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π) s).map
      (MDP.discountedReturn c γ) = distStateLaw π (distReturnLaw P c γ π) s := by
  let τ : S → Measure (ℕ → S × A) := MDP.trajMeasure P (MDP.StationaryPolicy.toHistoryPolicy π)
  let J : (ℕ → S × A) → ℝ := MDP.discountedReturn c γ
  have hf : Measurable J := measurable_discountedReturn_finite c hγ₀ hγ₁
  have : ∀ x : S, IsProbabilityMeasure ((τ x).map J) := fun _ ↦ prob_map _ hf
  have := isProbabilityMeasure_distReturnLaw P c hγ₀ hγ₁ π
  have := isProbabilityMeasure_distStateLaw π (distReturnLaw P c γ π) s
  let B : ℝ := finiteCostBound c / (1 - γ)
  have hB : 0 ≤ B := div_nonneg (finiteCostBound_nonneg c) (sub_nonneg.2 hγ₁.le)
  have hbound : ∀ T : ℕ, TauCeti.wassersteinEDist 1 ((τ s).map J)
      (distStateLaw π (distReturnLaw P c γ π) s) ≤ ENNReal.ofReal (2 * B * γ ^ (T + 1)) :=
    fun T ↦ by
      let μT : ℕ → S → Measure ℝ := fun n x ↦
        (τ x).map (fun ω ↦ ∑ k ∈ Finset.range n, γ ^ k * c (ω k).1 (ω k).2)
      have : ∀ n x, IsProbabilityMeasure (μT n x) := fun n _ ↦ prob_map _
        (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
          ((measurable_of_countable (Function.uncurry c)).comp (measurable_pi_apply k)))
      have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
        ((τ s).map J) (μT (T + 1) s) (distStateLaw π (distReturnLaw P c γ π) s)
      have hd1 : TauCeti.wassersteinEDist 1 ((τ s).map J) (μT (T + 1) s) ≤
          ENNReal.ofReal (γ ^ (T + 1) * B) := by
        rw [TauCeti.wassersteinEDist_comm measurable_edist]
        exact wassersteinEDist_one_partialSum_discountedReturn_le P c hγ₀ hγ₁ π s (T + 1)
      have hd2 : TauCeti.wassersteinEDist 1 (μT (T + 1) s)
          (distStateLaw π (distReturnLaw P c γ π) s) ≤ ENNReal.ofReal (γ ^ (T + 1) * B) := by
        have : ∀ (g : S → Measure ℝ) [∀ x, IsProbabilityMeasure (g x)] (a : A) (s' : S),
            IsProbabilityMeasure ((g s').map (fun z : ℝ ↦ c s a + γ * z)) :=
          fun _ _ _ _ ↦ prob_map _ (by fun_prop)
        have : ∀ (g : S → Measure ℝ) [∀ x, IsProbabilityMeasure (g x)] (a : A),
            IsProbabilityMeasure (∑ s' : S, P s a s' • (g s').map (fun z : ℝ ↦ c s a + γ * z)) :=
          fun _ _ a ↦ isProbabilityMeasure_pmf_sum_smul (P s a) _
        have hrw_st : distStateLaw π (distReturnLaw P c γ π) s = ∑ a : A, π s a • ∑ s' : S,
            P s a s' • ((τ s').map J).map (fun z : ℝ ↦ c s a + γ * z) := by
          rw [distStateLaw_apply]; refine Finset.sum_congr rfl fun a _ ↦ congrArg (π s a • ·) ?_
          rw [distReturnLaw_apply]; refine Finset.sum_congr rfl fun s' _ ↦ congrArg (P s a s' • ·)
            (by rw [Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ c s a + γ * z) hf]; rfl)
        rw [show μT (T + 1) s = _ from map_partialSum_trajMeasure_succ P c γ π s T, hrw_st]
        refine (wassersteinEDist_pmf_sum_smul_le le_rfl (π s) _ _).trans (iSup_le fun a ↦ ?_)
        refine (wassersteinEDist_pmf_sum_smul_le le_rfl (P s a) _ _).trans (iSup_le fun s' ↦ ?_)
        refine (wassersteinEDist_map_affine_le (μT T s') _ (c s a) hγ₀).trans ?_
        refine (mul_le_mul_of_nonneg_left
          (wassersteinEDist_one_partialSum_discountedReturn_le P c hγ₀ hγ₁ π s' T)
          zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul hγ₀]; dsimp only [B]; congr 1; rw [pow_succ']; ring
      refine htri.trans ((add_le_add hd1 hd2).trans_eq ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg (pow_nonneg hγ₀ _) hB)
        (mul_nonneg (pow_nonneg hγ₀ _) hB)]; congr 1; ring
  have hreal : Tendsto (fun T : ℕ ↦ 2 * B * γ ^ (T + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).comp
      (tendsto_add_atTop_nat 1)).const_mul (2 * B)
  have htend : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (2 * B * γ ^ (T + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _).1
    (le_antisymm (ge_of_tendsto' htend hbound) zero_le)

/-- **Exact distributional Bellman fixed-point theorem.** -/
theorem distBellmanOp_distReturnLaw (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    distBellmanOp P c γ π (distReturnLaw P c γ π) = distReturnLaw P c γ π := by
  have hf := measurable_discountedReturn_finite c hγ₀ hγ₁
  ext1 sa; rw [distBellmanOp_eq_sum_map_distStateLaw, distReturnLaw_apply]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (P sa.1 sa.2 s' • ·) ?_
  rw [← map_discountedReturn_trajMeasure_eq_distStateLaw P c hγ₀ hγ₁ π s',
    Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ c sa.1 sa.2 + γ * z) hf]; rfl

private lemma distReturnLaw_compl_Icc_of_stage (P : S → A → PMF S) {c : S → A → ℝ}
    {γ cMin cMax zMin zMax : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hc_lo : ∀ s a, cMin ≤ c s a) (hc_hi : ∀ s a, c s a ≤ cMax) (π : S → PMF A) (sa : S × A)
    (hsa_lo : zMin ≤ c sa.1 sa.2 + γ * (cMin / (1 - γ)))
    (hsa_hi : c sa.1 sa.2 + γ * (cMax / (1 - γ)) ≤ zMax) :
    distReturnLaw P c γ π sa (Icc zMin zMax)ᶜ = 0 := by
  have hf := measurable_discountedReturn_finite c hγ₀ hγ₁
  have hret : ∀ ω : ℕ → S × A, cMin / (1 - γ) ≤ MDP.discountedReturn c γ ω ∧
      MDP.discountedReturn c γ ω ≤ cMax / (1 - γ) := fun ω ↦ by
    have hsum := MDP.summable_discountedReturn hγ₀ hγ₁ (abs_cost_le_finiteCostBound c) ω
    have hgeom := summable_geometric_of_lt_one hγ₀ hγ₁
    have hconst : ∀ r : ℝ, ∑' t : ℕ, γ ^ t * r = r / (1 - γ) := fun r ↦ by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_inv_mul]
    exact ⟨(hconst cMin).symm.trans_le ((hgeom.mul_right cMin).tsum_le_tsum
        (fun t ↦ mul_le_mul_of_nonneg_left (hc_lo _ _) (pow_nonneg hγ₀ t)) hsum),
      (hsum.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hc_hi _ _) (pow_nonneg hγ₀ t))
        (hgeom.mul_right cMax)).trans_eq (hconst cMax)⟩
  refine finset_sum_smul_eq_zero _ fun s' ↦ ?_
  rw [Measure.map_apply
    (by fun_prop : Measurable fun ω ↦ c sa.1 sa.2 + γ * MDP.discountedReturn c γ ω)
    measurableSet_Icc.compl]
  refine measure_mono_null (fun ω hω ↦ False.elim (hω ⟨?_, ?_⟩)) measure_empty
  · linarith [mul_le_mul_of_nonneg_left (hret ω).1 hγ₀]
  · linarith [mul_le_mul_of_nonneg_left (hret ω).2 hγ₀]

/-- Support bound for `ProbabilityTheory.distReturnLaw` on `Set.Icc zMin zMax`. -/
theorem distReturnLaw_compl_Icc_eq_zero (P : S → A → PMF S) {c : S → A → ℝ}
    {γ cMin cMax zMin zMax : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hc_lo : ∀ s a, cMin ≤ c s a) (hc_hi : ∀ s a, c s a ≤ cMax)
    (hz_lo : zMin ≤ cMin / (1 - γ)) (hz_hi : cMax / (1 - γ) ≤ zMax)
    (π : S → PMF A) (sa : S × A) : distReturnLaw P c γ π sa (Icc zMin zMax)ᶜ = 0 := by
  have h1γ : (1 - γ) ≠ 0 := (sub_pos.2 hγ₁).ne'
  refine distReturnLaw_compl_Icc_of_stage P hγ₀ hγ₁ hc_lo hc_hi π sa ?_ ?_
  · have : cMin / (1 - γ) = cMin + γ * (cMin / (1 - γ)) := by field_simp [h1γ]; ring
    linarith [hc_lo sa.1 sa.2]
  · have : cMax / (1 - γ) = cMax + γ * (cMax / (1 - γ)) := by field_simp [h1γ]; ring
    linarith [hc_hi sa.1 sa.2]

/-- `ProbabilityTheory.distReturnLaw` has finite `p`-moment for every `p : ℝ≥0∞` (`0 ≤ γ < 1`). -/
theorem hasFiniteMoment_distReturnLaw (p : ℝ≥0∞) (P : S → A → PMF S) (c : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (sa : S × A) :
    TauCeti.HasFiniteMoment p (distReturnLaw P c γ π sa) := by
  have := isProbabilityMeasure_distReturnLaw P c hγ₀ hγ₁ π sa
  let R : ℝ := finiteCostBound c / (1 - γ)
  have hsupp : distReturnLaw P c γ π sa (Icc (-R) R)ᶜ = 0 :=
    distReturnLaw_compl_Icc_eq_zero P hγ₀ hγ₁
      (fun s a ↦ neg_le_of_abs_le (abs_cost_le_finiteCostBound c s a))
      (fun s a ↦ le_of_abs_le (abs_cost_le_finiteCostBound c s a)) (by rw [neg_div]) le_rfl π sa
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc (-R) R)
    (ae_iff.2 hsupp)

/-- Uniqueness of `distReturnLaw` among fixed points with finite `supWassersteinEDist p`. -/
theorem distReturnLaw_unique_of_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (P : S → A → PMF S)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {η : S × A → Measure ℝ} [∀ sa, IsProbabilityMeasure (η sa)]
    (hfin : supWassersteinEDist p η (distReturnLaw P c γ π) ≠ ⊤)
    (hfix : distBellmanOp P c γ π η = η) : η = distReturnLaw P c γ π := by
  have := isProbabilityMeasure_distReturnLaw P c hγ₀ hγ₁ π
  set d := supWassersteinEDist p η (distReturnLaw P c γ π)
  have hle : d ≤ ENNReal.ofReal γ * d := by
    conv_lhs => rw [show d = supWassersteinEDist p η (distReturnLaw P c γ π) from rfl,
      ← hfix, ← distBellmanOp_distReturnLaw P c hγ₀ hγ₁ π]
    exact supWassersteinEDist_distBellmanOp_le hp P c hγ₀ π η (distReturnLaw P c γ π)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ₀] at hr
  have hd_real0 : d.toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := d)]
  exact (supWassersteinEDist_eq_zero_iff (zero_lt_one.trans_le hp).ne' η _).1
    (((ENNReal.toReal_eq_zero_iff d).1 hd_real0).resolve_right hfin)

/-- **Uniqueness of `ProbabilityTheory.distReturnLaw`** among finite-first-moment fixed points. -/
theorem distReturnLaw_unique (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {η : S × A → Measure ℝ} [∀ sa, IsProbabilityMeasure (η sa)]
    (hmom : ∀ sa, TauCeti.HasFiniteMoment 1 (η sa))
    (hfix : distBellmanOp P c γ π η = η) : η = distReturnLaw P c γ π := by
  have := isProbabilityMeasure_distReturnLaw P c hγ₀ hγ₁ π
  let f : S × A → ℝ≥0∞ := fun sa ↦ TauCeti.wassersteinEDist 1 (η sa) (distReturnLaw P c γ π sa)
  have hsum : ∑ sa : S × A, f sa < ⊤ := ENNReal.sum_lt_top.2 fun sa _ ↦
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist (hmom sa)).1 (hasFiniteMoment_distReturnLaw 1 P c hγ₀ hγ₁ π sa)).lt_top
  refine distReturnLaw_unique_of_ne_top le_rfl P c hγ₀ hγ₁ π (ne_top_of_le_ne_top hsum.ne ?_) hfix
  exact iSup_le fun sa ↦ Finset.single_le_sum (f := f) (fun _ _ ↦ zero_le) (Finset.mem_univ sa)

end ExactReturnLaw

/-! ### 5. Categorical Projected Fixed Point and Cramér Error Bound -/

section ProjectedFixedPoint

private lemma sqrt_lt_one_of_lt_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Real.sqrt γ < 1 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ₀ hγ₁
private lemma isCompact_setOf_forall_isWeightVec {S A : Type*} (N : ℕ) :
    IsCompact {w : S × A → Fin N → ℝ | ∀ sa, MeasureTheory.IsWeightVec (w sa)} := by
  have hsingle : IsCompact {v : Fin N → ℝ | MeasureTheory.IsWeightVec v} := by
    have hnn : IsClosed {v : Fin N → ℝ | ∀ i, 0 ≤ v i} := by
      rw [show {v : Fin N → ℝ | ∀ i, 0 ≤ v i} = ⋂ i, {v | 0 ≤ v i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have hsum : IsClosed {v : Fin N → ℝ | ∑ i, v i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
    have hcl : IsClosed {v : Fin N → ℝ | MeasureTheory.IsWeightVec v} := by
      rw [show {v : Fin N → ℝ | MeasureTheory.IsWeightVec v} =
          {v | ∀ i, 0 ≤ v i} ∩ {v | ∑ i, v i = 1} by ext; simp [MeasureTheory.isWeightVec_iff]]
      exact hnn.inter hsum
    exact (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)
      ).of_isClosed_subset hcl fun v hv i _ ↦ ⟨hv.nonneg i, hv.le_one i⟩
  rw [show {w : S × A → Fin N → ℝ | ∀ sa, MeasureTheory.IsWeightVec (w sa)} =
      Set.univ.pi fun _ : S × A ↦ {v : Fin N → ℝ | MeasureTheory.IsWeightVec v} by ext; simp]
  exact isCompact_univ_pi fun _ ↦ hsingle
private lemma cdf_finiteProbMeasure_gridNode {zMin zMax : ℝ} {N : ℕ} {v : Fin N → ℝ}
    (hv : MeasureTheory.IsWeightVec v) (x : ℝ) :
    cdf (MeasureTheory.finiteProbMeasure (MeasureTheory.gridNode zMin zMax N) v) x =
      ∑ i : Fin N, if MeasureTheory.gridNode zMin zMax N i ≤ x then v i else 0 := by
  let z := MeasureTheory.gridNode zMin zMax N
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure z hv
  rw [cdf_eq_real, measureReal_def, MeasureTheory.finiteProbMeasure_apply _ _ measurableSet_Iic,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hix : z i ≤ x
    · rw [ite_eq_left hix, indicator_of_mem hix, Pi.one_apply, mul_one,
        ENNReal.toReal_ofReal (hv.nonneg i)]
    · rw [ite_eq_right hix, indicator_of_notMem hix, mul_zero, ENNReal.toReal_zero]
  · intro i _; by_cases hix : z i ≤ x
    · rw [indicator_of_mem hix, Pi.one_apply, mul_one]; exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hix, mul_zero]; exact ENNReal.zero_ne_top
private lemma finiteProbMeasure_gridNode_compl_range_eq_zero (zMin zMax : ℝ) (N : ℕ)
    (v : Fin N → ℝ) : MeasureTheory.finiteProbMeasure (MeasureTheory.gridNode zMin zMax N) v
      (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ = 0 := by
  rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : MeasureTheory.gridNode zMin zMax N i ∉
      (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ := fun h ↦ h ⟨i, rfl⟩
  rw [indicator_of_notMem hnot, mul_zero]
private lemma finiteProbMeasure_gridNode_compl_Icc_eq_zero {zMin zMax : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin ≤ zMax) (v : Fin N → ℝ) :
    MeasureTheory.finiteProbMeasure (MeasureTheory.gridNode zMin zMax N) v
      (Icc zMin zMax)ᶜ = 0 :=
  measure_mono_null (t := (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ)
    (fun _ hx ⟨i, hi⟩ ↦ hx (hi ▸ MeasureTheory.gridNode_mem_Icc hN hz i))
    (finiteProbMeasure_gridNode_compl_range_eq_zero zMin zMax N v)
private lemma cramerDist_finiteProbMeasure_gridNode_le {zMin zMax : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) {v₁ v₂ : Fin N → ℝ}
    (hv₁ : MeasureTheory.IsWeightVec v₁) (hv₂ : MeasureTheory.IsWeightVec v₂) :
    MeasureTheory.cramerDist
      (MeasureTheory.finiteProbMeasure (MeasureTheory.gridNode zMin zMax N) v₁)
      (MeasureTheory.finiteProbMeasure (MeasureTheory.gridNode zMin zMax N) v₂) ≤
      Real.sqrt (zMax - zMin) * ∑ i : Fin N, |v₁ i - v₂ i| := by
  let z := MeasureTheory.gridNode zMin zMax N
  let μ₁ := MeasureTheory.finiteProbMeasure z v₁; let μ₂ := MeasureTheory.finiteProbMeasure z v₂
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure z hv₁
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure z hv₂
  let S₁ : ℝ := ∑ i : Fin N, |v₁ i - v₂ i|
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpt : ∀ x : ℝ, (cdf μ₁ x - cdf μ₂ x) ^ 2 ≤ S₁ ^ 2 := fun x ↦ by
    have habs : |cdf μ₁ x - cdf μ₂ x| ≤ S₁ := by
      rw [cdf_finiteProbMeasure_gridNode hv₁ x, cdf_finiteProbMeasure_gridNode hv₂ x,
        ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
      split_ifs <;> simp
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hs₁ := finiteProbMeasure_gridNode_compl_Icc_eq_zero hN hz.le v₁
  have hs₂ := finiteProbMeasure_gridNode_compl_Icc_eq_zero hN hz.le v₂
  have hsq : MeasureTheory.cramerDistSq μ₁ μ₂ ≤ (zMax - zMin) * S₁ ^ 2 := by
    rw [MeasureTheory.cramerDistSq_eq_intervalIntegral hs₁ hs₂]
    exact (intervalIntegral.integral_mono_on hz.le
      (MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero hs₁ hs₂).intervalIntegrable
      intervalIntegrable_const fun x _ ↦ hpt x).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul])
  rw [MeasureTheory.cramerDist_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (sub_nonneg.2 hz.le), Real.sqrt_sq hS₁])
private def projIterWeights {S A : Type*} [Fintype S] [Fintype A] (zMin zMax : ℝ) (N : ℕ)
    (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A) : ℕ → S × A → Fin N → ℝ
  | 0 => fun _ ↦ MeasureTheory.gridProjWeights zMin zMax N (Measure.dirac zMin)
  | k + 1 => fun sa ↦ MeasureTheory.gridProjWeights zMin zMax N (distBellmanOp P c γ π
      (fun sa' ↦ MeasureTheory.finiteProbMeasure (MeasureTheory.gridNode zMin zMax N)
        (projIterWeights zMin zMax N P c γ π k sa')) sa)
private lemma isWeightVec_projIterWeights {S A : Type*} [Fintype S] [Fintype A]
    {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A) :
    ∀ (k : ℕ) (sa : S × A),
      MeasureTheory.IsWeightVec (projIterWeights zMin zMax N P c γ π k sa)
  | 0, _ => MeasureTheory.isWeightVec_gridProjWeights hN hz (Measure.dirac zMin)
  | k + 1, sa => by
      let z := MeasureTheory.gridNode zMin zMax N
      let ηk : S × A → Measure ℝ := fun sa' ↦
        MeasureTheory.finiteProbMeasure z (projIterWeights zMin zMax N P c γ π k sa')
      have : ∀ sa', IsProbabilityMeasure (ηk sa') := fun sa' ↦
        MeasureTheory.isProbabilityMeasure_finiteProbMeasure z
          (isWeightVec_projIterWeights hN hz P c γ π k sa')
      have := isProbabilityMeasure_distBellmanOp P c γ π ηk sa
      exact MeasureTheory.isWeightVec_gridProjWeights hN hz (distBellmanOp P c γ π ηk sa)
private lemma exists_fixedPoint_projDistBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (P : S → A → PMF S) (c : S → A → ℝ) (π : S → PMF A) :
    ∃ η : S × A → Measure ℝ, (∀ sa, IsProbabilityMeasure (η sa)) ∧
      (∀ sa, η sa (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ = 0) ∧
      projDistBellmanOp zMin zMax N P c γ π η = η := by
  let z := MeasureTheory.gridNode zMin zMax N
  let T := projDistBellmanOp zMin zMax N P c γ π
  let wseq := projIterWeights (S := S) (A := A) zMin zMax N P c γ π
  let ηseq : ℕ → S × A → Measure ℝ := fun k sa ↦ MeasureTheory.finiteProbMeasure z (wseq k sa)
  have hw := isWeightVec_projIterWeights (S := S) (A := A) hN hz P c γ π
  have hprob_seq : ∀ k sa, IsProbabilityMeasure (ηseq k sa) :=
    fun k sa ↦ MeasureTheory.isProbabilityMeasure_finiteProbMeasure z (hw k sa)
  have hsupp_seq : ∀ k sa, ηseq k sa (Icc zMin zMax)ᶜ = 0 :=
    fun k sa ↦ finiteProbMeasure_gridNode_compl_Icc_eq_zero hN hz.le (wseq k sa)
  have hstep_eq : ∀ k, ηseq (k + 1) = projDistBellmanOp zMin zMax N P c γ π (ηseq k) :=
    fun k ↦ funext fun sa ↦ (MeasureTheory.gridProjMeasure_def zMin zMax N _).symm
  have hstep_le : ∀ k : ℕ, supCramerDist (ηseq (k + 1)) (ηseq k) ≤
      Real.sqrt γ ^ k * supCramerDist (ηseq 1) (ηseq 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        have := hprob_seq (k + 1); have := hprob_seq k
        have hle := supCramerDist_projDistBellmanOp_le_of_compl_Icc_eq_zero hN hz P c hγ₀ π
          (hsupp_seq (k + 1)) (hsupp_seq k)
        rw [← hstep_eq (k + 1), ← hstep_eq k] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg γ)).trans_eq
          (by rw [pow_succ']; ring))
  obtain ⟨w_star, hw_star, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_setOf_forall_isWeightVec (S := S) (A := A) N).tendsto_subseq hw
  let η_star : S × A → Measure ℝ := fun sa ↦ MeasureTheory.finiteProbMeasure z (w_star sa)
  have hprob_star : ∀ sa, IsProbabilityMeasure (η_star sa) :=
    fun sa ↦ MeasureTheory.isProbabilityMeasure_finiteProbMeasure z (hw_star sa)
  have hsupp_star : ∀ sa, η_star sa (Icc zMin zMax)ᶜ = 0 :=
    fun sa ↦ finiteProbMeasure_gridNode_compl_Icc_eq_zero hN hz.le (w_star sa)
  have htend_η : Tendsto (fun n ↦ supCramerDist (ηseq (φ n)) η_star) atTop (𝓝 0) := by
    let g : (S × A → Fin N → ℝ) → ℝ := fun w ↦
      Real.sqrt (zMax - zMin) * ∑ sa : S × A, ∑ i : Fin N, |w sa i - w_star sa i|
    have hg_nn : ∀ w, 0 ≤ g w := fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hle_g : ∀ n, supCramerDist (ηseq (φ n)) η_star ≤ g (wseq (φ n)) := fun n ↦
      (supCramerDist_le_iff (hg_nn _)).2 fun sa ↦
        (cramerDist_finiteProbMeasure_gridNode_le hN hz (hw (φ n) sa) (hw_star sa)).trans
          (mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun sa' : S × A ↦ ∑ i : Fin N, |wseq (φ n) sa' i - w_star sa' i|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ sa))
            (Real.sqrt_nonneg _))
    have hg_cont : Continuous g := by fun_prop
    have hg0 : g w_star = 0 := by simp [g]
    exact squeeze_zero (fun _ ↦ supCramerDist_nonneg _ _) hle_g
      (by simpa [Function.comp_def, hg0] using (hg_cont.tendsto w_star).comp hφ_lim)
  have htend_step : Tendsto (fun n ↦ supCramerDist (ηseq (φ n + 1)) (ηseq (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ supCramerDist_nonneg _ _) (fun n ↦ hstep_le (φ n)) (by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg γ)
        (sqrt_lt_one_of_lt_one hγ₀ hγ₁)).comp hφ_mono.tendsto_atTop).mul_const _)
  have : ∀ sa, IsProbabilityMeasure (T η_star sa) :=
    isProbabilityMeasure_projDistBellmanOp hN hz P c γ π η_star
  have hsupp_Tstar : ∀ sa, T η_star sa (Icc zMin zMax)ᶜ = 0 :=
    projDistBellmanOp_compl_Icc_eq_zero hN hz.le P c γ π η_star
  have hub : ∀ n : ℕ, supCramerDist (T η_star) η_star ≤
      Real.sqrt γ * supCramerDist (ηseq (φ n)) η_star +
        supCramerDist (ηseq (φ n + 1)) (ηseq (φ n)) + supCramerDist (ηseq (φ n)) η_star :=
    fun n ↦ by
      have := hprob_seq (φ n + 1); have := hprob_seq (φ n)
      have h1 := supCramerDist_triangle_of_compl_Icc_eq_zero hsupp_Tstar
        (hsupp_seq (φ n + 1)) hsupp_star
      have h2 := supCramerDist_triangle_of_compl_Icc_eq_zero (hsupp_seq (φ n + 1))
        (hsupp_seq (φ n)) hsupp_star
      have h3 : supCramerDist (T η_star) (ηseq (φ n + 1)) ≤
          Real.sqrt γ * supCramerDist (ηseq (φ n)) η_star := by
        rw [hstep_eq (φ n), supCramerDist_comm (ηseq (φ n)) η_star]
        exact supCramerDist_projDistBellmanOp_le_of_compl_Icc_eq_zero hN hz P c hγ₀ π
          hsupp_star (hsupp_seq (φ n))
      linarith
  have hrhs_lim : Tendsto (fun n ↦ Real.sqrt γ * supCramerDist (ηseq (φ n)) η_star +
      supCramerDist (ηseq (φ n + 1)) (ηseq (φ n)) + supCramerDist (ηseq (φ n)) η_star)
      atTop (𝓝 0) := by
    simpa using ((htend_η.const_mul (Real.sqrt γ)).add htend_step).add htend_η
  exact ⟨η_star, hprob_star,
    fun sa ↦ finiteProbMeasure_gridNode_compl_range_eq_zero zMin zMax N (w_star sa),
    (supCramerDist_eq_zero_iff_of_compl_Icc_eq_zero hsupp_Tstar hsupp_star).1
      (le_antisymm (ge_of_tendsto' hrhs_lim hub) (supCramerDist_nonneg _ _))⟩

section GeneralProjFixedPoint
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Unique fixed point of `projDistBellmanOp zMin zMax N P c γ π` (`2 ≤ N`, `zMin < zMax`,
`0 ≤ γ < 1`), defaulting to `fun _ ↦ Measure.dirac zMin` outside that regime. -/
def projDistReturnLaw (zMin zMax : ℝ) (N : ℕ) (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) : S × A → Measure ℝ := by
  classical
  exact if h : 2 ≤ N ∧ zMin < zMax ∧ 0 ≤ γ ∧ γ < 1 then
    Classical.choose (exists_fixedPoint_projDistBellmanOp h.1 h.2.1 h.2.2.1 h.2.2.2 P c π)
  else fun _ ↦ Measure.dirac zMin
private lemma projDistReturnLaw_spec {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (P : S → A → PMF S) (c : S → A → ℝ) (π : S → PMF A) :
    (∀ sa, IsProbabilityMeasure (projDistReturnLaw zMin zMax N P c γ π sa)) ∧
    (∀ sa, projDistReturnLaw zMin zMax N P c γ π sa
      (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ = 0) ∧
    projDistBellmanOp zMin zMax N P c γ π
      (projDistReturnLaw zMin zMax N P c γ π) = projDistReturnLaw zMin zMax N P c γ π := by
  classical
  have hcond : 2 ≤ N ∧ zMin < zMax ∧ 0 ≤ γ ∧ γ < 1 := ⟨hN, hz, hγ₀, hγ₁⟩
  have heq : projDistReturnLaw zMin zMax N P c γ π =
      Classical.choose (exists_fixedPoint_projDistBellmanOp hN hz hγ₀ hγ₁ P c π) := by
    simp [projDistReturnLaw, hcond]
  rw [heq]; exact Classical.choose_spec (exists_fixedPoint_projDistBellmanOp hN hz hγ₀ hγ₁ P c π)

/-- `ProbabilityTheory.projDistReturnLaw` is a probability measure at every state-action pair. -/
theorem isProbabilityMeasure_projDistReturnLaw (zMin zMax : ℝ) (N : ℕ) (P : S → A → PMF S)
    (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A) (sa : S × A) :
    IsProbabilityMeasure (projDistReturnLaw zMin zMax N P c γ π sa) := by
  classical
  by_cases h : 2 ≤ N ∧ zMin < zMax ∧ 0 ≤ γ ∧ γ < 1
  · exact (projDistReturnLaw_spec h.1 h.2.1 h.2.2.1 h.2.2.2 P c π).1 sa
  · rw [projDistReturnLaw, dite_eq_right h]; infer_instance
/-- `ProbabilityTheory.projDistReturnLaw` is supported on `Set.range (gridNode zMin zMax N)`. -/
theorem projDistReturnLaw_compl_range_eq_zero {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (P : S → A → PMF S) (c : S → A → ℝ) (π : S → PMF A) (sa : S × A) :
    projDistReturnLaw zMin zMax N P c γ π sa
      (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ = 0 :=
  (projDistReturnLaw_spec hN hz hγ₀ hγ₁ P c π).2.1 sa
/-- `ProbabilityTheory.projDistReturnLaw` is supported on `Set.Icc zMin zMax`. -/
theorem projDistReturnLaw_compl_Icc_eq_zero {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (P : S → A → PMF S) (c : S → A → ℝ) (π : S → PMF A) (sa : S × A) :
    projDistReturnLaw zMin zMax N P c γ π sa (Icc zMin zMax)ᶜ = 0 :=
  measure_mono_null (t := (Set.range (MeasureTheory.gridNode zMin zMax N))ᶜ)
    (fun _ hx ⟨i, hi⟩ ↦ hx (hi ▸ MeasureTheory.gridNode_mem_Icc hN hz.le i))
    (projDistReturnLaw_compl_range_eq_zero hN hz hγ₀ hγ₁ P c π sa)
/-- **Categorical projected fixed-point identity** (`2 ≤ N`, `zMin < zMax`, `0 ≤ γ < 1`). -/
theorem projDistBellmanOp_projDistReturnLaw {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (P : S → A → PMF S) (c : S → A → ℝ) (π : S → PMF A) :
    projDistBellmanOp zMin zMax N P c γ π
      (projDistReturnLaw zMin zMax N P c γ π) = projDistReturnLaw zMin zMax N P c γ π :=
  (projDistReturnLaw_spec hN hz hγ₀ hγ₁ P c π).2.2

/-- **Uniqueness of `ProbabilityTheory.projDistReturnLaw`** among probability-measure fixed points
of `ProbabilityTheory.projDistBellmanOp`. -/
theorem projDistReturnLaw_unique {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (P : S → A → PMF S) (c : S → A → ℝ) (π : S → PMF A)
    {ν : S × A → Measure ℝ} [∀ sa, IsProbabilityMeasure (ν sa)]
    (hfix : projDistBellmanOp zMin zMax N P c γ π ν = ν) :
    ν = projDistReturnLaw zMin zMax N P c γ π := by
  set η_N := projDistReturnLaw zMin zMax N P c γ π
  have := isProbabilityMeasure_projDistReturnLaw zMin zMax N P c γ π
  have hν_supp : ∀ sa, ν sa (Icc zMin zMax)ᶜ = 0 := fun sa ↦ by
    rw [← hfix]; exact projDistBellmanOp_compl_Icc_eq_zero hN hz.le P c γ π ν sa
  have hη_supp := projDistReturnLaw_compl_Icc_eq_zero hN hz hγ₀ hγ₁ P c π
  have hfixN : projDistBellmanOp zMin zMax N P c γ π η_N = η_N :=
    projDistBellmanOp_projDistReturnLaw hN hz hγ₀ hγ₁ P c π
  have hle : supCramerDist ν η_N ≤ Real.sqrt γ * supCramerDist ν η_N := by
    conv_lhs => rw [← hfix, ← hfixN]
    exact supCramerDist_projDistBellmanOp_le_of_compl_Icc_eq_zero hN hz P c hγ₀ π hν_supp hη_supp
  exact (supCramerDist_eq_zero_iff_of_compl_Icc_eq_zero hν_supp hη_supp).1
    (by nlinarith [supCramerDist_nonneg ν η_N, sqrt_lt_one_of_lt_one hγ₀ hγ₁])
private lemma isProbabilityMeasure_iterate_projDistBellmanOp {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] :
    ∀ (k : ℕ) (sa : S × A),
      IsProbabilityMeasure (((projDistBellmanOp zMin zMax N P c γ π)^[k] η) sa)
  | 0, sa => by rw [Function.iterate_zero_apply]; infer_instance
  | k + 1, sa => by
      have := isProbabilityMeasure_iterate_projDistBellmanOp hN hz P c γ π η k
      rw [Function.iterate_succ_apply']
      exact isProbabilityMeasure_projDistBellmanOp hN hz P c γ π _ sa

/-- Geometric iterate convergence of `projDistBellmanOp` toward `projDistReturnLaw`. -/
theorem supCramerDist_iterate_projDistBellmanOp_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (P : S → A → PMF S) (c : S → A → ℝ) (π : S → PMF A)
    {η : S × A → Measure ℝ} [∀ sa, IsProbabilityMeasure (η sa)]
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η sa) x - cdf (projDistReturnLaw zMin zMax N P c γ π sa) x) ^ 2)) (k : ℕ) :
    supCramerDist ((projDistBellmanOp zMin zMax N P c γ π)^[k] η)
      (projDistReturnLaw zMin zMax N P c γ π) ≤
      Real.sqrt γ ^ k * supCramerDist η (projDistReturnLaw zMin zMax N P c γ π) := by
  set T := projDistBellmanOp zMin zMax N P c γ π
  set η_N := projDistReturnLaw zMin zMax N P c γ π
  have := isProbabilityMeasure_projDistReturnLaw zMin zMax N P c γ π
  have hη_supp := projDistReturnLaw_compl_Icc_eq_zero hN hz hγ₀ hγ₁ P c π
  have hfix : T η_N = η_N := projDistBellmanOp_projDistReturnLaw hN hz hγ₀ hγ₁ P c π
  induction k with
  | zero => simp
  | succ k ih =>
      have := isProbabilityMeasure_iterate_projDistBellmanOp hN hz P c γ π η k
      have hint_k : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (T^[k] η sa) x - cdf (η_N sa) x) ^ 2) := by
        cases k with
        | zero => exact hint
        | succ m =>
            intro sa
            refine MeasureTheory.integrable_cdf_sub_sq_of_compl_Icc_eq_zero ?_ (hη_supp sa)
            rw [Function.iterate_succ_apply']
            exact projDistBellmanOp_compl_Icc_eq_zero hN hz.le P c γ π (T^[m] η) sa
      conv_lhs => rw [Function.iterate_succ_apply' T k η, ← hfix]
      exact (supCramerDist_projDistBellmanOp_le hN hz P c hγ₀ π hint_k).trans
        ((mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg γ)).trans_eq (by rw [pow_succ']; ring))
end GeneralProjFixedPoint

section RowlandErrorBound

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- **Rowland et al. categorical distributional Bellman approximation bound (supremum form).** -/
theorem projDistReturnLaw_supCramerDistSq_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (hsupp : ∀ sa, distReturnLaw P c γ π sa (Icc zMin zMax)ᶜ = 0) :
    supCramerDist (distReturnLaw P c γ π) (projDistReturnLaw zMin zMax N P c γ π) ^ 2 ≤
      (zMax - zMin) / (4 * (1 - γ) * (N - 1 : ℝ)) := by
  set η := distReturnLaw P c γ π
  set η_N := projDistReturnLaw zMin zMax N P c γ π
  have := isProbabilityMeasure_distReturnLaw P c hγ₀ hγ₁ π
  have := isProbabilityMeasure_projDistReturnLaw zMin zMax N P c γ π
  have hηN_range := projDistReturnLaw_compl_range_eq_zero hN hz hγ₀ hγ₁ P c π
  have hηN_Icc := projDistReturnLaw_compl_Icc_eq_zero hN hz hγ₀ hγ₁ P c π
  set R : ℝ := MeasureTheory.gridSpacing zMin zMax N / 4 + γ * supCramerDist η η_N ^ 2 with hR_def
  have hR_nn : 0 ≤ R := add_nonneg
    (div_nonneg (MeasureTheory.gridSpacing_pos hN hz).le (by norm_num))
    (mul_nonneg hγ₀ (sq_nonneg _))
  have hcoord : ∀ sa : S × A,
      MeasureTheory.cramerDist (η sa) (η_N sa) ≤ Real.sqrt R := fun sa ↦ by
    have hpyth := MeasureTheory.cramerDistSq_gridProjMeasure_add_eq hN hz
      (hsupp sa) (hηN_range sa)
    have hproj_le : MeasureTheory.cramerDist
        (MeasureTheory.gridProjMeasure zMin zMax N (η sa)) (η_N sa) ≤
        Real.sqrt γ * supCramerDist η η_N := by
      rw [show MeasureTheory.gridProjMeasure zMin zMax N (η sa) =
          projDistBellmanOp zMin zMax N P c γ π η sa by
          rw [projDistBellmanOp_apply, distBellmanOp_distReturnLaw P c hγ₀ hγ₁ π],
        show η_N sa = projDistBellmanOp zMin zMax N P c γ π η_N sa from
          congrFun (projDistBellmanOp_projDistReturnLaw hN hz hγ₀ hγ₁ P c π).symm sa]
      exact (cramerDist_le_supCramerDist _ _ sa).trans
        (supCramerDist_projDistBellmanOp_le_of_compl_Icc_eq_zero hN hz P c hγ₀ π hsupp hηN_Icc)
    have hsq1 : MeasureTheory.cramerDistSq
        (MeasureTheory.gridProjMeasure zMin zMax N (η sa)) (η_N sa) ≤
        γ * supCramerDist η η_N ^ 2 := by
      have hpow := pow_le_pow_left₀ (MeasureTheory.cramerDist_nonneg _ _) hproj_le 2
      rwa [MeasureTheory.cramerDist_def,
        Real.sq_sqrt (MeasureTheory.cramerDistSq_nonneg _ _), mul_pow, Real.sq_sqrt hγ₀] at hpow
    have hsq2 := MeasureTheory.cramerDistSq_gridProjMeasure_le hN hz (hsupp sa)
    rw [MeasureTheory.cramerDist_def]; exact Real.sqrt_le_sqrt (by linarith [hR_def])
  have hsup_sq : supCramerDist η η_N ^ 2 ≤ R := by
    have hpow := pow_le_pow_left₀ (supCramerDist_nonneg η η_N)
      ((supCramerDist_le_iff (Real.sqrt_nonneg R)).2 hcoord) 2
    rwa [Real.sq_sqrt hR_nn] at hpow
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  have hN1 : 0 < (N - 1 : ℝ) := by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hlin : (1 - γ) * supCramerDist η η_N ^ 2 ≤ (zMax - zMin) / (N - 1 : ℝ) / 4 := by
    rw [← MeasureTheory.gridSpacing_def]; linarith [hR_def]
  rw [le_div_iff₀ (by positivity : 0 < 4 * (1 - γ) * (N - 1 : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 4 * (N - 1 : ℝ))
  have hrhs : 4 * (N - 1 : ℝ) * ((zMax - zMin) / (N - 1 : ℝ) / 4) = zMax - zMin := by
    field_simp [hN1.ne']
  linarith

/-- **Rowland et al. pointwise squared Cramér approximation bound** at each `sa : S × A`. -/
theorem projDistReturnLaw_cramerDistSq_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (hsupp : ∀ sa, distReturnLaw P c γ π sa (Icc zMin zMax)ᶜ = 0) (sa : S × A) :
    MeasureTheory.cramerDistSq (distReturnLaw P c γ π sa)
      (projDistReturnLaw zMin zMax N P c γ π sa) ≤
      (zMax - zMin) / (4 * (1 - γ) * (N - 1 : ℝ)) := by
  have hle := pow_le_pow_left₀ (MeasureTheory.cramerDist_nonneg _ _)
    (cramerDist_le_supCramerDist (distReturnLaw P c γ π)
      (projDistReturnLaw zMin zMax N P c γ π) sa) 2
  rw [MeasureTheory.cramerDist_def, Real.sq_sqrt (MeasureTheory.cramerDistSq_nonneg _ _)] at hle
  exact hle.trans (projDistReturnLaw_supCramerDistSq_le hN hz P c hγ₀ hγ₁ π hsupp)

/-- Categorical distributional Bellman error bound directly from stage-cost bounds. -/
theorem projDistReturnLaw_supCramerDistSq_le_of_cost_bounds {zMin zMax cMin cMax : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (P : S → A → PMF S) {c : S → A → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hc_lo : ∀ s a, cMin ≤ c s a) (hc_hi : ∀ s a, c s a ≤ cMax)
    (hz_lo : zMin ≤ cMin / (1 - γ)) (hz_hi : cMax / (1 - γ) ≤ zMax) (π : S → PMF A) :
    supCramerDist (distReturnLaw P c γ π) (projDistReturnLaw zMin zMax N P c γ π) ^ 2 ≤
      (zMax - zMin) / (4 * (1 - γ) * (N - 1 : ℝ)) :=
  projDistReturnLaw_supCramerDistSq_le hN hz P c hγ₀ hγ₁ π
    (distReturnLaw_compl_Icc_eq_zero P hγ₀ hγ₁ hc_lo hc_hi hz_lo hz_hi π)

end RowlandErrorBound

end ProjectedFixedPoint

/-! ### 6. Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: strict contraction of `projDistBellmanOp` in `supCramerDist`
on distinct Dirac return-law families. -/
theorem finTwo_supCramerDist_projDistBellmanOp_lt :
    let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
    let c : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1 / 2
    let π : Fin 2 → PMF (Fin 2) := fun s ↦ PMF.pure s
    let η₁ : Fin 2 × Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let η₂ : Fin 2 × Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 1
    supCramerDist (projDistBellmanOp 0 1 3 P c (1 / 2) π η₁)
      (projDistBellmanOp 0 1 3 P c (1 / 2) π η₂) < supCramerDist η₁ η₂ := by
  intro P c π η₁ η₂
  have h1 : supCramerDist η₁ η₂ = 1 := by
    rw [supCramerDist_eq_sup']
    refine le_antisymm
      (Finset.sup'_le _ _ fun _ _ ↦ MeasureTheory.cramerDist_dirac_zero_one.le)
      (MeasureTheory.cramerDist_dirac_zero_one.symm.trans_le
        (Finset.le_sup' (fun sa : Fin 2 × Fin 2 ↦ MeasureTheory.cramerDist (η₁ sa) (η₂ sa))
          (Finset.mem_univ (0, 0))))
  have hle := supCramerDist_projDistBellmanOp_le_of_compl_Icc_eq_zero
    (a := 0) (b := 1) (by decide : 2 ≤ 3) zero_lt_one P c (by norm_num : (0 : ℝ) ≤ 1 / 2) π
    (η := η₁) (ν := η₂) (fun _ ↦ by simp [η₁]) (fun _ ↦ by simp [η₂])
  have hsqrt := sqrt_lt_one_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [h1, mul_one] at hle; linarith

/-- Non-vacuity witness on `Fin 2`: non-constant `distReturnLaw`, exact and projected fixed-point
equations, and categorical Cramér error bound `≤ 1 / 6` on `[0, 1]` with `N = 3`, `γ = 1 / 4`. -/
theorem finTwo_projDistReturnLaw_cramerDistSq_le :
    let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
    let c : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1 / 2
    let π : Fin 2 → PMF (Fin 2) := fun s ↦ PMF.pure s
    c 0 0 ≠ c 0 1 ∧
      distReturnLaw P c (1 / 4) π (0, 0) ≠ distReturnLaw P c (1 / 4) π (1, 1) ∧
      distBellmanOp P c (1 / 4) π (distReturnLaw P c (1 / 4) π) =
        distReturnLaw P c (1 / 4) π ∧
      projDistBellmanOp 0 1 3 P c (1 / 4) π (projDistReturnLaw 0 1 3 P c (1 / 4) π) =
        projDistReturnLaw 0 1 3 P c (1 / 4) π ∧
      supCramerDist (distReturnLaw P c (1 / 4) π)
        (projDistReturnLaw 0 1 3 P c (1 / 4) π) ^ 2 ≤ 1 / 6 := by
  intro P c π
  have hγ₀ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hγ₁ : (1 / 4 : ℝ) < 1 := by norm_num
  have hc_lo : ∀ s a, (0 : ℝ) ≤ c s a := fun _ a ↦ by simp only [c]; split_ifs <;> norm_num
  have hc_hi : ∀ s a, c s a ≤ 1 / 2 := fun _ a ↦ by simp only [c]; split_ifs <;> norm_num
  have hne : distReturnLaw P c (1 / 4) π (0, 0) ≠ distReturnLaw P c (1 / 4) π (1, 1) := by
    let μ := distReturnLaw P c (1 / 4) π (0, 0)
    intro heq; have := isProbabilityMeasure_distReturnLaw P c hγ₀ hγ₁ π (0, 0)
    have h0 : μ (Icc (0 : ℝ) (1 / 6))ᶜ = 0 := distReturnLaw_compl_Icc_of_stage P hγ₀ hγ₁
      hc_lo hc_hi π (0, 0) (by norm_num [c]) (by norm_num [c])
    have h1 : μ (Icc (1 / 2 : ℝ) 1)ᶜ = 0 := by
      change distReturnLaw P c (1 / 4) π (0, 0) _ = 0; rw [heq]
      exact distReturnLaw_compl_Icc_of_stage P hγ₀ hγ₁ hc_lo hc_hi π (1, 1)
        (by norm_num [c]) (by norm_num [c])
    have huniv : (univ : Set ℝ) ⊆ (Icc (0 : ℝ) (1 / 6))ᶜ ∪ (Icc (1 / 2 : ℝ) 1)ᶜ := fun x _ ↦
      if hx : x ≤ 1 / 6 then Or.inr fun h ↦ by linarith [h.1] else Or.inl fun h ↦ hx h.2
    have hle0 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
        _ ≤ μ ((Icc (0 : ℝ) (1 / 6))ᶜ ∪ (Icc (1 / 2 : ℝ) 1)ᶜ) := measure_mono huniv
        _ ≤ μ (Icc (0 : ℝ) (1 / 6))ᶜ + μ (Icc (1 / 2 : ℝ) 1)ᶜ := measure_union_le _ _
        _ = 0 := by rw [h0, h1, add_zero]
    exact one_ne_zero (le_antisymm hle0 zero_le)
  refine ⟨by simp [c], hne, distBellmanOp_distReturnLaw P c hγ₀ hγ₁ π,
    projDistBellmanOp_projDistReturnLaw (by decide) zero_lt_one hγ₀ hγ₁ P c π, ?_⟩
  exact (projDistReturnLaw_supCramerDistSq_le_of_cost_bounds (cMin := 0) (cMax := 1 / 2)
    (by decide : 2 ≤ 3) zero_lt_one P hγ₀ hγ₁ hc_lo hc_hi (by norm_num) (by norm_num) π).trans_eq
    (by norm_num)

end Witnesses

end

end

end ProbabilityTheory
