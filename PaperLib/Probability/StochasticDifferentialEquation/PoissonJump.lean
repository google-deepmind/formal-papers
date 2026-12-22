module

public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.Poisson.Characterization
import TauCeti.Probability.Process.Poisson.Simplicity

/-!
# Filtered Poisson Processes and Jump Decompositions

This module provides the foundational building blocks for stochastic differential equations driven
by independent families of filtered Poisson counting processes (for global time-dependent
Lipschitz ODE flows, see `ODE.nonautonomousSolution` in `TauCeti.Analysis.ODE.Nonautonomous`):

1. **Filtered Poisson processes and independent multi-channel families**
   (`ProbabilityTheory.IsFilteredPoissonProcess`, `ProbabilityTheory.IsFilteredIndepPoisson`):
   adapted right-continuous nondecreasing natural-valued counting processes with independent
   stationary Poisson increments $\mathrm{Po}(r_k(t - s))$ relative to the filtration history,
   canonical realization `ProbabilityTheory.piPoissonCountingProcess` on the infinite product
   space `ProbabilityTheory.piUnitExpSeqLaw`, and almost-sure unit-jump and non-simultaneous-jump
   sample-path regularity (`ProbabilityTheory.ae_isSimpleDisjointCounting`).
2. **Hitting-time jump decomposition** (`ProbabilityTheory.jumpTimeSeq`):
   canonical hitting-time sequence $\tau_{T, j} = \inf(\{s \in [t_0, T] \mid M(t_0) + j \le M(s)\}
   \cup \{T\})$ decomposing a right-continuous nondecreasing $\mathbb{N}$-valued path into finitely
   many constant segments on $[t_0, T]$.

## Main declarations

* `ProbabilityTheory.IsFilteredPoissonProcess`, `ProbabilityTheory.isFilteredPoissonProcess_iff`,
  `ProbabilityTheory.IsFilteredIndepPoisson`, `ProbabilityTheory.isFilteredIndepPoisson_iff`.
* `ProbabilityTheory.piUnitExpSeqLaw`, `ProbabilityTheory.piPoissonCountingProcess`,
  `ProbabilityTheory.piPoissonFiltration`,
  `ProbabilityTheory.isFilteredIndepPoisson_piPoissonCountingProcess`.
* `ProbabilityTheory.IsSimpleDisjointCounting`, `ProbabilityTheory.isSimpleDisjointCounting_def`,
  `ProbabilityTheory.isSimpleDisjointCounting_iff`,
  `ProbabilityTheory.ae_isSimpleDisjointCounting`.
* `ProbabilityTheory.jumpTimeSeq`.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Filtered Poisson processes and independent multi-channel families -/

section FilteredPoisson

/-- A natural-valued stochastic process $N : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{N}$ on a
filtered probability space $(\Omega, \mathcal{F}, P)$ is an $\{\mathcal{F}_t\}$-Poisson counting
process with rate $r \in \mathbb{R}_{\ge 0}$ if $N$ is $\{\mathcal{F}_t\}$-adapted, starts at
$0$, has nondecreasing right-continuous paths almost surely, and for all $0 \le s \le t$ the
increment $N_t - N_s$ is independent of $\mathcal{F}_s$ with law $\mathrm{Po}(r(t - s))$. -/
def IsFilteredPoissonProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) : Prop :=
  Adapted ℱ N ∧
    (∀ᵐ ω ∂P, N 0 ω = 0) ∧
    (∀ᵐ ω ∂P, Monotone (fun t ↦ N t ω)) ∧
    (∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N t ω)) ∧
    (∀ s t, s ≤ t →
      Indep (ℱ s) (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) P) ∧
    (∀ s t, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P)

/-- Unfolding characterization of `ProbabilityTheory.IsFilteredPoissonProcess`. -/
@[simp, grind =]
theorem isFilteredPoissonProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) :
    IsFilteredPoissonProcess ℱ P N r ↔
      Adapted ℱ N ∧
        (∀ᵐ ω ∂P, N 0 ω = 0) ∧
        (∀ᵐ ω ∂P, Monotone (fun t ↦ N t ω)) ∧
        (∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N t ω)) ∧
        (∀ s t, s ≤ t →
          Indep (ℱ s) (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) P) ∧
        (∀ s t, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P) :=
  Iff.rfl

/-- An $\{\mathcal{F}_t\}$-Poisson counting process is $\{\mathcal{F}_t\}$-adapted. -/
theorem IsFilteredPoissonProcess.adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsFilteredPoissonProcess ℱ P N r) : Adapted ℱ N :=
  h.1

/-- An $\{\mathcal{F}_t\}$-Poisson counting process vanishes almost surely at time $t = 0$. -/
theorem IsFilteredPoissonProcess.zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsFilteredPoissonProcess ℱ P N r) : ∀ᵐ ω ∂P, N 0 ω = 0 :=
  h.2.1

/-- An $\{\mathcal{F}_t\}$-Poisson counting process has nondecreasing sample paths almost surely. -/
theorem IsFilteredPoissonProcess.mono_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsFilteredPoissonProcess ℱ P N r) : ∀ᵐ ω ∂P, Monotone (fun t ↦ N t ω) :=
  h.2.2.1

/-- An $\{\mathcal{F}_t\}$-Poisson counting process has right-continuous sample paths almost
surely. -/
theorem IsFilteredPoissonProcess.rightContinuous_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsFilteredPoissonProcess ℱ P N r) : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N t ω) :=
  h.2.2.2.1

/-- An $\{\mathcal{F}_t\}$-Poisson counting process has increments $N_t - N_s$ independent of
$\mathcal{F}_s$ for $s \le t$. -/
theorem IsFilteredPoissonProcess.indep_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsFilteredPoissonProcess ℱ P N r) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (ℱ s) (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) P :=
  h.2.2.2.2.1 s t hst

/-- An $\{\mathcal{F}_t\}$-Poisson counting process has increments $N_t - N_s$ distributed as
$\mathrm{Po}(r(t - s))$ for $s \le t$. -/
theorem IsFilteredPoissonProcess.hasLaw_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsFilteredPoissonProcess ℱ P N r) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P :=
  h.2.2.2.2.2 s t hst

/-- Almost every sample path of an $\{\mathcal{F}_t\}$-Poisson counting process has only unit
jumps from the left at all positive times. -/
theorem IsFilteredPoissonProcess.ae_unit_jumps {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsFilteredPoissonProcess ℱ P N r) :
    ∀ᵐ ω ∂P, ∀ t > (0 : ℝ≥0), ∃ s < t, N t ω ≤ N s ω + 1 := by
  have hstat : ∀ s h' : ℝ≥0,
      IdentDistrib (fun ω ↦ N (s + h') ω - N s ω) (fun ω ↦ N h' ω - N 0 ω) P P := by
    intro s h'
    have h1 := h.hasLaw_sub (s := s) (t := s + h') le_self_add
    have h2 := h.hasLaw_sub (s := 0) (t := h') bot_le
    rw [add_tsub_cancel_left] at h1
    rw [tsub_zero] at h2
    exact h1.identDistrib h2
  have hmarg : ∀ t : ℝ≥0, HasLaw (fun ω ↦ N t ω - N 0 ω) (poissonMeasure (r * t)) P := by
    intro t
    have ht := h.hasLaw_sub (s := 0) (t := t) bot_le
    rwa [tsub_zero] at ht
  have hlim := (TauCeti.Probability.tendsto_small_time_of_hasLaw_poissonMeasure r hmarg).2
  have hsmall : (fun h' : ℝ≥0 ↦ P.real {ω | 2 ≤ N h' ω - N 0 ω}) =o[𝓝[>] 0]
      (fun h' : ℝ≥0 ↦ (h' : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ?_]
    · simpa using hlim
    · filter_upwards [self_mem_nhdsWithin] with h' hh' hzero
      exact absurd (NNReal.coe_eq_zero.mp hzero) (ne_of_gt hh')
  exact TauCeti.Probability.ae_count_le_add_one_of_small_time h.mono_ae hstat hsmall

/-- A family $(N_k)_{k \in \kappa}$ of counting processes on a filtered probability space
$(\Omega, \mathcal{F}, P)$ is a joint $\{\mathcal{F}_t\}$-independent family of Poisson counting
processes with rates $(r_k)_{k \in \kappa}$ if each $N_k$ is an $\{\mathcal{F}_t\}$-Poisson
counting process of rate $r_k$ and for all $s \le t$ the increments
$(N_k(t) - N_k(s))_{k \in \kappa}$ are mutually independent and jointly independent of
$\mathcal{F}_s$. -/
def IsFilteredIndepPoisson {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N : κ → ℝ≥0 → Ω → ℕ) (r : κ → ℝ≥0) : Prop :=
  (∀ k, IsFilteredPoissonProcess ℱ P (N k) (r k)) ∧
    (∀ s t, s ≤ t → iIndepFun (fun k ω ↦ N k t ω - N k s ω) P) ∧
    (∀ s t, s ≤ t →
      Indep (ℱ s) (MeasurableSpace.comap (fun ω k ↦ N k t ω - N k s ω) inferInstance) P)

/-- Unfolding characterization of `ProbabilityTheory.IsFilteredIndepPoisson`. -/
@[simp, grind =]
theorem isFilteredIndepPoisson_iff {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N : κ → ℝ≥0 → Ω → ℕ) (r : κ → ℝ≥0) :
    IsFilteredIndepPoisson ℱ P N r ↔
      (∀ k, IsFilteredPoissonProcess ℱ P (N k) (r k)) ∧
        (∀ s t, s ≤ t → iIndepFun (fun k ω ↦ N k t ω - N k s ω) P) ∧
        (∀ s t, s ≤ t →
          Indep (ℱ s) (MeasurableSpace.comap (fun ω k ↦ N k t ω - N k s ω) inferInstance) P) :=
  Iff.rfl

/-- Every coordinate process $N_k$ in an independent filtered Poisson family is an
$\{\mathcal{F}_t\}$-Poisson counting process with rate $r_k$. -/
theorem IsFilteredIndepPoisson.coord {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (h : IsFilteredIndepPoisson ℱ P N r) (k : κ) :
    IsFilteredPoissonProcess ℱ P (N k) (r k) :=
  h.1 k

/-- Across channels $k \in \kappa$, the increments $(N_k(t) - N_k(s))_{k \in \kappa}$ are mutually
independent for $s \le t$. -/
theorem IsFilteredIndepPoisson.iIndepFun_sub {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (h : IsFilteredIndepPoisson ℱ P N r) {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun k ω ↦ N k t ω - N k s ω) P :=
  h.2.1 s t hst

/-- For $s \le t$, the joint increment vector $\omega \mapsto (N_k(t, \omega) - N_k(s, \omega))_k$
is independent of $\mathcal{F}_s$. -/
theorem IsFilteredIndepPoisson.indep_sub {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (h : IsFilteredIndepPoisson ℱ P N r) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (ℱ s) (MeasurableSpace.comap (fun ω k ↦ N k t ω - N k s ω) inferInstance) P :=
  h.2.2 s t hst

/-- A single $\{\mathcal{F}_t\}$-Poisson process yields a `Unit`-indexed independent family. -/
theorem IsFilteredPoissonProcess.isFilteredIndepPoisson {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (h : IsFilteredPoissonProcess ℱ P N r) :
    IsFilteredIndepPoisson ℱ P (fun _ : Unit ↦ N) (fun _ : Unit ↦ r) := by
  refine ⟨fun _ ↦ h, fun s t hst ↦ ProbabilityTheory.iIndepFun.of_subsingleton,
    fun s t hst ↦ ?_⟩
  have hind := h.indep_sub hst
  have hle : MeasurableSpace.comap (fun ω (_ : Unit) ↦ N t ω - N s ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance :=
    MeasurableSpace.comap_le_comap_of_eq_comp _
      (measurable_pi_iff.mpr fun _ ↦ measurable_id) rfl
  exact indep_of_indep_of_le_right hind hle

/-- Canonical product probability measure $\mathrm{Exp}_+(1)^{\otimes (\kappa \times \mathbb{N})}$
on channel-indexed sequences of inter-arrival times
$(\kappa \times \mathbb{N}) \to \mathbb{R}_{\ge 0}$. -/
def piUnitExpSeqLaw (κ : Type*) : Measure ((κ × ℕ) → ℝ≥0) :=
  Measure.infinitePi fun _ : κ × ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1

/-- Defining equation for `ProbabilityTheory.piUnitExpSeqLaw`. -/
theorem piUnitExpSeqLaw_def (κ : Type*) :
    piUnitExpSeqLaw κ =
      Measure.infinitePi fun _ : κ × ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1 := by
  unfold piUnitExpSeqLaw
  rfl

/-- `ProbabilityTheory.piUnitExpSeqLaw κ` is a probability measure. -/
instance isProbabilityMeasure_piUnitExpSeqLaw (κ : Type*) :
    IsProbabilityMeasure (piUnitExpSeqLaw κ) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rw [piUnitExpSeqLaw_def]
  infer_instance

private def piCoordSlice {κ : Type*} (k : κ) (ω : (κ × ℕ) → ℝ≥0) : ℕ → ℝ≥0 :=
  fun n ↦ ω (k, n)

private lemma measurable_piCoordSlice {κ : Type*} (k : κ) :
    Measurable (piCoordSlice (κ := κ) k) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (k, n)

private lemma hasLaw_piCoordSlice {κ : Type*} (k : κ) :
    HasLaw (piCoordSlice (κ := κ) k) unitExpSeqLaw (piUnitExpSeqLaw κ) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  refine ⟨(measurable_piCoordSlice k).aemeasurable, ?_⟩
  rw [piUnitExpSeqLaw_def, unitExpSeqLaw_def]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (fun a b hab ↦ (Prod.mk.inj hab).2)

private lemma comap_piCoordSlice_eq_iSup {κ : Type*} (k : κ) :
    MeasurableSpace.comap (piCoordSlice (κ := κ) k) inferInstance =
      ⨆ p ∈ ({k} : Set κ) ×ˢ (Set.univ : Set ℕ),
        MeasurableSpace.comap (fun ω : (κ × ℕ) → ℝ≥0 ↦ ω p) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun ⟨k', n'⟩ hp ↦ ?_)
  · rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (k, n) ⟨Set.mem_singleton k, Set.mem_univ n⟩ le_rfl
  · obtain ⟨rfl, _⟩ := hp
    refine le_iSup_of_le n' ?_
    rw [MeasurableSpace.comap_comp]
    rfl

private lemma iIndepFun_piCoordSlice {κ : Type*} :
    iIndepFun (piCoordSlice (κ := κ)) (piUnitExpSeqLaw κ) := by
  classical
  let _ : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have heval : iIndepFun (fun p (ω : (κ × ℕ) → ℝ≥0) ↦ ω p) (piUnitExpSeqLaw κ) :=
    TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : κ × ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1)
  rw [iIndepFun_iff_iIndep]
  simp_rw [comap_piCoordSlice_eq_iSup]
  rw [iIndep_iff]
  intro s f hf
  let m₀ : κ × ℕ → MeasurableSpace ((κ × ℕ) → ℝ≥0) := fun p ↦
    MeasurableSpace.comap (fun ω : (κ × ℕ) → ℝ≥0 ↦ ω p) inferInstance
  have hm₀_ind : iIndep m₀ (piUnitExpSeqLaw κ) := heval.iIndep
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s' ha ih =>
    have ha_disj : Disjoint (({a} : Set κ) ×ˢ (Set.univ : Set ℕ))
        (⋃ j ∈ (s' : Set κ), ({j} : Set κ) ×ˢ (Set.univ : Set ℕ)) := by
      rw [Set.disjoint_left]
      rintro ⟨k, n⟩ ⟨hka, _⟩ hU
      rw [Set.mem_iUnion₂] at hU
      obtain ⟨j, hj, hkj, _⟩ := hU
      rw [Set.mem_singleton_iff] at hka hkj
      subst hka
      exact ha (hkj ▸ hj)
    have hind_pair := indep_iSup_of_disjoint
      (fun p ↦ (measurable_pi_apply p).comap_le) hm₀_ind ha_disj
    have hfa : MeasurableSet[⨆ p ∈ ({a} : Set κ) ×ˢ (Set.univ : Set ℕ), m₀ p] (f a) :=
      hf a (Finset.mem_insert_self a s')
    have hfs'_meas : ∀ j ∈ s',
        MeasurableSet[⨆ p ∈ (⋃ i ∈ (s' : Set κ), ({i} : Set κ) ×ˢ (Set.univ : Set ℕ)), m₀ p]
          (f j) := by
      intro j hj
      have hj' := hf j (Finset.mem_insert_of_mem hj)
      have hle_sup : (⨆ p ∈ ({j} : Set κ) ×ˢ (Set.univ : Set ℕ), m₀ p) ≤
          ⨆ p ∈ (⋃ i ∈ (s' : Set κ), ({i} : Set κ) ×ˢ (Set.univ : Set ℕ)), m₀ p :=
        iSup₂_le fun p hp ↦ le_iSup₂_of_le p (Set.mem_biUnion hj hp) le_rfl
      exact hle_sup _ hj'
    have hfs' : MeasurableSet[⨆ p ∈ (⋃ i ∈ (s' : Set κ), ({i} : Set κ) ×ˢ (Set.univ : Set ℕ)), m₀ p]
        (⋂ j ∈ s', f j) :=
      Finset.measurableSet_biInter s' hfs'_meas
    have hprod := (Indep_iff _ _ _).mp hind_pair (f a) (⋂ j ∈ s', f j) hfa hfs'
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hprod,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Canonical independent family of rate-$r_k$ càdlàg Poisson counting processes on
$(\kappa \times \mathbb{N}) \to \mathbb{R}_{\ge 0}$. -/
def piPoissonCountingProcess {κ : Type*} (r : κ → ℝ≥0) (k : κ) (t : ℝ≥0)
    (ω : (κ × ℕ) → ℝ≥0) : ℕ :=
  poissonCountingProcess (r k) t (piCoordSlice k ω)

/-- Pointwise evaluation of `ProbabilityTheory.piPoissonCountingProcess`. -/
@[simp, grind =]
theorem piPoissonCountingProcess_apply {κ : Type*} (r : κ → ℝ≥0) (k : κ) (t : ℝ≥0)
    (ω : (κ × ℕ) → ℝ≥0) :
    piPoissonCountingProcess r k t ω = poissonCountingProcess (r k) t (fun n ↦ ω (k, n)) := (rfl)

private lemma stronglyMeasurable_piPoissonCountingProcess {κ : Type*} [Countable κ]
    (r : κ → ℝ≥0) (t : ℝ≥0) :
    StronglyMeasurable (fun ω (k : κ) ↦ piPoissonCountingProcess r k t ω) :=
  (measurable_pi_iff.mpr fun k ↦
    (measurable_poissonCountingProcess (r k) t).comp (measurable_piCoordSlice k)).stronglyMeasurable

/-- Canonical natural filtration generated by `ProbabilityTheory.piPoissonCountingProcess r`. -/
def piPoissonFiltration {κ : Type*} [Countable κ] (r : κ → ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ((κ × ℕ) → ℝ≥0)) :=
  Filtration.natural (fun t ω (k : κ) ↦ piPoissonCountingProcess r k t ω)
    (stronglyMeasurable_piPoissonCountingProcess r)

private lemma piPoissonFiltration_le_iSup_comap {κ : Type*} [Countable κ]
    (r : κ → ℝ≥0) (s : ℝ≥0) :
    piPoissonFiltration r s ≤
      ⨆ k : κ, MeasurableSpace.comap
        (fun ω : (κ × ℕ) → ℝ≥0 ↦ fun u : Set.Iic s ↦ piPoissonCountingProcess r k u.val ω)
        inferInstance := by
  rw [piPoissonFiltration, Filtration.natural_eq_comap, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun u ↦ ?_
  rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun k ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine le_iSup_of_le k ?_
  exact MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_pi_apply u) rfl

private lemma indep_comap_of_indepFun_piCoordSlice {κ α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {X : (ℕ → ℝ≥0) → α} {Y : (ℕ → ℝ≥0) → β} (k : κ)
    (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y unitExpSeqLaw) :
    Indep (MeasurableSpace.comap (fun ω : (κ × ℕ) → ℝ≥0 ↦ X (piCoordSlice k ω)) mα)
      (MeasurableSpace.comap (fun ω : (κ × ℕ) → ℝ≥0 ↦ Y (piCoordSlice k ω)) mβ)
      (piUnitExpSeqLaw κ) := by
  have hk : MeasurePreserving (piCoordSlice (κ := κ) k)
      (piUnitExpSeqLaw κ) unitExpSeqLaw :=
    (hasLaw_piCoordSlice k).measurePreserving (measurable_piCoordSlice k)
  rw [Indep_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hpre1 : (fun ω ↦ X (piCoordSlice k ω)) ⁻¹' s =
      piCoordSlice k ⁻¹' (X ⁻¹' s) := rfl
  have hpre2 : (fun ω ↦ Y (piCoordSlice k ω)) ⁻¹' t =
      piCoordSlice k ⁻¹' (Y ⁻¹' t) := rfl
  rw [hpre1, hpre2, ← Set.preimage_inter,
    hk.measure_preimage ((hX hs).inter (hY ht)).nullMeasurableSet,
    hk.measure_preimage (hX hs).nullMeasurableSet,
    hk.measure_preimage (hY ht).nullMeasurableSet]
  exact hXY.measure_inter_preimage_eq_mul s t hs ht

private lemma indep_iSup_of_indep_disjoint {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ m₀ : κ → MeasurableSpace Ω}
    (hm₁ : ∀ k, m₁ k ≤ m₀ k) (hm₂ : ∀ k, m₂ k ≤ m₀ k) (hm₀ : ∀ k, m₀ k ≤ mΩ)
    (hind₀ : iIndep m₀ P) (hpair : ∀ k, Indep (m₁ k) (m₂ k) P) :
    Indep (⨆ k, m₁ k) (⨆ k, m₂ k) P := by
  classical
  let π₁ : Set (Set Ω) := {A | ∃ (s : Finset κ) (f : κ → Set Ω),
    (∀ k ∈ s, MeasurableSet[m₁ k] (f k)) ∧ A = ⋂ k ∈ s, f k}
  let π₂ : Set (Set Ω) := {B | ∃ (s : Finset κ) (g : κ → Set Ω),
    (∀ k ∈ s, MeasurableSet[m₂ k] (g k)) ∧ B = ⋂ k ∈ s, g k}
  have hp₁ : IsPiSystem π₁ := by
    rintro _ ⟨s₁, f₁, hf₁, rfl⟩ _ ⟨s₂, f₂, hf₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then f₁ k else Set.univ) ∩
      (if k ∈ s₂ then f₂ k else Set.univ), fun k hk ↦ ?_, ?_⟩
    · by_cases h1 : k ∈ s₁ <;> by_cases h2 : k ∈ s₂ <;> simp only [h1, h2, ↓reduceIte]
      · exact (hf₁ k h1).inter (hf₂ k h2)
      · exact (hf₁ k h1).inter MeasurableSet.univ
      · exact MeasurableSet.univ.inter (hf₂ k h2)
      · simp [h1, h2] at hk
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ k _
        refine ⟨?_, ?_⟩
        · split_ifs with hk1 <;> [exact h1 k hk1; trivial]
        · split_ifs with hk2 <;> [exact h2 k hk2; trivial]
      · intro h
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · have := (h k (Or.inl hk)).1; simpa only [hk, ↓reduceIte] using this
        · have := (h k (Or.inr hk)).2; simpa only [hk, ↓reduceIte] using this
  have hp₂ : IsPiSystem π₂ := by
    rintro _ ⟨s₁, g₁, hg₁, rfl⟩ _ ⟨s₂, g₂, hg₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then g₁ k else Set.univ) ∩
      (if k ∈ s₂ then g₂ k else Set.univ), fun k hk ↦ ?_, ?_⟩
    · by_cases h1 : k ∈ s₁ <;> by_cases h2 : k ∈ s₂ <;> simp only [h1, h2, ↓reduceIte]
      · exact (hg₁ k h1).inter (hg₂ k h2)
      · exact (hg₁ k h1).inter MeasurableSet.univ
      · exact MeasurableSet.univ.inter (hg₂ k h2)
      · simp [h1, h2] at hk
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ k _
        refine ⟨?_, ?_⟩
        · split_ifs with hk1 <;> [exact h1 k hk1; trivial]
        · split_ifs with hk2 <;> [exact h2 k hk2; trivial]
      · intro h
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · have := (h k (Or.inl hk)).1; simpa only [hk, ↓reduceIte] using this
        · have := (h k (Or.inr hk)).2; simpa only [hk, ↓reduceIte] using this
  have hgen₁ : ⨆ k, m₁ k = MeasurableSpace.generateFrom π₁ := by
    refine le_antisymm (iSup_le fun k s hs ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{k}, fun j ↦ if j = k then s else Set.univ, fun j hj ↦ ?_, ?_⟩
      · obtain rfl := Finset.mem_singleton.mp hj
        simpa only [↓reduceIte] using hs
      · simp
    · rintro _ ⟨s, f, hf, rfl⟩
      exact Finset.measurableSet_biInter s fun k hk ↦ le_iSup m₁ k _ (hf k hk)
  have hgen₂ : ⨆ k, m₂ k = MeasurableSpace.generateFrom π₂ := by
    refine le_antisymm (iSup_le fun k s hs ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{k}, fun j ↦ if j = k then s else Set.univ, fun j hj ↦ ?_, ?_⟩
      · obtain rfl := Finset.mem_singleton.mp hj
        simpa only [↓reduceIte] using hs
      · simp
    · rintro _ ⟨s, g, hg, rfl⟩
      exact Finset.measurableSet_biInter s fun k hk ↦ le_iSup m₂ k _ (hg k hk)
  have hle₁ : ⨆ k, m₁ k ≤ mΩ := iSup_le fun k ↦ (hm₁ k).trans (hm₀ k)
  have hle₂ : ⨆ k, m₂ k ≤ mΩ := iSup_le fun k ↦ (hm₂ k).trans (hm₀ k)
  refine IndepSets.indep hle₁ hle₂ hp₁ hp₂ hgen₁ hgen₂ ?_
  rintro _ _ ⟨s₁, f, hf, rfl⟩ ⟨s₂, g, hg, rfl⟩
  let s : Finset κ := s₁ ∪ s₂
  let f' : κ → Set Ω := fun k ↦ if k ∈ s₁ then f k else Set.univ
  let g' : κ → Set Ω := fun k ↦ if k ∈ s₂ then g k else Set.univ
  have hf'_eq : (⋂ k ∈ s₁, f k) = ⋂ k ∈ s, f' k := by
    ext ω; simp [f', s]; grind
  have hg'_eq : (⋂ k ∈ s₂, g k) = ⋂ k ∈ s, g' k := by
    ext ω; simp [g', s]; grind
  have hfg'_eq : (⋂ k ∈ s₁, f k) ∩ (⋂ k ∈ s₂, g k) = ⋂ k ∈ s, (f' k ∩ g' k) := by
    rw [hf'_eq, hg'_eq]
    ext ω
    simp [forall_and]
  have hf'_meas (k : κ) (hk : k ∈ s) : MeasurableSet[m₀ k] (f' k) := by
    dsimp [f']; split_ifs with h1
    · exact hm₁ k _ (hf k h1)
    · exact MeasurableSet.univ
  have hg'_meas (k : κ) (hk : k ∈ s) : MeasurableSet[m₀ k] (g' k) := by
    dsimp [g']; split_ifs with h2
    · exact hm₂ k _ (hg k h2)
    · exact MeasurableSet.univ
  have hfg'_meas (k : κ) (hk : k ∈ s) : MeasurableSet[m₀ k] (f' k ∩ g' k) :=
    (hf'_meas k hk).inter (hg'_meas k hk)
  have h1 : P (⋂ k ∈ s, f' k ∩ g' k) = ∏ k ∈ s, P (f' k ∩ g' k) :=
    hind₀.meas_biInter hfg'_meas
  have h2 : P (⋂ k ∈ s, f' k) = ∏ k ∈ s, P (f' k) := hind₀.meas_biInter hf'_meas
  have h3 : P (⋂ k ∈ s, g' k) = ∏ k ∈ s, P (g' k) := hind₀.meas_biInter hg'_meas
  have hprod_eq : P ((⋂ k ∈ s₁, f k) ∩ ⋂ k ∈ s₂, g k) =
      P (⋂ k ∈ s₁, f k) * P (⋂ k ∈ s₂, g k) := by
    rw [hfg'_eq, hf'_eq, hg'_eq, h1, h2, h3, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp [f', g']
    split_ifs with h1' h2'
    · exact (Indep_iff _ _ _).mp (hpair k) (f k) (g k) (hf k h1') (hg k h2')
    · simp
    · simp
    · simp
  exact Filter.Eventually.of_forall fun _ ↦ hprod_eq

/-- The canonical family `ProbabilityTheory.piPoissonCountingProcess r` on
`ProbabilityTheory.piUnitExpSeqLaw κ` is a joint $\{\mathcal{F}_t\}$-independent family of
Poisson counting processes with rates `r` for any countable index type `κ`. -/
theorem isFilteredIndepPoisson_piPoissonCountingProcess {κ : Type*} [Countable κ]
    (r : κ → ℝ≥0) :
    IsFilteredIndepPoisson (piPoissonFiltration r) (piUnitExpSeqLaw κ)
      (piPoissonCountingProcess r) r := by
  have hjoint : ∀ s t : ℝ≥0, s ≤ t →
      Indep (piPoissonFiltration r s)
        (MeasurableSpace.comap
          (fun ω k ↦ piPoissonCountingProcess r k t ω - piPoissonCountingProcess r k s ω)
          inferInstance)
        (piUnitExpSeqLaw κ) := by
    intro s t hst
    let mH : κ → MeasurableSpace ((κ × ℕ) → ℝ≥0) := fun k ↦
      MeasurableSpace.comap
        (fun ω ↦ fun u : Set.Iic s ↦ piPoissonCountingProcess r k u.val ω) inferInstance
    let mF : κ → MeasurableSpace ((κ × ℕ) → ℝ≥0) := fun k ↦
      MeasurableSpace.comap
        (fun ω ↦ piPoissonCountingProcess r k t ω - piPoissonCountingProcess r k s ω) inferInstance
    have hmH_meas (k : κ) : Measurable (fun w : ℕ → ℝ≥0 ↦ fun u : Set.Iic s ↦
        poissonCountingProcess (r k) u.val w) :=
      measurable_pi_iff.mpr fun u ↦ measurable_poissonCountingProcess (r k) u.val
    have hmF_meas (k : κ) : Measurable (fun w : ℕ → ℝ≥0 ↦
        poissonCountingProcess (r k) t w - poissonCountingProcess (r k) s w) :=
      (measurable_poissonCountingProcess (r k) t).sub (measurable_poissonCountingProcess (r k) s)
    have hmH_le (k : κ) : mH k ≤ MeasurableSpace.comap (piCoordSlice (κ := κ) k) inferInstance :=
      MeasurableSpace.comap_le_comap_of_eq_comp _ (hmH_meas k) rfl
    have hmF_le (k : κ) : mF k ≤ MeasurableSpace.comap (piCoordSlice (κ := κ) k) inferInstance :=
      MeasurableSpace.comap_le_comap_of_eq_comp _ (hmF_meas k) rfl
    have hind_k (k : κ) : Indep (mH k) (mF k) (piUnitExpSeqLaw κ) :=
      indep_comap_of_indepFun_piCoordSlice k (hmH_meas k) (hmF_meas k)
        (indepFun_poissonCountingProcess_sub_history (r k) hst).symm
    have hsup : Indep (⨆ k, mH k) (⨆ k, mF k) (piUnitExpSeqLaw κ) :=
      indep_iSup_of_indep_disjoint hmH_le hmF_le
        (fun k ↦ (measurable_piCoordSlice k).comap_le)
        iIndepFun_piCoordSlice.iIndep hind_k
    have hF_eq : MeasurableSpace.comap
        (fun ω k ↦ piPoissonCountingProcess r k t ω - piPoissonCountingProcess r k s ω)
        inferInstance = ⨆ k, mF k := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_congr fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [hF_eq]
    exact indep_of_indep_of_le_left hsup (piPoissonFiltration_le_iSup_comap r s)
  refine ⟨fun k ↦ ?_, fun s t hst ↦ ?_, hjoint⟩
  · refine ⟨fun t ↦ ?_, ae_of_all _ fun ω ↦ poissonCountingProcess_zero_time _ _,
      ae_of_all _ fun ω ↦ monotone_poissonCountingProcess _ _,
      ae_of_all _ fun ω ↦ rightContinuous_poissonCountingProcess _ _,
      fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩
    · have hadp : StronglyAdapted (piPoissonFiltration r)
          (fun t ω (k' : κ) ↦ piPoissonCountingProcess r k' t ω) :=
        Filtration.stronglyAdapted_natural (stronglyMeasurable_piPoissonCountingProcess r)
      have hk_meas : Measurable[piPoissonFiltration r t]
          (fun ω ↦ piPoissonCountingProcess r k t ω) :=
        (measurable_pi_apply k).comp (hadp t).measurable
      exact hk_meas
    · have hj := hjoint s t hst
      have hle : MeasurableSpace.comap
          (fun ω ↦ piPoissonCountingProcess r k t ω - piPoissonCountingProcess r k s ω)
          inferInstance ≤
          MeasurableSpace.comap
            (fun ω (k' : κ) ↦
              piPoissonCountingProcess r k' t ω - piPoissonCountingProcess r k' s ω)
            inferInstance :=
        MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_pi_apply k) rfl
      exact indep_of_indep_of_le_right hj hle
    · exact (hasLaw_poissonCountingProcess_sub (r k) hst).comp (hasLaw_piCoordSlice k)
  · exact iIndepFun_piCoordSlice.comp
      (fun k w ↦ poissonCountingProcess (r k) t w - poissonCountingProcess (r k) s w)
      fun k ↦ (measurable_poissonCountingProcess (r k) t).sub
        (measurable_poissonCountingProcess (r k) s)

end FilteredPoisson

/-! ### Simple disjoint sample paths and hitting-time jump decomposition -/

section JumpDecomposition

/-- A family of counting paths $(M_k)_{k \in \kappa}$ is *simple and disjoint* if each $M_k$
starts at $0$, is nondecreasing and right-continuous, increases by at most $1$ at every jump time
$t > 0$, and distinct channels $k_1 \ne k_2$ never jump at the same positive time. -/
def IsSimpleDisjointCounting {κ : Type*} (M : κ → ℝ≥0 → ℕ) : Prop :=
  (∀ k, M k 0 = 0) ∧
    (∀ k, Monotone (M k)) ∧
    (∀ k, IsRightContinuous (M k)) ∧
    (∀ k, ∀ t > (0 : ℝ≥0), ∃ s < t, M k t ≤ M k s + 1) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → ∀ t > (0 : ℝ≥0),
      (∀ s < t, M k₁ s < M k₁ t) → ∃ s < t, M k₂ s = M k₂ t)

/-- Definitional unfolding of `ProbabilityTheory.IsSimpleDisjointCounting`. -/
theorem isSimpleDisjointCounting_def {κ : Type*} (M : κ → ℝ≥0 → ℕ) :
    IsSimpleDisjointCounting M =
      ((∀ k, M k 0 = 0) ∧
        (∀ k, Monotone (M k)) ∧
        (∀ k, IsRightContinuous (M k)) ∧
        (∀ k, ∀ t > (0 : ℝ≥0), ∃ s < t, M k t ≤ M k s + 1) ∧
        (∀ k₁ k₂, k₁ ≠ k₂ → ∀ t > (0 : ℝ≥0),
          (∀ s < t, M k₁ s < M k₁ t) → ∃ s < t, M k₂ s = M k₂ t)) := by
  unfold IsSimpleDisjointCounting
  rfl

/-- Unfolding characterization of `ProbabilityTheory.IsSimpleDisjointCounting`. -/
@[simp, grind =]
theorem isSimpleDisjointCounting_iff {κ : Type*} (M : κ → ℝ≥0 → ℕ) :
    IsSimpleDisjointCounting M ↔
      (∀ k, M k 0 = 0) ∧
        (∀ k, Monotone (M k)) ∧
        (∀ k, IsRightContinuous (M k)) ∧
        (∀ k, ∀ t > (0 : ℝ≥0), ∃ s < t, M k t ≤ M k s + 1) ∧
        (∀ k₁ k₂, k₁ ≠ k₂ → ∀ t > (0 : ℝ≥0),
          (∀ s < t, M k₁ s < M k₁ t) → ∃ s < t, M k₂ s = M k₂ t) := by
  unfold IsSimpleDisjointCounting
  exact Iff.rfl

private lemma ae_no_simultaneous_jump_pair {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r)
    {k₁ k₂ : κ} (hne : k₁ ≠ k₂) :
    ∀ᵐ ω ∂P, ∀ t > (0 : ℝ≥0),
      (∀ s < t, N k₁ s ω < N k₁ t ω) → ∃ s < t, N k₂ s ω = N k₂ t ω := by
  have hmono₁ := (hN.coord k₁).mono_ae
  have hmono₂ := (hN.coord k₂).mono_ae
  have hgrid : ∀ (T : ℕ), ∀ᵐ ω ∂P,
      ¬ ∃ t ∈ Set.Ioc (0 : ℝ≥0) (T : ℝ≥0),
        (∀ s < t, N k₁ s ω < N k₁ t ω) ∧ (∀ s < t, N k₂ s ω < N k₂ t ω) := by
    intro T
    have hfin_bound : ∀ m : ℕ, 0 < m →
        P {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) (T : ℝ≥0),
          (∀ s < t, N k₁ s ω < N k₁ t ω) ∧ (∀ s < t, N k₂ s ω < N k₂ t ω)} ≤
          ENNReal.ofReal (((r k₁ : ℝ) * (r k₂ : ℝ) * (T : ℝ) ^ 2) / (m : ℝ)) := by
      intro m hm
      let hstep : ℝ≥0 := (T : ℝ≥0) / (m : ℝ≥0)
      let tgrid : ℕ → ℝ≥0 := fun i ↦ (i : ℝ≥0) * hstep
      have hcov : {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) (T : ℝ≥0),
          (∀ s < t, N k₁ s ω < N k₁ t ω) ∧ (∀ s < t, N k₂ s ω < N k₂ t ω)} ∩
          ({ω | Monotone (fun t ↦ N k₁ t ω)} ∩ {ω | Monotone (fun t ↦ N k₂ t ω)}) ⊆
          ⋃ i ∈ Finset.range m,
            ({ω | 1 ≤ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω} ∩
             {ω | 1 ≤ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω}) := by
        intro ω ⟨⟨t, ⟨ht0, htT⟩, hj₁, hj₂⟩, hm₁, hm₂⟩
        have hpart : ∃ i < m, t ∈ Set.Ioc (tgrid i) (tgrid (i + 1)) := by
          have hex : ∃ n : ℕ, t ≤ tgrid (n + 1) := by
            refine ⟨m - 1, ?_⟩
            rw [Nat.sub_add_cancel hm]
            have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
            have hmul : tgrid m = (T : ℝ≥0) := by
              dsimp [tgrid, hstep]
              exact mul_div_cancel₀ _ hm_ne
            rwa [hmul]
          let i := Nat.find hex
          have hi_spec : t ≤ tgrid (i + 1) := Nat.find_spec hex
          have hi_lt : i < m := by
            have hle : i ≤ m - 1 := Nat.find_le (by
              rw [Nat.sub_add_cancel hm]
              have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
              have hmul : tgrid m = (T : ℝ≥0) := by
                dsimp [tgrid, hstep]
                exact mul_div_cancel₀ _ hm_ne
              rwa [hmul])
            exact lt_of_le_of_lt hle (Nat.sub_lt hm zero_lt_one)
          have hti_lt : tgrid i < t := by
            rcases Nat.eq_zero_or_pos i with hi0 | hipos
            · rw [hi0]; dsimp [tgrid]; rw [Nat.cast_zero, zero_mul]; exact ht0
            · have hi1 : i - 1 < i := Nat.sub_lt hipos zero_lt_one
              have hnot := Nat.find_min hex hi1
              rw [Nat.sub_add_cancel hipos] at hnot
              exact lt_of_not_ge hnot
          exact ⟨i, hi_lt, hti_lt, hi_spec⟩
        obtain ⟨idx, hidx_lt, hti_lt, ht_le_tip⟩ := hpart
        refine Set.mem_biUnion (Finset.mem_range.mpr hidx_lt) ?_
        have hsub₁ : 1 ≤ N k₁ (tgrid (idx + 1)) ω - N k₁ (tgrid idx) ω := by
          have ha : N k₁ (tgrid idx) ω < N k₁ t ω := hj₁ (tgrid idx) hti_lt
          have hb : N k₁ t ω ≤ N k₁ (tgrid (idx + 1)) ω := hm₁ ht_le_tip
          omega
        have hsub₂ : 1 ≤ N k₂ (tgrid (idx + 1)) ω - N k₂ (tgrid idx) ω := by
          have ha : N k₂ (tgrid idx) ω < N k₂ t ω := hj₂ (tgrid idx) hti_lt
          have hb : N k₂ t ω ≤ N k₂ (tgrid (idx + 1)) ω := hm₂ ht_le_tip
          omega
        exact ⟨hsub₁, hsub₂⟩
      have hae_eq :
          P {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) (T : ℝ≥0),
            (∀ s < t, N k₁ s ω < N k₁ t ω) ∧ (∀ s < t, N k₂ s ω < N k₂ t ω)} =
          P ({ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) (T : ℝ≥0),
            (∀ s < t, N k₁ s ω < N k₁ t ω) ∧ (∀ s < t, N k₂ s ω < N k₂ t ω)} ∩
            ({ω | Monotone (fun t ↦ N k₁ t ω)} ∩ {ω | Monotone (fun t ↦ N k₂ t ω)})) := by
        refine measure_congr ?_
        filter_upwards [hmono₁, hmono₂] with ω hm₁ hm₂
        exact ⟨fun h ↦ ⟨h, hm₁, hm₂⟩, fun h ↦ h.1⟩
      rw [hae_eq]
      refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
      have hterm : ∀ i ∈ Finset.range m,
          P ({ω | 1 ≤ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω} ∩
             {ω | 1 ≤ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω}) ≤
            ENNReal.ofReal ((r k₁ : ℝ) * hstep) * ENNReal.ofReal ((r k₂ : ℝ) * hstep) := by
        intro i _
        have hle_i : tgrid i ≤ tgrid (i + 1) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) bot_le
        have hind_pair := (hN.iIndepFun_sub hle_i).indepFun hne
        have hset₁ : MeasurableSet (Set.Ici (1 : ℕ)) := measurableSet_Ici
        have hprod := hind_pair.measure_inter_preimage_eq_mul (Set.Ici 1) (Set.Ici 1) hset₁ hset₁
        have hpre₁ : (fun ω ↦ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω) ⁻¹' Set.Ici 1 =
            {ω | 1 ≤ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω} := rfl
        have hpre₂ : (fun ω ↦ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω) ⁻¹' Set.Ici 1 =
            {ω | 1 ≤ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω} := rfl
        rw [← hpre₁, ← hpre₂, hprod]
        have hdiff_eq : tgrid (i + 1) - tgrid i = hstep := by
          dsimp [tgrid]
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_left]
        have hpo₁ : P ((fun ω ↦ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω) ⁻¹' Set.Ici 1) ≤
            ENNReal.ofReal ((r k₁ : ℝ) * hstep) := by
          have hl := (hN.coord k₁).hasLaw_sub hle_i
          rw [hdiff_eq] at hl
          have hpre : (fun ω ↦ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω) ⁻¹' Set.Ici 1 =
              {ω | 1 ≤ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω} := rfl
          have hreal : P.real ((fun ω ↦ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω) ⁻¹' Set.Ici 1) ≤
              (r k₁ : ℝ) * hstep := by
            rw [hpre]
            have hmr := hl.measureReal_eq (p := fun x : ℕ ↦ 1 ≤ x) hset₁
            change P.real {ω | 1 ≤ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω} =
                (poissonMeasure (r k₁ * hstep)).real (Set.Ici 1) at hmr
            rw [hmr]
            simpa using TauCeti.Probability.poissonMeasure_real_Ici_le (r k₁ * hstep) 1
          calc P ((fun ω ↦ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω) ⁻¹' Set.Ici 1)
            _ = ENNReal.ofReal (P.real
                  ((fun ω ↦ N k₁ (tgrid (i + 1)) ω - N k₁ (tgrid i) ω) ⁻¹' Set.Ici 1)) :=
              (MeasureTheory.ofReal_measureReal (measure_ne_top P _)).symm
            _ ≤ ENNReal.ofReal ((r k₁ : ℝ) * hstep) := ENNReal.ofReal_le_ofReal hreal
        have hpo₂ : P ((fun ω ↦ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω) ⁻¹' Set.Ici 1) ≤
            ENNReal.ofReal ((r k₂ : ℝ) * hstep) := by
          have hl := (hN.coord k₂).hasLaw_sub hle_i
          rw [hdiff_eq] at hl
          have hpre : (fun ω ↦ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω) ⁻¹' Set.Ici 1 =
              {ω | 1 ≤ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω} := rfl
          have hreal : P.real ((fun ω ↦ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω) ⁻¹' Set.Ici 1) ≤
              (r k₂ : ℝ) * hstep := by
            rw [hpre]
            have hmr := hl.measureReal_eq (p := fun x : ℕ ↦ 1 ≤ x) hset₁
            change P.real {ω | 1 ≤ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω} =
                (poissonMeasure (r k₂ * hstep)).real (Set.Ici 1) at hmr
            rw [hmr]
            simpa using TauCeti.Probability.poissonMeasure_real_Ici_le (r k₂ * hstep) 1
          calc P ((fun ω ↦ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω) ⁻¹' Set.Ici 1)
            _ = ENNReal.ofReal (P.real
                  ((fun ω ↦ N k₂ (tgrid (i + 1)) ω - N k₂ (tgrid i) ω) ⁻¹' Set.Ici 1)) :=
              (MeasureTheory.ofReal_measureReal (measure_ne_top P _)).symm
            _ ≤ ENNReal.ofReal ((r k₂ : ℝ) * hstep) := ENNReal.ofReal_le_ofReal hreal
        exact mul_le_mul' hpo₁ hpo₂
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [hstep]
      have hdiv_eq : ((T : ℝ≥0) / (m : ℝ≥0) : ℝ) = (T : ℝ) / (m : ℝ) := by simp
      rw [hdiv_eq]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp [hm_ne]
      exact le_rfl
    have hzero : P {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) (T : ℝ≥0),
        (∀ s < t, N k₁ s ω < N k₁ t ω) ∧ (∀ s < t, N k₂ s ω < N k₂ t ω)} = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop)) ?_
        (fun n ↦ hfin_bound (n + 1) (Nat.succ_pos n))) bot_le
      have hlim0 : Tendsto
          (fun n : ℕ ↦ ((r k₁ : ℝ) * (r k₂ : ℝ) * (T : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim0
    rw [ae_iff]
    simpa only [Classical.not_not] using hzero
  filter_upwards [ae_all_iff.mpr hgrid, hmono₂] with ω hω hm₂ t ht hj₁
  by_contra hnot
  push Not at hnot
  have hj₂ : ∀ s < t, N k₂ s ω < N k₂ t ω := fun s hs ↦
    Nat.lt_of_le_of_ne (hm₂ (le_of_lt hs)) (hnot s hs)
  obtain ⟨T, hT⟩ := exists_nat_ge t
  exact hω T ⟨t, ⟨ht, hT⟩, hj₁, hj₂⟩

/-- On any finite channel index type `κ`, almost every sample path of an independent filtered
Poisson family `IsFilteredIndepPoisson ℱ P N r` is simple (unit jumps only) and disjoint across
channels (no simultaneous jumps). -/
theorem ae_isSimpleDisjointCounting {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [Finite κ]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r) :
    ∀ᵐ ω ∂P, IsSimpleDisjointCounting (fun k t ↦ N k t ω) := by
  cases nonempty_fintype κ
  have h0 : ∀ᵐ ω ∂P, ∀ k, N k 0 ω = 0 := ae_all_iff.mpr fun k ↦ (hN.coord k).zero_ae
  have hm : ∀ᵐ ω ∂P, ∀ k, Monotone (fun t ↦ N k t ω) := ae_all_iff.mpr fun k ↦ (hN.coord k).mono_ae
  have hrc : ∀ᵐ ω ∂P, ∀ k, IsRightContinuous (fun t ↦ N k t ω) :=
    ae_all_iff.mpr fun k ↦ (hN.coord k).rightContinuous_ae
  have hu : ∀ᵐ ω ∂P, ∀ k, ∀ t > (0 : ℝ≥0), ∃ s < t, N k t ω ≤ N k s ω + 1 :=
    ae_all_iff.mpr fun k ↦ (hN.coord k).ae_unit_jumps
  have hd : ∀ᵐ ω ∂P, ∀ k₁ k₂, k₁ ≠ k₂ → ∀ t > (0 : ℝ≥0),
      (∀ s < t, N k₁ s ω < N k₁ t ω) → ∃ s < t, N k₂ s ω = N k₂ t ω :=
    ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun k₂ ↦ by
      by_cases hne : k₁ = k₂
      · subst hne; exact ae_of_all _ fun _ h _ _ _ ↦ absurd rfl h
      · filter_upwards [ae_no_simultaneous_jump_pair hN hne] with ω hω _
        exact hω
  filter_upwards [h0, hm, hrc, hu, hd] with ω h0' hm' hrc' hu' hd'
  exact ⟨h0', hm', hrc', hu', hd'⟩

/-- Canonical $j$-th hitting time on $[t_0, T]$ of a natural-valued path $M : \mathbb{R}_{\ge 0}
\to \mathbb{N}$ starting at $t_0$ and capped at $T$:
$\tau_{T, j} = \inf(\{s \in [t_0, T] \mid M(t_0) + j \le M(s)\} \cup \{T\})$. -/
def jumpTimeSeq (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (j : ℕ) : ℝ≥0 :=
  sInf ({s ∈ Set.Icc t₀ T | M t₀ + j ≤ M s} ∪ {T})

/-- Defining equation for `ProbabilityTheory.jumpTimeSeq`. -/
theorem jumpTimeSeq_def (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (j : ℕ) :
    jumpTimeSeq M t₀ T j = sInf ({s ∈ Set.Icc t₀ T | M t₀ + j ≤ M s} ∪ {T}) := (rfl)

/-- For $t_0 \le T$, the $0$-th hitting time `jumpTimeSeq M t₀ T 0` equals $t_0$. -/
@[simp]
theorem jumpTimeSeq_zero (M : ℝ≥0 → ℕ) {t₀ T : ℝ≥0} (ht : t₀ ≤ T) :
    jumpTimeSeq M t₀ T 0 = t₀ := by
  rw [jumpTimeSeq_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨le_rfl, ht⟩, by simp⟩)
  · refine le_csInf ⟨T, Or.inr rfl⟩ ?_
    rintro s (⟨⟨hst, _⟩, _⟩ | rfl)
    · exact hst
    · exact ht

/-- For $t_0 \le T$, every hitting time `jumpTimeSeq M t₀ T j` lies in $[t_0, T]$. -/
theorem jumpTimeSeq_mem_Icc (M : ℝ≥0 → ℕ) {t₀ T : ℝ≥0} (ht : t₀ ≤ T) (j : ℕ) :
    jumpTimeSeq M t₀ T j ∈ Set.Icc t₀ T := by
  rw [jumpTimeSeq_def]
  refine ⟨le_csInf ⟨T, Or.inr rfl⟩ ?_, csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)⟩
  rintro s (⟨⟨hst, _⟩, _⟩ | rfl)
  · exact hst
  · exact ht

/-- The hitting-time sequence `jumpTimeSeq M t₀ T` is monotone nondecreasing in $j \in
\mathbb{N}$. -/
theorem monotone_jumpTimeSeq (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) :
    Monotone (jumpTimeSeq M t₀ T) := by
  intro i j hij
  rw [jumpTimeSeq_def, jumpTimeSeq_def]
  refine csInf_le_csInf ⟨0, fun _ _ ↦ bot_le⟩ ⟨T, Or.inr rfl⟩ ?_
  rintro s (⟨hsI, hsM⟩ | rfl)
  · exact Or.inl ⟨hsI, le_trans (Nat.add_le_add_left hij _) hsM⟩
  · exact Or.inr rfl

/-- Once $j > M(T) - M(t_0)$, the hitting time `jumpTimeSeq M t₀ T j` saturates at $T$. -/
theorem jumpTimeSeq_eq_right {M : ℝ≥0 → ℕ} (hmono : Monotone M) {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {j : ℕ} (hj : M T - M t₀ < j) :
    jumpTimeSeq M t₀ T j = T := by
  refine le_antisymm (jumpTimeSeq_mem_Icc M ht j).2 ?_
  rw [jumpTimeSeq_def]
  refine le_csInf ⟨T, Or.inr rfl⟩ ?_
  rintro s (⟨⟨_, hsT⟩, hsM⟩ | rfl)
  · have hle : M s ≤ M T := hmono hsT
    omega
  · exact le_rfl

/-- For right-continuous nondecreasing $M$ and $1 \le j \le M(T) - M(t_0)$, the count at
$\tau_{T, j}$ is at least $M(t_0) + j$. -/
theorem le_apply_jumpTimeSeq {M : ℝ≥0 → ℕ} (hmono : Monotone M) (hrc : IsRightContinuous M)
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T) {j : ℕ} (hj : j ≤ M T - M t₀) :
    M t₀ + j ≤ M (jumpTimeSeq M t₀ T j) := by
  let S : Set ℝ≥0 := {s ∈ Set.Icc t₀ T | M t₀ + j ≤ M s} ∪ {T}
  have hT_mem : T ∈ {s ∈ Set.Icc t₀ T | M t₀ + j ≤ M s} := by
    refine ⟨⟨ht, le_rfl⟩, ?_⟩
    have h0T : M t₀ ≤ M T := hmono ht
    omega
  have hS_ne : S.Nonempty := ⟨T, Or.inl hT_mem⟩
  obtain ⟨u, _, hu_lim, huS⟩ := exists_seq_tendsto_sInf hS_ne ⟨0, fun _ _ ↦ bot_le⟩
  have hu_ge (n : ℕ) : M t₀ + j ≤ M (u n) := by
    rcases huS n with ⟨_, hM⟩ | rfl
    · exact hM
    · exact hT_mem.2
  have hu_mem : ∀ n, u n ∈ Set.Ici (sInf S) := fun n ↦
    csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (huS n)
  have hrc_lim : Tendsto (M ∘ u) atTop (𝓝 (M (sInf S))) :=
    (continuousWithinAt_Ioi_iff_Ici.mp (hrc (sInf S))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall hu_mem))
  have hev : ∀ᶠ n in atTop, M (u n) = M (sInf S) := by
    rwa [nhds_discrete, tendsto_pure] at hrc_lim
  obtain ⟨n, hn⟩ := hev.exists
  rw [jumpTimeSeq_def, ← hn]
  exact hu_ge n

/-- Strictly before $\tau_{T, j + 1}$, the path $M$ takes values at most $M(t_0) + j$. -/
theorem apply_le_of_lt_jumpTimeSeq {M : ℝ≥0 → ℕ} {t₀ T s : ℝ≥0} (ht₀s : t₀ ≤ s)
    {j : ℕ} (hs : s < jumpTimeSeq M t₀ T (j + 1)) :
    M s ≤ M t₀ + j := by
  by_contra hnot
  have hge : M t₀ + (j + 1) ≤ M s := by omega
  have hs_le_T : s ≤ T := le_trans (le_of_lt hs)
    (jumpTimeSeq_mem_Icc M (le_trans ht₀s (le_trans (le_of_lt hs)
      (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)))) (j + 1)).2
  have hle : jumpTimeSeq M t₀ T (j + 1) ≤ s :=
    csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨ht₀s, hs_le_T⟩, hge⟩)
  exact not_lt_of_ge hle hs

end JumpDecomposition

end ProbabilityTheory
