module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.Kernel.Matrix.Basic

import TauCeti.Probability.Moments.Azuma

/-!
# Moulos's Hoeffding Inequality for Edge Rewards on Finite Irreducible Markov Chains

This module formalizes Moulos's (2020) Hoeffding concentration inequality for sums of bounded
edge rewards along trajectories of finite irreducible discrete-time Markov chains.

Given a Markov kernel `κ : Kernel S S` on a finite state space `S` with measurable singletons,
we pass to the Markov chain of supported directed transitions (`ProbabilityTheory.SupportedEdge κ`),
whose transition matrix `ProbabilityTheory.transitionChainMatrix κ` and transition kernel
`ProbabilityTheory.transitionChainKernel κ` inherit irreducibility whenever `κ` is irreducible.
Using the worst-case pairwise expected hitting time `ProbabilityTheory.transitionHittingTime κ`
of the transition chain (`≥ 2` and finite under irreducibility), we establish the first-step
Poisson equation, bound the oscillation of the backward `(m + 1)`-step expected reward value
function `ProbabilityTheory.edgeRewardValue κ g m` by `(b - a) * transitionHittingTime κ`, and
iterate Hoeffding's lemma (`MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le`)
backward along the trajectory to deduce the two-sided sub-Gaussian concentration inequality
`ProbabilityTheory.markovChainLaw_measureReal_abs_sum_edge_sub_ge_le`.

## Main declarations

* `ProbabilityTheory.SupportedEdge`: subtype of pairs `(s, t) : S × S` with `0 < κ t {s}`.
* `ProbabilityTheory.transitionChainMatrix`, `ProbabilityTheory.transitionChainKernel`,
  `ProbabilityTheory.isIrreducible_transitionChainKernel`: row-stochastic transition matrix,
  Markov kernel, and irreducibility of the edge transition chain.
* `ProbabilityTheory.transitionEdgeHittingTime`, `ProbabilityTheory.transitionHittingTime`,
  `ProbabilityTheory.transitionEdgeHittingTime_lt_top`,
  `ProbabilityTheory.two_le_transitionHittingTime`,
  `ProbabilityTheory.transitionEdgeHittingTime_poisson`: expected transition-chain hitting times,
  finiteness, lower bound `2 ≤ transitionHittingTime κ`, and first-step Poisson equation.
* `ProbabilityTheory.edgeRewardValue`, `ProbabilityTheory.abs_edgeRewardValue_sub_le`: backward
  `(m + 1)`-step edge reward value function and its uniform oscillation bound.
* `ProbabilityTheory.markovChainLaw_measureReal_abs_sum_edge_sub_ge_le`: Moulos's Hoeffding
  concentration inequality for sums of edge rewards `g (ω (i + 1), ω i)`.
* `ProbabilityTheory.cycleKernel_two_transitionHittingTime`,
  `ProbabilityTheory.cycleKernel_two_edgeHoeffding_witness`,
  `ProbabilityTheory.twoStateStepKernel_edgeHoeffding_witness`: concrete `Fin 2` witnesses.

## References

* Mudit Aggarwal, Manuj Mukherjee, *Improved bounds on the interactive capacity via error
  pattern analysis*, arXiv:2401.15355 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open Kernel (IsIrreducible)
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Supported Edges and the Transition Chain -/

section TransitionChain

/-- Directed state pairs `(s, t) : S × S` carrying positive one-step transition mass
`0 < κ t {s}` under a kernel `κ` (representing transitions from `t` to `s`). -/
def SupportedEdge {S : Type*} [MeasurableSpace S] (κ : Kernel S S) : Type _ :=
  {p : S × S // 0 < κ p.2 {p.1}}

/-- Constructor for `ProbabilityTheory.SupportedEdge`. -/
def SupportedEdge.mk {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (s t : S) (h : 0 < κ t {s}) : SupportedEdge κ :=
  ⟨(s, t), h⟩

/-- Underlying state pair `(s, t) : S × S` of a supported edge. -/
def SupportedEdge.toProd {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (e : SupportedEdge κ) : S × S :=
  Subtype.val e

/-- Target state `s` of a supported edge `(s, t)` (occupying coordinate `i + 1`). -/
def SupportedEdge.head {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (e : SupportedEdge κ) : S :=
  (Subtype.val e).1

/-- Source state `t` of a supported edge `(s, t)` (occupying coordinate `i`). -/
def SupportedEdge.tail {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (e : SupportedEdge κ) : S :=
  (Subtype.val e).2

@[simp, grind =]
theorem SupportedEdge.toProd_mk {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (s t : S) (h : 0 < κ t {s}) :
    (SupportedEdge.mk s t h).toProd = (s, t) := rfl

@[simp, grind =]
theorem SupportedEdge.head_mk {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (s t : S) (h : 0 < κ t {s}) :
    (SupportedEdge.mk s t h).head = s := rfl

@[simp, grind =]
theorem SupportedEdge.tail_mk {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (s t : S) (h : 0 < κ t {s}) :
    (SupportedEdge.mk s t h).tail = t := rfl

@[simp]
theorem SupportedEdge.mk_head_tail {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (e : SupportedEdge κ) :
    SupportedEdge.mk e.head e.tail e.property = e :=
  Subtype.ext (Prod.ext rfl rfl)

/-- Extensionality for `ProbabilityTheory.SupportedEdge`. -/
@[ext]
theorem SupportedEdge.ext {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    {e₁ e₂ : SupportedEdge κ} (h1 : e₁.head = e₂.head) (h2 : e₁.tail = e₂.tail) :
    e₁ = e₂ :=
  Subtype.ext (Prod.ext h1 h2)

/-- Positivity of the one-step transition mass along a supported edge. -/
theorem SupportedEdge.pos {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    (e : SupportedEdge κ) : 0 < κ e.tail {e.head} :=
  e.property

noncomputable instance instFintypeSupportedEdge {S : Type*} [Fintype S] [MeasurableSpace S]
    (κ : Kernel S S) : Fintype (SupportedEdge κ) := by
  classical exact Subtype.fintype _

noncomputable instance instDecidableEqSupportedEdge {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) : DecidableEq (SupportedEdge κ) := by
  classical exact inferInstance

instance instMeasurableSpaceSupportedEdge {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) : MeasurableSpace (SupportedEdge κ) :=
  inferInstanceAs (MeasurableSpace {p : S × S // 0 < κ p.2 {p.1}})

instance instMeasurableSingletonClassSupportedEdge {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) :
    MeasurableSingletonClass (SupportedEdge κ) :=
  inferInstanceAs (MeasurableSingletonClass {p : S × S // 0 < κ p.2 {p.1}})

instance instCountableSupportedEdge {S : Type*} [MeasurableSpace S] [Countable S]
    (κ : Kernel S S) : Countable (SupportedEdge κ) :=
  inferInstanceAs (Countable {p : S × S // 0 < κ p.2 {p.1}})

instance instNonemptySupportedEdge {S : Type*} [Finite S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    Nonempty (SupportedEdge κ) := by
  have hfin : Fintype S := Fintype.ofFinite S
  obtain ⟨t⟩ := ‹Nonempty S›
  by_contra h
  rw [not_nonempty_iff] at h
  have hzero : ∀ s : S, κ t {s} = 0 := fun s ↦ by
    by_contra hs
    exact h.false (SupportedEdge.mk s t (pos_iff_ne_zero.mpr hs))
  have huniv : κ t Set.univ = 0 := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp [hzero]
  simp at huniv

/-- The row-stochastic transition matrix of the edge transition chain on `SupportedEdge κ`,
sending `(s', t')` to `(s, t)` iff `t = s'` with mass `(κ t {s}).toNNReal`. -/
noncomputable def transitionChainMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    Matrix.rowStochastic ℝ≥0 (SupportedEdge κ) := by
  classical
  exact ⟨Matrix.of fun e' e ↦ if e.tail = e'.head then (κ e.tail {e.head}).toNNReal else 0, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun e' ↦ ?_⟩
    simp only [Matrix.of_apply]
    have hsplitE :
        (∑ e : SupportedEdge κ,
            if e.tail = e'.head then (κ e.tail {e.head}).toNNReal else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : SupportedEdge κ ↦ e.tail = e'.head),
            (κ e.tail {e.head}).toNNReal :=
      (Finset.sum_filter _ _).symm
    have hsplitS :
        (∑ s ∈ Finset.univ.filter (fun s : S ↦ 0 < κ e'.head {s}),
            (κ e'.head {s}).toNNReal) =
          ∑ s : S, (κ e'.head {s}).toNNReal := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
      have hle : κ e'.head {s} = 0 := nonpos_iff_eq_zero.mp
        (not_lt.mp fun hpos ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
      simp [hle]
    have hbij :
        (∑ e ∈ Finset.univ.filter (fun e : SupportedEdge κ ↦ e.tail = e'.head),
            (κ e.tail {e.head}).toNNReal) =
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ 0 < κ e'.head {s}),
            (κ e'.head {s}).toNNReal := by
      refine Finset.sum_bij (fun e _ ↦ e.head) ?_ ?_ ?_ ?_
      · intro e he
        have heq : e.tail = e'.head := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ e.pos⟩
      · intro e₁ he₁ e₂ he₂ h12
        have h1 : e₁.tail = e'.head := (Finset.mem_filter.mp he₁).2
        have h2 : e₂.tail = e'.head := (Finset.mem_filter.mp he₂).2
        exact SupportedEdge.ext h12 (h1.trans h2.symm)
      · intro s hs
        have hspos : 0 < κ e'.head {s} := (Finset.mem_filter.mp hs).2
        exact ⟨SupportedEdge.mk s e'.head hspos,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro e he
        have heq : e.tail = e'.head := (Finset.mem_filter.mp he).2
        rw [heq]
    rw [hsplitE, hbij, hsplitS]
    apply ENNReal.coe_injective
    simp only [ENNReal.ofNNReal_finsetSum]
    have hcoe : ∀ s : S, ((κ e'.head {s}).toNNReal : ℝ≥0∞) = κ e'.head {s} :=
      fun s ↦ ENNReal.coe_toNNReal (measure_ne_top _ _)
    simp_rw [hcoe]
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.coe_one]⟩

/-- Entry evaluation of `ProbabilityTheory.transitionChainMatrix` when `e.tail = e'.head`. -/
@[simp]
theorem transitionChainMatrix_apply_of_eq {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {e' e : SupportedEdge κ} (h : e.tail = e'.head) :
    (transitionChainMatrix κ).val e' e = (κ e.tail {e.head}).toNNReal := by
  classical
  change (if e.tail = e'.head then (κ e.tail {e.head}).toNNReal else 0) = _
  simp [h]

/-- Entry evaluation of `ProbabilityTheory.transitionChainMatrix` when `e.tail ≠ e'.head`. -/
@[simp]
theorem transitionChainMatrix_apply_of_ne {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {e' e : SupportedEdge κ} (h : e.tail ≠ e'.head) :
    (transitionChainMatrix κ).val e' e = 0 := by
  classical
  change (if e.tail = e'.head then (κ e.tail {e.head}).toNNReal else 0) = 0
  simp [h]

/-- The Markov kernel of the transition chain on `SupportedEdge κ` induced by
`ProbabilityTheory.transitionChainMatrix`. -/
noncomputable def transitionChainKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    Kernel (SupportedEdge κ) (SupportedEdge κ) :=
  Matrix.rowStochastic.toKernel (transitionChainMatrix κ)

instance instIsMarkovKernelTransitionChainKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    IsMarkovKernel (transitionChainKernel κ) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- Singleton transition mass of `ProbabilityTheory.transitionChainKernel` when
`e.tail = e'.head`. -/
@[simp]
theorem transitionChainKernel_apply_singleton_of_eq {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {e' e : SupportedEdge κ} (h : e.tail = e'.head) :
    transitionChainKernel κ e' {e} = κ e.tail {e.head} := by
  rw [transitionChainKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    transitionChainMatrix_apply_of_eq κ h, ENNReal.coe_toNNReal (measure_ne_top _ _)]

/-- Singleton transition mass of `ProbabilityTheory.transitionChainKernel` when
`e.tail ≠ e'.head`. -/
@[simp]
theorem transitionChainKernel_apply_singleton_of_ne {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {e' e : SupportedEdge κ} (h : e.tail ≠ e'.head) :
    transitionChainKernel κ e' {e} = 0 := by
  rw [transitionChainKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    transitionChainMatrix_apply_of_ne κ h, ENNReal.coe_zero]

private lemma reaches_transitionChainKernel_of_pow_pos {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) (e' e : SupportedEdge κ) (hn : 0 < (κ ^ n) e'.head {e.tail}) :
    (transitionChainKernel κ).Reaches e' e := by
  induction n generalizing e' with
  | zero =>
    have heq : e.tail = e'.head := by
      by_contra hne
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simpa [eq_comm] using hne)] at hn
      exact lt_irrefl 0 hn
    refine Kernel.reaches_of_pos ?_
    rw [transitionChainKernel_apply_singleton_of_eq κ heq]
    exact e.pos
  | succ n ih =>
    have hpow : (κ ^ (n + 1)) e'.head {e.tail} =
        ∑ u : S, κ e'.head {u} * (κ ^ n) u {e.tail} := by
      rw [Kernel.pow_add κ n 1, pow_one,
        Kernel.comp_apply' _ _ _ (measurableSet_singleton _), lintegral_fintype]
      exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    have hex : ∃ u : S, κ e'.head {u} * (κ ^ n) u {e.tail} ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : (κ ^ (n + 1)) e'.head {e.tail} = 0 := by
        rw [hpow]
        exact Finset.sum_eq_zero fun u _ ↦ hall u
      exact hn.ne' hzero
    obtain ⟨u, hu⟩ := hex
    obtain ⟨hu1, hu2⟩ := mul_ne_zero_iff.mp hu
    let e'' : SupportedEdge κ := SupportedEdge.mk u e'.head (pos_iff_ne_zero.mpr hu1)
    have h1 : (transitionChainKernel κ).Reaches e' e'' := by
      refine Kernel.reaches_of_pos ?_
      rw [transitionChainKernel_apply_singleton_of_eq κ rfl]
      exact pos_iff_ne_zero.mpr hu1
    exact h1.trans (ih e'' (pos_iff_ne_zero.mpr hu2))

/-- If `κ` is irreducible on a finite state space `S`, then
`ProbabilityTheory.transitionChainKernel κ` is irreducible on
`ProbabilityTheory.SupportedEdge κ`. -/
theorem isIrreducible_transitionChainKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    IsIrreducible Measure.count (transitionChainKernel κ) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro e' e
  obtain ⟨n, hn⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) e'.head e.tail
  exact reaches_transitionChainKernel_of_pow_pos κ n e' e hn

instance instIsIrreducibleTransitionChainKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    IsIrreducible Measure.count (transitionChainKernel κ) :=
  isIrreducible_transitionChainKernel κ

end TransitionChain

/-! ### 2. Transition-Chain Hitting Times and First-Step Poisson Equation -/

section HittingTimes

/-- The expected hitting time `𝔼[inf {i ≥ 2 : Y_i = e} | Y_1 = e']` of edge `e` starting from
edge `e'` under `ProbabilityTheory.transitionChainKernel κ`, valued in `ℝ≥0∞`. -/
noncomputable def transitionEdgeHittingTime {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (e e' : SupportedEdge κ) : ℝ≥0∞ :=
  1 + ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω {e} 1)
    ∂markovChainLaw (Measure.dirac e') (transitionChainKernel κ)

/-- Definitional expansion of `ProbabilityTheory.transitionEdgeHittingTime`. -/
theorem transitionEdgeHittingTime_def {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (e e' : SupportedEdge κ) :
    transitionEdgeHittingTime κ e e' =
      1 + ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω {e} 1)
        ∂markovChainLaw (Measure.dirac e') (transitionChainKernel κ) := rfl

/-- The worst-case expected hitting time `\max_{e, e'} 𝔼[inf {i ≥ 2 : Y_i = e} | Y_1 = e']`
of the transition chain of `κ`. -/
noncomputable def transitionHittingTime {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] : ℝ :=
  (⨆ e : SupportedEdge κ, ⨆ e' : SupportedEdge κ, transitionEdgeHittingTime κ e e').toReal

/-- Definitional expansion of `ProbabilityTheory.transitionHittingTime`. -/
theorem transitionHittingTime_def {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    transitionHittingTime κ =
      (⨆ e : SupportedEdge κ, ⨆ e' : SupportedEdge κ, transitionEdgeHittingTime κ e e').toReal :=
  rfl

private lemma hittingAfter_zero_eq_one_of_ne {α : Type*} {x : α} {ω : ℕ → α}
    (hω : ω 0 ≠ x) :
    Function.hittingAfter ω {x} 0 = Function.hittingAfter ω {x} 1 := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [Function.hittingAfter_le_iff (t := m), Function.hittingAfter_le_iff (t := m)]
  constructor
  · rintro ⟨j, ⟨_, hjm⟩, hjx⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd (Set.mem_singleton_iff.mp hjx) hω
    · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjx⟩
  · rintro ⟨j, ⟨_, hjm⟩, hjx⟩
    exact ⟨j, ⟨Nat.zero_le j, hjm⟩, hjx⟩

private lemma transitionEdgeHittingTime_eq_one_add_meanHittingTime_of_ne {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {e e' : SupportedEdge κ} (hne : e' ≠ e) :
    transitionEdgeHittingTime κ e e' =
      1 + (transitionChainKernel κ).meanHittingTime e' e := by
  rw [transitionEdgeHittingTime_def, Kernel.meanHittingTime_def, Kernel.meanSetHittingTime_def]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [(transitionChainKernel κ).ae_eval_zero_eq_self e'] with ω hω
  rw [hittingAfter_zero_eq_one_of_ne (hω ▸ hne)]

private lemma lintegral_hittingAfter_one_eq_transition {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (e e' : SupportedEdge κ) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω {e} 1)
        ∂markovChainLaw (Measure.dirac e') (transitionChainKernel κ) =
      1 + ∑ e'' ∈ Finset.univ.erase e,
        transitionChainKernel κ e' {e''} *
          (transitionChainKernel κ).meanHittingTime e'' e := by
  let K := transitionChainKernel κ
  have hshift_eq : ∀ ω : ℕ → SupportedEdge κ,
      ENat.toENNReal (Function.hittingAfter ω {e} 1) =
        1 + ENat.toENNReal (Function.hittingAfter ((shift (SupportedEdge κ))^[1] ω) {e} 0) :=
    fun ω ↦ by
      rw [Function.iterate_one, Kernel.hittingAfter_one_eq_one_add_shift]
      exact (ENat.toENNReal_add 1 _).trans (by rw [ENat.toENNReal_one])
  have hmeas : Measurable fun ω : ℕ → SupportedEdge κ ↦
      ENat.toENNReal (Function.hittingAfter ω {e} 0) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton e)).measurable'
  have h1 :
      ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω {e} 1)
          ∂markovChainLaw (Measure.dirac e') K =
        1 + ∫⁻ e'', K.meanHittingTime e'' e ∂(K e') := by
    simp_rw [hshift_eq]
    rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ, mul_one,
      ← MeasureTheory.lintegral_map hmeas (measurable_shift_iterate 1),
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind K.measurable,
      K.lintegral_hittingAfter_markovChainLaw_eq (K e') (measurableSet_singleton e)]
    simp_rw [K.meanSetHittingTime_singleton]
  rw [h1]
  congr 1
  rw [lintegral_fintype]
  have hcomm :
      (∑ e'' : SupportedEdge κ, K.meanHittingTime e'' e * K e' {e''}) =
        ∑ e'' : SupportedEdge κ, K e' {e''} * K.meanHittingTime e'' e :=
    Finset.sum_congr rfl fun e'' _ ↦ mul_comm _ _
  rw [hcomm, ← Finset.add_sum_erase Finset.univ
    (fun e'' ↦ K e' {e''} * K.meanHittingTime e'' e) (Finset.mem_univ e),
    K.meanHittingTime_self e, mul_zero, zero_add]

private lemma meanHittingTime_ne_top_of_pos_step {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (K : Kernel α α) [IsMarkovKernel K]
    [IsIrreducible Measure.count K] {x y : α} (hxy : 0 < K x {y}) :
    K.meanHittingTime y x ≠ ⊤ := by
  have hfin : Fintype α := Fintype.ofFinite α
  have hrec : K.meanReturnTime x < ⊤ := (K.isPositiveRecurrent_of_finite x).meanReturnTime_lt_top
  rw [K.meanReturnTime_eq_one_add_lintegral_meanHittingTime x, lintegral_fintype] at hrec
  intro htop
  have hsum_top : (∑ z : α, K.meanHittingTime z x * K x {z}) = ⊤ := by
    rw [← top_le_iff]
    calc (⊤ : ℝ≥0∞)
        = K.meanHittingTime y x * K x {y} := by
            rw [htop, ENNReal.top_mul hxy.ne']
      _ ≤ ∑ z : α, K.meanHittingTime z x * K x {z} :=
            Finset.single_le_sum (f := fun z ↦ K.meanHittingTime z x * K x {z})
              (fun _ _ ↦ zero_le) (Finset.mem_univ y)
  simp [hsum_top] at hrec

private lemma meanHittingTime_ne_top_of_isIrreducible_local {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (K : Kernel α α) [IsMarkovKernel K]
    [IsIrreducible Measure.count K] (x y : α) :
    K.meanHittingTime x y ≠ ⊤ := by
  have hfin : Fintype α := Fintype.ofFinite α
  obtain ⟨n, hn⟩ := Kernel.exists_pos_pow_apply_singleton (κ := K) y x
  induction n generalizing x with
  | zero =>
    have heq : x = y := by
      by_contra hne
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simpa using Ne.symm hne)] at hn
      exact lt_irrefl 0 hn
    subst heq
    simp
  | succ n ih =>
    have hpow : (K ^ (n + 1)) y {x} = ∑ z : α, K z {x} * (K ^ n) y {z} := by
      rw [add_comm n 1, Kernel.pow_add K 1 n, pow_one,
        Kernel.comp_apply' _ _ _ (measurableSet_singleton _), lintegral_fintype]
    have hex : ∃ z : α, K z {x} * (K ^ n) y {z} ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : (K ^ (n + 1)) y {x} = 0 := by
        rw [hpow]
        exact Finset.sum_eq_zero fun z _ ↦ hall z
      exact hn.ne' hzero
    obtain ⟨z, hz⟩ := hex
    obtain ⟨hz2, hz1⟩ := mul_ne_zero_iff.mp hz
    have hzy : K.meanHittingTime z y ≠ ⊤ := ih z (pos_iff_ne_zero.mpr hz1)
    have hxz : K.meanHittingTime x z ≠ ⊤ :=
      meanHittingTime_ne_top_of_pos_step K (pos_iff_ne_zero.mpr hz2)
    exact ((K.meanHittingTime_triangle x z y).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hxz.lt_top, hzy.lt_top⟩)).ne

/-- On a finite irreducible Markov chain, every pairwise transition-chain hitting time
`ProbabilityTheory.transitionEdgeHittingTime κ e e'` is finite (`< ⊤`). -/
theorem transitionEdgeHittingTime_lt_top {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (e e' : SupportedEdge κ) :
    transitionEdgeHittingTime κ e e' < ⊤ := by
  rw [transitionEdgeHittingTime_def, lintegral_hittingAfter_one_eq_transition]
  refine ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩⟩
  rw [ENNReal.sum_lt_top]
  intro e'' _
  exact ENNReal.mul_lt_top (measure_lt_top _ _)
    (meanHittingTime_ne_top_of_isIrreducible_local (transitionChainKernel κ) e'' e).lt_top

private lemma two_le_transitionEdgeHittingTime {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (e e' : SupportedEdge κ) :
    2 ≤ transitionEdgeHittingTime κ e e' := by
  rw [transitionEdgeHittingTime_def, lintegral_hittingAfter_one_eq_transition, ← add_assoc,
    one_add_one_eq_two]
  exact le_self_add

private lemma iSup_transitionEdgeHittingTime_lt_top {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    (⨆ e : SupportedEdge κ, ⨆ e' : SupportedEdge κ, transitionEdgeHittingTime κ e e') < ⊤ := by
  rcases isEmpty_or_nonempty (SupportedEdge κ) with hE | hE
  · simp
  · have hrow : ∀ e : SupportedEdge κ,
        (⨆ e' : SupportedEdge κ, transitionEdgeHittingTime κ e e') < ⊤ := fun e ↦ by
      obtain ⟨e'₀, he'₀⟩ := Finite.exists_max (fun e' ↦ transitionEdgeHittingTime κ e e')
      exact (iSup_le he'₀).trans_lt (transitionEdgeHittingTime_lt_top κ e e'₀)
    obtain ⟨e₀, he₀⟩ := Finite.exists_max
      (fun e ↦ ⨆ e' : SupportedEdge κ, transitionEdgeHittingTime κ e e')
    exact (iSup_le he₀).trans_lt (hrow e₀)

/-- On a finite nonempty irreducible Markov chain, the worst-case transition-chain hitting time
satisfies `2 ≤ ProbabilityTheory.transitionHittingTime κ`. -/
theorem two_le_transitionHittingTime {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    2 ≤ transitionHittingTime κ := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty (SupportedEdge κ))
  have hle : (2 : ℝ≥0∞) ≤
      ⨆ e : SupportedEdge κ, ⨆ e' : SupportedEdge κ, transitionEdgeHittingTime κ e e' :=
    (two_le_transitionEdgeHittingTime κ e₀ e₀).trans
      (le_iSup_of_le e₀ (le_iSup (fun e' ↦ transitionEdgeHittingTime κ e₀ e') e₀))
  have htop :
      (⨆ e : SupportedEdge κ, ⨆ e' : SupportedEdge κ, transitionEdgeHittingTime κ e e') ≠ ⊤ :=
    (iSup_transitionEdgeHittingTime_lt_top κ).ne
  simpa [transitionHittingTime_def] using ENNReal.toReal_mono htop hle

/-- **First-step Poisson equation for transition-chain hitting times.** For all supported edges
`e, e'`, `(transitionEdgeHittingTime κ e e').toReal - 1` equals
`1 + ∑ e'' ∈ Finset.univ.erase e, (transitionChainKernel κ e' {e''}).toReal *`
`((transitionEdgeHittingTime κ e e'').toReal - 1)`. -/
theorem transitionEdgeHittingTime_poisson {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (e e' : SupportedEdge κ) :
    (transitionEdgeHittingTime κ e e').toReal - 1 =
      1 + ∑ e'' ∈ Finset.univ.erase e,
        (transitionChainKernel κ e' {e''}).toReal *
          ((transitionEdgeHittingTime κ e e'').toReal - 1) := by
  let K := transitionChainKernel κ
  have hfin : ∀ e'' : SupportedEdge κ, K.meanHittingTime e'' e ≠ ⊤ :=
    fun e'' ↦ meanHittingTime_ne_top_of_isIrreducible_local K e'' e
  have hsum_ne :
      (∑ e'' ∈ Finset.univ.erase e, K e' {e''} * K.meanHittingTime e'' e) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun e'' _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (hfin e'')
  have heq_enn :
      transitionEdgeHittingTime κ e e' =
        1 + (1 + ∑ e'' ∈ Finset.univ.erase e, K e' {e''} * K.meanHittingTime e'' e) := by
    rw [transitionEdgeHittingTime_def, lintegral_hittingAfter_one_eq_transition]
  have htoReal :
      (transitionEdgeHittingTime κ e e').toReal =
        1 + (1 + ∑ e'' ∈ Finset.univ.erase e,
          (K e' {e''}).toReal * (K.meanHittingTime e'' e).toReal) := by
    rw [heq_enn,
      ENNReal.toReal_add ENNReal.one_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hsum_ne⟩),
      ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun e'' _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (hfin e''))]
    simp_rw [ENNReal.toReal_mul]
  have hsub1 :
      (transitionEdgeHittingTime κ e e').toReal - 1 =
        1 + ∑ e'' ∈ Finset.univ.erase e,
          (K e' {e''}).toReal * (K.meanHittingTime e'' e).toReal := by
    linarith
  rw [hsub1]
  congr 1
  refine Finset.sum_congr rfl fun e'' he'' ↦ ?_
  have hne : e'' ≠ e := (Finset.mem_erase.mp he'').1
  have he''_eq :
      (transitionEdgeHittingTime κ e e'').toReal = 1 + (K.meanHittingTime e'' e).toReal := by
    rw [transitionEdgeHittingTime_eq_one_add_meanHittingTime_of_ne κ hne,
      ENNReal.toReal_add ENNReal.one_ne_top (hfin e''), ENNReal.toReal_one]
  congr 1
  linarith

end HittingTimes

/-! ### 3. Backward Value Function and Oscillation Bound -/

section ValueOscillation

/-- Expected `(m + 1)`-step cumulative edge reward starting from `e : SupportedEdge κ` under
`ProbabilityTheory.transitionChainKernel κ`. -/
noncomputable def edgeRewardValue {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (g : S × S → ℝ) (m : ℕ) (e : SupportedEdge κ) : ℝ :=
  ∫ ω, ∑ i ∈ Finset.range (m + 1), g (ω i).toProd
    ∂markovChainLaw (Measure.dirac e) (transitionChainKernel κ)

/-- Definitional expansion of `ProbabilityTheory.edgeRewardValue`. -/
theorem edgeRewardValue_def {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (g : S × S → ℝ) (m : ℕ) (e : SupportedEdge κ) :
    edgeRewardValue κ g m e =
      ∫ ω, ∑ i ∈ Finset.range (m + 1), g (ω i).toProd
        ∂markovChainLaw (Measure.dirac e) (transitionChainKernel κ) := rfl

private lemma integrable_edgeRewardSum {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S)
    (g : S × S → ℝ) (k : ℕ) (μ : Measure (ℕ → SupportedEdge κ)) [IsFiniteMeasure μ] :
    Integrable (fun ω : ℕ → SupportedEdge κ ↦ ∑ i ∈ Finset.range k, g (ω i).toProd) μ := by
  have hfin : Fintype S := Fintype.ofFinite S
  let B : ℝ := ∑ e : SupportedEdge κ, |g e.toProd|
  have hmeas : Measurable fun ω : ℕ → SupportedEdge κ ↦
      ∑ i ∈ Finset.range k, g (ω i).toProd :=
    Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_of_countable (fun e : SupportedEdge κ ↦ g e.toProd)).comp (measurable_pi_apply i)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((k : ℝ) * B) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  calc |∑ i ∈ Finset.range k, g (ω i).toProd|
      ≤ ∑ i ∈ Finset.range k, |g (ω i).toProd| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, B := Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (fun e _ ↦ abs_nonneg (g e.toProd)) (Finset.mem_univ (ω i))
    _ = (k : ℝ) * B := by simp

private lemma integral_markovChainLaw_eq_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (μ₀ : Measure (SupportedEdge κ)) [IsFiniteMeasure μ₀]
    {F : (ℕ → SupportedEdge κ) → ℝ}
    (hF : ∀ μ : Measure (ℕ → SupportedEdge κ), IsFiniteMeasure μ → Integrable F μ) :
    ∫ ω, F ω ∂markovChainLaw μ₀ (transitionChainKernel κ) =
      ∑ e : SupportedEdge κ, (μ₀ {e}).toReal *
        ∫ ω, F ω ∂markovChainLaw (Measure.dirac e) (transitionChainKernel κ) := by
  let K := transitionChainKernel κ
  have hcomp : IsFiniteMeasure (K.markovChainKernel ∘ₘ μ₀) := by
    rw [← Measure.markovChainLaw_eq_comp]
    infer_instance
  rw [Measure.markovChainLaw_eq_comp,
    Measure.integral_bind K.markovChainKernel.measurable.aemeasurable (hF _ hcomp),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_eq_mul, Measure.real, K.markovChainKernel_apply e]

/-- At horizon `0` (`1`-step reward), `ProbabilityTheory.edgeRewardValue κ g 0 e` equals
`g e.toProd`. -/
@[simp, grind =]
theorem edgeRewardValue_zero {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (g : S × S → ℝ) (e : SupportedEdge κ) :
    edgeRewardValue κ g 0 e = g e.toProd := by
  rw [edgeRewardValue_def]
  have hae :
      (fun ω : ℕ → SupportedEdge κ ↦ ∑ i ∈ Finset.range 1, g (ω i).toProd) =ᵐ[
        markovChainLaw (Measure.dirac e) (transitionChainKernel κ)]
        fun _ ↦ g e.toProd := by
    filter_upwards [(transitionChainKernel κ).ae_eval_zero_eq_self e] with ω hω
    simp [hω]
  rw [integral_congr_ae hae, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul]

/-- Backward Bellman recursion for `ProbabilityTheory.edgeRewardValue`. -/
theorem edgeRewardValue_succ {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (g : S × S → ℝ) (m : ℕ) (e : SupportedEdge κ) :
    edgeRewardValue κ g (m + 1) e =
      g e.toProd + ∑ e'' : SupportedEdge κ,
        (transitionChainKernel κ e {e''}).toReal * edgeRewardValue κ g m e'' := by
  let K := transitionChainKernel κ
  rw [edgeRewardValue_def]
  have hsplit :
      (fun ω : ℕ → SupportedEdge κ ↦ ∑ i ∈ Finset.range (m + 2), g (ω i).toProd) =
        fun ω ↦ g (ω 0).toProd + ∑ i ∈ Finset.range (m + 1), g (ω (i + 1)).toProd :=
    funext fun ω ↦ (Finset.sum_range_succ' (fun i ↦ g (ω i).toProd) (m + 1)).trans (add_comm _ _)
  have hint0 :
      Integrable (fun ω : ℕ → SupportedEdge κ ↦ g (ω 0).toProd)
        (markovChainLaw (Measure.dirac e) K) := by
    simpa using integrable_edgeRewardSum κ g 1 (markovChainLaw (Measure.dirac e) K)
  have hint1 :
      Integrable (fun ω : ℕ → SupportedEdge κ ↦ ∑ i ∈ Finset.range (m + 1), g (ω (i + 1)).toProd)
        (markovChainLaw (Measure.dirac e) K) := by
    have hcomp :
        (fun ω : ℕ → SupportedEdge κ ↦ ∑ i ∈ Finset.range (m + 1), g (ω (i + 1)).toProd) =
          (fun ω : ℕ → SupportedEdge κ ↦ ∑ i ∈ Finset.range (m + 1), g (ω i).toProd) ∘
            (shift (SupportedEdge κ))^[1] := rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ (measurable_shift_iterate 1).aemeasurable).mp ?_
    · exact (integrable_edgeRewardSum κ g (m + 1) _).aestronglyMeasurable
    · rw [Measure.markovChainLaw_map_shift_iterate]
      exact integrable_edgeRewardSum κ g (m + 1) _
  rw [hsplit, integral_add hint0 hint1]
  congr 1
  · have hae :
        (fun ω : ℕ → SupportedEdge κ ↦ g (ω 0).toProd) =ᵐ[markovChainLaw (Measure.dirac e) K]
          fun _ ↦ g e.toProd := by
      filter_upwards [K.ae_eval_zero_eq_self e] with ω hω
      rw [hω]
    rw [integral_congr_ae hae, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul]
  · let F : (ℕ → SupportedEdge κ) → ℝ := fun ω ↦ ∑ i ∈ Finset.range (m + 1), g (ω i).toProd
    have hmap :
        ∫ ω, F ((shift (SupportedEdge κ))^[1] ω) ∂markovChainLaw (Measure.dirac e) K =
          ∫ ω, F ω ∂((markovChainLaw (Measure.dirac e) K).map (shift (SupportedEdge κ))^[1]) :=
      (integral_map (measurable_shift_iterate 1).aemeasurable
        (integrable_edgeRewardSum κ g (m + 1) _).aestronglyMeasurable).symm
    rw [show (∫ ω, ∑ i ∈ Finset.range (m + 1), g (ω (i + 1)).toProd
          ∂markovChainLaw (Measure.dirac e) K) =
        ∫ ω, F ((shift (SupportedEdge κ))^[1] ω) ∂markovChainLaw (Measure.dirac e) K from rfl,
      hmap, Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind K.measurable,
      integral_markovChainLaw_eq_sum κ (K e) (fun μ _ ↦ integrable_edgeRewardSum κ g (m + 1) μ)]
    rfl

private lemma sum_toReal_transitionChainKernel_eq_one {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (e : SupportedEdge κ) :
    ∑ e'' : SupportedEdge κ, (transitionChainKernel κ e {e''}).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun e'' _ ↦ measure_ne_top _ _),
    sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

/-- **Backward value-function oscillation bound.** For any edge reward `g : S × S → ℝ` taking
values in `[a, b]`, the `(m + 1)`-step value function `ProbabilityTheory.edgeRewardValue κ g m`
has oscillation at most `(b - a) * ProbabilityTheory.transitionHittingTime κ` across all
supported edges `e, e'`. -/
theorem abs_edgeRewardValue_sub_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (g : S × S → ℝ) {a b : ℝ}
    (hg : ∀ u v, g (u, v) ∈ Set.Icc a b) (m : ℕ) (e e' : SupportedEdge κ) :
    |edgeRewardValue κ g m e' - edgeRewardValue κ g m e| ≤
      (b - a) * transitionHittingTime κ := by
  let K := transitionChainKernel κ
  let g₀ : S × S → ℝ := fun p ↦ g p - a
  let φ := edgeRewardValue κ g
  let φ₀ := edgeRewardValue κ g₀
  have hba : 0 ≤ b - a := sub_nonneg.mpr ((hg e.head e.tail).1.trans (hg e.head e.tail).2)
  have hg₀_nonneg : ∀ u : SupportedEdge κ, 0 ≤ g₀ u.toProd :=
    fun u ↦ sub_nonneg.mpr (hg u.head u.tail).1
  have hg₀_le : ∀ u : SupportedEdge κ, g₀ u.toProd ≤ b - a :=
    fun u ↦ sub_le_sub_right (hg u.head u.tail).2 a
  have hshift_val : ∀ (k : ℕ) (u : SupportedEdge κ),
      φ₀ k u = φ k u - ((k + 1 : ℕ) : ℝ) * a := by
    intro k
    induction k with
    | zero =>
      intro u
      dsimp only [φ₀, φ, g₀]
      rw [edgeRewardValue_zero, edgeRewardValue_zero]
      ring
    | succ k ih =>
      intro u
      rw [show φ₀ (k + 1) u = g₀ u.toProd + ∑ v : SupportedEdge κ, (K u {v}).toReal * φ₀ k v from
          edgeRewardValue_succ κ g₀ k u,
        show φ (k + 1) u = g u.toProd + ∑ v : SupportedEdge κ, (K u {v}).toReal * φ k v from
          edgeRewardValue_succ κ g k u]
      dsimp only [K]
      simp_rw [ih, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_toReal_transitionChainKernel_eq_one κ u, one_mul]
      dsimp only [g₀]
      push_cast
      ring
  have hmono : ∀ (k : ℕ) (u : SupportedEdge κ), φ₀ k u ≤ φ₀ (k + 1) u := by
    intro k
    induction k with
    | zero =>
      intro u
      rw [show φ₀ 0 u = g₀ u.toProd from edgeRewardValue_zero κ g₀ u,
        show φ₀ 1 u = g₀ u.toProd + ∑ v : SupportedEdge κ, (K u {v}).toReal * φ₀ 0 v from
          edgeRewardValue_succ κ g₀ 0 u]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ ?_)
      rw [show φ₀ 0 v = g₀ v.toProd from edgeRewardValue_zero κ g₀ v]
      exact mul_nonneg ENNReal.toReal_nonneg (hg₀_nonneg v)
    | succ k ih =>
      intro u
      rw [show φ₀ (k + 1) u = g₀ u.toProd + ∑ v : SupportedEdge κ, (K u {v}).toReal * φ₀ k v from
          edgeRewardValue_succ κ g₀ k u,
        show φ₀ (k + 2) u =
            g₀ u.toProd + ∑ v : SupportedEdge κ, (K u {v}).toReal * φ₀ (k + 1) v from
          edgeRewardValue_succ κ g₀ (k + 1) u]
      gcongr with v
      exact ih v
  let h : SupportedEdge κ → SupportedEdge κ → ℝ :=
    fun u v ↦ (transitionEdgeHittingTime κ u v).toReal - 1
  have hone_le_h : ∀ u v : SupportedEdge κ, 1 ≤ h u v := fun u v ↦ by
    have h2 : (2 : ℝ) ≤ (transitionEdgeHittingTime κ u v).toReal := by
      have hm := ENNReal.toReal_mono (transitionEdgeHittingTime_lt_top κ u v).ne
        (two_le_transitionEdgeHittingTime κ u v)
      rwa [ENNReal.toReal_ofNat] at hm
    dsimp only [h]
    linarith
  have hle_H : ∀ u v : SupportedEdge κ, h u v ≤ transitionHittingTime κ := fun u v ↦ by
    have hsup : (transitionEdgeHittingTime κ u v).toReal ≤ transitionHittingTime κ :=
      ENNReal.toReal_mono (iSup_transitionEdgeHittingTime_lt_top κ).ne
        (le_iSup_of_le u (le_iSup (fun w ↦ transitionEdgeHittingTime κ u w) v))
    dsimp only [h]
    linarith
  have hosc₀ : ∀ (k : ℕ) (u v : SupportedEdge κ), φ₀ k v - φ₀ k u ≤ (b - a) * h u v := by
    intro k
    induction k with
    | zero =>
      intro u v
      rw [show φ₀ 0 v = g₀ v.toProd from edgeRewardValue_zero κ g₀ v,
        show φ₀ 0 u = g₀ u.toProd from edgeRewardValue_zero κ g₀ u]
      calc g₀ v.toProd - g₀ u.toProd
          ≤ (b - a) - 0 := sub_le_sub (hg₀_le v) (hg₀_nonneg u)
        _ = (b - a) * 1 := by ring
        _ ≤ (b - a) * h u v := mul_le_mul_of_nonneg_left (hone_le_h u v) hba
    | succ k ih =>
      intro u v
      have hstep :
          φ₀ (k + 1) v - φ₀ (k + 1) u ≤ φ₀ (k + 1) v - φ₀ k u :=
        sub_le_sub_left (hmono k u) _
      have hsum_w :
          (∑ w : SupportedEdge κ, (transitionChainKernel κ v {w}).toReal * φ₀ k w) - φ₀ k u =
            ∑ w ∈ Finset.univ.erase u,
              (transitionChainKernel κ v {w}).toReal * (φ₀ k w - φ₀ k u) := by
        calc (∑ w : SupportedEdge κ, (transitionChainKernel κ v {w}).toReal * φ₀ k w) - φ₀ k u
            = (∑ w : SupportedEdge κ, (transitionChainKernel κ v {w}).toReal * φ₀ k w) -
                (∑ w : SupportedEdge κ, (transitionChainKernel κ v {w}).toReal) * φ₀ k u := by
              rw [sum_toReal_transitionChainKernel_eq_one κ v, one_mul]
          _ = ∑ w : SupportedEdge κ,
                (transitionChainKernel κ v {w}).toReal * (φ₀ k w - φ₀ k u) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun w _ ↦ (mul_sub _ _ _).symm
          _ = ∑ w ∈ Finset.univ.erase u,
                (transitionChainKernel κ v {w}).toReal * (φ₀ k w - φ₀ k u) := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun w ↦ (transitionChainKernel κ v {w}).toReal * (φ₀ k w - φ₀ k u))
                (Finset.mem_univ u), sub_self, mul_zero, zero_add]
      have hexpand :
          φ₀ (k + 1) v - φ₀ k u =
            g₀ v.toProd + ∑ w ∈ Finset.univ.erase u, (K v {w}).toReal * (φ₀ k w - φ₀ k u) := by
        rw [show φ₀ (k + 1) v = g₀ v.toProd + ∑ w : SupportedEdge κ, (K v {w}).toReal * φ₀ k w from
            edgeRewardValue_succ κ g₀ k v]
        dsimp only [K]
        rw [add_sub_assoc, hsum_w]
      have hsum_le :
          g₀ v.toProd + ∑ w ∈ Finset.univ.erase u, (K v {w}).toReal * (φ₀ k w - φ₀ k u) ≤
            (b - a) + ∑ w ∈ Finset.univ.erase u, (K v {w}).toReal * ((b - a) * h u w) := by
        refine add_le_add (hg₀_le v) (Finset.sum_le_sum fun w _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left (ih u w) ENNReal.toReal_nonneg
      have hfact :
          (b - a) + ∑ w ∈ Finset.univ.erase u, (K v {w}).toReal * ((b - a) * h u w) =
            (b - a) * (1 + ∑ w ∈ Finset.univ.erase u, (K v {w}).toReal * h u w) := by
        rw [mul_add, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      have hpoiss :
          1 + ∑ w ∈ Finset.univ.erase u, (K v {w}).toReal * h u w = h u v :=
        (transitionEdgeHittingTime_poisson κ u v).symm
      exact hstep.trans (hexpand.le.trans (hsum_le.trans (hfact.trans (congrArg _ hpoiss)).le))
  have hdiff_eq : ∀ u v : SupportedEdge κ, φ m v - φ m u = φ₀ m v - φ₀ m u := fun u v ↦ by
    rw [hshift_val m v, hshift_val m u]
    ring
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rw [hdiff_eq e e']
    exact (hosc₀ m e e').trans (mul_le_mul_of_nonneg_left (hle_H e e') hba)
  · rw [hdiff_eq e' e]
    exact (hosc₀ m e' e).trans (mul_le_mul_of_nonneg_left (hle_H e' e) hba)

end ValueOscillation

/-! ### 4. Backward Exponential-Moment Induction and Moulos's Edge Hoeffding Inequality -/

section HoeffdingInequality

private lemma integrable_exp_mul_edgeSum_sub {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S)
    (g : S × S → ℝ) (k : ℕ) (μ : Measure (ℕ → SupportedEdge κ)) [IsFiniteMeasure μ]
    (lam c₀ : ℝ) :
    Integrable (fun ω : ℕ → SupportedEdge κ ↦
      Real.exp (lam * ((∑ i ∈ Finset.range k, g (ω i).toProd) - c₀))) μ := by
  have hfin : Fintype S := Fintype.ofFinite S
  let B : ℝ := ∑ e : SupportedEdge κ, |g e.toProd|
  have hmeas : Measurable fun ω : ℕ → SupportedEdge κ ↦
      Real.exp (lam * ((∑ i ∈ Finset.range k, g (ω i).toProd) - c₀)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_of_countable (fun e : SupportedEdge κ ↦ g e.toProd)).comp
          (measurable_pi_apply i)).sub measurable_const))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (|lam| * ((k : ℝ) * B + |c₀|))) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc lam * ((∑ i ∈ Finset.range k, g (ω i).toProd) - c₀)
      ≤ |lam * ((∑ i ∈ Finset.range k, g (ω i).toProd) - c₀)| := le_abs_self _
    _ = |lam| * |(∑ i ∈ Finset.range k, g (ω i).toProd) - c₀| := abs_mul _ _
    _ ≤ |lam| * (|∑ i ∈ Finset.range k, g (ω i).toProd| + |c₀|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ |lam| * ((k : ℝ) * B + |c₀|) := by
        gcongr
        calc |∑ i ∈ Finset.range k, g (ω i).toProd|
            ≤ ∑ i ∈ Finset.range k, |g (ω i).toProd| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range k, B := Finset.sum_le_sum fun i _ ↦
              Finset.single_le_sum (fun e _ ↦ abs_nonneg (g e.toProd)) (Finset.mem_univ (ω i))
          _ = (k : ℝ) * B := by simp

private lemma integral_exp_mul_edgeSum_sub_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {g : S × S → ℝ} {a b : ℝ}
    (hg : ∀ u v, g (u, v) ∈ Set.Icc a b) (m : ℕ)
    (μ₀ : Measure (SupportedEdge κ)) [IsProbabilityMeasure μ₀] (lam : ℝ) :
    ∫ ω, Real.exp (lam * ((∑ i ∈ Finset.range (m + 1), g (ω i).toProd) -
        ∫ ω', (∑ i ∈ Finset.range (m + 1), g (ω' i).toProd)
          ∂markovChainLaw μ₀ (transitionChainKernel κ)))
        ∂markovChainLaw μ₀ (transitionChainKernel κ) ≤
      Real.exp (((1 / 4 : ℝ) * (m + 1 : ℕ) * (b - a) ^ 2 *
        (transitionHittingTime κ) ^ 2) * lam ^ 2 / 2) := by
  let K := transitionChainKernel κ
  let E := SupportedEdge κ
  let Sfn : ℕ → (ℕ → E) → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, g (ω i).toProd
  have hmean_eq : ∀ (k : ℕ) (μ : Measure E) [IsProbabilityMeasure μ],
      ∫ ω, Sfn (k + 1) ω ∂markovChainLaw μ K =
        ∑ e : E, (μ {e}).toReal * edgeRewardValue κ g k e := fun k μ _ ↦
    integral_markovChainLaw_eq_sum κ μ (fun ν _ ↦ integrable_edgeRewardSum κ g (k + 1) ν)
  induction m generalizing μ₀ with
  | zero =>
    have hmeas0 : Measurable (fun ω : ℕ → E ↦ ω 0) := measurable_pi_apply 0
    have hmeas_g : Measurable (fun e : E ↦ g e.toProd) := measurable_of_countable _
    have hmap_mean :
        ∫ ω', g (ω' 0).toProd ∂markovChainLaw μ₀ K = ∫ e, g e.toProd ∂μ₀ := by
      rw [← integral_map hmeas0.aemeasurable hmeas_g.aestronglyMeasurable,
        markovChainLaw_map_eval_zero]
    have hmap_exp :
        ∫ ω, Real.exp (lam * (g (ω 0).toProd - ∫ e, g e.toProd ∂μ₀)) ∂markovChainLaw μ₀ K =
          ∫ e, Real.exp (lam * (g e.toProd - ∫ e', g e'.toProd ∂μ₀)) ∂μ₀ := by
      have hm : Measurable fun e : E ↦ Real.exp (lam * (g e.toProd - ∫ e', g e'.toProd ∂μ₀)) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (hmeas_g.sub measurable_const))
      rw [← integral_map hmeas0.aemeasurable hm.aestronglyMeasurable,
        markovChainLaw_map_eval_zero]
    have hosc : ∀ e₁ e₂ : E, |g e₁.toProd - g e₂.toProd| ≤ (b - a) * transitionHittingTime κ :=
      fun e₁ e₂ ↦ by
        simpa [edgeRewardValue_zero] using abs_edgeRewardValue_sub_le κ g hg 0 e₂ e₁
    have hhoeff := MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le
      μ₀ hmeas_g.aemeasurable hosc lam
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    rw [hmap_mean, hmap_exp]
    refine hhoeff.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  | succ m ih =>
    let M₀ : ℝ := ∫ ω', Sfn (m + 2) ω' ∂markovChainLaw μ₀ K
    have hM₀_eq : M₀ = ∫ e, edgeRewardValue κ g (m + 1) e ∂μ₀ := by
      dsimp only [M₀]
      rw [hmean_eq (m + 1) μ₀, integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [smul_eq_mul, Measure.real]
    have hdisj :
        (∫ ω, Real.exp (lam * (Sfn (m + 2) ω - M₀)) ∂markovChainLaw μ₀ K) =
          ∑ e : E, (μ₀ {e}).toReal *
            ∫ ω, Real.exp (lam * (Sfn (m + 2) ω - M₀)) ∂markovChainLaw (Measure.dirac e) K :=
      integral_markovChainLaw_eq_sum κ μ₀
        (fun ν _ ↦ integrable_exp_mul_edgeSum_sub κ g (m + 2) ν lam M₀)
    have hdirac_step : ∀ e : E,
        (∫ ω, Real.exp (lam * (Sfn (m + 2) ω - M₀)) ∂markovChainLaw (Measure.dirac e) K) ≤
          Real.exp (lam * (edgeRewardValue κ g (m + 1) e - M₀)) *
            Real.exp (((1 / 4 : ℝ) * (m + 1 : ℕ) * (b - a) ^ 2 *
              (transitionHittingTime κ) ^ 2) * lam ^ 2 / 2) := fun e ↦ by
      have hsplit_exp :
          (fun ω : ℕ → E ↦ Real.exp (lam * (Sfn (m + 2) ω - M₀))) =
            fun ω ↦ Real.exp (lam * (edgeRewardValue κ g (m + 1) e - M₀)) *
              Real.exp (lam * (Sfn (m + 2) ω - edgeRewardValue κ g (m + 1) e)) :=
        funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [hsplit_exp, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hval_succ :
          edgeRewardValue κ g (m + 1) e =
            g e.toProd + ∫ η', Sfn (m + 1) η' ∂markovChainLaw (K e) K := by
        rw [edgeRewardValue_succ, hmean_eq m (K e)]
      have hae :
          (fun ω : ℕ → E ↦
              Real.exp (lam * (Sfn (m + 2) ω - edgeRewardValue κ g (m + 1) e))) =ᵐ[
            markovChainLaw (Measure.dirac e) K]
            fun ω ↦ Real.exp (lam * (Sfn (m + 1) ((shift E)^[1] ω) -
              ∫ η', Sfn (m + 1) η' ∂markovChainLaw (K e) K)) := by
        filter_upwards [K.ae_eval_zero_eq_self e] with ω hω
        have hS : Sfn (m + 2) ω = g e.toProd + Sfn (m + 1) ((shift E)^[1] ω) := by
          dsimp only [Sfn]
          rw [Finset.sum_range_succ' (fun i ↦ g (ω i).toProd) (m + 1), add_comm, hω]
          rfl
        rw [hS, hval_succ]
        congr 2
        ring
      have hmap :
          (∫ ω, Real.exp (lam * (Sfn (m + 1) ((shift E)^[1] ω) -
              ∫ η', Sfn (m + 1) η' ∂markovChainLaw (K e) K))
              ∂markovChainLaw (Measure.dirac e) K) =
            ∫ η, Real.exp (lam * (Sfn (m + 1) η -
              ∫ η', Sfn (m + 1) η' ∂markovChainLaw (K e) K)) ∂markovChainLaw (K e) K := by
        have hmeas_exp : Measurable fun η : ℕ → E ↦
            Real.exp (lam * (Sfn (m + 1) η - ∫ η', Sfn (m + 1) η' ∂markovChainLaw (K e) K)) :=
          Real.continuous_exp.measurable.comp (measurable_const.mul
            ((Finset.measurable_fun_sum _ fun i _ ↦
              (measurable_of_countable (fun u : E ↦ g u.toProd)).comp
                (measurable_pi_apply i)).sub measurable_const))
        rw [← integral_map (measurable_shift_iterate 1).aemeasurable hmeas_exp.aestronglyMeasurable,
          Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind K.measurable]
      rw [integral_congr_ae hae, hmap]
      exact ih (K e)
    have hsum_le :
        (∑ e : E, (μ₀ {e}).toReal *
            ∫ ω, Real.exp (lam * (Sfn (m + 2) ω - M₀)) ∂markovChainLaw (Measure.dirac e) K) ≤
          (∑ e : E, (μ₀ {e}).toReal *
            Real.exp (lam * (edgeRewardValue κ g (m + 1) e - M₀))) *
            Real.exp (((1 / 4 : ℝ) * (m + 1 : ℕ) * (b - a) ^ 2 *
              (transitionHittingTime κ) ^ 2) * lam ^ 2 / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdirac_step e) ENNReal.toReal_nonneg
    have houter_eq :
        (∑ e : E, (μ₀ {e}).toReal * Real.exp (lam * (edgeRewardValue κ g (m + 1) e - M₀))) =
          ∫ e, Real.exp (lam * (edgeRewardValue κ g (m + 1) e -
            ∫ e', edgeRewardValue κ g (m + 1) e' ∂μ₀)) ∂μ₀ := by
      rw [← hM₀_eq, integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [smul_eq_mul, Measure.real]
    have hhoeff := MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le
      μ₀ (measurable_of_countable (edgeRewardValue κ g (m + 1))).aemeasurable
      (fun e₁ e₂ ↦ abs_edgeRewardValue_sub_le κ g hg (m + 1) e₂ e₁) lam
    have houter_le :
        (∑ e : E, (μ₀ {e}).toReal * Real.exp (lam * (edgeRewardValue κ g (m + 1) e - M₀))) ≤
          Real.exp (((b - a) * transitionHittingTime κ / 2) ^ 2 * lam ^ 2 / 2) :=
      houter_eq.le.trans hhoeff
    have hcomb :
        (∫ ω, Real.exp (lam * (Sfn (m + 2) ω - M₀)) ∂markovChainLaw μ₀ K) ≤
          Real.exp (((b - a) * transitionHittingTime κ / 2) ^ 2 * lam ^ 2 / 2) *
            Real.exp (((1 / 4 : ℝ) * (m + 1 : ℕ) * (b - a) ^ 2 *
              (transitionHittingTime κ) ^ 2) * lam ^ 2 / 2) :=
      hdisj.le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right houter_le (Real.exp_pos _).le))
    refine hcomb.trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring

private lemma ae_pos_step_markovChainLaw {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∀ i : ℕ, 0 < κ (ω i) {ω (i + 1)} := by
  have hfin : Fintype S := Fintype.ofFinite S
  refine ae_all_iff.mpr fun i ↦ ?_
  have hp : MeasurableSet {p : S × S | 0 < κ p.1 {p.2}} :=
    (Set.to_countable _).measurableSet
  refine (ae_map_iff (μ := markovChainLaw ν κ)
    (p := fun p : S × S ↦ 0 < κ p.1 {p.2})
    (f := fun ω : ℕ → S ↦ (ω i, ω (i + 1))) (by fun_prop) hp).mp ?_
  rw [markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
  exact ae_of_all _ fun y ↦ ae_iff_of_countable.mpr fun z hz ↦ pos_iff_ne_zero.mpr hz

private lemma hasLaw_edgePath_markovChainLaw {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsProbabilityMeasure ν] :
    let e₀ : SupportedEdge κ := Classical.arbitrary (SupportedEdge κ)
    let edgeOfPair : S × S → SupportedEdge κ :=
      fun p ↦ if h : 0 < κ p.2 {p.1} then SupportedEdge.mk p.1 p.2 h else e₀
    let edgePath : (ℕ → S) → ℕ → SupportedEdge κ :=
      fun ω i ↦ edgeOfPair (ω (i + 1), ω i)
    let μ₀ : Measure (SupportedEdge κ) :=
      (markovChainLaw ν κ).map (fun ω ↦ edgePath ω 0)
    HasLaw edgePath (markovChainLaw μ₀ (transitionChainKernel κ)) (markovChainLaw ν κ) := by
  intro e₀ edgeOfPair edgePath μ₀
  let P := markovChainLaw ν κ
  let K := transitionChainKernel κ
  have hmeas_pair : Measurable edgeOfPair := measurable_of_countable _
  have hmeas_coord : ∀ i : ℕ, Measurable (fun ω : ℕ → S ↦ edgePath ω i) :=
    fun i ↦ hmeas_pair.comp ((measurable_pi_apply (i + 1)).prodMk (measurable_pi_apply i))
  have hprob_μ₀ : IsProbabilityMeasure μ₀ :=
    ⟨by
      dsimp only [μ₀]
      rw [Measure.map_apply (hmeas_coord 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae_step : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < κ (ω i) {ω (i + 1)} :=
    ae_pos_step_markovChainLaw κ ν
  have hprefix_eq : ∀ (k : ℕ) (w : Fin (k + 1) → SupportedEdge κ),
      prefixLaw P (fun i ω ↦ edgePath ω i) (k + 1) {w} =
        ν {(w 0).tail} * κ (w 0).tail {(w 0).head} *
          ∏ i : Fin k, K (w i.castSucc) {w i.succ} := by
    intro k w
    rw [prefixLaw_singleton_eq_measure (fun i ↦ (hmeas_coord i).aemeasurable)]
    have hae_set :
        {ω : ℕ → S | ∀ i : Fin (k + 1), edgePath ω i = w i} =ᵐ[P]
          {ω : ℕ → S | ∀ i : Fin (k + 1), (ω (i + 1), ω i) = (w i).toProd} := by
      filter_upwards [hae_step] with ω hω
      exact forall_congr' fun i ↦ by
        have hi : 0 < κ (ω i) {ω (i + 1)} := hω i
        constructor
        · intro heq
          have hval := congrArg SupportedEdge.toProd heq
          simpa [edgePath, edgeOfPair, hi] using hval
        · intro heq
          have h1 : ω (i + 1) = (w i).head := congrArg Prod.fst heq
          have h2 : ω i = (w i).tail := congrArg Prod.snd heq
          apply SupportedEdge.ext
          · simpa [edgePath, edgeOfPair, hi] using h1
          · simpa [edgePath, edgeOfPair, hi] using h2
    rw [measure_congr hae_set]
    by_cases hchain : ∀ i : Fin k, (w i.succ).tail = (w i.castSucc).head
    · let v : Fin (k + 2) → S := Fin.cases (w 0).tail (fun j ↦ (w j).head)
      have hv_succ : ∀ j : Fin (k + 1), v j.succ = (w j).head :=
        fun j ↦ Fin.cases_succ j
      have hv_castSucc : ∀ j : Fin (k + 1), v j.castSucc = (w j).tail := by
        intro j
        induction j using Fin.cases with
        | zero => rfl
        | succ i =>
          have hcs : (i.succ : Fin (k + 1)).castSucc = (i.castSucc : Fin (k + 1)).succ := rfl
          rw [hcs]
          dsimp only [v]
          rw [Fin.cases_succ, ← hchain i]
      have hset_eq :
          {ω : ℕ → S | ∀ j : Fin (k + 1), (ω (j + 1), ω j) = (w j).toProd} =
            {ω : ℕ → S | ∀ m : Fin (k + 2), ω m = v m} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hω m
          induction m using Fin.cases with
          | zero => exact congrArg Prod.snd (hω 0)
          | succ j => exact congrArg Prod.fst (hω j)
        · intro hω j
          exact Prod.ext ((hω j.succ).trans (hv_succ j)) ((hω j.castSucc).trans (hv_castSucc j))
      rw [hset_eq, ← prefixLaw_singleton_eq_measure (X := fun i (ω : ℕ → S) ↦ ω i)
          (fun m ↦ (measurable_pi_apply m.val).aemeasurable),
        Measure.markovChainLaw_prefixLaw_singleton ν κ (k + 1) v,
        Fin.prod_univ_succ]
      have hv0 : v 0 = (w 0).tail := rfl
      have hv1 : v (0 : Fin (k + 1)).succ = (w 0).head := Fin.cases_succ 0
      rw [hv0, hv1, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcs : (i.succ : Fin (k + 1)).castSucc = (i.castSucc : Fin (k + 1)).succ := rfl
      rw [hcs]
      dsimp only [v, K]
      rw [Fin.cases_succ, Fin.cases_succ, transitionChainKernel_apply_singleton_of_eq κ (hchain i),
        hchain i]
    · push Not at hchain
      obtain ⟨i₀, hi₀⟩ := hchain
      have hempty :
          {ω : ℕ → S | ∀ j : Fin (k + 1), (ω (j + 1), ω j) = (w j).toProd} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hω
        have h1 := congrArg Prod.fst (hω i₀.castSucc)
        have h2 := congrArg Prod.snd (hω i₀.succ)
        have hidx : (i₀.succ : ℕ) = (i₀.castSucc : ℕ) + 1 := rfl
        rw [hidx] at h2
        exact hi₀ (h2.symm.trans h1)
      have hprod0 : (∏ i : Fin k, K (w i.castSucc) {w i.succ}) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (transitionChainKernel_apply_singleton_of_ne κ hi₀)
      rw [hempty, measure_empty, hprod0, mul_zero]
  have hμ₀_singleton : ∀ e : SupportedEdge κ,
      μ₀ {e} = ν {e.tail} * κ e.tail {e.head} := by
    intro e
    have h0 := hprefix_eq 0 (fun _ ↦ e)
    rw [prefixLaw_singleton_eq_measure (fun i ↦ (hmeas_coord i).aemeasurable)] at h0
    have hset0 :
        {ω : ℕ → S | ∀ i : Fin 1, edgePath ω i = e} =
          {ω : ℕ → S | edgePath ω 0 = e} := by
      ext ω
      simp
    have hprod0 : (∏ i : Fin 0, K ((fun _ : Fin 1 ↦ e) i.castSucc)
        {(fun _ : Fin 1 ↦ e) i.succ}) = 1 := Fin.prod_univ_zero _
    rw [hset0, hprod0, mul_one] at h0
    rw [← h0, Measure.map_apply (hmeas_coord 0) (measurableSet_singleton e)]
    rfl
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton μ₀ K
    (fun i ↦ (hmeas_coord i).aemeasurable)).mpr fun k w ↦ ?_
  rw [hprefix_eq k w, hμ₀_singleton (w 0)]

private lemma integrable_statePairReward {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsProbabilityMeasure ν] (g : S × S → ℝ) (i : ℕ) :
    Integrable (fun ω : ℕ → S ↦ g (ω (i + 1), ω i)) (markovChainLaw ν κ) := by
  have hfin : Fintype S := Fintype.ofFinite S
  let B : ℝ := ∑ p : S × S, |g p|
  have hmeas : Measurable fun ω : ℕ → S ↦ g (ω (i + 1), ω i) :=
    (measurable_of_countable g).comp ((measurable_pi_apply (i + 1)).prodMk (measurable_pi_apply i))
  refine Integrable.of_bound hmeas.aestronglyMeasurable B ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun p _ ↦ abs_nonneg (g p)) (Finset.mem_univ (ω (i + 1), ω i))

/-- **Moulos's Hoeffding inequality for edge rewards on finite irreducible Markov chains.**
For a finite nonempty irreducible Markov chain with transition kernel `κ`, arbitrary initial
probability distribution `ν`, and edge reward function `g : S × S → ℝ` taking values in `[a, b]`,
the total reward over `n ≥ 1` transitions concentrates around its expectation with sub-Gaussian
variance proxy `\frac{1}{4} n (b - a)^2 \mathrm{Hit}_{\mathrm{tr}}(κ)^2`. -/
theorem markovChainLaw_measureReal_abs_sum_edge_sub_ge_le
    {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    (ν : Measure S) [IsProbabilityMeasure ν]
    {g : S × S → ℝ} {a b : ℝ} (hg : ∀ u v, g (u, v) ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    (markovChainLaw ν κ).real
        {ω : ℕ → S | t ≤ |∑ i ∈ Finset.range n,
          (g (ω (i + 1), ω i) - ∫ ω', g (ω' (i + 1), ω' i) ∂markovChainLaw ν κ)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * ((1 / 4 : ℝ) * n * (b - a) ^ 2 * (transitionHittingTime κ) ^ 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let P := markovChainLaw ν κ
  let K := transitionChainKernel κ
  let E := SupportedEdge κ
  let e₀ : E := Classical.arbitrary E
  let edgeOfPair : S × S → E :=
    fun p ↦ if h : 0 < κ p.2 {p.1} then SupportedEdge.mk p.1 p.2 h else e₀
  let edgePath : (ℕ → S) → ℕ → E := fun ω i ↦ edgeOfPair (ω (i + 1), ω i)
  let μ₀ : Measure E := P.map (fun ω ↦ edgePath ω 0)
  have hmeas_pair : Measurable edgeOfPair := measurable_of_countable _
  have hmeas0 : Measurable (fun ω : ℕ → S ↦ edgePath ω 0) :=
    hmeas_pair.comp ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0))
  have hprob_μ₀ : IsProbabilityMeasure μ₀ :=
    ⟨by
      dsimp only [μ₀]
      rw [Measure.map_apply hmeas0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hLaw : HasLaw edgePath (markovChainLaw μ₀ K) P :=
    hasLaw_edgePath_markovChainLaw κ ν
  let Sfn : (ℕ → E) → ℝ := fun η ↦ ∑ i ∈ Finset.range (m + 1), g (η i).toProd
  let M₀ : ℝ := ∫ η, Sfn η ∂markovChainLaw μ₀ K
  let c : ℝ≥0 :=
    ⟨(1 / 4 : ℝ) * (m + 1 : ℕ) * (b - a) ^ 2 * (transitionHittingTime κ) ^ 2, by positivity⟩
  have hSubE : HasSubgaussianMGF (fun η ↦ Sfn η - M₀) c (markovChainLaw μ₀ K) :=
    { integrable_exp_mul := fun lam ↦
        integrable_exp_mul_edgeSum_sub κ g (m + 1) (markovChainLaw μ₀ K) lam M₀
      mgf_le := fun lam ↦ by
        rw [mgf]
        exact integral_exp_mul_edgeSum_sub_le κ hg m μ₀ lam }
  have hSubMap : HasSubgaussianMGF ((fun η ↦ Sfn η - M₀) ∘ edgePath) c P :=
    HasSubgaussianMGF.of_map hLaw.aemeasurable (hLaw.map_eq.symm ▸ hSubE)
  let Z : (ℕ → S) → ℝ := fun ω ↦
    ∑ i ∈ Finset.range (m + 1), (g (ω (i + 1), ω i) - ∫ ω', g (ω' (i + 1), ω' i) ∂P)
  have hae_step : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < κ (ω i) {ω (i + 1)} :=
    ae_pos_step_markovChainLaw κ ν
  have hae_sum :
      (fun ω ↦ Sfn (edgePath ω)) =ᵐ[P]
        fun ω ↦ ∑ i ∈ Finset.range (m + 1), g (ω (i + 1), ω i) := by
    filter_upwards [hae_step] with ω hω
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 0 < κ (ω i) {ω (i + 1)} := hω i
    have hpair : (edgePath ω i).toProd = (ω (i + 1), ω i) := by
      simp [edgePath, edgeOfPair, hi]
    rw [hpair]
  have hM₀_eq :
      M₀ = ∑ i ∈ Finset.range (m + 1), ∫ ω', g (ω' (i + 1), ω' i) ∂P := by
    have hSfn_meas : Measurable Sfn :=
      Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_of_countable (fun e : E ↦ g e.toProd)).comp (measurable_pi_apply i)
    calc M₀
        = ∫ η, Sfn η ∂(P.map edgePath) := by rw [hLaw.map_eq]
      _ = ∫ ω, Sfn (edgePath ω) ∂P :=
          integral_map hLaw.aemeasurable hSfn_meas.aestronglyMeasurable
      _ = ∫ ω, (∑ i ∈ Finset.range (m + 1), g (ω (i + 1), ω i)) ∂P :=
          integral_congr_ae hae_sum
      _ = ∑ i ∈ Finset.range (m + 1), ∫ ω', g (ω' (i + 1), ω' i) ∂P :=
          integral_finsetSum _ fun i _ ↦ integrable_statePairReward κ ν g i
  have hae_Z : ((fun η ↦ Sfn η - M₀) ∘ edgePath) =ᵐ[P] Z := by
    filter_upwards [hae_sum] with ω hω
    dsimp only [Function.comp_apply, Z]
    rw [hω, hM₀_eq, ← Finset.sum_sub_distrib]
  have hSubZ : HasSubgaussianMGF Z c P := hSubMap.congr hae_Z
  have hpos_tail := hSubZ.measure_ge_le ht.le
  have hneg_tail := hSubZ.neg.measure_ge_le ht.le
  have hunion :
      {ω : ℕ → S | t ≤ |Z ω|} = {ω : ℕ → S | t ≤ Z ω} ∪ {ω : ℕ → S | t ≤ -Z ω} := by
    ext ω
    simp [le_abs]
  have hle_sum :
      P.real {ω : ℕ → S | t ≤ |Z ω|} ≤
        P.real {ω : ℕ → S | t ≤ Z ω} + P.real {ω : ℕ → S | t ≤ -Z ω} := by
    rw [hunion]
    exact measureReal_union_le _ _
  have hc_val :
      (c : ℝ) = (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) * (b - a) ^ 2 *
        (transitionHittingTime κ) ^ 2 := rfl
  rw [hc_val] at hpos_tail hneg_tail
  exact hle_sum.trans ((add_le_add hpos_tail hneg_tail).trans (le_of_eq (two_mul _).symm))

end HoeffdingInequality

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

private lemma cycleTwo_tail_add_one {e : SupportedEdge (cycleKernel 2)} :
    e.tail + 1 = e.head := by
  have hepos : 0 < cycleKernel 2 e.tail {e.head} := e.pos
  rw [cycleKernel_apply, Measure.dirac_apply' _ (measurableSet_singleton _)] at hepos
  by_contra hc
  simp [hc] at hepos

private lemma hittingAfter_cycleTwo_of_ne {e e' : SupportedEdge (cycleKernel 2)} (hne : e' ≠ e) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac e') (transitionChainKernel (cycleKernel 2)),
      Function.hittingAfter ω {e} 1 = (1 : ℕ∞) := by
  have hstep : transitionChainKernel (cycleKernel 2) e' {e} = 1 := by
    have hne1 : e'.head ≠ e.head := fun heq ↦
      hne (SupportedEdge.ext heq (add_right_cancel
        (cycleTwo_tail_add_one.trans (heq.trans cycleTwo_tail_add_one.symm))))
    have hconn : e.tail = e'.head := by
      have h1 : e.tail = 0 ∨ e.tail = 1 := Fin.exists_fin_two.mp ⟨e.tail, rfl⟩
      have h2 : e'.head = 0 ∨ e'.head = 1 := Fin.exists_fin_two.mp ⟨e'.head, rfl⟩
      have h3 : e.head = 0 ∨ e.head = 1 := Fin.exists_fin_two.mp ⟨e.head, rfl⟩
      have hce := cycleTwo_tail_add_one (e := e)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        simp_all
    rw [transitionChainKernel_apply_singleton_of_eq (cycleKernel 2) hconn,
      cycleKernel_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      cycleTwo_tail_add_one]
    simp
  have hae1 :
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac e') (transitionChainKernel (cycleKernel 2)),
        ω 1 = e := by
    rw [ae_iff]
    have hcompl :
        {ω : ℕ → SupportedEdge (cycleKernel 2) | ¬ ω 1 = e} =
          (fun ω ↦ ω 1) ⁻¹' {e}ᶜ := rfl
    rw [hcompl, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton e).compl,
      Measure.markovChainLaw_map_eval, pow_one,
      Measure.dirac_bind (transitionChainKernel (cycleKernel 2)).measurable,
      prob_compl_eq_one_sub (measurableSet_singleton e), hstep]
    simp
  filter_upwards [hae1] with ω hω1
  apply le_antisymm
  · exact Function.hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.mpr hω1)
  · exact Function.start_le_hittingAfter ω {e} 1

/-- Exact transition-chain hitting time `transitionHittingTime (cycleKernel 2) = 3`
for the deterministic two-state cycle on `Fin 2`. -/
theorem cycleKernel_two_transitionHittingTime :
    transitionHittingTime (cycleKernel 2) = 3 := by
  let K := transitionChainKernel (cycleKernel 2)
  let e₀ : SupportedEdge (cycleKernel 2) :=
    SupportedEdge.mk 1 0 (by simp [cycleKernel_apply])
  let e₁ : SupportedEdge (cycleKernel 2) :=
    SupportedEdge.mk 0 1 (by simp [cycleKernel_apply])
  have hne : e₁ ≠ e₀ := by
    intro h
    have := congrArg SupportedEdge.head h
    simp [e₀, e₁] at this
  have hall : ∀ e : SupportedEdge (cycleKernel 2), e = e₀ ∨ e = e₁ := by
    intro e
    have hce := cycleTwo_tail_add_one (e := e)
    rcases Fin.exists_fin_two.mp ⟨e.tail, rfl⟩ with ht | ht <;>
      [left; right] <;> apply SupportedEdge.ext <;> simp [e₀, e₁, ht, ← hce]
  have hhit_ne : ∀ u v : SupportedEdge (cycleKernel 2),
      u ≠ v → transitionEdgeHittingTime (cycleKernel 2) u v = 2 := by
    intro u v huv
    rw [transitionEdgeHittingTime_def]
    have hae :
        (fun ω ↦ ENat.toENNReal (Function.hittingAfter ω {u} 1)) =ᵐ[
          markovChainLaw (Measure.dirac v) K] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hittingAfter_cycleTwo_of_ne huv.symm] with ω hω
      rw [hω, ENat.toENNReal_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one, one_add_one_eq_two]
  have hhit_self : ∀ u : SupportedEdge (cycleKernel 2),
      transitionEdgeHittingTime (cycleKernel 2) u u = 3 := by
    intro u
    obtain ⟨v, huv⟩ : ∃ v : SupportedEdge (cycleKernel 2), v ≠ u := by
      rcases hall u with rfl | rfl
      · exact ⟨e₁, hne⟩
      · exact ⟨e₀, hne.symm⟩
    have hpoisson := transitionEdgeHittingTime_poisson (cycleKernel 2) u u
    have herase : Finset.univ.erase u = {v} := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      rcases hall u with rfl | rfl <;> rcases hall w with rfl | rfl <;>
        rcases hall v with rfl | rfl <;> simp [hne, hne.symm] at huv ⊢
    have hKuv : K u {v} = 1 := by
      have hconn : v.tail = u.head := by
        rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
          simp [hne, hne.symm, e₀, e₁] at huv ⊢
      rw [transitionChainKernel_apply_singleton_of_eq (cycleKernel 2) hconn,
        cycleKernel_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        cycleTwo_tail_add_one]
      simp
    rw [herase, Finset.sum_singleton, hKuv, ENNReal.toReal_one, one_mul] at hpoisson
    have hvu : (transitionEdgeHittingTime (cycleKernel 2) u v).toReal = 2 := by
      rw [hhit_ne u v huv.symm]
      simp
    rw [hvu] at hpoisson
    have huu_lt : transitionEdgeHittingTime (cycleKernel 2) u u < ⊤ :=
      transitionEdgeHittingTime_lt_top (cycleKernel 2) u u
    have huu_real : (transitionEdgeHittingTime (cycleKernel 2) u u).toReal = 3 := by linarith
    exact (ENNReal.ofReal_toReal huu_lt.ne).symm.trans (by rw [huu_real]; norm_num)
  have hsup :
      (⨆ u : SupportedEdge (cycleKernel 2), ⨆ v : SupportedEdge (cycleKernel 2),
        transitionEdgeHittingTime (cycleKernel 2) u v) = 3 := by
    apply le_antisymm
    · refine iSup₂_le fun u v ↦ ?_
      by_cases huv : v = u
      · rw [huv, hhit_self u]
      · rw [hhit_ne u v (Ne.symm huv)]
        norm_num
    · exact (hhit_self e₀).ge.trans
        (le_iSup_of_le e₀ (le_iSup (fun v ↦ transitionEdgeHittingTime (cycleKernel 2) e₀ v) e₀))
  rw [transitionHittingTime_def, hsup]
  norm_num

/-- Non-vacuity witness instantiating
`ProbabilityTheory.markovChainLaw_measureReal_abs_sum_edge_sub_ge_le` on the deterministic
two-state cycle `cycleKernel 2` on `Fin 2`. -/
theorem cycleKernel_two_edgeHoeffding_witness :
    (markovChainLaw (Measure.dirac (0 : Fin 2)) (cycleKernel 2)).real
        {ω : ℕ → Fin 2 | (1 : ℝ) ≤ |∑ i ∈ Finset.range 2,
          (((ω (i + 1) : Fin 2) : ℝ) -
            ∫ ω', ((ω' (i + 1) : Fin 2) : ℝ)
              ∂markovChainLaw (Measure.dirac (0 : Fin 2)) (cycleKernel 2))|} ≤
      2 * Real.exp (-1 / 9) := by
  have hg : ∀ u v : Fin 2, ((u : Fin 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro u _
    fin_cases u <;> simp
  have hmain := markovChainLaw_measureReal_abs_sum_edge_sub_ge_le
    (cycleKernel 2) (Measure.dirac (0 : Fin 2)) (g := fun p : Fin 2 × Fin 2 ↦ (p.1 : ℝ))
    hg zero_lt_one (by norm_num : 1 ≤ 2)
  rw [cycleKernel_two_transitionHittingTime] at hmain
  refine hmain.trans (le_of_eq ?_)
  congr 2
  norm_num

/-- Explicit stochastic transition matrix on `Fin 2` sending `0 ↦ 1` with probability `1` and
`1 ↦ 0, 1` with probability `1 / 2` each. -/
noncomputable def twoStateStepMatrix : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 1 then 1 else 0) else (1 / 2 : ℝ≥0), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
    fin_cases i <;> simp⟩

/-- Stochastic two-state Markov kernel induced by `ProbabilityTheory.twoStateStepMatrix`. -/
noncomputable def twoStateStepKernel : Kernel (Fin 2) (Fin 2) :=
  Matrix.rowStochastic.toKernel twoStateStepMatrix

instance instIsMarkovKernelTwoStateStepKernel : IsMarkovKernel twoStateStepKernel :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

instance instIsIrreducibleTwoStateStepKernel :
    IsIrreducible Measure.count twoStateStepKernel := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  fin_cases x <;> fin_cases y
  · exact Kernel.Reaches.refl 0
  · refine Kernel.reaches_of_pos ?_
    simp [twoStateStepKernel, twoStateStepMatrix]
  · refine Kernel.reaches_of_pos ?_
    simp [twoStateStepKernel, twoStateStepMatrix]
  · exact Kernel.Reaches.refl 1

/-- Non-vacuity witness instantiating
`ProbabilityTheory.markovChainLaw_measureReal_abs_sum_edge_sub_ge_le` on the genuinely stochastic
irreducible two-state Markov chain `ProbabilityTheory.twoStateStepKernel` on `Fin 2`. -/
theorem twoStateStepKernel_edgeHoeffding_witness :
    let g : Fin 2 × Fin 2 → ℝ := fun p ↦ (p.1 : ℝ) - (p.2 : ℝ)
    (markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateStepKernel).real
        {ω : ℕ → Fin 2 | (1 / 2 : ℝ) ≤ |∑ i ∈ Finset.range 3,
          (g (ω (i + 1), ω i) -
            ∫ ω', g (ω' (i + 1), ω' i)
              ∂markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateStepKernel)|} ≤
      2 * Real.exp (-(1 / 2 : ℝ) ^ 2 /
        (2 * ((1 / 4 : ℝ) * 3 * (1 - (-1 : ℝ)) ^ 2 *
          (transitionHittingTime twoStateStepKernel) ^ 2))) := by
  intro g
  have hg : ∀ u v : Fin 2, g (u, v) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [g]
  exact markovChainLaw_measureReal_abs_sum_edge_sub_ge_le
    twoStateStepKernel (Measure.dirac (0 : Fin 2)) hg
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : 1 ≤ 3)

end Witnesses

end ProbabilityTheory
