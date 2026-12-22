module

public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.FDivergence.FiniteExt
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.PMF

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: History Spaces, Trajectory Measures, and Ambiguity Sets

Measure-theoretic trajectory foundations and distributionally robust rectangular ambiguity sets
for Markov decision processes on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PMF`,
`Measure`, `Kernel.trajMeasure`, `ConvexOn`, `InformationTheory.csiszarFDiv`, and
`InformationTheory.klDiv`):

1. **Histories and policy classes (`PaperLib.ProbabilityTheory.MDP`)**: finite-horizon history
   spaces `MDP.History`, state extractors `MDP.History.lastState` and `MDP.History.initState`,
   history-dependent, Markovian, and stationary policies (`MDP.HistoryPolicy`,
   `MDP.MarkovPolicy`, `MDP.StationaryPolicy`), canonical embeddings, and admissibility
   (`MDP.IsAdmissibleHistoryPolicy`).
2. **Finite-horizon prefix PMFs and Ionescu–Tulcea trajectory measures**: recursive finite-horizon
   prefix distributions `MDP.prefixPMF`, initial state-action measure `MDP.initTrajMeasure`,
   one-step transition kernel `MDP.stepKernel`, infinite-horizon trajectory measure
   `MDP.trajMeasure`, prefix-projection consistency `MDP.map_trajMeasure_eq_prefixPMF`, and
   infinite-horizon discounted return `MDP.discountedReturn` with summability, uniform bound,
   measurability, partial-sum convergence, and identification with `randPolicyValue` for
   stationary policies.
3. **Rectangular divergence, Radon–Nikodym, and KL ambiguity sets**: general Csiszár
   $\varphi$-divergences on `PMF` (`phiDivergence`) and finite real vectors (`finPhiDivergence`)
   bridged to `InformationTheory.csiszarFDiv`, `InformationTheory.fDivAtZero`, and
   `InformationTheory.fDivAsymptoticSlope`, with reflexivity, support-exclusion divergence,
   finite-alphabet summation formulas, and Gibbs–Jensen nonnegativity; together with rectangular
   kernel ambiguity sets (`IsRectangularAmbiguitySet`), $\varphi$-divergence balls
   (`phiAmbiguitySet`), Radon–Nikodym likelihood-ratio balls (`rnKernelAmbiguitySet`), and
   Kullback–Leibler balls (`klKernelAmbiguitySet`).

## Main declarations

- `PaperLib.ProbabilityTheory.MDP`: `History`, `History.lastState`, `History.initState`,
  `HistoryPolicy`, `MarkovPolicy`, `StationaryPolicy`, `MarkovPolicy.toHistoryPolicy`,
  `StationaryPolicy.toMarkovPolicy`, `StationaryPolicy.toHistoryPolicy`,
  `IsAdmissibleHistoryPolicy`, `prefixPMF`, `initTrajMeasure`, `stepKernel`, `trajMeasure`,
  `trajToHistory`, `map_trajMeasure_eq_prefixPMF`, `discountedReturn`,
  `summable_discountedReturn`, `abs_discountedReturn_le`, `measurable_discountedReturn`,
  `tendsto_partialSum_discountedReturn`, `integral_discountedReturn_stationary_eq_randPolicyValue`.
- `PaperLib.ProbabilityTheory`: `phiDivergence`, `finPhiDivergence`, `phiDivergence_self`,
  `phiDivergence_klFun_eq_klDiv`, `phiDivergence_eq_top_of_not_support_subset`,
  `coe_phiDivergence_eq_finPhiDivergence`, `finPhiDivergence_nonneg`,
  `IsRectangularAmbiguitySet`, `phiAmbiguitySet`, `phiAmbiguitySet_klFun_eq_klKernelAmbiguitySet`,
  `rnKernelAmbiguitySet`, `klKernelAmbiguitySet`.

## References

* Xinyi Ni, Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional
  Value-at-Risk*, arXiv:2405.01718 (2024) (CC BY 4.0). -/

public section
noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

namespace MDP

universe u v

/-! ### 1. Histories and History-Dependent / Markovian Policies -/

section HistoryDefs

/-- Finite-horizon state-action history up to epoch $t$: at $t = 0$ an initial state $x_0 \in S$,
and at $t + 1$ a tuple $(h_t, a_t, x_{t+1})$ extending a length-$t$ history $h_t$ by action
$a_t \in A$ and next state $x_{t+1} \in S$. -/
@[expose] def History (S A : Type u) : ℕ → Type u :=
  Nat.rec S (fun _ ih ↦ ih × A × S)

/-- Extract the terminal state $x_t$ from a $t$-step history $h \in \mathrm{History}\,S\,A\,t$. -/
@[expose] def History.lastState {S A : Type u} : ∀ {t : ℕ}, History S A t → S
  | 0, x => x
  | _ + 1, (_, _, x) => x

/-- Extract the initial state $x_0$ from a $t$-step history $h \in \mathrm{History}\,S\,A\,t$. -/
@[expose] def History.initState {S A : Type u} : ∀ {t : ℕ}, History S A t → S
  | 0, x => x
  | _ + 1, (h, _, _) => History.initState h

@[simp, grind =] lemma History.lastState_zero {S A : Type u} (x : S) :
    History.lastState (S := S) (A := A) (t := 0) x = x := rfl

@[simp, grind =] lemma History.lastState_succ {S A : Type u} {t : ℕ} (h : History S A t)
    (a : A) (x : S) : History.lastState (S := S) (A := A) (t := t + 1) (h, a, x) = x := rfl

@[simp, grind =] lemma History.initState_zero {S A : Type u} (x : S) :
    History.initState (S := S) (A := A) (t := 0) x = x := rfl

@[simp, grind =] lemma History.initState_succ {S A : Type u} {t : ℕ} (h : History S A t)
    (a : A) (x : S) :
    History.initState (S := S) (A := A) (t := t + 1) (h, a, x) = History.initState h := rfl

/-- Finite type instance on `PaperLib.ProbabilityTheory.MDP.History S A t` when `S` and `A` are
finite. -/
instance instFintypeHistory {S A : Type u} [Fintype S] [Fintype A] (t : ℕ) :
    Fintype (History S A t) :=
  Nat.rec (motive := fun n ↦ Fintype (History S A n)) ‹Fintype S›
    (fun _ ih ↦ @instFintypeProd _ _ ih (@instFintypeProd A S _ _)) t

/-- Countable instance on `PaperLib.ProbabilityTheory.MDP.History S A t` when `S` and `A` are
countable. -/
@[expose] instance instCountableHistory {S A : Type u} [Countable S] [Countable A] (t : ℕ) :
    Countable (History S A t) :=
  Nat.rec (motive := fun n ↦ Countable (History S A n)) ‹Countable S›
    (fun _ ih ↦ @instCountableProd _ _ ih (@instCountableProd A S _ _)) t

/-- Product measurable space structure on `PaperLib.ProbabilityTheory.MDP.History S A t`. -/
instance instMeasurableSpaceHistory {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] (t : ℕ) : MeasurableSpace (History S A t) :=
  Nat.rec (motive := fun n ↦ MeasurableSpace (History S A n)) ‹MeasurableSpace S›
    (fun _ ih ↦ @Prod.instMeasurableSpace _ _ ih (@Prod.instMeasurableSpace A S _ _)) t

/-- Measurable-singleton instance on `PaperLib.ProbabilityTheory.MDP.History S A t` when `S` and
`A` have measurable singletons. -/
@[expose] instance instMeasurableSingletonClassHistory {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] (t : ℕ) :
    MeasurableSingletonClass (History S A t) :=
  Nat.rec (motive := fun n ↦ MeasurableSingletonClass (History S A n)) ‹MeasurableSingletonClass S›
    (fun n ih ↦ @Prod.instMeasurableSingletonClass (History S A n) (A × S)
      (instMeasurableSpaceHistory n) (@Prod.instMeasurableSpace A S _ _)
      ih (@Prod.instMeasurableSingletonClass A S _ _ _ _)) t

end HistoryDefs

section PolicyClasses

/-- History-dependent randomized policy choosing an action distribution
$\pi_t(h_t) \in \mathrm{PMF}(A)$ from the full $t$-step history $h_t$. -/
abbrev HistoryPolicy (S A : Type u) : Type u := ∀ t : ℕ, History S A t → PMF A

/-- Nonstationary Markovian randomized policy choosing $\pi_t(x_t) \in \mathrm{PMF}(A)$ from the
epoch $t \in \mathbb{N}$ and current state $x_t \in S$. -/
abbrev MarkovPolicy (S : Type u) (A : Type v) : Type (max u v) := ℕ → S → PMF A

/-- Stationary randomized policy choosing $\pi(x) \in \mathrm{PMF}(A)$ from the current state
$x \in S$. -/
abbrev StationaryPolicy (S : Type u) (A : Type v) : Type (max u v) := S → PMF A

/-- Embed a Markovian policy $\pi : \mathbb{N} \to S \to \mathrm{PMF}(A)$ as a history-dependent
policy depending only on the epoch $t$ and terminal state $h.\mathrm{lastState}$. -/
@[expose] def MarkovPolicy.toHistoryPolicy {S A : Type u} (π : MarkovPolicy S A) :
    HistoryPolicy S A := fun t h ↦ π t h.lastState

lemma MarkovPolicy.toHistoryPolicy_def {S A : Type u} (π : MarkovPolicy S A) :
    π.toHistoryPolicy = fun t h ↦ π t h.lastState := rfl

@[simp, grind =] lemma MarkovPolicy.toHistoryPolicy_apply {S A : Type u} (π : MarkovPolicy S A)
    (t : ℕ) (h : History S A t) : π.toHistoryPolicy t h = π t h.lastState := rfl

/-- Embed a stationary policy $\pi : S \to \mathrm{PMF}(A)$ as a time-homogeneous Markovian
policy. -/
@[expose] def StationaryPolicy.toMarkovPolicy {S : Type u} {A : Type v}
    (π : StationaryPolicy S A) : MarkovPolicy S A := fun _ s ↦ π s

lemma StationaryPolicy.toMarkovPolicy_def {S : Type u} {A : Type v} (π : StationaryPolicy S A) :
    π.toMarkovPolicy = fun _ s ↦ π s := rfl

@[simp, grind =] lemma StationaryPolicy.toMarkovPolicy_apply {S : Type u} {A : Type v}
    (π : StationaryPolicy S A) (t : ℕ) (s : S) : π.toMarkovPolicy t s = π s := rfl

/-- Embed a stationary policy $\pi : S \to \mathrm{PMF}(A)$ as a history-dependent policy
selecting $\pi(h.\mathrm{lastState})$ at every epoch. -/
@[expose] def StationaryPolicy.toHistoryPolicy {S A : Type u} (π : StationaryPolicy S A) :
    HistoryPolicy S A := π.toMarkovPolicy.toHistoryPolicy

lemma StationaryPolicy.toHistoryPolicy_def {S A : Type u} (π : StationaryPolicy S A) :
    π.toHistoryPolicy = π.toMarkovPolicy.toHistoryPolicy := rfl

@[simp, grind =] lemma StationaryPolicy.toHistoryPolicy_apply {S A : Type u}
    (π : StationaryPolicy S A) (t : ℕ) (h : History S A t) :
    π.toHistoryPolicy t h = π h.lastState := rfl

/-- Admissibility of a history-dependent policy $\pi$ with respect to state-dependent available
action sets `avail : S → Set A`: every action assigned positive mass at history $h$ lies in
`avail h.lastState`. -/
@[expose] def IsAdmissibleHistoryPolicy {S A : Type u} (avail : S → Set A)
    (π : HistoryPolicy S A) : Prop :=
  ∀ t h a, 0 < π t h a → a ∈ avail h.lastState

lemma isAdmissibleHistoryPolicy_def {S A : Type u} (avail : S → Set A) (π : HistoryPolicy S A) :
    IsAdmissibleHistoryPolicy avail π = (∀ t h a, 0 < π t h a → a ∈ avail h.lastState) := rfl

@[grind =] lemma isAdmissibleHistoryPolicy_iff {S A : Type u} (avail : S → Set A)
    (π : HistoryPolicy S A) :
    IsAdmissibleHistoryPolicy avail π ↔ ∀ t h a, 0 < π t h a → a ∈ avail h.lastState := Iff.rfl

end PolicyClasses

/-! ### 2. Finite-Horizon Prefix PMFs and Infinite-Horizon Trajectory Measures -/

section PrefixAndTrajectory

/-- Finite-horizon prefix probability mass function on `History S A t` induced by transition
kernel $P$, history-dependent policy $\pi$, and deterministic initial state $x_0 \in S$. -/
@[expose] def prefixPMF {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) :
    ∀ t : ℕ, PMF (History S A t)
  | 0 => PMF.pure x₀
  | t + 1 => (prefixPMF P π x₀ t).bind fun h ↦
      (π t h).bind fun a ↦ (P h.lastState a).map fun x' ↦ (h, a, x')

@[simp] lemma prefixPMF_zero {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) :
    prefixPMF P π x₀ 0 = PMF.pure x₀ := rfl

@[simp] lemma prefixPMF_succ {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S)
    (t : ℕ) : prefixPMF P π x₀ (t + 1) = (prefixPMF P π x₀ t).bind fun h ↦
      (π t h).bind fun a ↦ (P h.lastState a).map fun x' ↦ (h, a, x') := rfl

/-- Initial state-action probability measure on $S \times A$ starting at deterministic initial
state $x_0 \in S$ and sampling $a_0 \sim \pi_0(x_0)$. -/
@[expose] def initTrajMeasure {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    (π : HistoryPolicy S A) (x₀ : S) : Measure (S × A) :=
  ((π 0 x₀).map fun a ↦ (x₀, a)).toMeasure

lemma initTrajMeasure_def {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    (π : HistoryPolicy S A) (x₀ : S) :
    initTrajMeasure π x₀ = ((π 0 x₀).map fun a ↦ (x₀, a)).toMeasure := rfl

/-- Probability measure instance for `PaperLib.ProbabilityTheory.MDP.initTrajMeasure`. -/
instance instIsProbabilityMeasureInitTrajMeasure {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] (π : HistoryPolicy S A) (x₀ : S) :
    IsProbabilityMeasure (initTrajMeasure π x₀) := by rw [initTrajMeasure_def]; infer_instance

/-- Reconstruct the $t$-step history from a finite prefix on `Finset.Iic t`. -/
@[expose] def prefixToHistory {S A : Type u} :
    ∀ t : ℕ, ((i : Finset.Iic t) → S × A) → History S A t
  | 0, u => (u ⟨0, Finset.mem_Iic.2 le_rfl⟩).1
  | t + 1, u =>
      (prefixToHistory t
          (fun i ↦ u ⟨i.val, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.property).trans t.le_succ)⟩),
        (u ⟨t, Finset.mem_Iic.2 (Nat.le_succ t)⟩).2, (u ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩).1)

@[simp] lemma lastState_prefixToHistory {S A : Type u} :
    ∀ (t : ℕ) (u : (i : Finset.Iic t) → S × A),
      (prefixToHistory t u).lastState = (u ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- One-step transition PMF on $S \times A$ at epoch $n$ given a trajectory prefix on
`Finset.Iic n`: sample $X_{n+1} \sim P(X_n, A_n)$ and then $A_{n+1} \sim \pi_{n+1}(h_{n+1})$. -/
@[expose] def stepPMF {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A) (n : ℕ)
    (u : (i : Finset.Iic n) → S × A) : PMF (S × A) :=
  let sa := u ⟨n, Finset.mem_Iic.2 le_rfl⟩
  (P sa.1 sa.2).bind fun x' ↦ (π (n + 1) (prefixToHistory n u, sa.2, x')).map fun a' ↦ (x', a')

lemma stepPMF_def {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A) (n : ℕ) :
    stepPMF P π n = fun u ↦ let sa := u ⟨n, Finset.mem_Iic.2 le_rfl⟩
      (P sa.1 sa.2).bind fun x' ↦
        (π (n + 1) (prefixToHistory n u, sa.2, x')).map fun a' ↦ (x', a') := rfl

@[simp, grind =] lemma stepPMF_apply {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A)
    (n : ℕ) (u : (i : Finset.Iic n) → S × A) : stepPMF P π n u =
      let sa := u ⟨n, Finset.mem_Iic.2 le_rfl⟩
      (P sa.1 sa.2).bind fun x' ↦
        (π (n + 1) (prefixToHistory n u, sa.2, x')).map fun a' ↦ (x', a') := rfl

/-- One-step Ionescu–Tulcea transition kernel on $S \times A$ at epoch $n$ induced by transition
kernel $P$ and history-dependent policy $\pi$. -/
@[expose] def stepKernel {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → S × A) (S × A) := Kernel.ofPMF (stepPMF P π n)

lemma stepKernel_def {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (n : ℕ) :
    stepKernel P π n = Kernel.ofPMF (stepPMF P π n) := rfl

@[simp, grind =] lemma stepKernel_apply {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (n : ℕ) (u : (i : Finset.Iic n) → S × A) :
    stepKernel P π n u = (stepPMF P π n u).toMeasure := Kernel.ofPMF_apply (stepPMF P π n) u

/-- Markov kernel instance for `PaperLib.ProbabilityTheory.MDP.stepKernel`. -/
instance instIsMarkovKernelStepKernel {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (n : ℕ) :
    IsMarkovKernel (stepKernel P π n) := by rw [stepKernel_def]; infer_instance

/-- Infinite-horizon trajectory probability measure on $\mathbb{N} \to S \times A$ induced by
transition kernel $P$, history-dependent policy $\pi$, and initial state $x_0 \in S$ via the
Ionescu–Tulcea construction. -/
@[expose] def trajMeasure {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) : Measure (ℕ → S × A) :=
  _root_.ProbabilityTheory.Kernel.trajMeasure (initTrajMeasure π x₀) (stepKernel P π)

lemma trajMeasure_def {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) : trajMeasure P π x₀ =
      _root_.ProbabilityTheory.Kernel.trajMeasure (initTrajMeasure π x₀) (stepKernel P π) := rfl

/-- Probability measure instance for `PaperLib.ProbabilityTheory.MDP.trajMeasure`. -/
instance instIsProbabilityMeasureTrajMeasure {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) :
    IsProbabilityMeasure (trajMeasure P π x₀) := by rw [trajMeasure_def]; infer_instance

/-- Extract the $t$-step state-action history from an infinite trajectory
$\omega : \mathbb{N} \to S \times A$. -/
@[expose] def trajToHistory {S A : Type u} : ∀ t : ℕ, (ℕ → S × A) → History S A t
  | 0, ω => (ω 0).1
  | t + 1, ω => (trajToHistory t ω, (ω t).2, (ω (t + 1)).1)

@[simp, grind =] lemma trajToHistory_zero {S A : Type u} (ω : ℕ → S × A) :
    trajToHistory 0 ω = (ω 0).1 := rfl

@[simp, grind =] lemma trajToHistory_succ {S A : Type u} (t : ℕ) (ω : ℕ → S × A) :
    trajToHistory (t + 1) ω = (trajToHistory t ω, (ω t).2, (ω (t + 1)).1) := rfl

@[fun_prop] lemma measurable_trajToHistory {S A : Type u} [MeasurableSpace S] [MeasurableSpace A] :
    ∀ t : ℕ, Measurable (trajToHistory (S := S) (A := A) t)
  | 0 => measurable_fst.comp (measurable_pi_apply 0)
  | t + 1 => (measurable_trajToHistory t).prodMk
      ((measurable_snd.comp (measurable_pi_apply t)).prodMk
        (measurable_fst.comp (measurable_pi_apply (t + 1))))

private lemma prefixToHistory_frestrictLe {S A : Type u} :
    ∀ (t : ℕ) (ω : ℕ → S × A), prefixToHistory t (Preorder.frestrictLe t ω) = trajToHistory t ω
  | 0, _ => rfl
  | t + 1, ω => by
      have hsub : (fun i : Finset.Iic t ↦ Preorder.frestrictLe (t + 1) ω
          ⟨i.val, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.property).trans t.le_succ)⟩) =
          Preorder.frestrictLe t ω := rfl
      rw [prefixToHistory, hsub, prefixToHistory_frestrictLe t ω]; rfl

private lemma compProd_ofPMF {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (p : PMF α) (q : α → PMF β) :
    p.toMeasure ⊗ₘ Kernel.ofPMF q = (p.bind fun a ↦ (q a).map (Prod.mk a)).toMeasure := by
  ext s hs
  rw [Measure.compProd_apply hs, PMF.toMeasure_bind,
    Measure.bind_apply hs (Kernel.ofPMF _).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.ofPMF_apply, Kernel.ofPMF_apply, ← Measure.map_apply measurable_prodMk_left hs,
    PMF.toMeasure_map (Prod.mk a) (q a) measurable_prodMk_left]

private def prefixActionPMF {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A)
    (x₀ : S) (t : ℕ) : PMF (History S A t × A) :=
  (prefixPMF P π x₀ t).bind fun h ↦ (π t h).map fun a ↦ (h, a)

private def trajToHistoryAction {S A : Type u} (t : ℕ) (ω : ℕ → S × A) : History S A t × A :=
  (trajToHistory t ω, (ω t).2)

private lemma measurable_trajToHistoryAction {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] (t : ℕ) : Measurable (trajToHistoryAction (S := S) (A := A) t) :=
  (measurable_trajToHistory t).prodMk (measurable_snd.comp (measurable_pi_apply t))

private def prefixToHistoryAction {S A : Type u} (t : ℕ)
    (u : (i : Finset.Iic t) → S × A) : History S A t × A :=
  (prefixToHistory t u, (u ⟨t, Finset.mem_Iic.2 le_rfl⟩).2)

private def pairStepPMF {S A : Type u} (P : S → A → PMF S) (π : HistoryPolicy S A)
    (t : ℕ) (ha : History S A t × A) : PMF (S × A) :=
  (P ha.1.lastState ha.2).bind fun x' ↦ (π (t + 1) (ha.1, ha.2, x')).map fun a' ↦ (x', a')

private lemma trajMeasure_map_eval_zero {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) (κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → α) α)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (fun x ↦ x 0) = μ₀ := by
  let e : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) → α := fun u ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩
  have h0 : (Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (Preorder.frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ α).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hid : e ∘ (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ α).symm = id := by
    funext a; simp [e, MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  have h1 : ((Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (Preorder.frestrictLe 0)).map e =
      (Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (fun x ↦ x 0) :=
    Measure.map_map (by fun_prop) (Preorder.measurable_frestrictLe 0)
  rw [← h1, h0, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

private lemma map_trajMeasure_step_compProd {S A α : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) (t : ℕ)
    (f : ((i : Finset.Iic t) → S × A) → α) (hf : Measurable f)
    (q : α → PMF (S × A)) (p : PMF α) (hstep : ∀ u, stepPMF P π t u = q (f u))
    (hmap : (trajMeasure P π x₀).map (fun ω ↦ f (Preorder.frestrictLe t ω)) = p.toMeasure) :
    (trajMeasure P π x₀).map (fun ω ↦ (f (Preorder.frestrictLe t ω), ω (t + 1))) =
      (p.bind fun a ↦ (q a).map (Prod.mk a)).toMeasure := by
  have hk : stepKernel P π t = (Kernel.ofPMF q).comap f hf := by
    ext1 u; rw [Kernel.comap_apply, stepKernel_apply, Kernel.ofPMF_apply, hstep u]
  have htraj := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ S × A) (μ₀ := initTrajMeasure π x₀) (κ := stepKernel P π) (a := t)
  rw [← trajMeasure_def, hk] at htraj
  have h1 := congrArg (Measure.map (Prod.map f id)) htraj
  rw [Measure.map_prodMap_compProd_comap _ _ hf,
    Measure.map_map (hf.prodMap measurable_id)
      ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))),
    Measure.map_map hf (Preorder.measurable_frestrictLe t)] at h1
  simpa only [Function.comp_def, Prod.map_apply, id_eq, hmap, compProd_ofPMF] using h1.symm

private lemma map_trajMeasure_trajToHistoryAction {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) :
    ∀ t : ℕ, (trajMeasure P π x₀).map (trajToHistoryAction t) =
      (prefixActionPMF P π x₀ t).toMeasure
  | 0 => by
      have hmap0 : (trajMeasure P π x₀).map (trajToHistoryAction 0) =
          (trajMeasure P π x₀).map (fun ω : ℕ → S × A ↦ ω 0) := rfl
      have hp0 : prefixActionPMF P π x₀ 0 = (π 0 x₀).map fun a ↦ (x₀, a) :=
        PMF.pure_bind x₀ fun h : History S A 0 ↦ (π 0 h).map fun a ↦ (h, a)
      rw [hmap0, trajMeasure_def, trajMeasure_map_eval_zero, initTrajMeasure_def, hp0]; rfl
  | t + 1 => by
      have hcomp1 : ∀ ω : ℕ → S × A, prefixToHistoryAction t (Preorder.frestrictLe t ω) =
          trajToHistoryAction t ω := fun ω ↦ by
        simp [prefixToHistoryAction, trajToHistoryAction, prefixToHistory_frestrictLe]
      have hpair := map_trajMeasure_step_compProd P π x₀ t (prefixToHistoryAction t)
        (measurable_of_countable _) (pairStepPMF P π t) (prefixActionPMF P π x₀ t)
        (fun u ↦ by simp [stepPMF_apply, pairStepPMF, prefixToHistoryAction])
        (by simp_rw [hcomp1]; exact map_trajMeasure_trajToHistoryAction P π x₀ t)
      let glue : (History S A t × A) × (S × A) → History S A (t + 1) × A :=
        fun p ↦ ((p.1.1, p.1.2, p.2.1), p.2.2)
      have hglue : Measurable glue := by fun_prop
      have hmap2 := congrArg (Measure.map glue) hpair
      simp_rw [hcomp1] at hmap2
      rw [Measure.map_map hglue
        ((measurable_trajToHistoryAction t).prodMk (measurable_pi_apply (t + 1))),
        PMF.toMeasure_map glue _ hglue] at hmap2
      have hpmf : ((prefixActionPMF P π x₀ t).bind fun ha ↦
          (pairStepPMF P π t ha).map (Prod.mk ha)).map glue = prefixActionPMF P π x₀ (t + 1) := by
        simp only [prefixActionPMF, prefixPMF_succ, pairStepPMF, PMF.bind_map, PMF.map_bind,
          PMF.bind_bind, PMF.map_comp, Function.comp_def, glue]
        refine Eq.trans ?_ (@PMF.bind_bind _ (History S A t × A × S)
          (History S A (t + 1) × A) _ _ _).symm
        refine congrArg (PMF.bind _) (funext fun h ↦ Eq.trans ?_
          (@PMF.bind_bind _ (History S A t × A × S) (History S A (t + 1) × A) _ _ _).symm)
        exact congrArg (PMF.bind _) (funext fun a ↦ (@PMF.bind_map _ (History S A t × A × S)
          (History S A (t + 1) × A) (P h.lastState a) (fun x' ↦ (h, a, x'))
          (fun h' ↦ (π (t + 1) h').map fun a' ↦ (h', a'))).symm)
      rw [show glue ∘ (fun ω ↦ (trajToHistoryAction (S := S) (A := A) t ω, ω (t + 1))) =
        trajToHistoryAction (t + 1) from rfl, hpmf] at hmap2
      exact hmap2

/-- Prefix-projection consistency: pushing the infinite-horizon trajectory measure
`MDP.trajMeasure P π x₀` forward along the $T$-step history projection `MDP.trajToHistory T`
recovers the measure of `MDP.prefixPMF P π x₀ T`. -/
theorem map_trajMeasure_eq_prefixPMF {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : HistoryPolicy S A) (x₀ : S) (T : ℕ) :
    (trajMeasure P π x₀).map (trajToHistory T) = (prefixPMF P π x₀ T).toMeasure := by
  have hfst := congrArg (Measure.map Prod.fst) (map_trajMeasure_trajToHistoryAction P π x₀ T)
  rw [Measure.map_map measurable_fst (measurable_trajToHistoryAction T),
    PMF.toMeasure_map Prod.fst (prefixActionPMF P π x₀ T) measurable_fst] at hfst
  have hpmf : (prefixActionPMF P π x₀ T).map Prod.fst = prefixPMF P π x₀ T := by
    simp [prefixActionPMF, Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_const, PMF.bind_pure]
  rwa [show Prod.fst ∘ trajToHistoryAction (S := S) (A := A) T = trajToHistory T from rfl,
    hpmf] at hfst

end PrefixAndTrajectory

/-! ### 3. Infinite-Horizon Discounted Return and Stationary Value Equivalence -/

section DiscountedReturn

/-- Infinite-horizon $\gamma$-discounted total cost (or reward) along trajectory
$\omega : \mathbb{N} \to S \times A$. -/
@[expose] def discountedReturn {S A : Type*} (C : S → A → ℝ) (γ : ℝ) (ω : ℕ → S × A) : ℝ :=
  ∑' t : ℕ, γ ^ t * C (ω t).1 (ω t).2

lemma discountedReturn_def {S A : Type*} (C : S → A → ℝ) (γ : ℝ) :
    discountedReturn C γ = fun ω ↦ ∑' t : ℕ, γ ^ t * C (ω t).1 (ω t).2 := rfl

@[simp, grind =] lemma discountedReturn_apply {S A : Type*} (C : S → A → ℝ) (γ : ℝ)
    (ω : ℕ → S × A) : discountedReturn C γ ω = ∑' t : ℕ, γ ^ t * C (ω t).1 (ω t).2 := rfl

/-- Summability of discounted stage costs along every trajectory for $0 \le \gamma < 1$ and
uniformly bounded stage costs $|C(x, a)| \le M$. -/
theorem summable_discountedReturn {S A : Type*} {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (ω : ℕ → S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * C (ω t).1 (ω t).2) := by
  refine ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max M 0)).of_norm_bounded fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left ((hC _ _).trans (le_max_left M 0)) (pow_nonneg hγ₀ t)

/-- Uniform bound $|J_\gamma(\omega)| \le \max(M, 0) / (1 - \gamma)$ on discounted returns for
$0 \le \gamma < 1$ and $|C(x, a)| \le M$. -/
theorem abs_discountedReturn_le {S A : Type*} {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (ω : ℕ → S × A) :
    |discountedReturn C γ ω| ≤ max M 0 / (1 - γ) := by
  have hsum := summable_discountedReturn hγ₀ hγ₁ hC ω
  rw [discountedReturn_apply]
  calc |∑' t : ℕ, γ ^ t * C (ω t).1 (ω t).2|
      ≤ ∑' t : ℕ, |γ ^ t * C (ω t).1 (ω t).2| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' t : ℕ, γ ^ t * max M 0 := hsum.abs.tsum_le_tsum (fun t ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
        exact mul_le_mul_of_nonneg_left ((hC _ _).trans (le_max_left M 0)) (pow_nonneg hγ₀ t))
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max M 0))
    _ = max M 0 / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_inv_mul]

/-- Convergence of finite-horizon partial sums $\sum_{t=0}^T \gamma^t C(X_t, A_t)$ to
`MDP.discountedReturn C γ ω` as $T \to \infty$ for $0 \le \gamma < 1$ and bounded $C$. -/
theorem tendsto_partialSum_discountedReturn {S A : Type*} {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (ω : ℕ → S × A) :
    Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1), γ ^ t * C (ω t).1 (ω t).2)
      atTop (𝓝 (discountedReturn C γ ω)) :=
  (summable_discountedReturn hγ₀ hγ₁ hC ω).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Measurability of `MDP.discountedReturn C γ` on $\mathbb{N} \to S \times A$ when $C$ is
jointly measurable, bounded, and $0 \le \gamma < 1$. -/
theorem measurable_discountedReturn {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x a, |C x a| ≤ M) (hC_meas : Measurable (Function.uncurry C)) :
    Measurable (discountedReturn C γ) :=
  measurable_of_tendsto_metrizable
    (fun _ ↦ Finset.measurable_sum _ fun t _ ↦
      measurable_const.mul (hC_meas.comp (measurable_pi_apply t)))
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_partialSum_discountedReturn hγ₀ hγ₁ hC ω)

/-- Measurability of `MDP.discountedReturn C γ` on countable discrete state and action spaces
for bounded stage costs $C$ and $0 \le \gamma < 1$. -/
theorem measurable_discountedReturn_of_countable {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x a, |C x a| ≤ M) : Measurable (discountedReturn C γ) :=
  measurable_discountedReturn hγ₀ hγ₁ hC (measurable_of_countable _)

private def statStepPMF {S A : Type u} (P : S → A → PMF S) (π : StationaryPolicy S A)
    (sa : S × A) : PMF (S × A) := (P sa.1 sa.2).bind fun x' ↦ (π x').map fun a' ↦ (x', a')

private def statMarginPMF {S A : Type u} (P : S → A → PMF S) (π : StationaryPolicy S A)
    (x : S) : ℕ → PMF (S × A)
  | 0 => (π x).map fun a ↦ (x, a)
  | t + 1 => (statMarginPMF P π x t).bind (statStepPMF P π)

private lemma statMarginPMF_succ_eq {S A : Type u} (P : S → A → PMF S)
    (π : StationaryPolicy S A) (x : S) : ∀ t : ℕ, statMarginPMF P π x (t + 1) =
      (π x).bind fun a ↦ (P x a).bind fun x' ↦ statMarginPMF P π x' t
  | 0 => by simp only [statMarginPMF, PMF.bind_map]; rfl
  | t + 1 => by
      rw [statMarginPMF, statMarginPMF_succ_eq P π x t]; simp only [PMF.bind_bind, statMarginPMF]

private lemma map_eval_trajMeasure_stationary {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] (P : S → A → PMF S) (π : StationaryPolicy S A) (x : S) :
    ∀ t : ℕ, (trajMeasure P π.toHistoryPolicy x).map (fun ω ↦ ω t) =
      (statMarginPMF P π x t).toMeasure
  | 0 => by rw [trajMeasure_def, trajMeasure_map_eval_zero, initTrajMeasure_def]; rfl
  | t + 1 => by
      have hpair : (trajMeasure P π.toHistoryPolicy x).map (fun ω ↦ (ω t, ω (t + 1))) =
          ((statMarginPMF P π x t).bind fun sa ↦
            (statStepPMF P π sa).map (Prod.mk sa)).toMeasure :=
        map_trajMeasure_step_compProd P π.toHistoryPolicy x t
          (fun u : (i : Finset.Iic t) → S × A ↦ u ⟨t, Finset.mem_Iic.2 le_rfl⟩)
          (measurable_pi_apply _) (statStepPMF P π) (statMarginPMF P π x t)
          (fun _ ↦ rfl) (map_eval_trajMeasure_stationary P π x t)
      have hmap2 := congrArg (Measure.map Prod.snd) hpair
      have hmap_snd : (Measure.map (fun ω : ℕ → S × A ↦ (ω t, ω (t + 1)))
          (trajMeasure P π.toHistoryPolicy x)).map Prod.snd =
          (trajMeasure P π.toHistoryPolicy x).map (fun ω ↦ ω (t + 1)) :=
        Measure.map_map measurable_snd
          ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
      have hpmf : ((statMarginPMF P π x t).bind fun sa ↦
          (statStepPMF P π sa).map (Prod.mk sa)).map Prod.snd = statMarginPMF P π x (t + 1) := by
        simp [statMarginPMF, Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_pure]
      rw [hmap_snd, PMF.toMeasure_map Prod.snd _ measurable_snd, hpmf] at hmap2
      exact hmap2

private lemma sum_toReal_bind_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∑ b : β, ((p.bind q) b).toReal * f b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * f b := by
  have hcoord : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal :=
    fun b ↦ by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
        fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
      exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hcoord, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

private lemma sum_toReal_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    ∑ b : β, ((p.map g) b).toReal * f b = ∑ a : α, (p a).toReal * f (g a) := by
  rw [← PMF.bind_pure_comp]; simp only [sum_toReal_bind_mul, Function.comp_apply]; classical
  exact Finset.sum_congr rfl fun a _ ↦ by simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Expectation of `MDP.discountedReturn` under the trajectory measure of a stationary policy
$\pi : S \to \mathrm{PMF}(A)$ starting at $x_0$ equals `randPolicyValue P C hγ₀ hγ₁ π x₀`. -/
theorem integral_discountedReturn_stationary_eq_randPolicyValue
    {S A : Type u} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (C : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : StationaryPolicy S A) (x₀ : S) :
    ∫ ω, discountedReturn C γ ω ∂(trajMeasure P π.toHistoryPolicy x₀) =
      randPolicyValue P C hγ₀ hγ₁ π x₀ := by
  obtain ⟨M, hM₀, hC⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x a, |C x a| ≤ M := ⟨∑ x : S, ∑ a : A, |C x a|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x a ↦
    (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (C x a')) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun a' _ ↦ abs_nonneg (C x' a'))
        (Finset.mem_univ x))⟩
  let g : ℕ → S → ℝ := fun t x ↦ ∑ sa : S × A, (statMarginPMF P π x t sa).toReal * C sa.1 sa.2
  have hg_zero : ∀ x, g 0 x = ∑ a : A, (π x a).toReal * C x a := fun x ↦
    sum_toReal_map_mul (π x) (fun a ↦ (x, a)) (fun sa ↦ C sa.1 sa.2)
  have hg_succ : ∀ t x, g (t + 1) x =
      ∑ a : A, (π x a).toReal * ∑ x' : S, (P x a x').toReal * g t x' := fun t x ↦ by
    simp only [g, statMarginPMF_succ_eq]; rw [sum_toReal_bind_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [sum_toReal_bind_mul]
  have hint_t : ∀ x t,
      ∫ ω, γ ^ t * C (ω t).1 (ω t).2 ∂(trajMeasure P π.toHistoryPolicy x) = γ ^ t * g t x := by
    intro x t
    let F : S × A → ℝ := fun sa ↦ γ ^ t * C sa.1 sa.2
    calc ∫ ω, F (ω t) ∂(trajMeasure P π.toHistoryPolicy x)
        = ∫ sa : S × A, F sa ∂((trajMeasure P π.toHistoryPolicy x).map (fun ω ↦ ω t)) :=
          (integral_map (measurable_pi_apply t).aemeasurable
            (measurable_of_countable F).aestronglyMeasurable).symm
      _ = ∫ sa : S × A, F sa ∂(statMarginPMF P π x t).toMeasure := by
          rw [map_eval_trajMeasure_stationary]
      _ = γ ^ t * g t x := by
          rw [integral_fintype Integrable.of_finite]
          simp only [F, smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton _ _
            (measurableSet_singleton _), g, Finset.mul_sum]
          exact Finset.sum_congr rfl fun sa _ ↦ by ring
  let V : S → ℝ := fun x ↦ ∫ ω, discountedReturn C γ ω ∂(trajMeasure P π.toHistoryPolicy x)
  have hV_series : ∀ x, V x = ∑' t : ℕ, γ ^ t * g t x := fun x ↦ by
    have hne : ∑' t : ℕ, ∫⁻ ω, ‖γ ^ t * C (ω t).1 (ω t).2‖ₑ
        ∂(trajMeasure P π.toHistoryPolicy x) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne <| (tsum_le_tsum fun t ↦
        (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (γ ^ t * M)) fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hC _ _) (pow_nonneg hγ₀ t))).trans_eq
          (by rw [lintegral_const,
            @measure_univ _ _ _ (instIsProbabilityMeasureTrajMeasure _ _ _), mul_one])).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) hM₀)
          ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)).symm
    exact (integral_tsum (fun t ↦ (measurable_const.mul ((measurable_of_countable
      (Function.uncurry C)).comp (measurable_pi_apply t))).aestronglyMeasurable) hne).trans
      (tsum_congr (hint_t x))
  have hg_bound : ∀ t x, |g t x| ≤ M := fun t x ↦ (Finset.abs_sum_le_sum_abs _ _).trans (by
    simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left (hC _ _)
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]))
  have hsum_V : ∀ x, Summable (fun t : ℕ ↦ γ ^ t * g t x) := fun x ↦
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M).of_norm_bounded fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
      exact mul_le_mul_of_nonneg_left (hg_bound t x) (pow_nonneg hγ₀ t)
  have hfixed : randPolicyBellmanOp P C γ π V = V := by
    ext x
    rw [hV_series x, (hsum_V x).tsum_eq_zero_add, pow_zero, one_mul, hg_zero x]
    have hshift : (∑' t : ℕ, γ ^ (t + 1) * g (t + 1) x) =
        γ * ∑ a : A, (π x a).toReal * ∑ x' : S, (P x a x').toReal * V x' := by
      simp_rw [pow_succ', mul_assoc, tsum_mul_left]; congr 1
      have hsum_inner : ∀ a x',
          Summable (fun t : ℕ ↦ ((π x a).toReal * (P x a x').toReal) * (γ ^ t * g t x')) :=
        fun a x' ↦ (hsum_V x').mul_left _
      rw [show (fun t : ℕ ↦ γ ^ t * g (t + 1) x) = fun t ↦
          ∑ a : A, ∑ x' : S, ((π x a).toReal * (P x a x').toReal) * (γ ^ t * g t x') from
        funext fun t ↦ by
          rw [hg_succ, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by ring,
        Summable.tsum_finsetSum (α := ℝ) (fun a _ ↦
          (hasSum_sum (α := ℝ) fun x' _ ↦ (hsum_inner a x').hasSum).summable)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Summable.tsum_finsetSum (α := ℝ) (fun x' _ ↦ hsum_inner a x'), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ ↦ by rw [tsum_mul_left, hV_series x', mul_assoc]
    rw [hshift]
    simp only [randPolicyBellmanOp_apply, bellmanActionVal_def, mul_add,
      Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum]
  exact congr_fun (randPolicyValue_unique P C hγ₀ hγ₁ π hfixed) x₀

end DiscountedReturn

end MDP

/-! ### 4. Rectangular Phi-Divergence, Radon–Nikodym, and KL Ambiguity Sets -/

section PhiDivergence

/-- General Csiszár $\varphi$-divergence between `q, p : PMF S`, defined on the discrete
measurable space `⊤` via `InformationTheory.csiszarFDiv`. -/
@[expose] def phiDivergence {S : Type*} (φ : ℝ → ℝ) (q p : PMF S) : ℝ≥0∞ :=
  @InformationTheory.csiszarFDiv S ⊤ φ (@PMF.toMeasure S ⊤ q) (@PMF.toMeasure S ⊤ p)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.phiDivergence`. -/
lemma phiDivergence_def {S : Type*} (φ : ℝ → ℝ) (q p : PMF S) :
    phiDivergence φ q p =
      @InformationTheory.csiszarFDiv S ⊤ φ (@PMF.toMeasure S ⊤ q) (@PMF.toMeasure S ⊤ p) := rfl

/-- Reflexivity of `phiDivergence`: whenever $\varphi(1) = 0$, $D_\varphi(p \parallel p) = 0$. -/
@[simp, grind =]
theorem phiDivergence_self {S : Type*} {φ : ℝ → ℝ} (hφ : φ 1 = 0) (p : PMF S) :
    phiDivergence φ p p = 0 := by
  let _mS : MeasurableSpace S := ⊤
  rw [phiDivergence_def]; exact InformationTheory.csiszarFDiv_self hφ p.toMeasure

/-- For `InformationTheory.klFun`, `phiDivergence` coincides unconditionally with
`InformationTheory.klDiv` on the discrete measurable space `⊤`. -/
theorem phiDivergence_klFun_eq_klDiv {S : Type*} (q p : PMF S) :
    phiDivergence InformationTheory.klFun q p =
      @InformationTheory.klDiv S ⊤ (@PMF.toMeasure S ⊤ q) (@PMF.toMeasure S ⊤ p) := by
  let f₁ : ℝ → ℝ := fun t ↦ t * Real.log t
  have hd1 : HasDerivAt f₁ 1 1 := by
    simpa [f₁] using (hasDerivAt_id (1 : ℝ)).fun_mul (Real.hasDerivAt_log one_ne_zero)
  have hd2 : HasDerivAt InformationTheory.klFun 0 1 := by
    simpa [sub_self] using ((hd1.add_const (1 : ℝ)).sub (hasDerivAt_id 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simpa [Pi.sub_apply] using InformationTheory.klFun_apply t)
  have hsg1 : InformationTheory.fDivSubgrad f₁ = 1 :=
    InformationTheory.fDivSubgrad_eq_of_hasDerivAt
      (Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)) hd1
  have hsg2 : InformationTheory.fDivSubgrad InformationTheory.klFun = 0 :=
    InformationTheory.fDivSubgrad_eq_of_hasDerivAt
      (InformationTheory.convexOn_klFun.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)) hd2
  have hint : ∀ t : ℝ, InformationTheory.fDivIntegrand InformationTheory.klFun t =
      InformationTheory.fDivIntegrand f₁ t := fun t ↦ by
    rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def, hsg1, hsg2,
      InformationTheory.fDivShifted_def, InformationTheory.fDivShifted_def]
    split_ifs
    · congr 1; rw [InformationTheory.klFun_apply]; ring
    · exact iSup_congr fun s ↦ congrArg ENNReal.ofReal (by rw [InformationTheory.klFun_apply]; ring)
  have hrec : InformationTheory.fDivRecession InformationTheory.klFun =
      InformationTheory.fDivRecession f₁ := by
    rw [InformationTheory.fDivRecession_def, InformationTheory.fDivRecession_def, hsg1, hsg2]
    exact iSup_congr fun t ↦ congrArg ENNReal.ofReal (by rw [InformationTheory.klFun_apply]; ring)
  let _mS : MeasurableSpace S := ⊤; rw [phiDivergence_def, InformationTheory.csiszarFDiv_def]
  simp_rw [hint]
  rw [hrec, ← InformationTheory.csiszarFDiv_def, InformationTheory.csiszarFDiv_mul_log]

/-- When `InformationTheory.fDivRecession φ = ⊤` and `¬ q.support ⊆ p.support`,
`phiDivergence φ q p = ⊤`. -/
theorem phiDivergence_eq_top_of_not_support_subset {S : Type*} {φ : ℝ → ℝ}
    (hrec : InformationTheory.fDivRecession φ = ⊤) {q p : PMF S}
    (hsub : ¬ q.support ⊆ p.support) : phiDivergence φ q p = ⊤ := by
  let _mS : MeasurableSpace S := ⊤; have _hms : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  obtain ⟨x₀, hqx₀, hpx₀⟩ := Set.not_subset.mp hsub; rw [PMF.mem_support_iff, not_not] at hpx₀
  have hnot_ac : ¬ q.toMeasure ≪ p.toMeasure := fun hac ↦ (PMF.mem_support_iff _ _).mp hqx₀ <| by
    have hq0 := hac (by rw [PMF.toMeasure_apply_singleton p x₀ (measurableSet_singleton x₀), hpx₀])
    rwa [PMF.toMeasure_apply_singleton q x₀ (measurableSet_singleton x₀)] at hq0
  have hsing_ne : (q.toMeasure.singularPart p.toMeasure) Set.univ ≠ 0 := by
    simp only [ne_eq, Measure.measure_univ_eq_zero]
    exact mt (Measure.singularPart_eq_zero q.toMeasure p.toMeasure).mp hnot_ac
  rw [phiDivergence_def, InformationTheory.csiszarFDiv_def, hrec, ENNReal.top_mul hsing_ne, add_top]

private lemma pmf_toMeasure_ac_iff_aux {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Finite S] (q p : PMF S) :
    q.toMeasure ≪ p.toMeasure ↔ ∀ x', p x' = 0 → q x' = 0 := by
  have hfin : Fintype S := Fintype.ofFinite S
  refine ⟨fun hac x' hpx' ↦ ?_, fun hac s hps ↦ ?_⟩
  · have hq0 := hac (by rw [PMF.toMeasure_apply_singleton p x' (measurableSet_singleton x'), hpx'])
    rwa [PMF.toMeasure_apply_singleton q x' (measurableSet_singleton x')] at hq0
  · classical
    have hs : MeasurableSet s := (Set.toFinite s).measurableSet
    rw [PMF.toMeasure_apply (p := p) hs, tsum_fintype, Finset.sum_eq_zero_iff] at hps
    rw [PMF.toMeasure_apply (p := q) hs, tsum_fintype, Finset.sum_eq_zero_iff]
    intro x' hx'
    by_cases hxs : x' ∈ s
    · simp [hxs, hac x' (by simpa [hxs] using hps x' hx')]
    · simp [hxs]

/-- Finite-alphabet summation formula for `phiDivergence` under absolute continuity
`∀ x', p x' = 0 → q x' = 0`. -/
theorem phiDivergence_eq_ofReal_sum_of_ac {S : Type*} [Fintype S] {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {q p : PMF S}
    (hac : ∀ x', p x' = 0 → q x' = 0) :
    phiDivergence φ q p = ENNReal.ofReal
        (∑ x' : S, if p x' = 0 then 0 else (p x').toReal * φ ((q x').toReal / (p x').toReal)) := by
  let _mS : MeasurableSpace S := ⊤
  have _hms : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hins : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
    ext t; simp [le_iff_eq_or_lt, eq_comm]
  have hcwa : ContinuousWithinAt φ (Set.Ici 0) 0 := by
    rwa [← hins, continuousWithinAt_insert_self]
  rw [phiDivergence_def,
    InformationTheory.csiszarFDiv_of_ac _ ((pmf_toMeasure_ac_iff_aux q p).mpr hac)]
  exact InformationTheory.fDiv_PMF_eq_ofReal_sum hconv hφ hcwa q p hac

/-- Extended finite-state $\varphi$-divergence between `q, p : S → ℝ` in `EReal`: uses
`InformationTheory.fDivAsymptoticSlope φ` where $p(x') = 0, q(x') \ne 0$,
`InformationTheory.fDivAtZero φ` where $p(x') \ne 0, q(x') = 0$, and `⊤` on negative inputs. -/
@[expose] def finPhiDivergence {S : Type*} [Fintype S] (φ : ℝ → ℝ) (q p : S → ℝ) : EReal := by
  classical
  exact if ∀ x', 0 ≤ q x' ∧ 0 ≤ p x' then
    ∑ x' : S, if p x' = 0 then
      (if q x' = 0 then 0 else (q x' : EReal) * InformationTheory.fDivAsymptoticSlope φ)
    else if q x' = 0 then (p x' : EReal) * InformationTheory.fDivAtZero φ
    else ((p x' * φ (q x' / p x') : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.finPhiDivergence`. -/
lemma finPhiDivergence_def {S : Type*} [Fintype S] (φ : ℝ → ℝ) (q p : S → ℝ) :
    finPhiDivergence φ q p = (by
      classical
      exact if ∀ x', 0 ≤ q x' ∧ 0 ≤ p x' then
        ∑ x' : S, if p x' = 0 then
          (if q x' = 0 then 0 else (q x' : EReal) * InformationTheory.fDivAsymptoticSlope φ)
        else if q x' = 0 then (p x' : EReal) * InformationTheory.fDivAtZero φ
        else ((p x' * φ (q x' / p x') : ℝ) : EReal)
      else ⊤) := rfl

/-- Reflexivity of `finPhiDivergence`: when $\varphi(1) = 0$ and $0 \le p(x')$ everywhere,
`finPhiDivergence φ p p = 0`. -/
theorem finPhiDivergence_self {S : Type*} [Fintype S] {φ : ℝ → ℝ} (hφ : φ 1 = 0)
    {p : S → ℝ} (hp : ∀ x', 0 ≤ p x') : finPhiDivergence φ p p = 0 := by
  rw [finPhiDivergence_def]
  classical
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun x' ↦ ⟨hp x', hp x'⟩) h]
  exact Finset.sum_eq_zero fun x' _ ↦ by by_cases h : p x' = 0 <;> simp [h, hφ]

private lemma fDivAsymptoticSlope_ne_bot_aux (φ : ℝ → ℝ) :
    InformationTheory.fDivAsymptoticSlope φ ≠ ⊥ := by
  rw [InformationTheory.fDivAsymptoticSlope_def]
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_iSup
    (fun t : Set.Ioi (1 : ℝ) ↦ (((φ t - φ 1) / ((t : ℝ) - 1) : ℝ) : EReal)) ⟨2, one_lt_two⟩))

private lemma coe_fDivRecession_add_subgrad {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ : φ 1 = 0) :
    (InformationTheory.fDivRecession φ : EReal) + (InformationTheory.fDivSubgrad φ : EReal) =
      InformationTheory.fDivAsymptoticSlope φ := by
  set a := InformationTheory.fDivSubgrad φ
  have hdiv_eq : ∀ t : Set.Ioi (1 : ℝ),
      (φ t - a * ((t : ℝ) - 1)) / ((t : ℝ) - 1) + a = (φ t - φ 1) / ((t : ℝ) - 1) :=
    fun t ↦ by have hne1 := (sub_pos.mpr t.property).ne'; rw [hφ, sub_zero]; field_simp; ring
  have hdiv_nn : ∀ t : Set.Ioi (1 : ℝ), 0 ≤ (φ t - a * ((t : ℝ) - 1)) / ((t : ℝ) - 1) := fun t ↦
    div_nonneg (sub_nonneg.mpr (InformationTheory.fDivSubgrad_spec hconv hφ
      (zero_lt_one.trans t.property))) (sub_pos.mpr t.property).le
  refine le_antisymm ?_ ?_
  · by_cases htop : InformationTheory.fDivAsymptoticSlope φ = ⊤
    · simp [htop]
    · set L := (InformationTheory.fDivAsymptoticSlope φ).toReal
      have hL : InformationTheory.fDivAsymptoticSlope φ = (L : EReal) :=
        (EReal.coe_toReal htop (fDivAsymptoticSlope_ne_bot_aux φ)).symm
      have hsec_le : ∀ t : Set.Ioi (1 : ℝ), (φ t - φ 1) / ((t : ℝ) - 1) ≤ L := fun t ↦
        EReal.coe_le_coe_iff.mp <| by
          rw [← hL, InformationTheory.fDivAsymptoticSlope_def]
          exact le_iSup
            (fun s : Set.Ioi (1 : ℝ) ↦ (((φ s - φ 1) / ((s : ℝ) - 1) : ℝ) : EReal)) t
      have haL : 0 ≤ L - a := by
        linarith [hdiv_eq ⟨2, one_lt_two⟩, hdiv_nn ⟨2, one_lt_two⟩, hsec_le ⟨2, one_lt_two⟩]
      have hrec : InformationTheory.fDivRecession φ ≤ ENNReal.ofReal (L - a) := by
        rw [InformationTheory.fDivRecession_def]
        exact iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (by linarith [hdiv_eq t, hsec_le t])
      exact (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrec) le_rfl).trans_eq
        (by rw [EReal.coe_ennreal_ofReal, max_eq_left haL, ← EReal.coe_add, sub_add_cancel,
          ← hL])
  · rw [InformationTheory.fDivAsymptoticSlope_def]
    refine iSup_le fun t ↦ ?_
    have hrec_le : ENNReal.ofReal ((φ t - a * ((t : ℝ) - 1)) / ((t : ℝ) - 1)) ≤
        InformationTheory.fDivRecession φ := by
      rw [InformationTheory.fDivRecession_def]
      exact le_iSup (fun s : Set.Ioi (1 : ℝ) ↦
        ENNReal.ofReal ((φ s - a * ((s : ℝ) - 1)) / ((s : ℝ) - 1))) t
    have hcoe_le : (((φ t - a * ((t : ℝ) - 1)) / ((t : ℝ) - 1) : ℝ) : EReal) ≤
        (InformationTheory.fDivRecession φ : EReal) := by
      simpa only [EReal.coe_ennreal_ofReal, max_eq_left (hdiv_nn t)] using
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrec_le
    rw [← hdiv_eq t, EReal.coe_add]; exact add_le_add hcoe_le le_rfl

private lemma coe_fDivIntegrand_zero_eq_add_subgrad {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ : φ 1 = 0) :
    (InformationTheory.fDivIntegrand φ 0 : EReal) =
      InformationTheory.fDivAtZero φ + (InformationTheory.fDivSubgrad φ : EReal) := by
  set a := InformationTheory.fDivSubgrad φ
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hconv hφ ht
  by_cases htop : InformationTheory.fDivAtZero φ = ⊤
  · have htop_int : InformationTheory.fDivIntegrand φ 0 = ⊤ := by
      by_contra hne
      set M := (InformationTheory.fDivIntegrand φ 0).toReal
      have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ((M + |a| + 1 : ℝ) : EReal) < (φ t : EReal) :=
        (by simpa [htop] using InformationTheory.tendsto_fDivAtZero hconv :
          Tendsto (fun t : ℝ ↦ (φ t : EReal)) (𝓝[>] 0) (𝓝 ⊤))
          (Ioi_mem_nhds (EReal.coe_lt_top _))
      have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 :=
        Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
      obtain ⟨s, hs_lt, hs_mem⟩ := (hev1.and hev2).exists
      have habs : |a * (s - 1)| ≤ |a| := by
        rw [abs_mul, abs_of_neg (sub_neg.mpr hs_mem.2), neg_sub]
        exact mul_le_of_le_one_right (abs_nonneg a) (by linarith [hs_mem.1])
      have hle : ENNReal.ofReal (M + 1) ≤ InformationTheory.fDivIntegrand φ 0 := by
        rw [InformationTheory.fDivIntegrand_def,
          InformationTheory.fDivShifted_of_nonpos φ a le_rfl]
        exact (ENNReal.ofReal_le_ofReal (by
          linarith [EReal.coe_lt_coe_iff.mp hs_lt,
            (le_abs_self (a * (s - 1))).trans habs])).trans
          (le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (φ u - a * ((u : ℝ) - 1)))
            ⟨s, hs_mem⟩)
      linarith [(ENNReal.ofReal_le_iff_le_toReal hne).mp hle]
    rw [htop, htop_int, EReal.coe_ennreal_top, EReal.top_add_coe]
  · set f₀ := (InformationTheory.fDivAtZero φ).toReal
    have hf₀ : InformationTheory.fDivAtZero φ = (f₀ : EReal) :=
      (EReal.coe_toReal htop (InformationTheory.fDivAtZero_ne_bot hconv)).symm
    have hsub : Tendsto (fun t : ℝ ↦ φ t - a * (t - 1)) (𝓝[>] 0) (𝓝 (f₀ + a)) := by
      simpa using (EReal.tendsto_coe.mp (hf₀ ▸ InformationTheory.tendsto_fDivAtZero hconv)).sub
        (((by fun_prop : ContinuousAt (fun t : ℝ ↦ a * (t - 1)) 0).tendsto).mono_left
          nhdsWithin_le_nhds)
    have h0_nn : 0 ≤ f₀ + a := ge_of_tendsto hsub
      (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (ha t ht))
    have h0_eq : InformationTheory.fDivIntegrand φ 0 = ENNReal.ofReal (f₀ + a) := by
      rw [InformationTheory.fDivIntegrand_def]
      exact tendsto_nhds_unique (((((InformationTheory.continuousOn_fDivShifted hconv hφ
        ha).continuousWithinAt le_rfl).mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))).congr' (eventually_nhdsWithin_of_forall
        fun t ht ↦ InformationTheory.fDivShifted_of_pos φ a ht))
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub)
    rw [h0_eq, hf₀, EReal.coe_ennreal_ofReal, max_eq_left h0_nn, EReal.coe_add]

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, EReal.coe_add]

private lemma ereal_mul_ne_bot_of_pos {r : ℝ} {x : EReal} (hr : 0 < r) (hx : x ≠ ⊥) :
    (r : EReal) * x ≠ ⊥ := fun hbot ↦ by
  rcases (EReal.mul_eq_bot (r : EReal) x).mp hbot with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact EReal.coe_ne_bot _ h
  · exact hx h
  · exact EReal.coe_ne_top _ h
  · exact absurd h (not_lt_of_gt (EReal.coe_pos.mpr hr))

private lemma finset_sum_ereal_ne_bot {ι : Type*} (t : Finset ι) (g : ι → EReal)
    (ht : ∀ i ∈ t, g i ≠ ⊥) : ∑ i ∈ t, g i ≠ ⊥ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr
        ⟨ht a (Finset.mem_insert_self a t), ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)⟩

private lemma finset_sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hne : ∀ i ∈ s, g i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : g i₀ = ⊤) : ∑ i ∈ s, g i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s g hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ereal_ne_bot _ g fun i hi ↦ hne i (Finset.mem_of_mem_erase hi))

private lemma phiDivergence_eq_sum_csiszarPerspective {S : Type*} [Fintype S]
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (q p : PMF S) :
    phiDivergence φ q p =
      ∑ x' : S, InformationTheory.csiszarPerspective φ (q x').toReal (p x').toReal := by
  let _mS : MeasurableSpace S := ⊤
  have _hms : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let ξ : Measure S := Measure.count
  have hξ_fin : IsFiniteMeasure ξ :=
    ⟨by simp [ξ, Measure.count_apply_finite (Set.univ : Set S) Set.finite_univ]⟩
  have hac : ∀ r : PMF S, r.toMeasure ≪ ξ := fun r ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hs0 : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ ξ s := by
        simpa [ξ] using measure_mono (Set.singleton_subset_iff.mpr hx) (μ := ξ)
      simp [hs] at h1
    simp [hs0]
  have hrn : ∀ (r : PMF S) (x' : S),
      (r.toMeasure.rnDeriv ξ x').toReal = (r x').toReal := fun r x' ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by simp [ξ]) (by simp [ξ])]
    simp [ξ, PMF.toMeasure_apply_singleton r x' (measurableSet_singleton x')]
  rw [phiDivergence_def, InformationTheory.csiszarFDiv_eq_lintegral_of_ac hconv (hac q) (hac p)]
  simp_rw [hrn]
  rw [show ξ = Measure.count from rfl, lintegral_count, tsum_fintype]

private lemma fDivRecession_eq_of_finite {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) φ)
    (hφ : φ 1 = 0) {L : ℝ} (hL : InformationTheory.fDivAsymptoticSlope φ = (L : EReal)) :
    InformationTheory.fDivRecession φ = ENNReal.ofReal (L - InformationTheory.fDivSubgrad φ) ∧
      InformationTheory.fDivSubgrad φ ≤ L := by
  have hrel := coe_fDivRecession_add_subgrad hconv hφ
  have hne : InformationTheory.fDivRecession φ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe, hL] at hrel
    exact EReal.coe_ne_top _ hrel.symm
  have h1 : (InformationTheory.fDivRecession φ).toReal + InformationTheory.fDivSubgrad φ = L := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, EReal.coe_ennreal_toReal hne, hrel, hL]
  exact ⟨by rw [← ENNReal.ofReal_toReal hne]; congr 1; linarith,
    by linarith [ENNReal.toReal_nonneg (a := InformationTheory.fDivRecession φ)]⟩

private lemma fDivIntegrand_zero_eq_of_finite {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) φ)
    (hφ : φ 1 = 0) {f₀ : ℝ} (hf₀ : InformationTheory.fDivAtZero φ = (f₀ : EReal)) :
    InformationTheory.fDivIntegrand φ 0 =
      ENNReal.ofReal (f₀ + InformationTheory.fDivSubgrad φ) ∧
      0 ≤ f₀ + InformationTheory.fDivSubgrad φ := by
  have hrel := coe_fDivIntegrand_zero_eq_add_subgrad hconv hφ
  have hne : InformationTheory.fDivIntegrand φ 0 ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, hf₀, ← EReal.coe_add] at hrel
    exact EReal.coe_ne_top _ hrel.symm
  have h1 : (InformationTheory.fDivIntegrand φ 0).toReal =
      f₀ + InformationTheory.fDivSubgrad φ := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_ennreal_toReal hne, hrel, hf₀, EReal.coe_add]
  exact ⟨by rw [← ENNReal.ofReal_toReal hne, h1],
    by linarith [ENNReal.toReal_nonneg (a := InformationTheory.fDivIntegrand φ 0)]⟩

/-- Exact finite-alphabet bridge between `phiDivergence` and `finPhiDivergence` without requiring
absolute continuity $q \ll p$ or boundedness of $f(0^+)$ / $f'(\infty)$. -/
theorem coe_phiDivergence_eq_finPhiDivergence {S : Type*} [Fintype S] {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ : φ 1 = 0) (q p : PMF S) :
    (phiDivergence φ q p : EReal) =
      finPhiDivergence φ (fun x' ↦ (q x').toReal) (fun x' ↦ (p x').toReal) := by
  classical
  have hnn : ∀ x' : S, 0 ≤ (q x').toReal ∧ 0 ≤ (p x').toReal := fun _ ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  let term : S → EReal := fun x' ↦
    if (p x').toReal = 0 then
      (if (q x').toReal = 0 then 0
        else ((q x').toReal : EReal) * InformationTheory.fDivAsymptoticSlope φ)
    else if (q x').toReal = 0 then ((p x').toReal : EReal) * InformationTheory.fDivAtZero φ
    else (((p x').toReal * φ ((q x').toReal / (p x').toReal) : ℝ) : EReal)
  have hterm_ne_bot : ∀ x' ∈ (Finset.univ : Finset S), term x' ≠ ⊥ := fun x' _ ↦ by
    dsimp only [term]
    by_cases hp0 : (p x').toReal = 0 <;> by_cases hq0 : (q x').toReal = 0
    · simp [hp0, hq0]
    · simpa [hp0, hq0] using ereal_mul_ne_bot_of_pos
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)) (fDivAsymptoticSlope_ne_bot_aux φ)
    · simpa [hp0, hq0] using ereal_mul_ne_bot_of_pos
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0))
        (InformationTheory.fDivAtZero_ne_bot hconv)
    · simp only [hp0, hq0, ↓reduceIte, ne_eq, EReal.coe_ne_bot, not_false_eq_true]
  rw [phiDivergence_eq_sum_csiszarPerspective hconv, finPhiDivergence_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hnn h]
  have htop_eq : ∀ x₀ : S,
      InformationTheory.csiszarPerspective φ (q x₀).toReal (p x₀).toReal = ⊤ → term x₀ = ⊤ →
      ((∑ x' : S, InformationTheory.csiszarPerspective φ (q x').toReal (p x').toReal : ℝ≥0∞) :
        EReal) = ∑ x' : S, term x' := fun x₀ hl hr ↦ by
    have hlhs :
        (∑ x' : S, InformationTheory.csiszarPerspective φ (q x').toReal (p x').toReal) = ⊤ :=
      top_le_iff.mp (hl.symm.le.trans
        (Finset.single_le_sum (f := fun x' ↦ InformationTheory.csiszarPerspective φ
          (q x').toReal (p x').toReal) (fun _ _ ↦ zero_le) (Finset.mem_univ x₀)))
    rw [hlhs, EReal.coe_ennreal_top,
      finset_sum_ereal_eq_top_of_mem Finset.univ term hterm_ne_bot (Finset.mem_univ x₀) hr]
  by_cases hsing_top : ∃ x₀ : S, (p x₀).toReal = 0 ∧ (q x₀).toReal ≠ 0 ∧
      InformationTheory.fDivAsymptoticSlope φ = ⊤
  · obtain ⟨x₀, hp0, hq0, htop⟩ := hsing_top
    have hq_pos : 0 < (q x₀).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
    have hrec_top : InformationTheory.fDivRecession φ = ⊤ := by
      by_contra hne
      have hrel := coe_fDivRecession_add_subgrad hconv hφ
      rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_add, htop] at hrel
      exact EReal.coe_ne_top _ hrel
    exact htop_eq x₀
      (by rw [InformationTheory.csiszarPerspective_of_nonpos φ _ hp0.le, hrec_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq_pos).ne'])
      (by dsimp only [term]; simp [hp0, hq0, htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr hq_pos)])
  by_cases hzero_top :
      ∃ x₀ : S, (p x₀).toReal ≠ 0 ∧ (q x₀).toReal = 0 ∧ InformationTheory.fDivAtZero φ = ⊤
  · obtain ⟨x₀, hp0, hq0, htop⟩ := hzero_top
    have hp_pos : 0 < (p x₀).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hint_top : InformationTheory.fDivIntegrand φ 0 = ⊤ :=
      EReal.coe_ennreal_eq_top_iff.mp <| by
        have h1 := coe_fDivIntegrand_zero_eq_add_subgrad hconv hφ
        rwa [htop, EReal.top_add_coe] at h1
    exact htop_eq x₀
      (by rw [InformationTheory.csiszarPerspective_of_pos φ _ hp_pos, hq0, zero_div, hint_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp_pos).ne'])
      (by dsimp only [term]; simp [hp0, hq0, htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr hp_pos)])
  push Not at hsing_top hzero_top
  set a := InformationTheory.fDivSubgrad φ
  let r : S → ℝ := fun x' ↦
    if (p x').toReal = 0 then
      (if (q x').toReal = 0 then 0
        else (q x').toReal * (InformationTheory.fDivAsymptoticSlope φ).toReal)
    else if (q x').toReal = 0 then (p x').toReal * (InformationTheory.fDivAtZero φ).toReal
    else (p x').toReal * φ ((q x').toReal / (p x').toReal)
  have hcoord : ∀ x' : S, term x' = (r x' : EReal) ∧
      0 ≤ r x' - a * ((q x').toReal - (p x').toReal) ∧
      InformationTheory.csiszarPerspective φ (q x').toReal (p x').toReal =
        ENNReal.ofReal (r x' - a * ((q x').toReal - (p x').toReal)) := fun x' ↦ by
    by_cases hp0 : (p x').toReal = 0 <;> by_cases hq0 : (q x').toReal = 0
    · simp [term, r, hp0, hq0]
    · have hL : InformationTheory.fDivAsymptoticSlope φ =
          ((InformationTheory.fDivAsymptoticSlope φ).toReal : EReal) :=
        (EReal.coe_toReal (hsing_top x' hp0 hq0) (fDivAsymptoticSlope_ne_bot_aux φ)).symm
      have hrec := fDivRecession_eq_of_finite hconv hφ hL
      refine ⟨by simp [term, r, hp0, hq0, EReal.coe_mul, ← hL],
        by simp [r, hp0, hq0]; nlinarith [hrec.2, ENNReal.toReal_nonneg (a := q x')], ?_⟩
      simp only [r, hp0, hq0, ↓reduceIte,
        InformationTheory.csiszarPerspective_of_nonpos φ _ le_rfl, hrec.1]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; congr 1; ring
    · have hp_pos : 0 < (p x').toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
      have hf₀ : InformationTheory.fDivAtZero φ =
          ((InformationTheory.fDivAtZero φ).toReal : EReal) :=
        (EReal.coe_toReal (hzero_top x' hp0 hq0) (InformationTheory.fDivAtZero_ne_bot hconv)).symm
      have hz := fDivIntegrand_zero_eq_of_finite hconv hφ hf₀
      refine ⟨by simp [term, r, hp0, hq0, EReal.coe_mul, ← hf₀],
        by simp [r, hp0, hq0]; nlinarith [hz.2, ENNReal.toReal_nonneg (a := p x')], ?_⟩
      simp only [r, hp0, hq0, ↓reduceIte, InformationTheory.csiszarPerspective_of_pos φ _ hp_pos,
        zero_div, hz.1]
      rw [← ENNReal.ofReal_mul hp_pos.le]; congr 1; ring
    · have hq_pos : 0 < (q x').toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
      have hp_pos : 0 < (p x').toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
      have hspec := InformationTheory.fDivSubgrad_spec hconv hφ (div_pos hq_pos hp_pos)
      refine ⟨by simp [term, r, hp0, hq0], ?_, ?_⟩
      · simp only [r, hp0, hq0, ↓reduceIte]
        rw [show (p x').toReal * φ ((q x').toReal / (p x').toReal) -
              a * ((q x').toReal - (p x').toReal) = (p x').toReal *
              (φ ((q x').toReal / (p x').toReal) -
                a * ((q x').toReal / (p x').toReal - 1)) by field_simp [hp_pos.ne']]
        exact mul_nonneg hp_pos.le (sub_nonneg.mpr hspec)
      · simp only [r, hp0, hq0, ↓reduceIte]
        rw [InformationTheory.csiszarPerspective_of_pos φ _ hp_pos,
          InformationTheory.fDivIntegrand_def,
          InformationTheory.fDivShifted_of_pos φ a (div_pos hq_pos hp_pos),
          ← ENNReal.ofReal_mul hp_pos.le]; congr 1; field_simp [hp_pos.ne']
  have hsum_eq : (∑ x' : S, (r x' - a * ((q x').toReal - (p x').toReal))) = ∑ x' : S, r x' := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      PMF.sum_toReal_eq_one, sub_self, mul_zero, sub_zero]
  simp_rw [fun x' ↦ (hcoord x').2.2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x' _ ↦ (hcoord x').2.1, hsum_eq,
    EReal.coe_ennreal_ofReal, max_eq_left (hsum_eq ▸ Finset.sum_nonneg fun x' _ ↦
      (hcoord x').2.1), coe_finset_sum_ereal]
  exact Finset.sum_congr rfl fun x' _ ↦ (hcoord x').1.symm

/-- Finite-alphabet summation formula for `phiDivergence` without assuming absolute continuity
$q \ll p$, weighting singular coordinates $p(x') = 0$ by the finite asymptotic slope `L`. -/
theorem phiDivergence_eq_ofReal_sum {S : Type*} [Fintype S] {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {L : ℝ}
    (hL : InformationTheory.fDivAsymptoticSlope φ = (L : EReal)) (q p : PMF S) :
    phiDivergence φ q p = ENNReal.ofReal (∑ x' : S,
        if p x' = 0 then (q x').toReal * L
        else (p x').toReal * φ ((q x').toReal / (p x').toReal)) := by
  have hcoe := coe_phiDivergence_eq_finPhiDivergence hconv hφ q p
  classical
  rw [finPhiDivergence_def, ite_eq_left_iff.mpr fun h ↦ absurd
    (fun _ ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩) h, hL,
    tendsto_nhds_unique (InformationTheory.tendsto_fDivAtZero hconv)
      ((continuous_coe_real_ereal.tendsto (φ 0)).comp hcont0)] at hcoe
  have hterm :
      (∑ x' : S, if (p x').toReal = 0 then
          (if (q x').toReal = 0 then 0 else ((q x').toReal : EReal) * (L : EReal))
        else if (q x').toReal = 0 then ((p x').toReal : EReal) * (φ 0 : EReal)
        else (((p x').toReal * φ ((q x').toReal / (p x').toReal) : ℝ) : EReal)) =
      ((∑ x' : S, if p x' = 0 then (q x').toReal * L
        else (p x').toReal * φ ((q x').toReal / (p x').toReal) : ℝ) : EReal) := by
    rw [coe_finset_sum_ereal]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
    by_cases hp0 : p x' = 0 <;> by_cases hq0 : q x' = 0
    · simp [hp0, hq0]
    · simp [hp0, (ENNReal.toReal_pos hq0 (q.apply_ne_top x')).ne', EReal.coe_mul]
    · simp [hp0, (ENNReal.toReal_pos hp0 (p.apply_ne_top x')).ne', hq0, EReal.coe_mul]
    · simp [hp0, (ENNReal.toReal_pos hp0 (p.apply_ne_top x')).ne',
        (ENNReal.toReal_pos hq0 (q.apply_ne_top x')).ne']
  rw [hterm] at hcoe
  have hres := congrArg EReal.toENNReal hcoe
  rwa [EReal.toENNReal_coe, EReal.real_coe_toENNReal] at hres

/-- Finite-state summation formula for `finPhiDivergence` under right continuity at $0$,
nonnegativity, and $p(x') = 0 \implies q(x') = 0$. -/
theorem finPhiDivergence_eq_coe_sum_of_ac {S : Type*} [Fintype S] {φ : ℝ → ℝ}
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {q p : S → ℝ}
    (hq : ∀ x', 0 ≤ q x') (hp : ∀ x', 0 ≤ p x') (hac : ∀ x', p x' = 0 → q x' = 0) :
    finPhiDivergence φ q p =
      ((∑ x' : S, if p x' = 0 then 0 else p x' * φ (q x' / p x') : ℝ) : EReal) := by
  have hf₀ : InformationTheory.fDivAtZero φ = (φ 0 : EReal) := by
    rw [InformationTheory.fDivAtZero_def]
    exact ((continuous_coe_real_ereal.tendsto (φ 0)).comp hcont0).limUnder_eq
  rw [finPhiDivergence_def]
  classical
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun x' ↦ ⟨hq x', hp x'⟩) h, hf₀, coe_finset_sum_ereal]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  by_cases hp0 : p x' = 0
  · simp [hp0, hac x' hp0]
  · by_cases hq0 : q x' = 0 <;> simp [hp0, hq0, EReal.coe_mul]

/-- Unconditional Gibbs–Jensen nonnegativity of `finPhiDivergence` without requiring absolute
continuity $p(x') = 0 \implies q(x') = 0$. -/
theorem finPhiDivergence_nonneg {S : Type*} [Fintype S] {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ : φ 1 = 0) {q p : S → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) : 0 ≤ finPhiDivergence φ q p := by
  have hcoe := coe_phiDivergence_eq_finPhiDivergence hconv hφ hq.toPMF hp.toPMF
  rw [show (fun x' ↦ (hq.toPMF x').toReal) = q from funext hq.toReal_toPMF_apply,
    show (fun x' ↦ (hp.toPMF x').toReal) = p from funext hp.toReal_toPMF_apply] at hcoe
  rw [← hcoe]; exact EReal.coe_ennreal_nonneg _

/-- Classical real-valued Gibbs–Jensen nonnegativity for finite-state $\varphi$-divergence: if
$\varphi$ is convex on $[0, \infty)$ with $\varphi(1) = 0$, $q, p$ are probability distributions,
and $p(x') = 0 \implies q(x') = 0$, then
$0 \le \sum_{x'} \mathbf{1}_{p(x') \ne 0}\,p(x')\,\varphi(q(x') / p(x'))$. -/
theorem finPhiDivergence_real_sum_nonneg {S : Type*} [Fintype S] {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) φ) (hφ : φ 1 = 0) {q p : S → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) (hac : ∀ x', p x' = 0 → q x' = 0) :
    0 ≤ ∑ x' : S, if p x' = 0 then 0 else p x' * φ (q x' / p x') := by
  classical
  let s : Finset S := Finset.univ.filter fun x' ↦ p x' ≠ 0
  have hp_sum : ∑ x' ∈ s, p x' = 1 := by
    rw [← hp.sum_eq_one]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x' _ hx' ↦ by simpa [s] using hx'
  have hjensen := hconv.map_sum_le (fun x' _ ↦ hp.nonneg x') hp_sum
    (fun x' _ ↦ div_nonneg (hq.nonneg x') (hp.nonneg x'))
  have hmean : (∑ x' ∈ s, p x' • (q x' / p x')) = 1 := by
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl fun x' hx' ↦ mul_div_cancel₀ _ (by simpa [s] using hx'),
      ← hq.sum_eq_one]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x' _ hx' ↦
      hac x' (by simpa [s] using hx')
  rw [hmean, hφ] at hjensen
  refine hjensen.trans_eq ?_
  simp only [s, smul_eq_mul, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x' _ ↦ by by_cases hpx' : p x' = 0 <;> simp [hpx']

end PhiDivergence

section RectangularAmbiguitySets

/-- State-action $(s, a)$-rectangular ambiguity set around nominal kernel $P$ with respect to
divergence $D$ and radius $K : S \to A \to \beta$. -/
@[expose] def IsRectangularAmbiguitySet {S A β : Type*} [LE β] (P : S → A → PMF S)
    (D : PMF S → PMF S → β) (K : S → A → β) : Set (S → A → PMF S) :=
  {Ptilde | ∀ x a, D (Ptilde x a) (P x a) ≤ K x a}

lemma isRectangularAmbiguitySet_def {S A β : Type*} [LE β] (P : S → A → PMF S)
    (D : PMF S → PMF S → β) (K : S → A → β) :
    IsRectangularAmbiguitySet P D K = {Ptilde | ∀ x a, D (Ptilde x a) (P x a) ≤ K x a} := rfl

@[grind =]
lemma mem_isRectangularAmbiguitySet_iff {S A β : Type*} [LE β] {P : S → A → PMF S}
    {D : PMF S → PMF S → β} {K : S → A → β} {Ptilde : S → A → PMF S} :
    Ptilde ∈ IsRectangularAmbiguitySet P D K ↔ ∀ x a, D (Ptilde x a) (P x a) ≤ K x a := Iff.rfl

/-- If $D(p \parallel p) = 0$ and $0 \le K(x, a)$ everywhere, then $P$ lies in
`IsRectangularAmbiguitySet P D K`. -/
theorem self_mem_isRectangularAmbiguitySet {S A β : Type*} [LE β] [Zero β]
    {P : S → A → PMF S} {D : PMF S → PMF S → β} {K : S → A → β}
    (hD : ∀ p, D p p = 0) (hK : ∀ x a, 0 ≤ K x a) : P ∈ IsRectangularAmbiguitySet P D K :=
  mem_isRectangularAmbiguitySet_iff.mpr fun x a ↦ by simpa only [hD (P x a)] using hK x a

/-- Monotonicity of `IsRectangularAmbiguitySet` in the radius function $K$. -/
theorem isRectangularAmbiguitySet_mono {S A β : Type*} [Preorder β] (P : S → A → PMF S)
    (D : PMF S → PMF S → β) {K₁ K₂ : S → A → β} (hK : ∀ x a, K₁ x a ≤ K₂ x a) :
    IsRectangularAmbiguitySet P D K₁ ⊆ IsRectangularAmbiguitySet P D K₂ :=
  fun _ hP x a ↦ (hP x a).trans (hK x a)

/-- Rectangular $\varphi$-divergence ambiguity set around $P$ with radius
$K : S \to A \to \mathbb{R}$, requiring $0 \le K(x, a)$ and
`phiDivergence φ (Ptilde x a) (P x a) ≤ ENNReal.ofReal (K x a)` everywhere. -/
@[expose] def phiAmbiguitySet {S A : Type*} (P : S → A → PMF S) (φ : ℝ → ℝ)
    (K : S → A → ℝ) : Set (S → A → PMF S) :=
  {Ptilde | ∀ x a, 0 ≤ K x a ∧ phiDivergence φ (Ptilde x a) (P x a) ≤ ENNReal.ofReal (K x a)}

lemma phiAmbiguitySet_def {S A : Type*} (P : S → A → PMF S) (φ : ℝ → ℝ) (K : S → A → ℝ) :
    phiAmbiguitySet P φ K =
      {Ptilde | ∀ x a, 0 ≤ K x a ∧
        phiDivergence φ (Ptilde x a) (P x a) ≤ ENNReal.ofReal (K x a)} := rfl

@[grind =]
lemma mem_phiAmbiguitySet_iff {S A : Type*} {P : S → A → PMF S} {φ : ℝ → ℝ}
    {K : S → A → ℝ} {Ptilde : S → A → PMF S} :
    Ptilde ∈ phiAmbiguitySet P φ K ↔
      ∀ x a, 0 ≤ K x a ∧ phiDivergence φ (Ptilde x a) (P x a) ≤ ENNReal.ofReal (K x a) := Iff.rfl

/-- For nonnegative radius $K \ge 0$, `phiAmbiguitySet P φ K` equals
`IsRectangularAmbiguitySet P (phiDivergence φ) (fun x a ↦ ENNReal.ofReal (K x a))`. -/
theorem phiAmbiguitySet_eq_isRectangularAmbiguitySet_of_nonneg {S A : Type*}
    (P : S → A → PMF S) (φ : ℝ → ℝ) {K : S → A → ℝ} (hK : ∀ x a, 0 ≤ K x a) :
    phiAmbiguitySet P φ K =
      IsRectangularAmbiguitySet P (phiDivergence φ) (fun x a ↦ ENNReal.ofReal (K x a)) := by
  ext Ptilde
  rw [mem_phiAmbiguitySet_iff, mem_isRectangularAmbiguitySet_iff]
  exact forall₂_congr fun x a ↦ and_iff_right (hK x a)

/-- Nominal kernel membership in `phiAmbiguitySet` for $\varphi(1) = 0$ and $0 \le K$. -/
theorem self_mem_phiAmbiguitySet {S A : Type*} {P : S → A → PMF S} {φ : ℝ → ℝ}
    {K : S → A → ℝ} (hφ : φ 1 = 0) (hK : ∀ x a, 0 ≤ K x a) : P ∈ phiAmbiguitySet P φ K :=
  mem_phiAmbiguitySet_iff.mpr fun x a ↦ ⟨hK x a, by simp [phiDivergence_self hφ]⟩

/-- Monotonicity of `phiAmbiguitySet` in the radius function $K$. -/
theorem phiAmbiguitySet_mono {S A : Type*} (P : S → A → PMF S) (φ : ℝ → ℝ)
    {K₁ K₂ : S → A → ℝ} (hK : ∀ x a, K₁ x a ≤ K₂ x a) :
    phiAmbiguitySet P φ K₁ ⊆ phiAmbiguitySet P φ K₂ := fun _ hP x a ↦
  ⟨(hP x a).1.trans (hK x a), (hP x a).2.trans (ENNReal.ofReal_le_ofReal (hK x a))⟩

/-- Rectangular Radon–Nikodym likelihood-ratio ambiguity set around $P$, consisting of kernels
$\tilde{P}$ satisfying $\tilde{P}(x' \mid x, a) \le K(x, a)\,P(x' \mid x, a)$. -/
@[expose] def rnKernelAmbiguitySet {S A : Type*} (P : S → A → PMF S) (K : S → A → ℝ) :
    Set (S → A → PMF S) :=
  {Ptilde | ∀ x a x', (Ptilde x a x').toReal ≤ K x a * (P x a x').toReal}

lemma rnKernelAmbiguitySet_def {S A : Type*} (P : S → A → PMF S) (K : S → A → ℝ) :
    rnKernelAmbiguitySet P K =
      {Ptilde | ∀ x a x', (Ptilde x a x').toReal ≤ K x a * (P x a x').toReal} := rfl

@[grind =]
lemma mem_rnKernelAmbiguitySet_iff {S A : Type*} {P : S → A → PMF S} {K : S → A → ℝ}
    {Ptilde : S → A → PMF S} :
    Ptilde ∈ rnKernelAmbiguitySet P K ↔
      ∀ x a x', (Ptilde x a x').toReal ≤ K x a * (P x a x').toReal := Iff.rfl

/-- Nominal kernel membership in `rnKernelAmbiguitySet` whenever $1 \le K(x, a)$ for all $x, a$. -/
theorem self_mem_rnKernelAmbiguitySet {S A : Type*} {P : S → A → PMF S} {K : S → A → ℝ}
    (hK : ∀ x a, 1 ≤ K x a) : P ∈ rnKernelAmbiguitySet P K := fun _ _ _ ↦
  le_mul_of_one_le_left ENNReal.toReal_nonneg (hK _ _)

/-- Monotonicity of `rnKernelAmbiguitySet` in the likelihood-ratio bound $K$. -/
theorem rnKernelAmbiguitySet_mono {S A : Type*} (P : S → A → PMF S)
    {K₁ K₂ : S → A → ℝ} (hK : ∀ x a, K₁ x a ≤ K₂ x a) :
    rnKernelAmbiguitySet P K₁ ⊆ rnKernelAmbiguitySet P K₂ := fun _ hP x a x' ↦
  (hP x a x').trans (mul_le_mul_of_nonneg_right (hK x a) ENNReal.toReal_nonneg)

/-- Rectangular Kullback–Leibler divergence ambiguity set around $P$ with radius
$K : S \to A \to \mathbb{R}$, requiring $0 \le K(x, a)$ and
$D_{\mathrm{KL}}(\tilde{P}(\cdot \mid x, a) \parallel P(\cdot \mid x, a)) \le
\mathrm{ofReal}(K(x, a))$ on the discrete space `⊤`. -/
@[expose] def klKernelAmbiguitySet {S A : Type*} (P : S → A → PMF S) (K : S → A → ℝ) :
    Set (S → A → PMF S) :=
  let _mS : MeasurableSpace S := ⊤
  {Ptilde | ∀ x a, 0 ≤ K x a ∧
    InformationTheory.klDiv (Ptilde x a).toMeasure (P x a).toMeasure ≤ ENNReal.ofReal (K x a)}

lemma klKernelAmbiguitySet_def {S A : Type*} (P : S → A → PMF S) (K : S → A → ℝ) :
    klKernelAmbiguitySet P K =
      let _mS : MeasurableSpace S := ⊤
      {Ptilde | ∀ x a, 0 ≤ K x a ∧
        InformationTheory.klDiv (Ptilde x a).toMeasure (P x a).toMeasure ≤
          ENNReal.ofReal (K x a)} := rfl

@[grind =]
lemma mem_klKernelAmbiguitySet_iff {S A : Type*} {P : S → A → PMF S} {K : S → A → ℝ}
    {Ptilde : S → A → PMF S} :
    Ptilde ∈ klKernelAmbiguitySet P K ↔
      let _mS : MeasurableSpace S := ⊤
      ∀ x a, 0 ≤ K x a ∧
        InformationTheory.klDiv (Ptilde x a).toMeasure (P x a).toMeasure ≤
          ENNReal.ofReal (K x a) := Iff.rfl

/-- Nominal kernel membership in `klKernelAmbiguitySet` whenever $0 \le K(x, a)$ for all $x, a$. -/
theorem self_mem_klKernelAmbiguitySet {S A : Type*} {P : S → A → PMF S} {K : S → A → ℝ}
    (hK : ∀ x a, 0 ≤ K x a) : P ∈ klKernelAmbiguitySet P K := by
  rw [mem_klKernelAmbiguitySet_iff]; dsimp only; exact fun x a ↦ ⟨hK x a, by simp⟩

/-- Monotonicity of `klKernelAmbiguitySet` in the KL radius function $K$. -/
theorem klKernelAmbiguitySet_mono {S A : Type*} (P : S → A → PMF S)
    {K₁ K₂ : S → A → ℝ} (hK : ∀ x a, K₁ x a ≤ K₂ x a) :
    klKernelAmbiguitySet P K₁ ⊆ klKernelAmbiguitySet P K₂ := by
  intro Ptilde hP; rw [mem_klKernelAmbiguitySet_iff] at hP ⊢; dsimp only at hP ⊢
  exact fun x a ↦ ⟨(hP x a).1.trans (hK x a), (hP x a).2.trans (ENNReal.ofReal_le_ofReal (hK x a))⟩

/-- Exact identification of the $\varphi$-divergence ambiguity ball for
`InformationTheory.klFun` with `klKernelAmbiguitySet` on arbitrary state and action spaces. -/
theorem phiAmbiguitySet_klFun_eq_klKernelAmbiguitySet {S A : Type*}
    (P : S → A → PMF S) (K : S → A → ℝ) :
    phiAmbiguitySet P InformationTheory.klFun K = klKernelAmbiguitySet P K := by
  ext Ptilde; rw [mem_phiAmbiguitySet_iff, mem_klKernelAmbiguitySet_iff]
  dsimp only; simp_rw [phiDivergence_klFun_eq_klDiv]

/-- Every rectangular KL ambiguity ball is contained in the corresponding
$\varphi$-divergence ambiguity ball for `InformationTheory.klFun` on arbitrary spaces. -/
theorem klKernelAmbiguitySet_subset_phiAmbiguitySet {S A : Type*}
    (P : S → A → PMF S) (K : S → A → ℝ) :
    klKernelAmbiguitySet P K ⊆ phiAmbiguitySet P InformationTheory.klFun K :=
  (phiAmbiguitySet_klFun_eq_klKernelAmbiguitySet P K).symm.subset

private lemma sum_toReal_klFun_eq_sum_toReal_mul_log {S : Type*} [Fintype S] (q p : PMF S)
    (hac : ∀ x', p x' = 0 → q x' = 0) :
    (∑ x' : S, if p x' = 0 then 0
        else (p x').toReal * InformationTheory.klFun ((q x').toReal / (p x').toReal)) =
      ∑ x' : S, (q x').toReal * Real.log ((q x').toReal / (p x').toReal) := by
  have hpt : ∀ x' : S, (if p x' = 0 then 0
        else (p x').toReal * InformationTheory.klFun ((q x').toReal / (p x').toReal)) =
      (q x').toReal * Real.log ((q x').toReal / (p x').toReal) +
        ((p x').toReal - (q x').toReal) := fun x' ↦ by
    by_cases hpx' : p x' = 0
    · simp [hpx', hac x' hpx']
    · rw [ite_eq_right hpx', InformationTheory.klFun_apply]
      field_simp [(ENNReal.toReal_pos hpx' (p.apply_ne_top x')).ne']; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
    sub_self, add_zero]

private lemma klDiv_pmf_eq_ofReal_sum_aux {S : Type*} [Fintype S] (q p : PMF S)
    (hac : ∀ x', p x' = 0 → q x' = 0) :
    @InformationTheory.klDiv S ⊤ (@PMF.toMeasure S ⊤ q) (@PMF.toMeasure S ⊤ p) =
      ENNReal.ofReal (∑ x' : S, (q x').toReal * Real.log ((q x').toReal / (p x').toReal)) := by
  have hcont0 : Tendsto InformationTheory.klFun (𝓝[>] 0) (𝓝 (InformationTheory.klFun 0)) :=
    (((Real.continuous_mul_log.add continuous_const).sub continuous_id).congr
      fun t ↦ (InformationTheory.klFun_apply t).symm).continuousWithinAt
  rw [← phiDivergence_klFun_eq_klDiv, phiDivergence_eq_ofReal_sum_of_ac
      (InformationTheory.convexOn_klFun.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0))
      InformationTheory.klFun_one hcont0 hac, sum_toReal_klFun_eq_sum_toReal_mul_log q p hac]

private lemma sum_toReal_mul_log_nonneg {S : Type*} [Fintype S] (q p : PMF S)
    (hac : ∀ x', p x' = 0 → q x' = 0) :
    0 ≤ ∑ x' : S, (q x').toReal * Real.log ((q x').toReal / (p x').toReal) := by
  rw [← sum_toReal_klFun_eq_sum_toReal_mul_log q p hac]
  have hp_iff : ∀ x', (p x').toReal = 0 ↔ p x' = 0 := fun x' ↦ by
    simp [ENNReal.toReal_eq_zero_iff, p.apply_ne_top x']
  simpa only [PMF.toProbDist_apply, hp_iff] using finPhiDivergence_real_sum_nonneg
    InformationTheory.convexOn_klFun InformationTheory.klFun_one q.isProbDist_toProbDist
    p.isProbDist_toProbDist fun x' hx' ↦ by simp [hac x' ((hp_iff x').mp hx')]

/-- Finite-state characterization of `PaperLib.ProbabilityTheory.klKernelAmbiguitySet`:
$\tilde{P} \in \mathcal{P}_{\mathrm{KL}}(P, K)$ iff
$P(x' \mid x, a) = 0 \implies \tilde{P}(x' \mid x, a) = 0$ and
$\sum_{x'} \tilde{P}(x' \mid x, a) \log(\tilde{P}(x' \mid x, a) / P(x' \mid x, a)) \le K(x, a)$. -/
theorem mem_klKernelAmbiguitySet_iff_fintype {S A : Type*} [Fintype S]
    {P : S → A → PMF S} {K : S → A → ℝ} {Ptilde : S → A → PMF S} :
    Ptilde ∈ klKernelAmbiguitySet P K ↔
      ∀ x a, (∀ x', P x a x' = 0 → Ptilde x a x' = 0) ∧
        ∑ x' : S, (Ptilde x a x').toReal *
          Real.log ((Ptilde x a x').toReal / (P x a x').toReal) ≤ K x a := by
  rw [mem_klKernelAmbiguitySet_iff]; dsimp only
  let _mS : MeasurableSpace S := ⊤; have _hms : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  refine forall₂_congr fun x a ↦ ⟨?_, ?_⟩
  · rintro ⟨hK, hle⟩
    have hac := (pmf_toMeasure_ac_iff_aux (Ptilde x a) (P x a)).mp
      ((InformationTheory.klDiv_ne_top_iff).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).1
    rw [klDiv_pmf_eq_ofReal_sum_aux (Ptilde x a) (P x a) hac, ENNReal.ofReal_le_ofReal_iff hK]
      at hle
    exact ⟨hac, hle⟩
  · rintro ⟨hac, hle⟩
    refine ⟨(sum_toReal_mul_log_nonneg (Ptilde x a) (P x a) hac).trans hle, ?_⟩
    rw [klDiv_pmf_eq_ofReal_sum_aux (Ptilde x a) (P x a) hac]; exact ENNReal.ofReal_le_ofReal hle

/-- Exponential likelihood-ratio containment: on finite state spaces, any kernel satisfying
$\tilde{P}(x' \mid x, a) \le e^{K(x, a)} P(x' \mid x, a)$ lies in
`klKernelAmbiguitySet P K`. -/
theorem rnKernelAmbiguitySet_exp_subset_klKernelAmbiguitySet {S A : Type*} [Finite S]
    (P : S → A → PMF S) (K : S → A → ℝ) :
    rnKernelAmbiguitySet P (fun x a ↦ Real.exp (K x a)) ⊆ klKernelAmbiguitySet P K := by
  have hfin : Fintype S := Fintype.ofFinite S
  intro Ptilde hP
  rw [mem_rnKernelAmbiguitySet_iff] at hP; rw [mem_klKernelAmbiguitySet_iff_fintype]
  intro x a
  have hac : ∀ x', P x a x' = 0 → Ptilde x a x' = 0 := fun x' hpx' ↦ by
    have hle := hP x a x'; rw [hpx', ENNReal.toReal_zero, mul_zero] at hle
    exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right
      ((Ptilde x a).apply_ne_top x')
  refine ⟨hac, ?_⟩
  calc ∑ x' : S, (Ptilde x a x').toReal * Real.log ((Ptilde x a x').toReal / (P x a x').toReal)
      ≤ ∑ x' : S, (Ptilde x a x').toReal * K x a := Finset.sum_le_sum fun x' _ ↦ by
        by_cases hqx' : Ptilde x a x' = 0
        · simp [hqx']
        · have hqpos := ENNReal.toReal_pos hqx' ((Ptilde x a).apply_ne_top x')
          have hppos := ENNReal.toReal_pos (fun h0 ↦ hqx' (hac x' h0)) ((P x a).apply_ne_top x')
          refine mul_le_mul_of_nonneg_left ?_ hqpos.le
          simpa [Real.log_exp] using
            Real.log_le_log (div_pos hqpos hppos) ((div_le_iff₀ hppos).mpr (hP x a x'))
    _ = K x a := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

end RectangularAmbiguitySets

example : ¬ (PMF.pure false).support ⊆ (PMF.pure true).support ∧
    phiDivergence (fun t : ℝ ↦ t * Real.log t) (PMF.pure false) (PMF.pure true) = ⊤ := by
  let _mS : MeasurableSpace Bool := ⊤
  have _hms : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  refine ⟨fun h ↦ by simpa using h (by simp : false ∈ (PMF.pure false).support), ?_⟩
  rw [phiDivergence_def, InformationTheory.csiszarFDiv_mul_log]
  exact InformationTheory.klDiv_of_not_ac fun hac ↦ by
    have h0 : @PMF.toMeasure Bool ⊤ (PMF.pure false) {false} = 0 := hac (by simp [PMF.pure_apply])
    simp [PMF.pure_apply] at h0

example : phiDivergence (fun t : ℝ ↦ |t - 1| / 2) (PMF.pure false) (PMF.pure true) = 1 := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) :=
    ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ by
      have h := (abs_add_le (a * (x - 1)) (b * (y - 1))).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      rw [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linarith [hab]] at h
      simp only [smul_eq_mul]; linarith⟩
  have hL : InformationTheory.fDivAsymptoticSlope (fun t : ℝ ↦ |t - 1| / 2) =
      ((1 / 2 : ℝ) : EReal) := by
    rw [InformationTheory.fDivAsymptoticSlope_def, show (fun t : Set.Ioi (1 : ℝ) ↦
        (((|(t : ℝ) - 1| / 2 - |1 - 1| / 2) / ((t : ℝ) - 1) : ℝ) : EReal)) =
          fun _ ↦ ((1 / 2 : ℝ) : EReal) from
      funext fun t ↦ by have h := sub_pos.mpr t.property; simp [abs_of_pos h]; field_simp [h.ne'],
      ciSup_const]
  rw [phiDivergence_eq_ofReal_sum hconv (by simp)
    ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const 2).continuousWithinAt
      hL, Fintype.sum_bool]
  simp [PMF.pure_apply]; norm_num

example :
    let u : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
      (by rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)])
    (fun _ _ : Bool ↦ PMF.pure true) ∈ phiAmbiguitySet (fun _ _ : Bool ↦ u)
      (fun t ↦ (t - 1) ^ 2) (fun _ _ : Bool ↦ 1) ∧
    (fun _ _ : Bool ↦ PMF.pure true) ∉ phiAmbiguitySet (fun _ _ : Bool ↦ u)
      (fun t ↦ (t - 1) ^ 2) (fun _ _ : Bool ↦ 1 / 2) := by
  intro u
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) :=
    ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ by
      have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
          a * b * (x - y) ^ 2 := by rw [show b = 1 - a by linarith]; ring
      simp only [smul_eq_mul]; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  have hdiv : phiDivergence (fun t : ℝ ↦ (t - 1) ^ 2) (PMF.pure true) u = 1 := by
    rw [phiDivergence_eq_ofReal_sum_of_ac hconv (by simp)
      ((continuous_id.sub continuous_const).pow 2).continuousWithinAt
      (fun _ h ↦ by simp [u] at h), Fintype.sum_bool]
    simp [u, PMF.pure_apply]; norm_num
  exact ⟨mem_phiAmbiguitySet_iff.mpr fun _ _ ↦ ⟨zero_le_one, by simp [hdiv]⟩,
    fun h ↦ by have hlt := (mem_phiAmbiguitySet_iff.mp h true true).2; simp [hdiv] at hlt⟩

end PaperLib.ProbabilityTheory

end
end
