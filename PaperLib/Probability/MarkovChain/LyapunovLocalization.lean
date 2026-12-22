module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Adapted Lyapunov Localization Criteria and Lamperti Drift Processes

This module defines the reflected one-step Lamperti update `ProbabilityTheory.lampertiStep`, the
associated discrete-time nonnegative trajectory `ProbabilityTheory.lampertiDriftProcess`, the
augmented natural filtration `ProbabilityTheory.lampertiFiltration` with its Markov i.i.d.
conditional-expectation reduction, and two general supermartingale localization criteria for
strongly adapted processes:

1. **Reflected one-step update and Lamperti drift process**:
   given a drift function $f : \mathbb{R} \to \mathbb{R}$, initial state $x_0 : \Omega \to
   \mathbb{R}$, and innovations $\xi : \mathbb{N} \to \Omega \to \mathbb{R}$, the process evolves
   by $X_0 = x_0$ and $X_{n+1} = \max(X_n + f(X_n) + \xi_n, 0)$.
2. **Adapted Lyapunov recurrence localization**:
   if $V : \mathbb{R} \to \mathbb{R}$ is measurable, nonnegative, continuous, and strictly
   increasing on $[M, \infty)$ with $V(x) \to +\infty$, if $V(X_{n+1}) - V(X_n) \in L^1(\mu)$
   with $\mathbb{E}[V(X_{n+1}) - V(X_n) \mid \mathcal{F}_n] \le 0$ a.e. on $\{M \le X_n\}$, and
   if steps of size at least $c > 0$ occur with conditional probability at least $p_0 > 0$ a.e. on
   $\{M \le X_n\}$, then almost surely $X_n \le M$ infinitely often.
3. **Adapted Lyapunov transience localization**:
   if $W : \mathbb{R} \to \mathbb{R}$ is measurable, strictly positive, bounded above, and
   antitone with $W(x) \to 0$ as $x \to +\infty$, if
   $\mathbb{E}[W(X_{n+1}) - W(X_n) \mid \mathcal{F}_n] \le 0$ a.e. on $\{M \le X_n\}$, and if
   $X$ is almost surely unbounded above, then $X_n \to +\infty$ almost surely.
4. **Augmented filtration, Markov conditioning, and anti-concentration**:
   for measurable $x_0$ independent of an i.i.d. innovation sequence $\xi$, the augmented natural
   filtration `ProbabilityTheory.lampertiFiltration` renders $X$ strongly adapted and reduces
   conditional expectations of one-step functionals to integrals over $\xi_0$, while centered
   positive-variance innovations yield uniform step anti-concentration.
5. **Non-vacuity witnesses**:
   explicit realizations on the infinite i.i.d. Rademacher product space showing joint
   non-vacuity of both adapted Lyapunov localization criteria.

## Main declarations

* `ProbabilityTheory.lampertiStep`, `ProbabilityTheory.lampertiStep_def`,
  `ProbabilityTheory.lampertiStep_apply`, `ProbabilityTheory.lampertiStep_nonneg`,
  `ProbabilityTheory.le_lampertiStep`, `ProbabilityTheory.lampertiStep_eq_add_of_nonneg`,
  `ProbabilityTheory.lampertiStep_eq_zero`, `ProbabilityTheory.lampertiStep_mono_step`,
  `ProbabilityTheory.measurable_lampertiStep`.
* `ProbabilityTheory.lampertiDriftProcess`, `ProbabilityTheory.lampertiDriftProcess_def`,
  `ProbabilityTheory.lampertiDriftProcess_zero`, `ProbabilityTheory.lampertiDriftProcess_succ`,
  `ProbabilityTheory.lampertiDriftProcess_succ_nonneg`,
  `ProbabilityTheory.lampertiDriftProcess_nonneg`,
  `ProbabilityTheory.measurable_lampertiDriftProcess`,
  `ProbabilityTheory.stronglyMeasurable_lampertiDriftProcess`.
* `ProbabilityTheory.ae_frequently_le_of_lyapunov_drift`,
  `ProbabilityTheory.ae_tendsto_atTop_of_lyapunov_drift`.
* `ProbabilityTheory.lampertiFiltration`,
  `ProbabilityTheory.stronglyAdapted_lampertiDriftProcess`,
  `ProbabilityTheory.condExp_comp_lampertiDriftProcess_ae_eq`,
  `ProbabilityTheory.measure_pos_of_integral_eq_zero_of_sq_pos`,
  `ProbabilityTheory.exists_lampertiStep_anticoncentration`.
* `ProbabilityTheory.exists_lyapunov_recurrent_and_transient_process`.

## References

* Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, Jose Blanchet, *Robust equilibria
  in continuous games: From strategic to dynamic robustness*, arXiv:2512.08138 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open Filter MeasureTheory Set

/-! ### 1. Reflected one-step update and Lamperti drift process -/

section Defs

/-- The **reflected one-step Lamperti update** `max (x + f x + ξ) 0` for a drift function
`f : ℝ → ℝ`, current state `x : ℝ`, and additive innovation `ξ : ℝ`. -/
def lampertiStep (f : ℝ → ℝ) (x ξ : ℝ) : ℝ := max (x + f x + ξ) 0

/-- Definitional expansion of `ProbabilityTheory.lampertiStep`. -/
theorem lampertiStep_def (f : ℝ → ℝ) :
    lampertiStep f = fun x ξ ↦ max (x + f x + ξ) 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.lampertiStep`. -/
@[simp, grind =]
theorem lampertiStep_apply (f : ℝ → ℝ) (x ξ : ℝ) :
    lampertiStep f x ξ = max (x + f x + ξ) 0 := by rfl

/-- Every output of `ProbabilityTheory.lampertiStep` is nonnegative. -/
theorem lampertiStep_nonneg (f : ℝ → ℝ) (x ξ : ℝ) : 0 ≤ lampertiStep f x ξ :=
  le_max_right _ _

/-- The unreflected update `x + f x + ξ` is bounded above by
`ProbabilityTheory.lampertiStep f x ξ`. -/
theorem le_lampertiStep (f : ℝ → ℝ) (x ξ : ℝ) : x + f x + ξ ≤ lampertiStep f x ξ :=
  le_max_left _ _

/-- When `0 ≤ x + f x + ξ`, reflection at `0` in `ProbabilityTheory.lampertiStep` is inactive. -/
theorem lampertiStep_eq_add_of_nonneg {f : ℝ → ℝ} {x ξ : ℝ} (h : 0 ≤ x + f x + ξ) :
    lampertiStep f x ξ = x + f x + ξ := max_eq_left h

/-- When `x + f x + ξ ≤ 0`, `ProbabilityTheory.lampertiStep` reflects to `0`. -/
theorem lampertiStep_eq_zero {f : ℝ → ℝ} {x ξ : ℝ} (h : x + f x + ξ ≤ 0) :
    lampertiStep f x ξ = 0 := max_eq_right h

/-- Monotonicity of `ProbabilityTheory.lampertiStep` in the innovation step `ξ`. -/
theorem lampertiStep_mono_step {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} (h : ξ₁ ≤ ξ₂) :
    lampertiStep f x ξ₁ ≤ lampertiStep f x ξ₂ :=
  max_le_max_right 0 (by linarith)

/-- Joint measurability of `ProbabilityTheory.lampertiStep` for a measurable drift
function `f`. -/
theorem measurable_lampertiStep {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ ↦ lampertiStep f p.1 p.2 :=
  ((measurable_fst.add (hf.comp measurable_fst)).add measurable_snd).max measurable_const

/-- The discrete-time **Lamperti drift process** on `ℝ` with drift `f : ℝ → ℝ`, initial state
`x₀ : Ω → ℝ`, and innovation sequence `ξ : ℕ → Ω → ℝ`, defined recursively by `X 0 = x₀` and
`X (n + 1) ω = lampertiStep f (X n ω) (ξ n ω)`. -/
def lampertiDriftProcess {Ω : Type*} (f : ℝ → ℝ) (x₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => x₀
  | n + 1 => fun ω ↦ lampertiStep f (lampertiDriftProcess f x₀ ξ n ω) (ξ n ω)

/-- Definitional recurrence characterization of `ProbabilityTheory.lampertiDriftProcess`. -/
theorem lampertiDriftProcess_def {Ω : Type*} (f : ℝ → ℝ) (x₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) :
    lampertiDriftProcess f x₀ ξ =
      Nat.rec x₀ (fun n Xn ω ↦ lampertiStep f (Xn ω) (ξ n ω)) := by
  ext n ω
  induction n with
  | zero => rfl
  | succ n ih => simp [lampertiDriftProcess, ih]

/-- Initial value of `ProbabilityTheory.lampertiDriftProcess` at time `0`. -/
@[simp, grind =]
theorem lampertiDriftProcess_zero {Ω : Type*} (f : ℝ → ℝ) (x₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) :
    lampertiDriftProcess f x₀ ξ 0 = x₀ := by rfl

/-- One-step recursion for `ProbabilityTheory.lampertiDriftProcess` at time `n + 1`. -/
@[simp, grind =]
theorem lampertiDriftProcess_succ {Ω : Type*} (f : ℝ → ℝ) (x₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    lampertiDriftProcess f x₀ ξ (n + 1) ω =
      lampertiStep f (lampertiDriftProcess f x₀ ξ n ω) (ξ n ω) := by rfl

/-- From step `n + 1` onward, `ProbabilityTheory.lampertiDriftProcess` is pointwise nonnegative
without any sign assumption on `x₀`. -/
theorem lampertiDriftProcess_succ_nonneg {Ω : Type*} (f : ℝ → ℝ) (x₀ : Ω → ℝ)
    (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ lampertiDriftProcess f x₀ ξ (n + 1) ω :=
  lampertiStep_nonneg f _ _

/-- If the initial state `x₀` is pointwise nonnegative, `ProbabilityTheory.lampertiDriftProcess`
is pointwise nonnegative at every time `n : ℕ`. -/
theorem lampertiDriftProcess_nonneg {Ω : Type*} (f : ℝ → ℝ) {x₀ : Ω → ℝ}
    (hx₀ : ∀ ω, 0 ≤ x₀ ω) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ lampertiDriftProcess f x₀ ξ n ω := by
  cases n with
  | zero => exact hx₀ ω
  | succ n => exact lampertiDriftProcess_succ_nonneg f x₀ ξ n ω

/-- Measurability of every slice `lampertiDriftProcess f x₀ ξ n` for measurable `f`, `x₀`, and
`ξ`. -/
theorem measurable_lampertiDriftProcess {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : Measurable f) {x₀ : Ω → ℝ} (hx₀ : Measurable x₀) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (n : ℕ) :
    Measurable (lampertiDriftProcess f x₀ ξ n) := by
  induction n with
  | zero => exact hx₀
  | succ n ih => exact (measurable_lampertiStep hf).comp (ih.prodMk (hξ n))

/-- Strong measurability of every slice `lampertiDriftProcess f x₀ ξ n` for measurable `f`,
`x₀`, and `ξ`. -/
theorem stronglyMeasurable_lampertiDriftProcess {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : Measurable f) {x₀ : Ω → ℝ} (hx₀ : Measurable x₀) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (n : ℕ) :
    StronglyMeasurable (lampertiDriftProcess f x₀ ξ n) :=
  (measurable_lampertiDriftProcess hf hx₀ hξ n).stronglyMeasurable

end Defs

/-! ### 2. General adapted Lyapunov supermartingale localization criteria -/

section AdaptedLyapunov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private def shiftFiltration (ℱ : Filtration ℕ mΩ) (k : ℕ) : Filtration ℕ mΩ where
  seq j := ℱ (k + j)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij k)
  le' j := ℱ.le (k + j)

@[simp]
private lemma shiftFiltration_apply (ℱ : Filtration ℕ mΩ) (k j : ℕ) :
    shiftFiltration ℱ k j = ℱ (k + j) := rfl

private def survivalEvent (X : ℕ → Ω → ℝ) (A₀ : Set Ω) (M : ℝ) (k : ℕ) : ℕ → Set Ω
  | 0 => A₀
  | j + 1 => survivalEvent X A₀ M k j ∩ {ω | M ≤ X (k + j + 1) ω}

private lemma measurableSet_survivalEvent {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) {A₀ : Set Ω} {k : ℕ} (hA₀ : MeasurableSet[ℱ k] A₀)
    (M : ℝ) :
    ∀ j, MeasurableSet[shiftFiltration ℱ k j] (survivalEvent X A₀ M k j)
  | 0 => hA₀
  | j + 1 =>
    (ℱ.mono (by omega) _ (measurableSet_survivalEvent hX hA₀ M j)).inter
      ((hX (k + j + 1)).measurable measurableSet_Ici)

private def localizedStoppedLyapunov (V : ℝ → ℝ) (X : ℕ → Ω → ℝ) (A₀ : Set Ω) (M : ℝ)
    (k : ℕ) : ℕ → Ω → ℝ
  | 0 => A₀.indicator fun ω ↦ V (X k ω)
  | j + 1 => fun ω ↦
      localizedStoppedLyapunov V X A₀ M k j ω +
        (survivalEvent X A₀ M k j).indicator
          (fun ω' ↦ V (X (k + j + 1) ω') - V (X (k + j) ω')) ω

private lemma localizedStoppedLyapunov_eq_and_nonneg {V : ℝ → ℝ} (hV_nn : ∀ x, 0 ≤ V x)
    {X : ℕ → Ω → ℝ} {A₀ : Set Ω} {M : ℝ} {k : ℕ} (j : ℕ) (ω : Ω) :
    (ω ∈ survivalEvent X A₀ M k j →
        localizedStoppedLyapunov V X A₀ M k j ω = V (X (k + j) ω)) ∧
      0 ≤ localizedStoppedLyapunov V X A₀ M k j ω := by
  induction j with
  | zero =>
    refine ⟨fun hω ↦ ?_, Set.indicator_nonneg (fun _ _ ↦ hV_nn _) ω⟩
    change ω ∈ A₀ at hω
    change A₀.indicator (fun ω' ↦ V (X k ω')) ω = V (X (k + 0) ω)
    rw [Set.indicator_of_mem hω, add_zero]
  | succ j ih =>
    by_cases hmem : ω ∈ survivalEvent X A₀ M k j
    · have hval : localizedStoppedLyapunov V X A₀ M k (j + 1) ω = V (X (k + j + 1) ω) := by
        simp [localizedStoppedLyapunov, Set.indicator_of_mem hmem, ih.1 hmem]
      exact ⟨fun _ ↦ hval, hval ▸ hV_nn _⟩
    · have hval : localizedStoppedLyapunov V X A₀ M k (j + 1) ω =
          localizedStoppedLyapunov V X A₀ M k j ω := by
        simp [localizedStoppedLyapunov, Set.indicator_of_notMem hmem]
      exact ⟨fun h ↦ (hmem h.1).elim, hval ▸ ih.2⟩

private lemma supermartingale_localizedStoppedLyapunov [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    {V : ℝ → ℝ} (hV_meas : Measurable V) (hV_nn : ∀ x, 0 ≤ V x)
    {A₀ : Set Ω} {k : ℕ} (hA₀ : MeasurableSet[ℱ k] A₀)
    {M B₀ : ℝ} (hA₀_M : ∀ ω ∈ A₀, M ≤ X k ω) (hA₀_bdd : ∀ ω ∈ A₀, V (X k ω) ≤ B₀)
    (hV_diff_int : ∀ n, Integrable (fun ω ↦ V (X (n + 1) ω) - V (X n ω)) μ)
    (hV_drift : ∀ n, ∀ᵐ ω ∂μ,
      M ≤ X n ω → μ[fun ω' ↦ V (X (n + 1) ω') - V (X n ω') | ℱ n] ω ≤ 0) :
    Supermartingale (localizedStoppedLyapunov V X A₀ M k) (shiftFiltration ℱ k) μ := by
  set 𝒢 := shiftFiltration ℱ k
  set S := survivalEvent X A₀ M k
  set Z := localizedStoppedLyapunov V X A₀ M k
  have hS_meas : ∀ j, MeasurableSet[𝒢 j] (S j) := measurableSet_survivalEvent hX hA₀ M
  have hV_sm : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ V (X n ω)) := fun n ↦
    (hV_meas.comp (hX n).measurable).stronglyMeasurable
  have hZ_adp : StronglyAdapted 𝒢 Z := fun j ↦ by
    induction j with
    | zero => exact (hV_sm k).indicator hA₀
    | succ j ih =>
      exact (ih.mono (𝒢.mono j.le_succ)).add
        (((hV_sm (k + j + 1)).sub ((hV_sm (k + j)).mono (ℱ.mono (by omega)))).indicator
          (𝒢.mono j.le_succ _ (hS_meas j)))
  have hZ_int : ∀ j, Integrable (Z j) μ := fun j ↦ by
    induction j with
    | zero =>
      refine Integrable.mono' (integrable_const (max B₀ 0))
        (((hV_sm k).indicator hA₀).mono (ℱ.le k)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (localizedStoppedLyapunov_eq_and_nonneg hV_nn 0 ω).2]
      by_cases hω : ω ∈ A₀
      · simp only [localizedStoppedLyapunov, Set.indicator_of_mem hω]
        exact (hA₀_bdd ω hω).trans (le_max_left _ _)
      · simp [localizedStoppedLyapunov, Set.indicator_of_notMem hω]
    | succ j ih => exact ih.add ((hV_diff_int (k + j)).indicator (𝒢.le j _ (hS_meas j)))
  refine supermartingale_nat hZ_adp hZ_int fun j ↦ ?_
  set D : Ω → ℝ := fun ω ↦ V (X (k + j + 1) ω) - V (X (k + j) ω)
  have hS_M : ∀ ω ∈ S j, M ≤ X (k + j) ω := by
    cases j with
    | zero => simpa [S, survivalEvent] using hA₀_M
    | succ i => intro ω hω; exact hω.2
  have hcond_add :
      μ[Z (j + 1) | 𝒢 j] =ᵐ[μ] μ[Z j | 𝒢 j] + μ[(S j).indicator D | 𝒢 j] :=
    condExp_add (hZ_int j) ((hV_diff_int (k + j)).indicator (𝒢.le j _ (hS_meas j))) (𝒢 j)
  have hcond_Zj : μ[Z j | 𝒢 j] = Z j :=
    condExp_of_stronglyMeasurable (𝒢.le j) (hZ_adp j) (hZ_int j)
  have hcond_ind := condExp_indicator (hV_diff_int (k + j)) (hS_meas j)
  filter_upwards [hcond_add, hcond_ind, hV_drift (k + j)] with ω hadd hind hdrift
  rw [hadd, Pi.add_apply, hcond_Zj, hind]
  by_cases hω : ω ∈ S j
  · simp only [Set.indicator_of_mem hω]
    have hd : μ[D | 𝒢 j] ω ≤ 0 := by simpa [𝒢, D] using hdrift (hS_M ω hω)
    linarith
  · simp [Set.indicator_of_notMem hω]

private lemma exists_tendsto_of_tendsto_comp_strictMonoOn {V : ℝ → ℝ} {M z : ℝ}
    (hV_cont : ContinuousOn V (Ici M)) (hV_strict : StrictMonoOn V (Ici M))
    (hV_top : Tendsto V atTop atTop) {u : ℕ → ℝ} (hu : ∀ n, M ≤ u n)
    (hz : Tendsto (fun n ↦ V (u n)) atTop (𝓝 z)) :
    ∃ x ≥ M, Tendsto u atTop (𝓝 x) := by
  have hVM : V M ≤ z := ge_of_tendsto' hz fun n ↦ hV_strict.monotoneOn le_rfl (hu n) (hu n)
  obtain ⟨K₀, hK₀⟩ := (tendsto_atTop.mp hV_top z).exists_forall_of_atTop
  obtain ⟨x, hx_mem, hVx⟩ := intermediate_value_Icc (le_max_left M K₀)
    (hV_cont.mono Icc_subset_Ici_self) ⟨hVM, hK₀ (max M K₀) (le_max_right _ _)⟩
  refine ⟨x, hx_mem.1, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · by_cases haM : a < M
    · exact Eventually.of_forall fun n ↦ haM.trans_le (hu n)
    · push Not at haM
      filter_upwards [hz.eventually (Ioi_mem_nhds (hVx ▸ hV_strict haM hx_mem.1 ha))]
        with n hn
      by_contra hna
      push Not at hna
      exact (Set.mem_Ioi.mp hn).not_ge (hV_strict.monotoneOn (hu n) haM hna)
  · have hxM : M ≤ b := hx_mem.1.trans hb.le
    filter_upwards [hz.eventually (Iio_mem_nhds (hVx ▸ hV_strict hx_mem.1 hxM hb))]
      with n hn
    by_contra hbn
    push Not at hbn
    exact (Set.mem_Iio.mp hn).not_ge (hV_strict.monotoneOn hxM (hu n) hbn)

/-- **General adapted Lyapunov recurrence criterion**: let `X` be a real-valued process strongly
adapted to a filtration `ℱ` on a probability space `(Ω, μ)`. Suppose `V : ℝ → ℝ` is measurable,
nonnegative, continuous and strictly increasing on `[M, ∞)` with `V(x) → +∞` as `x → +∞`, has
integrable one-step increments `V(X_{n+1}) - V(X_n)`, and satisfies
`μ[V(X_{n+1}) - V(X_n) | ℱ n] ≤ 0` a.e. on `{M ≤ X_n}`. If in addition there exist `c > 0`
and `p₀ > 0` such that the conditional probability of a step of size at least `c` is at least
`p₀` a.e. on `{M ≤ X_n}`, then almost surely `X_n ≤ M` infinitely often. -/
theorem ae_frequently_le_of_lyapunov_drift [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    {V : ℝ → ℝ} (hV_meas : Measurable V) (hV_nn : ∀ x, 0 ≤ V x)
    {M : ℝ} (hV_cont : ContinuousOn V (Ici M)) (hV_strict : StrictMonoOn V (Ici M))
    (hV_top : Tendsto V atTop atTop)
    (hV_diff_int : ∀ n, Integrable (fun ω ↦ V (X (n + 1) ω) - V (X n ω)) μ)
    (hV_drift : ∀ n, ∀ᵐ ω ∂μ,
      M ≤ X n ω → μ[fun ω' ↦ V (X (n + 1) ω') - V (X n ω') | ℱ n] ω ≤ 0)
    {c p₀ : ℝ} (hc : 0 < c) (hp₀ : 0 < p₀)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, M ≤ X n ω →
      p₀ ≤ μ[{ω' | M ≤ X n ω' ∧ c ≤ |X (n + 1) ω' - X n ω'|}.indicator (1 : Ω → ℝ) | ℱ n] ω) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, X n ω ≤ M := by
  set s : ℕ → Set Ω := fun n ↦
    match n with
    | 0 => ∅
    | k + 1 => {ω | M ≤ X k ω ∧ c ≤ |X (k + 1) ω - X k ω|}
  have hs_meas : ∀ n, MeasurableSet[ℱ n] (s n) := fun n ↦ by
    cases n with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ k =>
      have hXk : Measurable[ℱ (k + 1)] (X k) :=
        (hX k).measurable.mono (ℱ.mono k.le_succ) le_rfl
      exact (hXk measurableSet_Ici).inter
        ((Continuous.measurable continuous_abs).comp ((hX (k + 1)).measurable.sub hXk)
          measurableSet_Ici)
  have hcond_nn : ∀ k, 0 ≤ᵐ[μ] μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] := fun k ↦
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hZ_conv : ∀ (k L : ℕ), ∀ᵐ ω ∂μ, ∃ z ≥ 0,
      Tendsto (fun j ↦
        localizedStoppedLyapunov V X {ω' | M ≤ X k ω' ∧ V (X k ω') ≤ (L : ℝ)} M k j ω)
        atTop (𝓝 z) := fun k L ↦ by
    have hA₀ : MeasurableSet[ℱ k] {ω' | M ≤ X k ω' ∧ V (X k ω') ≤ (L : ℝ)} :=
      ((hX k).measurable measurableSet_Ici).inter
        ((hV_meas.comp (hX k).measurable) measurableSet_Iic)
    exact (supermartingale_localizedStoppedLyapunov hX hV_meas hV_nn hA₀
      (fun _ h ↦ h.1) (fun _ h ↦ h.2) hV_diff_int hV_drift).exists_nonneg_ae_tendsto fun j ↦
      Eventually.of_forall fun ω ↦ (localizedStoppedLyapunov_eq_and_nonneg hV_nn j ω).2
  filter_upwards [ae_mem_limsup_atTop_iff μ hs_meas, ae_all_iff.mpr hcond_nn,
    ae_all_iff.mpr hjump, ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hZ_conv k)]
    with ω hω_bc hω_nn hω_jump hω_Z
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := eventually_atTop.mp hnot
  have hkM : ∀ n ≥ k, M ≤ X n ω := fun n hn ↦ (hk n hn).le
  obtain ⟨L, hL⟩ := exists_nat_ge (V (X k ω))
  obtain ⟨z, _, hz⟩ := hω_Z k L
  set A₀ : Set Ω := {ω' | M ≤ X k ω' ∧ V (X k ω') ≤ (L : ℝ)}
  have halive : ∀ j, ω ∈ survivalEvent X A₀ M k j := fun j ↦ by
    induction j with
    | zero => exact ⟨hkM k le_rfl, hL⟩
    | succ j ih => exact ⟨ih, hkM (k + j + 1) (by omega)⟩
  have hZ_eq : ∀ j, localizedStoppedLyapunov V X A₀ M k j ω = V (X (k + j) ω) := fun j ↦
    (localizedStoppedLyapunov_eq_and_nonneg hV_nn j ω).1 (halive j)
  obtain ⟨x, _, hx_shift⟩ := exists_tendsto_of_tendsto_comp_strictMonoOn hV_cont hV_strict hV_top
    (fun j ↦ hkM (k + j) (by omega)) (by simpa only [hZ_eq] using hz)
  have hx : Tendsto (fun n ↦ X n ω) atTop (𝓝 x) := by
    rw [← tendsto_add_atTop_iff_nat k]
    simpa only [Nat.add_comm k] using hx_shift
  have hsum_top : Tendsto (fun n ↦
      ∑ i ∈ Finset.range n, μ[(s (i + 1)).indicator (1 : Ω → ℝ) | ℱ i] ω) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (max B 0 / p₀)
    refine eventually_atTop.mpr ⟨k + m, fun n hn ↦ ?_⟩
    have hle1 : ∑ i ∈ Finset.Ico k (k + m), p₀ ≤
        ∑ i ∈ Finset.Ico k (k + m), μ[(s (i + 1)).indicator (1 : Ω → ℝ) | ℱ i] ω :=
      Finset.sum_le_sum fun i hi ↦ hω_jump i (hkM i (Finset.mem_Ico.mp hi).1)
    have hle2 : ∑ i ∈ Finset.Ico k (k + m), μ[(s (i + 1)).indicator (1 : Ω → ℝ) | ℱ i] ω ≤
        ∑ i ∈ Finset.range n, μ[(s (i + 1)).indicator (1 : Ω → ℝ) | ℱ i] ω :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hn))
        fun i _ _ ↦ hω_nn i
    have hm_pos : max B 0 < (m : ℝ) * p₀ := (div_lt_iff₀ hp₀).mp hm
    have hcard : ∑ _i ∈ Finset.Ico k (k + m), p₀ = (m : ℝ) * p₀ := by simp
    linarith [le_max_left B 0]
  have hfreq_s : ∃ᶠ n in atTop, ω ∈ s n :=
    Filter.mem_limsup_iff_frequently_mem.mp (hω_bc.mpr hsum_top)
  have hdiff_zero : Tendsto (fun n ↦ |X (n + 1) ω - X n ω|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, abs_zero] using
      ((hx.comp (tendsto_add_atTop_nat 1)).sub hx).abs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff_zero.eventually (Iio_mem_nhds hc))
  refine hfreq_s (eventually_atTop.mpr ⟨N + 1, fun n hn hmem ↦ ?_⟩)
  cases n with
  | zero => omega
  | succ j => exact (hN j (by omega)).not_ge hmem.2

private lemma survivalEvent_forall_ge {X : ℕ → Ω → ℝ} {A₀ : Set Ω} {R : ℝ} {m : ℕ}
    (hA₀ : ∀ ω ∈ A₀, R ≤ X m ω) {j : ℕ} {ω : Ω} (hω : ω ∈ survivalEvent X A₀ R m j) :
    ∀ i ≤ j, R ≤ X (m + i) ω := by
  induction j with
  | zero => intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simpa using hA₀ ω hω
  | succ j ih =>
    intro i hi
    rcases Nat.of_le_succ hi with hij | rfl
    · exact ih hω.1 i hij
    · exact hω.2

private lemma le_localizedStoppedLyapunov_of_exists_lt {W : ℝ → ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) (hW_anti : Antitone W)
    {X : ℕ → Ω → ℝ} {A₀ : Set Ω} {R : ℝ} {m : ℕ}
    (hA₀ : ∀ ω ∈ A₀, R ≤ X m ω) {ω : Ω} (hω₀ : ω ∈ A₀) :
    ∀ j, (∃ i ≤ j, X (m + i) ω < R) → W R ≤ localizedStoppedLyapunov W X A₀ R m j ω
  | 0, ⟨i, hi, hlt⟩ => by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact (hlt.not_ge (by simpa using hA₀ ω hω₀)).elim
  | j + 1, hex => by
    by_cases hmem : ω ∈ survivalEvent X A₀ R m j
    · obtain ⟨i, hi, hlt⟩ := hex
      rcases Nat.of_le_succ hi with hij | rfl
      · exact (hlt.not_ge (survivalEvent_forall_ge hA₀ hmem i hij)).elim
      · have hval : localizedStoppedLyapunov W X A₀ R m (j + 1) ω = W (X (m + j + 1) ω) := by
          simp [localizedStoppedLyapunov, Set.indicator_of_mem hmem,
            (localizedStoppedLyapunov_eq_and_nonneg hW_nn j ω).1 hmem]
        exact hval ▸ hW_anti hlt.le
    · have hprev : ∃ i ≤ j, X (m + i) ω < R := by
        by_contra hnone
        push Not at hnone
        apply hmem
        clear hex hmem
        induction j with
        | zero => exact hω₀
        | succ k ih => exact ⟨ih fun i hi ↦ hnone i (hi.trans k.le_succ), hnone (k + 1) le_rfl⟩
      have hval : localizedStoppedLyapunov W X A₀ R m (j + 1) ω =
          localizedStoppedLyapunov W X A₀ R m j ω := by
        simp [localizedStoppedLyapunov, Set.indicator_of_notMem hmem]
      exact hval ▸ le_localizedStoppedLyapunov_of_exists_lt hW_nn hW_anti hA₀ hω₀ j hprev

/-- **General adapted Lyapunov transience criterion**: let `X` be a real-valued process strongly
adapted to a filtration `ℱ` on a probability space `(Ω, μ)`. Suppose `W : ℝ → ℝ` is measurable,
strictly positive, bounded above, antitone, and satisfies `W(x) → 0` as `x → +∞`, and for some
threshold `M : ℝ`, `μ[W(X_{n+1}) - W(X_n) | ℱ n] ≤ 0` a.e. on `{M ≤ X_n}`. If `X` is almost
surely unbounded above (`∀ R, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, R ≤ X n ω`), then `X_n → +∞` almost
surely. -/
theorem ae_tendsto_atTop_of_lyapunov_drift [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    {W : ℝ → ℝ} (hW_meas : Measurable W) (hW_pos : ∀ x, 0 < W x)
    (hW_bdd : ∃ B_W, ∀ x, W x ≤ B_W) (hW_anti : Antitone W)
    (hW_zero : Tendsto W atTop (𝓝 0))
    {M : ℝ} (hW_drift : ∀ n, ∀ᵐ ω ∂μ,
      M ≤ X n ω → μ[fun ω' ↦ W (X (n + 1) ω') - W (X n ω') | ℱ n] ω ≤ 0)
    (hunbdd : ∀ R : ℝ, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, R ≤ X n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop atTop := by
  obtain ⟨B_W, hBW⟩ := hW_bdd
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ (hW_pos x).le
  have hW_int : ∀ n, Integrable (fun ω ↦ W (X n ω)) μ := fun n ↦
    Integrable.mono' (integrable_const (max B_W 0))
      (((hW_meas.comp (hX n).measurable).stronglyMeasurable).mono (ℱ.le n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hW_nn _)]; exact (hBW _).trans (le_max_left _ _))
  have hW_diff_int : ∀ n, Integrable (fun ω ↦ W (X (n + 1) ω) - W (X n ω)) μ := fun n ↦
    (hW_int (n + 1)).sub (hW_int n)
  have h_ev_ge : ∀ R ≥ M, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, R ≤ X n ω := by
    intro R hMR
    rw [ae_iff]
    set E_R : Set Ω := {ω | ¬ ∀ᶠ n in atTop, R ≤ X n ω}
    have hle_ratio : ∀ K > R, μ E_R ≤ ENNReal.ofReal (W K / W R) := by
      intro K hRK
      set A : ℕ → Set Ω :=
        fun m ↦ (⋂ i ∈ Finset.range m, {ω | X i ω < K}) ∩ {ω | K ≤ X m ω}
      have hA_meas_F : ∀ m, MeasurableSet[ℱ m] (A m) := fun m ↦
        (MeasurableSet.biInter (Finset.range m).countable_toSet fun i hi ↦
          ((hX i).measurable.mono (ℱ.mono (Finset.mem_range.mp hi).le) le_rfl)
            measurableSet_Iio).inter ((hX m).measurable measurableSet_Ici)
      have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦ ℱ.le m _ (hA_meas_F m)
      have hA_disj : Pairwise (Function.onFun Disjoint A) := by
        intro m₁ m₂ hne
        wlog hlt : m₁ < m₂ generalizing m₁ m₂
        · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
        refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
        have hlt_K : X m₁ ω < K := Set.mem_iInter₂.mp h₂.1 m₁ (Finset.mem_range.mpr hlt)
        exact hlt_K.not_ge h₁.2
      set B_inf : ℕ → Set Ω := fun m ↦ A m ∩ ⋃ j : ℕ, {ω | X (m + j) ω < R}
      have hB_bound : ∀ m, μ (B_inf m) ≤ ENNReal.ofReal (W K / W R) * μ (A m) := by
        intro m
        set B : ℕ → Set Ω := fun N ↦ A m ∩ ⋃ j ∈ Finset.range (N + 1), {ω | X (m + j) ω < R}
        have hB_mono : Monotone B := fun _ _ hN ω hω ↦
          ⟨hω.1, by
            obtain ⟨j, hj, hjR⟩ := Set.mem_iUnion₂.mp hω.2
            exact Set.mem_iUnion₂.mpr
              ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (by omega)), hjR⟩⟩
        have hB_iUnion : (⋃ N : ℕ, B N) = B_inf m := by
          ext ω
          simp only [B, B_inf, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
          exact ⟨fun ⟨_, hA, j, _, hjR⟩ ↦ ⟨hA, j, hjR⟩,
            fun ⟨hA, j, hjR⟩ ↦ ⟨j, hA, j, Nat.lt_succ_self j, hjR⟩⟩
        rw [← hB_iUnion, hB_mono.measure_iUnion]
        refine iSup_le fun N ↦ ?_
        have hB_meas : MeasurableSet (B N) :=
          (hA_meas m).inter <| MeasurableSet.biUnion (Finset.range (N + 1)).countable_toSet
            fun j _ ↦ ((hX (m + j)).measurable.mono (ℱ.le _) le_rfl) measurableSet_Iio
        have hsmg := supermartingale_localizedStoppedLyapunov hX hW_meas hW_nn (hA_meas_F m)
          (M := R) (B₀ := W K) (fun _ h ↦ hRK.le.trans h.2) (fun _ h ↦ hW_anti h.2)
          hW_diff_int (fun n ↦ (hW_drift n).mono fun _ hω hRω ↦ hω (hMR.trans hRω))
        set Z := localizedStoppedLyapunov W X (A m) R m
        have hZN_le_Z0 : ∫ ω, Z N ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
          simpa only [Measure.restrict_univ] using
            hsmg.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
        have hZ0_le : ∫ ω, Z 0 ω ∂μ ≤ W K * μ.real (A m) := by
          calc ∫ ω, Z 0 ω ∂μ
              ≤ ∫ ω, (A m).indicator (fun _ ↦ W K) ω ∂μ :=
                integral_mono (hsmg.integrable 0)
                  ((integrable_const (W K)).indicator (hA_meas m)) fun ω ↦ by
                    by_cases hω : ω ∈ A m
                    · simp [Z, localizedStoppedLyapunov, Set.indicator_of_mem hω, hW_anti hω.2]
                    · simp [Z, localizedStoppedLyapunov, Set.indicator_of_notMem hω]
            _ = W K * μ.real (A m) := by
                rw [integral_indicator_const _ (hA_meas m), smul_eq_mul, mul_comm]
        have hBN_le_ZN : W R * μ.real (B N) ≤ ∫ ω, Z N ω ∂μ := by
          calc W R * μ.real (B N)
              = ∫ ω, (B N).indicator (fun _ ↦ W R) ω ∂μ := by
                rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
            _ ≤ ∫ ω, Z N ω ∂μ :=
                integral_mono ((integrable_const (W R)).indicator hB_meas) (hsmg.integrable N)
                  fun ω ↦ by
                    by_cases hω : ω ∈ B N
                    · simp only [Set.indicator_of_mem hω]
                      obtain ⟨j, hj, hjR⟩ := Set.mem_iUnion₂.mp hω.2
                      exact le_localizedStoppedLyapunov_of_exists_lt (A₀ := A m) hW_nn hW_anti
                        (fun _ h ↦ hRK.le.trans h.2) hω.1 N
                        ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hjR⟩
                    · rw [Set.indicator_of_notMem hω]
                      exact (localizedStoppedLyapunov_eq_and_nonneg hW_nn N ω).2
        have hreal : μ.real (B N) ≤ (W K / W R) * μ.real (A m) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (hW_pos R)]
          linarith
        rw [← MeasureTheory.ofReal_measureReal (s := B N),
          ← MeasureTheory.ofReal_measureReal (s := A m),
          ← ENNReal.ofReal_mul (div_nonneg (hW_nn K) (hW_nn R))]
        exact ENNReal.ofReal_le_ofReal hreal
      have hsub : E_R ⊆ (⋃ m : ℕ, B_inf m) ∪ {ω | ¬ ∃ᶠ n in atTop, K ≤ X n ω} := by
        intro ω hω
        by_cases hfreqK : ∃ᶠ n in atTop, K ≤ X n ω
        · left
          classical
          have hexK : ∃ n, K ≤ X n ω := hfreqK.exists
          set m := Nat.find hexK
          have hωA : ω ∈ A m :=
            ⟨Set.mem_iInter₂.mpr fun i hi ↦
                not_le.mp (Nat.find_min hexK (Finset.mem_range.mp hi)),
              Nat.find_spec hexK⟩
          have hfreqR : ∃ᶠ n in atTop, X n ω < R := by
            simpa only [E_R, Set.mem_ofPred_eq, Filter.not_eventually, not_le] using hω
          obtain ⟨n, hmn, hnR⟩ := Filter.frequently_atTop.mp hfreqR m
          have hmem_sub : X (m + (n - m)) ω < R := by
            simpa only [Nat.add_sub_of_le hmn] using hnR
          exact Set.mem_iUnion.mpr ⟨m, hωA, Set.mem_iUnion.mpr ⟨n - m, hmem_sub⟩⟩
        · exact Or.inr hfreqK
      have hnullK : μ {ω | ¬ ∃ᶠ n in atTop, K ≤ X n ω} = 0 := by rw [← ae_iff]; exact hunbdd K
      calc μ E_R
          ≤ μ ((⋃ m : ℕ, B_inf m) ∪ {ω | ¬ ∃ᶠ n in atTop, K ≤ X n ω}) := measure_mono hsub
        _ ≤ μ (⋃ m : ℕ, B_inf m) + μ {ω | ¬ ∃ᶠ n in atTop, K ≤ X n ω} := measure_union_le _ _
        _ = μ (⋃ m : ℕ, B_inf m) := by rw [hnullK, add_zero]
        _ ≤ ∑' m : ℕ, μ (B_inf m) := measure_iUnion_le _
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (W K / W R) * μ (A m) := tsum_le_tsum hB_bound
        _ = ENNReal.ofReal (W K / W R) * ∑' m : ℕ, μ (A m) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (W K / W R) * μ (⋃ m : ℕ, A m) := by
            rw [measure_iUnion hA_disj hA_meas]
        _ ≤ ENNReal.ofReal (W K / W R) * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal (W K / W R) := mul_one _
    have htend :
        Tendsto (fun j : ℕ ↦ ENNReal.ofReal (W (R + 1 + (j : ℝ)) / W R)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun j : ℕ ↦ W (R + 1 + (j : ℝ)) / W R) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_div] using
          (hW_zero.comp (tendsto_atTop_add_const_left atTop (R + 1)
            tendsto_natCast_atTop_atTop)).div_const (W R)
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdiv
    exact le_antisymm
      (ge_of_tendsto' htend fun j ↦
        hle_ratio (R + 1 + (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      bot_le
  filter_upwards [ae_all_iff.mpr fun r : ℕ ↦ h_ev_ge (max M (r : ℝ)) (le_max_left _ _)]
    with ω hω
  refine tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨r, hr⟩ := exists_nat_ge B
  filter_upwards [hω r] with n hn using hr.trans ((le_max_right M (r : ℝ)).trans hn)

end AdaptedLyapunov

/-! ### 3. Augmented natural filtration, Markov conditioning, and anti-concentration -/

section MarkovBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private def augSeq (x₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => x₀
  | n + 1 => ξ n

private lemma stronglyMeasurable_augSeq {x₀ : Ω → ℝ} (hx₀ : Measurable x₀) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) : ∀ n, StronglyMeasurable (augSeq x₀ ξ n)
  | 0 => hx₀.stronglyMeasurable
  | n + 1 => (hξ n).stronglyMeasurable

private lemma iIndepFun_augSeq {x₀ : Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hx₀_indep : IndepFun x₀ (fun ω n ↦ ξ n ω) μ) (hξ_indep : iIndepFun ξ μ) :
    iIndepFun (augSeq x₀ ξ) μ := by
  have hpos : ∀ (T : Finset ℕ) {sets : ℕ → Set ℝ},
      (∀ i ∈ T, 0 < i) → (∀ i ∈ T, MeasurableSet (sets i)) →
      μ (⋂ i ∈ T, augSeq x₀ ξ i ⁻¹' sets i) = ∏ i ∈ T, μ (augSeq x₀ ξ i ⁻¹' sets i) := by
    intro T sets hT_pos hsets
    set T' : Finset ℕ := T.image (· - 1)
    have hmem : ∀ k, k ∈ T' ↔ k + 1 ∈ T := fun k ↦ by
      simp only [T', Finset.mem_image]
      refine ⟨fun ⟨i, hi, hik⟩ ↦ ?_, fun hk ↦ ⟨k + 1, hk, rfl⟩⟩
      have := hT_pos i hi
      obtain rfl : i = k + 1 := by omega
      exact hi
    have hinter :
        (⋂ i ∈ T, augSeq x₀ ξ i ⁻¹' sets i) = ⋂ k ∈ T', ξ k ⁻¹' sets (k + 1) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, hmem]
      refine ⟨fun h k hk ↦ h (k + 1) hk, fun h i hi ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have := hT_pos i hi; omega⟩
      exact h k hi
    rw [hinter, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hξ_indep T'
      (sets := fun k ↦ sets (k + 1)) (fun k hk ↦ hsets (k + 1) ((hmem k).mp hk))]
    exact Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ (hmem k).mp hk)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun i hi ↦ ⟨i - 1,
        (hmem (i - 1)).mpr (by have := hT_pos i hi; rwa [Nat.sub_add_cancel this]),
        by have := hT_pos i hi; omega⟩)
      (fun _ _ ↦ rfl)
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets hsets ↦ ?_
  by_cases h0 : 0 ∈ S
  · set T := S.erase 0
    have hT_pos : ∀ i ∈ T, 0 < i := fun i hi ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
    have hT_meas : ∀ i ∈ T, MeasurableSet (sets i) :=
      fun i hi ↦ hsets i (Finset.mem_of_mem_erase hi)
    have hsplit : (⋂ i ∈ S, augSeq x₀ ξ i ⁻¹' sets i) =
        x₀ ⁻¹' sets 0 ∩ ⋂ i ∈ T, augSeq x₀ ξ i ⁻¹' sets i := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h ↦ ⟨h 0 h0, fun i hi ↦ h i (Finset.mem_of_mem_erase hi)⟩,
        fun ⟨h0ω, hTω⟩ i hi ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; exact h0ω
      · exact hTω i (Finset.mem_erase.mpr ⟨hi0, hi⟩)
    set cyl : Set (ℕ → ℝ) := ⋂ i ∈ T, (fun g : ℕ → ℝ ↦ g (i - 1)) ⁻¹' sets i
    have hcyl_meas : MeasurableSet cyl :=
      MeasurableSet.biInter T.countable_toSet
        fun i hi ↦ measurable_pi_apply (i - 1) (hT_meas i hi)
    have hcyl_pre : (fun ω n ↦ ξ n ω) ⁻¹' cyl = ⋂ i ∈ T, augSeq x₀ ξ i ⁻¹' sets i := by
      ext ω
      simp only [cyl, Set.mem_preimage, Set.mem_iInter]
      refine forall₂_congr fun i hi ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have := hT_pos i hi; omega⟩
      rfl
    rw [hsplit, ← hcyl_pre,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hx₀_indep _ _ (hsets 0 h0) hcyl_meas,
      hcyl_pre, hpos T hT_pos hT_meas]
    exact Finset.mul_prod_erase S (fun i ↦ μ (augSeq x₀ ξ i ⁻¹' sets i)) h0
  · exact hpos S (fun i hi ↦ Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hi)) hsets

/-- The **augmented natural filtration** generated by the initial state `x₀` at time `0` and
the innovations `ξ 0, ..., ξ (n - 1)` at time `n`. -/
def lampertiFiltration {x₀ : Ω → ℝ} (hx₀ : Measurable x₀) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) : Filtration ℕ mΩ :=
  Filtration.natural (augSeq x₀ ξ) (stronglyMeasurable_augSeq hx₀ hξ)

/-- `ProbabilityTheory.lampertiDriftProcess` is strongly adapted to the augmented natural
filtration `ProbabilityTheory.lampertiFiltration`. -/
theorem stronglyAdapted_lampertiDriftProcess {f : ℝ → ℝ} (hf : Measurable f)
    {x₀ : Ω → ℝ} (hx₀ : Measurable x₀) {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) :
    StronglyAdapted (lampertiFiltration hx₀ hξ) (lampertiDriftProcess f x₀ ξ) := fun n ↦ by
  induction n with
  | zero => exact Filtration.stronglyAdapted_natural (stronglyMeasurable_augSeq hx₀ hξ) 0
  | succ n ih =>
    have hXn : Measurable[lampertiFiltration hx₀ hξ (n + 1)] (lampertiDriftProcess f x₀ ξ n) :=
      ih.measurable.mono ((lampertiFiltration hx₀ hξ).mono n.le_succ) le_rfl
    have hξn : Measurable[lampertiFiltration hx₀ hξ (n + 1)] (ξ n) :=
      (Filtration.stronglyAdapted_natural (stronglyMeasurable_augSeq hx₀ hξ) (n + 1)).measurable
    exact ((measurable_lampertiStep hf).comp (hXn.prodMk hξn)).stronglyMeasurable

/-- Markov one-step conditional-expectation reduction for `ProbabilityTheory.lampertiDriftProcess`
with i.i.d. innovations `ξ` independent of `x₀`. -/
theorem condExp_comp_lampertiDriftProcess_ae_eq [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {x₀ : Ω → ℝ} (hx₀ : Measurable x₀)
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    (hx₀_indep : IndepFun x₀ (fun ω n ↦ ξ n ω) μ) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : Measurable Φ) (n : ℕ)
    (hint : Integrable (fun ω ↦ Φ (lampertiDriftProcess f x₀ ξ n ω, ξ n ω)) μ) :
    μ[fun ω ↦ Φ (lampertiDriftProcess f x₀ ξ n ω, ξ n ω) | lampertiFiltration hx₀ hξ n] =ᵐ[μ]
      fun ω ↦ ∫ ω', Φ (lampertiDriftProcess f x₀ ξ n ω, ξ 0 ω') ∂μ := by
  set ℱ := lampertiFiltration hx₀ hξ
  have hind : Indep (MeasurableSpace.comap (ξ n) inferInstance) (ℱ n) μ :=
    (iIndepFun_augSeq hx₀_indep hξ_indep).indep_comap_natural_of_lt
      (stronglyMeasurable_augSeq hx₀ hξ) (Nat.lt_succ_self n)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le n)
    (stronglyAdapted_lampertiDriftProcess (f := f) hf hx₀ hξ n).measurable
    (hξ n) hind hΦ.stronglyMeasurable hint
  filter_upwards [hce] with ω hω
  rw [hω, (hξ_id n).map_eq]
  exact integral_map (μ := μ) (hξ 0).aemeasurable
    (hΦ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable

/-- Any integrable centered random variable `ξ₀` with strictly positive second moment assigns
strictly positive measure to `{ω | c ≤ ξ₀ ω}` for some `c > 0`. -/
theorem measure_pos_of_integral_eq_zero_of_sq_pos {ξ₀ : Ω → ℝ}
    (hint1 : Integrable ξ₀ μ) (hmean : ∫ ω, ξ₀ ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ₀ ω ^ 2 ∂μ) :
    ∃ c > 0, 0 < μ {ω | c ≤ ξ₀ ω} := by
  have hpos_open : 0 < μ {ω | 0 < ξ₀ ω} := by
    by_contra hzero
    have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ -ξ₀ ω := by
      have hset : {ω | ¬ 0 ≤ -ξ₀ ω} = {ω | 0 < ξ₀ ω} := by ext ω; simp
      rw [ae_iff, hset]
      exact le_antisymm (not_lt.mp hzero) bot_le
    have hae_eq : (-ξ₀) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hint1.neg).mp
        (by rw [integral_neg, hmean, neg_zero])
    have hsq_eq : (fun ω ↦ ξ₀ ω ^ 2) =ᵐ[μ] (0 : Ω → ℝ) :=
      hae_eq.mono fun ω hω ↦ by
        have h0 : ξ₀ ω = 0 := neg_eq_zero.mp hω
        simp [h0]
    have hvar0 : ∫ ω, ξ₀ ω ^ 2 ∂μ = 0 := by rw [integral_congr_ae hsq_eq]; simp
    exact hvar.ne' hvar0
  have hcov : {ω | 0 < ξ₀ ω} = ⋃ k : ℕ, {ω | 1 / ((k : ℝ) + 1) ≤ ξ₀ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (by positivity) hk⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ξ₀ ω)
    refine ⟨k, ?_⟩
    have hk' : 1 / ξ₀ ω < (k : ℝ) + 1 := hk.trans (by linarith)
    rw [div_lt_iff₀ h] at hk'
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, μ {ω | 1 / ((k : ℝ) + 1) ≤ ξ₀ ω} ≠ 0 := by
    by_contra hall
    push Not at hall
    exact (hcov ▸ hpos_open).ne' (measure_iUnion_null hall)
  exact ⟨1 / ((k : ℝ) + 1), by positivity, pos_iff_ne_zero.mpr hk⟩

/-- Uniform one-step anti-concentration for `ProbabilityTheory.lampertiStep`: for any drift
function `f : ℝ → ℝ` and any centered innovation `ξ₀` with `0 < ∫ ξ₀²`, there exist `c > 0`
and `p₀ > 0` such that `p₀ ≤ μ.real {ω | c ≤ |lampertiStep f x (ξ₀ ω) - x|}` for all
`x ≥ c`. -/
theorem exists_lampertiStep_anticoncentration [IsFiniteMeasure μ] {f : ℝ → ℝ}
    {ξ₀ : Ω → ℝ} (hint1 : Integrable ξ₀ μ)
    (hmean : ∫ ω, ξ₀ ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ₀ ω ^ 2 ∂μ) :
    ∃ c > 0, ∃ p₀ > 0, ∀ x ≥ c,
      p₀ ≤ μ.real {ω | c ≤ |lampertiStep f x (ξ₀ ω) - x|} := by
  obtain ⟨c₁, hc₁, hp₁⟩ := measure_pos_of_integral_eq_zero_of_sq_pos hint1 hmean hvar
  have hmean_neg : ∫ ω, (-ξ₀) ω ∂μ = 0 := by
    simpa only [Pi.neg_apply] using (integral_neg ξ₀).trans (by rw [hmean, neg_zero])
  obtain ⟨c₂, hc₂, hp₂⟩ := measure_pos_of_integral_eq_zero_of_sq_pos hint1.neg hmean_neg
    (by simpa only [Pi.neg_apply, neg_sq] using hvar)
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hp₁_real : 0 < μ.real {ω | c ≤ ξ₀ ω} := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨lt_of_lt_of_le hp₁ (measure_mono fun ω hω ↦ (min_le_left c₁ c₂).trans hω),
      measure_lt_top _ _⟩
  have hp₂_real : 0 < μ.real {ω | ξ₀ ω ≤ -c} := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨lt_of_lt_of_le hp₂ (measure_mono fun ω hω ↦ ?_), measure_lt_top _ _⟩
    have hc_le : c ≤ c₂ := min_le_right c₁ c₂
    have hω' : c₂ ≤ -ξ₀ ω := hω
    change ξ₀ ω ≤ -c
    linarith
  refine ⟨c, hc, min (μ.real {ω | c ≤ ξ₀ ω}) (μ.real {ω | ξ₀ ω ≤ -c}),
    lt_min hp₁_real hp₂_real, fun x hx ↦ ?_⟩
  rcases le_or_gt 0 (f x) with hfx | hfx
  · refine (min_le_left _ _).trans (measureReal_mono fun ω hω ↦ ?_)
    have hω' : c ≤ ξ₀ ω := hω
    have hstep : lampertiStep f x (ξ₀ ω) - x = f x + ξ₀ ω := by
      rw [lampertiStep_eq_add_of_nonneg (by linarith [hc.le])]
      ring
    change c ≤ |lampertiStep f x (ξ₀ ω) - x|
    exact (by linarith : c ≤ f x + ξ₀ ω).trans (hstep ▸ le_abs_self _)
  · refine (min_le_right _ _).trans (measureReal_mono fun ω hω ↦ ?_)
    have hω' : ξ₀ ω ≤ -c := hω
    have hle : lampertiStep f x (ξ₀ ω) - x ≤ -c := by
      simp only [lampertiStep_apply]
      rcases le_total 0 (x + f x + ξ₀ ω) with hpos | hneg
      · rw [max_eq_left hpos]; linarith
      · rw [max_eq_right hneg]; linarith
    change c ≤ |lampertiStep f x (ξ₀ ω) - x|
    exact (by linarith : c ≤ -(lampertiStep f x (ξ₀ ω) - x)).trans (neg_le_abs _)

end MarkovBridge

/-! ### 4. Non-vacuity witnesses for general Lyapunov localization -/

section Witnesses

/-- **Non-vacuity witness for adapted Lyapunov localization**: on the infinite i.i.d.
Rademacher product space `(ℕ → ℝ, ⨂ rademacherMeasure)`, the zero-drift reflected walk satisfies
the hypotheses of `ProbabilityTheory.ae_frequently_le_of_lyapunov_drift` with `V(x) = max x 0`,
`M = 1`, `c = 1`, `p₀ = 1/2`, whereas the drift-`2` walk satisfies the hypotheses of
`ProbabilityTheory.ae_tendsto_atTop_of_lyapunov_drift` with `W(x) = (max x 0 + 1)⁻¹` and
`M = 0`. -/
theorem exists_lyapunov_recurrent_and_transient_process :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ MeasurableSpace.pi) (X_rec X_tr : ℕ → (ℕ → ℝ) → ℝ),
      StronglyAdapted ℱ X_rec ∧ StronglyAdapted ℱ X_tr ∧
      (∀ᵐ ω ∂μ, ∃ᶠ n in atTop, X_rec n ω ≤ 1) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X_tr n ω) atTop atTop) := by
  set μ : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  set ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hmeas : ∀ n, Measurable (ξ n) := fun n ↦ measurable_pi_apply n
  have hindep : iIndepFun ξ μ := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hmap : ∀ n, μ.map (ξ n) = TauCeti.Probability.rademacherMeasure := fun n ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n
  have hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ := fun n ↦
    ⟨(hmeas n).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap n, hmap 0]⟩
  have hae_pm : ∀ n, ∀ᵐ ω ∂μ, ξ n ω = 1 ∨ ξ n ω = -1 := fun n ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap n)
  set ℱ := lampertiFiltration (x₀ := fun _ : ℕ → ℝ ↦ (0 : ℝ)) measurable_const hmeas
  set X_rec := lampertiDriftProcess 0 (fun _ : ℕ → ℝ ↦ (0 : ℝ)) ξ
  set X_tr := lampertiDriftProcess (fun _ ↦ (2 : ℝ)) (fun _ : ℕ → ℝ ↦ (0 : ℝ)) ξ
  have hX_rec_adp : StronglyAdapted ℱ X_rec :=
    stronglyAdapted_lampertiDriftProcess measurable_zero measurable_const hmeas
  have hX_tr_adp : StronglyAdapted ℱ X_tr :=
    stronglyAdapted_lampertiDriftProcess measurable_const measurable_const hmeas
  have hx₀_indep : IndepFun (fun _ : ℕ → ℝ ↦ (0 : ℝ)) (fun ω n ↦ ξ n ω) μ :=
    indepFun_const_left 0 (fun ω n ↦ ξ n ω)
  set V : ℝ → ℝ := fun x ↦ max x 0
  have hV_meas : Measurable V := measurable_id.max measurable_const
  have hV_int : ∀ n, Integrable (fun ω ↦ V (X_rec (n + 1) ω) - V (X_rec n ω)) μ := fun n ↦ by
    have hm1 : Measurable (X_rec (n + 1)) :=
      measurable_lampertiDriftProcess measurable_zero measurable_const hmeas (n + 1)
    have hm0 : Measurable (X_rec n) :=
      measurable_lampertiDriftProcess measurable_zero measurable_const hmeas n
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((hV_meas.comp hm1).sub (hV_meas.comp hm0)).aestronglyMeasurable
      ((hae_pm n).mono fun ω hω ↦ ?_)
    have hξ_le : |ξ n ω| ≤ 1 := by rcases hω with h | h <;> simp [h]
    have hnn1 : 0 ≤ X_rec (n + 1) ω := lampertiDriftProcess_succ_nonneg _ _ _ _ _
    have hnn0 : 0 ≤ X_rec n ω := lampertiDriftProcess_nonneg _ (fun _ ↦ le_rfl) _ _ _
    rw [Real.norm_eq_abs]
    dsimp only [V]
    rw [max_eq_left hnn1, max_eq_left hnn0]
    change |lampertiDriftProcess 0 (fun _ ↦ (0 : ℝ)) ξ (n + 1) ω -
        lampertiDriftProcess 0 (fun _ ↦ (0 : ℝ)) ξ n ω| ≤ 1
    rw [lampertiDriftProcess_succ, lampertiStep_apply, Pi.zero_apply, add_zero]
    rcases le_total 0 (lampertiDriftProcess 0 (fun _ ↦ 0) ξ n ω + ξ n ω) with h | h
    · rw [max_eq_left h]; simpa using hξ_le
    · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hnn0]; linarith [(abs_le.mp hξ_le).1]
  have hV_drift : ∀ n, ∀ᵐ ω ∂μ,
      1 ≤ X_rec n ω → μ[fun ω' ↦ V (X_rec (n + 1) ω') - V (X_rec n ω') | ℱ n] ω ≤ 0 := fun n ↦ by
    have hΦ : Measurable fun p : ℝ × ℝ ↦ V (lampertiStep 0 p.1 p.2) - V p.1 :=
      (hV_meas.comp (measurable_lampertiStep measurable_zero)).sub (hV_meas.comp measurable_fst)
    filter_upwards [condExp_comp_lampertiDriftProcess_ae_eq measurable_zero measurable_const hmeas
      hx₀_indep hindep hid hΦ n (hV_int n)] with ω hω h1
    change μ[fun ω' ↦ V (lampertiStep 0 (X_rec n ω') (ξ n ω')) - V (X_rec n ω') | ℱ n] ω ≤ 0
    rw [hω]
    have hsm : StronglyMeasurable fun y ↦ V (lampertiStep 0 (X_rec n ω) y) - V (X_rec n ω) :=
      (hΦ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    have him :
        ∫ ω', V (lampertiStep 0 (X_rec n ω) (ξ 0 ω')) - V (X_rec n ω) ∂μ =
          ∫ y, (V (lampertiStep 0 (X_rec n ω) y) - V (X_rec n ω))
            ∂TauCeti.Probability.rademacherMeasure := by
      rw [← hmap 0]
      exact (integral_map (μ := μ) (hmeas 0).aemeasurable hsm.aestronglyMeasurable).symm
    rw [him, TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, V, lampertiStep_apply, Pi.zero_apply, add_zero]
    have hm1 : max (X_rec n ω + (-1)) 0 = X_rec n ω - 1 := max_eq_left (by linarith)
    have hp1 : max (X_rec n ω + 1) 0 = X_rec n ω + 1 := max_eq_left (by linarith)
    have hx0 : max (X_rec n ω) 0 = X_rec n ω := max_eq_left (by linarith)
    rw [hm1, hp1, hx0, max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  have hjump : ∀ n, ∀ᵐ ω ∂μ, 1 ≤ X_rec n ω →
      (1 / 2 : ℝ) ≤ μ[{ω' | 1 ≤ X_rec n ω' ∧ 1 ≤ |X_rec (n + 1) ω' - X_rec n ω'|}.indicator
        (fun _ ↦ (1 : ℝ)) | ℱ n] ω := fun n ↦ by
    set E : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ |lampertiStep 0 p.1 p.2 - p.1|}
    set Φ : ℝ × ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    have hE_meas : MeasurableSet E := (measurable_fst measurableSet_Ici).inter
      ((continuous_abs.measurable.comp
        ((measurable_lampertiStep measurable_zero).sub measurable_fst)) measurableSet_Ici)
    have hΦ_meas : Measurable Φ := measurable_const.indicator hE_meas
    have hΦ_eq : (fun ω ↦ Φ (X_rec n ω, ξ n ω)) =
        {ω' | 1 ≤ X_rec n ω' ∧ 1 ≤ |X_rec (n + 1) ω' - X_rec n ω'|}.indicator (fun _ ↦ 1) := by
      ext ω; dsimp only [Φ]
      by_cases h : 1 ≤ X_rec n ω ∧ 1 ≤ |X_rec (n + 1) ω - X_rec n ω|
      · have hm : (X_rec n ω, ξ n ω) ∈ E := h
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]
      · have hm : (X_rec n ω, ξ n ω) ∉ E := h
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
    have hX_rec_n : Measurable (X_rec n) :=
      measurable_lampertiDriftProcess measurable_zero measurable_const hmeas n
    have hΦ_int : Integrable (fun ω ↦ Φ (X_rec n ω, ξ n ω)) μ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hΦ_meas.comp (hX_rec_n.prodMk (hmeas n))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by by_cases h : (X_rec n ω, ξ n ω) ∈ E <;> simp [Φ, h])
    filter_upwards [condExp_comp_lampertiDriftProcess_ae_eq measurable_zero measurable_const hmeas
      hx₀_indep hindep hid hΦ_meas n hΦ_int] with ω hω h1
    rw [← hΦ_eq]
    change (1 / 2 : ℝ) ≤ μ[fun ω' ↦ Φ (X_rec n ω', ξ n ω') | ℱ n] ω
    rw [hω]
    have hsub : {ω' | ξ 0 ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ≤
        fun ω' ↦ Φ (X_rec n ω, ξ 0 ω') := fun ω' ↦ by
      by_cases hω' : ξ 0 ω' = 1
      · have hm : (X_rec n ω, ξ 0 ω') ∈ E := by
          refine ⟨h1, ?_⟩
          rw [lampertiStep_apply, Pi.zero_apply, add_zero, hω', max_eq_left (by linarith)]
          norm_num
        dsimp only [Φ]
        rw [Set.indicator_of_mem hω', Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hω']
        dsimp only [Φ]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1_meas : MeasurableSet {ω' | ξ 0 ω' = (1 : ℝ)} := hmeas 0 (MeasurableSet.singleton 1)
    have h1_prob : μ.real {ω' | ξ 0 ω' = (1 : ℝ)} = 1 / 2 := by
      have hpre : {ω' | ξ 0 ω' = (1 : ℝ)} = ξ 0 ⁻¹' {1} := rfl
      rw [Measure.real, hpre, ← Measure.map_apply (hmeas 0) (MeasurableSet.singleton 1), hmap 0,
        TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
    have hΦ_slice : Integrable (fun ω' ↦ Φ (X_rec n ω, ξ 0 ω')) μ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hΦ_meas.comp (measurable_const.prodMk (hmeas 0))).aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ by by_cases h : (X_rec n ω, ξ 0 ω') ∈ E <;> simp [Φ, h])
    calc (1 / 2 : ℝ) = μ.real {ω' | ξ 0 ω' = (1 : ℝ)} * 1 := by rw [h1_prob, mul_one]
      _ = ∫ ω', {ω' | ξ 0 ω' = (1 : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) ω' ∂μ := by
          rw [integral_indicator_const _ h1_meas, smul_eq_mul]
      _ ≤ ∫ ω', Φ (X_rec n ω, ξ 0 ω') ∂μ :=
          integral_mono ((integrable_const (1 : ℝ)).indicator h1_meas) hΦ_slice hsub
  have hrec : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, X_rec n ω ≤ 1 :=
    ae_frequently_le_of_lyapunov_drift hX_rec_adp hV_meas (fun x ↦ le_max_right x 0)
      (continuous_id.max continuous_const).continuousOn
      (fun x hx y hy hxy ↦ by
        dsimp only [V]
        rwa [max_eq_left (zero_le_one.trans hx), max_eq_left (zero_le_one.trans hy)])
      (tendsto_atTop_mono (fun x ↦ le_max_left x 0) tendsto_id)
      hV_int hV_drift zero_lt_one (by norm_num) hjump
  set W : ℝ → ℝ := fun x ↦ (max x 0 + 1)⁻¹
  have hW_meas : Measurable W :=
    ((measurable_id.max measurable_const).add measurable_const).inv
  have hW_pos : ∀ x, 0 < W x := fun x ↦ inv_pos.mpr (by linarith [le_max_right x 0])
  have hW_le1 : ∀ x, W x ≤ 1 := fun x ↦ inv_le_one_of_one_le₀ (by linarith [le_max_right x 0])
  have hW_anti : Antitone W := fun x y hxy ↦
    inv_anti₀ (by linarith [le_max_right x 0]) (by linarith [max_le_max_right 0 hxy])
  have hW_zero : Tendsto W atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_atTop_mono (fun x ↦ le_max_left x 0) tendsto_id))
  have hW_drift : ∀ n, ∀ᵐ ω ∂μ,
      (0 : ℝ) ≤ X_tr n ω → μ[fun ω' ↦ W (X_tr (n + 1) ω') - W (X_tr n ω') | ℱ n] ω ≤ 0 := by
    intro n
    have hae_np : (fun ω' ↦ W (X_tr (n + 1) ω') - W (X_tr n ω')) ≤ᵐ[μ] (0 : (ℕ → ℝ) → ℝ) :=
      (hae_pm n).mono fun ω' hω' ↦ by
        have hstep_ge : X_tr n ω' ≤ X_tr (n + 1) ω' := by
          have h1 : 0 ≤ 2 + ξ n ω' := by rcases hω' with h | h <;> linarith
          dsimp only [X_tr]
          rw [lampertiDriftProcess_succ, lampertiStep_apply]
          exact le_trans (by linarith) (le_max_left _ _)
        exact sub_nonpos.mpr (hW_anti hstep_ge)
    have hmX1 : Measurable (X_tr (n + 1)) :=
      measurable_lampertiDriftProcess measurable_const measurable_const hmeas (n + 1)
    have hmX0 : Measurable (X_tr n) :=
      measurable_lampertiDriftProcess measurable_const measurable_const hmeas n
    have hW_int : Integrable (fun ω' ↦ W (X_tr (n + 1) ω') - W (X_tr n ω')) μ :=
      Integrable.mono' (integrable_const (2 : ℝ))
        ((hW_meas.comp hmX1).sub (hW_meas.comp hmX0)).aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hW_pos (X_tr (n + 1) ω'), hW_le1 (X_tr (n + 1) ω'),
            hW_pos (X_tr n ω'), hW_le1 (X_tr n ω')])
    have hcm := condExp_mono (m := ℱ n) hW_int (integrable_zero _ _ _) hae_np
    filter_upwards [hcm] with ω hω _
    simpa only [condExp_zero, Pi.zero_apply] using hω
  have hunbdd : ∀ R : ℝ, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, R ≤ X_tr n ω := fun R ↦ by
    filter_upwards [ae_all_iff.mpr hae_pm] with ω hpm
    have hlin : ∀ n : ℕ, (n : ℝ) ≤ X_tr n ω := fun n ↦ by
      induction n with
      | zero => simp [X_tr]
      | succ n ih =>
        have hinc : 1 ≤ 2 + ξ n ω := by rcases hpm n with h | h <;> linarith
        dsimp only [X_tr]
        rw [lampertiDriftProcess_succ, lampertiStep_apply]
        push_cast
        exact le_trans (by linarith) (le_max_left _ _)
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine Filter.frequently_atTop.mpr fun m ↦ ⟨max m N, le_max_left _ _, ?_⟩
    have hmN : (N : ℝ) ≤ ((max m N : ℕ) : ℝ) := by exact_mod_cast le_max_right m N
    exact hN.trans (hmN.trans (hlin (max m N)))
  have htr : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X_tr n ω) atTop atTop :=
    ae_tendsto_atTop_of_lyapunov_drift hX_tr_adp hW_meas hW_pos ⟨1, hW_le1⟩ hW_anti hW_zero
      hW_drift hunbdd
  exact ⟨μ, hprob, ℱ, X_rec, X_tr, hX_rec_adp, hX_tr_adp, hrec, htr⟩

end Witnesses

end ProbabilityTheory
