module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Exchangeability.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.ProcessShift

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Exchangeability.Stationary
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Strictly Stationary and Ergodic Stochastic Processes

This module develops discrete-time strictly stationary and ergodic stochastic processes via the
canonical one-sided shift dynamical system on trajectory space:

- Coordinatewise almost-everywhere measurable strictly stationary and ergodic process predicates
  (`ProbabilityTheory.IsStationaryProcess`, `ProbabilityTheory.IsErgodicProcess`) and their
  almost-everywhere congruence invariance.
- Finite-dimensional marginal and shifted-path characterizations of strict stationarity on finite
  measure spaces (`ProbabilityTheory.isStationaryProcess_tfae`,
  `ProbabilityTheory.isStationaryProcess_iff_forall_map_processShift_eq`,
  `ProbabilityTheory.isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw`), single-coordinate
  distributional and real-normed-space integral invariance, and lag-covariance stationarity
  (`ProbabilityTheory.IsStationaryProcess.identDistrib_mul_lag`,
  `ProbabilityTheory.IsStationaryProcess.integrable_mul_coord`,
  `ProbabilityTheory.IsStationaryProcess.integral_mul_lag_eq`).
- Dynamical orbit codings, sliding-block and instantaneous factor codings
  (`ProbabilityTheory.slidingBlockFactor`), contractability and exchangeability bridges, homogeneous
  Markov chain stationarity characterizations, and Kolmogorov–Bernoulli ergodicity of mutually
  independent identically distributed sequences.
- Pointwise and $L^1$ mean ergodic theorems for strictly stationary and ergodic processes, both in
  general coordinatewise almost-everywhere measurable form and in explicit pulled-back shift
  invariant conditional-expectation form.
- Concrete separation witnesses on the two-element discrete state space `Bool` and nontrivial
  existential separation witnesses.

## Main declarations

- `ProbabilityTheory.IsStationaryProcess`, `ProbabilityTheory.IsErgodicProcess`: strict
  stationarity and ergodicity of `X : ℕ → Ω → α` under `μ`.
- `ProbabilityTheory.isStationaryProcess_tfae`,
  `ProbabilityTheory.isStationaryProcess_iff_forall_map_processShift_eq`,
  `ProbabilityTheory.isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw`: equivalent path-shift
  and finite-block characterizations of strict stationarity on finite measure spaces.
- `ProbabilityTheory.IsStationaryProcess.identDistrib_coord`,
  `ProbabilityTheory.IsStationaryProcess.integral_eq`,
  `ProbabilityTheory.IsStationaryProcess.identDistrib_mul_lag`,
  `ProbabilityTheory.IsStationaryProcess.integrable_mul_coord`,
  `ProbabilityTheory.IsStationaryProcess.integral_mul_lag_eq`: marginal, expectation, and $L^2$
  autocovariance invariance.
- `ProbabilityTheory.slidingBlockFactor`,
  `ProbabilityTheory.IsStationaryProcess.slidingBlockFactor`,
  `ProbabilityTheory.IsErgodicProcess.slidingBlockFactor`: sliding-block factor codings.
- `ProbabilityTheory.isStationaryProcess_orbit`, `ProbabilityTheory.isErgodicProcess_orbit`,
  `ProbabilityTheory.isStationaryProcess_of_contractable`,
  `ProbabilityTheory.isStationaryProcess_of_exchangeable`,
  `ProbabilityTheory.isStationaryProcess_markovChainLaw_iff`,
  `ProbabilityTheory.isErgodicProcess_of_iIndepFun_identDistrib`: dynamical, symmetry, Markov, and
  independence bridges.
- `ProbabilityTheory.IsStationaryProcess.exists_ae_and_l1_tendsto_cesaro`,
  `ProbabilityTheory.IsStationaryProcess.ae_tendsto_cesaro_condExp`,
  `ProbabilityTheory.IsStationaryProcess.tendsto_l1_cesaro_condExp`,
  `ProbabilityTheory.IsErgodicProcess.ae_tendsto_cesaro_integral`,
  `ProbabilityTheory.IsErgodicProcess.tendsto_l1_cesaro_integral`: pointwise and $L^1$ mean ergodic
  theorems for processes.
- `ProbabilityTheory.isErgodicProcess_coinFlip`, `ProbabilityTheory.isStationaryProcess_constBool`,
  `ProbabilityTheory.not_isErgodicProcess_constBool`,
  `ProbabilityTheory.not_isStationaryProcess_impulseBool`,
  `ProbabilityTheory.exists_nontrivial_isErgodicProcess`,
  `ProbabilityTheory.exists_nontrivial_isStationaryProcess_and_not_isErgodicProcess`,
  `ProbabilityTheory.exists_nontrivial_not_isStationaryProcess`: separation witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section Definitions

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A discrete-time stochastic process `X : ℕ → Ω → α` is *strictly stationary* with respect to
`μ` if every coordinate `X n` is `μ`-almost everywhere measurable and the one-sided left shift
`TauCeti.Probability.shift α` preserves `TauCeti.Probability.pathLaw μ X`. -/
def IsStationaryProcess (X : ℕ → Ω → α) (μ : Measure Ω) : Prop :=
  (∀ n, AEMeasurable (X n) μ) ∧
    MeasurePreserving (TauCeti.Probability.shift α)
      (TauCeti.Probability.pathLaw μ X) (TauCeti.Probability.pathLaw μ X)

/-- Definitional expansion of `IsStationaryProcess`. -/
lemma isStationaryProcess_def (X : ℕ → Ω → α) (μ : Measure Ω) :
    IsStationaryProcess X μ =
      ((∀ n, AEMeasurable (X n) μ) ∧
        MeasurePreserving (TauCeti.Probability.shift α)
          (TauCeti.Probability.pathLaw μ X) (TauCeti.Probability.pathLaw μ X)) := rfl

/-- Characterization of `IsStationaryProcess` via coordinatewise a.e. measurability and shift
invariance of `pathLaw μ X`. -/
@[simp, grind =]
lemma isStationaryProcess_iff {X : ℕ → Ω → α} {μ : Measure Ω} :
    IsStationaryProcess X μ ↔
      (∀ n, AEMeasurable (X n) μ) ∧
        MeasurePreserving (TauCeti.Probability.shift α)
          (TauCeti.Probability.pathLaw μ X) (TauCeti.Probability.pathLaw μ X) := Iff.rfl

/-- Coordinatewise `μ`-almost everywhere measurability of a strictly stationary process. -/
lemma IsStationaryProcess.aemeasurable {X : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsStationaryProcess X μ) (n : ℕ) : AEMeasurable (X n) μ := hX.1 n

/-- Trajectory-map `μ`-almost everywhere measurability of a strictly stationary process. -/
lemma IsStationaryProcess.aemeasurable_path {X : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsStationaryProcess X μ) : AEMeasurable (fun ω n ↦ X n ω) μ :=
  AEMeasurable.of_eval hX.1

/-- Shift invariance of the path law of a strictly stationary process. -/
lemma IsStationaryProcess.measurePreserving_shift {X : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsStationaryProcess X μ) :
    MeasurePreserving (TauCeti.Probability.shift α)
      (TauCeti.Probability.pathLaw μ X) (TauCeti.Probability.pathLaw μ X) := hX.2

/-- Every iterate `(shift α)^[m]` preserves the path law of a strictly stationary process. -/
lemma IsStationaryProcess.measurePreserving_shift_iterate {X : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsStationaryProcess X μ) (m : ℕ) :
    MeasurePreserving ((TauCeti.Probability.shift α)^[m])
      (TauCeti.Probability.pathLaw μ X) (TauCeti.Probability.pathLaw μ X) := hX.2.iterate m

/-- A discrete-time stochastic process `X : ℕ → Ω → α` is *ergodic* with respect to `μ` if every
coordinate `X n` is `μ`-almost everywhere measurable and the one-sided left shift
`TauCeti.Probability.shift α` is ergodic with respect to `TauCeti.Probability.pathLaw μ X`. -/
def IsErgodicProcess (X : ℕ → Ω → α) (μ : Measure Ω) : Prop :=
  (∀ n, AEMeasurable (X n) μ) ∧
    Ergodic (TauCeti.Probability.shift α) (TauCeti.Probability.pathLaw μ X)

/-- Definitional expansion of `IsErgodicProcess`. -/
lemma isErgodicProcess_def (X : ℕ → Ω → α) (μ : Measure Ω) :
    IsErgodicProcess X μ =
      ((∀ n, AEMeasurable (X n) μ) ∧
        Ergodic (TauCeti.Probability.shift α) (TauCeti.Probability.pathLaw μ X)) := rfl

/-- Characterization of `IsErgodicProcess` via coordinatewise a.e. measurability and ergodicity of
`shift α` on `pathLaw μ X`. -/
@[simp, grind =]
lemma isErgodicProcess_iff {X : ℕ → Ω → α} {μ : Measure Ω} :
    IsErgodicProcess X μ ↔
      (∀ n, AEMeasurable (X n) μ) ∧
        Ergodic (TauCeti.Probability.shift α) (TauCeti.Probability.pathLaw μ X) := Iff.rfl

/-- Coordinatewise `μ`-almost everywhere measurability of an ergodic process. -/
lemma IsErgodicProcess.aemeasurable {X : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsErgodicProcess X μ) (n : ℕ) : AEMeasurable (X n) μ := hX.1 n

/-- Ergodicity of the one-sided shift on the path law of an ergodic process. -/
lemma IsErgodicProcess.ergodic_shift {X : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsErgodicProcess X μ) :
    Ergodic (TauCeti.Probability.shift α) (TauCeti.Probability.pathLaw μ X) := hX.2

/-- Every ergodic process is strictly stationary. -/
lemma IsErgodicProcess.isStationaryProcess {X : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsErgodicProcess X μ) : IsStationaryProcess X μ :=
  ⟨hX.1, hX.2.toMeasurePreserving⟩

/-- Strict stationarity is invariant under modifying each coordinate on a `μ`-null set. -/
theorem IsStationaryProcess.congr_ae {X Y : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsStationaryProcess X μ) (hXY : ∀ n, X n =ᵐ[μ] Y n) :
    IsStationaryProcess Y μ :=
  ⟨fun n ↦ (hX.1 n).congr (hXY n), TauCeti.Probability.pathLaw_congr hXY ▸ hX.2⟩

/-- Coordinatewise `μ`-almost everywhere equal processes are simultaneously strictly stationary. -/
theorem isStationaryProcess_congr_ae {X Y : ℕ → Ω → α} {μ : Measure Ω}
    (hXY : ∀ n, X n =ᵐ[μ] Y n) :
    IsStationaryProcess X μ ↔ IsStationaryProcess Y μ :=
  ⟨fun h ↦ h.congr_ae hXY, fun h ↦ h.congr_ae fun n ↦ (hXY n).symm⟩

/-- Ergodicity of a process is invariant under modifying each coordinate on a `μ`-null set. -/
theorem IsErgodicProcess.congr_ae {X Y : ℕ → Ω → α} {μ : Measure Ω}
    (hX : IsErgodicProcess X μ) (hXY : ∀ n, X n =ᵐ[μ] Y n) :
    IsErgodicProcess Y μ :=
  ⟨fun n ↦ (hX.1 n).congr (hXY n), TauCeti.Probability.pathLaw_congr hXY ▸ hX.2⟩

/-- Coordinatewise `μ`-almost everywhere equal processes are simultaneously ergodic. -/
theorem isErgodicProcess_congr_ae {X Y : ℕ → Ω → α} {μ : Measure Ω}
    (hXY : ∀ n, X n =ᵐ[μ] Y n) :
    IsErgodicProcess X μ ↔ IsErgodicProcess Y μ :=
  ⟨fun h ↦ h.congr_ae hXY, fun h ↦ h.congr_ae fun n ↦ (hXY n).symm⟩

end Definitions

section Characterizations

section GeneralMeasure

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {X : ℕ → Ω → α}

private lemma blockLaw_add_eq_prefixLaw_of_map_processShift_eq
    (hX : ∀ n, AEMeasurable (X n) μ) {m : ℕ}
    (hps : μ.map (TauCeti.Probability.processShift X m) = TauCeti.Probability.pathLaw μ X)
    (n : ℕ) :
    TauCeti.Probability.blockLaw μ X (fun i : Fin n ↦ m + i.val) =
      TauCeti.Probability.prefixLaw μ X n := by
  have hshift := congrArg (fun ρ ↦ ρ.map (TauCeti.Probability.prefixProj α n)) hps
  rw [TauCeti.Probability.map_prefixProj_pathLaw μ (AEMeasurable.of_eval hX) n] at hshift
  have hae : AEMeasurable (TauCeti.Probability.processShift X m) μ :=
    AEMeasurable.of_eval fun k ↦ by
      simpa only [TauCeti.Probability.processShift_apply] using hX (m + k)
  rw [AEMeasurable.map_map_of_aemeasurable
    (TauCeti.Probability.measurable_prefixProj n).aemeasurable hae] at hshift
  have hcomp : TauCeti.Probability.prefixProj α n ∘ TauCeti.Probability.processShift X m =
      fun ω (i : Fin n) ↦ X (m + i.val) ω := by ext ω i; simp
  rwa [hcomp, ← TauCeti.Probability.blockLaw_def] at hshift

/-- For a strictly stationary process, every `m`-step shifted path `processShift X m` has
pushforward law equal to `pathLaw μ X`. -/
theorem IsStationaryProcess.map_processShift_eq (hX : IsStationaryProcess X μ) (m : ℕ) :
    μ.map (TauCeti.Probability.processShift X m) = TauCeti.Probability.pathLaw μ X := by
  rw [TauCeti.Probability.map_processShift μ hX.aemeasurable m]
  exact (hX.measurePreserving_shift_iterate m).map_eq

/-- For a strictly stationary process, every shifted finite block `(X_m, …, X_{m+n-1})` has the
same joint distribution as the initial prefix `(X_0, …, X_{n-1})`. -/
theorem IsStationaryProcess.blockLaw_add_eq_prefixLaw (hX : IsStationaryProcess X μ) (n m : ℕ) :
    TauCeti.Probability.blockLaw μ X (fun i : Fin n ↦ m + i.val) =
      TauCeti.Probability.prefixLaw μ X n :=
  blockLaw_add_eq_prefixLaw_of_map_processShift_eq hX.aemeasurable (hX.map_processShift_eq m) n

/-- Every coordinate `X n` of a strictly stationary process is identically distributed with
`X 0`. -/
theorem IsStationaryProcess.identDistrib_coord (hX : IsStationaryProcess X μ) (n : ℕ) :
    IdentDistrib (X n) (X 0) μ μ where
  aemeasurable_fst := hX.aemeasurable n
  aemeasurable_snd := hX.aemeasurable 0
  map_eq := by
    have h1 := congrArg (fun ρ : Measure (Fin 1 → α) ↦ ρ.map (fun u ↦ u 0))
      (hX.blockLaw_add_eq_prefixLaw 1 n)
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      TauCeti.Probability.blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply (0 : Fin 1)).aemeasurable
        (AEMeasurable.of_eval fun i : Fin 1 ↦ hX.aemeasurable (n + i.val)),
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply (0 : Fin 1)).aemeasurable
        (AEMeasurable.of_eval fun i : Fin 1 ↦ hX.aemeasurable i.val)] at h1
    simpa [Function.comp_def] using h1

end GeneralMeasure

section PathLawInstances

private instance isFiniteMeasure_pathLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → α) :
    IsFiniteMeasure (TauCeti.Probability.pathLaw μ X) := by
  rw [TauCeti.Probability.pathLaw_def]; infer_instance

private instance isProbabilityMeasure_pathLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α) :
    IsProbabilityMeasure (TauCeti.Probability.pathLaw μ X) := by
  rw [TauCeti.Probability.pathLaw_def]; infer_instance

end PathLawInstances

section FiniteMeasureTFAE

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
  [IsFiniteMeasure μ] {X : ℕ → Ω → α}

/-- **Equivalent characterizations of strict stationarity on a finite measure space.** For a
coordinatewise `μ`-almost everywhere measurable process `X : ℕ → Ω → α` on a finite measure
space `(Ω, μ)`, the following three conditions are equivalent:
1. `IsStationaryProcess X μ`;
2. for every lag `m : ℕ`, the shifted trajectory `processShift X m` has law `pathLaw μ X`;
3. for every horizon `n : ℕ` and lag `m : ℕ`, the shifted block `(X_m, …, X_{m+n-1})` has law
   `prefixLaw μ X n`. -/
theorem isStationaryProcess_tfae (hX : ∀ n, AEMeasurable (X n) μ) :
    List.TFAE
      [ IsStationaryProcess X μ,
        ∀ m, μ.map (TauCeti.Probability.processShift X m) = TauCeti.Probability.pathLaw μ X,
        ∀ n m, TauCeti.Probability.blockLaw μ X (fun i : Fin n ↦ m + i.val) =
          TauCeti.Probability.prefixLaw μ X n ] := by
  tfae_have 1 → 2 := fun hstat m ↦ hstat.map_processShift_eq m
  tfae_have 2 → 3 := fun hps n m ↦
    blockLaw_add_eq_prefixLaw_of_map_processShift_eq hX (hps m) n
  tfae_have 3 → 1 := by
    intro hblk
    refine ⟨hX, TauCeti.Probability.measurable_shift,
      (TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_).symm⟩
    have h1 := TauCeti.Probability.map_prefixProj_shift_iterate_pathLaw μ hX 1 n
    simp only [Function.iterate_one] at h1
    have hidx : (fun i : Fin n ↦ i.val + 1) = (fun i : Fin n ↦ 1 + i.val) :=
      funext fun i ↦ Nat.add_comm i.val 1
    rw [TauCeti.Probability.map_prefixProj_pathLaw μ (AEMeasurable.of_eval hX) n, h1, hidx]
    exact (hblk n 1).symm
  tfae_finish

/-- On a finite measure space, a coordinatewise `μ`-almost everywhere measurable process `X` is
strictly stationary if and only if every shifted trajectory `processShift X m` has pushforward law
`pathLaw μ X`. -/
theorem isStationaryProcess_iff_forall_map_processShift_eq (hX : ∀ n, AEMeasurable (X n) μ) :
    IsStationaryProcess X μ ↔
      ∀ m, μ.map (TauCeti.Probability.processShift X m) = TauCeti.Probability.pathLaw μ X :=
  (isStationaryProcess_tfae hX).out 1 2

/-- On a finite measure space, a coordinatewise `μ`-almost everywhere measurable process `X` is
strictly stationary if and only if every shifted finite block `(X_m, …, X_{m+n-1})` has joint law
`prefixLaw μ X n`. -/
theorem isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw (hX : ∀ n, AEMeasurable (X n) μ) :
    IsStationaryProcess X μ ↔
      ∀ n m, TauCeti.Probability.blockLaw μ X (fun i : Fin n ↦ m + i.val) =
        TauCeti.Probability.prefixLaw μ X n :=
  (isStationaryProcess_tfae hX).out 1 3

end FiniteMeasureTFAE

section MomentInvariance

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrability of coordinates of a strictly stationary normed-group-valued process is
time-invariant. -/
theorem IsStationaryProcess.integrable_iff [MeasurableSpace E] [NormedAddCommGroup E]
    [BorelSpace E] {X : ℕ → Ω → E} (hX : IsStationaryProcess X μ) (n : ℕ) :
    Integrable (X n) μ ↔ Integrable (X 0) μ :=
  (hX.identDistrib_coord n).integrable_iff

/-- Bochner expectations of coordinates of a strictly stationary real-normed-space-valued process
are time-invariant. -/
theorem IsStationaryProcess.integral_eq [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [BorelSpace E] {X : ℕ → Ω → E} (hX : IsStationaryProcess X μ) (n : ℕ) :
    ∫ ω, X n ω ∂μ = ∫ ω, X 0 ω ∂μ :=
  (hX.identDistrib_coord n).integral_eq

/-- `MemLp` membership of coordinates of a strictly stationary normed-group-valued process is
time-invariant for every exponent `p : ℝ≥0∞`. -/
theorem IsStationaryProcess.memLp_iff [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    {X : ℕ → Ω → E} (hX : IsStationaryProcess X μ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (X n) p μ ↔ MemLp (X 0) p μ :=
  (hX.identDistrib_coord n).memLp_iff

/-- For a strictly stationary real process, the lagged product `X (m + k) * X m` has the same
distribution under `μ` as `X k * X 0` for all `m, k : ℕ`. -/
theorem IsStationaryProcess.identDistrib_mul_lag {X : ℕ → Ω → ℝ}
    (hX : IsStationaryProcess X μ) (m k : ℕ) :
    IdentDistrib (fun ω ↦ X (m + k) ω * X m ω) (fun ω ↦ X k ω * X 0 ω) μ μ := by
  have hid_block :
      IdentDistrib (fun ω (i : Fin (k + 1)) ↦ X (m + i.val) ω)
        (fun ω (i : Fin (k + 1)) ↦ X i.val ω) μ μ :=
    { aemeasurable_fst := AEMeasurable.of_eval fun i ↦ hX.aemeasurable (m + i.val)
      aemeasurable_snd := AEMeasurable.of_eval fun i ↦ hX.aemeasurable i.val
      map_eq := by
        simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
          using hX.blockLaw_add_eq_prefixLaw (k + 1) m }
  have hφ : Measurable (fun u : Fin (k + 1) → ℝ ↦ u (Fin.last k) * u 0) :=
    (measurable_pi_apply (Fin.last k)).mul (measurable_pi_apply (0 : Fin (k + 1)))
  simpa only [Function.comp_def, Fin.val_last, Fin.val_zero, Nat.add_zero] using hid_block.comp hφ

/-- For a square-integrable strictly stationary real process, every pairwise product `X i * X j` is
integrable. -/
theorem IsStationaryProcess.integrable_mul_coord {X : ℕ → Ω → ℝ}
    (hX : IsStationaryProcess X μ) (hX0 : MemLp (X 0) 2 μ) (i j : ℕ) :
    Integrable (fun ω ↦ X i ω * X j ω) μ := by
  have hi : MemLp (X i) 2 μ := (hX.memLp_iff i 2).mpr hX0
  have hj : MemLp (X j) 2 μ := (hX.memLp_iff j 2).mpr hX0
  refine (L2.integrable_inner (𝕜 := ℝ) (hi.toLp (X i)) (hj.toLp (X j))).congr ?_
  filter_upwards [hi.coeFn_toLp, hj.coeFn_toLp] with ω hωi hωj
  simp [hωi, hωj, mul_comm]

/-- **Lag-covariance invariance for strictly stationary real processes.** For any strictly
stationary real process `X : ℕ → Ω → ℝ`, `∫ ω, X (m + k) ω * X m ω ∂μ = ∫ ω, X k ω * X 0 ω ∂μ`
for all `m, k : ℕ` (with both integrands integrable whenever `MemLp (X 0) 2 μ` by
`IsStationaryProcess.integrable_mul_coord`). -/
theorem IsStationaryProcess.integral_mul_lag_eq {X : ℕ → Ω → ℝ}
    (hX : IsStationaryProcess X μ) (m k : ℕ) :
    ∫ ω, X (m + k) ω * X m ω ∂μ = ∫ ω, X k ω * X 0 ω ∂μ :=
  (hX.identDistrib_mul_lag m k).integral_eq

end MomentInvariance

end Characterizations

section FactorsAndBridges

section OrbitCodings

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Dynamical orbit coding (stationarity).** If `T : Ω → Ω` preserves `μ` and `g : Ω → α` is
measurable, then the orbit process `X_n(ω) = g(T^[n] ω)` is strictly stationary under `μ`. -/
theorem isStationaryProcess_orbit {μ : Measure Ω} {T : Ω → Ω} {g : Ω → α}
    (hT : MeasurePreserving T μ μ) (hg : Measurable g) :
    IsStationaryProcess (fun n ω ↦ g (T^[n] ω)) μ := by
  have hmeas_coord : ∀ n, Measurable (fun ω ↦ g (T^[n] ω)) :=
    fun n ↦ hg.comp (hT.measurable.iterate n)
  refine ⟨fun n ↦ (hmeas_coord n).aemeasurable, TauCeti.Probability.measurable_shift, ?_⟩
  have hpath : Measurable (fun ω n ↦ g (T^[n] ω)) := Measurable.of_eval hmeas_coord
  have hcomm : TauCeti.Probability.shift α ∘ (fun ω n ↦ g (T^[n] ω)) =
      (fun ω n ↦ g (T^[n] ω)) ∘ T := by ext ω k; simp [Function.iterate_succ_apply]
  rw [TauCeti.Probability.pathLaw_def,
    Measure.map_map TauCeti.Probability.measurable_shift hpath, hcomm,
    ← Measure.map_map hpath hT.measurable, hT.map_eq]

/-- **Dynamical orbit coding (ergodicity).** If `T : Ω → Ω` is ergodic with respect to `μ` and
`g : Ω → α` is measurable, then `X_n(ω) = g(T^[n] ω)` is ergodic under `μ`. -/
theorem isErgodicProcess_orbit {μ : Measure Ω} {T : Ω → Ω} {g : Ω → α}
    (hT : Ergodic T μ) (hg : Measurable g) :
    IsErgodicProcess (fun n ω ↦ g (T^[n] ω)) μ := by
  have hmeas_coord : ∀ n, Measurable (fun ω ↦ g (T^[n] ω)) :=
    fun n ↦ hg.comp (hT.measurable.iterate n)
  refine ⟨fun n ↦ (hmeas_coord n).aemeasurable, ?_⟩
  rw [TauCeti.Probability.pathLaw_def]
  refine MeasurePreserving.ergodic_of_ergodic_semiconj ⟨Measurable.of_eval hmeas_coord, rfl⟩
    hT TauCeti.Probability.measurable_shift fun ω ↦ ?_
  ext k; simp [Function.iterate_succ_apply]

end OrbitCodings

section SlidingBlockFactorDef

variable {Ω α β : Type*}

/-- The *sliding-block factor* of `X : ℕ → Ω → α` induced by `Φ : (ℕ → α) → β`, given at time `n`
by `Φ (processShift X n ω)`. -/
def slidingBlockFactor (Φ : (ℕ → α) → β) (X : ℕ → Ω → α) : ℕ → Ω → β :=
  fun n ω ↦ Φ (TauCeti.Probability.processShift X n ω)

/-- Definitional expansion of `slidingBlockFactor`. -/
lemma slidingBlockFactor_def (Φ : (ℕ → α) → β) (X : ℕ → Ω → α) :
    slidingBlockFactor Φ X = fun n ω ↦ Φ (TauCeti.Probability.processShift X n ω) := rfl

/-- Pointwise evaluation of `slidingBlockFactor Φ X` at time `n` and sample point `ω`. -/
@[simp, grind =]
lemma slidingBlockFactor_apply (Φ : (ℕ → α) → β) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    slidingBlockFactor Φ X n ω = Φ (TauCeti.Probability.processShift X n ω) := rfl

end SlidingBlockFactorDef

section SlidingBlockFactors

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

private lemma pathLaw_slidingBlockFactor_eq {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX_path : AEMeasurable (fun ω k ↦ X k ω) μ) {Φ : (ℕ → α) → β} (hΦ : Measurable Φ) :
    TauCeti.Probability.pathLaw μ (ProbabilityTheory.slidingBlockFactor Φ X) =
      (TauCeti.Probability.pathLaw μ X).map
        (fun x n ↦ Φ ((TauCeti.Probability.shift α)^[n] x)) := by
  let Ψ : (ℕ → α) → ℕ → β := fun x n ↦ Φ ((TauCeti.Probability.shift α)^[n] x)
  have hΨ_meas : Measurable Ψ :=
    Measurable.of_eval fun n ↦ hΦ.comp (TauCeti.Probability.measurable_shift_iterate n)
  rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def,
    AEMeasurable.map_map_of_aemeasurable hΨ_meas.aemeasurable hX_path]
  congr 1; ext ω i; simp [Ψ, TauCeti.Probability.processShift_eq_shift_iterate]

/-- Measurable sliding-block factor codings preserve strict stationarity. -/
theorem IsStationaryProcess.slidingBlockFactor {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {Φ : (ℕ → α) → β} (hΦ : Measurable Φ) :
    IsStationaryProcess (ProbabilityTheory.slidingBlockFactor Φ X) μ := by
  let Ψ : (ℕ → α) → ℕ → β := fun x n ↦ Φ ((TauCeti.Probability.shift α)^[n] x)
  have hΨ_meas : Measurable Ψ :=
    Measurable.of_eval fun n ↦ hΦ.comp (TauCeti.Probability.measurable_shift_iterate n)
  have hY_ae : ∀ n, AEMeasurable (ProbabilityTheory.slidingBlockFactor Φ X n) μ := fun n ↦ by
    have hcomp : ProbabilityTheory.slidingBlockFactor Φ X n =
        (fun y : ℕ → β ↦ y n) ∘ Ψ ∘ (fun ω k ↦ X k ω) := by
      ext ω; simp [Ψ, TauCeti.Probability.processShift_eq_shift_iterate]
    exact hcomp ▸ ((measurable_pi_apply n).comp hΨ_meas).comp_aemeasurable hX.aemeasurable_path
  refine ⟨hY_ae, TauCeti.Probability.measurable_shift, ?_⟩
  have hcomm : TauCeti.Probability.shift β ∘ Ψ = Ψ ∘ TauCeti.Probability.shift α := by
    ext x k; simp [Ψ, Function.iterate_succ_apply]
  rw [pathLaw_slidingBlockFactor_eq hX.aemeasurable_path hΦ,
    Measure.map_map TauCeti.Probability.measurable_shift hΨ_meas, hcomm,
    ← Measure.map_map hΨ_meas TauCeti.Probability.measurable_shift, hX.2.map_eq]

/-- Measurable sliding-block factor codings preserve ergodicity. -/
theorem IsErgodicProcess.slidingBlockFactor {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) {Φ : (ℕ → α) → β} (hΦ : Measurable Φ) :
    IsErgodicProcess (ProbabilityTheory.slidingBlockFactor Φ X) μ := by
  let Ψ : (ℕ → α) → ℕ → β := fun x n ↦ Φ ((TauCeti.Probability.shift α)^[n] x)
  have hΨ_meas : Measurable Ψ :=
    Measurable.of_eval fun n ↦ hΦ.comp (TauCeti.Probability.measurable_shift_iterate n)
  refine ⟨(hX.isStationaryProcess.slidingBlockFactor hΦ).aemeasurable, ?_⟩
  rw [pathLaw_slidingBlockFactor_eq hX.isStationaryProcess.aemeasurable_path hΦ]
  refine MeasurePreserving.ergodic_of_ergodic_semiconj ⟨hΨ_meas, rfl⟩ hX.ergodic_shift
    TauCeti.Probability.measurable_shift fun x ↦ ?_
  ext k; simp [Ψ, Function.iterate_succ_apply]

/-- Instantaneous coordinatewise measurable codings `Z_n(ω) = φ(X_n(ω))` preserve strict
stationarity. -/
theorem IsStationaryProcess.comp_measurable {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {φ : α → β} (hφ : Measurable φ) :
    IsStationaryProcess (fun n ω ↦ φ (X n ω)) μ := by
  have h := hX.slidingBlockFactor (hφ.comp (measurable_pi_apply 0))
  have heq : ProbabilityTheory.slidingBlockFactor (φ ∘ fun x : ℕ → α ↦ x 0) X =
      fun n ω ↦ φ (X n ω) := by ext n ω; simp
  rwa [heq] at h

/-- Instantaneous coordinatewise measurable codings `Z_n(ω) = φ(X_n(ω))` preserve ergodicity. -/
theorem IsErgodicProcess.comp_measurable {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) {φ : α → β} (hφ : Measurable φ) :
    IsErgodicProcess (fun n ω ↦ φ (X n ω)) μ := by
  have h := hX.slidingBlockFactor (hφ.comp (measurable_pi_apply 0))
  have heq : ProbabilityTheory.slidingBlockFactor (φ ∘ fun x : ℕ → α ↦ x 0) X =
      fun n ω ↦ φ (X n ω) := by ext n ω; simp
  rwa [heq] at h

end SlidingBlockFactors

section SymmetryMarkovAndIIDBridges

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Every contractable (spreadable) process with `μ`-almost everywhere measurable coordinates on a
finite measure space is strictly stationary. -/
theorem isStationaryProcess_of_contractable {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} (hX_cont : TauCeti.Probability.Contractable μ X)
    (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    IsStationaryProcess X μ :=
  ⟨hX_meas, hX_cont.measurePreserving_shift hX_meas⟩

/-- Every exchangeable process with `μ`-almost everywhere measurable coordinates on a finite
measure space is strictly stationary. -/
theorem isStationaryProcess_of_exchangeable {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} (hX_exch : TauCeti.Probability.Exchangeable μ X)
    (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    IsStationaryProcess X μ :=
  ⟨hX_meas, hX_exch.measurePreserving_shift hX_meas⟩

/-- The coordinate process `fun n (x : ℕ → α) ↦ x n` under `markovChainLaw ν κ` (for finite initial
measure `ν` and Markov kernel `κ`) is strictly stationary if and only if `κ.Invariant ν`. -/
theorem isStationaryProcess_markovChainLaw_iff (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    IsStationaryProcess (fun n (x : ℕ → α) ↦ x n)
        (TauCeti.Probability.markovChainLaw ν κ) ↔
      κ.Invariant ν := by
  rw [isStationaryProcess_iff, TauCeti.Probability.pathLaw_coord,
    Measure.measurePreserving_shift_markovChainLaw_iff ν κ]
  exact ⟨And.right, fun hinv ↦ ⟨fun n ↦ (measurable_pi_apply n).aemeasurable, hinv⟩⟩

/-- **Ergodicity of mutually independent and identically distributed sequences.** On a probability
space `(Ω, μ)`, any mutually independent sequence `X : ℕ → Ω → α` whose coordinates are
identically distributed with `X 0` is an ergodic process. -/
theorem isErgodicProcess_of_iIndepFun_identDistrib {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    IsErgodicProcess X μ := by
  have hX_meas : ∀ n, AEMeasurable (X n) μ := fun n ↦ (hident n).aemeasurable_fst
  refine ⟨hX_meas, ?_⟩
  have hlaw : TauCeti.Probability.pathLaw μ X =
      Measure.infinitePi (fun _ : ℕ ↦ μ.map (X 0)) := by
    rw [TauCeti.Probability.pathLaw_def, hindep.map_fun_eq_infinitePi_map₀' hX_meas]
    congr 1; ext n : 1; exact (hident n).map_eq
  rw [hlaw]
  exact Measure.ergodic_shift_infinitePi_const (μ.map (X 0))

end SymmetryMarkovAndIIDBridges

end FactorsAndBridges

section ErgodicTheorems

section BirkhoffShiftHelpers

private lemma birkhoffAverage_shift_comp_path {Ω α : Type*}
    (X : ℕ → Ω → α) (f : α → ℝ) (n : ℕ) (ω : Ω) :
    birkhoffAverage ℝ (TauCeti.Probability.shift α) (fun x : ℕ → α ↦ f (x 0)) n
        (fun k ↦ X k ω) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) := by
  simp [birkhoffAverage, birkhoffSum, smul_eq_mul]

private lemma measurable_birkhoffAverage_shift {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (n : ℕ) :
    Measurable
      (birkhoffAverage ℝ (TauCeti.Probability.shift α) (fun x : ℕ → α ↦ f (x 0)) n) := by
  have hF : Measurable (fun x : ℕ → α ↦ f (x 0)) := hf.comp (measurable_pi_apply 0)
  have hsum :
      Measurable (birkhoffSum (TauCeti.Probability.shift α) (fun x : ℕ → α ↦ f (x 0)) n) := by
    induction n with
    | zero => rw [birkhoffSum_zero]; exact measurable_zero
    | succ k ih =>
        rw [birkhoffSum_succ]
        exact ih.add (hF.comp (TauCeti.Probability.measurable_shift_iterate k))
  exact hsum.const_smul (n : ℝ)⁻¹

private lemma integrable_eval_zero_pathLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (hpath : AEMeasurable (fun ω k ↦ X k ω) μ)
    {f : α → ℝ} (hf : Measurable f) (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    Integrable (fun x : ℕ → α ↦ f (x 0)) (TauCeti.Probability.pathLaw μ X) :=
  (integrable_map_measure (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable hpath).mpr hf_int

private noncomputable def shiftInvariantsCondExp {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (X : ℕ → Ω → α) (f : α → ℝ) : (ℕ → α) → ℝ :=
  (TauCeti.Probability.pathLaw μ X)[fun x : ℕ → α ↦ f (x 0) |
    MeasurableSpace.invariants (TauCeti.Probability.shift α)]

private lemma measurable_shiftInvariantsCondExp {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (X : ℕ → Ω → α) (f : α → ℝ) :
    Measurable (shiftInvariantsCondExp μ X f) :=
  (stronglyMeasurable_condExp.mono
    (MeasurableSpace.invariants_le (TauCeti.Probability.shift α))).measurable

private lemma ae_tendsto_cesaro_shiftInvariantsCondExp {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)) atTop
        (𝓝 (shiftInvariantsCondExp μ X f (fun k ↦ X k ω))) := by
  have hF_int := integrable_eval_zero_pathLaw hX.aemeasurable_path hf hf_int
  have hC_meas : MeasurableSet
      {x : ℕ → α |
        Tendsto
          (fun n ↦ birkhoffAverage ℝ (TauCeti.Probability.shift α) (fun y ↦ f (y 0)) n x)
          atTop (𝓝 (shiftInvariantsCondExp μ X f x))} :=
    MeasureTheory.measurableSet_tendsto_fun (fun n ↦ measurable_birkhoffAverage_shift hf n)
      (measurable_shiftInvariantsCondExp μ X f)
  have hpull := (ae_map_iff hX.aemeasurable_path hC_meas).mp
    (hX.measurePreserving_shift.ae_tendsto_birkhoffAverage_condExp hF_int)
  filter_upwards [hpull] with ω hω
  simpa only [birkhoffAverage_shift_comp_path] using hω

private lemma tendsto_l1_cesaro_shiftInvariantsCondExp {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
          shiftInvariantsCondExp μ X f (fun k ↦ X k ω)| ∂μ)
      atTop (𝓝 0) := by
  have hF_int := integrable_eval_zero_pathLaw hX.aemeasurable_path hf hf_int
  refine (tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable
    hX.measurePreserving_shift hF_int).congr fun n ↦ ?_
  have hn_meas : Measurable (fun x ↦
      |birkhoffAverage ℝ (TauCeti.Probability.shift α) (fun y ↦ f (y 0)) n x -
        shiftInvariantsCondExp μ X f x|) :=
    continuous_abs.measurable.comp
      ((measurable_birkhoffAverage_shift hf n).sub (measurable_shiftInvariantsCondExp μ X f))
  have hmap := integral_map hX.aemeasurable_path hn_meas.aestronglyMeasurable
  change ∫ x, |birkhoffAverage ℝ (TauCeti.Probability.shift α) (fun y ↦ f (y 0)) n x -
      shiftInvariantsCondExp μ X f x| ∂(TauCeti.Probability.pathLaw μ X) = _
  rw [TauCeti.Probability.pathLaw_def, hmap]
  congr 1; ext ω; simp [birkhoffAverage_shift_comp_path]

end BirkhoffShiftHelpers

section StationaryErgodicTheorem

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- **Pointwise and $L^1$ Mean Ergodic Theorem for Strictly Stationary Processes.** Let
`X : ℕ → Ω → α` be a strictly stationary process on a finite measure space `(Ω, μ)`, and let
`f : α → ℝ` be measurable with `f ∘ X 0` integrable. Then there exists an integrable random
variable `Z : Ω → ℝ` with `∫ ω, Z ω ∂μ = ∫ ω, f (X 0 ω) ∂μ` such that
`n⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)` converges to `Z ω` both `μ`-almost everywhere and in
$L^1(\mu)$. -/
theorem IsStationaryProcess.exists_ae_and_l1_tendsto_cesaro {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    ∃ Z : Ω → ℝ,
      Integrable Z μ ∧
      ∫ ω, Z ω ∂μ = ∫ ω, f (X 0 ω) ∂μ ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω))
          atTop (𝓝 (Z ω))) ∧
      Tendsto
        (fun n : ℕ ↦
          ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) - Z ω| ∂μ)
        atTop (𝓝 0) := by
  let Z : Ω → ℝ := fun ω ↦ shiftInvariantsCondExp μ X f (fun k ↦ X k ω)
  have hG_meas := measurable_shiftInvariantsCondExp μ X f
  have hZ_int : Integrable Z μ :=
    (integrable_map_measure hG_meas.aestronglyMeasurable hX.aemeasurable_path).mp
      integrable_condExp
  have hZ_int_eq : ∫ ω, Z ω ∂μ = ∫ ω, f (X 0 ω) ∂μ := by
    calc
      ∫ ω, Z ω ∂μ
          = ∫ x, shiftInvariantsCondExp μ X f x ∂(TauCeti.Probability.pathLaw μ X) :=
        (integral_map hX.aemeasurable_path hG_meas.aestronglyMeasurable).symm
      _ = ∫ x, f (x 0) ∂(TauCeti.Probability.pathLaw μ X) :=
        integral_condExp (MeasurableSpace.invariants_le (TauCeti.Probability.shift α))
      _ = ∫ ω, f (X 0 ω) ∂μ :=
        integral_map hX.aemeasurable_path (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable
  exact ⟨Z, hZ_int, hZ_int_eq, ae_tendsto_cesaro_shiftInvariantsCondExp hX hf hf_int,
    tendsto_l1_cesaro_shiftInvariantsCondExp hX hf hf_int⟩

private lemma pullback_condExp_ae_eq {X : ℕ → Ω → α}
    (hX_meas : ∀ n, Measurable (X n)) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    (fun ω ↦ shiftInvariantsCondExp μ X f (fun k ↦ X k ω)) =ᵐ[μ]
      μ[fun ω ↦ f (X 0 ω) |
        MeasurableSpace.comap (fun ω n ↦ X n ω)
          (MeasurableSpace.invariants (TauCeti.Probability.shift α))] := by
  let pathMap : Ω → ℕ → α := fun ω n ↦ X n ω
  have hpath_meas : Measurable pathMap := Measurable.of_eval hX_meas
  have hF_meas : Measurable (fun x : ℕ → α ↦ f (x 0)) := hf.comp (measurable_pi_apply 0)
  have hF_int := integrable_eval_zero_pathLaw hpath_meas.aemeasurable hf hf_int
  have hinv_le := MeasurableSpace.invariants_le (TauCeti.Probability.shift α)
  have hm_le : MeasurableSpace.comap pathMap
      (MeasurableSpace.invariants (TauCeti.Probability.shift α)) ≤
      (inferInstance : MeasurableSpace Ω) :=
    fun s ⟨A, hA, hAs⟩ ↦ hAs ▸ hpath_meas (hinv_le A hA)
  have hG_sm : StronglyMeasurable[MeasurableSpace.invariants (TauCeti.Probability.shift α)]
      (shiftInvariantsCondExp μ X f) := stronglyMeasurable_condExp
  have hG_meas := measurable_shiftInvariantsCondExp μ X f
  have hZ_int : Integrable (shiftInvariantsCondExp μ X f ∘ pathMap) μ :=
    (integrable_map_measure hG_meas.aestronglyMeasurable hpath_meas.aemeasurable).mp
      integrable_condExp
  have hZ_sm : StronglyMeasurable[MeasurableSpace.comap pathMap
      (MeasurableSpace.invariants (TauCeti.Probability.shift α))]
      (shiftInvariantsCondExp μ X f ∘ pathMap) :=
    hG_sm.comp_measurable fun A hA ↦ ⟨A, hA, rfl⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hf_int
    (fun _ _ _ ↦ hZ_int.integrableOn) (fun s hs _ ↦ ?_) hZ_sm.aestronglyMeasurable
  obtain ⟨A, hA_inv, rfl⟩ := hs
  have hA_meas : MeasurableSet A := hinv_le A hA_inv
  calc
    ∫ ω in pathMap ⁻¹' A, (shiftInvariantsCondExp μ X f ∘ pathMap) ω ∂μ
        = ∫ x in A, shiftInvariantsCondExp μ X f x ∂(TauCeti.Probability.pathLaw μ X) :=
          (setIntegral_map hA_meas hG_meas.aestronglyMeasurable hpath_meas.aemeasurable).symm
    _ = ∫ x in A, f (x 0) ∂(TauCeti.Probability.pathLaw μ X) :=
          setIntegral_condExp hinv_le hF_int hA_inv
    _ = ∫ ω in pathMap ⁻¹' A, f (X 0 ω) ∂μ :=
          setIntegral_map hA_meas hF_meas.aestronglyMeasurable hpath_meas.aemeasurable

/-- **Pointwise Ergodic Theorem (Conditional-Expectation Form) for Stationary Processes.** When
every coordinate `X n` of a strictly stationary process on a finite measure space `(Ω, μ)` is
measurable and `f ∘ X 0` is integrable, the Cesàro time averages
`n⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)` converge `μ`-almost everywhere to the conditional
expectation given `MeasurableSpace.comap (fun ω n ↦ X n ω) (MeasurableSpace.invariants (shift α))`.
-/
theorem IsStationaryProcess.ae_tendsto_cesaro_condExp {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (hX_meas : ∀ n, Measurable (X n))
    {f : α → ℝ} (hf : Measurable f) (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)) atTop
        (𝓝 (μ[fun ω' ↦ f (X 0 ω') |
          MeasurableSpace.comap (fun ω' n ↦ X n ω')
            (MeasurableSpace.invariants (TauCeti.Probability.shift α))] ω)) := by
  filter_upwards [ae_tendsto_cesaro_shiftInvariantsCondExp hX hf hf_int,
    pullback_condExp_ae_eq hX_meas hf hf_int] with ω hω hce
  rwa [hce] at hω

/-- **$L^1$ Mean Ergodic Theorem (Conditional-Expectation Form) for Stationary Processes.** When
every coordinate `X n` of a strictly stationary process on a finite measure space `(Ω, μ)` is
measurable and `f ∘ X 0` is integrable, the Cesàro time averages
`n⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)` converge in $L^1(\mu)$ to the conditional expectation
given `MeasurableSpace.comap (fun ω k ↦ X k ω) (MeasurableSpace.invariants (shift α))`. -/
theorem IsStationaryProcess.tendsto_l1_cesaro_condExp {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (hX_meas : ∀ n, Measurable (X n))
    {f : α → ℝ} (hf : Measurable f) (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
          μ[fun ω' ↦ f (X 0 ω') |
            MeasurableSpace.comap (fun ω' k ↦ X k ω')
              (MeasurableSpace.invariants (TauCeti.Probability.shift α))] ω| ∂μ)
      atTop (𝓝 0) := by
  have hce := pullback_condExp_ae_eq hX_meas hf hf_int
  refine (tendsto_l1_cesaro_shiftInvariantsCondExp hX hf hf_int).congr fun n ↦
    integral_congr_ae ?_
  filter_upwards [hce] with ω hω
  rw [hω]

end StationaryErgodicTheorem

section ErgodicProcessTheorem

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma shiftInvariantsCondExp_ae_eq_integral {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    (fun ω ↦ shiftInvariantsCondExp μ X f (fun k ↦ X k ω)) =ᵐ[μ]
      fun _ ↦ ∫ ω', f (X 0 ω') ∂μ := by
  have hpath := hX.isStationaryProcess.aemeasurable_path
  have hF_int := integrable_eval_zero_pathLaw hpath hf hf_int
  have hF_exp : ∫ x, f (x 0) ∂(TauCeti.Probability.pathLaw μ X) = ∫ ω', f (X 0 ω') ∂μ :=
    integral_map hpath (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable
  have hS : MeasurableSet
      {x : ℕ → α |
        shiftInvariantsCondExp μ X f x =
          ∫ y, f (y 0) ∂(TauCeti.Probability.pathLaw μ X)} :=
    measurableSet_eq_fun (measurable_shiftInvariantsCondExp μ X f) measurable_const
  have hce := hX.ergodic_shift.condExp_invariants_ae_eq_integral hF_int
  change ∀ᵐ x ∂(TauCeti.Probability.pathLaw μ X),
    shiftInvariantsCondExp μ X f x = ∫ y, f (y 0) ∂(TauCeti.Probability.pathLaw μ X) at hce
  rw [TauCeti.Probability.pathLaw_def] at hce
  filter_upwards [(ae_map_iff hpath hS).mp hce] with ω hω
  exact hω.trans hF_exp

/-- **Pointwise Ergodic Theorem for Ergodic Stochastic Processes.** On a probability space
`(Ω, μ)`, if `X : ℕ → Ω → α` is an ergodic process and `f : α → ℝ` is measurable with `f ∘ X 0`
integrable, then `n⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)` converges `μ`-almost everywhere to
`∫ ω', f (X 0 ω') ∂μ`. -/
theorem IsErgodicProcess.ae_tendsto_cesaro_integral {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)) atTop
        (𝓝 (∫ ω', f (X 0 ω') ∂μ)) := by
  filter_upwards [ae_tendsto_cesaro_shiftInvariantsCondExp hX.isStationaryProcess hf hf_int,
    shiftInvariantsCondExp_ae_eq_integral hX hf hf_int] with ω hω hce
  rwa [hce] at hω

/-- **$L^1$ Mean Ergodic Theorem for Ergodic Stochastic Processes.** On a probability space
`(Ω, μ)`, if `X : ℕ → Ω → α` is an ergodic process and `f : α → ℝ` is measurable with `f ∘ X 0`
integrable, then `n⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)` converges in $L^1(\mu)$ to
`∫ ω', f (X 0 ω') ∂μ`. -/
theorem IsErgodicProcess.tendsto_l1_cesaro_integral {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω,
          |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) - ∫ ω', f (X 0 ω') ∂μ| ∂μ)
      atTop (𝓝 0) := by
  have hce := shiftInvariantsCondExp_ae_eq_integral hX hf hf_int
  refine (tendsto_l1_cesaro_shiftInvariantsCondExp hX.isStationaryProcess hf hf_int).congr
    fun n ↦ integral_congr_ae ?_
  filter_upwards [hce] with ω hω
  rw [hω]

end ErgodicProcessTheorem

end ErgodicTheorems

section SeparationWitnesses

/-- On `(ℕ → Bool, Measure.infinitePi fun _ ↦ uniformBoolMeasure)`, the coordinate process
`fun n ω ↦ ω n` is ergodic. -/
theorem isErgodicProcess_coinFlip :
    IsErgodicProcess (fun n (ω : ℕ → Bool) ↦ ω n)
      (Measure.infinitePi fun _ ↦ uniformBoolMeasure) := by
  refine ⟨fun n ↦ (measurable_pi_apply n).aemeasurable, ?_⟩
  rw [TauCeti.Probability.pathLaw_coord]
  exact Measure.ergodic_shift_infinitePi_const uniformBoolMeasure

/-- The fair-coin coordinate process on `ℕ → Bool` is strictly stationary. -/
theorem isStationaryProcess_coinFlip :
    IsStationaryProcess (fun n (ω : ℕ → Bool) ↦ ω n)
      (Measure.infinitePi fun _ ↦ uniformBoolMeasure) :=
  isErgodicProcess_coinFlip.isStationaryProcess

/-- Under `uniformBoolMeasure` on `Bool`, the constant-trajectory process `fun _ b ↦ b` is
strictly stationary. -/
theorem isStationaryProcess_constBool :
    IsStationaryProcess (fun _ b ↦ b) uniformBoolMeasure := by
  simpa using isStationaryProcess_orbit (MeasurePreserving.id uniformBoolMeasure)
    (measurable_id : Measurable (id : Bool → Bool))

/-- Under `uniformBoolMeasure` on `Bool`, the constant-trajectory process `fun _ b ↦ b` is *not*
ergodic. -/
theorem not_isErgodicProcess_constBool :
    ¬ IsErgodicProcess (fun _ b ↦ b) uniformBoolMeasure := by
  intro herg
  let g : Bool → ℕ → Bool := fun b _ ↦ b
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_id
  let A : Set (ℕ → Bool) := (fun x : ℕ → Bool ↦ x 0) ⁻¹' {true}
  have hA : MeasurableSet A := measurable_pi_apply 0 (MeasurableSet.singleton true)
  let P : Measure (ℕ → Bool) := TauCeti.Probability.pathLaw uniformBoolMeasure (fun _ b ↦ b)
  have hae_eq : ∀ᵐ x ∂P, x 1 = x 0 := by
    rw [show P = uniformBoolMeasure.map g from TauCeti.Probability.pathLaw_def _ _]
    exact (ae_map_iff hg.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 0))).mpr
      (Eventually.of_forall fun _ ↦ rfl)
  have hae_inv : (TauCeti.Probability.shift Bool ⁻¹' A : Set (ℕ → Bool)) =ᵐ[P] A := by
    filter_upwards [hae_eq] with x hx; simp [A, hx]
  have hPA : P A = (2 : ℝ≥0∞)⁻¹ := by
    rw [show P = uniformBoolMeasure.map g from TauCeti.Probability.pathLaw_def _ _,
      Measure.map_apply hg hA, show g ⁻¹' A = {true} by ext b; simp [g, A],
      uniformBoolMeasure_singleton]
  have h01 := herg.ergodic_shift.prob_eq_zero_or_one hA.nullMeasurableSet hae_inv
  change P A = 0 ∨ P A = 1 at h01
  rw [hPA] at h01
  rcases h01 with h0 | h1
  · exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
  · have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 * 1 := congrArg (2 * ·) h1
    rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h2
    norm_num at h2

/-- Under any probability measure `μ` on any measurable space `Ω`, the deterministic transient
impulse `fun n _ ↦ decide (n = 0)` is *not* strictly stationary. -/
theorem not_isStationaryProcess_impulseBool {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ¬ IsStationaryProcess (fun n _ ↦ decide (n = 0)) μ := by
  intro hstat
  have hm := (hstat.identDistrib_coord 1).measure_mem_eq (MeasurableSet.singleton true)
  rw [show (fun _ : Ω ↦ decide ((1 : ℕ) = 0)) ⁻¹' ({true} : Set Bool) = ∅ by ext; simp,
    show (fun _ : Ω ↦ decide ((0 : ℕ) = 0)) ⁻¹' ({true} : Set Bool) = univ by ext; simp,
    measure_empty, measure_univ] at hm
  exact zero_ne_one hm

/-- Nontrivial positive witness: there exist a nontrivial probability space and a nontrivial
state space carrying an ergodic (hence strictly stationary) stochastic process. -/
theorem exists_nontrivial_isErgodicProcess :
    ∃ (μ : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool),
      Nontrivial (ℕ → Bool) ∧ Nontrivial Bool ∧
        IsProbabilityMeasure μ ∧ IsErgodicProcess X μ :=
  ⟨Measure.infinitePi fun _ ↦ uniformBoolMeasure, fun n ω ↦ ω n,
    inferInstance, inferInstance, inferInstance, isErgodicProcess_coinFlip⟩

/-- Nontrivial separation witness between strict stationarity and ergodicity: on the nontrivial
state space `Bool` under `uniformBoolMeasure`, there exists a strictly stationary process that is
not ergodic. -/
theorem exists_nontrivial_isStationaryProcess_and_not_isErgodicProcess :
    ∃ (μ : Measure Bool) (X : ℕ → Bool → Bool),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
        IsStationaryProcess X μ ∧ ¬ IsErgodicProcess X μ :=
  ⟨uniformBoolMeasure, fun _ b ↦ b, inferInstance, inferInstance,
    isStationaryProcess_constBool, not_isErgodicProcess_constBool⟩

/-- Nontrivial negative witness for strict stationarity: on the nontrivial probability space
`(Bool, uniformBoolMeasure)`, there exists a measurable process that is not strictly stationary. -/
theorem exists_nontrivial_not_isStationaryProcess :
    ∃ (μ : Measure Bool) (X : ℕ → Bool → Bool),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
        (∀ n, Measurable (X n)) ∧ ¬ IsStationaryProcess X μ :=
  ⟨uniformBoolMeasure, fun n _ ↦ decide (n = 0), inferInstance, inferInstance,
    fun _ ↦ measurable_const, not_isStationaryProcess_impulseBool uniformBoolMeasure⟩

end SeparationWitnesses

end ProbabilityTheory
