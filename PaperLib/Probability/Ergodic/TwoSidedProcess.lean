module

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import PaperLib.Probability.Ergodic.StationaryProcess

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import PaperLib.Dynamics.Ergodic.BilateralExtension
import PaperLib.Probability.Ergodic.ErgodicDecomposition
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Two-Sided Stationary and Ergodic Processes, Bilateral Completion, and Banach Ergodic Laws

This module develops discrete-time two-sided ($\mathbb{Z}$-indexed) strictly stationary and ergodic
stochastic processes via the canonical invertible shift on $E^{\mathbb{Z}}$, proves two-sided
Bernoulli-shift ergodicity and Rokhlin bilateral completion on standard Borel spaces, and derives
Banach-valued Bochner--Birkhoff Cesàro laws for ergodic processes together with negative-drift
upper bounds for extended subadditive cocycles.

## Main declarations

- `ProbabilityTheory.twoSidedShift`, `ProbabilityTheory.twoSidedPathLaw`,
  `ProbabilityTheory.twoSidedProcessShift`, `ProbabilityTheory.twoSidedSlidingFactor`: invertible
  shift on `ℤ → α`, path pushforward law, integer trajectory shift, and sliding-block factor.
- `ProbabilityTheory.IsTwoSidedStationaryProcess`, `ProbabilityTheory.IsTwoSidedErgodicProcess`:
  strict stationarity and ergodicity of `Z : ℤ → Ω → α` under `μ`, with integer translation,
  time-reversal (`reflect_sub`, `reflect`), and one-sided restrictions (`toOneSided`).
- `MeasureTheory.Measure.ergodic_twoSidedShift_infinitePi_const`,
  `ProbabilityTheory.isTwoSidedErgodicProcess_of_iIndepFun_identDistrib`: ergodicity of the
  two-sided Bernoulli shift and mutually independent identically distributed $\mathbb{Z}$-processes.
- `ProbabilityTheory.IsStationaryProcess.exists_isTwoSidedStationaryProcess_extension`,
  `ProbabilityTheory.IsErgodicProcess.exists_isTwoSidedErgodicProcess_extension`: Doob--Kolmogorov
  / Rokhlin bilateral natural completion on standard Borel state spaces.
- `ProbabilityTheory.IsErgodicProcess.ae_tendsto_bochner_cesaro_integral`,
  `ProbabilityTheory.IsErgodicProcess.ae_tendsto_bochner_cesaro_id`,
  `ProbabilityTheory.IsErgodicProcess.ae_tendsto_bochner_cesaro_Icc`,
  `ProbabilityTheory.IsTwoSidedErgodicProcess.ae_tendsto_bochner_cesaro_Icc`: Banach-valued strong
  law of large numbers for one-sided and two-sided ergodic processes.
- `Ergodic.exists_neg_bound_extendedSubadditiveLimit`,
  `Ergodic.exists_neg_bound_extendedSubadditiveLimit_of_integral_lt_zero`: negative-drift strict
  negativity upper bound for `MeasureTheory.extendedSubadditiveLimit`.
- `ProbabilityTheory.isTwoSidedErgodicProcess_coinFlip`,
  `ProbabilityTheory.isTwoSidedStationaryProcess_constBool`,
  `ProbabilityTheory.not_isTwoSidedErgodicProcess_constBool`,
  `ProbabilityTheory.exists_nontrivial_isTwoSidedErgodicProcess`: concrete witnesses on `Bool`.

## References

* László Györfi, Attila Lovas, Miklós Rásonyi, *On the strong stability of ergodic iterations*,
  arXiv:2304.04657 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section Shift

/-- The canonical invertible left shift `x ↦ (fun i ↦ x (i + 1))` on `ℤ → α`, bundled as a
measurable equivalence with inverse `x ↦ (fun i ↦ x (i - 1))`. -/
@[expose] def twoSidedShift (α : Type*) [MeasurableSpace α] : (ℤ → α) ≃ᵐ (ℤ → α) where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := funext fun i ↦ congrArg x (sub_add_cancel i 1)
  right_inv x := funext fun i ↦ congrArg x (add_sub_cancel_right i 1)
  measurable_toFun := Measurable.of_eval fun i ↦ measurable_pi_apply (i + 1)
  measurable_invFun := Measurable.of_eval fun i ↦ measurable_pi_apply (i - 1)

/-- Definitional expansion of `twoSidedShift` as a map `(ℤ → α) → (ℤ → α)`. -/
lemma twoSidedShift_def (α : Type*) [MeasurableSpace α] :
    (twoSidedShift α : (ℤ → α) → (ℤ → α)) = fun x i ↦ x (i + 1) := rfl

variable {α : Type*} [MeasurableSpace α]

@[simp, grind =]
lemma twoSidedShift_apply (x : ℤ → α) (i : ℤ) : twoSidedShift α x i = x (i + 1) := rfl

@[simp, grind =]
lemma twoSidedShift_symm_apply (x : ℤ → α) (i : ℤ) : (twoSidedShift α).symm x i = x (i - 1) := rfl

@[simp, grind =]
lemma twoSidedShift_iterate_apply (n : ℕ) (x : ℤ → α) (i : ℤ) :
    ((twoSidedShift α)^[n] x) i = x (i + n) := by
  induction n generalizing x i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, twoSidedShift_apply]; exact congrArg x (by omega)

@[simp, grind =]
lemma twoSidedShift_symm_iterate_apply (n : ℕ) (x : ℤ → α) (i : ℤ) :
    (((twoSidedShift α).symm)^[n] x) i = x (i - n) := by
  induction n generalizing x i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, twoSidedShift_symm_apply]; exact congrArg x (by omega)

end Shift

section ProcessShiftAndFactorDefs

/-- Integer-lag shifted trajectory of `Z : ℤ → Ω → α`, mapping `(ω, i)` to `Z (i + k) ω`. -/
@[expose] def twoSidedProcessShift {Ω α : Type*} (Z : ℤ → Ω → α) (k : ℤ) (ω : Ω) : ℤ → α :=
  fun i ↦ Z (i + k) ω

/-- Definitional expansion of `twoSidedProcessShift`. -/
lemma twoSidedProcessShift_def {Ω α : Type*} (Z : ℤ → Ω → α) (k : ℤ) :
    twoSidedProcessShift Z k = fun ω i ↦ Z (i + k) ω := rfl

@[simp, grind =]
lemma twoSidedProcessShift_apply {Ω α : Type*} (Z : ℤ → Ω → α) (k : ℤ) (ω : Ω) (i : ℤ) :
    twoSidedProcessShift Z k ω i = Z (i + k) ω := rfl

/-- The *two-sided sliding-block factor* of `Z : ℤ → Ω → α` induced by `Φ : (ℤ → α) → β`, given at
`(i, ω)` by `Φ (twoSidedProcessShift Z i ω)`. -/
@[expose] def twoSidedSlidingFactor {Ω α β : Type*} (Φ : (ℤ → α) → β) (Z : ℤ → Ω → α) :
    ℤ → Ω → β := fun i ω ↦ Φ (twoSidedProcessShift Z i ω)

/-- Definitional expansion of `twoSidedSlidingFactor`. -/
lemma twoSidedSlidingFactor_def {Ω α β : Type*} (Φ : (ℤ → α) → β) (Z : ℤ → Ω → α) :
    twoSidedSlidingFactor Φ Z = fun i ω ↦ Φ (twoSidedProcessShift Z i ω) := rfl

@[simp, grind =]
lemma twoSidedSlidingFactor_apply {Ω α β : Type*} (Φ : (ℤ → α) → β) (Z : ℤ → Ω → α)
    (i : ℤ) (ω : Ω) : twoSidedSlidingFactor Φ Z i ω = Φ (twoSidedProcessShift Z i ω) := rfl

end ProcessShiftAndFactorDefs

section StationaryAndErgodic

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Pushforward trajectory law of a two-sided process `Z : ℤ → Ω → α` on `ℤ → α` under `μ`. -/
@[expose] noncomputable def twoSidedPathLaw (μ : Measure Ω) (Z : ℤ → Ω → α) : Measure (ℤ → α) :=
  μ.map (fun ω i ↦ Z i ω)

/-- Definitional expansion of `twoSidedPathLaw`. -/
lemma twoSidedPathLaw_def (μ : Measure Ω) (Z : ℤ → Ω → α) :
    twoSidedPathLaw μ Z = μ.map (fun ω i ↦ Z i ω) := rfl

/-- `twoSidedPathLaw μ Z` is a finite measure whenever `μ` is finite. -/
instance instIsFiniteMeasureTwoSidedPathLaw (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℤ → Ω → α) :
    IsFiniteMeasure (twoSidedPathLaw μ Z) := by rw [twoSidedPathLaw_def]; infer_instance

/-- `twoSidedPathLaw μ Z` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureTwoSidedPathLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℤ → Ω → α) : IsProbabilityMeasure (twoSidedPathLaw μ Z) := by
  rw [twoSidedPathLaw_def]; infer_instance

/-- Coordinatewise `μ`-a.e. equal two-sided processes induce equal path laws. -/
theorem twoSidedPathLaw_congr {μ : Measure Ω} {Z W : ℤ → Ω → α} (h : ∀ i : ℤ, Z i =ᵐ[μ] W i) :
    twoSidedPathLaw μ Z = twoSidedPathLaw μ W := by
  rw [twoSidedPathLaw_def, twoSidedPathLaw_def]; refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.mpr h] with ω hω using funext hω

omit [MeasurableSpace Ω] in
/-- The two-sided path law of the coordinate process on `ℤ → α` under `ρ` equals `ρ`. -/
@[simp, grind =]
theorem twoSidedPathLaw_coord (ρ : Measure (ℤ → α)) :
    twoSidedPathLaw ρ (fun i (x : ℤ → α) ↦ x i) = ρ := by
  rw [twoSidedPathLaw_def]; exact Measure.map_id'

/-- A two-sided stochastic process `Z : ℤ → Ω → α` is *strictly stationary* under `μ` if every
coordinate `Z i` is `μ`-a.e. measurable and `twoSidedShift α` preserves `twoSidedPathLaw μ Z`. -/
@[expose] def IsTwoSidedStationaryProcess (Z : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  (∀ i : ℤ, AEMeasurable (Z i) μ) ∧
    MeasurePreserving (twoSidedShift α) (twoSidedPathLaw μ Z) (twoSidedPathLaw μ Z)

/-- Definitional expansion of `IsTwoSidedStationaryProcess`. -/
lemma isTwoSidedStationaryProcess_def (Z : ℤ → Ω → α) (μ : Measure Ω) :
    IsTwoSidedStationaryProcess Z μ =
      ((∀ i : ℤ, AEMeasurable (Z i) μ) ∧
        MeasurePreserving (twoSidedShift α) (twoSidedPathLaw μ Z) (twoSidedPathLaw μ Z)) := rfl

@[simp, grind =]
lemma isTwoSidedStationaryProcess_iff {Z : ℤ → Ω → α} {μ : Measure Ω} :
    IsTwoSidedStationaryProcess Z μ ↔
      (∀ i : ℤ, AEMeasurable (Z i) μ) ∧
        MeasurePreserving (twoSidedShift α) (twoSidedPathLaw μ Z) (twoSidedPathLaw μ Z) := Iff.rfl

/-- A two-sided stochastic process `Z : ℤ → Ω → α` is *ergodic* under `μ` if every coordinate `Z i`
is `μ`-a.e. measurable and `twoSidedShift α` is ergodic with respect to `twoSidedPathLaw μ Z`. -/
@[expose] def IsTwoSidedErgodicProcess (Z : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  (∀ i : ℤ, AEMeasurable (Z i) μ) ∧ Ergodic (twoSidedShift α) (twoSidedPathLaw μ Z)

/-- Definitional expansion of `IsTwoSidedErgodicProcess`. -/
lemma isTwoSidedErgodicProcess_def (Z : ℤ → Ω → α) (μ : Measure Ω) :
    IsTwoSidedErgodicProcess Z μ =
      ((∀ i : ℤ, AEMeasurable (Z i) μ) ∧ Ergodic (twoSidedShift α) (twoSidedPathLaw μ Z)) := rfl

@[simp, grind =]
lemma isTwoSidedErgodicProcess_iff {Z : ℤ → Ω → α} {μ : Measure Ω} :
    IsTwoSidedErgodicProcess Z μ ↔
      (∀ i : ℤ, AEMeasurable (Z i) μ) ∧ Ergodic (twoSidedShift α) (twoSidedPathLaw μ Z) := Iff.rfl

section ProjectionsAndSymmetry

variable {μ : Measure Ω} {Z W : ℤ → Ω → α}

/-- Coordinatewise `μ`-a.e. measurability of a two-sided strictly stationary process. -/
theorem IsTwoSidedStationaryProcess.aemeasurable (hZ : IsTwoSidedStationaryProcess Z μ) (i : ℤ) :
    AEMeasurable (Z i) μ := hZ.1 i

/-- Trajectory-map `μ`-a.e. measurability of a two-sided strictly stationary process. -/
theorem IsTwoSidedStationaryProcess.aemeasurable_path (hZ : IsTwoSidedStationaryProcess Z μ) :
    AEMeasurable (fun ω i ↦ Z i ω) μ := AEMeasurable.of_eval hZ.1

/-- Forward shift invariance of `twoSidedPathLaw μ Z`. -/
theorem IsTwoSidedStationaryProcess.measurePreserving_twoSidedShift
    (hZ : IsTwoSidedStationaryProcess Z μ) :
    MeasurePreserving (twoSidedShift α) (twoSidedPathLaw μ Z) (twoSidedPathLaw μ Z) := hZ.2

/-- Inverse shift invariance of `twoSidedPathLaw μ Z`. -/
theorem IsTwoSidedStationaryProcess.measurePreserving_twoSidedShift_symm
    (hZ : IsTwoSidedStationaryProcess Z μ) :
    MeasurePreserving (twoSidedShift α).symm (twoSidedPathLaw μ Z) (twoSidedPathLaw μ Z) :=
  hZ.2.symm (twoSidedShift α)

/-- Every forward iterate `(twoSidedShift α)^[n]` preserves `twoSidedPathLaw μ Z`. -/
theorem IsTwoSidedStationaryProcess.measurePreserving_twoSidedShift_iterate
    (hZ : IsTwoSidedStationaryProcess Z μ) (n : ℕ) :
    MeasurePreserving ((twoSidedShift α)^[n]) (twoSidedPathLaw μ Z) (twoSidedPathLaw μ Z) :=
  hZ.2.iterate n

/-- Every inverse iterate `((twoSidedShift α).symm)^[n]` preserves `twoSidedPathLaw μ Z`. -/
theorem IsTwoSidedStationaryProcess.measurePreserving_twoSidedShift_symm_iterate
    (hZ : IsTwoSidedStationaryProcess Z μ) (n : ℕ) :
    MeasurePreserving (((twoSidedShift α).symm)^[n]) (twoSidedPathLaw μ Z) (twoSidedPathLaw μ Z) :=
  hZ.measurePreserving_twoSidedShift_symm.iterate n

/-- Coordinatewise `μ`-a.e. measurability of a two-sided ergodic process. -/
theorem IsTwoSidedErgodicProcess.aemeasurable (hZ : IsTwoSidedErgodicProcess Z μ) (i : ℤ) :
    AEMeasurable (Z i) μ := hZ.1 i

/-- Trajectory-map `μ`-a.e. measurability of a two-sided ergodic process. -/
theorem IsTwoSidedErgodicProcess.aemeasurable_path (hZ : IsTwoSidedErgodicProcess Z μ) :
    AEMeasurable (fun ω i ↦ Z i ω) μ := AEMeasurable.of_eval hZ.1

/-- Ergodicity of `twoSidedShift α` on `twoSidedPathLaw μ Z`. -/
theorem IsTwoSidedErgodicProcess.ergodic_twoSidedShift (hZ : IsTwoSidedErgodicProcess Z μ) :
    Ergodic (twoSidedShift α) (twoSidedPathLaw μ Z) := hZ.2

/-- Ergodicity of `(twoSidedShift α).symm` on `twoSidedPathLaw μ Z`. -/
theorem IsTwoSidedErgodicProcess.ergodic_twoSidedShift_symm (hZ : IsTwoSidedErgodicProcess Z μ) :
    Ergodic (twoSidedShift α).symm (twoSidedPathLaw μ Z) := hZ.2.symm

/-- Every two-sided ergodic process is two-sided strictly stationary. -/
theorem IsTwoSidedErgodicProcess.isTwoSidedStationaryProcess (hZ : IsTwoSidedErgodicProcess Z μ) :
    IsTwoSidedStationaryProcess Z μ := ⟨hZ.1, hZ.2.toMeasurePreserving⟩

/-- Two-sided strict stationarity is invariant under coordinatewise `μ`-a.e. modification. -/
theorem IsTwoSidedStationaryProcess.congr_ae (hZ : IsTwoSidedStationaryProcess Z μ)
    (hZW : ∀ i : ℤ, Z i =ᵐ[μ] W i) : IsTwoSidedStationaryProcess W μ :=
  ⟨fun i ↦ (hZ.1 i).congr (hZW i), twoSidedPathLaw_congr hZW ▸ hZ.2⟩

/-- Coordinatewise `μ`-a.e. equal processes are simultaneously two-sided strictly stationary. -/
theorem isTwoSidedStationaryProcess_congr_ae (hZW : ∀ i : ℤ, Z i =ᵐ[μ] W i) :
    IsTwoSidedStationaryProcess Z μ ↔ IsTwoSidedStationaryProcess W μ :=
  ⟨fun h ↦ h.congr_ae hZW, fun h ↦ h.congr_ae fun i ↦ (hZW i).symm⟩

/-- Two-sided ergodicity is invariant under coordinatewise `μ`-a.e. modification. -/
theorem IsTwoSidedErgodicProcess.congr_ae (hZ : IsTwoSidedErgodicProcess Z μ)
    (hZW : ∀ i : ℤ, Z i =ᵐ[μ] W i) : IsTwoSidedErgodicProcess W μ :=
  ⟨fun i ↦ (hZ.1 i).congr (hZW i), twoSidedPathLaw_congr hZW ▸ hZ.2⟩

/-- Coordinatewise `μ`-a.e. equal processes are simultaneously two-sided ergodic. -/
theorem isTwoSidedErgodicProcess_congr_ae (hZW : ∀ i : ℤ, Z i =ᵐ[μ] W i) :
    IsTwoSidedErgodicProcess Z μ ↔ IsTwoSidedErgodicProcess W μ :=
  ⟨fun h ↦ h.congr_ae hZW, fun h ↦ h.congr_ae fun i ↦ (hZW i).symm⟩

/-- Every integer-lag shifted trajectory `twoSidedProcessShift Z k` (`k : ℤ`) of a two-sided
strictly stationary process has pushforward law `twoSidedPathLaw μ Z`. -/
theorem IsTwoSidedStationaryProcess.map_twoSidedProcessShift_eq
    (hZ : IsTwoSidedStationaryProcess Z μ) (k : ℤ) :
    μ.map (twoSidedProcessShift Z k) = twoSidedPathLaw μ Z := by
  cases k with
  | ofNat n =>
    have hcomp : twoSidedProcessShift Z (Int.ofNat n) =
        ((twoSidedShift α)^[n]) ∘ (fun ω i ↦ Z i ω) := by ext ω i; simp
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((twoSidedShift α).measurable.iterate n).aemeasurable hZ.aemeasurable_path,
      ← twoSidedPathLaw_def]
    exact (hZ.measurePreserving_twoSidedShift_iterate n).map_eq
  | negSucc m =>
    have hcomp : twoSidedProcessShift Z (Int.negSucc m) =
        (((twoSidedShift α).symm)^[m + 1]) ∘ (fun ω i ↦ Z i ω) := by
      ext ω i; simp only [Function.comp_apply, twoSidedProcessShift_apply,
        twoSidedShift_symm_iterate_apply]; exact congrArg (fun j ↦ Z j ω) (by omega)
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((twoSidedShift α).symm.measurable.iterate (m + 1)).aemeasurable hZ.aemeasurable_path,
      ← twoSidedPathLaw_def]
    exact (hZ.measurePreserving_twoSidedShift_symm_iterate (m + 1)).map_eq

/-- Integer time translation `i ↦ Z (i + k) ω` preserves `IsTwoSidedStationaryProcess`. -/
theorem IsTwoSidedStationaryProcess.shift_int (hZ : IsTwoSidedStationaryProcess Z μ) (k : ℤ) :
    IsTwoSidedStationaryProcess (fun i ω ↦ Z (i + k) ω) μ := by
  refine ⟨fun i ↦ hZ.aemeasurable (i + k), ?_⟩
  rw [twoSidedPathLaw_def, ← twoSidedProcessShift_def, hZ.map_twoSidedProcessShift_eq k]
  exact hZ.measurePreserving_twoSidedShift

/-- Integer time translation `i ↦ Z (i + k) ω` preserves `IsTwoSidedErgodicProcess`. -/
theorem IsTwoSidedErgodicProcess.shift_int (hZ : IsTwoSidedErgodicProcess Z μ) (k : ℤ) :
    IsTwoSidedErgodicProcess (fun i ω ↦ Z (i + k) ω) μ := by
  refine ⟨fun i ↦ hZ.aemeasurable (i + k), ?_⟩
  rw [twoSidedPathLaw_def, ← twoSidedProcessShift_def,
    hZ.isTwoSidedStationaryProcess.map_twoSidedProcessShift_eq k]
  exact hZ.ergodic_twoSidedShift

omit [MeasurableSpace Ω] in
private def twoSidedReflectEquiv (k : ℤ) : (ℤ → α) ≃ᵐ (ℤ → α) where
  toFun x i := x (k - i)
  invFun x i := x (k - i)
  left_inv x := funext fun i ↦ congrArg x (sub_sub_cancel k i)
  right_inv x := funext fun i ↦ congrArg x (sub_sub_cancel k i)
  measurable_toFun := Measurable.of_eval fun i ↦ measurable_pi_apply (k - i)
  measurable_invFun := Measurable.of_eval fun i ↦ measurable_pi_apply (k - i)

omit [MeasurableSpace Ω] in
private lemma twoSidedShift_eq_conj_reflect (k : ℤ) :
    (twoSidedShift α : (ℤ → α) → (ℤ → α)) =
      twoSidedReflectEquiv (α := α) k ∘ (twoSidedShift α).symm ∘
        (twoSidedReflectEquiv (α := α) k).symm := by
  ext x i; change x (i + 1) = x (k - ((k - i) - 1)); exact congrArg x (by omega)

private lemma twoSidedPathLaw_reflect_sub (hZ : AEMeasurable (fun ω i ↦ Z i ω) μ) (k : ℤ) :
    twoSidedPathLaw μ (fun i ω ↦ Z (k - i) ω) =
      (twoSidedPathLaw μ Z).map (twoSidedReflectEquiv (α := α) k) := by
  rw [twoSidedPathLaw_def, twoSidedPathLaw_def, AEMeasurable.map_map_of_aemeasurable
    (twoSidedReflectEquiv (α := α) k).measurable.aemeasurable hZ]; rfl

/-- Reflecting time around `k : ℤ` (`i ↦ Z (k - i) ω`) preserves `IsTwoSidedStationaryProcess`. -/
theorem IsTwoSidedStationaryProcess.reflect_sub (hZ : IsTwoSidedStationaryProcess Z μ) (k : ℤ) :
    IsTwoSidedStationaryProcess (fun i ω ↦ Z (k - i) ω) μ := by
  let R := twoSidedReflectEquiv (α := α) k
  have hR : MeasurePreserving R (twoSidedPathLaw μ Z) ((twoSidedPathLaw μ Z).map R) :=
    ⟨R.measurable, rfl⟩
  refine ⟨fun i ↦ hZ.aemeasurable (k - i), ?_⟩
  rw [twoSidedPathLaw_reflect_sub hZ.aemeasurable_path k, twoSidedShift_eq_conj_reflect k]
  exact (hR.comp hZ.measurePreserving_twoSidedShift_symm).comp (hR.symm R)

/-- Time reversal `i ↦ Z (-i) ω` preserves `IsTwoSidedStationaryProcess`. -/
theorem IsTwoSidedStationaryProcess.reflect (hZ : IsTwoSidedStationaryProcess Z μ) :
    IsTwoSidedStationaryProcess (fun i ω ↦ Z (-i) ω) μ := by
  simpa only [zero_sub] using hZ.reflect_sub 0

/-- Reflecting time around `k : ℤ` (`i ↦ Z (k - i) ω`) preserves `IsTwoSidedErgodicProcess`. -/
theorem IsTwoSidedErgodicProcess.reflect_sub (hZ : IsTwoSidedErgodicProcess Z μ) (k : ℤ) :
    IsTwoSidedErgodicProcess (fun i ω ↦ Z (k - i) ω) μ := by
  let R := twoSidedReflectEquiv (α := α) k
  have hR : MeasurePreserving R (twoSidedPathLaw μ Z) ((twoSidedPathLaw μ Z).map R) :=
    ⟨R.measurable, rfl⟩
  refine ⟨fun i ↦ hZ.aemeasurable (k - i), ?_⟩
  rw [twoSidedPathLaw_reflect_sub hZ.aemeasurable_path k, twoSidedShift_eq_conj_reflect k]
  exact hR.ergodic_conjugate_iff.mpr hZ.ergodic_twoSidedShift_symm

/-- Time reversal `i ↦ Z (-i) ω` preserves `IsTwoSidedErgodicProcess`. -/
theorem IsTwoSidedErgodicProcess.reflect (hZ : IsTwoSidedErgodicProcess Z μ) :
    IsTwoSidedErgodicProcess (fun i ω ↦ Z (-i) ω) μ := by
  simpa only [zero_sub] using hZ.reflect_sub 0

/-- All single-time coordinates `Z i` and `Z j` (`i, j : ℤ`) of a two-sided strictly stationary
process are identically distributed under `μ`. -/
theorem IsTwoSidedStationaryProcess.identDistrib_coord (hZ : IsTwoSidedStationaryProcess Z μ)
    (i j : ℤ) : IdentDistrib (Z i) (Z j) μ μ where
  aemeasurable_fst := hZ.aemeasurable i
  aemeasurable_snd := hZ.aemeasurable j
  map_eq := by
    have heval : ∀ k : ℤ, μ.map (Z k) = (twoSidedPathLaw μ Z).map (fun x : ℤ → α ↦ x 0) :=
      fun k ↦ by
        rw [← hZ.map_twoSidedProcessShift_eq k, twoSidedProcessShift_def,
          AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
            (AEMeasurable.of_eval fun m ↦ hZ.aemeasurable (m + k))]
        congr 1; ext ω; simp
    rw [heval i, heval j]

omit [MeasurableSpace Ω] in
private lemma measurable_nonnegProj : Measurable (fun (x : ℤ → α) (n : ℕ) ↦ x n) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (n : ℤ)

private lemma pathLaw_nonneg_eq_map_twoSidedPathLaw (hZ : AEMeasurable (fun ω i ↦ Z i ω) μ) :
    TauCeti.Probability.pathLaw μ (fun n : ℕ ↦ Z n) =
      (twoSidedPathLaw μ Z).map (fun (x : ℤ → α) (n : ℕ) ↦ x n) := by
  rw [TauCeti.Probability.pathLaw_def, twoSidedPathLaw_def,
    AEMeasurable.map_map_of_aemeasurable measurable_nonnegProj.aemeasurable hZ]; rfl

omit [MeasurableSpace Ω] in
private lemma semiconj_nonnegProj_twoSidedShift :
    Semiconj (fun (x : ℤ → α) (n : ℕ) ↦ x n) (twoSidedShift α) (TauCeti.Probability.shift α) := by
  intro x; ext n; simp [Nat.cast_add]

/-- Nonnegative-time restriction `n ↦ Z n` of a two-sided strictly stationary process is one-sided
strictly stationary. -/
theorem IsTwoSidedStationaryProcess.toOneSided_zero (hZ : IsTwoSidedStationaryProcess Z μ) :
    IsStationaryProcess (fun n : ℕ ↦ Z n) μ := by
  refine ⟨fun n ↦ hZ.aemeasurable n, ?_⟩
  rw [pathLaw_nonneg_eq_map_twoSidedPathLaw hZ.aemeasurable_path]
  exact (⟨measurable_nonnegProj, rfl⟩ : MeasurePreserving _ _ _).of_semiconj
    hZ.measurePreserving_twoSidedShift semiconj_nonnegProj_twoSidedShift
    TauCeti.Probability.measurable_shift

/-- Forward one-sided restriction `n ↦ Z (k + n)` (`k : ℤ`) of a two-sided strictly stationary
process is strictly stationary. -/
theorem IsTwoSidedStationaryProcess.toOneSided (hZ : IsTwoSidedStationaryProcess Z μ) (k : ℤ) :
    IsStationaryProcess (fun n : ℕ ↦ Z (k + n)) μ := by
  simpa only [add_comm _ k] using (hZ.shift_int k).toOneSided_zero

/-- Backward one-sided restriction `n ↦ Z (k - n)` (`k : ℤ`) of a two-sided strictly stationary
process is strictly stationary. -/
theorem IsTwoSidedStationaryProcess.toOneSided_sub (hZ : IsTwoSidedStationaryProcess Z μ) (k : ℤ) :
    IsStationaryProcess (fun n : ℕ ↦ Z (k - n)) μ := (hZ.reflect_sub k).toOneSided_zero

/-- Backward one-sided restriction `n ↦ Z (-n)` of a two-sided strictly stationary process is
strictly stationary. -/
theorem IsTwoSidedStationaryProcess.toOneSided_neg (hZ : IsTwoSidedStationaryProcess Z μ) :
    IsStationaryProcess (fun n : ℕ ↦ Z (-n)) μ := hZ.reflect.toOneSided_zero

/-- Nonnegative-time restriction `n ↦ Z n` of a two-sided ergodic process is one-sided ergodic. -/
theorem IsTwoSidedErgodicProcess.toOneSided_zero (hZ : IsTwoSidedErgodicProcess Z μ) :
    IsErgodicProcess (fun n : ℕ ↦ Z n) μ := by
  refine ⟨fun n ↦ hZ.aemeasurable n, ?_⟩
  rw [pathLaw_nonneg_eq_map_twoSidedPathLaw hZ.aemeasurable_path]
  exact (⟨measurable_nonnegProj, rfl⟩ : MeasurePreserving _ _ _).ergodic_of_ergodic_semiconj
    hZ.ergodic_twoSidedShift TauCeti.Probability.measurable_shift semiconj_nonnegProj_twoSidedShift

/-- Forward one-sided restriction `n ↦ Z (k + n)` (`k : ℤ`) of a two-sided ergodic process is
one-sided ergodic. -/
theorem IsTwoSidedErgodicProcess.toOneSided (hZ : IsTwoSidedErgodicProcess Z μ) (k : ℤ) :
    IsErgodicProcess (fun n : ℕ ↦ Z (k + n)) μ := by
  simpa only [add_comm _ k] using (hZ.shift_int k).toOneSided_zero

/-- Backward one-sided restriction `n ↦ Z (k - n)` (`k : ℤ`) of a two-sided ergodic process is
one-sided ergodic. -/
theorem IsTwoSidedErgodicProcess.toOneSided_sub (hZ : IsTwoSidedErgodicProcess Z μ) (k : ℤ) :
    IsErgodicProcess (fun n : ℕ ↦ Z (k - n)) μ := (hZ.reflect_sub k).toOneSided_zero

/-- Backward one-sided restriction `n ↦ Z (-n)` of a two-sided ergodic process is one-sided
ergodic. -/
theorem IsTwoSidedErgodicProcess.toOneSided_neg (hZ : IsTwoSidedErgodicProcess Z μ) :
    IsErgodicProcess (fun n : ℕ ↦ Z (-n)) μ := hZ.reflect.toOneSided_zero

end ProjectionsAndSymmetry

end StationaryAndErgodic

section MomentAndFactors

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Coordinate integrability of a two-sided strictly stationary normed-group-valued process is
invariant across `i, j : ℤ`. -/
theorem IsTwoSidedStationaryProcess.integrable_iff {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {Z : ℤ → Ω → E} (hZ : IsTwoSidedStationaryProcess Z μ)
    (i j : ℤ) : Integrable (Z i) μ ↔ Integrable (Z j) μ :=
  (hZ.identDistrib_coord i j).integrable_iff

/-- Bochner expectations of coordinates of a two-sided strictly stationary real-normed-space
process coincide across `i, j : ℤ`. -/
theorem IsTwoSidedStationaryProcess.integral_eq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] {Z : ℤ → Ω → E}
    (hZ : IsTwoSidedStationaryProcess Z μ) (i j : ℤ) : ∫ ω, Z i ω ∂μ = ∫ ω, Z j ω ∂μ :=
  (hZ.identDistrib_coord i j).integral_eq

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

omit [MeasurableSpace Ω] in
private lemma measurable_twoSidedFactorCode {Φ : (ℤ → α) → β} (hΦ : Measurable Φ) :
    Measurable (fun (x : ℤ → α) (i : ℤ) ↦ Φ (fun j ↦ x (j + i))) :=
  Measurable.of_eval fun i ↦ hΦ.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (j + i))

private lemma twoSidedPathLaw_twoSidedSlidingFactor_eq {Z : ℤ → Ω → α}
    (hZ : AEMeasurable (fun ω k ↦ Z k ω) μ) {Φ : (ℤ → α) → β} (hΦ : Measurable Φ) :
    twoSidedPathLaw μ (twoSidedSlidingFactor Φ Z) =
      (twoSidedPathLaw μ Z).map (fun (x : ℤ → α) (i : ℤ) ↦ Φ (fun j ↦ x (j + i))) := by
  rw [twoSidedPathLaw_def, twoSidedPathLaw_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_twoSidedFactorCode hΦ).aemeasurable hZ]; rfl

/-- Measurable two-sided sliding-block factor codings preserve `IsTwoSidedStationaryProcess`. -/
theorem IsTwoSidedStationaryProcess.twoSidedSlidingFactor {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) {Φ : (ℤ → α) → β} (hΦ : Measurable Φ) :
    IsTwoSidedStationaryProcess (ProbabilityTheory.twoSidedSlidingFactor Φ Z) μ := by
  let Ψ : (ℤ → α) → (ℤ → β) := fun x i ↦ Φ (fun j ↦ x (j + i))
  have hΨ : Measurable Ψ := measurable_twoSidedFactorCode hΦ
  refine ⟨fun i ↦ ((measurable_pi_apply i).comp hΨ).comp_aemeasurable hZ.aemeasurable_path, ?_⟩
  rw [twoSidedPathLaw_twoSidedSlidingFactor_eq hZ.aemeasurable_path hΦ]
  refine (⟨hΨ, rfl⟩ : MeasurePreserving Ψ _ _).of_semiconj hZ.measurePreserving_twoSidedShift
    (fun x ↦ ?_) (twoSidedShift β).measurable
  ext i; simp [Ψ, add_assoc]

/-- Measurable two-sided sliding-block factor codings preserve `IsTwoSidedErgodicProcess`. -/
theorem IsTwoSidedErgodicProcess.twoSidedSlidingFactor {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedErgodicProcess Z μ) {Φ : (ℤ → α) → β} (hΦ : Measurable Φ) :
    IsTwoSidedErgodicProcess (ProbabilityTheory.twoSidedSlidingFactor Φ Z) μ := by
  let Ψ : (ℤ → α) → (ℤ → β) := fun x i ↦ Φ (fun j ↦ x (j + i))
  refine ⟨(hZ.isTwoSidedStationaryProcess.twoSidedSlidingFactor hΦ).aemeasurable, ?_⟩
  rw [twoSidedPathLaw_twoSidedSlidingFactor_eq hZ.aemeasurable_path hΦ]
  refine (⟨measurable_twoSidedFactorCode hΦ, rfl⟩ : MeasurePreserving Ψ _ _
    ).ergodic_of_ergodic_semiconj hZ.ergodic_twoSidedShift (twoSidedShift β).measurable fun x ↦ ?_
  ext i; simp [Ψ, add_assoc]

/-- Instantaneous measurable codings `i ↦ φ (Z i ω)` preserve `IsTwoSidedStationaryProcess`. -/
theorem IsTwoSidedStationaryProcess.comp_measurable {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) {φ : α → β} (hφ : Measurable φ) :
    IsTwoSidedStationaryProcess (fun i ω ↦ φ (Z i ω)) μ := by
  have h := hZ.twoSidedSlidingFactor (hφ.comp (measurable_pi_apply 0))
  rwa [show ProbabilityTheory.twoSidedSlidingFactor (φ ∘ fun x : ℤ → α ↦ x 0) Z =
    fun i ω ↦ φ (Z i ω) by ext i ω; simp] at h

/-- Instantaneous measurable codings `i ↦ φ (Z i ω)` preserve `IsTwoSidedErgodicProcess`. -/
theorem IsTwoSidedErgodicProcess.comp_measurable {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedErgodicProcess Z μ) {φ : α → β} (hφ : Measurable φ) :
    IsTwoSidedErgodicProcess (fun i ω ↦ φ (Z i ω)) μ := by
  have h := hZ.twoSidedSlidingFactor (hφ.comp (measurable_pi_apply 0))
  rwa [show ProbabilityTheory.twoSidedSlidingFactor (φ ∘ fun x : ℤ → α ↦ x 0) Z =
    fun i ω ↦ φ (Z i ω) by ext i ω; simp] at h

end MomentAndFactors

end ProbabilityTheory

namespace MeasureTheory.Measure

open ProbabilityTheory

section TwoSidedBernoulli

private def addIntEmbedding (k : ℤ) : ℤ ↪ ℤ where
  toFun i := i + k
  inj' := add_left_injective k

private lemma exists_disjoint_translate_finset (s : Finset ℤ) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → Disjoint s (s.map (addIntEmbedding (k : ℤ))) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, fun _ _ ↦ Finset.disjoint_empty_left _⟩
  · refine ⟨(s.max' hs - s.min' hs).toNat + 1, fun k hk ↦ Finset.disjoint_left.mpr ?_⟩
    intro j hj hmap; rcases Finset.mem_map.mp hmap with ⟨i, hi, hij⟩
    change i + (k : ℤ) = j at hij; have := s.min'_le i hi; have := s.le_max' j hj; omega

variable {α : Type*} [MeasurableSpace α]

/-- **Ergodicity of independent shift-invariant two-sided path laws.** Any probability measure `m`
on `ℤ → α` preserved by `twoSidedShift α` under which the coordinate projections are mutually
independent is ergodic under `twoSidedShift α`. -/
theorem ergodic_twoSidedShift_of_iIndepFun (m : Measure (ℤ → α)) [IsProbabilityMeasure m]
    (hindep : iIndepFun (fun i (x : ℤ → α) ↦ x i) m)
    (hmp : MeasurePreserving (twoSidedShift α) m m) : Ergodic (twoSidedShift α) m := by
  have h𝒜 : IsSetAlgebra (measurableCylinders fun _ : ℤ ↦ α) :=
    ⟨empty_mem_measurableCylinders _, fun _ ↦ compl_mem_measurableCylinders,
      fun _ _ ↦ union_mem_measurableCylinders⟩
  rw [hmp.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜
    generateFrom_measurableCylinders]
  intro A hA; obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
  obtain ⟨N, hN⟩ := exists_disjoint_translate_finset s
  have hev : ∀ᶠ k : ℕ in atTop,
      m.real (cylinder s S ∩ (twoSidedShift α)^[k] ⁻¹' cylinder s S) =
        (m.real (cylinder s S)) ^ 2 := by
    filter_upwards [eventually_ge_atTop N] with k hk
    let sk : Finset ℤ := s.map (addIntEmbedding (k : ℤ))
    have hind_pair := hindep.indepFun_finset s sk (hN k hk) (fun i ↦ measurable_pi_apply i)
    let idxMap : s → sk := fun i ↦
      Subtype.mk (i.val + (k : ℤ)) (Finset.mem_map_of_mem (addIntEmbedding (k : ℤ)) i.property)
    let reidx : (∀ _ : sk, α) → (∀ _ : s, α) := fun y i ↦ y (idxMap i)
    have hind_gk : IndepFun s.restrict (reidx ∘ fun (x : ℤ → α) (j : sk) ↦ x j.val) m :=
      hind_pair.comp measurable_id (Measurable.of_eval fun i ↦ measurable_pi_apply (idxMap i))
    have hpre_eq : (twoSidedShift α)^[k] ⁻¹' cylinder s S =
        (reidx ∘ fun (x : ℤ → α) (j : sk) ↦ x j.val) ⁻¹' S := by
      ext x; simp [cylinder, Finset.restrict_def, reidx, idxMap]
    have hmul : m (cylinder s S ∩ (twoSidedShift α)^[k] ⁻¹' cylinder s S) =
        m (cylinder s S) * m ((twoSidedShift α)^[k] ⁻¹' cylinder s S) := by
      rw [hpre_eq]; exact hind_gk.measure_inter_preimage_eq_mul _ _ hS hS
    have hmp_k : m ((twoSidedShift α)^[k] ⁻¹' cylinder s S) = m (cylinder s S) :=
      (hmp.iterate k).measure_preimage hS.cylinder.nullMeasurableSet
    simp [measureReal_def, hmul, hmp_k, ENNReal.toReal_mul, sq]
  simpa only [smul_eq_mul] using (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).cesaro

/-- **The two-sided Bernoulli shift is ergodic.** For any probability measure `ν` on `α`,
`twoSidedShift α` is ergodic with respect to `Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem ergodic_twoSidedShift_infinitePi_const (ν : Measure α) [IsProbabilityMeasure ν] :
    Ergodic (twoSidedShift α) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
  ergodic_twoSidedShift_of_iIndepFun (Measure.infinitePi fun _ : ℤ ↦ ν)
    (iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id)
    ⟨(twoSidedShift α).measurable,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ ν) (add_left_injective 1)⟩

end TwoSidedBernoulli

end MeasureTheory.Measure

namespace ProbabilityTheory

section IIDAndBilateralExtension

/-- **Ergodicity of mutually independent identically distributed two-sided processes.** On a
probability space `(Ω, μ)`, any mutually independent family `Z : ℤ → Ω → α` whose coordinates are
identically distributed with `Z 0` is a two-sided ergodic process. -/
theorem isTwoSidedErgodicProcess_of_iIndepFun_identDistrib {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → α}
    (hindep : iIndepFun Z μ) (hident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) μ μ) :
    IsTwoSidedErgodicProcess Z μ := by
  have hZ_meas : ∀ i : ℤ, AEMeasurable (Z i) μ := fun i ↦ (hident i).aemeasurable_fst
  refine ⟨hZ_meas, ?_⟩
  have hlaw : twoSidedPathLaw μ Z = Measure.infinitePi (fun _ : ℤ ↦ μ.map (Z 0)) := by
    rw [twoSidedPathLaw_def, hindep.map_fun_eq_infinitePi_map₀' hZ_meas]
    congr 1; ext i : 1; exact (hident i).map_eq
  rw [hlaw]; exact Measure.ergodic_twoSidedShift_infinitePi_const (μ.map (Z 0))

private instance isProbabilityMeasure_oneSidedPathLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α) :
    IsProbabilityMeasure (TauCeti.Probability.pathLaw μ X) := by
  rw [TauCeti.Probability.pathLaw_def]; infer_instance

universe u
variable {Ω : Type*} {α : Type u} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private def bilateralToTwoSidedPath :
    BilateralExtension (TauCeti.Probability.shift α) → (ℤ → α) :=
  fun x i ↦ bilateralProj (TauCeti.Probability.shift α) i x 0

omit [StandardBorelSpace α] in
private lemma measurable_bilateralToTwoSidedPath :
    Measurable (bilateralToTwoSidedPath (α := α)) :=
  Measurable.of_eval fun i ↦
    (measurable_pi_apply 0).comp (measurable_bilateralProj (TauCeti.Probability.shift α) i)

private noncomputable def twoSidedExtensionLaw {X : ℕ → Ω → α} (hX : IsStationaryProcess X μ) :
    Measure (ℤ → α) :=
  (bilateralExtensionMeasure hX.measurePreserving_shift).map bilateralToTwoSidedPath

private instance instIsProbabilityMeasureTwoSidedExtensionLaw {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    IsProbabilityMeasure (twoSidedExtensionLaw hX) := by rw [twoSidedExtensionLaw]; infer_instance

private lemma pathLaw_toOneSided_twoSidedExtensionLaw {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    TauCeti.Probability.pathLaw (twoSidedExtensionLaw hX) (fun (n : ℕ) (x : ℤ → α) ↦ x n) =
      TauCeti.Probability.pathLaw μ X := by
  rw [TauCeti.Probability.pathLaw_def, twoSidedExtensionLaw,
    Measure.map_map (Measurable.of_eval fun n : ℕ ↦ measurable_pi_apply (n : ℤ))
      measurable_bilateralToTwoSidedPath]
  have hcomp : ((fun (x : ℤ → α) (n : ℕ) ↦ x n) ∘ bilateralToTwoSidedPath (α := α)) =
      bilateralProj (TauCeti.Probability.shift α) 0 := by
    ext y n; change (y.val (n : ℤ)) 0 = (y.val 0) n
    have hiter := bilateralExtension_iterate_val y 0 n
    rw [zero_add] at hiter; rw [← hiter, TauCeti.Probability.shift_iterate_apply, zero_add]
  rw [hcomp]; exact (measurePreserving_bilateralProj hX.measurePreserving_shift 0).map_eq

/-- **Bilateral natural completion of a one-sided stationary process (Doob--Kolmogorov / Rokhlin).**
Every one-sided strictly stationary process `X : ℕ → Ω → α` on a probability space `(Ω, μ)` with
standard Borel state space `α` admits a probability space `(Ω', μ')` and a two-sided strictly
stationary process `Z : ℤ → Ω' → α` satisfying
`TauCeti.Probability.pathLaw μ' (fun n : ℕ ↦ Z n) = TauCeti.Probability.pathLaw μ X`. -/
theorem IsStationaryProcess.exists_isTwoSidedStationaryProcess_extension {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (Z : ℤ → Ω' → α),
      IsTwoSidedStationaryProcess Z μ' ∧
        TauCeti.Probability.pathLaw μ' (fun n : ℕ ↦ Z n) = TauCeti.Probability.pathLaw μ X :=
  ⟨ℤ → α, inferInstance, twoSidedExtensionLaw hX, inferInstance, fun i x ↦ x i,
    ⟨fun i ↦ (measurable_pi_apply i).aemeasurable, by
      rw [twoSidedPathLaw_coord]
      exact (⟨measurable_bilateralToTwoSidedPath, rfl⟩ : MeasurePreserving _ _ _).of_semiconj
        (measurePreserving_bilateralShift hX.measurePreserving_shift) (fun _ ↦ rfl)
        (twoSidedShift α).measurable⟩,
    pathLaw_toOneSided_twoSidedExtensionLaw hX⟩

/-- **Bilateral natural completion of a one-sided ergodic process (Doob--Kolmogorov / Rokhlin).**
Every one-sided ergodic process `X : ℕ → Ω → α` on a probability space `(Ω, μ)` with standard Borel
state space `α` admits a probability space `(Ω', μ')` and a two-sided ergodic process
`Z : ℤ → Ω' → α` satisfying
`TauCeti.Probability.pathLaw μ' (fun n : ℕ ↦ Z n) = TauCeti.Probability.pathLaw μ X`. -/
theorem IsErgodicProcess.exists_isTwoSidedErgodicProcess_extension {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (Z : ℤ → Ω' → α),
      IsTwoSidedErgodicProcess Z μ' ∧
        TauCeti.Probability.pathLaw μ' (fun n : ℕ ↦ Z n) = TauCeti.Probability.pathLaw μ X :=
  ⟨ℤ → α, inferInstance, twoSidedExtensionLaw hX.isStationaryProcess, inferInstance,
    fun i x ↦ x i,
    ⟨fun i ↦ (measurable_pi_apply i).aemeasurable, by
      rw [twoSidedPathLaw_coord]
      exact (⟨measurable_bilateralToTwoSidedPath, rfl⟩ : MeasurePreserving _ _ _
        ).ergodic_of_ergodic_semiconj hX.ergodic_shift.bilateralShift (twoSidedShift α).measurable
        (fun _ ↦ rfl)⟩,
    pathLaw_toOneSided_twoSidedExtensionLaw hX.isStationaryProcess⟩

end IIDAndBilateralExtension

section BochnerErgodicProcesses

section PathLawIntegrability

variable {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
  [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]

private lemma aestronglyMeasurable_eval_zero_pathLaw {X : ℕ → Ω → α}
    (hpath : AEMeasurable (fun ω k ↦ X k ω) μ) {f : α → E} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    AEStronglyMeasurable (fun x : ℕ → α ↦ f (x 0)) (TauCeti.Probability.pathLaw μ X) := by
  have hF_meas : Measurable (fun x : ℕ → α ↦ f (x 0)) := hf.comp (measurable_pi_apply 0)
  obtain ⟨_, ⟨t, ht_sep, ht_ae⟩⟩ :=
    aestronglyMeasurable_iff_aemeasurable_separable.mp hf_int.aestronglyMeasurable
  refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨hF_meas.aemeasurable, closure t, ht_sep.closure, ?_⟩
  rw [TauCeti.Probability.pathLaw_def]
  exact (ae_map_iff hpath (hF_meas isClosed_closure.measurableSet)).mpr
    (ht_ae.mono fun _ hω ↦ subset_closure hω)

private lemma integrable_bochner_eval_zero_pathLaw {X : ℕ → Ω → α}
    (hpath : AEMeasurable (fun ω k ↦ X k ω) μ) {f : α → E} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    Integrable (fun x : ℕ → α ↦ f (x 0)) (TauCeti.Probability.pathLaw μ X) :=
  (integrable_map_measure (aestronglyMeasurable_eval_zero_pathLaw hpath hf hf_int) hpath).mpr
    hf_int

end PathLawIntegrability

variable {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E]

/-- **Banach-Valued Bochner--Birkhoff Pointwise Ergodic Theorem for Ergodic Processes.** On a
probability space `(Ω, μ)`, if `X : ℕ → Ω → α` is an ergodic process, `E` is a real Banach space
with its Borel `σ`-algebra, and `f : α → E` is measurable with `fun ω ↦ f (X 0 ω)`
Bochner-integrable, then `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (X k ω)` converges `μ`-a.e. to
`∫ ω', f (X 0 ω') ∂μ`. -/
theorem IsErgodicProcess.ae_tendsto_bochner_cesaro_integral [MeasurableSpace α] {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) {f : α → E} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (X k ω)) atTop
      (𝓝 (∫ ω', f (X 0 ω') ∂μ)) := by
  have hpath := hX.isStationaryProcess.aemeasurable_path
  have hF_exp : ∫ x, f (x 0) ∂(TauCeti.Probability.pathLaw μ X) = ∫ ω', f (X 0 ω') ∂μ :=
    integral_map hpath (aestronglyMeasurable_eval_zero_pathLaw hpath hf hf_int)
  have hae_path := hX.ergodic_shift.ae_tendsto_bochner_birkhoffAverage_integral
    (integrable_bochner_eval_zero_pathLaw hpath hf hf_int)
  rw [hF_exp, TauCeti.Probability.pathLaw_def] at hae_path
  filter_upwards [ae_of_ae_map hpath hae_path] with ω hω
  simpa only [birkhoffAverage, birkhoffSum, TauCeti.Probability.shift_iterate_apply, zero_add]
    using hω

/-- Identity specialization of `IsErgodicProcess.ae_tendsto_bochner_cesaro_integral` for a
Banach-valued ergodic process `X : ℕ → Ω → E` with `Integrable (X 0) μ`. -/
theorem IsErgodicProcess.ae_tendsto_bochner_cesaro_id {X : ℕ → Ω → E}
    (hX : IsErgodicProcess X μ) (hX0 : Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop
      (𝓝 (∫ ω', X 0 ω' ∂μ)) := hX.ae_tendsto_bochner_cesaro_integral measurable_id hX0

/-- $1$-indexed Cesàro strong law `(n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, X k ω → ∫ ω', X 0 ω' ∂μ`
`μ`-a.e. for a Banach-valued one-sided ergodic process `X : ℕ → Ω → E`. -/
theorem IsErgodicProcess.ae_tendsto_bochner_cesaro_Icc {X : ℕ → Ω → E}
    (hX : IsErgodicProcess X μ) (hX0 : Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, X k ω) atTop
      (𝓝 (∫ ω', X 0 ω' ∂μ)) := by
  let Y := ProbabilityTheory.slidingBlockFactor (fun x : ℕ → E ↦ x 1) X
  have hY : IsErgodicProcess Y μ := hX.slidingBlockFactor (measurable_pi_apply 1)
  have hY0 : Y 0 = X 1 := by ext ω; simp [Y]
  filter_upwards [hY.ae_tendsto_bochner_cesaro_id
    (hY0 ▸ (hX.isStationaryProcess.integrable_iff 1).mpr hX0)] with ω hω
  rw [hY0, hX.isStationaryProcess.integral_eq 1] at hω
  refine hω.congr fun n ↦ congrArg _ ?_
  let succEmb : ℕ ↪ ℕ := { toFun := (· + 1), inj' := add_left_injective 1 }
  have hIcc : Finset.Icc 1 n = (Finset.range n).map succEmb := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    exact ⟨fun ⟨h1, hn⟩ ↦ ⟨k - 1, by omega, by change (k - 1) + 1 = k; omega⟩,
      fun ⟨j, hj, hjk⟩ ↦ by change j + 1 = k at hjk; omega⟩
  rw [hIcc, Finset.sum_map]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Y, succEmb]

/-- Forward Cesàro strong law `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (Z k ω) → ∫ ω', f (Z 0 ω') ∂μ`
`μ`-a.e. for a two-sided ergodic process `Z : ℤ → Ω → α`. -/
theorem IsTwoSidedErgodicProcess.ae_tendsto_bochner_cesaro_integral [MeasurableSpace α]
    {Z : ℤ → Ω → α} (hZ : IsTwoSidedErgodicProcess Z μ) {f : α → E} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (Z 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (Z k ω)) atTop
      (𝓝 (∫ ω', f (Z 0 ω') ∂μ)) :=
  hZ.toOneSided_zero.ae_tendsto_bochner_cesaro_integral hf hf_int

/-- Identity forward Cesàro strong law for a Banach-valued two-sided ergodic process
`Z : ℤ → Ω → E`. -/
theorem IsTwoSidedErgodicProcess.ae_tendsto_bochner_cesaro_id {Z : ℤ → Ω → E}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hZ0 : Integrable (Z 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Z k ω) atTop
      (𝓝 (∫ ω', Z 0 ω' ∂μ)) := hZ.toOneSided_zero.ae_tendsto_bochner_cesaro_id hZ0

/-- $1$-indexed forward Cesàro strong law
`(n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, Z k ω → ∫ ω', Z 0 ω' ∂μ` `μ`-a.e. for a Banach-valued
two-sided ergodic process `Z : ℤ → Ω → E`. -/
theorem IsTwoSidedErgodicProcess.ae_tendsto_bochner_cesaro_Icc {Z : ℤ → Ω → E}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hZ0 : Integrable (Z 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, Z k ω) atTop
      (𝓝 (∫ ω', Z 0 ω' ∂μ)) := hZ.toOneSided_zero.ae_tendsto_bochner_cesaro_Icc hZ0

/-- $1$-indexed backward Cesàro strong law
`(n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, Z (-(k : ℤ)) ω → ∫ ω', Z 0 ω' ∂μ` `μ`-a.e. for a Banach-valued
two-sided ergodic process `Z : ℤ → Ω → E`. -/
theorem IsTwoSidedErgodicProcess.ae_tendsto_bochner_cesaro_neg_Icc {Z : ℤ → Ω → E}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hZ0 : Integrable (Z 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, Z (-(k : ℤ)) ω) atTop
      (𝓝 (∫ ω', Z 0 ω' ∂μ)) := by
  simpa only [Nat.cast_zero, neg_zero] using hZ.reflect.ae_tendsto_bochner_cesaro_Icc
    (by simpa only [neg_zero] using hZ0)

end BochnerErgodicProcesses

end ProbabilityTheory

namespace Ergodic

section NegativeDriftCollapse

private lemma toReal_max_coe_neg_eq_posPart_sub {x : EReal} (hx : x ≠ ⊤) {K : ℝ} (hK : 0 ≤ K) :
    (max x ((-K : ℝ) : EReal)).toReal =
      max x.toReal 0 - (min (-x).toENNReal (ENNReal.ofReal K)).toReal := by
  induction x with
  | bot => simp [ENNReal.toReal_ofReal hK]
  | coe r =>
    rw [← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe, EReal.toReal_coe,
      ← EReal.coe_neg, EReal.real_coe_toENNReal]
    rcases le_or_gt 0 r with hr | hr
    · rw [ENNReal.ofReal_of_nonpos (by linarith), min_eq_left (by positivity),
        ENNReal.toReal_zero, sub_zero, max_eq_left (by linarith), max_eq_left hr]
    · rw [max_eq_right hr.le, zero_sub]
      rcases le_or_gt (-K) r with hrK | hrK
      · rw [max_eq_left hrK, min_eq_left (ENNReal.ofReal_le_ofReal (by linarith)),
          ENNReal.toReal_ofReal (by linarith), neg_neg]
      · rw [max_eq_right hrK.le, min_eq_right (ENNReal.ofReal_le_ofReal (by linarith)),
          ENNReal.toReal_ofReal hK]
  | top => exact (hx rfl).elim

private lemma truncatedCocycle_zero_eq_posPart {Ω : Type*} {F : ℕ → Ω → EReal} {n : ℕ} {ω : Ω}
    (hnt : F n ω ≠ ⊤) : truncatedCocycle F 0 n ω = max (F n ω).toReal 0 := by
  simpa using toReal_max_coe_neg_eq_posPart_sub hnt le_rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {F : ℕ → Ω → EReal}

/-- **Negative-drift upper bound for extended subadditive limits.** On a probability space `(Ω, μ)`
with an ergodic map `T` and an extended subadditive cocycle `F` over `T`, if for some `n₀ ≥ 1`
`(∫⁻ ω, ENNReal.ofReal (max (F n₀ ω).toReal 0) ∂μ) < ∫⁻ ω, (-F n₀ ω).toENNReal ∂μ`, then there
exists `c < 0` in `ℝ` such that `extendedSubadditiveLimit T F μ ω ≤ (c : EReal)` `μ`-a.e. -/
theorem exists_neg_bound_extendedSubadditiveLimit (hT : Ergodic T μ)
    (hF : IsExtendedSubadditiveCocycle T F μ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hneg : (∫⁻ ω, ENNReal.ofReal (max (F n₀ ω).toReal 0) ∂μ) <
      ∫⁻ ω, (-F n₀ ω).toENNReal ∂μ) :
    ∃ c : ℝ, c < 0 ∧ ∀ᵐ ω ∂μ, extendedSubadditiveLimit T F μ ω ≤ (c : EReal) := by
  let u : ℕ → Ω → ℝ≥0∞ := fun M ω ↦
    min (-F n₀ ω).toENNReal (ENNReal.ofReal ((M : ℝ) * (n₀ : ℝ)))
  have hu_meas : ∀ M : ℕ, Measurable (u M) := fun M ↦
    (hF.measurable hn₀).neg.ereal_toENNReal.min measurable_const
  have hu_mono : Monotone u := fun M₁ M₂ hM ω ↦
    min_le_min_left _ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) (Nat.cast_nonneg n₀)))
  have hex_lt : ∀ r : ℝ, ∃ M : ℕ, r < (M : ℝ) * (n₀ : ℝ) := fun r ↦ by
    refine ⟨Nat.ceil r + 1, ?_⟩
    have hn₀_ge : (1 : ℝ) ≤ (n₀ : ℝ) := Nat.one_le_cast.mpr hn₀
    have hM_gt : r < ((Nat.ceil r + 1 : ℕ) : ℝ) := by have := Nat.le_ceil r; push_cast; linarith
    have hM_nn : 0 ≤ ((Nat.ceil r + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hu_sup : ∀ ω : Ω, (⨆ M : ℕ, u M ω) = (-F n₀ ω).toENNReal := fun ω ↦ by
    refine le_antisymm (iSup_le fun M ↦ min_le_left _ _) ?_
    by_cases htop : (-F n₀ ω).toENNReal = ⊤
    · rw [htop, le_iSup_iff]; intro b hb; rcases eq_top_or_lt_top b with rfl | hb_lt
      · exact le_rfl
      · obtain ⟨M, hM⟩ := hex_lt b.toReal
        have hlt : b < u M ω := by
          dsimp only [u]; rw [htop, min_top_left, ← ENNReal.ofReal_toReal hb_lt.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hM)).mpr hM
        exact (not_le_of_gt hlt (hb M)).elim
    · obtain ⟨M, hM⟩ := hex_lt (-F n₀ ω).toENNReal.toReal
      have hle : (-F n₀ ω).toENNReal ≤ ENNReal.ofReal ((M : ℝ) * (n₀ : ℝ)) := by
        rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hM.le
      exact le_iSup_of_le M (by dsimp only [u]; rw [min_eq_left hle])
  have hsup_lint : (⨆ M : ℕ, ∫⁻ ω, u M ω ∂μ) = ∫⁻ ω, (-F n₀ ω).toENNReal ∂μ := by
    rw [← lintegral_iSup hu_meas hu_mono]; exact lintegral_congr hu_sup
  rw [← hsup_lint, lt_iSup_iff] at hneg; obtain ⟨M₀, hM₀_lt⟩ := hneg
  have hpos_int : Integrable (fun ω ↦ max (F n₀ ω).toReal 0) μ :=
    ((hT.toMeasurePreserving.isSubadditiveCocycle_truncatedCocycle hF 0).integrable hn₀).congr
      (Eventually.of_forall fun ω ↦ truncatedCocycle_zero_eq_posPart (hF.ne_top hn₀ ω))
  have hpos_lint : ∫⁻ ω, ENNReal.ofReal (max (F n₀ ω).toReal 0) ∂μ =
      ENNReal.ofReal (∫ ω, max (F n₀ ω).toReal 0 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hpos_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
  have huM₀_ne_top : ∀ ω : Ω, u M₀ ω ≠ ⊤ := fun ω ↦
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have huM₀_int : Integrable (fun ω ↦ (u M₀ ω).toReal) μ := by
    refine Integrable.mono' (integrable_const ((M₀ : ℝ) * (n₀ : ℝ)))
      (hu_meas M₀).ennreal_toReal.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have huM₀_lint : ∫⁻ ω, u M₀ ω ∂μ = ENNReal.ofReal (∫ ω, (u M₀ ω).toReal ∂μ) :=
    (lintegral_congr fun ω ↦ (ENNReal.ofReal_toReal (huM₀_ne_top ω)).symm).trans
      (ofReal_integral_eq_lintegral_ofReal huM₀_int
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)).symm
  rw [hpos_lint, huM₀_lint] at hM₀_lt
  have hint_pos_lt : ∫ ω, max (F n₀ ω).toReal 0 ∂μ < ∫ ω, (u M₀ ω).toReal ∂μ := by
    by_contra! hle; exact not_le_of_gt hM₀_lt (ENNReal.ofReal_le_ofReal hle)
  have htrunc_eq : truncatedCocycle F M₀ n₀ =
      fun ω ↦ max (F n₀ ω).toReal 0 - (u M₀ ω).toReal := by
    ext ω; rw [truncatedCocycle_apply, show (-(M₀ : ℝ) * (n₀ : ℝ)) = -((M₀ : ℝ) * (n₀ : ℝ)) by ring]
    exact toReal_max_coe_neg_eq_posPart_sub (hF.ne_top hn₀ ω) (by positivity)
  have htrunc_int_neg : ∫ ω, truncatedCocycle F M₀ n₀ ω ∂μ < 0 := by
    rw [htrunc_eq, integral_sub hpos_int huM₀_int]; linarith
  let c : ℝ := subadditiveConstant (truncatedCocycle F M₀) μ
  have hcoc_M₀ := hT.toMeasurePreserving.isSubadditiveCocycle_truncatedCocycle hF M₀
  have hbdd_M₀ := hT.toMeasurePreserving.bddBelow_integral_div_truncatedCocycle hF M₀
  have hc_lt : c < 0 := (subadditiveConstant_le_integral_div hbdd_M₀ hn₀).trans_lt
    (div_neg_of_neg_of_pos htrunc_int_neg (Nat.cast_pos.mpr hn₀))
  refine ⟨c, hc_lt, ?_⟩
  filter_upwards [hT.subadditiveLimit_ae_eq_subadditiveConstant hcoc_M₀ hbdd_M₀] with ω hω
  exact (iInf_le (fun M : ℕ ↦ (subadditiveLimit T (truncatedCocycle F M) μ ω : EReal)) M₀).trans
    (by simp [hω, c])

/-- Integrable negative-expectation specialization of
`Ergodic.exists_neg_bound_extendedSubadditiveLimit`: if `F n₀ ω ≠ ⊥` `μ`-a.e.,
`fun ω ↦ (F n₀ ω).toReal` is `μ`-integrable, and `∫ ω, (F n₀ ω).toReal ∂μ < 0` (`n₀ ≥ 1`), then
`extendedSubadditiveLimit T F μ` is `μ`-a.e. bounded above by some `c < 0` in `ℝ`. -/
theorem exists_neg_bound_extendedSubadditiveLimit_of_integral_lt_zero
    (hT : Ergodic T μ) (hF : IsExtendedSubadditiveCocycle T F μ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hbot : ∀ᵐ ω ∂μ, F n₀ ω ≠ ⊥) (hint : Integrable (fun ω ↦ (F n₀ ω).toReal) μ)
    (hneg : ∫ ω, (F n₀ ω).toReal ∂μ < 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ᵐ ω ∂μ, extendedSubadditiveLimit T F μ ω ≤ (c : EReal) := by
  let gPos : Ω → ℝ := fun ω ↦ max (F n₀ ω).toReal 0
  let gNeg : Ω → ℝ := fun ω ↦ max (-(F n₀ ω).toReal) 0
  have hgPos_int : Integrable gPos μ := hint.pos_part
  have hgNeg_int : Integrable gNeg μ := hint.neg.pos_part
  have hsplit : (fun ω ↦ (F n₀ ω).toReal) = fun ω ↦ gPos ω - gNeg ω := by
    ext ω; dsimp [gPos, gNeg]; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hint_lt : ∫ ω, gPos ω ∂μ < ∫ ω, gNeg ω ∂μ := by
    rw [hsplit, integral_sub hgPos_int hgNeg_int] at hneg; linarith
  have hgNeg_pos : 0 < ∫ ω, gNeg ω ∂μ :=
    (integral_nonneg fun _ ↦ le_max_right _ _).trans_lt hint_lt
  refine hT.exists_neg_bound_extendedSubadditiveLimit hF hn₀ ?_
  have hneg_ae : (fun ω ↦ (-F n₀ ω).toENNReal) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (gNeg ω) := by
    filter_upwards [hbot] with ω hω_bot
    have h1 : (-F n₀ ω).toENNReal = ENNReal.ofReal (-(F n₀ ω).toReal) := by
      conv_lhs => rw [← EReal.coe_toReal (hF.ne_top hn₀ ω) hω_bot]
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [h1]; dsimp only [gNeg]
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by positivity)]
  rw [← ofReal_integral_eq_lintegral_ofReal hgPos_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _),
    lintegral_congr_ae hneg_ae,
    ← ofReal_integral_eq_lintegral_ofReal hgNeg_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff hgNeg_pos).mpr hint_lt

end NegativeDriftCollapse

end Ergodic

namespace ProbabilityTheory

section SeparationWitnesses

/-- On `(ℤ → Bool, Measure.infinitePi fun _ ↦ uniformBoolMeasure)`, the coordinate process
`fun i ω ↦ ω i` is two-sided ergodic. -/
theorem isTwoSidedErgodicProcess_coinFlip :
    IsTwoSidedErgodicProcess (fun i (ω : ℤ → Bool) ↦ ω i)
      (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) :=
  ⟨fun i ↦ (measurable_pi_apply i).aemeasurable, by
    rw [twoSidedPathLaw_coord]
    exact Measure.ergodic_twoSidedShift_infinitePi_const uniformBoolMeasure⟩

/-- The fair-coin coordinate process on `ℤ → Bool` is two-sided strictly stationary. -/
theorem isTwoSidedStationaryProcess_coinFlip :
    IsTwoSidedStationaryProcess (fun i (ω : ℤ → Bool) ↦ ω i)
      (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) :=
  isTwoSidedErgodicProcess_coinFlip.isTwoSidedStationaryProcess

/-- Under `uniformBoolMeasure` on `Bool`, the constant-trajectory process `fun _ b ↦ b` is
two-sided strictly stationary. -/
theorem isTwoSidedStationaryProcess_constBool :
    IsTwoSidedStationaryProcess (fun (_ : ℤ) (b : Bool) ↦ b) uniformBoolMeasure := by
  refine ⟨fun _ ↦ measurable_id.aemeasurable, (twoSidedShift Bool).measurable, ?_⟩
  rw [twoSidedPathLaw_def, Measure.map_map (twoSidedShift Bool).measurable
    (f := fun (b : Bool) (_ : ℤ) ↦ b) (Measurable.of_eval fun _ ↦ measurable_id)]; rfl

/-- Under `uniformBoolMeasure` on `Bool`, the constant-trajectory process `fun _ b ↦ b` is *not*
two-sided ergodic. -/
theorem not_isTwoSidedErgodicProcess_constBool :
    ¬ IsTwoSidedErgodicProcess (fun (_ : ℤ) (b : Bool) ↦ b) uniformBoolMeasure :=
  fun herg ↦ not_isErgodicProcess_constBool herg.toOneSided_zero

/-- Nontrivial positive witness for `IsTwoSidedErgodicProcess` on `(ℤ → Bool, Bool)`. -/
theorem exists_nontrivial_isTwoSidedErgodicProcess :
    ∃ (μ : Measure (ℤ → Bool)) (Z : ℤ → (ℤ → Bool) → Bool),
      Nontrivial (ℤ → Bool) ∧ Nontrivial Bool ∧
        IsProbabilityMeasure μ ∧ IsTwoSidedErgodicProcess Z μ :=
  ⟨Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure, fun i ω ↦ ω i,
    inferInstance, inferInstance, inferInstance, isTwoSidedErgodicProcess_coinFlip⟩

end SeparationWitnesses

end ProbabilityTheory
