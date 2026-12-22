module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Linear-Drift Optional Stopping, Waiting-Time Bounds, and Moment Inequalities

This module develops finite-infimum stability for supermartingales, bounded truncations
`MeasureTheory.minStoppingTime` of extended-natural stopping times, linear-drift optional stopping
and waiting-time expectation and tail bounds, one-step discrete martingale/supermartingale
constructors, Hölder and Cauchy–Schwarz integral inequalities, and the second-moment identity for
sums of pairwise uncorrelated square-integrable random variables.

## Main declarations

* `MeasureTheory.Supermartingale.inf`, `MeasureTheory.Martingale.supermartingale_inf`,
  `MeasureTheory.Supermartingale.finset_inf'`,
  `MeasureTheory.Martingale.supermartingale_finset_inf'`: binary and finite nonempty infima of
  supermartingales (and martingales).
* `MeasureTheory.minStoppingTime`: bounded truncation `(min (τ ω) (n : ℕ∞)).toNat` at horizon `n`,
  with `minStoppingTime_def`, `minStoppingTime_zero`, `minStoppingTime_of_le`,
  `minStoppingTime_of_ge`, `coe_minStoppingTime`, `minStoppingTime_le`, `minStoppingTime_mono`,
  `iSup_coe_minStoppingTime`, `stoppedValue_minStoppingTime`, `isStoppingTime_minStoppingTime`,
  `measurable_minStoppingTime`, `measurable_toENNReal_stoppingTime`, `integrable_minStoppingTime`.
* `MeasureTheory.Supermartingale.integrable_stoppedValue_minStoppingTime`,
  `MeasureTheory.Submartingale.integral_stoppedValue_min_ge`,
  `MeasureTheory.Supermartingale.integral_stoppedValue_min_le`,
  `MeasureTheory.Martingale.integral_stoppedValue_min_eq`: finite-horizon optional stopping.
* `MeasureTheory.lintegral_coe_minStoppingTime_eq`, `MeasureTheory.lintegral_stoppingTime_eq_iSup`,
  `MeasureTheory.Supermartingale.mul_integral_minStoppingTime_le`,
  `MeasureTheory.Supermartingale.integral_minStoppingTime_le`,
  `MeasureTheory.Supermartingale.lintegral_stoppingTime_le`,
  `MeasureTheory.Supermartingale.ae_lt_top_of_drift`,
  `MeasureTheory.Supermartingale.toReal_lintegral_stoppingTime_le`,
  `MeasureTheory.Supermartingale.tendsto_integral_minStoppingTime`,
  `MeasureTheory.tendsto_mul_measureReal_gt_of_lintegral_ne_top`,
  `MeasureTheory.Supermartingale.tendsto_mul_measureReal_gt_atTop`,
  `MeasureTheory.Supermartingale.tendsto_measureReal_gt_atTop`,
  `MeasureTheory.Martingale.tendsto_integral_minStoppingTime_of_tendsto_stoppedValue_zero`,
  `MeasureTheory.Martingale.toReal_lintegral_stoppingTime_eq_of_tendsto_stoppedValue_zero`:
  linear-drift waiting-time upper bounds, almost-sure finiteness, monotone convergence, strong tail
  decay `n * μ.real {n < τ} → 0`, and exact martingale waiting-time expectations.
* `MeasureTheory.martingale_of_step_average_eq`,
  `MeasureTheory.supermartingale_of_step_average_le`: uniform finite step-average
  martingale/supermartingale constructors.
* `MeasureTheory.integral_mul_le_sqrt_mul_sqrt_of_nonneg`,
  `MeasureTheory.integral_abs_mul_le_sqrt_mul_sqrt`,
  `MeasureTheory.integral_rpow_three_halves_mul_le_sqrt_mul_sqrt`,
  `MeasureTheory.integral_mul_le_rpow_three_halves_mul_cube`,
  `MeasureTheory.integral_mul_indicator_le_rpow_three_halves_mul_measureReal_rpow`,
  `MeasureTheory.integral_mul_indicator_le_sqrt_sq_mul_sqrt_measureReal`,
  `MeasureTheory.sq_mul_add_mul_sq_le_sqrt_two_mul_sqrt_mul_sqrt`,
  `MeasureTheory.integral_sq_mul_add_mul_sq_le_sqrt_two_mul_sqrt_mul_sqrt`: Cauchy–Schwarz and
  `(3/2, 3)`-Hölder expectation inequalities.
* `MeasureTheory.integral_sq_sum_sub_eq_of_uncorrelated`,
  `MeasureTheory.integral_sq_sum_eq_of_uncorrelated`: variance and second-moment identities for
  pairwise uncorrelated `L²` sums.

## References

* Ivan Matic, *Waiting Times for Ties in Random Competitions*, arXiv:2105.01310 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace MeasureTheory

/-! ### Finite infima of supermartingales -/

section SupermartingaleInf

variable {Ω ι E : Type*} [Preorder ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [HasSolidNorm E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  {ℱ : Filtration ι m0}

/-- The pointwise infimum `f ⊓ g` of two supermartingales is a supermartingale. -/
protected theorem Supermartingale.inf {f g : ι → Ω → E}
    (hf : Supermartingale f ℱ μ) (hg : Supermartingale g ℱ μ) :
    Supermartingale (f ⊓ g) ℱ μ := by
  have heq : -(f ⊓ g) = (-f) ⊔ (-g) := by ext i ω; exact neg_inf (f i ω) (g i ω)
  have hsub : Submartingale (-(f ⊓ g)) ℱ μ := heq ▸ hf.neg.sup hg.neg
  simpa only [neg_neg] using hsub.neg

/-- The pointwise infimum `f ⊓ g` of two martingales is a supermartingale. -/
theorem Martingale.supermartingale_inf {f g : ι → Ω → E}
    (hf : Martingale f ℱ μ) (hg : Martingale g ℱ μ) :
    Supermartingale (f ⊓ g) ℱ μ :=
  hf.supermartingale.inf hg.supermartingale

/-- The pointwise finite nonempty infimum of a family of supermartingales is a supermartingale. -/
theorem Supermartingale.finset_inf' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {M : α → ι → Ω → E} (hM : ∀ a ∈ s, Supermartingale (M a) ℱ μ) :
    Supermartingale (fun n ω ↦ s.inf' hs (fun a ↦ M a n ω)) ℱ μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.inf'_singleton] using hM a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have heq : (fun n ω ↦ (t.cons a hat).inf' (Finset.cons_nonempty hat) (fun b ↦ M b n ω)) =
        M a ⊓ (fun n ω ↦ t.inf' ht (fun b ↦ M b n ω)) := by
      ext n ω; exact Finset.inf'_cons (f := fun b ↦ M b n ω) ht
    rw [heq]
    exact (hM a (Finset.mem_cons_self a t)).inf (ih fun b hb ↦ hM b (Finset.mem_cons_of_mem hb))

/-- The pointwise finite nonempty infimum of a family of martingales is a supermartingale. -/
theorem Martingale.supermartingale_finset_inf' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {M : α → ι → Ω → E} (hM : ∀ a ∈ s, Martingale (M a) ℱ μ) :
    Supermartingale (fun n ω ↦ s.inf' hs (fun a ↦ M a n ω)) ℱ μ :=
  Supermartingale.finset_inf' hs fun a ha ↦ (hM a ha).supermartingale

end SupermartingaleInf

/-! ### Bounded truncations of discrete-time stopping times -/

section MinStoppingTime

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- The bounded truncation `min (τ ω) n` of an extended-natural random time `τ : Ω → ℕ∞` at
horizon `n : ℕ`, returned as a natural number via `ENat.toNat`. Since `min (τ ω) n ≤ n < ⊤`,
`ENat.toNat` never encounters `⊤`. -/
noncomputable def minStoppingTime (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) : ℕ :=
  (min (τ ω) (n : ℕ∞)).toNat

/-- Definitional unfolding of `MeasureTheory.minStoppingTime`. -/
theorem minStoppingTime_def (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    minStoppingTime τ n ω = (min (τ ω) (n : ℕ∞)).toNat :=
  rfl

@[simp, grind =]
theorem minStoppingTime_zero (τ : Ω → ℕ∞) (ω : Ω) :
    minStoppingTime τ 0 ω = 0 := by simp [minStoppingTime]

@[simp, grind =]
theorem coe_minStoppingTime (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    (minStoppingTime τ n ω : ℕ∞) = min (τ ω) (n : ℕ∞) := by
  unfold minStoppingTime
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right _ _))

theorem minStoppingTime_of_le {τ : Ω → ℕ∞} {n : ℕ} {ω : Ω} (h : τ ω ≤ (n : ℕ∞)) :
    minStoppingTime τ n ω = (τ ω).toNat := by rw [minStoppingTime, min_eq_left h]

theorem minStoppingTime_of_ge {τ : Ω → ℕ∞} {n : ℕ} {ω : Ω} (h : (n : ℕ∞) ≤ τ ω) :
    minStoppingTime τ n ω = n := by rw [minStoppingTime, min_eq_right h, ENat.toNat_natCast]

theorem minStoppingTime_le (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    minStoppingTime τ n ω ≤ n := by
  rw [← ENat.natCast_le_natCast, coe_minStoppingTime]; exact min_le_right _ _

theorem minStoppingTime_mono (τ : Ω → ℕ∞) (ω : Ω) :
    Monotone (fun n ↦ minStoppingTime τ n ω) := fun _ _ hmn ↦ by
  rw [← ENat.natCast_le_natCast, coe_minStoppingTime, coe_minStoppingTime]
  exact min_le_min le_rfl (ENat.natCast_le_natCast.mpr hmn)

theorem iSup_coe_minStoppingTime (τ : Ω → ℕ∞) (ω : Ω) :
    (⨆ n : ℕ, (minStoppingTime τ n ω : ℝ≥0∞)) = (τ ω : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    have hle : ((minStoppingTime τ n ω : ℕ∞) : ℝ≥0∞) ≤ (τ ω : ℝ≥0∞) :=
      ENat.toENNReal_mono (by rw [coe_minStoppingTime]; exact min_le_left _ _)
    simpa only [ENat.toENNReal_coe] using hle
  · cases hτ : τ ω with
    | top =>
      rw [ENat.toENNReal_top, top_le_iff, eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ha.ne
      have hmin : minStoppingTime τ n ω = n := by
        rw [minStoppingTime, hτ, min_eq_right le_top, ENat.toNat_natCast]
      exact hn.le.trans (le_iSup_of_le n (by simp [hmin]))
    | coe k =>
      have hmin : minStoppingTime τ k ω = k := by
        rw [minStoppingTime, hτ, min_self, ENat.toNat_natCast]
      exact le_iSup_of_le k (by simp [hmin])

@[simp]
theorem stoppedValue_minStoppingTime {β : Type*} (u : ℕ → Ω → β) (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    stoppedValue u (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω = u (minStoppingTime τ n ω) ω :=
  rfl

/-- The truncated random time `ω ↦ (minStoppingTime τ n ω : ℕ∞)` is a stopping time whenever `τ`
is a stopping time. -/
theorem isStoppingTime_minStoppingTime {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) := by
  have heq : (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) = fun ω ↦ min (τ ω) (n : ℕ∞) := by
    ext ω; exact coe_minStoppingTime τ n ω
  exact heq ▸ hτ.min_const n

/-- For a discrete-time stopping time `τ : Ω → ℕ∞` and horizon `n : ℕ`, the truncated time
`minStoppingTime τ n : Ω → ℕ` is measurable. -/
theorem measurable_minStoppingTime {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    Measurable (minStoppingTime τ n) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : minStoppingTime τ n ⁻¹' {k} = {ω | (minStoppingTime τ n ω : ℕ∞) = (k : ℕ∞)} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ENat.natCast_inj]
  rw [hpre]
  exact ℱ.le k _ ((isStoppingTime_minStoppingTime hτ n).measurableSet_eq_of_countable k)

/-- For a discrete-time stopping time `τ : Ω → ℕ∞`, the coercion `ω ↦ (τ ω : ℝ≥0∞)` is measurable.
-/
theorem measurable_toENNReal_stoppingTime {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun ω ↦ (τ ω : ℝ≥0∞)) := by
  have hsup : (fun ω ↦ (τ ω : ℝ≥0∞)) = fun ω ↦ ⨆ n : ℕ, (minStoppingTime τ n ω : ℝ≥0∞) := by
    ext ω; exact (iSup_coe_minStoppingTime τ ω).symm
  rw [hsup]
  exact Measurable.iSup fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp (measurable_minStoppingTime hτ n)

/-- On a finite measure space, the real-valued truncated stopping time
`ω ↦ (minStoppingTime τ n ω : ℝ)` is integrable. -/
theorem integrable_minStoppingTime [IsFiniteMeasure μ] {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (n : ℕ) :
    Integrable (fun ω ↦ (minStoppingTime τ n ω : ℝ)) μ := by
  refine Integrable.of_bound
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_minStoppingTime hτ n)).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast minStoppingTime_le τ n ω

/-- For a supermartingale `M` and stopping time `τ`, the stopped value at `minStoppingTime τ n` is
integrable. -/
theorem Supermartingale.integrable_stoppedValue_minStoppingTime {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    Integrable (stoppedValue M (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) μ :=
  integrable_stoppedValue ℕ (isStoppingTime_minStoppingTime hτ n) hM.integrable fun ω ↦ by
    rw [coe_minStoppingTime]; exact min_le_right _ _

/-- Finite-horizon optional stopping inequality for a discrete-time real submartingale at
`minStoppingTime τ n`: `∫ M 0 ∂μ ≤ ∫ stoppedValue M (minStoppingTime τ n) ∂μ`. -/
theorem Submartingale.integral_stoppedValue_min_ge [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ}
    (hM : Submartingale M ℱ μ) {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω, M 0 ω ∂μ ≤ ∫ ω, stoppedValue M (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ := by
  have h := hM.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ))
    (isStoppingTime_minStoppingTime hτ n) (fun _ ↦ bot_le)
    (fun ω ↦ by rw [coe_minStoppingTime]; exact min_le_right _ _)
  simpa only [stoppedValue_const] using h

/-- Finite-horizon optional stopping inequality for a discrete-time real supermartingale at
`minStoppingTime τ n`: `∫ stoppedValue M (minStoppingTime τ n) ∂μ ≤ ∫ M 0 ∂μ`. -/
theorem Supermartingale.integral_stoppedValue_min_le [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω, stoppedValue M (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
  have h := hM.neg.integral_stoppedValue_min_ge hτ n
  have hneg : stoppedValue (-M) (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) =
      -stoppedValue M (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) := by ext ω; rfl
  rw [hneg] at h
  simp only [Pi.neg_apply, integral_neg] at h
  linarith

/-- Finite-horizon optional stopping identity for a discrete-time real martingale at
`minStoppingTime τ n`: `∫ stoppedValue M (minStoppingTime τ n) ∂μ = ∫ M 0 ∂μ`. -/
theorem Martingale.integral_stoppedValue_min_eq [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω, stoppedValue M (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ = ∫ ω, M 0 ω ∂μ :=
  le_antisymm (hM.supermartingale.integral_stoppedValue_min_le hτ n)
    (hM.submartingale.integral_stoppedValue_min_ge hτ n)

end MinStoppingTime

/-! ### Linear-drift optional stopping, waiting-time bounds, and tail decay -/

section LinearDriftWaitingTime

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- Lebesgue integral of a truncated stopping time equals `ENNReal.ofReal` of its Bochner integral.
-/
theorem lintegral_coe_minStoppingTime_eq {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫⁻ ω, (minStoppingTime τ n ω : ℝ≥0∞) ∂μ =
      ENNReal.ofReal (∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_minStoppingTime hτ n)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_natCast]

/-- Monotone convergence formula for the Lebesgue integral of an extended-natural stopping time:
`∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ = ⨆ n, ENNReal.ofReal (∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ)`. -/
theorem lintegral_stoppingTime_eq_iSup {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ =
      ⨆ n : ℕ, ENNReal.ofReal (∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) := by
  have hmeas : ∀ n : ℕ, Measurable (fun ω ↦ (minStoppingTime τ n ω : ℝ≥0∞)) := fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp (measurable_minStoppingTime hτ n)
  have hmono : Monotone (fun n ω ↦ (minStoppingTime τ n ω : ℝ≥0∞)) := fun m n hmn ω ↦
    Nat.cast_le.mpr (minStoppingTime_mono τ ω hmn)
  calc ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ
      = ∫⁻ ω, ⨆ n : ℕ, (minStoppingTime τ n ω : ℝ≥0∞) ∂μ :=
        lintegral_congr fun ω ↦ (iSup_coe_minStoppingTime τ ω).symm
    _ = ⨆ n : ℕ, ∫⁻ ω, (minStoppingTime τ n ω : ℝ≥0∞) ∂μ :=
        lintegral_iSup hmeas hmono
    _ = ⨆ n : ℕ, ENNReal.ofReal (∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) := by
        simp_rw [lintegral_coe_minStoppingTime_eq hτ]

/-- **Linear-drift truncated expectation inequality**: if `M n ω = Y n ω + γ * n` is a
supermartingale, `τ` is a stopping time, and `stoppedValue Y (minStoppingTime τ n) ≥ 0` a.e.,
then `γ * ∫ (minStoppingTime τ n) ∂μ ≤ ∫ Y 0 ∂μ`. -/
theorem Supermartingale.mul_integral_minStoppingTime_le {Y : ℕ → Ω → ℝ} {γ : ℝ}
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) {n : ℕ}
    (hY : 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    γ * ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ ≤ ∫ ω, Y 0 ω ∂μ := by
  have host := hM.integral_stoppedValue_min_le hτ n
  have h0 : (fun ω ↦ Y 0 ω + γ * ((0 : ℕ) : ℝ)) = Y 0 := by
    ext ω
    simp
  rw [h0] at host
  have h_int_drift : Integrable (fun ω ↦ γ * (minStoppingTime τ n ω : ℝ)) μ :=
    (integrable_minStoppingTime hτ n).const_mul γ
  have h_int_M : Integrable
      (stoppedValue (fun k ω ↦ Y k ω + γ * (k : ℝ)) (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) μ :=
    hM.integrable_stoppedValue_minStoppingTime hτ n
  have h_le : (fun ω ↦ γ * (minStoppingTime τ n ω : ℝ)) ≤ᵐ[μ]
      stoppedValue (fun k ω ↦ Y k ω + γ * (k : ℝ)) (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) := by
    filter_upwards [hY] with ω hω
    simpa only [Pi.zero_apply, stoppedValue_minStoppingTime, le_add_iff_nonneg_left] using hω
  calc γ * ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ
      = ∫ ω, γ * (minStoppingTime τ n ω : ℝ) ∂μ := (integral_const_mul γ _).symm
    _ ≤ ∫ ω, stoppedValue (fun k ω ↦ Y k ω + γ * (k : ℝ))
          (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ :=
        integral_mono_ae h_int_drift h_int_M h_le
    _ ≤ ∫ ω, Y 0 ω ∂μ := host

/-- Divided form of `Supermartingale.mul_integral_minStoppingTime_le` for positive drift `γ > 0`:
`∫ (minStoppingTime τ n) ∂μ ≤ γ⁻¹ * ∫ Y 0 ∂μ`. -/
theorem Supermartingale.integral_minStoppingTime_le {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) {n : ℕ}
    (hY : 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ ≤ γ⁻¹ * ∫ ω, Y 0 ω ∂μ := by
  have h := hM.mul_integral_minStoppingTime_le hτ hY
  calc ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ
      = γ⁻¹ * (γ * ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) := by
        rw [inv_mul_cancel_left₀ hγ.ne']
    _ ≤ γ⁻¹ * ∫ ω, Y 0 ω ∂μ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hγ.le)

/-- **Linear-drift Lebesgue waiting-time bound**: if `Y n ω + γ * n` is a supermartingale with
`γ > 0` and `Y` is a.e. nonnegative at every truncated stopping time `minStoppingTime τ n`, then
`∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (γ⁻¹ * ∫ ω, Y 0 ω ∂μ)`. -/
theorem Supermartingale.lintegral_stoppingTime_le {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hY : ∀ n, 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (γ⁻¹ * ∫ ω, Y 0 ω ∂μ) := by
  rw [lintegral_stoppingTime_eq_iSup hτ]
  exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hM.integral_minStoppingTime_le hγ hτ (hY n))

/-- Under a positive linear-drift supermartingale with a.e. nonnegative stopped values, the
stopping time `τ` is almost surely finite (`∀ᵐ ω ∂μ, τ ω < ⊤`). -/
theorem Supermartingale.ae_lt_top_of_drift {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hY : ∀ n, 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    ∀ᵐ ω ∂μ, τ ω < ⊤ := by
  have hfin : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≠ ⊤ :=
    ((hM.lintegral_stoppingTime_le hγ hτ hY).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_lt_top (measurable_toENNReal_stoppingTime hτ) hfin] with ω hω
  exact ENat.toENNReal_lt_top.mp hω

/-- Real-valued linear-drift waiting-time bound:
`(∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ).toReal ≤ γ⁻¹ * ∫ ω, Y 0 ω ∂μ`. -/
theorem Supermartingale.toReal_lintegral_stoppingTime_le {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hY : ∀ n, 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ).toReal ≤ γ⁻¹ * ∫ ω, Y 0 ω ∂μ := by
  have hbound := hM.lintegral_stoppingTime_le hγ hτ hY
  have h0_nn : 0 ≤ γ⁻¹ * ∫ ω, Y 0 ω ∂μ :=
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _).trans (hM.integral_minStoppingTime_le hγ hτ (hY 0))
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal h0_nn] at hto

/-- Monotone convergence of truncated stopping-time expectations under a positive linear-drift
supermartingale: `∫ (minStoppingTime τ n) ∂μ → (∫⁻ τ ∂μ).toReal` as `n → ∞`. -/
theorem Supermartingale.tendsto_integral_minStoppingTime {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hY : ∀ n, 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ)
      atTop (𝓝 (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ).toReal) := by
  have hfin : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≠ ⊤ :=
    ((hM.lintegral_stoppingTime_le hγ hτ hY).trans_lt ENNReal.ofReal_lt_top).ne
  have hmono : Monotone (fun n : ℕ ↦ ENNReal.ofReal (∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ)) := by
    intro m n hmn
    refine ENNReal.ofReal_le_ofReal (integral_mono (integrable_minStoppingTime hτ m)
      (integrable_minStoppingTime hτ n) fun ω ↦ ?_)
    exact Nat.cast_le.mpr (minStoppingTime_mono τ ω hmn)
  have htend_enn :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ))
        atTop (𝓝 (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ)) := by
    rw [lintegral_stoppingTime_eq_iSup hτ]
    exact tendsto_atTop_iSup hmono
  have htend_real := (ENNReal.continuousAt_toReal hfin).tendsto.comp htend_enn
  refine htend_real.congr fun n ↦ ?_
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)

/-- Strong tail decay for an integrable extended-natural stopping time: if
`∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≠ ⊤`, then `n * μ.real {ω | (n : ℕ∞) < τ ω} → 0` as `n → ∞`. -/
theorem tendsto_mul_measureReal_gt_of_lintegral_ne_top {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hfin : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | (n : ℕ∞) < τ ω}) atTop (𝓝 0) := by
  have hmeas_enn : Measurable (fun ω ↦ (τ ω : ℝ≥0∞)) := measurable_toENNReal_stoppingTime hτ
  have hae_lt : ∀ᵐ ω ∂μ, (τ ω : ℝ≥0∞) < ⊤ := ae_lt_top hmeas_enn hfin
  let f : Ω → ℝ := fun ω ↦ (τ ω : ℝ≥0∞).toReal
  have hf_meas : Measurable f := hmeas_enn.ennreal_toReal
  have hf_int : Integrable f μ := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖f ω‖ₑ ∂μ) = ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_lt] with ω hω
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
    rw [heq]
    exact lt_top_iff_ne_top.mpr hfin
  have hset_meas : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < τ ω} := fun n ↦ by
    have hcompl : {ω | (n : ℕ∞) < τ ω} = {ω | τ ω ≤ (n : ℕ∞)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hcompl]
    exact (ℱ.le n _ (hτ n)).compl
  have htend_ind :
      Tendsto (fun n : ℕ ↦ ∫ ω, {ω' | (n : ℕ∞) < τ ω'}.indicator f ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
      (fun n ↦ hf_int.aestronglyMeasurable.indicator (hset_meas n)) hf_int.norm
      (fun _ ↦ ae_of_all μ fun ω ↦ norm_indicator_le_norm_self f ω) ?_
    filter_upwards [hae_lt] with ω hω
    have hτ_lt : τ ω < ⊤ := ENat.toENNReal_lt_top.mp hω
    lift τ ω to ℕ using hτ_lt.ne with k hk
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ ?_
    have hnot : ω ∉ {ω' | (n : ℕ∞) < τ ω'} := by
      simp only [Set.mem_ofPred_eq, not_lt, ← hk, ENat.natCast_le_natCast]
      exact hn
    rw [Set.indicator_of_notMem hnot]
  refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) (fun n ↦ ?_)
    htend_ind
  have h1 : (n : ℝ) * μ.real {ω | (n : ℕ∞) < τ ω} =
      ∫ ω, {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ (n : ℝ)) ω ∂μ := by
    rw [integral_indicator_const _ (hset_meas n), smul_eq_mul, mul_comm]
  rw [h1]
  refine integral_mono_ae ((integrable_const (n : ℝ)).indicator (hset_meas n))
    (hf_int.indicator (hset_meas n)) ?_
  filter_upwards [hae_lt] with ω hω
  by_cases hmem : ω ∈ {ω' | (n : ℕ∞) < τ ω'}
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    have hlt : (n : ℝ≥0∞) < (τ ω : ℝ≥0∞) := ENat.toENNReal_lt.mpr hmem
    have hle : (n : ℝ) ≤ (τ ω : ℝ≥0∞).toReal := by
      simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hω.ne hlt.le
    exact hle
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

/-- Tail probability decay under a positive linear-drift supermartingale:
`n * μ.real {ω | (n : ℕ∞) < τ ω} → 0` as `n → ∞`. -/
theorem Supermartingale.tendsto_mul_measureReal_gt_atTop {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hY : ∀ n, 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | (n : ℕ∞) < τ ω}) atTop (𝓝 0) :=
  tendsto_mul_measureReal_gt_of_lintegral_ne_top hτ
    ((hM.lintegral_stoppingTime_le hγ hτ hY).trans_lt ENNReal.ofReal_lt_top).ne

/-- Tail probability decay `μ.real {ω | (n : ℕ∞) < τ ω} → 0` under a positive linear-drift
supermartingale. -/
theorem Supermartingale.tendsto_measureReal_gt_atTop {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Supermartingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hY : ∀ n, 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | (n : ℕ∞) < τ ω}) atTop (𝓝 0) := by
  have hmul := hM.tendsto_mul_measureReal_gt_atTop hγ hτ hY
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmul
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [measureReal_nonneg (μ := μ) (s := {ω | (n : ℕ∞) < τ ω})]

/-- **Exact truncated waiting-time limit for a linear-drift martingale**: if `Y n ω + γ * n` is a
martingale with `γ > 0` and `∫ stoppedValue Y (minStoppingTime τ n) ∂μ → 0`, then
`∫ (minStoppingTime τ n) ∂μ → γ⁻¹ * ∫ Y 0 ∂μ`. -/
theorem Martingale.tendsto_integral_minStoppingTime_of_tendsto_stoppedValue_zero
    {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Martingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hlim : Tendsto
      (fun n : ℕ ↦ ∫ ω, stoppedValue Y (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ)
      atTop (𝓝 (γ⁻¹ * ∫ ω, Y 0 ω ∂μ)) := by
  have heq : ∀ n : ℕ, ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ =
      γ⁻¹ * (∫ ω, Y 0 ω ∂μ -
        ∫ ω, stoppedValue Y (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ) := by
    intro n
    have host := hM.integral_stoppedValue_min_eq hτ n
    have h0 : (fun ω ↦ Y 0 ω + γ * ((0 : ℕ) : ℝ)) = Y 0 := by
      ext ω
      simp
    rw [h0] at host
    have h_int_drift : Integrable (fun ω ↦ γ * (minStoppingTime τ n ω : ℝ)) μ :=
      (integrable_minStoppingTime hτ n).const_mul γ
    have h_int_M : Integrable
        (stoppedValue (fun k ω ↦ Y k ω + γ * (k : ℝ))
          (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) μ :=
      hM.supermartingale.integrable_stoppedValue_minStoppingTime hτ n
    have h_int_Y : Integrable
        (stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞))) μ := by
      have hsub : stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) =
          stoppedValue (fun k ω ↦ Y k ω + γ * (k : ℝ))
            (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) -
          fun ω ↦ γ * (minStoppingTime τ n ω : ℝ) := by
        ext ω
        simp only [stoppedValue_minStoppingTime, Pi.sub_apply, add_sub_cancel_right]
      rw [hsub]
      exact h_int_M.sub h_int_drift
    have h_add :
        ∫ ω, stoppedValue (fun k ω ↦ Y k ω + γ * (k : ℝ))
            (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ =
          ∫ ω, stoppedValue Y (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ +
            γ * ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ := by
      have hpt : (fun ω ↦ stoppedValue (fun k ω ↦ Y k ω + γ * (k : ℝ))
            (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω) =
          fun ω ↦ stoppedValue Y (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω +
            γ * (minStoppingTime τ n ω : ℝ) := by
        ext ω
        rfl
      rw [hpt, integral_add h_int_Y h_int_drift, integral_const_mul]
    rw [h_add] at host
    have hsub_eq : γ * ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ =
        ∫ ω, Y 0 ω ∂μ -
          ∫ ω, stoppedValue Y (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ := by
      linarith
    rw [← hsub_eq, inv_mul_cancel_left₀ hγ.ne']
  simp_rw [heq]
  have hsub : Tendsto
      (fun n : ℕ ↦ ∫ ω, Y 0 ω ∂μ -
        ∫ ω, stoppedValue Y (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ)
      atTop (𝓝 (∫ ω, Y 0 ω ∂μ - 0)) :=
    tendsto_const_nhds.sub hlim
  simpa only [sub_zero] using hsub.const_mul γ⁻¹

/-- **Exact expected waiting time for a linear-drift martingale**: if `Y n ω + γ * n` is a
martingale with `γ > 0`, `stoppedValue Y (minStoppingTime τ n) ≥ 0` a.e. for all `n`, and
`∫ stoppedValue Y (minStoppingTime τ n) ∂μ → 0`, then
`(∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ).toReal = γ⁻¹ * ∫ ω, Y 0 ω ∂μ`. -/
theorem Martingale.toReal_lintegral_stoppingTime_eq_of_tendsto_stoppedValue_zero
    {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : Martingale (fun n ω ↦ Y n ω + γ * (n : ℝ)) ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ)
    (hY : ∀ n, 0 ≤ᵐ[μ] stoppedValue Y (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)))
    (hlim : Tendsto
      (fun n : ℕ ↦ ∫ ω, stoppedValue Y (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ)
      atTop (𝓝 0)) :
    (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ).toReal = γ⁻¹ * ∫ ω, Y 0 ω ∂μ :=
  tendsto_nhds_unique (hM.supermartingale.tendsto_integral_minStoppingTime hγ hτ hY)
    (hM.tendsto_integral_minStoppingTime_of_tendsto_stoppedValue_zero hγ hτ hlim)

end LinearDriftWaitingTime

/-! ### Uniform finite step-average martingale and supermartingale constructors -/

section DiscreteStepConstructors

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- Uniform finite step-average martingale constructor for a state-valued process `S : ℕ → Ω → V`
and time-dependent observable `f : ℕ → V → ℝ`: if the conditional expectation of
`f (n + 1) (S (n + 1) ω)` given `ℱ n` equals the uniform average over `m` transitions
`S n ω + ξ k` and that average equals `f n (S n ω)`, then `n ↦ f n (S n ·)` is a martingale. -/
theorem martingale_of_step_average_eq {V : Type*} [Add V] {m : ℕ} {S : ℕ → Ω → V}
    {ξ : Fin m → V} {f : ℕ → V → ℝ}
    (hadp : StronglyAdapted ℱ (fun n ω ↦ f n (S n ω)))
    (hint : ∀ n, Integrable (fun ω ↦ f n (S n ω)) μ)
    (hcond : ∀ n, μ[fun ω ↦ f (n + 1) (S (n + 1) ω) | ℱ n] =ᵐ[μ]
      fun ω ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, f (n + 1) (S n ω + ξ k))
    (hstep : ∀ n x, (m : ℝ)⁻¹ * ∑ k : Fin m, f (n + 1) (x + ξ k) = f n x) :
    Martingale (fun n ω ↦ f n (S n ω)) ℱ μ :=
  martingale_nat hadp hint fun n ↦
    ((hcond n).trans (Eventually.of_forall fun ω ↦ hstep n (S n ω))).symm

/-- Uniform finite step-average supermartingale constructor for a state-valued process
`S : ℕ → Ω → V` and time-dependent observable `f : ℕ → V → ℝ`. -/
theorem supermartingale_of_step_average_le {V : Type*} [Add V] {m : ℕ} {S : ℕ → Ω → V}
    {ξ : Fin m → V} {f : ℕ → V → ℝ}
    (hadp : StronglyAdapted ℱ (fun n ω ↦ f n (S n ω)))
    (hint : ∀ n, Integrable (fun ω ↦ f n (S n ω)) μ)
    (hcond : ∀ n, μ[fun ω ↦ f (n + 1) (S (n + 1) ω) | ℱ n] =ᵐ[μ]
      fun ω ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, f (n + 1) (S n ω + ξ k))
    (hstep : ∀ n x, (m : ℝ)⁻¹ * ∑ k : Fin m, f (n + 1) (x + ξ k) ≤ f n x) :
    Supermartingale (fun n ω ↦ f n (S n ω)) ℱ μ :=
  supermartingale_nat hadp hint fun n ↦ by
    filter_upwards [hcond n] with ω hω
    exact hω.le.trans (hstep n (S n ω))

end DiscreteStepConstructors

/-! ### Cauchy–Schwarz and `(3/2, 3)`-Hölder moment inequalities -/

section MomentInequalities

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Cauchy–Schwarz inequality for nonnegative `L²` functions**:
`∫ f * g ∂μ ≤ √(∫ f^2 ∂μ) * √(∫ g^2 ∂μ)`. -/
theorem integral_mul_le_sqrt_mul_sqrt_of_nonneg {f g : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf_nn hg_nn hf' hg'
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using h

/-- **Cauchy–Schwarz inequality in absolute-value form** for `L²` functions:
`∫ |f * g| ∂μ ≤ √(∫ f^2 ∂μ) * √(∫ g^2 ∂μ)`. -/
theorem integral_abs_mul_le_sqrt_mul_sqrt {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have h := integral_mul_le_sqrt_mul_sqrt_of_nonneg
    (Eventually.of_forall fun ω ↦ abs_nonneg (f ω))
    (Eventually.of_forall fun ω ↦ abs_nonneg (g ω)) hf.abs hg.abs
  simpa only [abs_mul, sq_abs] using h

/-- Pointwise factorization `a ^ (3/2) * b ^ (3/2) = (a * √b) * (√a * b)` for `0 ≤ a, b`. -/
private lemma rpow_three_halves_mul_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = (a * Real.sqrt b) * (Real.sqrt a * b) := by
  have h1 : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ha (by norm_num)]; norm_num
  have h2 : b ^ (3 / 2 : ℝ) = b * Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hb (by norm_num)]; norm_num
  rw [h1, h2]; ring

/-- **Cauchy–Schwarz bound for `(3/2, 3/2)`-power products**: for a.e.-nonnegative `A, B` with
`A^2 * B` and `A * B^2` integrable,
`∫ A^(3/2) * B^(3/2) ∂μ ≤ √(∫ A^2 * B ∂μ) * √(∫ A * B^2 ∂μ)`. -/
theorem integral_rpow_three_halves_mul_le_sqrt_mul_sqrt {A B : Ω → ℝ}
    (hA_nn : 0 ≤ᵐ[μ] A) (hB_nn : 0 ≤ᵐ[μ] B)
    (hA_meas : AEStronglyMeasurable A μ) (hB_meas : AEStronglyMeasurable B μ)
    (hA2B : Integrable (fun ω ↦ A ω ^ 2 * B ω) μ)
    (hAB2 : Integrable (fun ω ↦ A ω * B ω ^ 2) μ) :
    ∫ ω, A ω ^ (3 / 2 : ℝ) * B ω ^ (3 / 2 : ℝ) ∂μ ≤
      Real.sqrt (∫ ω, A ω ^ 2 * B ω ∂μ) * Real.sqrt (∫ ω, A ω * B ω ^ 2 ∂μ) := by
  let f : Ω → ℝ := fun ω ↦ A ω * Real.sqrt (B ω)
  let g : Ω → ℝ := fun ω ↦ Real.sqrt (A ω) * B ω
  have hf_sq : (fun ω ↦ f ω ^ 2) =ᵐ[μ] fun ω ↦ A ω ^ 2 * B ω := by
    filter_upwards [hB_nn] with ω hB; dsimp only [f]; rw [mul_pow, Real.sq_sqrt hB]
  have hg_sq : (fun ω ↦ g ω ^ 2) =ᵐ[μ] fun ω ↦ A ω * B ω ^ 2 := by
    filter_upwards [hA_nn] with ω hA; dsimp only [g]; rw [mul_pow, Real.sq_sqrt hA]
  have hf_lp : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (hA_meas.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hB_meas))).mpr
    (hA2B.congr hf_sq.symm)
  have hg_lp : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hA_meas).mul hB_meas)).mpr
    (hAB2.congr hg_sq.symm)
  have hprod : (fun ω ↦ A ω ^ (3 / 2 : ℝ) * B ω ^ (3 / 2 : ℝ)) =ᵐ[μ] fun ω ↦ f ω * g ω := by
    filter_upwards [hA_nn, hB_nn] with ω hA hB; exact rpow_three_halves_mul_eq hA hB
  rw [integral_congr_ae hprod, ← integral_congr_ae hf_sq, ← integral_congr_ae hg_sq]
  exact integral_mul_le_sqrt_mul_sqrt_of_nonneg
    (hA_nn.mono fun _ hA ↦ mul_nonneg hA (Real.sqrt_nonneg _))
    (hB_nn.mono fun _ hB ↦ mul_nonneg (Real.sqrt_nonneg _) hB) hf_lp hg_lp

/-- **Hölder's inequality with conjugate exponents `(3/2, 3)`**:
`∫ |f * g| ∂μ ≤ (∫ |f|^(3/2) ∂μ)^(2/3) * (∫ |g|^3 ∂μ)^(1/3)`. -/
theorem integral_mul_le_rpow_three_halves_mul_cube {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) μ)
    (hg : MemLp g (ENNReal.ofReal (3 : ℝ)) μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤
      (∫ ω, |f ω| ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) *
        (∫ ω, |g ω| ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate (3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun ω ↦ abs_nonneg (f ω))
    (Eventually.of_forall fun ω ↦ abs_nonneg (g ω)) hf.abs hg.abs
  have h1 : (1 : ℝ) / (3 / 2 : ℝ) = (2 / 3 : ℝ) := by norm_num
  simpa only [abs_mul, h1] using h

/-- **`(3/2, 3)`-Hölder inequality against a finite-measure event indicator**: for a.e.-nonnegative
`X ∈ L^{3/2}(μ)` and a measurable set `E` with `μ E ≠ ⊤`,
`∫ X * E.indicator 1 ∂μ ≤ (∫ X^(3/2) ∂μ)^(2/3) * (μ.real E)^(1/3)`. -/
theorem integral_mul_indicator_le_rpow_three_halves_mul_measureReal_rpow {X : Ω → ℝ} {E : Set Ω}
    (hX_nn : 0 ≤ᵐ[μ] X) (hX : MemLp X (ENNReal.ofReal (3 / 2 : ℝ)) μ)
    (hE : MeasurableSet E) (hμE : μ E ≠ ⊤) :
    ∫ ω, X ω * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
      (∫ ω, X ω ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) * (μ.real E) ^ (1 / 3 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate (3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hX_nn
    (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hX
    (memLp_indicator_const (ENNReal.ofReal (3 : ℝ)) hE.nullMeasurableSet (1 : ℝ) (Or.inr hμE))
  have hpow : (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ (3 : ℝ)) =
      E.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have hind : ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ (3 : ℝ) ∂μ = μ.real E := by
    rw [hpow, integral_indicator_const _ hE, smul_eq_mul, mul_one]
  have h1 : (1 : ℝ) / (3 / 2 : ℝ) = (2 / 3 : ℝ) := by norm_num
  simpa only [hind, h1] using h

/-- **Cauchy–Schwarz inequality against a finite-measure event indicator**: for a.e.-nonnegative
`X ∈ L²(μ)` and a measurable set `E` with `μ E ≠ ⊤`,
`∫ X * E.indicator 1 ∂μ ≤ √(∫ X^2 ∂μ) * √(μ.real E)`. -/
theorem integral_mul_indicator_le_sqrt_sq_mul_sqrt_measureReal {X : Ω → ℝ} {E : Set Ω}
    (hX_nn : 0 ≤ᵐ[μ] X) (hX : MemLp X 2 μ) (hE : MeasurableSet E) (hμE : μ E ≠ ⊤) :
    ∫ ω, X ω * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
      Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * Real.sqrt (μ.real E) := by
  have h := integral_mul_le_sqrt_mul_sqrt_of_nonneg hX_nn
    (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hX
    (memLp_indicator_const 2 hE.nullMeasurableSet (1 : ℝ) (Or.inr hμE))
  have hsq : (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
      E.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have hind : ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂μ = μ.real E := by
    rw [hsq, integral_indicator_const _ hE, smul_eq_mul, mul_one]
  rwa [hind] at h

/-- Pointwise algebraic bound for `a, b ≥ 0`:
`a^2 * b + a * b^2 ≤ √2 * √(a * b) * √(a * b * (a^2 + b^2))`. -/
theorem sq_mul_add_mul_sq_le_sqrt_two_mul_sqrt_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * b + a * b ^ 2 ≤
      Real.sqrt 2 * Real.sqrt (a * b) * Real.sqrt (a * b * (a ^ 2 + b ^ 2)) := by
  have hprod : 0 ≤ a * b := mul_nonneg ha hb
  have hquart : 0 ≤ a * b * (a ^ 2 + b ^ 2) := mul_nonneg hprod (by positivity)
  have hsq : (a ^ 2 * b + a * b ^ 2) ^ 2 ≤ 2 * (a * b) * (a * b * (a ^ 2 + b ^ 2)) := by
    nlinarith [sq_nonneg (a * b * (a - b))]
  have hrhs_sq :
      (Real.sqrt 2 * Real.sqrt (a * b) * Real.sqrt (a * b * (a ^ 2 + b ^ 2))) ^ 2 =
        2 * (a * b) * (a * b * (a ^ 2 + b ^ 2)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hprod, Real.sq_sqrt hquart]
  exact le_of_sq_le_sq (hrhs_sq ▸ hsq) (by positivity)

/-- **Cauchy–Schwarz cubic-quartic product bound**: for a.e.-nonnegative `A, B` with `A * B` and
`A * B * (A^2 + B^2)` integrable,
`∫ (A^2 * B + A * B^2) ∂μ ≤ √2 * √(∫ A * B ∂μ) * √(∫ A * B * (A^2 + B^2) ∂μ)`. -/
theorem integral_sq_mul_add_mul_sq_le_sqrt_two_mul_sqrt_mul_sqrt {A B : Ω → ℝ}
    (hA_nn : 0 ≤ᵐ[μ] A) (hB_nn : 0 ≤ᵐ[μ] B)
    (hA_meas : AEStronglyMeasurable A μ) (hB_meas : AEStronglyMeasurable B μ)
    (hAB : Integrable (fun ω ↦ A ω * B ω) μ)
    (hAB_sq : Integrable (fun ω ↦ A ω * B ω * (A ω ^ 2 + B ω ^ 2)) μ) :
    ∫ ω, (A ω ^ 2 * B ω + A ω * B ω ^ 2) ∂μ ≤
      Real.sqrt 2 * Real.sqrt (∫ ω, A ω * B ω ∂μ) *
        Real.sqrt (∫ ω, A ω * B ω * (A ω ^ 2 + B ω ^ 2) ∂μ) := by
  let f : Ω → ℝ := fun ω ↦ Real.sqrt (A ω * B ω)
  let g : Ω → ℝ := fun ω ↦ Real.sqrt (A ω * B ω * (A ω ^ 2 + B ω ^ 2))
  have hf_sq : (fun ω ↦ f ω ^ 2) =ᵐ[μ] fun ω ↦ A ω * B ω := by
    filter_upwards [hA_nn, hB_nn] with ω hA hB; exact Real.sq_sqrt (mul_nonneg hA hB)
  have hg_sq : (fun ω ↦ g ω ^ 2) =ᵐ[μ] fun ω ↦ A ω * B ω * (A ω ^ 2 + B ω ^ 2) := by
    filter_upwards [hA_nn, hB_nn] with ω hA hB
    exact Real.sq_sqrt (mul_nonneg (mul_nonneg hA hB) (by positivity))
  have hf_lp : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hA_meas.mul hB_meas))).mpr
    (hAB.congr hf_sq.symm)
  have hg_lp : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hA_meas.mul hB_meas).mul ((hA_meas.pow 2).add (hB_meas.pow 2))))).mpr
    (hAB_sq.congr hg_sq.symm)
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) μ := hf_lp.integrable_mul hg_lp
  have hpt : (fun ω ↦ A ω ^ 2 * B ω + A ω * B ω ^ 2) ≤ᵐ[μ] fun ω ↦ Real.sqrt 2 * (f ω * g ω) := by
    filter_upwards [hA_nn, hB_nn] with ω hA hB
    simpa only [f, g, mul_assoc] using sq_mul_add_mul_sq_le_sqrt_two_mul_sqrt_mul_sqrt hA hB
  have hlhs_int : Integrable (fun ω ↦ A ω ^ 2 * B ω + A ω * B ω ^ 2) μ := by
    refine (hfg_int.const_mul (Real.sqrt 2)).mono'
      (((hA_meas.pow 2).mul hB_meas).add (hA_meas.mul (hB_meas.pow 2))) ?_
    filter_upwards [hA_nn, hB_nn, hpt] with ω hA hB hle
    have hnn : 0 ≤ A ω ^ 2 * B ω + A ω * B ω ^ 2 :=
      add_nonneg (mul_nonneg (sq_nonneg _) hB) (mul_nonneg hA (sq_nonneg _))
    rwa [Real.norm_of_nonneg hnn]
  have hcs := integral_mul_le_sqrt_mul_sqrt_of_nonneg
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hf_lp hg_lp
  rw [integral_congr_ae hf_sq, integral_congr_ae hg_sq] at hcs
  calc ∫ ω, (A ω ^ 2 * B ω + A ω * B ω ^ 2) ∂μ
      ≤ ∫ ω, Real.sqrt 2 * (f ω * g ω) ∂μ :=
        integral_mono_ae hlhs_int (hfg_int.const_mul (Real.sqrt 2)) hpt
    _ = Real.sqrt 2 * ∫ ω, f ω * g ω ∂μ := integral_const_mul _ _
    _ ≤ Real.sqrt 2 * (Real.sqrt (∫ ω, A ω * B ω ∂μ) *
          Real.sqrt (∫ ω, A ω * B ω * (A ω ^ 2 + B ω ^ 2) ∂μ)) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * Real.sqrt (∫ ω, A ω * B ω ∂μ) *
          Real.sqrt (∫ ω, A ω * B ω * (A ω ^ 2 + B ω ^ 2) ∂μ) := by ring

end MomentInequalities

/-! ### Variance and second-moment identities for uncorrelated `L²` sums -/

section UncorrelatedSums

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Variance identity for a sum of pairwise uncorrelated `L²` random variables**: if
`X : Fin N → Ω → ℝ` are square-integrable with common mean `c`, common variance `v`, and zero
off-diagonal covariance `∫ (X i - c) * (X j - c) ∂μ = 0` (`i ≠ j`), then
`∫ (∑ i, X i ω - N * c)^2 ∂μ = N * v`. -/
theorem integral_sq_sum_sub_eq_of_uncorrelated {N : ℕ} {X : Fin N → Ω → ℝ} {c v : ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hvar : ∀ i, ∫ ω, (X i ω - c) ^ 2 ∂μ = v)
    (hcov : ∀ i j, i ≠ j → ∫ ω, (X i ω - c) * (X j ω - c) ∂μ = 0) :
    ∫ ω, (∑ i : Fin N, X i ω - (N : ℝ) * c) ^ 2 ∂μ = (N : ℝ) * v := by
  let Y : Fin N → Ω → ℝ := fun i ω ↦ X i ω - c
  have hY_prod : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) μ := fun i j ↦
    ((hL2 i).sub (memLp_const c)).integrable_mul ((hL2 j).sub (memLp_const c))
  have hsub_eq : (fun ω ↦ (∑ i : Fin N, X i ω - (N : ℝ) * c) ^ 2) =
      fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, Y i ω * Y j ω := by
    ext ω
    have hsum : ∑ i : Fin N, Y i ω = ∑ i : Fin N, X i ω - (N : ℝ) * c := by
      simp [Y, Finset.sum_sub_distrib]
    rw [← hsum, sq, Finset.sum_mul_sum]
  rw [hsub_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hY_prod i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hY_prod _ j]
  have hinner : ∀ i : Fin N, ∑ j : Fin N, ∫ ω, Y i ω * Y j ω ∂μ = v := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp_rw [← sq]; exact hvar i
    · intro j _ hji; exact hcov i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [hinner]

/-- **Second-moment identity for a sum of pairwise uncorrelated `L²` random variables**: if
`X : Fin N → Ω → ℝ` are square-integrable with common mean `c`, common variance `v`, and zero
off-diagonal covariance `∫ (X i - c) * (X j - c) ∂μ = 0` (`i ≠ j`), then
`∫ (∑ i, X i ω)^2 ∂μ = N * v + (N * c)^2`. -/
theorem integral_sq_sum_eq_of_uncorrelated {N : ℕ} {X : Fin N → Ω → ℝ} {c v : ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = c)
    (hvar : ∀ i, ∫ ω, (X i ω - c) ^ 2 ∂μ = v)
    (hcov : ∀ i j, i ≠ j → ∫ ω, (X i ω - c) * (X j ω - c) ∂μ = 0) :
    ∫ ω, (∑ i : Fin N, X i ω) ^ 2 ∂μ = (N : ℝ) * v + ((N : ℝ) * c) ^ 2 := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin N, X i ω
  have hS_L2 : MemLp S 2 μ := memLp_finsetSum Finset.univ fun i _ ↦ hL2 i
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hS_L2.aestronglyMeasurable).mp hS_L2
  have hlin_int : Integrable (fun ω ↦ 2 * ((N : ℝ) * c) * S ω) μ :=
    (hS_L2.integrable one_le_two).const_mul (2 * ((N : ℝ) * c))
  have hS_mean : ∫ ω, S ω ∂μ = (N : ℝ) * c := by
    dsimp only [S]; rw [integral_finsetSum _ fun i _ ↦ (hL2 i).integrable one_le_two]; simp [hmean]
  have hvar_S := integral_sq_sum_sub_eq_of_uncorrelated hL2 hvar hcov
  have hsplit : ∫ ω, (S ω - (N : ℝ) * c) ^ 2 ∂μ =
      (∫ ω, S ω ^ 2 ∂μ - 2 * ((N : ℝ) * c) * ∫ ω, S ω ∂μ) + ((N : ℝ) * c) ^ 2 := by
    have h1 : Integrable (fun ω ↦ S ω ^ 2 - 2 * ((N : ℝ) * c) * S ω) μ := hS_sq_int.sub hlin_int
    have hexpand : (fun ω ↦ (S ω - (N : ℝ) * c) ^ 2) =
        fun ω ↦ (S ω ^ 2 - 2 * ((N : ℝ) * c) * S ω) + ((N : ℝ) * c) ^ 2 := by ext ω; ring
    rw [hexpand, integral_add h1 (integrable_const _), integral_sub hS_sq_int hlin_int,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [show (fun ω ↦ (∑ i : Fin N, X i ω - (N : ℝ) * c) ^ 2) =
      fun ω ↦ (S ω - (N : ℝ) * c) ^ 2 from rfl, hsplit, hS_mean] at hvar_S
  dsimp only [S] at hvar_S
  linarith

end UncorrelatedSums

end MeasureTheory
