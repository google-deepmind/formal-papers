module

public import PaperLib.Probability.MarkovProcess.CountableJumpMarkov
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Equivariance, Prefix Rate Concentration, and Excursion Survival for Jump Processes

This module establishes state- and mark-relabelling equivariance for
`ProbabilityTheory.MarkJumpProcess`, total-rate holding-time prefix concentration inequalities, a
geometric excursion survival lower bound for avoiding forbidden sets, and a one-prefix exit
probability sandwich, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.MarkJumpProcess.totalRate_equiv`,
  `ProbabilityTheory.MarkJumpProcess.scaledClock_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.stepHold_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.stepMark_mapJumpClock_of_injective`,
  `ProbabilityTheory.MarkJumpProcess.ae_stateAtStep_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.ae_markAtStep_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.ae_holdAtStep_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.ae_jumpTime_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.ae_explosionTime_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.ae_processAt_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.ae_hittingTime_mapJumpClock`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_hittingTime_gt_equiv`,
  `ProbabilityTheory.MarkJumpProcess.ae_explosionTime_eq_top_equiv`:
  invariance and equivariance of jump trajectories, hitting times, and non-explosivity under
  state and mark bijections.
* `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_totalRate_ge_and_holdAtStep_gt_le`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_jumpTime_gt_of_forall_totalRate_ge`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_hittingTime_gt_of_prefix_totalRate_ge`:
  holding-time and hitting-time tail concentration from prefix total-rate lower bounds.
* `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_hittingTime_gt_of_excursion_avoid`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_hittingTime_le_of_prefix_excursion`,
  `ProbabilityTheory.MarkJumpProcess.exists_excursion_witness_finThree`:
  geometric excursion survival lower bound, one-prefix exit sandwich, and finite-state witness.

## References

* Felipe Penafiel, Kádmo Laxa, *Metastability and phase transition in a social network model
  with multiple opinions*, arXiv:2607.19651 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

universe u v u₁ u₂ v₁ v₂

namespace MarkJumpProcess

/-! ### State and mark bijection equivariance -/

section Equivariance

variable {S₁ : Type u₁} {S₂ : Type u₂} {ι₁ : Type v₁} {ι₂ : Type v₂}

/-- Total exit rate is invariant under state and mark bijections preserving rates. -/
theorem totalRate_equiv [Fintype ι₁] [Fintype ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (s : S₁) :
    M₂.totalRate (eS s) = M₁.totalRate s := by
  rw [totalRate_apply, totalRate_apply]
  exact (Fintype.sum_equiv eι (M₁.rate s) (M₂.rate (eS s)) (hrate s)).symm

/-- Rate-rescaled clocks transform covariantly under `mapJumpClock`. -/
theorem scaledClock_mapJumpClock
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i))
    (s : S₁) (ω : JumpClockSpace ι₁) (n : ℕ) (j : ι₂) :
    M₂.scaledClock (eS s) (mapJumpClock eι ω n) j = M₁.scaledClock s (ω n) (eι.symm j) := by
  rw [scaledClock_apply, scaledClock_apply, mapJumpClock_apply]
  have hr := hrate s (eι.symm j)
  simp only [Equiv.apply_symm_apply] at hr
  rw [hr]

/-- Single-step holding time is invariant under `mapJumpClock`. -/
theorem stepHold_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i))
    (s : S₁) (ω : JumpClockSpace ι₁) (n : ℕ) :
    M₂.stepHold (eS s) (mapJumpClock eι ω n) = M₁.stepHold s (ω n) := by
  refine le_antisymm ?_ ?_
  · rw [M₁.stepHold_apply, Finset.le_inf'_iff]
    intro i _
    have hsc := scaledClock_mapJumpClock M₁ M₂ eS eι hrate s ω n (eι i)
    rw [Equiv.symm_apply_apply] at hsc
    rw [← hsc]
    exact M₂.stepHold_le_scaledClock (eS s) (mapJumpClock eι ω n) (eι i)
  · rw [M₂.stepHold_apply, Finset.le_inf'_iff]
    intro j _
    rw [scaledClock_mapJumpClock M₁ M₂ eS eι hrate s ω n j]
    exact M₁.stepHold_le_scaledClock s (ω n) (eι.symm j)

/-- Whenever `M₁.scaledClock s w` is injective, `M₂.stepMark (eS s)` on the relabeled vector
equals `eι (M₁.stepMark s w)`. -/
theorem stepMark_mapJumpClock_of_injective [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i))
    (s : S₁) (w : ι₁ → ℝ) (hinj : Function.Injective (M₁.scaledClock s w)) :
    M₂.stepMark (eS s) (fun j ↦ w (eι.symm j)) = eι (M₁.stepMark s w) := by
  refine M₂.stepMark_eq_of_lt (eS s) (fun j ↦ w (eι.symm j)) fun j hj ↦ ?_
  have hsc : ∀ k : ι₂,
      M₂.scaledClock (eS s) (fun m ↦ w (eι.symm m)) k = M₁.scaledClock s w (eι.symm k) := by
    intro k
    rw [scaledClock_apply, scaledClock_apply]
    have hr := hrate s (eι.symm k)
    simp only [Equiv.apply_symm_apply] at hr
    rw [hr]
  rw [hsc (eι (M₁.stepMark s w)), hsc j, Equiv.symm_apply_apply]
  refine lt_of_le_of_ne ?_ fun heq ↦ hj ?_
  · rw [M₁.scaledClock_stepMark s w]
    exact M₁.stepHold_le_scaledClock s w (eι.symm j)
  · have := hinj heq
    rw [this, Equiv.apply_symm_apply]

private theorem stateAtStep_mapJumpClock_of_inj [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i))
    (u : S₁) {ω : JumpClockSpace ι₁}
    (hinj : ∀ k : ℕ, Function.Injective (M₁.scaledClock (M₁.stateAtStep u ω k) (ω k))) :
    ∀ k : ℕ, M₂.stateAtStep (eS u) (mapJumpClock eι ω) k = eS (M₁.stateAtStep u ω k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [M₂.stateAtStep_succ, M₁.stateAtStep_succ, ih]
    have hmk : M₂.stepMark (eS (M₁.stateAtStep u ω k)) (mapJumpClock eι ω k) =
        eι (M₁.stepMark (M₁.stateAtStep u ω k) (ω k)) := by
      simpa [mapJumpClock_def] using
        stepMark_mapJumpClock_of_injective M₁ M₂ eS eι hrate (M₁.stateAtStep u ω k) (ω k) (hinj k)
    rw [hmk, hstep]

/-- Almost surely under `markJumpClockMeasure ι₁`, the embedded state trajectory transforms via
`eS` under `mapJumpClock eι`. -/
theorem ae_stateAtStep_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (u : S₁) :
    ∀ᵐ ω ∂markJumpClockMeasure ι₁, ∀ k : ℕ,
      M₂.stateAtStep (eS u) (mapJumpClock eι ω) k = eS (M₁.stateAtStep u ω k) := by
  filter_upwards [M₁.ae_scaledClock_stateAtStep_injective u] with ω hinj
  exact stateAtStep_mapJumpClock_of_inj M₁ M₂ eS eι hstep hrate u hinj

/-- Almost surely under `markJumpClockMeasure ι₁`, the winning mark sequence transforms via `eι`
under `mapJumpClock eι`. -/
theorem ae_markAtStep_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (u : S₁) :
    ∀ᵐ ω ∂markJumpClockMeasure ι₁, ∀ k : ℕ,
      M₂.markAtStep (eS u) (mapJumpClock eι ω) k = eι (M₁.markAtStep u ω k) := by
  filter_upwards [M₁.ae_scaledClock_stateAtStep_injective u,
    ae_stateAtStep_mapJumpClock M₁ M₂ eS eι hstep hrate u] with ω hinj hst k
  rw [M₂.markAtStep_apply, M₁.markAtStep_apply, hst k]
  simpa [mapJumpClock_def] using
    stepMark_mapJumpClock_of_injective M₁ M₂ eS eι hrate (M₁.stateAtStep u ω k) (ω k) (hinj k)

/-- Almost surely under `markJumpClockMeasure ι₁`, step holding times are preserved by
`mapJumpClock eι`. -/
theorem ae_holdAtStep_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (u : S₁) :
    ∀ᵐ ω ∂markJumpClockMeasure ι₁, ∀ k : ℕ,
      M₂.holdAtStep (eS u) (mapJumpClock eι ω) k = M₁.holdAtStep u ω k := by
  filter_upwards [ae_stateAtStep_mapJumpClock M₁ M₂ eS eι hstep hrate u] with ω hst k
  rw [M₂.holdAtStep_apply, M₁.holdAtStep_apply, hst k]
  exact stepHold_mapJumpClock M₁ M₂ eS eι hrate (M₁.stateAtStep u ω k) ω k

/-- Almost surely under `markJumpClockMeasure ι₁`, cumulative jump times are preserved by
`mapJumpClock eι`. -/
theorem ae_jumpTime_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (u : S₁) :
    ∀ᵐ ω ∂markJumpClockMeasure ι₁, ∀ m : ℕ,
      M₂.jumpTime (eS u) (mapJumpClock eι ω) m = M₁.jumpTime u ω m := by
  filter_upwards [ae_holdAtStep_mapJumpClock M₁ M₂ eS eι hstep hrate u] with ω hhold m
  induction m with
  | zero => simp
  | succ m ih => rw [M₂.jumpTime_succ, M₁.jumpTime_succ, ih, hhold m]

/-- Almost surely under `markJumpClockMeasure ι₁`, the explosion time is preserved by
`mapJumpClock eι`. -/
theorem ae_explosionTime_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (u : S₁) :
    ∀ᵐ ω ∂markJumpClockMeasure ι₁,
      M₂.explosionTime (eS u) (mapJumpClock eι ω) = M₁.explosionTime u ω := by
  filter_upwards [ae_jumpTime_mapJumpClock M₁ M₂ eS eι hstep hrate u] with ω hjt
  simp_rw [explosionTime_apply, hjt]

/-- Almost surely under `markJumpClockMeasure ι₁` when `M₁` is non-explosive from `u`, the
continuous-time trajectory `processAt` transforms via `eS` under `mapJumpClock eι`. -/
theorem ae_processAt_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (u : S₁)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι₁, M₁.explosionTime u ω = ⊤) :
    ∀ᵐ ω ∂markJumpClockMeasure ι₁, ∀ t : ℝ,
      M₂.processAt (eS u) t (mapJumpClock eι ω) = eS (M₁.processAt u t ω) := by
  filter_upwards [ae_stateAtStep_mapJumpClock M₁ M₂ eS eι hstep hrate u,
    ae_jumpTime_mapJumpClock M₁ M₂ eS eι hstep hrate u, hexp] with ω hst hjt hexp_ω t
  rcases lt_or_ge t 0 with ht | ht
  · rw [M₂.processAt_of_neg (eS u) ht, M₁.processAt_of_neg u ht]
  · classical
    have hex : ∃ k : ℕ, t < M₁.jumpTime u ω (k + 1) := by
      by_contra hnot
      have hle : M₁.explosionTime u ω ≤ ENNReal.ofReal t := by
        rw [M₁.explosionTime_apply]
        exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal <|
          (M₁.jumpTime_mono u ω (Nat.le_succ k)).trans (not_lt.mp fun hlt ↦ hnot ⟨k, hlt⟩)
      exact not_lt_of_ge (hexp_ω ▸ hle) ENNReal.ofReal_lt_top
    let m : ℕ := Nat.find hex
    have hm_lt : t < M₁.jumpTime u ω (m + 1) := Nat.find_spec hex
    have hm_le : M₁.jumpTime u ω m ≤ t := by
      rcases Nat.eq_zero_or_pos m with h0 | hmpos
      · rw [h0, M₁.jumpTime_zero]; exact ht
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
        rw [hk]; exact not_lt.mp (Nat.find_min hex (by omega))
    have hm_le' : M₂.jumpTime (eS u) (mapJumpClock eι ω) m ≤ t := by rwa [hjt m]
    have hm_lt' : t < M₂.jumpTime (eS u) (mapJumpClock eι ω) (m + 1) := by rwa [hjt (m + 1)]
    rw [M₂.processAt_eq_of_jumpTime_le_lt (eS u) (mapJumpClock eι ω) hm_le' hm_lt',
      M₁.processAt_eq_of_jumpTime_le_lt u ω hm_le hm_lt, hst m]

/-- Almost surely under `markJumpClockMeasure ι₁`, the hitting time of `θ₂` from `eS u` under
`mapJumpClock eι` equals the hitting time of `eS ⁻¹' θ₂` from `u`. -/
theorem ae_hittingTime_mapJumpClock [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i))
    (u : S₁) (θ₂ : Set S₂) :
    ∀ᵐ ω ∂markJumpClockMeasure ι₁,
      M₂.hittingTime (eS u) θ₂ (mapJumpClock eι ω) = M₁.hittingTime u (eS ⁻¹' θ₂) ω := by
  filter_upwards [M₁.ae_holdAtStep_pos u,
    ae_stateAtStep_mapJumpClock M₁ M₂ eS eι hstep hrate u,
    ae_holdAtStep_mapJumpClock M₁ M₂ eS eι hstep hrate u,
    ae_jumpTime_mapJumpClock M₁ M₂ eS eι hstep hrate u] with ω hpos hst hhold hjt
  by_cases hu : u ∈ eS ⁻¹' θ₂
  · have hu2 : eS u ∈ θ₂ := hu
    rw [M₂.hittingTime_eq_zero_of_mem hu2 (by rw [hhold 0]; exact hpos 0),
      M₁.hittingTime_eq_zero_of_mem hu (hpos 0)]
  · have hu2 : eS u ∉ θ₂ := hu
    have hpos2 : ∀ m : ℕ, 0 < M₂.holdAtStep (eS u) (mapJumpClock eι ω) m := fun m ↦ by
      rw [hhold m]; exact hpos m
    rw [M₂.hittingTime_eq_iInf_of_notMem hu2 hpos2, M₁.hittingTime_eq_iInf_of_notMem hu hpos]
    congr 1; ext m
    simp only [Set.mem_ofPred_eq, hst m, Set.mem_preimage, hjt m]

/-- Hitting-time tail probabilities are preserved under state and mark bijections. -/
theorem markJumpClockMeasure_hittingTime_gt_equiv [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i))
    (u : S₁) (θ₂ : Set S₂) (t : ℝ) :
    markJumpClockMeasure ι₂ {ω' | ENNReal.ofReal t < M₂.hittingTime (eS u) θ₂ ω'} =
      markJumpClockMeasure ι₁ {ω | ENNReal.ofReal t < M₁.hittingTime u (eS ⁻¹' θ₂) ω} := by
  have hmeas : MeasurableSet {ω' : JumpClockSpace ι₂ |
      ENNReal.ofReal t < M₂.hittingTime (eS u) θ₂ ω'} :=
    measurableSet_lt measurable_const (M₂.measurable_hittingTime (eS u) θ₂)
  rw [← (measurePreserving_mapJumpClock eι).measure_preimage hmeas.nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_hittingTime_mapJumpClock M₁ M₂ eS eι hstep hrate u θ₂] with ω hhit
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hhit]

/-- Almost-sure non-explosivity transfers across state and mark bijections. -/
theorem ae_explosionTime_eq_top_equiv [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (M₁ : MarkJumpProcess S₁ ι₁) (M₂ : MarkJumpProcess S₂ ι₂)
    (eS : S₁ ≃ S₂) (eι : ι₁ ≃ ι₂)
    (hstep : ∀ i s, eS (M₁.step i s) = M₂.step (eι i) (eS s))
    (hrate : ∀ s i, M₁.rate s i = M₂.rate (eS s) (eι i)) (u : S₁)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι₁, M₁.explosionTime u ω = ⊤) :
    ∀ᵐ ω' ∂markJumpClockMeasure ι₂, M₂.explosionTime (eS u) ω' = ⊤ := by
  have hnull₁ : markJumpClockMeasure ι₁
      (mapJumpClock eι ⁻¹' {ω' | M₂.explosionTime (eS u) ω' ≠ ⊤}) = 0 := by
    rw [show mapJumpClock eι ⁻¹' {ω' | M₂.explosionTime (eS u) ω' ≠ ⊤} =
        {ω | ¬ M₂.explosionTime (eS u) (mapJumpClock eι ω) = ⊤} from rfl, ← ae_iff]
    filter_upwards [ae_explosionTime_mapJumpClock M₁ M₂ eS eι hstep hrate u, hexp] with ω heq htop
    rw [heq, htop]
  have hmeas₂ : MeasurableSet {ω' : JumpClockSpace ι₂ | M₂.explosionTime (eS u) ω' ≠ ⊤} :=
    ((measurableSet_singleton ⊤).preimage (M₂.measurable_explosionTime (eS u))).compl
  rw [ae_iff, ← (measurePreserving_mapJumpClock eι).measure_preimage hmeas₂.nullMeasurableSet]
  exact hnull₁

end Equivariance

/-! ### Holding-time and total-rate prefix concentration -/

section PrefixConcentration

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

private noncomputable def reachStateOfMarks (u : S) {j : ℕ} (σ : Fin j → ι) : S :=
  Fin.foldl j (fun st k ↦ M.step (σ k) st) u

private theorem stateAtStep_eq_reachStateOfMarks (u : S) (ω : JumpClockSpace ι) (j : ℕ)
    (σ : Fin j → ι) (hσ : ∀ k : Fin j, M.markAtStep u ω k.val = σ k) :
    M.stateAtStep u ω j = M.reachStateOfMarks u σ := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ j), M.stateAtStep u ω m =
      Fin.foldl m (fun st (k : Fin m) ↦ M.step (σ ⟨k.val, k.isLt.trans_le hm⟩) st) u := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last, stateAtStep_succ, ih (Nat.le_of_succ_le hm)]
      have hmk : M.stepMark (M.stateAtStep u ω m) (ω m) = σ ⟨m, hm⟩ := by
        simpa [markAtStep_apply] using hσ ⟨m, hm⟩
      rw [ih (Nat.le_of_succ_le hm)] at hmk
      simp [hmk]
  simpa [reachStateOfMarks] using hgen j le_rfl

/-- At step `j`, the joint probability that the active total exit rate is at least `Λ` and the
`j`-th holding time exceeds `s ≥ 0` is at most `exp (-Λ * s)`. -/
theorem markJumpClockMeasure_totalRate_ge_and_holdAtStep_gt_le (u : S) (j : ℕ) {Λ s : ℝ}
    (hs : 0 ≤ s) :
    markJumpClockMeasure ι {ω | Λ ≤ M.totalRate (M.stateAtStep u ω j) ∧ s < M.holdAtStep u ω j} ≤
      ENNReal.ofReal (Real.exp (-Λ * s)) := by
  classical
  let Cσ : (Fin j → ι) → Set (JumpClockSpace ι) := fun σ ↦
    {ω | ∀ k : Fin j, M.markAtStep u ω k.val = σ k}
  have hC_pre : ∀ σ : Fin j → ι, IsPrefixMeasurableSet j (Cσ σ) := fun σ ↦ by
    rw [show Cσ σ = ⋂ k ∈ (Finset.univ : Finset (Fin j)), {ω | M.markAtStep u ω k.val = σ k} by
      ext ω; simp [Cσ]]
    exact isPrefixMeasurableSet_biInter _ fun k _ ↦
      (M.isPrefixMeasurableSet_step_mark_pred u k.val (fun _ i ↦ i = σ k)).mono_le k.isLt
  have hC_disj : ((Finset.univ : Finset (Fin j → ι)) : Set (Fin j → ι)).PairwiseDisjoint Cσ :=
    fun σ₁ _ σ₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun k ↦
      (h1 k).symm.trans (h2 k))
  let Fσ := Finset.univ.filter fun σ : Fin j → ι ↦ Λ ≤ M.totalRate (M.reachStateOfMarks u σ)
  let Bσ : (Fin j → ι) → Set (JumpClockSpace ι) := fun σ ↦
    {ω' | s < M.stepHold (M.reachStateOfMarks u σ) (ω' 0)}
  have hB_meas : ∀ σ, MeasurableSet (Bσ σ) := fun σ ↦
    (measurableSet_lt measurable_const (M.measurable_stepHold _)).preimage (measurable_pi_apply 0)
  have heq_union :
      {ω : JumpClockSpace ι | Λ ≤ M.totalRate (M.stateAtStep u ω j) ∧ s < M.holdAtStep u ω j} =
        ⋃ σ ∈ Fσ, Cσ σ ∩ shiftJumpClock j ⁻¹' Bσ σ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_preimage, Cσ, Bσ, Fσ, shiftJumpClock_apply, zero_add]
    refine ⟨fun ⟨hΛ, hs'⟩ ↦ ?_, fun ⟨σ, hΛ, hσ, hs'⟩ ↦ ?_⟩
    · refine ⟨fun k ↦ M.markAtStep u ω k.val, ?_, fun _ ↦ rfl, ?_⟩
      · rwa [← M.stateAtStep_eq_reachStateOfMarks u ω j _ fun _ ↦ rfl]
      · rwa [← M.stateAtStep_eq_reachStateOfMarks u ω j _ fun _ ↦ rfl, ← M.holdAtStep_apply]
    · have hst := M.stateAtStep_eq_reachStateOfMarks u ω j σ hσ
      exact ⟨hst ▸ hΛ, by rwa [M.holdAtStep_apply, hst]⟩
  have hE_disj : (Fσ : Set (Fin j → ι)).PairwiseDisjoint
      (fun σ ↦ Cσ σ ∩ shiftJumpClock j ⁻¹' Bσ σ) := fun σ₁ _ σ₂ _ hne ↦
    (hC_disj (Finset.mem_univ σ₁) (Finset.mem_univ σ₂) hne).mono
      Set.inter_subset_left Set.inter_subset_left
  rw [heq_union, measure_biUnion_finset hE_disj fun σ _ ↦
    (hC_pre σ).measurableSet.inter ((hB_meas σ).preimage (measurable_shiftJumpClock j))]
  calc
    ∑ σ ∈ Fσ, markJumpClockMeasure ι (Cσ σ ∩ shiftJumpClock j ⁻¹' Bσ σ)
        = ∑ σ ∈ Fσ, markJumpClockMeasure ι (Cσ σ) * markJumpClockMeasure ι (Bσ σ) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact markJumpClockMeasure_inter_preimage_shiftJumpClock (hC_pre σ) (hB_meas σ)
    _ ≤ ∑ σ ∈ Fσ, markJumpClockMeasure ι (Cσ σ) * ENNReal.ofReal (Real.exp (-Λ * s)) := by
      refine Finset.sum_le_sum fun σ hσ ↦ ?_
      have hΛ : Λ ≤ M.totalRate (M.reachStateOfMarks u σ) := (Finset.mem_filter.mp hσ).2
      have hB_eq : markJumpClockMeasure ι (Bσ σ) =
          ENNReal.ofReal (Real.exp (-M.totalRate (M.reachStateOfMarks u σ) * s)) := by
        rw [show Bσ σ = (fun ω' : JumpClockSpace ι ↦ ω' 0) ⁻¹'
            {w | s < M.stepHold (M.reachStateOfMarks u σ) w} from rfl,
          ← Measure.map_apply (measurable_pi_apply 0)
            (measurableSet_lt measurable_const (M.measurable_stepHold _)),
          (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq]
        exact M.jumpClockStepMeasure_stepHold_gt _ hs
      gcongr
      rw [hB_eq]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    _ ≤ ∑ σ : Fin j → ι, markJumpClockMeasure ι (Cσ σ) * ENNReal.ofReal (Real.exp (-Λ * s)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
    _ = (∑ σ : Fin j → ι, markJumpClockMeasure ι (Cσ σ)) * ENNReal.ofReal (Real.exp (-Λ * s)) :=
      (Finset.sum_mul ..).symm
    _ = 1 * ENNReal.ofReal (Real.exp (-Λ * s)) := by
      congr 1
      have huniv : (⋃ σ ∈ (Finset.univ : Finset (Fin j → ι)), Cσ σ) = Set.univ := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, exists_true_left, iff_true, Cσ,
          Set.mem_ofPred_eq]
        exact ⟨fun k ↦ M.markAtStep u ω k.val, fun _ ↦ rfl⟩
      rw [← measure_biUnion_finset hC_disj fun σ _ ↦ (hC_pre σ).measurableSet, huniv, measure_univ]
    _ = ENNReal.ofReal (Real.exp (-Λ * s)) := one_mul _

/-- If the total exit rate is at least `Λ` throughout the first `K ≥ 1` steps, the probability that
the `K`-th jump time exceeds `t ≥ 0` is at most `K * exp (-Λ * (t / K))`. -/
theorem markJumpClockMeasure_jumpTime_gt_of_forall_totalRate_ge (u : S) {K : ℕ} (hK : 1 ≤ K)
    {Λ t : ℝ} (ht : 0 ≤ t) :
    markJumpClockMeasure ι
        {ω | (∀ j < K, Λ ≤ M.totalRate (M.stateAtStep u ω j)) ∧ t < M.jumpTime u ω K} ≤
      ENNReal.ofReal (K * Real.exp (-Λ * (t / K))) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have htK : 0 ≤ t / K := div_nonneg ht hKpos.le
  have hsub :
      {ω : JumpClockSpace ι |
          (∀ j < K, Λ ≤ M.totalRate (M.stateAtStep u ω j)) ∧ t < M.jumpTime u ω K} ⊆
        ⋃ j ∈ Finset.range K,
          {ω | Λ ≤ M.totalRate (M.stateAtStep u ω j) ∧ t / K < M.holdAtStep u ω j} := by
    intro ω ⟨hrate, hjt⟩
    have hex : ∃ j ∈ Finset.range K, t / K < M.holdAtStep u ω j := by
      by_contra hnone
      push Not at hnone
      have hle : M.jumpTime u ω K ≤ ∑ _ ∈ Finset.range K, t / (K : ℝ) := by
        rw [M.jumpTime_def]
        exact Finset.sum_le_sum hnone
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ t hKpos.ne'] at hle
      linarith
    rcases hex with ⟨j, hj, hhold⟩
    exact Set.mem_biUnion hj ⟨hrate j (Finset.mem_range.mp hj), hhold⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    ∑ j ∈ Finset.range K, markJumpClockMeasure ι
        {ω | Λ ≤ M.totalRate (M.stateAtStep u ω j) ∧ t / K < M.holdAtStep u ω j}
        ≤ ∑ _ ∈ Finset.range K, ENNReal.ofReal (Real.exp (-Λ * (t / K))) :=
      Finset.sum_le_sum fun j _ ↦ M.markJumpClockMeasure_totalRate_ge_and_holdAtStep_gt_le u j htK
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Λ * (t / K))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (K * Real.exp (-Λ * (t / K))) := by
      rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]

/-- Prefix total-rate concentration bound for hitting times: if a set `F` (`K ≥ 1`)
guarantees hitting `θ` at step `K` while maintaining total exit rate at least `Λ` throughout steps
`< K`, then `P_u(R(u, θ) > t) ≤ P(Fᶜ) + K * exp (-Λ * (t / K))` for all `t ≥ 0`. -/
theorem markJumpClockMeasure_hittingTime_gt_of_prefix_totalRate_ge (u : S) (θ : Set S) {K : ℕ}
    (hK : 1 ≤ K) {F : Set (JumpClockSpace ι)}
    (hhit : ∀ ω ∈ F, M.stateAtStep u ω K ∈ θ) {Λ t : ℝ} (ht : 0 ≤ t)
    (hrate : ∀ ω ∈ F, ∀ j < K, Λ ≤ M.totalRate (M.stateAtStep u ω j)) :
    markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime u θ ω} ≤
      markJumpClockMeasure ι Fᶜ + ENNReal.ofReal (K * Real.exp (-Λ * (t / K))) := by
  have hae : ({ω : JumpClockSpace ι | ENNReal.ofReal t < M.hittingTime u θ ω} :
      Set (JumpClockSpace ι)) =ᵐ[markJumpClockMeasure ι]
      ({ω | ENNReal.ofReal t < M.hittingTime u θ ω} ∩ {ω | ∀ m : ℕ, 0 < M.holdAtStep u ω m}) := by
    filter_upwards [M.ae_holdAtStep_pos u] with ω hpos using ⟨fun h ↦ ⟨h, hpos⟩, And.left⟩
  have hsub :
      {ω : JumpClockSpace ι | ENNReal.ofReal t < M.hittingTime u θ ω} ∩
          {ω | ∀ m : ℕ, 0 < M.holdAtStep u ω m} ⊆
        Fᶜ ∪ {ω | (∀ j < K, Λ ≤ M.totalRate (M.stateAtStep u ω j)) ∧ t < M.jumpTime u ω K} := by
    intro ω ⟨hhit_t, hpos⟩
    by_cases hωF : ω ∈ F
    · refine Or.inr ⟨hrate ω hωF, ?_⟩
      have hproc : M.processAt u (M.jumpTime u ω K) ω = M.stateAtStep u ω K :=
        M.processAt_eq_of_jumpTime_le_lt u ω le_rfl (by rw [M.jumpTime_succ]; linarith [hpos K])
      have hle_hit : M.hittingTime u θ ω ≤ ENNReal.ofReal (M.jumpTime u ω K) := by
        rw [M.hittingTime_apply]
        exact sInf_le ⟨M.jumpTime u ω K, ⟨M.jumpTime_nonneg u ω K, hproc.symm ▸ hhit ω hωF⟩, rfl⟩
      have hlt_enn : ENNReal.ofReal t < ENNReal.ofReal (M.jumpTime u ω K) :=
        hhit_t.trans_le hle_hit
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt_enn
    · exact Or.inl hωF
  rw [measure_congr hae]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  exact M.markJumpClockMeasure_jumpTime_gt_of_forall_totalRate_ge u hK ht

end PrefixConcentration

/-! ### Geometric excursion survival bound and one-prefix exit sandwich -/

section ExcursionSurvival

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

private noncomputable def avoidWithin (θ : Set S) (u : S) (n : ℕ) (t : ℝ) :
    Set (JumpClockSpace ι) :=
  {ω | ∀ m : ℕ, 1 ≤ m → m ≤ n → M.stateAtStep u ω m ∈ θ → t < M.jumpTime u ω m}

private theorem measurableSet_avoidWithin (θ : Set S) (u : S) (n : ℕ) (t : ℝ) :
    MeasurableSet (M.avoidWithin θ u n t) := by
  rw [show M.avoidWithin θ u n t =
      ⋂ m ∈ Finset.Icc 1 n, ({ω | M.stateAtStep u ω m ∈ θ}ᶜ ∪ {ω | t < M.jumpTime u ω m}) by
    ext ω
    simp only [avoidWithin, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc,
      Set.mem_union, Set.mem_compl_iff]
    refine ⟨fun h m hm ↦ ?_, fun h m hm1 hmn hθ ↦ (h m ⟨hm1, hmn⟩).resolve_left fun hn ↦ hn hθ⟩
    by_cases hθ : M.stateAtStep u ω m ∈ θ
    · exact Or.inr (h m hm.1 hm.2 hθ)
    · exact Or.inl hθ]
  exact Finset.measurableSet_biInter _ fun m _ ↦
    (M.isPrefixMeasurableSet_stateAtStep_pred u m (· ∈ θ)).measurableSet.compl.union
      (measurableSet_lt measurable_const (M.measurable_jumpTime u m))

private theorem integral_exp_survival_identity {q C a t : ℝ} (hCq_sub : q - C ≤ a)
    (ht : 0 ≤ t) :
    Real.exp (-C * t) ≤
      Real.exp (-q * t) + a * (Real.exp (-C * t) * ∫ s in (0 : ℝ)..t, Real.exp ((C - q) * s)) := by
  let I : ℝ := ∫ s in (0 : ℝ)..t, Real.exp ((C - q) * s)
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg ht fun _ _ ↦ Real.exp_nonneg _
  have hmul_nn : 0 ≤ Real.exp (-C * t) * I := mul_nonneg (Real.exp_nonneg _) hI_nn
  have hlin : (q - C) * (Real.exp (-C * t) * I) ≤ a * (Real.exp (-C * t) * I) :=
    mul_le_mul_of_nonneg_right hCq_sub hmul_nn
  have heq : Real.exp (-q * t) + (q - C) * (Real.exp (-C * t) * I) = Real.exp (-C * t) := by
    by_cases hCq : C = q
    · subst hCq; ring
    · have hI_eq : I = (Real.exp ((C - q) * t) - 1) / (C - q) := by
        simpa [I] using TauCeti.integral_exp_mul (a := 0) (b := t) (sub_ne_zero.mpr hCq)
      rw [hI_eq]
      have hexp : Real.exp (-C * t) * Real.exp ((C - q) * t) = Real.exp (-q * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hne : C - q ≠ 0 := sub_ne_zero.mpr hCq
      calc
        Real.exp (-q * t) +
            (q - C) * (Real.exp (-C * t) * ((Real.exp ((C - q) * t) - 1) / (C - q)))
            = Real.exp (-q * t) -
                (Real.exp (-C * t) * Real.exp ((C - q) * t) - Real.exp (-C * t)) := by
          field_simp; ring
        _ = Real.exp (-C * t) := by rw [hexp]; ring
  linarith

private theorem setLIntegral_stepHold_Iic_exp (u : S) (i : ι) {C t : ℝ} (hC : 0 ≤ C)
    (ht : 0 ≤ t) :
    ENNReal.ofReal ((M.rate u i / M.totalRate u) * (M.totalRate u * Real.exp (-C * t) *
        ∫ s in (0 : ℝ)..t, Real.exp ((C - M.totalRate u) * s))) =
      ∫⁻ w in {w | M.stepHold u w ≤ t ∧ M.stepMark u w = i},
        ENNReal.ofReal (Real.exp (-C * (t - M.stepHold u w))) ∂(jumpClockStepMeasure ι) := by
  let _ : MeasurableSpace ι := ⊤
  let q := M.totalRate u
  have hq : 0 < q := M.totalRate_pos u
  let Smark : Set (ι → ℝ) := {w | M.stepMark u w = i}
  have hSmark : MeasurableSet Smark := M.measurableSet_stepMark_eq u i
  let μ₁ : Measure ℝ := ((jumpClockStepMeasure ι).restrict Smark).map (M.stepHold u)
  let p : ℝ≥0∞ := jumpClockStepMeasure ι Smark
  have hμ₁ : μ₁ = p • expMeasure q := by
    ext A hA
    rw [Measure.map_apply (M.measurable_stepHold u) hA, Measure.restrict_apply (hA.preimage
        (M.measurable_stepHold u)), smul_apply, smul_eq_mul]
    have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp (M.indepFun_stepHold_stepMark u))
      A {i} hA trivial
    have hpre : M.stepMark u ⁻¹' ({i} : Set ι) = Smark := by ext w; simp [Smark]
    rw [hpre] at hind
    rw [hind, ← Measure.map_apply (M.measurable_stepHold u) hA, (M.hasLaw_stepHold u).map_eq,
      mul_comm]
  let g : ℝ → ℝ := (Iic t).indicator fun s ↦ Real.exp (-C * (t - s))
  have hg_meas : Measurable g :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_id))).indicator measurableSet_Iic
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by
    dsimp only [g]; exact Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) s
  have hg_bd : ∀ s : ℝ, ‖g s‖ ≤ 1 := fun s ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn s)]
    dsimp only [g]
    by_cases hs : s ∈ Iic t
    · rw [Set.indicator_of_mem hs]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC)
        (sub_nonneg.mpr hs))
    · rw [Set.indicator_of_notMem hs]; norm_num
  have inst_exp : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  have hg_int : Integrable g (expMeasure q) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bd)
  have hlint_rew :
      ∫⁻ w in {w | M.stepHold u w ≤ t ∧ M.stepMark u w = i},
          ENNReal.ofReal (Real.exp (-C * (t - M.stepHold u w))) ∂(jumpClockStepMeasure ι) =
        ∫⁻ w in Smark, ENNReal.ofReal (g (M.stepHold u w)) ∂(jumpClockStepMeasure ι) := by
    have hrew : (fun w : ι → ℝ ↦ ENNReal.ofReal (g (M.stepHold u w))) =
        (M.stepHold u ⁻¹' Iic t).indicator
          (fun w ↦ ENNReal.ofReal (Real.exp (-C * (t - M.stepHold u w)))) := by
      ext w
      by_cases hw : M.stepHold u w ≤ t
      · rw [Set.indicator_of_mem (show w ∈ M.stepHold u ⁻¹' Iic t from hw)]
        dsimp only [g]
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hw)]
      · rw [Set.indicator_of_notMem (show w ∉ M.stepHold u ⁻¹' Iic t from hw)]
        dsimp only [g]
        rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hw), ENNReal.ofReal_zero]
    rw [show {w : ι → ℝ | M.stepHold u w ≤ t ∧ M.stepMark u w = i} =
        Smark ∩ M.stepHold u ⁻¹' Iic t by ext w; simp [Smark, and_comm],
      hrew, setLIntegral_indicator (measurableSet_Iic.preimage (M.measurable_stepHold u)),
      Set.inter_comm]
  have hlint_eq :
      ∫⁻ w in Smark, ENNReal.ofReal (g (M.stepHold u w)) ∂(jumpClockStepMeasure ι) =
        p * ENNReal.ofReal (∫ s, g s ∂(expMeasure q)) := by
    change ∫⁻ w, (ENNReal.ofReal ∘ g) (M.stepHold u w)
        ∂((jumpClockStepMeasure ι).restrict Smark) = _
    rw [← lintegral_map (ENNReal.measurable_ofReal.comp hg_meas) (M.measurable_stepHold u),
      ← show μ₁ = ((jumpClockStepMeasure ι).restrict Smark).map (M.stepHold u) from rfl,
      hμ₁, lintegral_smul_measure, smul_eq_mul]
    simp_rw [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
  have hint_eq :
      ∫ s, g s ∂(expMeasure q) =
        q * Real.exp (-C * t) * ∫ s in (0 : ℝ)..t, Real.exp ((C - q) * s) := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hq g]
    simp_rw [smul_eq_mul]
    have hfun : ∀ s ∈ Ioi (0 : ℝ), (q * Real.exp (-(q * s))) * g s =
        (Ioc 0 t).indicator (fun s ↦ q * Real.exp (-C * t) * Real.exp ((C - q) * s)) s := by
      intro s hs
      rw [Set.mem_Ioi] at hs
      dsimp only [g]
      by_cases hst : s ≤ t
      · have hmem : s ∈ Ioc 0 t := ⟨hs, hst⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Iic.mpr hst)]
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      · have hmem : s ∉ Ioc 0 t := fun h ↦ hst h.2
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (Set.mem_Iic.not.mpr hst),
          mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun,
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
  rw [hlint_rew, hlint_eq, hint_eq]
  have hp_eq : p = ENNReal.ofReal (M.rate u i / q) := M.jumpClockStepMeasure_stepMark_eq u i
  rw [hp_eq, ← ENNReal.ofReal_mul (div_nonneg (M.rate_pos u i).le hq.le)]

private theorem avoidWithin_excursion_bound
    (L A θ : Set S) (hLA : L ⊆ A) (hdisj : Disjoint A θ)
    (K : ℕ) (ε : ℝ) (hε1 : ε ≤ 1)
    (R_exc : S → Set (JumpClockSpace ι)) (C : ℝ) (hC0 : 0 ≤ C)
    (n : ℕ) (ih : ∀ k ≤ n, ∀ v ∈ L, ∀ s : ℝ, 0 ≤ s →
      ENNReal.ofReal (Real.exp (-C * s)) ≤ markJumpClockMeasure ι (M.avoidWithin θ v k s))
    (v : S) (hR_pre : IsPrefixMeasurableSet K (R_exc v))
    (hR_prob : ENNReal.ofReal (1 - ε) ≤ markJumpClockMeasure ι (R_exc v))
    (hR_avoid : ∀ ω ∈ R_exc v, ∀ j < K, M.stateAtStep v ω j ∈ A)
    (hR_ret : ∀ ω ∈ R_exc v, M.stateAtStep v ω K ∈ L)
    (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal ((1 - ε) * Real.exp (-C * s)) ≤
      markJumpClockMeasure ι (M.avoidWithin θ v n s) := by
  classical
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  by_cases hnK : n < K
  · have hsub : R_exc v ⊆ M.avoidWithin θ v n s := fun ω hω m _ hmn _ ↦
      False.elim (hdisj.notMem_of_mem_left (hR_avoid ω hω m (hmn.trans_lt hnK))
        (by assumption))
    have hexp_le : (1 - ε) * Real.exp (-C * s) ≤ 1 - ε :=
      mul_le_of_le_one_right h1ε (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hC0) hs))
    exact (ENNReal.ofReal_le_ofReal hexp_le).trans (hR_prob.trans (measure_mono hsub))
  · have hKn : K ≤ n := Nat.le_of_not_lt hnK
    let stateOfMarks : (Fin K → ι) → S := fun σ ↦ M.reachStateOfMarks v σ
    let Rσ : (Fin K → ι) → Set (JumpClockSpace ι) := fun σ ↦
      R_exc v ∩ ⋂ j : Fin K, {ω | M.markAtStep v ω j.val = σ j}
    have hR_union : R_exc v = ⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Rσ σ := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, exists_true_left, Rσ]
      exact ⟨fun h ↦ ⟨fun j ↦ M.markAtStep v ω j.val, h, fun _ ↦ rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hRσ_pre : ∀ σ, IsPrefixMeasurableSet K (Rσ σ) := fun σ ↦ by
      have hi : IsPrefixMeasurableSet K (⋂ j ∈ (Finset.univ : Finset (Fin K)),
          {ω : JumpClockSpace ι | M.markAtStep v ω j.val = σ j}) :=
        isPrefixMeasurableSet_biInter _ fun j _ ↦
          (M.isPrefixMeasurableSet_step_mark_pred v j.val (fun _ i ↦ i = σ j)).mono_le j.isLt
      simpa [Rσ] using hR_pre.inter hi
    have hdisj_R : ((Finset.univ : Finset (Fin K → ι)) : Set (Fin K → ι)).PairwiseDisjoint Rσ :=
      fun σ₁ _ σ₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun j ↦
        (Set.mem_iInter.mp h1.2 j).symm.trans (Set.mem_iInter.mp h2.2 j))
    let Gσ : (Fin K → ι) → Set (JumpClockSpace ι) := fun σ ↦
      Rσ σ ∩ shiftJumpClock K ⁻¹' M.avoidWithin θ (stateOfMarks σ) (n - K) s
    have hG_disj : ((Finset.univ : Finset (Fin K → ι)) : Set (Fin K → ι)).PairwiseDisjoint Gσ :=
      fun σ₁ _ σ₂ _ hne ↦
        (hdisj_R (Finset.mem_univ σ₁) (Finset.mem_univ σ₂) hne).mono
          Set.inter_subset_left Set.inter_subset_left
    have hG_sub : (⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Gσ σ) ⊆ M.avoidWithin θ v n s := by
      intro ω hω m hm1 hmn hmθ
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_preimage,
        exists_true_left, Gσ] at hω
      rcases hω with ⟨σ, ⟨hRω, hmk⟩, hshift⟩
      have hstK : M.stateAtStep v ω K = stateOfMarks σ :=
        M.stateAtStep_eq_reachStateOfMarks v ω K σ fun j ↦ Set.mem_iInter.mp hmk j
      have hKm : K < m := by
        by_contra hle
        rw [not_lt] at hle
        rcases lt_or_eq_of_le hle with hmK | rfl
        · exact hdisj.notMem_of_mem_left (hR_avoid ω hRω m hmK) hmθ
        · exact hdisj.notMem_of_mem_left (hLA (hR_ret ω hRω)) hmθ
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_lt hKm
      have hm_eq : m = (m' + 1) + K := by omega
      have hst_shift : M.stateAtStep (stateOfMarks σ) (shiftJumpClock K ω) (m' + 1) ∈ θ := by
        rwa [← hstK, M.stateAtStep_shiftJumpClock, ← hm_eq]
      have hs_lt := hshift (m' + 1) (Nat.succ_le_succ (Nat.zero_le m')) (by omega) hst_shift
      have hjt_le : M.jumpTime (stateOfMarks σ) (shiftJumpClock K ω) (m' + 1) ≤
          M.jumpTime v ω m := by
        rw [← hstK, M.jumpTime_shiftJumpClock, ← hm_eq]
        exact sub_le_self _ (M.jumpTime_nonneg v ω K)
      exact hs_lt.trans_le hjt_le
    rw [ENNReal.ofReal_mul h1ε]
    calc
      ENNReal.ofReal (1 - ε) * ENNReal.ofReal (Real.exp (-C * s))
          ≤ markJumpClockMeasure ι (R_exc v) * ENNReal.ofReal (Real.exp (-C * s)) := by
        gcongr
      _ = (∑ σ : Fin K → ι, markJumpClockMeasure ι (Rσ σ)) *
          ENNReal.ofReal (Real.exp (-C * s)) := by
        congr 1
        rw [hR_union, measure_biUnion_finset hdisj_R fun σ _ ↦ (hRσ_pre σ).measurableSet]
      _ = ∑ σ : Fin K → ι, markJumpClockMeasure ι (Rσ σ) * ENNReal.ofReal (Real.exp (-C * s)) :=
        Finset.sum_mul ..
      _ ≤ ∑ σ : Fin K → ι, markJumpClockMeasure ι (Gσ σ) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        change markJumpClockMeasure ι (Rσ σ) * ENNReal.ofReal (Real.exp (-C * s)) ≤
          markJumpClockMeasure ι (Rσ σ ∩ shiftJumpClock K ⁻¹'
            M.avoidWithin θ (stateOfMarks σ) (n - K) s)
        rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hRσ_pre σ)
          (M.measurableSet_avoidWithin θ _ _ _)]
        by_cases hne : (Rσ σ).Nonempty
        · obtain ⟨ω₀, hω₀⟩ := hne
          have hstL : stateOfMarks σ ∈ L := by
            dsimp only [stateOfMarks]
            rw [← M.stateAtStep_eq_reachStateOfMarks v ω₀ K σ fun j ↦ Set.mem_iInter.mp hω₀.2 j]
            exact hR_ret ω₀ hω₀.1
          gcongr
          exact ih (n - K) (Nat.sub_le n K) (stateOfMarks σ) hstL s hs
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = markJumpClockMeasure ι (⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Gσ σ) :=
        (measure_biUnion_finset hG_disj fun σ _ ↦ (hRσ_pre σ).measurableSet.inter
          ((M.measurableSet_avoidWithin θ _ _ _).preimage (measurable_shiftJumpClock K))).symm
      _ ≤ markJumpClockMeasure ι (M.avoidWithin θ v n s) := measure_mono hG_sub

private theorem avoidWithin_step_bound
    (L A θ : Set S) (hLA : L ⊆ A) (hdisj : Disjoint A θ)
    (isStay isBad : S → ι → Prop)
    [∀ s i, Decidable (isStay s i)] [∀ s i, Decidable (isBad s i)]
    (hstay_closed : ∀ s ∈ L, ∀ i : ι, isStay s i → M.step i s ∈ L)
    {Λ_bad Λ_exc : ℝ}
    (hrate_bad : ∀ s ∈ L, (∑ i : ι, if isBad s i then M.rate s i else 0) ≤ Λ_bad)
    (hrate_exc : ∀ s ∈ L, (∑ i : ι, if ¬ isStay s i ∧ ¬ isBad s i then M.rate s i else 0) ≤ Λ_exc)
    {K : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R_exc : S → Set (JumpClockSpace ι))
    (hR_pre : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      IsPrefixMeasurableSet K (R_exc (M.step i s)))
    (hR_prob : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      ENNReal.ofReal (1 - ε) ≤ markJumpClockMeasure ι (R_exc (M.step i s)))
    (hR_avoid : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      ∀ ω ∈ R_exc (M.step i s), ∀ j < K, M.stateAtStep (M.step i s) ω j ∈ A)
    (hR_ret : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      ∀ ω ∈ R_exc (M.step i s), M.stateAtStep (M.step i s) ω K ∈ L)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : Λ_bad + ε * Λ_exc ≤ C) :
    ∀ n : ℕ, ∀ u ∈ L, ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (Real.exp (-C * t)) ≤ markJumpClockMeasure ι (M.avoidWithin θ u n t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    rcases n with _ | n
    · intro u _ t ht
      rw [show M.avoidWithin θ u 0 t = Set.univ by
        ext ω; simp only [avoidWithin, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro m hm1 hm0; omega, measure_univ]
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC0) ht))
    · intro u hu t ht
      let ih' : ∀ k ≤ n, ∀ v ∈ L, ∀ s : ℝ, 0 ≤ s →
          ENNReal.ofReal (Real.exp (-C * s)) ≤ markJumpClockMeasure ι (M.avoidWithin θ v k s) :=
        fun k hk ↦ ih k (Nat.lt_succ_of_le hk)
      let q := M.totalRate u
      have hq : 0 < q := M.totalRate_pos u
      let S_stay : Finset ι := Finset.univ.filter (isStay u)
      let S_exc : Finset ι := Finset.univ.filter fun i ↦
        ¬ isStay u i ∧ ¬ isBad u i ∧ (R_exc (M.step i u)).Nonempty
      let H_step : ι → Set ((ι → ℝ) × JumpClockSpace ι) := fun i ↦
        {p | M.stepHold u p.1 ≤ t ∧ M.stepMark u p.1 = i ∧
          p.2 ∈ M.avoidWithin θ (M.step i u) n (t - M.stepHold u p.1)}
      have hH_meas : ∀ i : ι, MeasurableSet (H_step i) := fun i ↦ by
        let G : ℕ → Set ((ι → ℝ) × JumpClockSpace ι) := fun m ↦
          {p | M.stateAtStep (M.step i u) p.2 m ∉ θ} ∪
            {p | t - M.stepHold u p.1 < M.jumpTime (M.step i u) p.2 m}
        have hG_meas : ∀ m, MeasurableSet (G m) := fun m ↦
          ((M.isPrefixMeasurableSet_stateAtStep_pred (M.step i u) m (· ∉ θ)).measurableSet.preimage
            measurable_snd).union (measurableSet_lt (measurable_const.sub
              ((M.measurable_stepHold u).comp measurable_fst))
              ((M.measurable_jumpTime (M.step i u) m).comp measurable_snd))
        have hEq : H_step i = {p | M.stepHold u p.1 ≤ t} ∩ {p | M.stepMark u p.1 = i} ∩
            ⋂ m ∈ Finset.Icc 1 n, G m := by
          ext p
          simp only [H_step, G, avoidWithin, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Icc,
            Set.mem_union, Set.mem_ofPred_eq, and_assoc]
          refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
          exact ⟨fun h m hm ↦ if hθ : M.stateAtStep (M.step i u) p.2 m ∈ θ then
              Or.inr (h m hm.1 hm.2 hθ) else Or.inl hθ,
            fun h m hm1 hmn hθ ↦ (h m ⟨hm1, hmn⟩).resolve_left fun hn ↦ hn hθ⟩
        rw [hEq]
        exact ((measurableSet_le ((M.measurable_stepHold u).comp measurable_fst)
          measurable_const).inter ((M.measurableSet_stepMark_eq u i).preimage
            measurable_fst)).inter (Finset.measurableSet_biInter _ fun m _ ↦ hG_meas m)
      let φ : JumpClockSpace ι → (ι → ℝ) × JumpClockSpace ι := fun ω ↦ (ω 0, shiftJumpClock 1 ω)
      have hφ_meas : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_shiftJumpClock 1)
      have hφ_map : (markJumpClockMeasure ι).map φ =
          (jumpClockStepMeasure ι).prod (markJumpClockMeasure ι) := by
        let ψ : (Fin 1 → ι → ℝ) × JumpClockSpace ι → (ι → ℝ) × JumpClockSpace ι :=
          Prod.map (fun p ↦ p 0) id
        have hψ : Measurable ψ := (measurable_pi_apply 0).prodMap measurable_id
        have hpre : Measurable fun ω : JumpClockSpace ι ↦ fun j : Fin 1 ↦ ω j :=
          Measurable.of_eval fun j : Fin 1 ↦ measurable_pi_apply j.val
        rw [show φ = ψ ∘ (fun ω ↦ (fun j : Fin 1 ↦ ω j, shiftJumpClock 1 ω)) from rfl,
          ← Measure.map_map hψ (hpre.prodMk (measurable_shiftJumpClock 1)),
          map_prefix_prod_shiftJumpClock (ι := ι) 1,
          ← Measure.map_prod_map _ _ (measurable_pi_apply 0) measurable_id,
          Measure.map_id, Measure.map_map (measurable_pi_apply 0) hpre]
        congr 1
        exact (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq
      let E₀ : Set (JumpClockSpace ι) := {ω | t < M.stepHold u (ω 0)}
      have hE₀_meas : MeasurableSet E₀ :=
        (measurableSet_lt measurable_const (M.measurable_stepHold u)).preimage
          (measurable_pi_apply 0)
      have hstay_step : ∀ i ∈ S_stay, M.step i u ∉ θ := fun i hi ↦
        hdisj.notMem_of_mem_left (hLA (hstay_closed u hu i (Finset.mem_filter.mp hi).2))
      have hexc_step : ∀ i ∈ S_exc, M.step i u ∉ θ := fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨_, hi_stay, hi_bad, ω₀, hω₀⟩
        rcases Nat.eq_zero_or_pos K with rfl | hKpos
        · exact hdisj.notMem_of_mem_left (hLA <| by
            have hret := hR_ret u hu i hi_stay hi_bad ω₀ hω₀
            rwa [M.stateAtStep_zero] at hret)
        · exact hdisj.notMem_of_mem_left <| by
            have hav := hR_avoid u hu i hi_stay hi_bad ω₀ hω₀ 0 hKpos
            rwa [M.stateAtStep_zero] at hav
      have hsub_all :
          E₀ ∪ (⋃ i ∈ (S_stay ∪ S_exc), φ ⁻¹' H_step i) ⊆ M.avoidWithin θ u (n + 1) t := by
        intro ω hω m hm1 hmn hmθ
        rcases hω with h0 | h1
        · have hm1' : M.jumpTime u ω 1 ≤ M.jumpTime u ω m := M.jumpTime_mono u ω hm1
          have hj1 : M.jumpTime u ω 1 = M.stepHold u (ω 0) := by simp [jumpTime_succ]
          exact h0.trans_le (hj1 ▸ hm1')
        · simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, H_step, φ] at h1
          rcases h1 with ⟨i, hi, hle, hmk, hav⟩
          have hst1 : M.stateAtStep u ω 1 = M.step i u := by simp [stateAtStep_succ, hmk]
          have hvθ : M.step i u ∉ θ := by
            rcases Finset.mem_union.mp hi with hi | hi
            · exact hstay_step i hi
            · exact hexc_step i hi
          have hm2 : 2 ≤ m := by
            by_contra hlt; have hm_eq : m = 1 := by omega
            rw [hm_eq, hst1] at hmθ; exact hvθ hmθ
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have hst_m' : M.stateAtStep (M.step i u) (shiftJumpClock 1 ω) m' ∈ θ := by
            rwa [← hst1, M.stateAtStep_shiftJumpClock]
          have hs_lt := hav m' (by omega) (by omega) hst_m'
          rw [← hst1, M.jumpTime_shiftJumpClock,
            show M.jumpTime u ω 1 = M.stepHold u (ω 0) by simp [jumpTime_succ]] at hs_lt
          linarith
      have hE₀_disj : Disjoint E₀ (⋃ i ∈ (S_stay ∪ S_exc), φ ⁻¹' H_step i) :=
        Set.disjoint_left.mpr fun ω h0 h1 ↦ by
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, H_step, φ] at h1
          rcases h1 with ⟨_, _, hle, _⟩
          exact not_lt_of_ge hle h0
      have hHi_disj : ((S_stay ∪ S_exc : Finset ι) : Set ι).PairwiseDisjoint
          (fun i ↦ φ ⁻¹' H_step i) := fun i₁ _ i₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (h1.2.1.symm.trans h2.2.1)
      have hS_disj : Disjoint S_stay S_exc := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h2.1 h1
      have hE₀_val : markJumpClockMeasure ι E₀ = ENNReal.ofReal (Real.exp (-q * t)) := by
        rw [show E₀ = (fun ω : JumpClockSpace ι ↦ ω 0) ⁻¹' {w | t < M.stepHold u w} from rfl,
          ← Measure.map_apply (measurable_pi_apply 0)
            (measurableSet_lt measurable_const (M.measurable_stepHold u)),
          (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq]
        exact M.jumpClockStepMeasure_stepHold_gt u ht
      let Ival : ℝ := q * Real.exp (-C * t) * ∫ s in (0 : ℝ)..t, Real.exp ((C - q) * s)
      have hIval_nn : 0 ≤ Ival := mul_nonneg (mul_nonneg hq.le (Real.exp_nonneg _))
        (intervalIntegral.integral_nonneg ht fun _ _ ↦ Real.exp_nonneg _)
      have hH_prod : ∀ i : ι, markJumpClockMeasure ι (φ ⁻¹' H_step i) =
          ∫⁻ w in {w | M.stepHold u w ≤ t ∧ M.stepMark u w = i},
            markJumpClockMeasure ι (M.avoidWithin θ (M.step i u) n (t - M.stepHold u w))
              ∂(jumpClockStepMeasure ι) := fun i ↦ by
        have hS_meas : MeasurableSet {w : ι → ℝ | M.stepHold u w ≤ t ∧ M.stepMark u w = i} :=
          (measurableSet_le (M.measurable_stepHold u) measurable_const).inter
            (M.measurableSet_stepMark_eq u i)
        rw [← Measure.map_apply hφ_meas (hH_meas i), hφ_map, Measure.prod_apply (hH_meas i),
          ← lintegral_indicator hS_meas]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : M.stepHold u w ≤ t ∧ M.stepMark u w = i
        · rw [Set.indicator_of_mem hw, show Prod.mk w ⁻¹' H_step i =
              M.avoidWithin θ (M.step i u) n (t - M.stepHold u w) by
            ext ω'; dsimp only [H_step]
            exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hw.1, hw.2, h⟩⟩]
        · rw [Set.indicator_of_notMem hw, show Prod.mk w ⁻¹' H_step i = ∅ by
            ext ω'; dsimp only [H_step]
            exact iff_false_intro fun ⟨h1, h2, _⟩ ↦ hw ⟨h1, h2⟩, measure_empty]
      have hstay_bound : ∀ i ∈ S_stay,
          ENNReal.ofReal ((M.rate u i / q) * Ival) ≤ markJumpClockMeasure ι (φ ⁻¹' H_step i) :=
        fun i hi ↦ by
          rw [hH_prod i, M.setLIntegral_stepHold_Iic_exp u i hC0 ht]
          refine setLIntegral_mono' ((measurableSet_le (M.measurable_stepHold u)
            measurable_const).inter (M.measurableSet_stepMark_eq u i)) fun w hw ↦ ?_
          exact ih' n le_rfl (M.step i u) (hstay_closed u hu i (Finset.mem_filter.mp hi).2)
            (t - M.stepHold u w) (sub_nonneg.mpr hw.1)
      have hexc_bound : ∀ i ∈ S_exc,
          ENNReal.ofReal ((1 - ε) * (M.rate u i / q) * Ival) ≤
            markJumpClockMeasure ι (φ ⁻¹' H_step i) := fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨_, hi_stay, hi_bad, _⟩
        rw [hH_prod i, mul_assoc, ENNReal.ofReal_mul (sub_nonneg.mpr hε1),
          M.setLIntegral_stepHold_Iic_exp u i hC0 ht, ← lintegral_const_mul _ (by
            exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_const.sub (M.measurable_stepHold u))))))]
        refine setLIntegral_mono' ((measurableSet_le (M.measurable_stepHold u)
          measurable_const).inter (M.measurableSet_stepMark_eq u i)) fun w hw ↦ ?_
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hε1)]
        exact M.avoidWithin_excursion_bound L A θ hLA hdisj K ε hε1 R_exc C hC0 n ih'
          (M.step i u) (hR_pre u hu i hi_stay hi_bad) (hR_prob u hu i hi_stay hi_bad)
          (hR_avoid u hu i hi_stay hi_bad) (hR_ret u hu i hi_stay hi_bad)
          (t - M.stepHold u w) (sub_nonneg.mpr hw.1)
      let q_stay : ℝ := ∑ i ∈ S_stay, M.rate u i
      let q_exc_nz : ℝ := ∑ i ∈ S_exc, M.rate u i
      let q_exc : ℝ := ∑ i : ι, if ¬ isStay u i ∧ ¬ isBad u i then M.rate u i else 0
      let q_bad : ℝ := ∑ i : ι, if isBad u i then M.rate u i else 0
      have hq_stay_nn : 0 ≤ q_stay := Finset.sum_nonneg fun i _ ↦ (M.rate_pos u i).le
      have hq_exc_nn : 0 ≤ q_exc_nz := Finset.sum_nonneg fun i _ ↦ (M.rate_pos u i).le
      have h1ε_exc : (1 - ε) * q_exc_nz = (1 - ε) * q_exc := by
        by_cases hall : ∀ i : ι, ¬ isStay u i → ¬ isBad u i → (R_exc (M.step i u)).Nonempty
        · congr 1
          rw [show q_exc = ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ isStay u i ∧ ¬ isBad u i),
              M.rate u i from (Finset.sum_filter _ _).symm]
          refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_exc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hall i h1 h2⟩⟩
        · push Not at hall
          rcases hall with ⟨i₀, hi0_stay, hi0_bad, hempty⟩
          have hzero : ENNReal.ofReal (1 - ε) ≤ 0 := by
            simpa [hempty] using hR_prob u hu i₀ hi0_stay hi0_bad
          have h1ε0 : 1 - ε = 0 :=
            le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hzero bot_le))
              (sub_nonneg.mpr hε1)
          simp [h1ε0]
      have hq_split : q - q_bad ≤ q_stay + q_exc := by
        have hsum_all : q = ∑ i : ι, M.rate u i := M.totalRate_apply u
        have hle_sum : ∀ i : ι, M.rate u i ≤
            (if isStay u i then M.rate u i else 0) +
            (if ¬ isStay u i ∧ ¬ isBad u i then M.rate u i else 0) +
            (if isBad u i then M.rate u i else 0) := fun i ↦ by
          by_cases h1 : isStay u i <;> by_cases h2 : isBad u i <;>
            simp [h1, h2, (M.rate_pos u i).le]
        have htot : q ≤ q_stay + q_exc + q_bad := by
          rw [hsum_all]
          calc
            ∑ i : ι, M.rate u i
                ≤ ∑ i : ι, ((if isStay u i then M.rate u i else 0) +
                    (if ¬ isStay u i ∧ ¬ isBad u i then M.rate u i else 0) +
                    (if isBad u i then M.rate u i else 0)) := Finset.sum_le_sum fun i _ ↦ hle_sum i
            _ = q_stay + q_exc + q_bad := by
              simp only [Finset.sum_add_distrib, q_stay, S_stay, Finset.sum_filter, q_exc, q_bad]
        linarith
      have hbad_le : q_bad ≤ Λ_bad := hrate_bad u hu
      have hexc_le : q_exc ≤ Λ_exc := hrate_exc u hu
      have hqC_sub : q - C ≤ q_stay + (1 - ε) * q_exc := by nlinarith
      have hreal_ineq : Real.exp (-C * t) ≤
          Real.exp (-q * t) + ((q_stay / q) * Ival + (1 - ε) * (q_exc_nz / q) * Ival) := by
        have hrewrite : (q_stay / q) * Ival + (1 - ε) * (q_exc_nz / q) * Ival =
            (q_stay + (1 - ε) * q_exc) * (Real.exp (-C * t) *
              ∫ s in (0 : ℝ)..t, Real.exp ((C - q) * s)) := by
          have hqne : q ≠ 0 := hq.ne'
          calc
            (q_stay / q) * Ival + (1 - ε) * (q_exc_nz / q) * Ival
                = (q_stay + (1 - ε) * q_exc_nz) * (Ival / q) := by ring
            _ = (q_stay + (1 - ε) * q_exc) * (Real.exp (-C * t) *
                ∫ s in (0 : ℝ)..t, Real.exp ((C - q) * s)) := by
              rw [h1ε_exc]; dsimp [Ival]; field_simp
        rw [hrewrite]
        exact integral_exp_survival_identity hqC_sub ht
      have hsum_stay : ENNReal.ofReal ((q_stay / q) * Ival) ≤
          ∑ i ∈ S_stay, markJumpClockMeasure ι (φ ⁻¹' H_step i) := by
        have heq : (q_stay / q) * Ival = ∑ i ∈ S_stay, (M.rate u i / q) * Ival := by
          dsimp [q_stay]; rw [Finset.sum_div, Finset.sum_mul]
        rw [heq, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (div_nonneg (M.rate_pos u i).le hq.le) hIval_nn]
        exact Finset.sum_le_sum hstay_bound
      have hsum_exc : ENNReal.ofReal ((1 - ε) * (q_exc_nz / q) * Ival) ≤
          ∑ i ∈ S_exc, markJumpClockMeasure ι (φ ⁻¹' H_step i) := by
        have heq : (1 - ε) * (q_exc_nz / q) * Ival =
            ∑ i ∈ S_exc, (1 - ε) * (M.rate u i / q) * Ival := by
          dsimp [q_exc_nz]
          rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        rw [heq, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (div_nonneg (M.rate_pos u i).le hq.le))
            hIval_nn]
        exact Finset.sum_le_sum hexc_bound
      have hunion_meas : MeasurableSet (⋃ i ∈ (S_stay ∪ S_exc), φ ⁻¹' H_step i) :=
        Finset.measurableSet_biUnion _ fun i _ ↦ (hH_meas i).preimage hφ_meas
      calc
        ENNReal.ofReal (Real.exp (-C * t))
            ≤ ENNReal.ofReal (Real.exp (-q * t) +
                ((q_stay / q) * Ival + (1 - ε) * (q_exc_nz / q) * Ival)) :=
          ENNReal.ofReal_le_ofReal hreal_ineq
        _ = ENNReal.ofReal (Real.exp (-q * t)) +
              (ENNReal.ofReal ((q_stay / q) * Ival) +
                ENNReal.ofReal ((1 - ε) * (q_exc_nz / q) * Ival)) := by
          rw [ENNReal.ofReal_add (Real.exp_nonneg _) (add_nonneg
            (mul_nonneg (div_nonneg hq_stay_nn hq.le) hIval_nn)
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (div_nonneg hq_exc_nn hq.le)) hIval_nn)),
            ENNReal.ofReal_add (mul_nonneg (div_nonneg hq_stay_nn hq.le) hIval_nn)
              (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (div_nonneg hq_exc_nn hq.le)) hIval_nn)]
        _ ≤ markJumpClockMeasure ι E₀ +
              ((∑ i ∈ S_stay, markJumpClockMeasure ι (φ ⁻¹' H_step i)) +
                (∑ i ∈ S_exc, markJumpClockMeasure ι (φ ⁻¹' H_step i))) := by
          rw [hE₀_val]; gcongr
        _ = markJumpClockMeasure ι (E₀ ∪ ⋃ i ∈ (S_stay ∪ S_exc), φ ⁻¹' H_step i) := by
          rw [measure_union hE₀_disj hunion_meas,
            measure_biUnion_finset hHi_disj fun i _ ↦ (hH_meas i).preimage hφ_meas,
            Finset.sum_union hS_disj]
        _ ≤ markJumpClockMeasure ι (M.avoidWithin θ u (n + 1) t) := measure_mono hsub_all

/-- **Geometric excursion survival bound**: from `u ∈ L`, if stay transitions stay in `L`, bad
transitions out of `L` have total rate at most `Λ_bad`, remaining excursion transitions have total
rate at most `Λ_exc` and return to `L` within `K` steps inside `A` with probability at least
`1 - ε`, and `M` is non-explosive on `L`, then
`exp (-(Λ_bad + ε * Λ_exc) * t) ≤ P_u(R(u, θ) > t)` for every `t ≥ 0`. -/
theorem markJumpClockMeasure_hittingTime_gt_of_excursion_avoid
    (L A θ : Set S) (hLA : L ⊆ A) (hdisj : Disjoint A θ)
    (isStay isBad : S → ι → Prop)
    [∀ s i, Decidable (isStay s i)] [∀ s i, Decidable (isBad s i)]
    (hstay_closed : ∀ s ∈ L, ∀ i : ι, isStay s i → M.step i s ∈ L)
    {Λ_bad Λ_exc : ℝ} (hΛ_bad : 0 ≤ Λ_bad) (hΛ_exc : 0 ≤ Λ_exc)
    (hrate_bad : ∀ s ∈ L, (∑ i : ι, if isBad s i then M.rate s i else 0) ≤ Λ_bad)
    (hrate_exc : ∀ s ∈ L, (∑ i : ι, if ¬ isStay s i ∧ ¬ isBad s i then M.rate s i else 0) ≤ Λ_exc)
    {K : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R_exc : S → Set (JumpClockSpace ι))
    (hR_pre : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      IsPrefixMeasurableSet K (R_exc (M.step i s)))
    (hR_prob : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      ENNReal.ofReal (1 - ε) ≤ markJumpClockMeasure ι (R_exc (M.step i s)))
    (hR_avoid : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      ∀ ω ∈ R_exc (M.step i s), ∀ j < K, M.stateAtStep (M.step i s) ω j ∈ A)
    (hR_ret : ∀ s ∈ L, ∀ i : ι, ¬ isStay s i → ¬ isBad s i →
      ∀ ω ∈ R_exc (M.step i s), M.stateAtStep (M.step i s) ω K ∈ L)
    (hexp : ∀ u ∈ L, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    {u : S} (hu : u ∈ L) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-(Λ_bad + ε * Λ_exc) * t)) ≤
      markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime u θ ω} := by
  let C : ℝ := Λ_bad + ε * Λ_exc
  have hC0 : 0 ≤ C := add_nonneg hΛ_bad (mul_nonneg hε0 hΛ_exc)
  have hstep_bd := M.avoidWithin_step_bound L A θ hLA hdisj isStay isBad hstay_closed
    hrate_bad hrate_exc hε0 hε1 R_exc hR_pre hR_prob hR_avoid hR_ret hC0 le_rfl
  have hanti : Antitone (fun n : ℕ ↦ M.avoidWithin θ u n t) :=
    fun n₁ n₂ hle _ hω m hm1 hm2 ↦ hω m hm1 (hm2.trans hle)
  have htend : Tendsto (fun n : ℕ ↦ markJumpClockMeasure ι (M.avoidWithin θ u n t)) atTop
      (𝓝 (markJumpClockMeasure ι (⋂ n : ℕ, M.avoidWithin θ u n t))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (M.measurableSet_avoidWithin θ u n t).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  have hlim : ENNReal.ofReal (Real.exp (-C * t)) ≤
      markJumpClockMeasure ι (⋂ n : ℕ, M.avoidWithin θ u n t) :=
    ge_of_tendsto htend (Eventually.of_forall fun n ↦ hstep_bd n u hu t ht)
  have hu_not : u ∉ θ := hdisj.notMem_of_mem_left (hLA hu)
  have hae : (⋂ n : ℕ, M.avoidWithin θ u n t) =ᵐ[markJumpClockMeasure ι]
      {ω | ENNReal.ofReal t < M.hittingTime u θ ω} := by
    filter_upwards [M.ae_holdAtStep_pos u, hexp u hu] with ω hpos hexp_ω
    rw [Set.mem_iInter]
    simp only [avoidWithin, Set.mem_ofPred_eq]
    rw [M.ofReal_lt_hittingTime_iff_of_pos u θ ht hpos hexp_ω]
    refine ⟨fun hall ↦ ?_, fun ⟨m₀, hm₀_lt, hav⟩ n m hm1 _ hmθ ↦ ?_⟩
    · classical
      have hex_m : ∃ m : ℕ, t < M.jumpTime u ω (m + 1) := by
        by_contra hnot
        have hle : M.explosionTime u ω ≤ ENNReal.ofReal t := by
          rw [M.explosionTime_apply]
          exact iSup_le fun m ↦ ENNReal.ofReal_le_ofReal <|
            (M.jumpTime_mono u ω (Nat.le_succ m)).trans (not_lt.mp fun hlt ↦ hnot ⟨m, hlt⟩)
        exact not_lt_of_ge (hexp_ω ▸ hle) ENNReal.ofReal_lt_top
      let m₀ := Nat.find hex_m
      refine ⟨m₀, Nat.find_spec hex_m, fun k hk hkθ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hu_not (by simpa using hkθ)
      · have hk_lt : k < m₀ + 1 := Nat.lt_succ_of_le hk
        have hk_le : M.jumpTime u ω k ≤ t := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          rw [hj]; exact not_lt.mp (Nat.find_min hex_m (by omega))
        exact not_lt_of_ge hk_le (hall k k hkpos le_rfl hkθ)
    · have hm₀_lt_m : m₀ + 1 ≤ m := not_lt.mp fun hlt ↦ hav m (Nat.lt_succ_iff.mp hlt) hmθ
      exact hm₀_lt.trans_le (M.jumpTime_mono u ω hm₀_lt_m)
  rwa [← measure_congr hae]

/-- **One-prefix exit sandwich**: if a `K`-prefix event `F` has probability at least `1 - δ`
(`0 ≤ δ`), avoids `θ` before step `K`, and enters `L` at step `K`, where every `v ∈ L` has
hitting-time survival probability at least `exp (-C * t)` (`0 ≤ C`, `0 ≤ t`), then
`P_u(R(u, θ) ≤ t) ≤ δ + C * t`. -/
theorem markJumpClockMeasure_hittingTime_le_of_prefix_excursion (u : S) (θ L : Set S) {K : ℕ}
    {F : Set (JumpClockSpace ι)} (hF : IsPrefixMeasurableSet K F)
    (havoid : ∀ ω ∈ F, ∀ j < K, M.stateAtStep u ω j ∉ θ)
    (hhit : ∀ ω ∈ F, M.stateAtStep u ω K ∈ L)
    {δ C t : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hF_prob : ENNReal.ofReal (1 - δ) ≤ markJumpClockMeasure ι F)
    (hsurv : ∀ v ∈ L,
      ENNReal.ofReal (Real.exp (-C * t)) ≤
        markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime v θ ω}) :
    markJumpClockMeasure ι {ω | M.hittingTime u θ ω ≤ ENNReal.ofReal t} ≤
      ENNReal.ofReal (δ + C * t) := by
  have hgt := M.markJumpClockMeasure_hittingTime_gt_of_prefix_hit u θ L hF havoid hhit hsurv
  have hcompl : {ω : JumpClockSpace ι | M.hittingTime u θ ω ≤ ENNReal.ofReal t} =
      {ω | ENNReal.ofReal t < M.hittingTime u θ ω}ᶜ := by
    ext ω; simp [not_lt]
  have hmeas : MeasurableSet {ω : JumpClockSpace ι | ENNReal.ofReal t < M.hittingTime u θ ω} :=
    measurableSet_lt measurable_const (M.measurable_hittingTime u θ)
  rw [hcompl, measure_compl hmeas (measure_ne_top _ _), measure_univ]
  have hprod : ENNReal.ofReal (1 - δ) * ENNReal.ofReal (Real.exp (-C * t)) ≤
      markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime u θ ω} :=
    ((by gcongr : ENNReal.ofReal (1 - δ) * ENNReal.ofReal (Real.exp (-C * t)) ≤
      markJumpClockMeasure ι F * ENNReal.ofReal (Real.exp (-C * t)))).trans hgt
  refine (tsub_le_tsub_left hprod 1).trans ?_
  by_cases hδ1 : 1 < δ
  · have h1δ : 1 - δ ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos h1δ, zero_mul, tsub_zero]
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by nlinarith)
  · have h1δ : 0 ≤ 1 - δ := by linarith
    have hprod_le : (1 - δ) * Real.exp (-C * t) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith)).trans
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) ht))
    rw [← ENNReal.ofReal_mul h1δ, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (mul_nonneg h1δ (Real.exp_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_ge : 1 - C * t ≤ Real.exp (-C * t) := by linarith [Real.add_one_le_exp (-C * t)]
    have h1m_nn : 0 ≤ 1 - Real.exp (-C * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) ht))
    nlinarith

/-- Non-vacuous finite-state excursion witness on `Fin 3`: there exists a mark-driven jump
process on the nontrivial space `Fin 3` with home set `L = {0}`, corridor `A = {0, 1}`, and
forbidden set `θ = {2}` exhibiting nontrivial excursions into `A \ L = {1}`, bad transitions into
`θ`, exponential survival `exp (-(3 / 4) * t) ≤ P_0(R(0, {2}) > t)` from `0 ∈ L`, and one-prefix
exit sandwich `P_1(R(1, {2}) ≤ t) ≤ 1 / 4 + (3 / 4) * t` from `1 ∈ A \ L` for all `t ≥ 0`. -/
theorem exists_excursion_witness_finThree :
    ∃ (M : MarkJumpProcess (Fin 3) (Fin 3)) (L A θ : Set (Fin 3)) (C : ℝ),
      Nontrivial (Fin 3) ∧ L ⊆ A ∧ Disjoint A θ ∧ (0 : Fin 3) ∈ L ∧
        (1 : Fin 3) ∈ A \ L ∧ (2 : Fin 3) ∈ θ ∧
        M.step 1 0 = 1 ∧ M.step 2 0 = 2 ∧ M.step 0 1 = 0 ∧ 0 < C ∧ C < 1 ∧
        (∀ t : ℝ, 0 ≤ t →
          ENNReal.ofReal (Real.exp (-C * t)) ≤
            markJumpClockMeasure (Fin 3) {ω | ENNReal.ofReal t < M.hittingTime 0 θ ω}) ∧
        (∀ t : ℝ, 0 ≤ t →
          markJumpClockMeasure (Fin 3) {ω | M.hittingTime 1 θ ω ≤ ENNReal.ofReal t} ≤
            ENNReal.ofReal (1 / 4 + C * t)) := by
  let M : MarkJumpProcess (Fin 3) (Fin 3) :=
    { step := fun i s ↦
        if s = 0 then (if i = 0 then 0 else if i = 1 then 1 else 2)
        else if s = 1 then (if i = 0 then 0 else if i = 1 then 1 else 2)
        else 2
      rate := fun s i ↦
        if s = 0 then (if i = 0 then 1 else if i = 1 then 1 else 1 / 2)
        else if s = 1 then (if i = 0 then 3 else 1 / 2)
        else 1
      rate_pos := fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num }
  let L : Set (Fin 3) := {0}
  let A : Set (Fin 3) := {0, 1}
  let θ : Set (Fin 3) := {2}
  have hexp : ∀ u : Fin 3, ∀ᵐ ω ∂markJumpClockMeasure (Fin 3), M.explosionTime u ω = ⊤ := fun u ↦ by
    refine M.ae_explosionTime_eq_top_of_block_rate_le (K := 1) le_rfl (Λ := 4) (by norm_num) u
      fun ω _ k ↦ ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    generalize M.stateAtStep u ω k = s₀
    generalize M.markAtStep u ω k = i₀
    fin_cases s₀ <;> fin_cases i₀ <;> norm_num [M]
  have hsurv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (Real.exp (-(3 / 4 : ℝ) * t)) ≤
      markJumpClockMeasure (Fin 3) {ω | ENNReal.ofReal t < M.hittingTime 0 θ ω} := by
    intro t ht
    have hsurv_raw := M.markJumpClockMeasure_hittingTime_gt_of_excursion_avoid L A θ
      (fun x hx ↦ by simp only [L, Set.mem_singleton_iff] at hx; subst hx; simp [A])
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [A, θ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
        rcases hx1 with rfl | rfl <;> exact absurd hx2 (by decide))
      (fun _ i ↦ i = 0) (fun _ i ↦ i = 2)
      (fun s hs i hi ↦ by
        simp only [L, Set.mem_singleton_iff] at hs; subst hs; subst hi; simp [L, M])
      (Λ_bad := 1 / 2) (Λ_exc := 1) (by norm_num) (by norm_num)
      (fun s hs ↦ by
        simp only [L, Set.mem_singleton_iff] at hs; subst hs
        norm_num [Fin.sum_univ_three, M])
      (fun s hs ↦ by
        simp only [L, Set.mem_singleton_iff] at hs; subst hs
        norm_num [Fin.sum_univ_three, M])
      (K := 1) (ε := 1 / 4) (by norm_num) (by norm_num)
      (fun s ↦ {ω | M.stepMark s (ω 0) = 0})
      (fun s _ _ _ _ ↦ isPrefixMeasurableSet_iff.mpr
        ⟨(fun p : Fin 1 → Fin 3 → ℝ ↦ p 0) ⁻¹' {w | M.stepMark (M.step _ s) w = 0},
          (M.measurableSet_stepMark_eq _ 0).preimage (measurable_pi_apply 0), rfl⟩)
      (fun s hs i hi1 hi2 ↦ by
        simp only [L, Set.mem_singleton_iff] at hs; subst hs
        match i with
        | 0 => exact absurd rfl hi1
        | 1 =>
          rw [show {ω : JumpClockSpace (Fin 3) | M.stepMark (M.step 1 0) (ω 0) = 0} =
              (fun ω ↦ ω 0) ⁻¹' {w | M.stepMark (M.step 1 0) w = 0} from rfl,
            ← Measure.map_apply (measurable_pi_apply 0) (M.measurableSet_stepMark_eq _ 0),
            (hasLaw_eval_markJumpClockMeasure (ι := Fin 3) 0).map_eq,
            M.jumpClockStepMeasure_stepMark_eq]
          norm_num [Fin.sum_univ_three, M]
        | 2 => exact absurd rfl hi2)
      (fun s hs i hi1 hi2 ω _ j hj ↦ by
        simp only [L, Set.mem_singleton_iff] at hs; subst hs
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        match i with
        | 0 => exact absurd rfl hi1
        | 1 => simp [A, M]
        | 2 => exact absurd rfl hi2)
      (fun s hs i hi1 hi2 ω hω ↦ by
        simp only [L, Set.mem_singleton_iff] at hs; subst hs
        match i with
        | 0 => exact absurd rfl hi1
        | 1 =>
          have hstep1 : M.step 1 0 = 1 := by simp [M]
          rw [M.stateAtStep_succ, M.stateAtStep_zero, hstep1]
          rw [Set.mem_ofPred_eq, hstep1] at hω
          rw [hω]; simp [L, M]
        | 2 => exact absurd rfl hi2)
      (fun u _ ↦ hexp u) (Set.mem_singleton 0) ht
    simpa only [show (1 / 2 : ℝ) + 1 / 4 * 1 = 3 / 4 by norm_num] using hsurv_raw
  refine ⟨M, L, A, θ, 3 / 4, inferInstance,
    fun x hx ↦ by simp only [L, Set.mem_singleton_iff] at hx; subst hx; simp [A],
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [A, θ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> exact absurd hx2 (by decide),
    rfl, ⟨Or.inr rfl, by decide⟩, rfl, by simp [M], by simp [M], by simp [M],
    by norm_num, by norm_num, hsurv, fun t ht ↦ ?_⟩
  let F : Set (JumpClockSpace (Fin 3)) := {ω | M.stepMark 1 (ω 0) = 0}
  have hF_pre : IsPrefixMeasurableSet 1 F := isPrefixMeasurableSet_iff.mpr
    ⟨(fun p : Fin 1 → Fin 3 → ℝ ↦ p 0) ⁻¹' {w | M.stepMark 1 w = 0},
      (M.measurableSet_stepMark_eq 1 0).preimage (measurable_pi_apply 0), rfl⟩
  have hF_prob : ENNReal.ofReal (1 - (1 / 4 : ℝ)) ≤ markJumpClockMeasure (Fin 3) F := by
    rw [show F = (fun ω : JumpClockSpace (Fin 3) ↦ ω 0) ⁻¹' {w | M.stepMark 1 w = 0} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (M.measurableSet_stepMark_eq 1 0),
      (hasLaw_eval_markJumpClockMeasure (ι := Fin 3) 0).map_eq,
      M.jumpClockStepMeasure_stepMark_eq]
    norm_num [Fin.sum_univ_three, M]
  exact M.markJumpClockMeasure_hittingTime_le_of_prefix_excursion 1 θ L hF_pre
    (fun ω _ j hj ↦ by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simp [θ])
    (fun ω hω ↦ by rw [M.stateAtStep_succ, M.stateAtStep_zero, hω]; simp [L, M])
    (by norm_num) (by norm_num) ht hF_prob fun v hv ↦ by
      simp only [L, Set.mem_singleton_iff] at hv; subst hv; exact hsurv t ht

end ExcursionSurvival

end MarkJumpProcess
end ProbabilityTheory
