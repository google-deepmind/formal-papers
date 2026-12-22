/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.InfiniteVolume
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Truncation
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Homogeneous Poisson Lattice Law and Synchronous Capacity-Excess Pre-Toppling

This module defines the homogeneous i.i.d. Poisson initial configuration law `poissonLatticeLaw d r`
on `ℤ^d` (`Fin d → ℤ`), establishes its ergodicity and mean density `(r : ℝ)` in all dimensions
`d ≥ 1`, proves the exact one-step forced-move least-action odometer bound (valid even when the
target site capacity is zero), and constructs the finite-volume greedy capacity replay together with
its domination by the synchronous whole-space capacity-excess odometer `capExcessOdom`.

## Main definitions

- `PaperLib.ProbabilityTheory.poissonLatticeLaw`: homogeneous i.i.d. `Po(r)` initial configuration
  law on `ℤ^d`.
- `PaperLib.ProbabilityTheory.capReplay`, `PaperLib.ProbabilityTheory.capTraceEvent`: finite-volume
  greedy capacity-excess pre-toppling replay and prefix trace event.
- `PaperLib.ProbabilityTheory.capExcessFires`, `PaperLib.ProbabilityTheory.capExcessState`,
  `PaperLib.ProbabilityTheory.capExcessCount`, `PaperLib.ProbabilityTheory.capExcessOdom`:
  whole-space synchronous capacity-excess pre-toppling dynamics.

## Main results

- `PaperLib.ProbabilityTheory.isErgodicInitialLawOfDensity_poissonLatticeLaw`:
  `poissonLatticeLaw d r` is an ergodic initial law of density `(r : ℝ)`.
- `PaperLib.ProbabilityTheory.leastActionMoveOdometer_le_of_capReplay`: finite-box odometer upper
  bound along `capReplay` in terms of `shiftStack`.
- `PaperLib.ProbabilityTheory.exists_capReplay_support`: termination of `capReplay` under escape
  paths and unbounded nearest-neighbor step counts.
- `PaperLib.ProbabilityTheory.capReplay_le_capExcessOdom`: domination of the finite-box replay
  odometer by `capExcessOdom`.

## References

* L. T. Rolla, V. Sidoravicius, and O. Zindy, *Universality and sharpness in activated random
  walks*, Ann. Henri Poincaré 20 (2019), 1823–1835, Lemma 2.
* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Homogeneous Poisson Lattice Law and Ergodicity -/

section PoissonLatticeLaw

/-- Homogeneous i.i.d. Poisson initial configuration law on `ℤ^d` with intensity `r : ℝ≥0`. -/
noncomputable def poissonLatticeLaw (d : ℕ) (r : ℝ≥0) : Measure ((Fin d → ℤ) → ℕ) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ poissonMeasure r

/-- Definitional expansion of `poissonLatticeLaw`. -/
theorem poissonLatticeLaw_def (d : ℕ) (r : ℝ≥0) :
    poissonLatticeLaw d r = Measure.infinitePi fun _ : Fin d → ℤ ↦ poissonMeasure r := by rfl

/-- `poissonLatticeLaw d r` is a probability measure. -/
instance isProbabilityMeasure_poissonLatticeLaw (d : ℕ) (r : ℝ≥0) :
    IsProbabilityMeasure (poissonLatticeLaw d r) := by
  rw [poissonLatticeLaw_def]; infer_instance

/-- `poissonLatticeLaw d r` is `ℤ^d`-shift-invariant. -/
theorem isLatticeShiftInvariant_poissonLatticeLaw (d : ℕ) (r : ℝ≥0) :
    IsLatticeShiftInvariant d (poissonLatticeLaw d r) := by
  rw [poissonLatticeLaw_def]
  exact measurePreserving_latticeShift_infinitePi (poissonMeasure r)

/-- `poissonLatticeLaw d r` is ergodic under `ℤ^d` spatial shifts for `d ≥ 1`. -/
theorem isErgodicLatticeShift_poissonLatticeLaw (d : ℕ) [NeZero d] (r : ℝ≥0) :
    IsErgodicLatticeShift d (poissonLatticeLaw d r) := by
  rw [poissonLatticeLaw_def]
  refine ⟨inferInstance, measurePreserving_latticeShift_infinitePi (poissonMeasure r),
    fun s hs hinv ↦ ?_⟩
  let ν₀ : Measure ((Fin d → ℤ) → Unit) := Measure.dirac (fun _ ↦ ())
  let E : Set (((Fin d → ℤ) → Unit) × ((Fin d → ℤ) → ℕ)) := Set.univ ×ˢ s
  have hEq : (ν₀.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ poissonMeasure r)) E =
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ poissonMeasure r) s := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [← hEq]
  exact prod_infinitePi_ergodic_zero_one (isErgodicLatticeShift_dirac_const d ())
    (poissonMeasure r) (MeasurableSet.univ.prod hs) fun h ↦ by
      ext ⟨_, g⟩; simpa [E, prodLatticeShift_apply] using congrArg (fun S ↦ g ∈ S) (hinv h)

/-- `poissonLatticeLaw d r` is an ergodic initial law of density `(r : ℝ)` for `d ≥ 1`. -/
theorem isErgodicInitialLawOfDensity_poissonLatticeLaw (d : ℕ) [NeZero d] (r : ℝ≥0) :
    IsErgodicInitialLawOfDensity d (poissonLatticeLaw d r) (r : ℝ) := by
  have hint_p : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r 1
  have hmap : (poissonLatticeLaw d r).map (fun η : (Fin d → ℤ) → ℕ ↦ η 0) =
      poissonMeasure r := by
    rw [poissonLatticeLaw_def]
    exact Measure.infinitePi_map_eval (μ := fun _ : Fin d → ℤ ↦ poissonMeasure r) 0
  refine ⟨isErgodicLatticeShift_poissonLatticeLaw d r, ?_, ?_⟩
  · exact (integrable_map_measure (by rw [hmap]; exact hint_p.aestronglyMeasurable)
      (measurable_pi_apply 0).aemeasurable).mp (by rw [hmap]; exact hint_p)
  · have h1 := integral_map_of_stronglyMeasurable (μ := poissonLatticeLaw d r)
      (measurable_pi_apply (0 : Fin d → ℤ))
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).stronglyMeasurable
    rw [hmap, TauCeti.Probability.integral_natCast_poissonMeasure r] at h1
    exact h1.symm

end PoissonLatticeLaw

/-! ### 2. One-Step Forced-Move Odometer Bound and Finite-Box Capacity Replay -/

section ForcedMoveAndCapReplay

private def forcedStepConfig {V : Type*} [DecidableEq V] (Λ : Finset V) (x y : V)
    (η : V → ℕ) : V → ℕ :=
  fun z ↦ if z = x then (if y = x then η x else η x - 1)
    else if z = y then (if y ∈ Λ then η y + 1 else η y) else η z

private lemma stepCount_congr_site {V : Type*} [DecidableEq V] (ξ₁ ξ₂ : V → ℕ → V) (u w : V)
    (h : ∀ j, ξ₁ u j = ξ₂ u j) (k : ℕ) :
    stepCount ξ₁ u w k = stepCount ξ₂ u w k := by
  induction k with
  | zero => simp [stepCount_zero]
  | succ k ih => rw [stepCount_succ, stepCount_succ, ih, h k]

private lemma stepCount_shift_one {V : Type*} [DecidableEq V] (ξ : V → ℕ → V) (x w : V) (k : ℕ) :
    stepCount ξ x w (1 + k) = (if ξ x 0 = w then 1 else 0) +
      stepCount (fun u j ↦ ξ u ((Function.update (0 : V → ℕ) x 1) u + j)) x w k := by
  induction k with
  | zero => simp [stepCount_zero, stepCount_succ]
  | succ k ih =>
    rw [← Nat.add_assoc, stepCount_succ, ih, stepCount_succ]
    simp only [Function.update_self]; omega

private lemma forced_step_leastActionMoveOdometer_le {V : Type*} [DecidableEq V]
    {Λ : Finset V} {ω : ARWStack V} {x : V} (hxΛ : x ∈ Λ) {η : V → ℕ} (hx1 : 1 ≤ η x)
    (hstab' : StabilizesOn Λ (shiftStack (Function.update 0 x 1) ω)
      (initConfig (forcedStepConfig Λ x (ω.move x 0) η))) (z : V) :
    leastActionMoveOdometer Λ (initConfig η) ω z ≤
      ((if z = x then 1 else 0 : ℕ) : ℕ∞) +
        leastActionMoveOdometer Λ (initConfig (forcedStepConfig Λ x (ω.move x 0) η))
          (shiftStack (Function.update 0 x 1) ω) z := by
  set y := ω.move x 0
  set η' := forcedStepConfig Λ x y η
  set ω' := shiftStack (Function.update 0 x 1) ω
  rcases (stabilizesOn_iff Λ ω' (initConfig η')).mp hstab' with ⟨β, hβ⟩
  let m' : V → ℕ := fun u ↦ blockIndex (ω'.sleep u) (wordOdom β u)
  let M : V → ℕ := fun u ↦ (if u = x then 1 else 0) + m' u
  rw [leastActionMoveOdometer_eq_of_isStabilizingSeq hβ z, ← Nat.cast_add,
    leastActionMoveOdometer_def]
  suffices hall : ∀ (α : List V), IsLegalSeq Λ ω (initConfig η) α →
      ∀ u : V, blockIndex (ω.sleep u) (wordOdom α u) ≤ M u from
    iSup₂_le fun α hα ↦ ENat.natCast_le_natCast.mpr (hall α hα z)
  intro α
  induction α with
  | nil => intro _ u; simp [wordOdom_nil]
  | cons w α₀ ih =>
    intro hα u
    rcases hα with ⟨hα₀, hwΛ, hwact⟩
    have ih₀ := ih hα₀
    by_cases huw : u = w
    · subst huw
      rw [wordOdom_cons_self]
      cases hfi : flatInstr (ω.move u) (ω.sleep u) (wordOdom α₀ u) with
      | sleep =>
        rw [blockIndex_succ_of_flatInstr_sleep hfi]
        exact ih₀ u
      | move v =>
        rw [blockIndex_succ_of_flatInstr_move hfi]
        by_contra hgt
        have hbi_eq : blockIndex (ω.sleep u) (wordOdom α₀ u) = M u := by
          have := ih₀ u; omega
        have hu₀ : wordOdom α₀ u = blockStart (ω.sleep u) (M u) + ω.sleep u (M u) := by
          have h1 := ((flatInstr_eq_move_iff (ω.move u) (ω.sleep u) (wordOdom α₀ u) v).mp hfi).1
          rwa [hbi_eq] at h1
        have hsum_step : ∑ r ∈ Λ, stepCount ω.move r u (M r) =
            (if y = u then 1 else 0) + ∑ r ∈ Λ, stepCount ω'.move r u (m' r) := by
          rw [← Finset.add_sum_erase Λ _ hxΛ,
            ← Finset.add_sum_erase Λ (fun r ↦ stepCount ω'.move r u (m' r)) hxΛ]
          have hx_step : stepCount ω.move x u (M x) =
              (if y = u then 1 else 0) + stepCount ω'.move x u (m' x) := by
            dsimp only [M, y, ω']
            simp only [↓reduceIte]
            exact stepCount_shift_one ω.move x u (m' x)
          have her_step : ∑ r ∈ Λ.erase x, stepCount ω.move r u (M r) =
              ∑ r ∈ Λ.erase x, stepCount ω'.move r u (m' r) :=
            Finset.sum_congr rfl fun r hr ↦ by
              have hrx : r ≠ x := (Finset.mem_erase.mp hr).1
              have hMr : M r = m' r := by simp [M, hrx]
              rw [hMr]
              exact stepCount_congr_site ω.move ω'.move r u
                (fun j ↦ by simp [ω', shiftStack_move, hrx]) (m' r)
          rw [hx_step, her_step, Nat.add_assoc]
        have hbal₀ := particleCount_toppleOn_mass_balance hα₀ hwΛ
        rw [hbi_eq] at hbal₀
        have hmono_sum : ∑ r ∈ Λ, stepCount ω.move r u (blockIndex (ω.sleep r) (wordOdom α₀ r)) ≤
            ∑ r ∈ Λ, stepCount ω.move r u (M r) :=
          Finset.sum_le_sum fun r _ ↦ stepCount_mono ω.move r u (ih₀ r)
        have hbal' := particleCount_toppleOn_mass_balance hβ.1 hwΛ
        change η' u + ∑ r ∈ Λ, stepCount ω'.move r u (m' r) =
          (toppleOn Λ ω' (initConfig η') β u).particleCount + m' u at hbal'
        have hcfg_id : η u + (if y = u then 1 else 0) + m' u = η' u + M u := by
          dsimp only [η', forcedStepConfig, M]
          by_cases hux : u = x
          · subst hux
            by_cases hyu : y = u <;> simp [hyu] <;> omega
          · by_cases hyu : y = u
            · subst hyu; simp only [hux, hwΛ, ↓reduceIte]; omega
            · simp only [hux, hyu, Ne.symm hyu, ↓reduceIte]; omega
        have hpc_le : (toppleOn Λ ω (initConfig η) α₀ u).particleCount ≤
            (toppleOn Λ ω' (initConfig η') β u).particleCount := by omega
        have hpc_pos : 1 ≤ (toppleOn Λ ω (initConfig η) α₀ u).particleCount := by
          rcases ARWState.isActive_iff_exists.mp hwact with ⟨n, hn⟩; rw [hn]; simp
        have hnot_act' : ¬ (toppleOn Λ ω' (initConfig η') β u).IsActive := hβ.2 u hwΛ
        have hsleepy' : toppleOn Λ ω' (initConfig η') β u = .sleepy ∧
            (toppleOn Λ ω' (initConfig η') β u).particleCount = 1 := by
          cases hs : toppleOn Λ ω' (initConfig η') β u with
          | zero => rw [hs] at hpc_le; simp at hpc_le; omega
          | sleepy => exact ⟨rfl, rfl⟩
          | active n =>
            rw [hs] at hnot_act'
            exact (hnot_act' (ARWState.isActive_active_prop n)).elim
        have hpc1 : (toppleOn Λ ω (initConfig η) α₀ u).particleCount = 1 := by
          rw [hsleepy'.2] at hpc_le; omega
        rcases (toppleOn_eq_sleepy_iff_of_particleCount_eq_one hβ.1 hsleepy'.2).mp hsleepy'.1 with
          ⟨hpos_β, hsl_β⟩
        have hbi_β : blockIndex (ω'.sleep u) (wordOdom β u - 1) = m' u := by
          have h1 := blockIndex_succ_of_flatInstr_sleep hsl_β
          rw [Nat.sub_add_cancel hpos_β] at h1
          exact h1.symm
        have hsl_pos' : 0 < ω'.sleep u (m' u) := by
          rw [← hbi_β]; exact sleep_pos_of_flatInstr_eq_sleep hsl_β
        have hsl_eq : ω'.sleep u (m' u) = ω.sleep u (M u) := by
          dsimp only [ω', M]
          rw [shiftStack_sleep]
          by_cases hux : u = x <;> simp [hux]
        have hsl_pos : 0 < ω.sleep u (M u) := hsl_eq ▸ hsl_pos'
        have hu₀_pos : 0 < wordOdom α₀ u := by omega
        have hu₀_sub : wordOdom α₀ u - 1 =
            blockStart (ω.sleep u) (M u) + (ω.sleep u (M u) - 1) := by omega
        have hsl_α₀ : flatInstr (ω.move u) (ω.sleep u) (wordOdom α₀ u - 1) = .sleep := by
          rw [hu₀_sub]
          exact flatInstr_blockStart_add_eq_sleep (ω.move u) (ω.sleep u) (by omega)
        have hsleepy₀ : toppleOn Λ ω (initConfig η) α₀ u = .sleepy :=
          (toppleOn_eq_sleepy_iff_of_particleCount_eq_one hα₀ hpc1).mpr ⟨hu₀_pos, hsl_α₀⟩
        exact ARWState.not_isActive_sleepy (hsleepy₀ ▸ hwact)
    · rw [wordOdom_cons_of_ne (Ne.symm huw)]
      exact ih₀ u

private def firstCapExcessSite {V : Type*} (Λ : Finset V) (e : Fin Λ.card ≃ ↥Λ)
    (cap η : V → ℕ) : Option V :=
  (List.finRange Λ.card).findSome? fun i ↦ if cap (e i).val < η (e i).val then some
      (e i).val else none

private lemma firstCapExcessSite_eq_some {V : Type*} {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ}
    {cap η : V → ℕ} {x : V} (h : firstCapExcessSite Λ e cap η = some x) :
    x ∈ Λ ∧ cap x < η x := by
  unfold firstCapExcessSite at h; rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, i, _, _, hi, _⟩
  by_cases hlt : cap (e i).val < η (e i).val
  · simp only [ite_eq_left hlt, Option.some.injEq] at hi; subst hi; exact ⟨(e i).property, hlt⟩
  · simp [hlt] at hi

private lemma firstCapExcessSite_eq_none {V : Type*} {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ}
    {cap η : V → ℕ} (h : firstCapExcessSite Λ e cap η = none) :
    ∀ x ∈ Λ, η x ≤ cap x := fun x hx ↦ by
  unfold firstCapExcessSite at h; rw [List.findSome?_eq_none_iff] at h
  have hmem := h (e.symm ⟨x, hx⟩) (List.mem_finRange _)
  simp only [Equiv.apply_symm_apply] at hmem
  by_contra hgt
  have hlt : cap x < η x := by omega
  rw [ite_eq_left hlt] at hmem; cases hmem

/-- Greedy finite-volume capacity-excess replay along move target list `w`. -/
def capReplay {V : Type*} [DecidableEq V] (Λ : Finset V) (e : Fin Λ.card ≃ ↥Λ)
    (cap : V → ℕ) : (V → ℕ) → (V → ℕ) → List V → Option ((V → ℕ) × (V → ℕ))
  | η, m, [] => match firstCapExcessSite Λ e cap η with | none => some (η, m) | some _ => none
  | η, m, y :: w => match firstCapExcessSite Λ e cap η with
      | none => none
      | some x => capReplay Λ e cap (forcedStepConfig Λ x y η) (Function.update m x (m x + 1)) w

/-- Stack event on which `capReplay` follows exact move targets `w`. -/
def capTraceEvent {V : Type*} [DecidableEq V] (Λ : Finset V) (e : Fin Λ.card ≃ ↥Λ)
    (cap : V → ℕ) : (V → ℕ) → (V → ℕ) → List V → Set (ARWStack V)
  | _, _, [] => Set.univ
  | η, m, y :: w => match firstCapExcessSite Λ e cap η with
      | none => ∅
      | some x => {ω : ARWStack V | ω.move x (m x) = y} ∩
          capTraceEvent Λ e cap (forcedStepConfig Λ x y η) (Function.update m x (m x + 1)) w

/-- Distinct valid replay traces define disjoint stack events. -/
theorem capTraceEvent_disjoint {V : Type*} [DecidableEq V] {Λ : Finset V}
    {e : Fin Λ.card ≃ ↥Λ} {cap : V → ℕ} :
    ∀ (w₁ w₂ : List V) (η m η₁ m₁ η₂ m₂ : V → ℕ),
      capReplay Λ e cap η m w₁ = some (η₁, m₁) → capReplay Λ e cap η m w₂ = some (η₂, m₂) →
      w₁ ≠ w₂ → Disjoint (capTraceEvent Λ e cap η m w₁) (capTraceEvent Λ e cap η m w₂) := by
  intro w₁; induction w₁ with
  | nil =>
    intro w₂ η m η₁ m₁ η₂ m₂ hr₁ hr₂ hne
    cases w₂ with
    | nil => exact absurd rfl hne
    | cons _ _ =>
      simp only [capReplay] at hr₁ hr₂
      cases hf : firstCapExcessSite Λ e cap η <;> simp [hf] at hr₁ hr₂
  | cons y₁ w₁ ih =>
    intro w₂ η m η₁ m₁ η₂ m₂ hr₁ hr₂ hne
    cases w₂ with
    | nil =>
      simp only [capReplay] at hr₁ hr₂
      cases hf : firstCapExcessSite Λ e cap η <;> simp [hf] at hr₁ hr₂
    | cons y₂ w₂ =>
      simp only [capReplay, capTraceEvent] at hr₁ hr₂ ⊢
      cases hf : firstCapExcessSite Λ e cap η with
      | none => rw [hf] at hr₁; simp at hr₁
      | some x =>
        rw [hf] at hr₁ hr₂
        by_cases hy : y₁ = y₂
        · subst hy
          exact (ih w₂ _ _ _ _ _ _ hr₁ hr₂ (fun h ↦ hne (h ▸ rfl))).mono
            Set.inter_subset_right Set.inter_subset_right
        · rw [Set.disjoint_left]; intro _ hω₁ hω₂; exact hy (hω₁.1.symm.trans hω₂.1)

/-- Terminal capacity bound and odometer monotonicity for `capReplay`. -/
theorem capReplay_le_cap_and_mono {V : Type*} [DecidableEq V] {Λ : Finset V}
    {e : Fin Λ.card ≃ ↥Λ} {cap : V → ℕ} :
    ∀ (w : List V) (η m ηf mf : V → ℕ), capReplay Λ e cap η m w = some (ηf, mf) →
      (∀ x ∈ Λ, ηf x ≤ cap x) ∧ (∀ z, m z ≤ mf z) ∧ (∀ z ∉ Λ, mf z = m z) := by
  intro w; induction w with
  | nil =>
    intro η m ηf mf h; simp only [capReplay] at h
    cases hf : firstCapExcessSite Λ e cap η with
    | none =>
      rw [hf] at h; cases h
      exact ⟨firstCapExcessSite_eq_none hf, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
    | some _ => rw [hf] at h; simp at h
  | cons y w ih =>
    intro η m ηf mf h; simp only [capReplay] at h
    cases hf : firstCapExcessSite Λ e cap η with
    | none => rw [hf] at h; simp at h
    | some x =>
      rw [hf] at h; have hxΛ : x ∈ Λ := (firstCapExcessSite_eq_some hf).1
      rcases ih _ _ _ _ h with ⟨hcap, hle, hnot⟩
      refine ⟨hcap, fun z ↦ ?_, fun z hz ↦ ?_⟩
      · by_cases hzx : z = x
        · subst hzx; have := hle z; simp only [Function.update_self] at this; omega
        · have := hle z; rwa [Function.update_of_ne hzx] at this
      · rw [hnot z hz, Function.update_of_ne (fun (hzx : z = x) ↦ hz (hzx ▸ hxΛ))]

/-- Every valid `capTraceEvent` is measurable with respect to `movePrefix Λ mf`. -/
theorem capTraceEvent_comap_movePrefix {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ} {cap : V → ℕ} :
    ∀ (w : List V) (η m ηf mf : V → ℕ), capReplay Λ e cap η m w = some (ηf, mf) →
      MeasurableSet[MeasurableSpace.comap (movePrefix Λ mf) inferInstance]
        (capTraceEvent Λ e cap η m w) := by
  intro w; induction w with
  | nil => intro _ _ _ _ _; simp only [capTraceEvent]; exact MeasurableSet.univ
  | cons y w ih =>
    intro η m ηf mf h; simp only [capReplay, capTraceEvent] at h ⊢
    cases hf : firstCapExcessSite Λ e cap η with
    | none => rw [hf] at h; simp at h
    | some x =>
      rw [hf] at h; have hxΛ : x ∈ Λ := (firstCapExcessSite_eq_some hf).1
      rcases capReplay_le_cap_and_mono w (forcedStepConfig Λ x y η)
        (Function.update m x (m x + 1)) ηf mf h with ⟨_, hle, _⟩
      have hmx_lt : m x < mf x := by have := hle x; simp only [Function.update_self] at this; omega
      have hmeas_head : MeasurableSet[MeasurableSpace.comap (movePrefix Λ mf) inferInstance]
          {ω : ARWStack V | ω.move x (m x) = y} :=
        ⟨(fun f : (z : Λ) → Fin (mf z) → V ↦ f ⟨x, hxΛ⟩ ⟨m x, hmx_lt⟩) ⁻¹' {y},
          ((measurable_pi_apply _).comp (measurable_pi_apply _)) (measurableSet_singleton y), rfl⟩
      exact hmeas_head.inter (ih _ _ _ _ h)

private lemma capReplay_shift_split {V : Type*} [DecidableEq V] {Λ : Finset V}
    {e : Fin Λ.card ≃ ↥Λ} {cap : V → ℕ} :
    ∀ (w : List V) (η m₁ m₂ ηf mf : V → ℕ) (ω : ARWStack V),
      capReplay Λ e cap η (fun z ↦ m₁ z + m₂ z) w = some (ηf, mf) →
      ω ∈ capTraceEvent Λ e cap η (fun z ↦ m₁ z + m₂ z) w →
      ∃ mf₂ : V → ℕ, (∀ z, mf z = m₁ z + mf₂ z) ∧
        capReplay Λ e cap η m₂ w = some (ηf, mf₂) ∧
        shiftStack m₁ ω ∈ capTraceEvent Λ e cap η m₂ w := by
  intro w; induction w with
  | nil =>
    intro η m₁ m₂ ηf mf ω hr _
    simp only [capReplay] at hr
    cases hf : firstCapExcessSite Λ e cap η with
    | none =>
      rw [hf] at hr; cases hr
      exact ⟨m₂, fun _ ↦ rfl, by simp [capReplay, hf], by simp [capTraceEvent]⟩
    | some _ => rw [hf] at hr; simp at hr
  | cons y w ih =>
    intro η m₁ m₂ ηf mf ω hr hω
    simp only [capReplay, capTraceEvent] at hr hω ⊢
    cases hf : firstCapExcessSite Λ e cap η with
    | none => rw [hf] at hr; simp at hr
    | some x =>
      simp only [hf] at hr hω
      have hupd : Function.update (fun z ↦ m₁ z + m₂ z) x ((m₁ x + m₂ x) + 1) =
          fun z ↦ m₁ z + Function.update m₂ x (m₂ x + 1) z := by
        ext z; by_cases hzx : z = x
        · subst hzx; simp [Nat.add_assoc]
        · simp [hzx]
      rw [hupd] at hr hω
      rcases ih (forcedStepConfig Λ x y η) m₁ (Function.update m₂ x (m₂ x + 1))
        ηf mf ω hr hω.2 with ⟨mf₂, hmf, hr₂, hω₂⟩
      exact ⟨mf₂, hmf, hr₂, ⟨by simpa [shiftStack_move] using hω.1, hω₂⟩⟩

private lemma tendsto_stepCount_shiftStack {V : Type*} [DecidableEq V] {ω : ARWStack V}
    (m : V → ℕ) {x y : V} (htend : Tendsto (stepCount ω.move x y) atTop atTop) :
    Tendsto (stepCount (shiftStack m ω).move x y) atTop atTop := by
  rw [tendsto_stepCount_iff_forall_exists] at htend ⊢
  intro k
  obtain ⟨M, hM⟩ := htend (k + stepCount ω.move x y (m x))
  have hadd : ∀ r : ℕ, stepCount ω.move x y (m x + r) =
      stepCount ω.move x y (m x) + stepCount (shiftStack m ω).move x y r := fun r ↦ by
    induction r with
    | zero => simp [stepCount_zero]
    | succ r ihr =>
      rw [← Nat.add_assoc, stepCount_succ, ihr, stepCount_succ, shiftStack_move]; omega
  refine ⟨M, ?_⟩
  have hle := stepCount_mono ω.move x y (Nat.le_add_left M (m x))
  rw [hadd M] at hle; omega

/-- Finite-box least-action move odometer bound along a valid `capReplay` trace. -/
theorem leastActionMoveOdometer_le_of_capReplay {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {e : Fin Λ.card ≃ ↥Λ} {cap : (Fin d → ℤ) → ℕ} (hEsc : HasEscapePaths (latticeNeighbors d) Λ)
    {ω : ARWStack (Fin d → ℤ)} (hadj : ∀ x, ∀ k : ℕ, ω.move x k ∈ latticeNeighbors d x)
    (htend : ∀ x, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop) :
    ∀ (w : List (Fin d → ℤ)) (η ηf mf : (Fin d → ℤ) → ℕ),
      capReplay Λ e cap η 0 w = some (ηf, mf) →
      ω ∈ capTraceEvent Λ e cap η 0 w →
      ∀ z : Fin d → ℤ, leastActionMoveOdometer Λ (initConfig η) ω z ≤
        (mf z : ℕ∞) + leastActionMoveOdometer Λ (initConfig ηf) (shiftStack mf ω) z := by
  intro w; induction w generalizing ω with
  | nil =>
    intro η ηf mf hr _ z
    simp only [capReplay] at hr
    cases hf : firstCapExcessSite Λ e cap η with
    | none =>
      rw [hf] at hr; cases hr
      have hsh0 : shiftStack (0 : (Fin d → ℤ) → ℕ) ω = ω := by ext u k <;> simp
      simp [hsh0]
    | some _ => rw [hf] at hr; simp at hr
  | cons y w ih =>
    intro η ηf mf hr hω z
    simp only [capReplay, capTraceEvent] at hr hω
    cases hf : firstCapExcessSite Λ e cap η with
    | none => rw [hf] at hr; simp at hr
    | some x =>
      simp only [hf] at hr hω
      rcases firstCapExcessSite_eq_some hf with ⟨hxΛ, hxcap⟩
      have hy : ω.move x 0 = y := hω.1
      set m₁ : (Fin d → ℤ) → ℕ := Function.update 0 x 1
      have hm1_eq : Function.update (0 : (Fin d → ℤ) → ℕ) x ((0 : (Fin d → ℤ) → ℕ) x + 1) =
          fun u ↦ m₁ u + (0 : (Fin d → ℤ) → ℕ) u := by
        ext u; by_cases hux : u = x <;> simp [m₁, hux]
      rw [hm1_eq] at hr hω
      rcases capReplay_shift_split w (forcedStepConfig Λ x y η) m₁ 0 ηf mf ω hr hω.2 with
        ⟨mf₂, hmf, hr₂, hω₂⟩
      set ω₁ := shiftStack m₁ ω
      have hadj₁ : ∀ u, ∀ k : ℕ, ω₁.move u k ∈ latticeNeighbors d u :=
        fun u k ↦ hadj u (m₁ u + k)
      have htend₁ : ∀ u, ∀ v ∈ latticeNeighbors d u, Tendsto (stepCount ω₁.move u v) atTop atTop :=
        fun u v hv ↦ tendsto_stepCount_shiftStack m₁ (htend u v hv)
      have hstab₁ : StabilizesOn Λ ω₁ (initConfig (forcedStepConfig Λ x (ω.move x 0) η)) :=
        stabilizesOn_of_tendsto_stepCount hEsc _ (fun u _ k ↦ hadj₁ u k)
          (fun u _ v hv ↦ htend₁ u v hv)
      have hstep := forced_step_leastActionMoveOdometer_le hxΛ (by omega : 1 ≤ η x) hstab₁ z
      rw [hy] at hstep
      have hih := ih hadj₁ htend₁ (forcedStepConfig Λ x y η) ηf mf₂ hr₂ hω₂ z
      have hsh_comp : shiftStack mf₂ ω₁ = shiftStack mf ω := by
        ext u k <;> simp [ω₁, shiftStack_move, shiftStack_sleep, hmf u, Nat.add_assoc]
      have hm1_val : m₁ z = if z = x then 1 else 0 := by
        by_cases hzx : z = x <;> simp [m₁, hzx]
      calc leastActionMoveOdometer Λ (initConfig η) ω z
          ≤ ((if z = x then 1 else 0 : ℕ) : ℕ∞) +
              leastActionMoveOdometer Λ (initConfig (forcedStepConfig Λ x y η)) ω₁ z := hstep
        _ ≤ ((if z = x then 1 else 0 : ℕ) : ℕ∞) +
              ((mf₂ z : ℕ∞) + leastActionMoveOdometer Λ (initConfig ηf) (shiftStack mf₂ ω₁) z) :=
            add_le_add le_rfl hih
        _ = (mf z : ℕ∞) + leastActionMoveOdometer Λ (initConfig ηf) (shiftStack mf ω) z := by
            rw [← add_assoc, ← Nat.cast_add, ← hm1_val, ← hmf z, hsh_comp]

private lemma zeroSleep_forced_step {V : Type*} [DecidableEq V] {Λ : Finset V}
    {ξ : V → ℕ → V} {x : V} (hxΛ : x ∈ Λ) {η : V → ℕ} (hx1 : 1 ≤ η x) :
    let ω₀ : ARWStack V := ⟨ξ, 0⟩
    IsLegalSeq Λ ω₀ (initConfig η) [x] ∧
      toppleOn Λ ω₀ (initConfig η) [x] =
        restrictConfig Λ (initConfig (forcedStepConfig Λ x (ξ x 0) η)) ∧
      ∀ z, wordOdom [x] z = blockStart (ω₀.sleep z) (Function.update (0 : V → ℕ) x 1 z) := by
  intro ω₀
  have hbs0 : ∀ z k, blockStart (ω₀.sleep z) k = k := fun z k ↦ by
    induction k with
    | zero => simp [blockStart_zero]
    | succ k ih => rw [blockStart_succ, ih]; dsimp only [ω₀]; simp
  have hfi : flatInstr (ω₀.move x) (ω₀.sleep x) 0 = .move (ξ x 0) := by
    have h1 := flatInstr_blockStart_add_eq_move (ω₀.move x) (ω₀.sleep x) 0
    dsimp only [ω₀] at h1 ⊢
    simpa using h1
  have hact : (toppleOn Λ ω₀ (initConfig η) [] x).IsActive := by
    rw [toppleOn_nil, restrictConfig_apply, ite_eq_left hxΛ, initConfig_isActive_iff]; omega
  refine ⟨⟨trivial, hxΛ, hact⟩, ?_, fun z ↦ ?_⟩
  · rw [toppleOn_cons, wordOdom_nil, hfi, toppleOn_nil]
    ext z; by_cases hzΛ : z ∈ Λ
    · rw [restrictConfig_apply, ite_eq_left hzΛ, restrictConfig_apply, ite_eq_left hzΛ,
        applyInstr_move]
      by_cases hzx : z = x
      · subst hzx
        by_cases hyz : ξ z 0 = z
        · rw [hyz, moveTrans_self_of_isActive
            (by rw [restrictConfig_apply, ite_eq_left hzΛ, initConfig_isActive_iff]; omega)]
          simp [forcedStepConfig, hzΛ]
        · rw [moveTrans_apply_self (Ne.symm hyz), restrictConfig_apply, ite_eq_left hzΛ]
          simp only [forcedStepConfig, ↓reduceIte, hyz, initConfig_apply]
          cases hηz : η z with
          | zero => omega
          | succ n => cases n <;> rfl
      · by_cases hzy : z = ξ x 0
        · have hxne : ξ x 0 ≠ x := fun h ↦ hzx (hzy.trans h)
          rw [hzy, moveTrans_apply_target hxne.symm, restrictConfig_apply,
            ite_eq_left (hzy ▸ hzΛ)]
          simp only [forcedStepConfig, hxne, ↓reduceIte, hzy ▸ hzΛ, initConfig_apply]
          cases η (ξ x 0) <;> rfl
        · rw [moveTrans_apply_of_ne hzx hzy, restrictConfig_apply, ite_eq_left hzΛ]
          simp [forcedStepConfig, hzx, hzy]
    · simp [restrictConfig_apply, hzΛ]
  · rw [wordOdom_cons, wordOdom_nil, hbs0]
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, Ne.symm hzx]

/-- Under escape paths and unbounded step counts on `Λ`, `capReplay` terminates on `Λ ∪ ∂Λ`. -/
theorem exists_capReplay_support {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    (e : Fin Λ.card ≃ ↥Λ) (cap : (Fin d → ℤ) → ℕ) (hEsc : HasEscapePaths (latticeNeighbors d) Λ)
    {ω : ARWStack (Fin d → ℤ)}
    (hadj : ∀ x ∈ Λ, ∀ k : ℕ, ω.move x k ∈ latticeNeighbors d x)
    (htend : ∀ x ∈ Λ, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop)
    (η₀ : (Fin d → ℤ) → ℕ) :
    let S : Finset (Fin d → ℤ) := Λ ∪ Λ.biUnion (latticeNeighbors d)
    ∃ (ws : List ↥S) (ηf mf : (Fin d → ℤ) → ℕ),
      capReplay Λ e cap η₀ 0 (ws.map Subtype.val) = some (ηf, mf) ∧
      ω ∈ capTraceEvent Λ e cap η₀ 0 (ws.map Subtype.val) := by
  intro S
  let ω₀ : ARWStack (Fin d → ℤ) := ⟨ω.move, 0⟩
  have hstab₀ : StabilizesOn Λ ω₀ (initConfig η₀) :=
    stabilizesOn_of_tendsto_stepCount hEsc η₀ hadj htend
  let M : ℕ := ∑ z ∈ Λ, moveOdometer Λ η₀ ω₀ z
  have hbs0 : ∀ z k, blockStart (ω₀.sleep z) k = k := fun z k ↦ by
    induction k with
    | zero => simp [blockStart_zero]
    | succ k ih => rw [blockStart_succ, ih]; dsimp only [ω₀]; simp
  have hbi0 : ∀ z k, blockIndex (ω₀.sleep z) k = k := fun z k ↦ by
    conv_lhs => rw [← hbs0 z k]
    exact blockIndex_blockStart (ω₀.sleep z) k
  have hex_w : ∃ (w : List (Fin d → ℤ)) (ηf mf : (Fin d → ℤ) → ℕ),
      capReplay Λ e cap η₀ 0 w = some (ηf, mf) ∧ ω ∈ capTraceEvent Λ e cap η₀ 0 w := by
    suffices ∀ (k : ℕ) (η m : (Fin d → ℤ) → ℕ) (α : List (Fin d → ℤ)),
        IsLegalSeq Λ ω₀ (initConfig η₀) α →
        (∀ z, wordOdom α z = m z) →
        toppleOn Λ ω₀ (initConfig η₀) α = restrictConfig Λ (initConfig η) →
        (∀ z, m z ≤ moveOdometer Λ η₀ ω₀ z) →
        M - (∑ z ∈ Λ, m z) ≤ k →
        ∃ (w : List (Fin d → ℤ)) (ηf mf : (Fin d → ℤ) → ℕ),
          capReplay Λ e cap η m w = some (ηf, mf) ∧ ω ∈ capTraceEvent Λ e cap η m w from
      this M η₀ 0 [] trivial (fun _ ↦ by simp [wordOdom_nil]) (by simp [toppleOn_nil])
        (fun _ ↦ Nat.zero_le _) (by simp)
    intro k; induction k with
    | zero =>
      intro η m α hα hm htop hm_le hk
      cases hf : firstCapExcessSite Λ e cap η with
      | none => exact ⟨[], η, m, by simp [capReplay, hf], by simp [capTraceEvent]⟩
      | some x =>
        rcases firstCapExcessSite_eq_some hf with ⟨hxΛ, hxcap⟩
        have hstep := zeroSleep_forced_step (Λ := Λ) (ξ := (shiftStack m ω₀).move) hxΛ
          (by omega : 1 ≤ η x)
        have hleg_from : IsLegalSeqFrom Λ ω₀ m (restrictConfig Λ (initConfig η)) [x] := by
          have h1 : IsLegalSeq Λ (shiftStack m ω₀) (initConfig η) [x] := hstep.1
          rcases h1 with ⟨_, _, hact⟩
          refine ⟨trivial, hxΛ, ?_⟩
          simpa [toppleOnFrom_nil, toppleOn_nil, restrictConfig_apply, hxΛ] using hact
        have hleg_app : IsLegalSeq Λ ω₀ (initConfig η₀) ([x] ++ α) := by
          rw [isLegalSeq_append, funext hm, htop]
          exact ⟨hα, hleg_from⟩
        rcases (stabilizesOn_iff Λ ω₀ (initConfig η₀)).mp hstab₀ with ⟨γ, hγ⟩
        have hmx_succ : m x + 1 ≤ moveOdometer Λ η₀ ω₀ x := by
          rw [moveOdometer_eq_of_isStabilizingSeq hγ x, hbi0 x]
          have hle := wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω₀ le_rfl
            hleg_app hγ x
          rw [wordOdom_append, wordOdom_cons_self, wordOdom_nil, hm x] at hle
          omega
        have hsum_le : ∑ z ∈ Λ, Function.update m x (m x + 1) z ≤ M :=
          Finset.sum_le_sum fun z _ ↦ by
            by_cases hzx : z = x
            · subst hzx; rw [Function.update_self]; exact hmx_succ
            · rw [Function.update_of_ne hzx]; exact hm_le z
        have hsum_eq : ∑ z ∈ Λ, Function.update m x (m x + 1) z = (∑ z ∈ Λ, m z) + 1 := by
          rw [← Finset.add_sum_erase Λ _ hxΛ, ← Finset.add_sum_erase Λ m hxΛ,
            Function.update_self, Finset.sum_congr rfl fun z hz ↦
              Function.update_of_ne (Finset.mem_erase.mp hz).1 _ _]
          omega
        omega
    | succ k ih =>
      intro η m α hα hm htop hm_le hk
      cases hf : firstCapExcessSite Λ e cap η with
      | none => exact ⟨[], η, m, by simp [capReplay, hf], by simp [capTraceEvent]⟩
      | some x =>
        rcases firstCapExcessSite_eq_some hf with ⟨hxΛ, hxcap⟩
        let y := ω.move x (m x)
        have hy_eq : (shiftStack m ω₀).move x 0 = y := by simp [ω₀, y, shiftStack_move]
        have hstep := zeroSleep_forced_step (Λ := Λ) (ξ := (shiftStack m ω₀).move) hxΛ
          (by omega : 1 ≤ η x)
        have hleg_from : IsLegalSeqFrom Λ ω₀ m (restrictConfig Λ (initConfig η)) [x] := by
          rcases hstep.1 with ⟨_, _, hact⟩
          refine ⟨trivial, hxΛ, ?_⟩
          simpa [toppleOnFrom_nil, toppleOn_nil, restrictConfig_apply, hxΛ] using hact
        have hleg_app : IsLegalSeq Λ ω₀ (initConfig η₀) ([x] ++ α) := by
          rw [isLegalSeq_append, funext hm, htop]
          exact ⟨hα, hleg_from⟩
        have htop_app : toppleOn Λ ω₀ (initConfig η₀) ([x] ++ α) =
            restrictConfig Λ (initConfig (forcedStepConfig Λ x y η)) := by
          rw [toppleOn_append, funext hm, htop]
          have htop1 := hstep.2.1
          rw [hy_eq] at htop1
          rw [← htop1]
          simp only [toppleOnFrom_cons, toppleOnFrom_nil, wordOdom_nil, add_zero, toppleOn_cons,
            toppleOn_nil]
          have hfi_eq : flatInstr (ω₀.move x) (ω₀.sleep x) (m x) =
              flatInstr ((shiftStack m ω₀).move x) ((shiftStack m ω₀).sleep x) 0 := by
            have h1 := flatInstr_shift (ω₀.move x) (ω₀.sleep x) (m x) 0
            rw [hbs0 x (m x), add_zero] at h1
            have hm_eq : (fun j ↦ ω₀.move x (m x + j)) = (shiftStack m ω₀).move x :=
              funext fun j ↦ (shiftStack_move m ω₀ x j).symm
            have hs_eq : (fun j ↦ ω₀.sleep x (m x + j)) = (shiftStack m ω₀).sleep x :=
              funext fun j ↦ (shiftStack_sleep m ω₀ x j).symm
            rwa [hm_eq, hs_eq] at h1
          rw [hfi_eq]
          ext z; by_cases hz : z ∈ Λ
          · rw [restrictConfig_apply, ite_eq_left hz, restrictConfig_apply, ite_eq_left hz]
            congr 1; ext u; by_cases hu : u ∈ Λ <;> simp [restrictConfig_apply, hu]
          · simp [restrictConfig_apply, hz]
        have hm_app : ∀ z, wordOdom ([x] ++ α) z = Function.update m x (m x + 1) z := fun z ↦ by
          rw [wordOdom_append, hm z, wordOdom_cons, wordOdom_nil]
          by_cases hzx : z = x
          · subst hzx; simp [Nat.add_comm]
          · simp [hzx, Ne.symm hzx]
        rcases (stabilizesOn_iff Λ ω₀ (initConfig η₀)).mp hstab₀ with ⟨γ, hγ⟩
        have hm_le' : ∀ z, Function.update m x (m x + 1) z ≤ moveOdometer Λ η₀ ω₀ z := fun z ↦ by
          by_cases hzx : z = x
          · subst hzx
            rw [Function.update_self, moveOdometer_eq_of_isStabilizingSeq hγ z, hbi0 z]
            have h1 := hm_app z
            rw [Function.update_self] at h1
            rw [← h1]
            exact wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω₀ le_rfl
              hleg_app hγ z
          · rw [Function.update_of_ne hzx]; exact hm_le z
        have hsum_eq : ∑ z ∈ Λ, Function.update m x (m x + 1) z = (∑ z ∈ Λ, m z) + 1 := by
          rw [← Finset.add_sum_erase Λ _ hxΛ, ← Finset.add_sum_erase Λ m hxΛ,
            Function.update_self, Finset.sum_congr rfl fun z hz ↦
              Function.update_of_ne (Finset.mem_erase.mp hz).1 _ _]
          omega
        rcases ih (forcedStepConfig Λ x y η) (Function.update m x (m x + 1)) ([x] ++ α)
          hleg_app hm_app htop_app hm_le' (by omega) with ⟨w, ηf, mf, hr, hωw⟩
        exact ⟨y :: w, ηf, mf, by simp [capReplay, hf, hr],
          by simp [capTraceEvent, hf, hωw, y]⟩
  rcases hex_w with ⟨w, ηf, mf, hr, hω⟩
  have hwS : ∀ z ∈ w, z ∈ S := by
    suffices ∀ (u : List (Fin d → ℤ)) (η m : (Fin d → ℤ) → ℕ),
        capReplay Λ e cap η m u = some (ηf, mf) →
        ω ∈ capTraceEvent Λ e cap η m u → ∀ z ∈ u, z ∈ S from this w η₀ 0 hr hω
    intro u; induction u with
    | nil => intro _ _ _ _ _ hz; nomatch hz
    | cons y u ih =>
      intro η m hru hωu z hz
      simp only [capReplay, capTraceEvent] at hru hωu
      cases hf : firstCapExcessSite Λ e cap η with
      | none => rw [hf] at hru; simp at hru
      | some x =>
        rw [hf] at hru hωu; have hxΛ : x ∈ Λ := (firstCapExcessSite_eq_some hf).1
        rcases List.mem_cons.mp hz with rfl | hzu
        · rw [← hωu.1]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxΛ, hadj x hxΛ (m x)⟩)
        · exact ih _ _ hru hωu.2 z hzu
  have hex_ws : ∀ (u : List (Fin d → ℤ)), (∀ z ∈ u, z ∈ S) →
      ∃ ws : List ↥S, ws.map Subtype.val = u := fun u ↦ by
    induction u with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons y u ih =>
      intro hu
      rcases ih (fun z hz ↦ hu z (List.mem_cons_of_mem y hz)) with ⟨us, rfl⟩
      exact ⟨⟨y, hu y List.mem_cons_self⟩ :: us, rfl⟩
  rcases hex_ws w hwS with ⟨ws, rfl⟩
  exact ⟨ws, ηf, mf, hr, hω⟩

end ForcedMoveAndCapReplay

/-! ### 3. Whole-Space Synchronous Capacity-Excess Dynamics and Odometer Domination -/

section CapExcessDynamics

/-- Indicator that site `x` strictly exceeds capacity `cap x`. -/
def capExcessFires {d : ℕ} (cap c : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) : Bool :=
  decide (cap x < c x)

/-- Definitional expansion of `capExcessFires`. -/
theorem capExcessFires_def {d : ℕ} (cap c : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) :
    capExcessFires cap c x = decide (cap x < c x) := by rfl

/-- Mutual synchronous capacity-excess state `(count, odom)` on `ℤ^d`. -/
def capExcessState (d : ℕ) (cap η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    ℕ → ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ)
  | 0 => (η, 0)
  | t + 1 =>
    let st := capExcessState d cap η ω t
    (fun x ↦ st.1 x - (if capExcessFires cap st.1 x then 1 else 0) +
        ((latticeNeighbors d x).filter fun y ↦
          capExcessFires cap st.1 y = true ∧ ω.move y (st.2 y) = x).card,
     fun x ↦ st.2 x + if capExcessFires cap st.1 x then 1 else 0)

/-- Particle count of the synchronous capacity-excess dynamics at round `t`. -/
def capExcessCount (d : ℕ) (cap η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) : ℕ :=
  (capExcessState d cap η ω t).1 x

/-- Movement odometer of the synchronous capacity-excess dynamics at round `t`. -/
def capExcessOdom (d : ℕ) (cap η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) : ℕ :=
  (capExcessState d cap η ω t).2 x

/-- Initial particle count of `capExcessCount` at round `0`. -/
@[simp] theorem capExcessCount_zero (d : ℕ) (cap η : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    capExcessCount d cap η ω 0 x = η x := by rfl

/-- Initial odometer of `capExcessOdom` at round `0`. -/
@[simp] theorem capExcessOdom_zero (d : ℕ) (cap η : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    capExcessOdom d cap η ω 0 x = 0 := by rfl

/-- One-round recurrence for `capExcessCount`. -/
theorem capExcessCount_succ (d : ℕ) (cap η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) :
    capExcessCount d cap η ω (t + 1) x =
      capExcessCount d cap η ω t x -
        (if capExcessFires cap (capExcessCount d cap η ω t) x then 1 else 0) +
      ((latticeNeighbors d x).filter fun y ↦
        capExcessFires cap (capExcessCount d cap η ω t) y = true ∧
          ω.move y (capExcessOdom d cap η ω t y) = x).card := by rfl

/-- One-round recurrence for `capExcessOdom`. -/
theorem capExcessOdom_succ (d : ℕ) (cap η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) :
    capExcessOdom d cap η ω (t + 1) x =
      capExcessOdom d cap η ω t x +
        if capExcessFires cap (capExcessCount d cap η ω t) x then 1 else 0 := by rfl

/-- Monotonicity of `capExcessOdom` in the round index `t`. -/
theorem capExcessOdom_mono (d : ℕ) (cap η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) : Monotone (fun t ↦ capExcessOdom d cap η ω t x) :=
  monotone_nat_of_le_succ fun t ↦ by rw [capExcessOdom_succ]; omega

/-- Pointwise monotonicity of the capped occupation `min (capExcessCount ... t x) (cap x)`. -/
theorem min_capExcessCount_mono (d : ℕ) (cap η : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    Monotone (fun t ↦ min (capExcessCount d cap η ω t x) (cap x)) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [capExcessCount_succ]
    by_cases hf : capExcessFires cap (capExcessCount d cap η ω t) x = true
    · have hlt : cap x < capExcessCount d cap η ω t x := by
        simpa [capExcessFires_def] using hf
      rw [ite_eq_left hf]; omega
    · simp only [Bool.not_eq_true] at hf
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; omega

/-- Once `capExcessOdom` reaches at least `1`, `min (capExcessCount ... t x) (cap x) = cap x`. -/
theorem min_capExcessCount_eq_of_odom_pos {d : ℕ} {cap η : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {t : ℕ} {x : Fin d → ℤ}
    (hpos : 1 ≤ capExcessOdom d cap η ω t x) :
    min (capExcessCount d cap η ω t x) (cap x) = cap x := by
  induction t with
  | zero => simp at hpos
  | succ t ih =>
    rw [capExcessOdom_succ] at hpos
    by_cases hf : capExcessFires cap (capExcessCount d cap η ω t) x = true
    · have hlt : cap x < capExcessCount d cap η ω t x := by
        simpa [capExcessFires_def] using hf
      have hm := min_capExcessCount_mono d cap η ω x (Nat.le_add_right t 1)
      dsimp only at hm; omega
    · simp only [Bool.not_eq_true] at hf
      rw [hf] at hpos
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpos
      have hm := min_capExcessCount_mono d cap η ω x (Nat.le_add_right t 1)
      have hih := ih hpos
      dsimp only at hm; omega

/-- Site-wise mass balance for `(capExcessCount, capExcessOdom)`. -/
theorem capExcess_mass_balance (d : ℕ) (cap η : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (t : ℕ) (x : Fin d → ℤ) :
    capExcessCount d cap η ω t x + capExcessOdom d cap η ω t x =
      η x + ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (capExcessOdom d cap η ω t y) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [capExcessCount_succ, capExcessOdom_succ, Finset.card_filter]
    have hle_sub : (if capExcessFires cap (capExcessCount d cap η ω t) x = true then 1 else 0) ≤
        capExcessCount d cap η ω t x := by
      split_ifs with hf
      · have hlt : cap x < capExcessCount d cap η ω t x := by simpa [capExcessFires_def] using hf
        omega
      · exact Nat.zero_le _
    have hsum_step : ∑ y ∈ latticeNeighbors d x,
        stepCount ω.move y x (capExcessOdom d cap η ω (t + 1) y) =
        (∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (capExcessOdom d cap η ω t y)) +
        ∑ y ∈ latticeNeighbors d x,
          if capExcessFires cap (capExcessCount d cap η ω t) y = true ∧
            ω.move y (capExcessOdom d cap η ω t y) = x then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [capExcessOdom_succ]
      by_cases hfy : capExcessFires cap (capExcessCount d cap η ω t) y = true
      · rw [ite_eq_left hfy, stepCount_succ]; simp [hfy]
      · simp [hfy]
    rw [hsum_step]; omega

private lemma capExcessOdom_forced_step_le {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {cap η : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hadj : ∀ z k, ω.move z k ∈ latticeNeighbors d z) {x : Fin d → ℤ}
    (hxcap : cap x < η x) (t : ℕ) (z : Fin d → ℤ) :
    (if z = x then 1 else 0) +
      capExcessOdom d cap (forcedStepConfig Λ x (ω.move x 0) η)
        (shiftStack (Function.update 0 x 1) ω) t z ≤
      capExcessOdom d cap η ω (t + 1) z := by
  set y := ω.move x 0
  set η₁ := forcedStepConfig Λ x y η
  set ω₁ := shiftStack (Function.update 0 x 1) ω
  induction t generalizing z with
  | zero =>
    rw [capExcessOdom_zero, add_zero, capExcessOdom_succ, capExcessOdom_zero, zero_add]
    by_cases hzx : z = x
    · subst hzx
      have hf : capExcessFires cap (capExcessCount d cap η ω 0) z = true := by
        simp [capExcessFires_def, hxcap]
      simp [hf]
    · simp [hzx]
  | succ t ih =>
    have ihz := ih z
    by_cases hlt : (if z = x then 1 else 0) + capExcessOdom d cap η₁ ω₁ t z <
        capExcessOdom d cap η ω (t + 1) z
    · have h1 := capExcessOdom_succ d cap η₁ ω₁ t z
      have h2 := capExcessOdom_succ d cap η ω (t + 1) z
      split_ifs at h1 h2 <;> omega
    · have heq_u : (if z = x then 1 else 0) + capExcessOdom d cap η₁ ω₁ t z =
          capExcessOdom d cap η ω (t + 1) z := by omega
      rw [capExcessOdom_succ]
      by_cases hfz : capExcessFires cap (capExcessCount d cap η₁ ω₁ t) z = true
      · rw [ite_eq_left hfz, capExcessOdom_succ]
        have hcap_lt₁ : cap z < capExcessCount d cap η₁ ω₁ t z := by
          simpa [capExcessFires_def] using hfz
        have hbal₁ := capExcess_mass_balance d cap η₁ ω₁ t z
        have hbal₂ := capExcess_mass_balance d cap η ω (t + 1) z
        have hsum_cmp : (if y = z then 1 else 0) +
            ∑ u ∈ latticeNeighbors d z, stepCount ω₁.move u z (capExcessOdom d cap η₁ ω₁ t u) ≤
            ∑ u ∈ latticeNeighbors d z,
              stepCount ω.move u z (capExcessOdom d cap η ω (t + 1) u) := by
          have h1 : ∑ u ∈ latticeNeighbors d z,
              stepCount ω.move u z ((if u = x then 1 else 0) + capExcessOdom d cap η₁ ω₁ t u) ≤
              ∑ u ∈ latticeNeighbors d z,
                stepCount ω.move u z (capExcessOdom d cap η ω (t + 1) u) :=
            Finset.sum_le_sum fun u _ ↦ stepCount_mono ω.move u z (ih u)
          refine le_trans ?_ h1
          by_cases hxz : x ∈ latticeNeighbors d z
          · have hsplit₁ := (Finset.add_sum_erase (latticeNeighbors d z)
              (fun u ↦ stepCount ω₁.move u z (capExcessOdom d cap η₁ ω₁ t u)) hxz).symm
            have hsplit₂ := (Finset.add_sum_erase (latticeNeighbors d z)
              (fun u ↦ stepCount ω.move u z
                ((if u = x then 1 else 0) + capExcessOdom d cap η₁ ω₁ t u)) hxz).symm
            rw [hsplit₁, hsplit₂]
            have hx_s : stepCount ω.move x z (1 + capExcessOdom d cap η₁ ω₁ t x) =
                (if y = z then 1 else 0) +
                  stepCount ω₁.move x z (capExcessOdom d cap η₁ ω₁ t x) :=
              stepCount_shift_one ω.move x z _
            have her_s : ∑ u ∈ (latticeNeighbors d z).erase x,
                stepCount ω₁.move u z (capExcessOdom d cap η₁ ω₁ t u) =
                ∑ u ∈ (latticeNeighbors d z).erase x,
                  stepCount ω.move u z
                    ((if u = x then 1 else 0) + capExcessOdom d cap η₁ ω₁ t u) :=
              Finset.sum_congr rfl fun u hu ↦ by
                have hux : u ≠ x := (Finset.mem_erase.mp hu).1
                simp only [hux, ↓reduceIte, zero_add]
                exact stepCount_congr_site ω₁.move ω.move u z
                  (fun j ↦ by simp [ω₁, shiftStack_move, hux]) _
            simp only [↓reduceIte, hx_s, ← her_s]; omega
          · have hyz : y ≠ z := fun hyz_eq ↦ by
              have hmem : y ∈ latticeNeighbors d x := hadj x 0
              rw [hyz_eq] at hmem
              exact hxz (latticeNeighbors_symm.mp hmem)
            rw [ite_eq_right hyz, zero_add]
            refine le_of_eq (Finset.sum_congr rfl fun u hu ↦ ?_)
            have hux : u ≠ x := fun h ↦ hxz (h ▸ hu)
            simp only [hux, ↓reduceIte, zero_add]
            exact stepCount_congr_site ω₁.move ω.move u z
              (fun j ↦ by simp [ω₁, shiftStack_move, hux]) _
        have hcfg_le : η₁ z + (if z = x then 1 else 0) ≤ η z + (if y = z then 1 else 0) := by
          dsimp only [η₁, forcedStepConfig]
          by_cases hzx : z = x
          · subst hzx
            by_cases hyz : y = z
            · simp [hyz]
            · simp only [hyz, ↓reduceIte]; omega
          · by_cases hyz : y = z
            · subst hyz; by_cases hzΛ : y ∈ Λ <;> simp [hzx, hzΛ]
            · simp [hzx, Ne.symm hyz]
        have hc_le : capExcessCount d cap η₁ ω₁ t z ≤ capExcessCount d cap η ω (t + 1) z := by
          omega
        have hfz₂ : capExcessFires cap (capExcessCount d cap η ω (t + 1)) z = true := by
          simp only [capExcessFires_def, decide_eq_true_eq]; omega
        rw [ite_eq_left hfz₂]; omega
      · simp only [Bool.not_eq_true] at hfz
        rw [hfz, ite_eq_right Bool.false_ne_true, add_zero, heq_u]
        exact capExcessOdom_mono d cap η ω z (Nat.le_succ (t + 1))

/-- The finite-box `capReplay` odometer never exceeds the whole-space `capExcessOdom`. -/
theorem capReplay_le_capExcessOdom {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {e : Fin Λ.card ≃ ↥Λ} {cap : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hadj : ∀ z k, ω.move z k ∈ latticeNeighbors d z) :
    ∀ (w : List (Fin d → ℤ)) (η ηf mf : (Fin d → ℤ) → ℕ),
      capReplay Λ e cap η 0 w = some (ηf, mf) →
      ω ∈ capTraceEvent Λ e cap η 0 w →
      ∀ z : Fin d → ℤ, mf z ≤ capExcessOdom d cap η ω w.length z := by
  intro w; induction w generalizing ω with
  | nil =>
    intro η ηf mf hr _ z
    simp only [capReplay] at hr
    cases hf : firstCapExcessSite Λ e cap η with
    | none => rw [hf] at hr; cases hr; simp
    | some _ => rw [hf] at hr; simp at hr
  | cons y w ih =>
    intro η ηf mf hr hω z
    simp only [capReplay, capTraceEvent, List.length_cons] at hr hω ⊢
    cases hf : firstCapExcessSite Λ e cap η with
    | none => rw [hf] at hr; simp at hr
    | some x =>
      simp only [hf] at hr hω
      rcases firstCapExcessSite_eq_some hf with ⟨_, hxcap⟩
      have hy : ω.move x 0 = y := hω.1
      set m₁ : (Fin d → ℤ) → ℕ := Function.update 0 x 1
      have hm1_eq : Function.update (0 : (Fin d → ℤ) → ℕ) x ((0 : (Fin d → ℤ) → ℕ) x + 1) =
          fun u ↦ m₁ u + (0 : (Fin d → ℤ) → ℕ) u := by
        ext u; by_cases hux : u = x <;> simp [m₁, hux]
      rw [hm1_eq] at hr hω
      rcases capReplay_shift_split w (forcedStepConfig Λ x y η) m₁ 0 ηf mf ω hr hω.2 with
        ⟨mf₂, hmf, hr₂, hω₂⟩
      set ω₁ := shiftStack m₁ ω
      have hadj₁ : ∀ u k, ω₁.move u k ∈ latticeNeighbors d u := fun u k ↦ hadj u (m₁ u + k)
      have hih := ih hadj₁ (forcedStepConfig Λ x y η) ηf mf₂ hr₂ hω₂ z
      have hstep := capExcessOdom_forced_step_le (Λ := Λ) hadj hxcap w.length z
      rw [hy] at hstep
      have hm1_val : m₁ z = if z = x then 1 else 0 := by
        by_cases hzx : z = x <;> simp [m₁, hzx]
      rw [hmf z, hm1_val]
      exact (Nat.add_le_add_left hih _).trans hstep

end CapExcessDynamics

end PaperLib.ProbabilityTheory
