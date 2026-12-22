/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.FlatInstructionStream

import Mathlib.Data.List.Chain

/-!
# Commutation and Exact Sampling for Driven Wired Activated Random Walk Chains

This module develops the uniformly driven wired activated random walk (ARW) transition matrix,
commutation of single-site driving operators, and the exact sampling theorem (both stationarity of
the all-one stabilization law and Doeblin uniqueness) on arbitrary finite subsets admitting escape
paths under standard Lean axioms.

## Main declarations

- **Uniform wired transition matrix and exact-sampling law**:
  `wiredUniformMatrix`, `isStochasticMatrix_wiredUniformMatrix`, `wiredExactSampleLaw`,
  `isProbabilityMeasure_wiredExactSampleLaw`, `wiredExactSampleVec`,
  `isProbDist_wiredExactSampleVec`.
- **Commutation, stationarity, and Doeblin uniqueness**:
  `wiredSingleSiteMatrix_mul_comm`, `isStationaryMeasure_wiredSingleSite`,
  `isStationaryMeasure_wiredUniform`, `IsReachableIn`,
  `pow_card_wiredSingleSiteMatrix_pos_empty`, `pow_card_wiredUniformMatrix_pos_empty`,
  `eq_wiredExactSampleVec_of_isStationary_singleSite`,
  `eq_wiredExactSampleVec_of_isStationary_uniform`.

## References

* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators Matrix ENNReal Topology

namespace ProbabilityTheory

section ExactSampling

/-- Uniformly driven wired ARW Markov transition matrix on `Λ → Bool` (`1` when `Λ = ∅`). -/
noncomputable def wiredUniformMatrix {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) : Matrix (Λ → Bool) (Λ → Bool) ℝ :=
  if Λ.Nonempty then (Λ.card : ℝ)⁻¹ • ∑ v ∈ Λ, wiredSingleSiteMatrix Λ adj lam v else 1

/-- Definitional expansion of `wiredUniformMatrix`. -/
theorem wiredUniformMatrix_def {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) :
    wiredUniformMatrix Λ adj lam =
      if Λ.Nonempty then (Λ.card : ℝ)⁻¹ • ∑ v ∈ Λ, wiredSingleSiteMatrix Λ adj lam v else 1 := by
  rfl

/-- Entrywise evaluation of `wiredUniformMatrix` when `Λ.Nonempty`. -/
theorem wiredUniformMatrix_apply_of_nonempty {V : Type*} [DecidableEq V] [MeasurableSpace V]
    {Λ : Finset V} (hΛ : Λ.Nonempty) (adj : V → Finset V) (lam : ℝ) (w w' : Λ → Bool) :
    wiredUniformMatrix Λ adj lam w w' =
      (Λ.card : ℝ)⁻¹ * ∑ v ∈ Λ, wiredSingleSiteMatrix Λ adj lam v w w' := by
  rw [wiredUniformMatrix_def, ite_eq_left_iff.mpr fun h ↦ (h hΛ).elim]; simp [Matrix.sum_apply]

/-- `wiredUniformMatrix Λ adj lam` is row-stochastic whenever every `adj x` is nonempty. -/
theorem isStochasticMatrix_wiredUniformMatrix {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ) :
    IsStochasticMatrix (wiredUniformMatrix Λ adj lam) := by
  by_cases hΛ : Λ.Nonempty
  · rw [isStochasticMatrix_iff]
    have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
    refine ⟨fun w w' ↦ ?_, fun w ↦ ?_⟩
    · rw [wiredUniformMatrix_apply_of_nonempty hΛ]
      exact mul_nonneg (inv_nonneg.mpr hcard_pos.le)
        (Finset.sum_nonneg fun v _ ↦ (isStochasticMatrix_wiredSingleSiteMatrix Λ hadj lam v).1 w w')
    · simp_rw [wiredUniformMatrix_apply_of_nonempty hΛ, ← Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ ↦
          (isStochasticMatrix_wiredSingleSiteMatrix Λ hadj lam v).2 w,
        Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']
  · rw [wiredUniformMatrix_def, ite_eq_right_iff.mpr fun h ↦ (hΛ h).elim]
    exact isStochasticMatrix_one

/-- Exact-sampling law on `Λ → Bool`: the pushforward of `arwStackMeasure adj lam` along
`terminalBoolConfig` starting from one active particle at every site of `Λ`. -/
noncomputable def wiredExactSampleLaw {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) : Measure (Λ → Bool) :=
  (arwStackMeasure adj lam).map
    (terminalBoolConfig Λ (initConfig fun x ↦ if x ∈ Λ then 1 else 0))

/-- Definitional expansion of `wiredExactSampleLaw`. -/
theorem wiredExactSampleLaw_def {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) :
    wiredExactSampleLaw Λ adj lam =
      (arwStackMeasure adj lam).map
        (terminalBoolConfig Λ (initConfig fun x ↦ if x ∈ Λ then 1 else 0)) := by rfl

/-- `wiredExactSampleLaw` is a probability measure whenever every `adj x` is nonempty. -/
theorem isProbabilityMeasure_wiredExactSampleLaw {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ) :
    IsProbabilityMeasure (wiredExactSampleLaw Λ adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  rw [wiredExactSampleLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_terminalBoolConfig Λ (initConfig fun x ↦ if x ∈ Λ then 1 else 0)).aemeasurable).mpr
    inferInstance

/-- Probability vector `π_Λ(w)` of the exact-sampling law on `Λ → Bool`. -/
noncomputable def wiredExactSampleVec {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) (w : Λ → Bool) : ℝ :=
  (arwStackMeasure adj lam).real
    {ω | terminalBoolConfig Λ (initConfig fun x ↦ if x ∈ Λ then 1 else 0) ω = w}

/-- Definitional expansion of `wiredExactSampleVec`. -/
theorem wiredExactSampleVec_def {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) :
    wiredExactSampleVec Λ adj lam = fun w ↦
      (arwStackMeasure adj lam).real
        {ω | terminalBoolConfig Λ (initConfig fun x ↦ if x ∈ Λ then 1 else 0) ω = w} := by rfl

@[simp]
theorem wiredExactSampleVec_apply {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) (w : Λ → Bool) :
    wiredExactSampleVec Λ adj lam w =
      (arwStackMeasure adj lam).real
        {ω | terminalBoolConfig Λ (initConfig fun x ↦ if x ∈ Λ then 1 else 0) ω = w} := by rfl

/-- `wiredExactSampleVec Λ adj lam` is a finite probability distribution whenever every `adj x`
is nonempty. -/
theorem isProbDist_wiredExactSampleVec {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ) :
    IsProbDist (wiredExactSampleVec Λ adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  let η₁ := initConfig fun x ↦ if x ∈ Λ then 1 else 0
  have hm (w : Λ → Bool) : MeasurableSet {ω : ARWStack V | terminalBoolConfig Λ η₁ ω = w} :=
    (measurable_terminalBoolConfig Λ η₁) (measurableSet_singleton w)
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Λ → Bool))
      (fun w : Λ → Bool ↦ {ω : ARWStack V | terminalBoolConfig Λ η₁ ω = w}) :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (Eq.trans (Set.mem_ofPred_eq.mp h1).symm (Set.mem_ofPred_eq.mp h2))
  simp only [wiredExactSampleVec_apply]
  rw [← measureReal_biUnion_finset hpw (fun w _ ↦ hm w),
    show (⋃ w ∈ (Finset.univ : Finset (Λ → Bool)),
      {ω : ARWStack V | terminalBoolConfig Λ η₁ ω = w}) = Set.univ by ext ω; simp, probReal_univ]

/-- Single-site wired transition operators commute: `P_u * P_v = P_v * P_u` for all `u, v ∈ Λ`
whenever `Λ` admits escape paths under `adj`. -/
theorem wiredSingleSiteMatrix_mul_comm {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    {u v : V} (hu : u ∈ Λ) (hv : v ∈ Λ) :
    wiredSingleSiteMatrix Λ adj lam u * wiredSingleSiteMatrix Λ adj lam v =
      wiredSingleSiteMatrix Λ adj lam v * wiredSingleSiteMatrix Λ adj lam u := by
  ext w w'
  have hmul (a b : V) (hb : b ∈ Λ) :
      (wiredSingleSiteMatrix Λ adj lam a * wiredSingleSiteMatrix Λ adj lam b) w w' =
        (arwStackMeasure adj lam).real {ω | terminalBoolConfig Λ
          (Function.update (wiredAddActive Λ a w) b ((wiredAddActive Λ a w b).addActive)) ω =
          w'} := by
    have h := measureReal_terminalBoolConfig_update_addActive hadj hEsc lam
      (wiredAddActive Λ a w) hb w'
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, wiredSingleSiteMatrix_apply] using h.symm
  rw [hmul u v hv, hmul v u hu]
  have hcomm : Function.update (wiredAddActive Λ u w) v ((wiredAddActive Λ u w v).addActive) =
      Function.update (wiredAddActive Λ v w) u ((wiredAddActive Λ v w u).addActive) := by
    ext x; rcases eq_or_ne u v with rfl | huv
    · rfl
    · rcases eq_or_ne x u with rfl | hxu
      · simp [wiredAddActive_apply, huv]
      · by_cases hxv : x = v
        · subst hxv; simp [wiredAddActive_apply, Ne.symm huv]
        · simp [wiredAddActive_apply, Ne.symm huv, hxu, hxv]
  rw [hcomm]

private def extraParticlePos {V : Type*} [DecidableEq V] (Λ : Finset V) (ω : ARWStack V)
    (v : V) : ℕ → V × (V → ℕ)
  | 0 => (v, 0)
  | n + 1 =>
    let p := extraParticlePos Λ ω v n
    if p.1 ∈ Λ then (ω.move p.1 (p.2 p.1), Function.update p.2 p.1 (p.2 p.1 + 1)) else p

private def extraParticleWord {V : Type*} [DecidableEq V] (Λ : Finset V) (ω : ARWStack V)
    (v : V) : ℕ → List V
  | 0 => []
  | n + 1 =>
    let p := extraParticlePos Λ ω v n
    if p.1 ∈ Λ then
      List.replicate (ω.sleep p.1 (p.2 p.1) + 1) p.1 ++ extraParticleWord Λ ω v n
    else extraParticleWord Λ ω v n

private lemma extraParticle_step_inv {V : Type*} [DecidableEq V] (Λ : Finset V)
    (ω : ARWStack V) (v : V) (n : ℕ) :
    let p := extraParticlePos Λ ω v n
    let η₁ : V → ℕ := fun x ↦ if x ∈ Λ then 1 else 0
    let η₂ : V → ℕ := fun x ↦ η₁ x + if x = v then 1 else 0
    let α := extraParticleWord Λ ω v n
    IsLegalSeq Λ ω (initConfig η₂) α ∧
      (∀ x, wordOdom α x = blockStart (ω.sleep x) (p.2 x)) ∧
      toppleOn Λ ω (initConfig η₂) α =
        restrictConfig Λ (initConfig fun x ↦ η₁ x + if x = p.1 then 1 else 0) := by
  induction n with
  | zero => exact ⟨trivial, fun x ↦ by simp [extraParticlePos, extraParticleWord], rfl⟩
  | succ n ih =>
    rcases ih with ⟨hleg, hod, htop⟩
    let p := extraParticlePos Λ ω v n
    let η₁ : V → ℕ := fun x ↦ if x ∈ Λ then 1 else 0
    let η₂ : V → ℕ := fun x ↦ η₁ x + if x = v then 1 else 0
    let α := extraParticleWord Λ ω v n
    by_cases hp : p.1 ∈ Λ
    · have hpos_next : extraParticlePos Λ ω v (n + 1) =
          (ω.move p.1 (p.2 p.1), Function.update p.2 p.1 (p.2 p.1 + 1)) := by
        simp [extraParticlePos, hp, p]
      have hword_next : extraParticleWord Λ ω v (n + 1) =
          List.replicate (ω.sleep p.1 (p.2 p.1) + 1) p.1 ++ α := by
        simp [extraParticleWord, hp, p, α]
      have hod_rep (k : ℕ) (z : V) :
          wordOdom (List.replicate k p.1) z = if z = p.1 then k else 0 := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ]
          rcases eq_or_ne z p.1 with rfl | hne
          · rw [wordOdom_cons_self, ihk]; simp
          · rw [wordOdom_cons_of_ne (Ne.symm hne), ihk]; simp [hne]
      let η_mid : V → ℕ := fun x ↦ η₁ x + if x = p.1 then 1 else 0
      have hp_two : initConfig η_mid p.1 = .active 1 := by simp [η_mid, η₁, hp]
      have hrep_sleep (r : ℕ) (hr : r ≤ ω.sleep p.1 (p.2 p.1)) :
          IsLegalSeqFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₂) α)
              (List.replicate r p.1) ∧
            toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₂) α)
              (List.replicate r p.1) = restrictConfig Λ (initConfig η_mid) := by
        induction r with
        | zero => exact ⟨trivial, by simpa [toppleOnFrom_nil] using htop⟩
        | succ r ihr =>
          rcases ihr (Nat.le_of_succ_le hr) with ⟨hrl, hrt⟩
          have hfi : flatInstr (ω.move p.1) (ω.sleep p.1)
              (wordOdom α p.1 + wordOdom (List.replicate r p.1) p.1) = .sleep := by
            rw [hod p.1, hod_rep r p.1]; simp only [↓reduceIte]
            exact flatInstr_blockStart_add_eq_sleep _ _ hr
          have hact : (toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₂) α)
              (List.replicate r p.1) p.1).IsActive := by
            rw [hrt, restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h hp).elim, hp_two]
            exact ARWState.isActive_active_prop 1
          refine ⟨⟨hrl, hp, hact⟩, ?_⟩
          rw [List.replicate_succ, toppleOnFrom_cons, hfi, applyInstr_sleep, hrt,
            sleepTrans_of_ne_active_zero (by
              rw [restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h hp).elim, hp_two]; decide)]
          ext z; by_cases hz : z ∈ Λ <;> simp [hz]
      rcases hrep_sleep (ω.sleep p.1 (p.2 p.1)) le_rfl with ⟨hsl_leg, hsl_top⟩
      have hfi_mv : flatInstr (ω.move p.1) (ω.sleep p.1)
          (wordOdom α p.1 + wordOdom (List.replicate (ω.sleep p.1 (p.2 p.1)) p.1) p.1) =
          .move (ω.move p.1 (p.2 p.1)) := by
        rw [hod p.1, hod_rep _ p.1]; simp only [↓reduceIte]
        exact flatInstr_blockStart_add_eq_move _ _ _
      have hact_mv : (toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₂) α)
          (List.replicate (ω.sleep p.1 (p.2 p.1)) p.1) p.1).IsActive := by
        rw [hsl_top, restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h hp).elim, hp_two]
        exact ARWState.isActive_active_prop 1
      dsimp only; rw [hpos_next, hword_next]
      refine ⟨?_, fun x ↦ ?_, ?_⟩
      · rw [isLegalSeq_append, List.replicate_succ, isLegalSeqFrom_cons]
        exact ⟨hleg, hsl_leg, hp, hact_mv⟩
      · rw [wordOdom_append, hod x, hod_rep _ x]
        dsimp only
        by_cases hx : x = p.1
        · rw [hx]; simp only [↓reduceIte, Function.update_self]
          rw [blockStart_succ, Nat.add_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, Function.update_of_ne hx, zero_add]
      · rw [toppleOn_append, List.replicate_succ, toppleOnFrom_cons, hfi_mv, hsl_top,
          applyInstr_move]
        ext z; by_cases hz : z ∈ Λ
        · simp only [restrictConfig_apply, hz, ↓reduceIte]
          by_cases hmv : ω.move p.1 (p.2 p.1) = p.1
          · rw [hmv, moveTrans_self_of_isActive (by simp [hp, η_mid, η₁])]
            simp [η_mid, η₁, hz]
          · have hne : p.1 ≠ ω.move p.1 (p.2 p.1) := Ne.symm hmv
            by_cases hzp : z = p.1
            · subst hzp; rw [moveTrans_apply_self hne]; simp [hp, η_mid, η₁, hne]
            · by_cases hzm : z = ω.move p.1 (p.2 p.1)
              · subst hzm; rw [moveTrans_apply_target hne]; simp [hz, η_mid, η₁, hzp]
              · rw [moveTrans_apply_of_ne hzp hzm]; simp [hz, η_mid, η₁, hzp, hzm]
        · simp [hz]
    · have hpos_eq : extraParticlePos Λ ω v (n + 1) = p := by simp [extraParticlePos, hp, p]
      have hword_eq : extraParticleWord Λ ω v (n + 1) = α := by simp [extraParticleWord, hp, p, α]
      dsimp only; rw [hpos_eq, hword_eq]; exact ⟨hleg, hod, htop⟩

private lemma extraParticle_eventually_exits {V : Type*} [DecidableEq V] {adj : V → Finset V}
    {Λ : Finset V} (hEsc : HasEscapePaths adj Λ) {ω : ARWStack V}
    (hadj : ∀ x ∈ Λ, ∀ k : ℕ, ω.move x k ∈ adj x)
    (hunb : ∀ x ∈ Λ, ∀ y ∈ adj x, ∀ k : ℕ, ∃ m : ℕ, k < stepCount ω.move x y m) (v : V) :
    ∃ n : ℕ, (extraParticlePos Λ ω v n).1 ∉ Λ := by
  classical
  by_contra hstay; push Not at hstay
  let η₁ : V → ℕ := fun x ↦ if x ∈ Λ then 1 else 0
  let η₂ : V → ℕ := fun x ↦ η₁ x + if x = v then 1 else 0
  rcases (stabilizesOn_iff Λ ω (initConfig η₂)).mp
    (stabilizesOn_of_forall_exists_stepCount hEsc η₂ hadj hunb) with ⟨β, hβ⟩
  have hsum_le (n : ℕ) : ∑ x ∈ Λ, (extraParticlePos Λ ω v n).2 x = n := by
    induction n with
    | zero => simp [extraParticlePos]
    | succ n ih =>
      have hin := hstay n
      simp only [extraParticlePos, hin, ↓reduceIte]
      rw [← Finset.add_sum_erase Λ _ hin, Function.update_self,
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _,
        Nat.add_right_comm, Finset.add_sum_erase Λ _ hin, ih]
  have hbd (n : ℕ) : n ≤ ∑ x ∈ Λ, wordOdom β x := by
    rw [← hsum_le n]; refine Finset.sum_le_sum fun x _ ↦ ?_
    have hinv := extraParticle_step_inv Λ ω v n
    have hle := wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl
      hinv.1 hβ x
    have := le_blockStart (ω.sleep x) ((extraParticlePos Λ ω v n).2 x); have := hinv.2.1 x; omega
  have := hbd (∑ x ∈ Λ, wordOdom β x + 1); omega

private lemma extraParticlePos_eq_of_movePrefix {V : Type*} [DecidableEq V] {Λ : Finset V}
    {ω₁ ω₂ : ARWStack V} (v : V) :
    ∀ n : ℕ,
      (∀ x ∈ Λ, ∀ k < (extraParticlePos Λ ω₁ v n).2 x, ω₁.move x k = ω₂.move x k) →
      extraParticlePos Λ ω₁ v n = extraParticlePos Λ ω₂ v n
  | 0, _ => rfl
  | n + 1, h => by
    have hprev_le : ∀ x ∈ Λ, (extraParticlePos Λ ω₁ v n).2 x ≤
        (extraParticlePos Λ ω₁ v (n + 1)).2 x := fun x _ ↦ by
      simp only [extraParticlePos]
      split_ifs with hp
      · by_cases hxp : x = (extraParticlePos Λ ω₁ v n).1 <;> simp [hxp]
      · exact le_rfl
    have hih := extraParticlePos_eq_of_movePrefix v n fun x hx k hk ↦
      h x hx k (lt_of_lt_of_le hk (hprev_le x hx))
    simp only [extraParticlePos, ← hih]
    split_ifs with hp
    · rw [h _ hp _ (by simp [extraParticlePos, hp])]
    · rfl

private lemma extraParticlePos_snd_zero_of_notMem {V : Type*} [DecidableEq V] (Λ : Finset V)
    (ω : ARWStack V) (v : V) {z : V} (hz : z ∉ Λ) :
    ∀ n : ℕ, (extraParticlePos Λ ω v n).2 z = 0
  | 0 => rfl
  | n + 1 => by
    simp only [extraParticlePos]; split_ifs with hp
    · dsimp only
      have hne : z ≠ (extraParticlePos Λ ω v n).1 := fun h ↦ hz (h ▸ hp)
      rw [Function.update_of_ne hne, extraParticlePos_snd_zero_of_notMem Λ ω v hz n]
    · exact extraParticlePos_snd_zero_of_notMem Λ ω v hz n

private lemma measurableSet_extraParticle_stop {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) (v : V) (m : V → ℕ) :
    MeasurableSet {ω : ARWStack V |
      ∃ n : ℕ, (extraParticlePos Λ ω v n).1 ∉ Λ ∧ (extraParticlePos Λ ω v n).2 = m} := by
  have hm_pos : ∀ n : ℕ,
      (∀ x, MeasurableSet {ω : ARWStack V | (extraParticlePos Λ ω v n).1 = x}) ∧
      (∀ f : Λ → ℕ, MeasurableSet {ω : ARWStack V |
        ∀ x : Λ, (extraParticlePos Λ ω v n).2 x.val = f x}) := by
    intro n; induction n with
    | zero =>
      exact ⟨fun _ ↦ by simp [extraParticlePos],
        fun f ↦ by simp only [extraParticlePos]; exact MeasurableSet.const _⟩
    | succ n ih =>
      have h_out : MeasurableSet {ω : ARWStack V | (extraParticlePos Λ ω v n).1 ∉ Λ} := by
        rw [show {ω : ARWStack V | (extraParticlePos Λ ω v n).1 ∉ Λ} =
            (⋃ x : Λ, {ω | (extraParticlePos Λ ω v n).1 = x.val})ᶜ by ext ω; simp]
        exact (MeasurableSet.iUnion fun x : Λ ↦ ih.1 x.val).compl
      have h_hit (x : Λ) (k : ℕ) (y : V) :
          MeasurableSet {ω : ARWStack V |
            (extraParticlePos Λ ω v n).1 = x.val ∧
            (extraParticlePos Λ ω v n).2 x.val = k ∧ ω.move x.val k = y} := by
        have hk : MeasurableSet {ω : ARWStack V | (extraParticlePos Λ ω v n).2 x.val = k} := by
          rw [show {ω : ARWStack V | (extraParticlePos Λ ω v n).2 x.val = k} =
              ⋃ f : {f : Λ → ℕ // f x = k},
                {ω | ∀ z : Λ, (extraParticlePos Λ ω v n).2 z.val = f.val z} by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
            exact ⟨fun h ↦ ⟨fun z ↦ (extraParticlePos Λ ω v n).2 z.val, h, fun _ ↦ rfl⟩,
              fun ⟨f, hfx, hall⟩ ↦ by rw [hall x, hfx]⟩]
          exact MeasurableSet.iUnion fun f ↦ ih.2 f.val
        rw [show {ω : ARWStack V | (extraParticlePos Λ ω v n).1 = x.val ∧
              (extraParticlePos Λ ω v n).2 x.val = k ∧ ω.move x.val k = y} =
            ({ω | (extraParticlePos Λ ω v n).1 = x.val} ∩
              {ω | (extraParticlePos Λ ω v n).2 x.val = k}) ∩
              ((fun ω : ARWStack V ↦ ω.move x.val k) ⁻¹' {y}) by ext ω; simp [and_assoc]]
        exact ((ih.1 x.val).inter hk).inter
          (((measurable_pi_apply k).comp ((measurable_pi_apply x.val).comp measurable_move))
            (measurableSet_singleton y))
      refine ⟨fun y ↦ ?_, fun f ↦ ?_⟩
      · have hset : {ω : ARWStack V | (extraParticlePos Λ ω v (n + 1)).1 = y} =
            ({ω | (extraParticlePos Λ ω v n).1 ∉ Λ} ∩ {ω | (extraParticlePos Λ ω v n).1 = y}) ∪
            ⋃ x : Λ, ⋃ k : ℕ, {ω | (extraParticlePos Λ ω v n).1 = x.val ∧
              (extraParticlePos Λ ω v n).2 x.val = k ∧ ω.move x.val k = y} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
          by_cases hp : (extraParticlePos Λ ω v n).1 ∈ Λ
          · simp only [extraParticlePos, hp, ↓reduceIte, not_true_eq_false, false_and, false_or]
            exact ⟨fun h ↦ ⟨⟨_, hp⟩, _, rfl, rfl, h⟩,
              fun ⟨_, _, hx, hk, hm⟩ ↦ by rw [hx, hk]; exact hm⟩
          · simp only [extraParticlePos, hp, ↓reduceIte, not_false_eq_true, true_and]
            exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨x, _, hx, _, _⟩ ↦ absurd (hx ▸ x.property) hp⟩
        rw [hset]
        exact (h_out.inter (ih.1 y)).union
          (MeasurableSet.iUnion fun x : Λ ↦ MeasurableSet.iUnion fun k : ℕ ↦ h_hit x k y)
      · have hset : {ω : ARWStack V | ∀ x : Λ, (extraParticlePos Λ ω v (n + 1)).2 x.val = f x} =
            ({ω | (extraParticlePos Λ ω v n).1 ∉ Λ} ∩
              {ω | ∀ x : Λ, (extraParticlePos Λ ω v n).2 x.val = f x}) ∪
            ⋃ x : Λ, ({ω | (extraParticlePos Λ ω v n).1 = x.val} ∩ {ω | 0 < f x}) ∩
              {ω | ∀ z : Λ, (extraParticlePos Λ ω v n).2 z.val =
                if z = x then f x - 1 else f z} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
          by_cases hp : (extraParticlePos Λ ω v n).1 ∈ Λ
          · simp only [extraParticlePos, hp, ↓reduceIte, not_true_eq_false, false_and, false_or]
            refine ⟨fun hall ↦ ⟨⟨_, hp⟩, ⟨rfl, ?_⟩, fun z ↦ ?_⟩, fun ⟨x, ⟨hx, hpos⟩, hall⟩ z ↦ ?_⟩
            · have h := hall ⟨_, hp⟩; simp at h; omega
            · have h := hall z
              rcases eq_or_ne z ⟨(extraParticlePos Λ ω v n).1, hp⟩ with rfl | hzx
              · simp at h ⊢; omega
              · simpa [hzx, show z.val ≠ (extraParticlePos Λ ω v n).1 from fun h' ↦
                  hzx (Subtype.ext h')] using h
            · rcases eq_or_ne z x with rfl | hzx
              · have := hall z; simp [hx] at this ⊢; omega
              · simpa [hzx, show z.val ≠ (extraParticlePos Λ ω v n).1 from fun h' ↦
                  hzx (Subtype.ext (h'.trans hx))] using hall z
          · simp only [extraParticlePos, hp, ↓reduceIte, not_false_eq_true, true_and]
            exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨x, ⟨hx, _⟩, _⟩ ↦ absurd (hx ▸ x.property) hp⟩
        rw [hset]
        exact (h_out.inter (ih.2 f)).union (MeasurableSet.iUnion fun x : Λ ↦
          ((ih.1 x.val).inter (MeasurableSet.const _)).inter
            (ih.2 fun z ↦ if z = x then f x - 1 else f z))
  have heq : {ω : ARWStack V |
        ∃ n : ℕ, (extraParticlePos Λ ω v n).1 ∉ Λ ∧ (extraParticlePos Λ ω v n).2 = m} =
      {ω | ∀ z ∉ Λ, m z = 0} ∩
        ⋃ n : ℕ, (⋃ x : Λ, {ω | (extraParticlePos Λ ω v n).1 = x.val})ᶜ ∩
          {ω | ∀ x : Λ, (extraParticlePos Λ ω v n).2 x.val = m x.val} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff]
    exact ⟨fun ⟨n, hout, hm⟩ ↦ ⟨fun z hz ↦ hm ▸ extraParticlePos_snd_zero_of_notMem Λ ω v hz n, n,
        fun ⟨x, hx⟩ ↦ hout (hx ▸ x.property), fun x ↦ congrFun hm x.val⟩,
      fun ⟨hmz, n, hout, hml⟩ ↦ ⟨n, fun hin ↦ hout ⟨⟨_, hin⟩, rfl⟩,
        funext fun z ↦ if hz : z ∈ Λ then hml ⟨z, hz⟩
          else by rw [extraParticlePos_snd_zero_of_notMem Λ ω v hz n, hmz z hz]⟩⟩
  rw [heq]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun n ↦
    (MeasurableSet.iUnion fun x : Λ ↦ (hm_pos n).1 x.val).compl.inter
      ((hm_pos n).2 fun x ↦ m x.val))

private lemma measureReal_terminalBoolConfig_one_add_single {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    {v : V} (w : Λ → Bool) :
    (arwStackMeasure adj lam).real
        {ω | terminalBoolConfig Λ (initConfig fun x ↦
          (if x ∈ Λ then 1 else 0) + if x = v then 1 else 0) ω = w} =
      wiredExactSampleVec Λ adj lam w := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  set P := arwStackMeasure adj lam
  let η₁ : V → ℕ := fun x ↦ if x ∈ Λ then 1 else 0
  let η₂ : V → ℕ := fun x ↦ η₁ x + if x = v then 1 else 0
  let E_w : Set (ARWStack V) := {ω | terminalBoolConfig Λ (initConfig η₁) ω = w}
  have hmEw : MeasurableSet E_w :=
    (measurable_terminalBoolConfig Λ (initConfig η₁)) (measurableSet_singleton w)
  let mOf (f : Λ → ℕ) : V → ℕ := fun x ↦ if hx : x ∈ Λ then f ⟨x, hx⟩ else 0
  let B (f : Λ → ℕ) : Set (ARWStack V) :=
    {ω | ∃ n : ℕ, (extraParticlePos Λ ω v n).1 ∉ Λ ∧ (extraParticlePos Λ ω v n).2 = mOf f}
  have hmB (f : Λ → ℕ) : MeasurableSet (B f) := measurableSet_extraParticle_stop Λ v (mOf f)
  have hconst_after (ω : ARWStack V) {n k : ℕ} (hn : (extraParticlePos Λ ω v n).1 ∉ Λ) :
      extraParticlePos Λ ω v (n + k) = extraParticlePos Λ ω v n := by
    induction k with | zero => rfl | succ k ih => simp [extraParticlePos, ih, hn]
  have hdisjB : Pairwise (fun f₁ f₂ : Λ → ℕ ↦ Disjoint (B f₁) (B f₂)) := fun f₁ f₂ hf ↦
    Set.disjoint_left.mpr fun ω ⟨n₁, ho₁, hm₁⟩ ⟨n₂, ho₂, hm₂⟩ ↦ hf <| funext fun x ↦ by
      have heq : extraParticlePos Λ ω v n₁ = extraParticlePos Λ ω v n₂ := by
        rcases le_total n₁ n₂ with h | h
        · rw [← Nat.add_sub_of_le h, hconst_after ω ho₁]
        · rw [← Nat.add_sub_of_le h, hconst_after ω ho₂]
      simpa [mOf, x.property] using
        congrFun (hm₁.symm.trans ((congrArg Prod.snd heq).trans hm₂)) x.val
  have hB_meas_movePrefix (f : Λ → ℕ) :
      ∃ S_f : Set ((x : Λ) → Fin (mOf f x.val) → V),
        MeasurableSet S_f ∧ B f = movePrefix Λ (mOf f) ⁻¹' S_f := by
    let extend (p : (x : Λ) → Fin (mOf f x.val) → V) : ARWStack V :=
      ⟨fun x k ↦ if hx : x ∈ Λ then if hk : k < mOf f x then p ⟨x, hx⟩ ⟨k, hk⟩ else v else v,
        fun _ _ ↦ 0⟩
    have hm_ext : Measurable extend := by
      have hmv : Measurable (fun p : (x : Λ) → Fin (mOf f x.val) → V ↦ (extend p).move) :=
        measurable_pi_iff.mpr fun x ↦ measurable_pi_iff.mpr fun k ↦ by
          by_cases hx : x ∈ Λ
          · by_cases hk : k < mOf f x
            · simp only [extend, hx, hk, ↓reduceDIte]
              exact (measurable_pi_apply (⟨k, hk⟩ : Fin (mOf f x))).comp
                (measurable_pi_apply (⟨x, hx⟩ : Λ))
            · simp only [extend, hx, hk, ↓reduceDIte]; exact measurable_const
          · simp only [extend, hx, ↓reduceDIte]; exact measurable_const
      rw [show extend = (arwStackEquiv V).symm ∘ fun p ↦ ((extend p).move, fun _ _ ↦ 0) by
        ext p x k <;> rfl]
      exact (arwStackMeasurableEquiv V).symm.measurable.comp (hmv.prodMk measurable_const)
    refine ⟨extend ⁻¹' B f, hm_ext (hmB f), ?_⟩
    ext ω; simp only [Set.mem_preimage]
    have hagree (x : V) (hx : x ∈ Λ) (k : ℕ) (hk : k < mOf f x) :
        (extend (movePrefix Λ (mOf f) ω)).move x k = ω.move x k := by simp [extend, hx, hk]
    exact ⟨fun ⟨n, ho, hm⟩ ↦
        have heq := extraParticlePos_eq_of_movePrefix (ω₁ := ω)
          (ω₂ := extend (movePrefix Λ (mOf f) ω)) v n fun x hx k hk ↦ (hagree x hx k (hm ▸ hk)).symm
        ⟨n, heq ▸ ho, heq ▸ hm⟩,
      fun ⟨n, ho, hm⟩ ↦
        have heq := extraParticlePos_eq_of_movePrefix (ω₁ := extend (movePrefix Λ (mOf f) ω))
          (ω₂ := ω) v n fun x hx k hk ↦ hagree x hx k (hm ▸ hk)
        ⟨n, heq ▸ ho, heq ▸ hm⟩⟩
  have hcell (f : Λ → ℕ) :
      P (B f ∩ {ω | terminalBoolConfig Λ (initConfig η₂) ω = w}) = P (B f) * P E_w := by
    have hcongr : P (B f ∩ {ω | terminalBoolConfig Λ (initConfig η₂) ω = w}) =
        P (B f ∩ shiftStack (mOf f) ⁻¹' E_w) := by
      refine measure_congr ?_
      filter_upwards [ae_stabilizesOn_arwStackMeasure hadj hEsc lam η₂] with ω hstab₂
      refine and_congr_right fun ⟨n, hout, hm⟩ ↦ ?_
      have hinv := extraParticle_step_inv Λ ω v n
      have hrestr : restrictConfig Λ (initConfig fun x ↦
          η₁ x + if x = (extraParticlePos Λ ω v n).1 then 1 else 0) =
          restrictConfig Λ (initConfig η₁) := by
        ext z; by_cases hz : z ∈ Λ
        · simp [hz, show z ≠ (extraParticlePos Λ ω v n).1 from fun h ↦ hout (h ▸ hz)]
        · simp [hz]
      have hterm : terminalConfig Λ η₂ ω = terminalConfig Λ η₁ (shiftStack (mOf f) ω) :=
        terminalConfig_shiftStack_eq hinv.1 (fun x ↦ hm ▸ hinv.2.1 x)
          (hinv.2.2.trans hrestr) hstab₂
      have hbool : terminalBoolConfig Λ (initConfig η₂) ω =
          terminalBoolConfig Λ (initConfig η₁) (shiftStack (mOf f) ω) := by
        ext x; simp only [terminalBoolConfig_apply, terminalStateConfig_initConfig, hterm]
      simp [E_w, hbool]
    rcases hB_meas_movePrefix f with ⟨S_f, hmSf, hBf_eq⟩
    have hind := indepFun_movePrefix_shiftStack hadj lam Λ (mOf f)
    have hmp := measurePreserving_shiftStack hadj lam (mOf f)
    rw [hcongr, hBf_eq, hind.measure_inter_preimage_eq_mul _ _ hmSf hmEw,
      ← Measure.map_apply hmp.measurable hmEw, hmp.map_eq]
  have hae_B : ∀ᵐ ω ∂P, ω ∈ ⋃ f : Λ → ℕ, B f := by
    have hocc_all : ∀ᵐ ω ∂P,
        ∀ x ∈ Λ, ∀ y ∈ adj x, ∀ j : ℕ, levelOccupation (ω.move x) y j ≠ ⊤ :=
      (ae_ball_iff Λ.countable_toSet).mpr fun x _ ↦
        (ae_ball_iff (adj x).countable_toSet).mpr fun y hy ↦ ae_all_iff.mpr fun j ↦
          ae_levelOccupation_ne_top
            (fun k ↦ (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_move))
            (iIndepFun_move_site_step hadj lam x) (fun k ↦ measure_move_eq_inv_card hadj lam hy k)
            (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) j
    filter_upwards [ae_forall_move_mem_adj_finset hadj lam Λ, hocc_all] with ω hmem hocc_ω
    have hunb : ∀ x ∈ Λ, ∀ y ∈ adj x, ∀ k : ℕ, ∃ m : ℕ, k < stepCount ω.move x y m :=
      fun x hx y hy k ↦ by
        simpa only [prefixHitCount_eq_stepCount] using
          exists_gt_prefixHitCount_of_levelOccupation_ne_top (hocc_ω x hx y hy) k
    rcases extraParticle_eventually_exits hEsc hmem hunb v with ⟨n, hout⟩
    rw [Set.mem_iUnion]
    refine ⟨fun x ↦ (extraParticlePos Λ ω v n).2 x.val, n, hout, funext fun z ↦ ?_⟩
    by_cases hz : z ∈ Λ
    · simp [mOf, hz]
    · simp [mOf, hz, extraParticlePos_snd_zero_of_notMem Λ ω v hz n]
  have hm_lhs : MeasurableSet {ω : ARWStack V | terminalBoolConfig Λ (initConfig η₂) ω = w} :=
    (measurable_terminalBoolConfig Λ (initConfig η₂)) (measurableSet_singleton w)
  have hun : MeasurableSet (⋃ f : Λ → ℕ, B f) := MeasurableSet.iUnion hmB
  have hsum_B : ∑' f : Λ → ℕ, P (B f) = 1 := by
    rw [← measure_iUnion hdisjB hmB]
    have h1 := measure_inter_add_sdiff (μ := P) Set.univ hun
    rw [Set.univ_inter, measure_mono_null (Set.sdiff_subset_compl _ _) (ae_iff.mp hae_B),
      add_zero, measure_univ] at h1
    exact h1
  have hP_eq : P {ω | terminalBoolConfig Λ (initConfig η₂) ω = w} = P E_w := by
    rw [← measure_inter_add_sdiff _ hun,
      measure_mono_null (Set.sdiff_subset_compl _ _) (ae_iff.mp hae_B), add_zero, Set.inter_comm,
      Set.iUnion_inter,
      measure_iUnion (fun f₁ f₂ hf ↦ (hdisjB hf).mono Set.inter_subset_left Set.inter_subset_left)
        (fun f ↦ (hmB f).inter hm_lhs)]
    simp_rw [hcell, ENNReal.tsum_mul_right, hsum_B, one_mul]
  rw [wiredExactSampleVec_apply, measureReal_def, measureReal_def, hP_eq]

/-- **Exact Sampling Theorem (single-site stationarity)**: `wiredExactSampleVec Λ adj lam` is
stationary for `wiredSingleSiteMatrix Λ adj lam v` for every `v ∈ Λ`. -/
theorem isStationaryMeasure_wiredSingleSite {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    {v : V} (hv : v ∈ Λ) :
    IsStationaryMeasure (wiredSingleSiteMatrix Λ adj lam v) (wiredExactSampleVec Λ adj lam) := by
  rw [isStationaryMeasure_iff]; ext w'
  let η₁ : V → ℕ := fun x ↦ if x ∈ Λ then 1 else 0
  have hup : Function.update (initConfig η₁) v ((initConfig η₁ v).addActive) =
      initConfig fun x ↦ η₁ x + if x = v then 1 else 0 := by
    ext x; by_cases hx : x = v
    · subst hx; simp [η₁, hv]
    · simp [η₁, hx]
  have h1 := measureReal_terminalBoolConfig_update_addActive hadj hEsc lam (initConfig η₁) hv w'
  rw [hup, measureReal_terminalBoolConfig_one_add_single hadj hEsc lam w'] at h1
  exact h1.symm

/-- **Exact Sampling Theorem (uniformly driven stationarity)**: `wiredExactSampleVec Λ adj lam` is
stationary for `wiredUniformMatrix Λ adj lam`. -/
theorem isStationaryMeasure_wiredUniform {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ) :
    IsStationaryMeasure (wiredUniformMatrix Λ adj lam) (wiredExactSampleVec Λ adj lam) := by
  rw [isStationaryMeasure_iff]
  by_cases hΛ : Λ.Nonempty
  · have hcard : (Λ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.card_pos.ne'
    ext w'
    simp only [Matrix.vecMul, dotProduct, wiredUniformMatrix_apply_of_nonempty hΛ]
    calc ∑ w : Λ → Bool, wiredExactSampleVec Λ adj lam w *
          ((Λ.card : ℝ)⁻¹ * ∑ v ∈ Λ, wiredSingleSiteMatrix Λ adj lam v w w')
        = (Λ.card : ℝ)⁻¹ * ∑ w : Λ → Bool, ∑ v ∈ Λ,
            wiredExactSampleVec Λ adj lam w * wiredSingleSiteMatrix Λ adj lam v w w' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← mul_assoc, mul_comm (wiredExactSampleVec Λ adj lam w), mul_assoc, Finset.mul_sum]
      _ = (Λ.card : ℝ)⁻¹ * ∑ v ∈ Λ, ∑ w : Λ → Bool,
            wiredExactSampleVec Λ adj lam w * wiredSingleSiteMatrix Λ adj lam v w w' := by
            rw [Finset.sum_comm]
      _ = (Λ.card : ℝ)⁻¹ * ∑ _v ∈ Λ, wiredExactSampleVec Λ adj lam w' := by
            congr 1; exact Finset.sum_congr rfl fun v hv ↦
              congrFun ((isStationaryMeasure_iff _ _).mp
                (isStationaryMeasure_wiredSingleSite hadj hEsc lam hv)) w'
      _ = wiredExactSampleVec Λ adj lam w' := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · rw [wiredUniformMatrix_def, ite_eq_right_iff.mpr fun h ↦ (hΛ h).elim, Matrix.vecMul_one]

/-- Directed reachability inside `Λ` from a driving site `v`: every `x ∈ Λ` is reachable from `v`
by a finite `adj`-chain staying inside `Λ`. -/
def IsReachableIn {V : Type*} (adj : V → Finset V) (Λ : Finset V) (v : V) : Prop :=
  ∀ x ∈ Λ, ∃ p : List V, (∀ z ∈ p, z ∈ Λ) ∧ p.IsChain (fun a b ↦ b ∈ adj a) ∧
    p.head? = some v ∧ p.getLast? = some x

/-- Definitional expansion of `IsReachableIn`. -/
theorem isReachableIn_def {V : Type*} (adj : V → Finset V) (Λ : Finset V) (v : V) :
    IsReachableIn adj Λ v = ∀ x ∈ Λ, ∃ p : List V, (∀ z ∈ p, z ∈ Λ) ∧
      p.IsChain (fun a b ↦ b ∈ adj a) ∧ p.head? = some v ∧ p.getLast? = some x := by rfl

@[simp]
theorem isReachableIn_iff {V : Type*} (adj : V → Finset V) (Λ : Finset V) (v : V) :
    IsReachableIn adj Λ v ↔ ∀ x ∈ Λ, ∃ p : List V, (∀ z ∈ p, z ∈ Λ) ∧
      p.IsChain (fun a b ↦ b ∈ adj a) ∧ p.head? = some v ∧ p.getLast? = some x := Iff.rfl

private lemma exists_sleep_free_move_cylinder_pos {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
    (lam : ℝ) (Λ : Finset V) (k : V → ℕ) (target : V → ℕ → V)
    (htarg : ∀ x ∈ Λ, ∀ j < k x, target x j ∈ adj x) :
    0 < (arwStackMeasure adj lam).real
      {ω | ∀ x ∈ Λ, ∀ j < k x, ω.move x j = target x j ∧ ω.sleep x j = 0} := by
  classical
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  have _ : ∀ x, IsProbabilityMeasure (siteMoveStepMeasure adj x) :=
    fun x ↦ isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  have _ : ∀ x, IsProbabilityMeasure (siteMoveStackMeasure adj x) :=
    fun x ↦ isProbabilityMeasure_siteMoveStackMeasure (hadj x)
  let AM : Set (V → ℕ → V) := Set.pi (Λ : Set V) fun x ↦
    Set.pi ((Finset.range (k x) : Finset ℕ) : Set ℕ) fun j ↦ {target x j}
  let AS : Set (V → ℕ → ℕ) := Set.pi (Λ : Set V) fun x ↦
    Set.pi ((Finset.range (k x) : Finset ℕ) : Set ℕ) fun _ ↦ {0}
  have hmAM : MeasurableSet AM := MeasurableSet.pi Λ.countable_toSet fun x _ ↦
    MeasurableSet.pi (Finset.range (k x)).countable_toSet fun _ _ ↦ measurableSet_singleton _
  have hmAS : MeasurableSet AS := MeasurableSet.pi Λ.countable_toSet fun x _ ↦
    MeasurableSet.pi (Finset.range (k x)).countable_toSet fun _ _ ↦ measurableSet_singleton _
  have hpre : {ω : ARWStack V | ∀ x ∈ Λ, ∀ j < k x, ω.move x j = target x j ∧ ω.sleep x j = 0} =
      arwStackEquiv V ⁻¹' (AM ×ˢ AS) := by ext ω; simp [AM, AS, forall_and]
  have hμM : 0 < moveStackMeasure adj AM := by
    change 0 < Measure.infinitePi (siteMoveStackMeasure adj) AM
    rw [Measure.infinitePi_pi _ fun x _ ↦
      MeasurableSet.pi (Finset.range (k x)).countable_toSet fun _ _ ↦ measurableSet_singleton _]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun x hx ↦ ?_
    change 0 < Measure.infinitePi (fun _ : ℕ ↦ siteMoveStepMeasure adj x) _
    rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun j hj ↦ ?_
    have hm_step : siteMoveStepMeasure adj x {target x j} = ((adj x).card : ℝ≥0∞)⁻¹ := by
      have h1 := measure_move_eq_inv_card hadj lam (htarg x hx j (Finset.mem_range.mp hj)) 0
      have hm_ev : Measurable (fun ω : ARWStack V ↦ ω.move x 0) :=
        (measurable_pi_apply 0).comp ((measurable_pi_apply x).comp measurable_move)
      have h2 := Measure.map_apply (μ := arwStackMeasure adj lam) hm_ev
        (measurableSet_singleton (target x j))
      rw [map_move_eval_arwStackMeasure hadj lam x 0] at h2
      exact h2.trans h1
    rw [hm_step]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hμS : 0 < sleepStackMeasure V lam AS := by
    change 0 < Measure.infinitePi (fun _ : V ↦ siteSleepStackMeasure lam) AS
    rw [Measure.infinitePi_pi _ fun x _ ↦
      MeasurableSet.pi (Finset.range (k x)).countable_toSet fun _ _ ↦ measurableSet_singleton _]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun _ _ ↦ ?_
    change 0 < Measure.infinitePi (fun _ : ℕ ↦ geometricMeasure (sleepSuccessProb lam)) _
    rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun _ _ ↦ ?_
    rw [geometricMeasure_singleton (sleepSuccessProb_ne_zero lam) 0, pow_zero, one_mul,
      ENNReal.ofReal_pos]
    exact sleepSuccessProb_pos lam
  have hm_eq : Measurable (arwStackEquiv V) := (arwStackMeasurableEquiv V).measurable
  have hpos : 0 < arwStackMeasure adj lam
      {ω | ∀ x ∈ Λ, ∀ j < k x, ω.move x j = target x j ∧ ω.sleep x j = 0} := by
    rw [hpre, ← Measure.map_apply hm_eq (hmAM.prod hmAS),
      map_arwStackEquiv_arwStackMeasure, Measure.prod_prod]
    exact ENNReal.mul_pos hμM.ne' hμS.ne'
  rw [measureReal_def]; exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

private lemma exists_nodup_chain {V : Type*} {R : V → V → Prop} {p : List V}
    {v x : V} (hp_ch : p.IsChain R) (hp_hd : p.head? = some v) (hp_last : p.getLast? = some x) :
    ∃ q : List V, q.Nodup ∧ (∀ z ∈ q, z ∈ p) ∧ q.IsChain R ∧
      q.head? = some v ∧ q.getLast? = some x := by
  classical
  suffices ∀ (n : ℕ) (l : List V), l.length ≤ n →
      ∀ u, l.IsChain R → l.head? = some u → l.getLast? = some x →
      ∃ q : List V, q.Nodup ∧ (∀ z ∈ q, z ∈ l) ∧ q.IsChain R ∧
        q.head? = some u ∧ q.getLast? = some x from
    this p.length p le_rfl v hp_ch hp_hd hp_last
  intro n; induction n with
  | zero =>
    intro l hl _ _ hhd _
    cases l with | nil => simp at hhd | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl u hch hhd hlast
    cases l with
    | nil => simp at hhd
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst a
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
        exact ⟨[u], List.nodup_singleton u, fun _ hz ↦ hz, List.isChain_singleton u, rfl, rfl⟩
      | cons b t' =>
        rw [List.isChain_cons_cons] at hch
        by_cases hu : u ∈ b :: t'
        · rcases List.mem_iff_append.mp hu with ⟨s, r, hsr⟩
          have hr_ch : (u :: r).IsChain R := by
            have h1 := hch.2; rw [hsr] at h1; exact h1.right_of_append
          have hr_last : (u :: r).getLast? = some x := by
            have h1 : (b :: t').getLast? = some x := by simpa using hlast
            rw [hsr, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u r)] at h1; exact h1
          have hr_len : (u :: r).length ≤ n := by
            have hlen := congrArg List.length hsr
            simp only [List.length_cons, List.length_append] at hl hlen ⊢; omega
          rcases ih (u :: r) hr_len u hr_ch rfl hr_last with ⟨q, hq_nd, hq_sub, hq_ch, hq_hd, hq_l⟩
          exact ⟨q, hq_nd, fun z hz ↦ List.mem_cons_of_mem u (hsr ▸ List.mem_append_right s
            (hq_sub z hz)), hq_ch, hq_hd, hq_l⟩
        · rcases ih (b :: t') (by simp at hl ⊢; omega) b hch.2 rfl (by simpa using hlast) with
            ⟨q, hq_nd, hq_sub, hq_ch, hq_hd, hq_l⟩
          cases q with
          | nil => simp at hq_hd
          | cons b' q' =>
            simp only [List.head?_cons, Option.some.injEq] at hq_hd; subst b'
            refine ⟨u :: b :: q', List.nodup_cons.mpr ⟨fun h ↦ hu (hq_sub u h), hq_nd⟩,
              fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ by simp [h])
                (fun h ↦ List.mem_cons_of_mem u (hq_sub z h)),
              List.isChain_cons_cons.mpr ⟨hch.1, hq_ch⟩, rfl, by simpa using hq_l⟩

private lemma sleepCount_addActive (s : ARWState) : s.addActive.sleepCount = 0 := by
  cases s <;> rfl

private lemma sleepCount_subActive_of_isActive {s : ARWState} (hs : s.IsActive) :
    s.subActive.sleepCount = 0 := by
  rcases ARWState.isActive_iff_exists.mp hs with ⟨_ | n, rfl⟩ <;> rfl

private lemma exists_single_step_clear_site_pos {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    (w : Λ → Bool) {v : V} (hv : v ∈ Λ) (x₀ : V) (hx₀ : x₀ ∈ Λ)
    (hreach : ∃ p : List V, (∀ z ∈ p, z ∈ Λ) ∧ p.IsChain (fun a b ↦ b ∈ adj a) ∧
      p.head? = some v ∧ p.getLast? = some x₀) :
    ∃ w' : Λ → Bool, 0 < wiredSingleSiteMatrix Λ adj lam v w w' ∧
      (∀ z : Λ, w' z = true → w z = true) ∧ w' ⟨x₀, hx₀⟩ = false := by
  classical
  rcases hreach with ⟨p₀, hp₀_in, hp₀_ch, hp₀_hd, hp₀_last⟩
  rcases exists_nodup_chain hp₀_ch hp₀_hd hp₀_last with ⟨p, hp_nd, hp₀_sub, hp_ch, hp_hd, hp_last⟩
  have hp_in : ∀ z ∈ p, z ∈ Λ := fun z hz ↦ hp₀_in z (hp₀_sub z hz)
  rcases exists_escape_dist_dir hEsc with ⟨dist, dir, hdir⟩
  let L := p.dropLast; let M : ℕ := L.length
  have hp_ne : p ≠ [] := fun h ↦ by simp [h] at hp_hd
  have hp_len : M + 1 = p.length := by
    simp [M, L, List.length_dropLast]; have := List.length_pos_of_ne_nil hp_ne; omega
  have hL_nd : L.Nodup := (List.dropLast_append_getLast? x₀ hp_last ▸ hp_nd).of_append_left
  let occTarget (x : V) (j : ℕ) : V :=
    if j = 0 ∧ x ∈ L then (p[L.idxOf x + 1]?).getD (dir x) else dir x
  have hocc_adj (x : V) (hx : x ∈ Λ) (j : ℕ) : occTarget x j ∈ adj x := by
    dsimp only [occTarget]
    split_ifs with h
    · have hiL : L.idxOf x < M := List.idxOf_lt_length_of_mem h.2
      have hi1 : L.idxOf x + 1 < p.length := by omega
      have h1 : L[L.idxOf x]'hiL = x := List.getElem_idxOf hiL
      have h2 : L[L.idxOf x]'hiL = p[L.idxOf x]'(by omega) := List.getElem_dropLast hiL
      have hx_eq : p[L.idxOf x]'(by omega) = x := h2.symm.trans h1
      rw [List.getElem?_eq_getElem hi1, Option.getD_some]
      simpa only [hx_eq] using List.isChain_iff_getElem.mp hp_ch (L.idxOf x) hi1
    · exact (hdir x hx).1
  let K_cap : ℕ := 1 + (Λ.card + 1) * (Λ.sup dist + 1)
  have hcyl_pos := exists_sleep_free_move_cylinder_pos hadj lam Λ (fun _ ↦ K_cap) occTarget
    (fun x hx j _ ↦ hocc_adj x hx j)
  let C : Set (ARWStack V) :=
    {ω | ∀ x ∈ Λ, ∀ j < K_cap, ω.move x j = occTarget x j ∧ ω.sleep x j = 0}
  have hC_sub : ∀ ω ∈ C, ∃ w' : Λ → Bool,
      terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w' ∧
      (∀ z : Λ, w' z = true → w z = true) ∧ w' ⟨x₀, hx₀⟩ = false := by
    intro ω hω
    have hbi_id {x : V} (hx : x ∈ Λ) {m : ℕ} (hm : m < K_cap) : blockStart (ω.sleep x) m = m := by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [blockStart_succ, ihm (Nat.lt_of_succ_lt hm),
          (hω x hx m (Nat.lt_of_succ_lt hm)).2]
    have hwalk_run : ∀ (k : ℕ) (hk : k ≤ M),
        let α := (L.take k).reverse
        IsLegalSeq Λ ω (wiredAddActive Λ v w) α ∧
        (∀ (z : V) (hz : z ∈ Λ), (toppleOn Λ ω (wiredAddActive Λ v w) α z).sleepCount = 1 →
          w ⟨z, hz⟩ = true) ∧
        (toppleOn Λ ω (wiredAddActive Λ v w) α (p[k]'(by omega))).IsActive ∧
        (∀ x, wordOdom α x = if x ∈ L.take k then 1 else 0) := by
      intro k; induction k with
      | zero =>
        intro _
        have hp0 : p[0]'(by omega) = v :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans
            (List.head?_eq_getElem?.symm.trans hp_hd))
        dsimp only; simp only [List.take_zero, List.reverse_nil]
        refine ⟨trivial, fun z hz hs ↦ ?_, ?_, fun _ ↦ by simp⟩
        · simp only [toppleOn_nil, restrictConfig_apply, hz, ↓reduceIte, wiredAddActive_apply] at hs
          by_cases hzv : z = v
          · subst hzv; rw [Function.update_self, sleepCount_addActive] at hs; cases hs
          · simp only [Function.update_of_ne hzv, boolToARWConfig_apply, hz, ↓reduceDIte] at hs
            cases hwz : w ⟨z, hz⟩ <;> simp [hwz] at hs ⊢
        · rw [hp0, toppleOn_nil, restrictConfig_apply, ite_eq_left hv, wiredAddActive_apply,
            Function.update_self]
          exact ARWState.addActive_isActive _
      | succ k ih =>
        intro hk; rcases ih (Nat.le_of_succ_le hk) with ⟨hleg, hsleep, hact_cur, hod⟩
        have hkL : k < M := hk; have hkP : k < p.length := by omega
        have hk1P : k + 1 < p.length := by omega
        let u_k := p[k]'hkP
        have hu_k_L : L[k]'hkL = u_k := by simp [L, u_k, List.getElem_dropLast]
        have hu_k_in : u_k ∈ Λ := hp_in u_k (List.getElem_mem hkP)
        have hnot_take : u_k ∉ L.take k := fun hmem ↦ by
          rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hi_eq⟩
          have hiL : i < L.length := by simp [List.length_take] at hi; omega
          have heqL : L[i]'hiL = L[k]'hkL := by simpa [hu_k_L] using hi_eq
          have hik := (List.Nodup.getElem_inj_iff hL_nd).mp heqL
          simp [List.length_take] at hi; omega
        let α := (L.take k).reverse
        have hod_uk : wordOdom α u_k = 0 := by rw [hod u_k, ite_eq_right hnot_take]
        have hK_pos : 0 < K_cap := by dsimp only [K_cap]; omega
        have hidx : L.idxOf u_k = k := by rw [← hu_k_L]; exact List.Nodup.idxOf_getElem hL_nd k hkL
        have hocc_uk : occTarget u_k 0 = p[k + 1]'hk1P := by
          dsimp only [occTarget]
          rw [ite_eq_left ⟨rfl, hu_k_L ▸ List.getElem_mem hkL⟩, hidx,
            List.getElem?_eq_getElem hk1P, Option.getD_some]
        have hfi : flatInstr (ω.move u_k) (ω.sleep u_k) (wordOdom α u_k) =
            .move (p[k + 1]'hk1P) := by
          have hfm := flatInstr_blockStart_add_eq_move (ω.move u_k) (ω.sleep u_k) 0
          rw [blockStart_zero, (hω u_k hu_k_in 0 hK_pos).2, add_zero,
            (hω u_k hu_k_in 0 hK_pos).1, hocc_uk] at hfm
          rwa [hod_uk]
        have htake : (L.take (k + 1)).reverse = u_k :: α := by
          rw [List.take_add_one, List.getElem?_eq_getElem hkL, Option.toList_some,
            List.reverse_append, hu_k_L]; rfl
        have hne_next : u_k ≠ p[k + 1]'hk1P := fun heq ↦
          absurd ((List.Nodup.getElem_inj_iff hp_nd).mp heq) (by omega)
        have hp1_in : p[k + 1]'hk1P ∈ Λ := hp_in _ (List.getElem_mem hk1P)
        dsimp only; rw [htake]
        refine ⟨⟨hleg, hu_k_in, hact_cur⟩, fun z hz hs ↦ ?_, ?_, fun x ↦ ?_⟩
        · rw [toppleOn_cons, restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim,
            hfi, applyInstr_move] at hs
          by_cases hzu : z = u_k
          · subst hzu; rw [moveTrans_apply_self hne_next,
              sleepCount_subActive_of_isActive hact_cur] at hs; cases hs
          · by_cases hzn : z = p[k + 1]'hk1P
            · subst hzn; rw [moveTrans_apply_target hne_next, sleepCount_addActive] at hs; cases hs
            · rw [moveTrans_apply_of_ne hzu hzn] at hs; exact hsleep z hz hs
        · rw [toppleOn_cons, restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h hp1_in).elim,
            hfi, applyInstr_move, moveTrans_apply_target hne_next]
          exact ARWState.addActive_isActive _
        · rw [wordOdom_cons, hod x, List.take_add_one, List.getElem?_eq_getElem hkL,
            Option.toList_some, hu_k_L]
          by_cases hxu : x = u_k
          · subst hxu; simp [hnot_take]
          · simp [hxu, Ne.symm hxu]
    rcases hwalk_run M le_rfl with ⟨hleg_M, hsleep_M, hact_M, hod_M⟩
    let α₀ := (L.take M).reverse
    have htakeM : L.take M = L := List.take_of_length_le le_rfl
    have hpM : p[M]'(by omega) = x₀ := by
      have hlast_eq : p.getLast hp_ne = x₀ :=
        Option.some.inj ((List.getLast?_eq_some_getLast hp_ne).symm.trans hp_last)
      simpa [List.getLast_eq_getElem, hp_len.symm] using hlast_eq
    have hx₀_act : (toppleOn Λ ω (wiredAddActive Λ v w) α₀ x₀).IsActive := hpM ▸ hact_M
    let pot (η : V → ARWState) : ℕ := ∑ x ∈ Λ, (η x).particleCount * (dist x + 1)
    have hpot_init : pot (toppleOn Λ ω (wiredAddActive Λ v w) α₀) ≤
        (Λ.card + 1) * (Λ.sup dist + 1) := by
      have hsum_pc : ∑ x ∈ Λ, (toppleOn Λ ω (wiredAddActive Λ v w) α₀ x).particleCount ≤
          Λ.card + 1 := by
        refine (sum_particleCount_toppleOn_le hleg_M).trans ?_
        rw [← Finset.add_sum_erase Λ _ hv, wiredAddActive_apply, Function.update_self,
          ARWState.particleCount_addActive]
        have h1 : (boolToARWConfig Λ w v).particleCount ≤ 1 := by
          simp only [boolToARWConfig_apply, hv, ↓reduceDIte]; cases w ⟨v, hv⟩ <;> decide
        have h2 : ∑ x ∈ Λ.erase v, (wiredAddActive Λ v w x).particleCount ≤ (Λ.erase v).card :=
          (Finset.sum_le_sum (g := fun _ ↦ 1) fun x hx ↦ by
            simp only [wiredAddActive_apply, Function.update_of_ne (Finset.mem_erase.mp hx).1,
              boolToARWConfig_apply, (Finset.mem_erase.mp hx).2, ↓reduceDIte]
            cases w ⟨x, (Finset.mem_erase.mp hx).2⟩ <;> decide).trans_eq (by simp)
        have := Finset.card_erase_add_one hv; omega
      exact (Finset.sum_le_sum fun x hx ↦ Nat.mul_le_mul_left _
          (Nat.succ_le_succ (Finset.le_sup (f := dist) hx))).trans
        ((Finset.sum_mul ..).symm.trans_le (Nat.mul_le_mul_right _ hsum_pc))
    have hfinish : ∀ (b : ℕ) (α : List V),
        IsLegalSeq Λ ω (wiredAddActive Λ v w) α →
        (∀ x ∈ L, 1 ≤ wordOdom α x) →
        (∀ x ∈ Λ, wordOdom α x + pot (toppleOn Λ ω (wiredAddActive Λ v w) α) ≤ K_cap) →
        pot (toppleOn Λ ω (wiredAddActive Λ v w) α) ≤ b →
        (∀ (z : V) (hz : z ∈ Λ), (toppleOn Λ ω (wiredAddActive Λ v w) α z).sleepCount = 1 →
          w ⟨z, hz⟩ = true ∧ z ≠ x₀) →
        ∃ β : List V, IsStabilizingSeq Λ ω (wiredAddActive Λ v w) β ∧
          (∀ (z : V) (hz : z ∈ Λ), (toppleOn Λ ω (wiredAddActive Λ v w) β z).sleepCount = 1 →
            w ⟨z, hz⟩ = true ∧ z ≠ x₀) := by
      intro b; induction b with
      | zero =>
        intro α hα _ _ hpot hsl
        refine ⟨α, ⟨hα, fun x hx hact ↦ ?_⟩, hsl⟩
        have hpos : 0 < (toppleOn Λ ω (wiredAddActive Λ v w) α x).particleCount * (dist x + 1) := by
          rcases ARWState.isActive_iff_exists.mp hact with ⟨n, hn⟩; rw [hn]; simp
        have hle := Finset.single_le_sum (f := fun z ↦
          (toppleOn Λ ω (wiredAddActive Λ v w) α z).particleCount * (dist z + 1))
          (fun _ _ ↦ Nat.zero_le _) hx
        dsimp only [pot] at hpot; omega
      | succ b ih =>
        intro α hα hge hcap hpot hsl
        by_cases hst : IsStableOn Λ (toppleOn Λ ω (wiredAddActive Λ v w) α)
        · exact ⟨α, ⟨hα, hst⟩, hsl⟩
        · rw [isStableOn_iff] at hst; push Not at hst
          rcases hst with ⟨x, hxΛ, hxact⟩
          have hpot_pos : 0 < pot (toppleOn Λ ω (wiredAddActive Λ v w) α) := by
            have h1 : 0 < (toppleOn Λ ω (wiredAddActive Λ v w) α x).particleCount *
                (dist x + 1) := by
              rcases ARWState.isActive_iff_exists.mp hxact with ⟨n, hn⟩; rw [hn]; simp
            have h2 := Finset.single_le_sum (f := fun z ↦
              (toppleOn Λ ω (wiredAddActive Λ v w) α z).particleCount * (dist z + 1))
              (fun _ _ ↦ Nat.zero_le _) hxΛ
            dsimp only [pot]; omega
          have hj_lt : wordOdom α x < K_cap := by have := hcap x hxΛ; omega
          have hocc_dir : occTarget x (wordOdom α x) = dir x := by
            dsimp only [occTarget]
            exact ite_eq_right fun ⟨h0, hxL⟩ ↦ by have := hge x hxL; omega
          have hfi : flatInstr (ω.move x) (ω.sleep x) (wordOdom α x) = .move (dir x) := by
            have hfm := flatInstr_blockStart_add_eq_move (ω.move x) (ω.sleep x) (wordOdom α x)
            rwa [hbi_id hxΛ hj_lt, (hω x hxΛ (wordOdom α x) hj_lt).2, add_zero,
              (hω x hxΛ (wordOdom α x) hj_lt).1, hocc_dir] at hfm
          have hdir_ne : x ≠ dir x := fun heq ↦ by
            rcases (hdir x hxΛ).2 with hout | ⟨_, hlt⟩
            · exact hout (heq ▸ hxΛ)
            · rw [← heq] at hlt; omega
          let η := toppleOn Λ ω (wiredAddActive Λ v w) α
          have hpot_dec : pot (toppleOn Λ ω (wiredAddActive Λ v w) (x :: α)) + 1 ≤ pot η := by
            have hrestr (η' : V → ARWState) : pot (restrictConfig Λ η') = pot η' :=
              Finset.sum_congr rfl fun z hz ↦ by simp [hz]
            have hxpc : 1 ≤ (η x).particleCount := by
              rcases ARWState.isActive_iff_exists.mp hxact with ⟨n, hn⟩
              change 1 ≤ (toppleOn Λ ω (wiredAddActive Λ v w) α x).particleCount; rw [hn]; simp
            rw [toppleOn_cons, hrestr, hfi, applyInstr_move]
            dsimp only [pot]
            rw [← Finset.add_sum_erase Λ _ hxΛ, ← Finset.add_sum_erase Λ (fun z ↦
              (η z).particleCount * (dist z + 1)) hxΛ,
              moveTrans_apply_self hdir_ne, ARWState.particleCount_subActive hxact]
            rcases (hdir x hxΛ).2 with hout | ⟨hdir_in, hdist_lt⟩
            · have her : ∑ z ∈ Λ.erase x, (moveTrans x (dir x) η z).particleCount * (dist z + 1) =
                  ∑ z ∈ Λ.erase x, (η z).particleCount * (dist z + 1) :=
                Finset.sum_congr rfl fun z hz ↦ by
                  have hzd : z ≠ dir x := fun h ↦ hout (h ▸ (Finset.mem_erase.mp hz).2)
                  rw [moveTrans_apply_of_ne (Finset.mem_erase.mp hz).1 hzd]
              rw [her, Nat.sub_mul, one_mul]
              dsimp only [η] at hxpc ⊢
              have := Nat.le_mul_of_pos_left (dist x + 1) hxpc; omega
            · have hdir_er : dir x ∈ Λ.erase x := Finset.mem_erase.mpr ⟨hdir_ne.symm, hdir_in⟩
              have her : ∑ z ∈ (Λ.erase x).erase (dir x),
                    (moveTrans x (dir x) η z).particleCount * (dist z + 1) =
                  ∑ z ∈ (Λ.erase x).erase (dir x), (η z).particleCount * (dist z + 1) :=
                Finset.sum_congr rfl fun z hz ↦ by
                  rw [moveTrans_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                    (Finset.mem_erase.mp hz).1]
              rw [← Finset.add_sum_erase (Λ.erase x) _ hdir_er,
                ← Finset.add_sum_erase (Λ.erase x) (fun z ↦
                  (η z).particleCount * (dist z + 1)) hdir_er,
                moveTrans_apply_target hdir_ne, ARWState.particleCount_addActive, her,
                Nat.sub_mul, one_mul, Nat.add_mul, one_mul]
              dsimp only [η] at hxpc ⊢
              have := Nat.le_mul_of_pos_left (dist x + 1) hxpc; omega
          refine ih (x :: α) ⟨hα, hxΛ, hxact⟩
            (fun z hz ↦ (hge z hz).trans (by simp [wordOdom_cons]))
            (fun z hz ↦ by
              have hc := hcap z hz; rw [wordOdom_cons]
              dsimp only [η] at hpot_dec; split_ifs <;> omega)
            (by dsimp only [η] at hpot_dec; omega) fun z hz hs ↦ ?_
          rw [toppleOn_cons, restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim,
            hfi, applyInstr_move] at hs
          by_cases hzx : z = x
          · subst hzx; rw [moveTrans_apply_self hdir_ne,
              sleepCount_subActive_of_isActive hxact] at hs; cases hs
          · by_cases hzd : z = dir x
            · subst hzd; rw [moveTrans_apply_target hdir_ne, sleepCount_addActive] at hs; cases hs
            · rw [moveTrans_apply_of_ne hzx hzd] at hs; exact hsl z hz hs
    rcases hfinish ((Λ.card + 1) * (Λ.sup dist + 1)) α₀ hleg_M
      (fun x hx ↦ by rw [hod_M x, htakeM, ite_eq_left hx])
      (fun x _ ↦ by
        rw [hod_M x]; dsimp only [K_cap]; split_ifs <;> omega)
      hpot_init
      (fun z hz hs ↦ ⟨hsleep_M z hz hs, fun hzx₀ ↦ by
        subst hzx₀; rcases ARWState.isActive_iff_exists.mp hx₀_act with ⟨n, hn⟩
        rw [hn] at hs; cases hs⟩) with ⟨β, hβ, hβ_sl⟩
    refine ⟨terminalBoolConfig Λ (wiredAddActive Λ v w) ω, rfl, fun z hz ↦ ?_, ?_⟩
    · simp only [terminalBoolConfig_apply, terminalStateConfig_eq_of_isStabilizingSeq hβ,
        decide_eq_true_eq] at hz
      exact (hβ_sl z.val z.property hz).1
    · simp only [terminalBoolConfig_apply, terminalStateConfig_eq_of_isStabilizingSeq hβ,
        decide_eq_false_iff_not]
      exact fun h1 ↦ (hβ_sl x₀ hx₀ h1).2 rfl
  have hsum_pos : 0 < ∑ w' : Λ → Bool,
      if (∀ z : Λ, w' z = true → w z = true) ∧ w' ⟨x₀, hx₀⟩ = false then
        wiredSingleSiteMatrix Λ adj lam v w w'
      else 0 := by
    have hm (w' : Λ → Bool) : MeasurableSet
        {ω : ARWStack V | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'} :=
      (measurable_terminalBoolConfig Λ (wiredAddActive Λ v w)) (measurableSet_singleton w')
    let G : Finset (Λ → Bool) := Finset.univ.filter fun w' ↦
      (∀ z : Λ, w' z = true → w z = true) ∧ w' ⟨x₀, hx₀⟩ = false
    have hsub : C ⊆ ⋃ w' ∈ G, {ω | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'} := by
      intro ω hω; rcases hC_sub ω hω with ⟨w', heq, hle, hfalse⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hfalse⟩) heq
    have hpw : Set.PairwiseDisjoint (G : Set (Λ → Bool))
        (fun w' ↦ {ω : ARWStack V | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'}) :=
      fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (Eq.trans (Set.mem_ofPred_eq.mp h1).symm (Set.mem_ofPred_eq.mp h2))
    have _ := isProbabilityMeasure_arwStackMeasure hadj lam
    have hle_m := measureReal_mono (μ := arwStackMeasure adj lam) hsub (measure_ne_top _ _)
    rw [measureReal_biUnion_finset hpw (fun w' _ ↦ hm w'), Finset.sum_filter] at hle_m
    simpa only [wiredSingleSiteMatrix_apply] using lt_of_lt_of_le hcyl_pos hle_m
  by_contra hno
  have hzero : ∑ w' : Λ → Bool,
      (if (∀ z : Λ, w' z = true → w z = true) ∧ w' ⟨x₀, hx₀⟩ = false then
        wiredSingleSiteMatrix Λ adj lam v w w' else 0) = 0 :=
    Finset.sum_eq_zero fun w' _ ↦ by
      split_ifs with h
      · refine le_antisymm (le_of_not_gt fun hpos ↦ hno ⟨w', hpos, h.1, h.2⟩) ?_
        rw [wiredSingleSiteMatrix_apply]; exact measureReal_nonneg
      · rfl
  linarith

private lemma pow_clear_to_empty_pos_of_step {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix (S → Bool) (S → Bool) ℝ} (hP : IsStochasticMatrix P)
    (hstep : ∀ (w : S → Bool) (x₀ : S), ∃ w' : S → Bool, 0 < P w w' ∧
      (∀ z : S, w' z = true → w z = true) ∧ w' x₀ = false) :
    ∀ (k : ℕ) (w : S → Bool), (Finset.univ.filter fun x : S ↦ w x = true).card ≤ k →
      0 < (P ^ k) w (fun _ ↦ false) := by
  intro k; induction k with
  | zero =>
    intro w hcard
    have hw : w = fun _ ↦ false := funext fun x ↦ by
      cases hx : w x with
      | false => rfl
      | true =>
        have hmem : x ∈ Finset.univ.filter (fun z : S ↦ w z = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have := Finset.card_pos.mpr ⟨x, hmem⟩; omega
    subst hw; simp [pow_zero]
  | succ k ih =>
    intro w hcard
    by_cases hne : (Finset.univ.filter fun x : S ↦ w x = true).Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      rcases hstep w x₀ with ⟨w', hww', hsub, hfalse⟩
      have hcard' : (Finset.univ.filter fun x : S ↦ w' x = true).card ≤ k := by
        have hss : (Finset.univ.filter fun x : S ↦ w' x = true) ⊆
            (Finset.univ.filter fun x : S ↦ w x = true).erase x₀ := fun z hz ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hz ⊢
          refine ⟨fun heq ↦ ?_, hsub z hz⟩
          rw [heq, hfalse] at hz; cases hz
        have h1 := Finset.card_le_card hss; have h2 := Finset.card_erase_add_one hx₀; omega
      rw [pow_succ', Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hww' (ih w' hcard'))
        (Finset.single_le_sum (fun u _ ↦ mul_nonneg (hP.1 w u) ((hP.pow k).1 u _))
          (Finset.mem_univ w'))
    · have hw : w = fun _ ↦ false := funext fun x ↦ by
        cases hx : w x with
        | false => rfl
        | true => exact (hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩).elim
      subst hw
      rcases (Finset.univ : Finset S).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
      · have : IsEmpty S := Finset.univ_eq_empty_iff.mp hemp
        have hsub : Subsingleton (S → Bool) := inferInstance
        have hsum := (hP.pow (k + 1)).2 (fun _ ↦ false)
        rw [Finset.sum_eq_single (fun _ ↦ false) (fun b _ hb ↦ (hb (hsub.elim _ _)).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at hsum
        linarith
      · rcases hstep (fun _ ↦ false) x₀ with ⟨w', hww', hsub, _⟩
        have hw' : w' = fun _ ↦ false := funext fun z ↦ by
          cases hz : w' z with
          | false => rfl | true => exact absurd (hsub z hz) (by decide)
        rw [hw'] at hww'; rw [pow_succ', Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos hww' (ih (fun _ ↦ false) (by simp)))
          (Finset.single_le_sum (fun u _ ↦ mul_nonneg (hP.1 _ u) ((hP.pow k).1 u _))
            (Finset.mem_univ (fun _ ↦ false)))

/-- Under escape paths and reachability inside `Λ` from `v`, the `Λ.card`-th power of
`wiredSingleSiteMatrix Λ adj lam v` reaches the all-empty configuration with strictly positive
probability from every starting configuration `w`. -/
theorem pow_card_wiredSingleSiteMatrix_pos_empty {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    {v : V} (hv : v ∈ Λ) (hreach : IsReachableIn adj Λ v) (w : Λ → Bool) :
    0 < ((wiredSingleSiteMatrix Λ adj lam v) ^ Λ.card) w (fun _ ↦ false) := by
  refine pow_clear_to_empty_pos_of_step (isStochasticMatrix_wiredSingleSiteMatrix Λ hadj lam v)
    (fun u x₀ ↦ exists_single_step_clear_site_pos hadj hEsc lam u hv x₀.val x₀.property
      (hreach x₀.val x₀.property))
    Λ.card w ?_
  calc (Finset.univ.filter fun x : Λ ↦ w x = true).card
      ≤ (Finset.univ : Finset Λ).card := Finset.card_filter_le _ _
    _ = Λ.card := Fintype.card_coe Λ

/-- Under escape paths on any nonempty `Λ`, the `Λ.card`-th power of `wiredUniformMatrix Λ adj lam`
reaches the all-empty configuration with strictly positive probability from every `w`. -/
theorem pow_card_wiredUniformMatrix_pos_empty {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {Λ : Finset V} (hΛ : Λ.Nonempty) {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ) (w : Λ → Bool) :
    0 < ((wiredUniformMatrix Λ adj lam) ^ Λ.card) w (fun _ ↦ false) := by
  have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  refine pow_clear_to_empty_pos_of_step (isStochasticMatrix_wiredUniformMatrix Λ hadj lam)
    (fun u x₀ ↦ ?_) Λ.card w ?_
  · rcases exists_single_step_clear_site_pos hadj hEsc lam u x₀.property x₀.val x₀.property
        ⟨[x₀.val], fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ x₀.property,
          List.isChain_singleton _, rfl, rfl⟩ with ⟨w', hpos, hle, hfalse⟩
    refine ⟨w', ?_, hle, hfalse⟩
    rw [wiredUniformMatrix_apply_of_nonempty hΛ]
    exact mul_pos (inv_pos.mpr hcard_pos) (lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun v _ ↦ (isStochasticMatrix_wiredSingleSiteMatrix Λ hadj lam v).1 u w') x₀.property))
  · calc (Finset.univ.filter fun x : Λ ↦ w x = true).card
        ≤ (Finset.univ : Finset Λ).card := Finset.card_filter_le _ _
      _ = Λ.card := Fintype.card_coe Λ

private lemma doeblin_unique_stationary {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {k : ℕ} {w₀ : S}
    (hmin : ∀ w : S, 0 < (P ^ k) w w₀) {π₁ π₂ : S → ℝ}
    (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂)
    (hs₁ : IsStationaryMeasure P π₁) (hs₂ : IsStationaryMeasure P π₂) :
    π₁ = π₂ := by
  by_contra hne
  have htv_pos : 0 < tvDistVec π₁ π₂ :=
    lt_of_le_of_ne (tvDistVec_nonneg π₁ π₂) (Ne.symm (mt tvDistVec_eq_zero_iff.mp hne))
  have hQ := hP.pow k
  have hQ₁ : π₁ ᵥ* (P ^ k) = π₁ := (isStationaryMeasure_iff _ _).mp (hs₁.pow k)
  have hQ₂ : π₂ ᵥ* (P ^ k) = π₂ := (isStationaryMeasure_iff _ _).mp (hs₂.pow k)
  have hS_ne : (Finset.univ : Finset S).Nonempty := ⟨w₀, Finset.mem_univ w₀⟩
  let ε : ℝ := (Finset.univ : Finset S).inf' hS_ne fun w ↦ (P ^ k) w w₀
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS_ne).mpr fun w _ ↦ hmin w
  have hε_le (w : S) : ε ≤ (P ^ k) w w₀ := Finset.inf'_le (fun u ↦ (P ^ k) u w₀) (Finset.mem_univ w)
  have hsum_zero : ∑ w : S, (π₁ w - π₂ w) = 0 := by
    rw [Finset.sum_sub_distrib, hπ₁.sum_eq_one, hπ₂.sum_eq_one, sub_self]
  have hcontr : ∑ y : S, |π₁ y - π₂ y| ≤ (1 - ε) * ∑ w : S, |π₁ w - π₂ w| := by
    calc ∑ y : S, |π₁ y - π₂ y|
        = ∑ y : S, |∑ w : S, (π₁ w - π₂ w) * ((P ^ k) w y - if y = w₀ then ε else 0)| := by
          refine Finset.sum_congr rfl fun y _ ↦ congrArg abs ?_
          have h1 : π₁ y - π₂ y = ∑ w : S, (π₁ w - π₂ w) * (P ^ k) w y := by
            rw [← congrFun hQ₁ y, ← congrFun hQ₂ y]
            simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
          have h2 : ∑ w : S, (π₁ w - π₂ w) * (if y = w₀ then ε else 0) = 0 := by
            rw [← Finset.sum_mul, hsum_zero, zero_mul]
          rw [h1, Finset.sum_congr rfl fun w _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib, h2,
            sub_zero]
      _ ≤ ∑ y : S, ∑ w : S, |(π₁ w - π₂ w) * ((P ^ k) w y - if y = w₀ then ε else 0)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w : S, ∑ y : S, |π₁ w - π₂ w| * ((P ^ k) w y - if y = w₀ then ε else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_mul]; congr 1; rw [abs_of_nonneg]
          split_ifs with hy <;> [subst hy; skip] <;> linarith [hε_le w, hQ.1 w y]
      _ = ∑ w : S, |π₁ w - π₂ w| * (1 - ε) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hQ.2 w, Finset.sum_ite_eq']; simp
      _ = (1 - ε) * ∑ w : S, |π₁ w - π₂ w| := by rw [← Finset.sum_mul, mul_comm]
  rw [tvDistVec_apply] at htv_pos; nlinarith

/-- **Exact Sampling Theorem (single-site uniqueness)**: under escape paths and reachability from
`v ∈ Λ`, `wiredExactSampleVec Λ adj lam` is the unique stationary probability distribution of
`wiredSingleSiteMatrix Λ adj lam v`. -/
theorem eq_wiredExactSampleVec_of_isStationary_singleSite {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    {v : V} (hv : v ∈ Λ) (hreach : IsReachableIn adj Λ v) {π : (Λ → Bool) → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure (wiredSingleSiteMatrix Λ adj lam v) π) :
    π = wiredExactSampleVec Λ adj lam :=
  doeblin_unique_stationary (isStochasticMatrix_wiredSingleSiteMatrix Λ hadj lam v)
    (pow_card_wiredSingleSiteMatrix_pos_empty hadj hEsc lam hv hreach) hπ
    (isProbDist_wiredExactSampleVec Λ hadj lam) hstat
    (isStationaryMeasure_wiredSingleSite hadj hEsc lam hv)

/-- **Exact Sampling Theorem (uniformly driven uniqueness)**: under escape paths on any nonempty
`Λ`, `wiredExactSampleVec Λ adj lam` is the unique stationary probability distribution of
`wiredUniformMatrix Λ adj lam`. -/
theorem eq_wiredExactSampleVec_of_isStationary_uniform {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {Λ : Finset V} (hΛ : Λ.Nonempty)
    {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ)
    (lam : ℝ) {π : (Λ → Bool) → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (wiredUniformMatrix Λ adj lam) π) :
    π = wiredExactSampleVec Λ adj lam :=
  doeblin_unique_stationary (isStochasticMatrix_wiredUniformMatrix Λ hadj lam)
    (pow_card_wiredUniformMatrix_pos_empty hΛ hadj hEsc lam) hπ
    (isProbDist_wiredExactSampleVec Λ hadj lam) hstat
    (isStationaryMeasure_wiredUniform hadj hEsc lam)

end ExactSampling

end ProbabilityTheory
