/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ActivityCriterion

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.PoissonComparison
import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.SupercriticalDensity
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Threshold Sharpness and Universality for Activated Random Walk on `ℤ^d`

This module formalizes the Rolla–Sidoravicius–Zindy universality and threshold-sharpness theory
for the absorbing-state phase transition of Activated Random Walk (ARW) on `ℤ^d` (`d ≥ 1`,
`[NeZero d]`) at positive sleep rate `lam > 0`, proving every theorem unconditionally under
standard Lean axioms:
- the universal weak-stabilization lower bound `lam / (1 + lam) ≤ arwCriticalDensity d lam`
  (`div_one_add_le_arwCriticalDensity`, sharp for `-1 ≤ lam`) and non-triviality / unit
  upper bound `0 < arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1`
  (`rolla_sidoravicius_zindy_criticalDensity_bounds`),
- universal subcritical local fixation below `arwCriticalDensity d lam` (via `PoissonComparison`)
  and supercritical sustained activity and non-fixation above `arwCriticalDensity d lam` in every
  dimension `d ≥ 1` (via `SupercriticalDensity`),
- off-criticality equivalences and unique-threshold characterizations, and
- base-case and hypothesis-sharpness theorems.

## Main results

All public declarations live in `namespace PaperLib.ProbabilityTheory`:

- **Universal critical-density bounds (`d ≥ 1`, standard Lean axioms)**:
  - `div_one_add_le_arwCriticalDensity`: `lam / (1 + lam) ≤ arwCriticalDensity d lam` for every
    dimension `d ≥ 1` and `-1 ≤ lam` (non-trivial for `0 ≤ lam`; holds via `≤ 0 ≤` on `[-1, 0]`).
  - `rolla_sidoravicius_zindy_criticalDensity_bounds`: `0 < arwCriticalDensity d lam` and
    `arwCriticalDensity d lam ≤ 1` for every dimension `d ≥ 1` and sleep rate `lam > 0`.
- **Unconditional subcritical fixation & supercritical activity (`d ≥ 1`, `lam > 0`, standard Lean
  axioms)**:
  - `rolla_sidoravicius_zindy_subcritical_fixatesLocally`: every `ℤ^d`-ergodic initial law `ν` of
    density `ζ < arwCriticalDensity d lam` fixates locally almost surely under
    `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`.
  - `rolla_sidoravicius_zindy_supercritical_staysActive`: every `ℤ^d`-ergodic initial law `ν` of
    density `ζ > arwCriticalDensity d lam` stays active almost surely under
    `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`.
  - `rolla_sidoravicius_zindy_supercritical_not_fixatesLocally`: supercritical ergodic initial
    laws satisfy `¬ FixatesLocally d q.1 q.2` almost surely.
- **Unconditional threshold characterizations (`d ≥ 1`, `lam > 0`, standard Lean axioms)**:
  - `staysActive_ae_iff_arwCriticalDensity_lt_of_ne` and
    `fixatesLocally_ae_iff_lt_arwCriticalDensity_of_ne`: exact off-criticality equivalences for
    `ζ ≠ arwCriticalDensity d lam`.
  - `eq_arwCriticalDensity_of_ergodic_dichotomy` and `existsUnique_arwThresholdDensity`:
    `arwCriticalDensity d lam` is the unique real threshold separating subcritical almost-sure
    local fixation from supercritical almost-sure failure of local fixation across ergodic laws.
- **Unmarked base cases & hypothesis-sharpness witnesses under standard Lean axioms**:
  - `arwCriticalDensity_dim_le_two_bounds`: unconditional bounds
    `0 ≤ arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1` for `1 ≤ d ≤ 2` and `lam : ℝ`.
  - `arwCriticalDensity_eq_zero_of_nonpos` and `staysActive_ae_of_nonpos_sleep_of_pos_density`:
    for `1 ≤ d ≤ 2` and `lam ≤ 0`, `arwCriticalDensity d lam = 0` and every positive-density
    ergodic law stays active almost surely, showing `0 < lam` cannot be dropped in
    `0 < arwCriticalDensity d lam`.
  - `exists_shiftInvariant_nonErgodic_mixed_fixation` and
    `exists_shiftInvariant_nonErgodic_mixed_fixation_of_pos_lt_three`: explicit shift-invariant
    non-ergodic convex combinations failing both almost-sure fixation and almost-sure
    non-fixation, showing ergodicity (`IsErgodicLatticeShift`) cannot be dropped.

## References

- L. T. Rolla, V. Sidoravicius, and O. Zindy (2019), "Universality and Sharpness in Activated
  Random Walks", *Annales Henri Poincaré* 20(6), 1823–1835, DOI: `10.1007/s00023-019-00797-0`,
  Theorem 1.
- A. Stauffer and L. Taggi (2018), "Critical density of activated random walks on transitive
  graphs", *The Annals of Probability* 46(4), 2190–2220, DOI: `10.1214/17-AOP1224`, Theorem 1.3.
- L. T. Rolla and V. Sidoravicius (2012), "Absorbing-state phase transition for driven-dissipative
  stochastic dynamics on `ℤ`", *Inventiones Mathematicae* 188(1), 127–150,
  DOI: `10.1007/s00222-011-0344-5`, Theorem 2 (published online 2011).
- V. Sidoravicius and A. Teixeira (2017), "Absorbing-state transition for Stochastic Sandpiles and
  Activated Random Walks", *Electronic Journal of Probability* 22, paper no. 33, 1–35,
  DOI: `10.1214/17-EJP50`, Theorem 1.1.
- L. T. Rolla (2020), "Activated Random Walks on `ℤ^d`", *Probability Surveys* 17, 478–544,
  DOI: `10.1214/19-PS339`, Theorem 7.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

private lemma not_ae_and_ae_not {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → Prop} (h₁ : ∀ᵐ q ∂P, A q) (h₂ : ∀ᵐ q ∂P, ¬ A q) :
    False := by
  have hbot : ∀ᵐ _ ∂P, False := (h₁.and h₂).mono fun _ h ↦ h.2 h.1
  simp [ae_iff] at hbot

/-! ### 0. Weak stabilization at a single site and the Stauffer–Taggi–Rolla lower bound -/

section WeakStabilization

private def IsWeakLegalAt {V : Type*} [DecidableEq V] (Λ : Finset V) (x : V)
    (ω : ARWStack V) (η₀ : V → ARWState) : List V → Prop
  | [] => True
  | z :: α =>
      IsWeakLegalAt Λ x ω η₀ α ∧ z ∈ Λ ∧ (toppleOn Λ ω η₀ α z).IsActive ∧
        (z = x → 2 ≤ (toppleOn Λ ω η₀ α x).particleCount)

private def IsWeakStableAt {V : Type*} (Λ : Finset V) (x : V) (η : V → ARWState) : Prop :=
  (∀ y ∈ Λ, y ≠ x → ¬ (η y).IsActive) ∧ (η x).particleCount ≤ 1

private def zeroSleepAt {V : Type*} [DecidableEq V] (x : V) (ω : ARWStack V) : ARWStack V :=
  (arwStackEquiv V).symm (ω.move, Function.update ω.sleep x 0)

private def liftWeakSeq {V : Type*} [DecidableEq V] (x : V) (g : ℕ → ℕ) : List V → List V
  | [] => []
  | z :: α =>
      (if z = x then List.replicate (g (wordOdom α x) + 1) x else [z]) ++ liftWeakSeq x g α

private example :
    let Λ : Finset (Fin 1) := {0}
    let ω : ARWStack (Fin 1) := ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩
    IsWeakLegalAt Λ 0 ω (initConfig fun _ ↦ 2) [0] ∧
      IsWeakStableAt Λ 0 (initConfig fun _ ↦ 1) :=
  ⟨⟨trivial, Finset.mem_singleton_self 0, rfl, fun _ ↦ le_rfl⟩,
    ⟨fun _ hy hne ↦ absurd (Finset.mem_singleton.mp hy) hne, le_rfl⟩⟩

private lemma isLegalSeq_of_isWeakLegalAt {V : Type*} [DecidableEq V] {Λ : Finset V} {x : V}
    {ω : ARWStack V} {η₀ : V → ARWState} {α : List V} (h : IsWeakLegalAt Λ x ω η₀ α) :
    IsLegalSeq Λ ω η₀ α := by
  induction α with
  | nil => exact trivial
  | cons z α ih =>
    rcases h with ⟨hα, hzΛ, hzact, _⟩
    exact ⟨ih hα, hzΛ, hzact⟩

private lemma weakLegal_state_at_x {V : Type*} [DecidableEq V] {Λ : Finset V} {x : V}
    {ω : ARWStack V} {η₀ : V → ℕ} {α : List V} (h : IsWeakLegalAt Λ x ω (initConfig η₀) α) :
    toppleOn Λ ω (initConfig η₀) α x ≠ .sleepy ∧
      (0 < wordOdom α x → (toppleOn Λ ω (initConfig η₀) α x).IsActive) := by
  induction α with
  | nil =>
    refine ⟨?_, fun hpos ↦ absurd hpos (Nat.not_lt_zero _)⟩
    by_cases hx : x ∈ Λ
    · simp [restrictConfig_apply, hx]
    · simp [hx]
  | cons z α ih =>
    obtain ⟨hα, hzΛ, hzact, hzx2⟩ := h
    rcases ih hα with ⟨hne_sl, hpos_act⟩
    by_cases hxΛ : x ∈ Λ
    · by_cases hzx : z = x
      · subst hzx
        have h2 : 2 ≤ (toppleOn Λ ω (initConfig η₀) α z).particleCount := hzx2 rfl
        rcases ARWState.isActive_iff_exists.mp hzact with ⟨n, hn⟩
        cases n with
        | zero =>
          rw [hn] at h2
          exact absurd h2 (by decide)
        | succ m =>
          have hst : (applyInstr z (flatInstr (ω.move z) (ω.sleep z) (wordOdom α z))
              (toppleOn Λ ω (initConfig η₀) α) z).IsActive := by
            cases flatInstr (ω.move z) (ω.sleep z) (wordOdom α z) with
            | sleep =>
              rw [applyInstr_sleep, sleepTrans_of_two_le h2, hn]
              exact ARWState.isActive_active_prop (m + 1)
            | move w =>
              rw [applyInstr_move]
              by_cases hwz : z = w
              · subst hwz
                rw [moveTrans_self_of_isActive hzact, hn]
                exact ARWState.isActive_active_prop (m + 1)
              · rw [moveTrans_apply_self hwz, hn, ARWState.subActive_active_succ]
                exact ARWState.isActive_active_prop m
          have htop : (toppleOn Λ ω (initConfig η₀) (z :: α) z).IsActive := by
            simpa [restrictConfig_apply, hxΛ] using hst
          refine ⟨fun hsl ↦ ARWState.not_isActive_sleepy (hsl ▸ htop), fun _ ↦ htop⟩
      · have hne_xz : x ≠ z := Ne.symm hzx
        have hpres :
            toppleOn Λ ω (initConfig η₀) (z :: α) x ≠ .sleepy ∧
              ((toppleOn Λ ω (initConfig η₀) α x).IsActive →
                (toppleOn Λ ω (initConfig η₀) (z :: α) x).IsActive) := by
          cases hι : flatInstr (ω.move z) (ω.sleep z) (wordOdom α z) with
          | sleep =>
            simp only [toppleOn_cons, restrictConfig_apply, ite_eq_left hxΛ, hι, applyInstr_sleep,
              sleepTrans_apply_of_ne hne_xz]
            exact ⟨hne_sl, id⟩
          | move w =>
            by_cases hxw : x = w
            · subst hxw
              simp only [toppleOn_cons, restrictConfig_apply, ite_eq_left hxΛ, hι, applyInstr_move,
                moveTrans_apply_target hzx]
              exact ⟨fun hsl ↦ ARWState.not_isActive_sleepy
                (hsl ▸ ARWState.addActive_isActive _),
                fun _ ↦ ARWState.addActive_isActive _⟩
            · simp only [toppleOn_cons, restrictConfig_apply, ite_eq_left hxΛ, hι, applyInstr_move,
                moveTrans_apply_of_ne hne_xz hxw]
              exact ⟨hne_sl, id⟩
        rcases hpres with ⟨hne_sl', hpres_act⟩
        refine ⟨hne_sl', fun hpos ↦ hpres_act (hpos_act ?_)⟩
        rwa [wordOdom_cons_of_ne hzx] at hpos
    · have hzero : toppleOn Λ ω (initConfig η₀) (z :: α) x = .zero :=
        toppleOn_apply_of_notMem Λ ω (initConfig η₀) (z :: α) hxΛ
      have hcons : IsWeakLegalAt Λ x ω (initConfig η₀) (z :: α) := ⟨hα, hzΛ, hzact, hzx2⟩
      have hnot_mem : x ∉ z :: α :=
        fun hm ↦ hxΛ (mem_of_isLegalSeq (isLegalSeq_of_isWeakLegalAt hcons) hm)
      refine ⟨by rw [hzero]; decide, fun hpos ↦ ?_⟩
      exact absurd ((wordOdom_pos_iff (z :: α) x).mp hpos) hnot_mem

private lemma blockStart_zero_fun : ∀ k : ℕ, blockStart (0 : ℕ → ℕ) k = k
  | 0 => rfl
  | k + 1 => by
      rw [blockStart_succ, blockStart_zero_fun k]
      rfl

private lemma wordOdom_replicate {V : Type*} [DecidableEq V] (x y : V) (n : ℕ) :
    wordOdom (List.replicate n x) y = if y = x then n else 0 := by
  induction n with
  | zero => simp [wordOdom]
  | succ n ih =>
    rw [List.replicate_succ]
    by_cases hyx : y = x
    · subst hyx
      simp [ih]
    · simp [wordOdom_cons_of_ne (Ne.symm hyx), ih, hyx]

private lemma replicate_sleep_at_x {V : Type*} [DecidableEq V] {Λ : Finset V} {x : V}
    {ω : ARWStack V} {η₀ : V → ARWState} {α : List V} {k : ℕ}
    (hα : IsWeakLegalAt Λ x ω η₀ α) (hxΛ : x ∈ Λ)
    (hxact : (toppleOn Λ ω η₀ α x).IsActive)
    (hx2 : 2 ≤ (toppleOn Λ ω η₀ α x).particleCount)
    (hod : wordOdom α x = blockStart (ω.sleep x) k) :
    ∀ {r : ℕ}, r ≤ ω.sleep x k →
      IsWeakLegalAt Λ x ω η₀ (List.replicate r x ++ α) ∧
        toppleOn Λ ω η₀ (List.replicate r x ++ α) = toppleOn Λ ω η₀ α ∧
        wordOdom (List.replicate r x ++ α) x = blockStart (ω.sleep x) k + r := by
  intro r hr
  induction r with
  | zero =>
    simp [hα, hod]
  | succ r ih =>
    have hr_lt : r < ω.sleep x k := Nat.lt_of_succ_le hr
    rcases ih (le_of_lt hr_lt) with ⟨hleg_r, htop_r, hod_r⟩
    rw [List.replicate_succ, List.cons_append]
    have hfl : flatInstr (ω.move x) (ω.sleep x)
        (wordOdom (List.replicate r x ++ α) x) = .sleep := by
      rw [hod_r]
      exact flatInstr_blockStart_add_eq_sleep (ω.move x) (ω.sleep x) hr_lt
    have htop_succ : toppleOn Λ ω η₀ (x :: (List.replicate r x ++ α)) = toppleOn Λ ω η₀ α := by
      simp only [toppleOn_cons, hfl, htop_r, applyInstr_sleep, sleepTrans_of_two_le hx2,
        restrictConfig_toppleOn]
    refine ⟨⟨hleg_r, hxΛ, ?_, fun _ ↦ ?_⟩, htop_succ, ?_⟩
    · rwa [htop_r]
    · rwa [htop_r]
    · rw [wordOdom_cons_self, hod_r, Nat.add_assoc]

private lemma liftWeakSeq_spec {V : Type*} [DecidableEq V] {Λ : Finset V} {x : V}
    (ω : ARWStack V) (η₀ : V → ARWState) :
    ∀ {α₀ : List V}, IsWeakLegalAt Λ x (zeroSleepAt x ω) η₀ α₀ →
      let α := liftWeakSeq x (ω.sleep x) α₀
      IsWeakLegalAt Λ x ω η₀ α ∧
        toppleOn Λ ω η₀ α = toppleOn Λ (zeroSleepAt x ω) η₀ α₀ ∧
        wordOdom α x = blockStart (ω.sleep x) (wordOdom α₀ x) ∧
        (∀ y, y ≠ x → wordOdom α y = wordOdom α₀ y) ∧
        α₀.length ≤ α.length := by
  intro α₀ hα₀
  induction α₀ with
  | nil =>
    exact ⟨trivial, rfl, rfl, fun _ _ ↦ rfl, le_rfl⟩
  | cons z α₀ ih =>
    rcases hα₀ with ⟨hα₀', hzΛ, hzact, hzx2⟩
    rcases ih hα₀' with ⟨hleg, htop, hod_x, hod_ne, hlen⟩
    dsimp only [liftWeakSeq]
    by_cases hzx : z = x
    · subst hzx
      rw [ite_eq_left rfl]
      have hxact' : (toppleOn Λ ω η₀ (liftWeakSeq z (ω.sleep z) α₀) z).IsActive := by
        rwa [htop]
      have hx2' : 2 ≤ (toppleOn Λ ω η₀ (liftWeakSeq z (ω.sleep z) α₀) z).particleCount := by
        rw [htop]
        exact hzx2 rfl
      rcases replicate_sleep_at_x hleg hzΛ hxact' hx2' hod_x
        (le_rfl : ω.sleep z (wordOdom α₀ z) ≤ ω.sleep z (wordOdom α₀ z)) with
        ⟨hleg_rep, htop_rep, hod_rep⟩
      rw [List.replicate_succ, List.cons_append]
      have hfl_ω : flatInstr (ω.move z) (ω.sleep z)
          (wordOdom (List.replicate (ω.sleep z (wordOdom α₀ z)) z ++
            liftWeakSeq z (ω.sleep z) α₀) z) =
          .move (ω.move z (wordOdom α₀ z)) := by
        rw [hod_rep]
        exact flatInstr_blockStart_add_eq_move (ω.move z) (ω.sleep z) (wordOdom α₀ z)
      have hfl_0 : flatInstr ((zeroSleepAt z ω).move z) ((zeroSleepAt z ω).sleep z)
          (wordOdom α₀ z) = .move (ω.move z (wordOdom α₀ z)) := by
        have hmv : (zeroSleepAt z ω).move z = ω.move z := rfl
        have hsl : (zeroSleepAt z ω).sleep z = (0 : ℕ → ℕ) := by
          simp [zeroSleepAt]
        rw [hmv, hsl]
        have hk0 : wordOdom α₀ z =
            blockStart (0 : ℕ → ℕ) (wordOdom α₀ z) + (0 : ℕ → ℕ) (wordOdom α₀ z) := by
          rw [blockStart_zero_fun]; rfl
        conv_lhs => rw [hk0]
        exact flatInstr_blockStart_add_eq_move (ω.move z) (0 : ℕ → ℕ) (wordOdom α₀ z)
      refine ⟨⟨hleg_rep, hzΛ, ?_, fun _ ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
      · rwa [htop_rep]
      · rwa [htop_rep]
      · simp only [toppleOn_cons]
        rw [hfl_ω, htop_rep, htop, hfl_0]
      · rw [wordOdom_cons_self, hod_rep, wordOdom_cons_self, blockStart_succ]
        omega
      · intro y hy
        rw [wordOdom_cons_of_ne (Ne.symm hy), wordOdom_append, wordOdom_replicate,
          ite_eq_right hy, zero_add, hod_ne y hy, wordOdom_cons_of_ne (Ne.symm hy)]
      · simp only [List.length_cons, List.length_append, List.length_replicate]
        omega
    · rw [ite_eq_right hzx, List.singleton_append]
      have hz_mv : (zeroSleepAt x ω).move z = ω.move z := rfl
      have hz_sl : (zeroSleepAt x ω).sleep z = ω.sleep z := by
        simp [zeroSleepAt, Function.update_of_ne hzx]
      refine ⟨⟨hleg, hzΛ, ?_, fun h ↦ absurd h hzx⟩, ?_, ?_, ?_, ?_⟩
      · rwa [htop]
      · simp only [toppleOn_cons, hod_ne z hzx, htop, hz_mv, hz_sl]
      · rw [wordOdom_cons_of_ne hzx, hod_x, wordOdom_cons_of_ne hzx]
      · intro y hy
        by_cases hyz : y = z
        · subst hyz
          rw [wordOdom_cons_self, wordOdom_cons_self, hod_ne y hy]
        · rw [wordOdom_cons_of_ne (Ne.symm hyz), wordOdom_cons_of_ne (Ne.symm hyz), hod_ne y hy]
      · simp only [List.length_cons]
        omega

private lemma exists_weak_step_of_not_weakStable {V : Type*} [DecidableEq V] {Λ : Finset V}
    {x : V} {ω₀ : ARWStack V} {η₀ : V → ℕ} {α₀ : List V}
    (hleg : IsWeakLegalAt Λ x ω₀ (initConfig η₀) α₀)
    (hnot : ¬ IsWeakStableAt Λ x (toppleOn Λ ω₀ (initConfig η₀) α₀)) :
    ∃ z ∈ Λ, IsWeakLegalAt Λ x ω₀ (initConfig η₀) (z :: α₀) := by
  let η := toppleOn Λ ω₀ (initConfig η₀) α₀
  by_cases h1 : ∀ y ∈ Λ, y ≠ x → ¬ (η y).IsActive
  · have h2 : 2 ≤ (η x).particleCount := by
      by_contra hle
      exact hnot ⟨h1, Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)⟩
    have hxΛ : x ∈ Λ := by
      by_contra hx_not
      have h0 : η x = .zero := toppleOn_apply_of_notMem Λ ω₀ (initConfig η₀) α₀ hx_not
      rw [h0] at h2
      exact absurd h2 (by decide)
    have hne_sl : η x ≠ .sleepy := (weakLegal_state_at_x hleg).left
    have hxact : (η x).IsActive := by
      cases hs : η x with
      | zero =>
        rw [hs] at h2
        exact absurd h2 (by decide)
      | sleepy => exact absurd hs hne_sl
      | active n => exact ARWState.isActive_active_prop n
    exact ⟨x, hxΛ, hleg, hxΛ, hxact, fun _ ↦ h2⟩
  · push Not at h1
    rcases h1 with ⟨y, hyΛ, hy_ne, hy_act⟩
    exact ⟨y, hyΛ, hleg, hyΛ, hy_act, fun h ↦ absurd h hy_ne⟩

private lemma length_le_of_isLegalSeq_of_isStabilizingSeq {V : Type*} [DecidableEq V]
    {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ARWState} {α β : List V}
    (hα : IsLegalSeq Λ ω η₀ α) (hβ : IsStabilizingSeq Λ ω η₀ β) :
    α.length ≤ β.length := by
  rw [length_eq_sum_wordOdom_of_isLegalSeq hα, length_eq_sum_wordOdom_of_isLegalSeq hβ.left]
  exact Finset.sum_le_sum fun z _ ↦
    wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hα hβ z

private lemma exists_weakActive_on_zeroSleepAt {V : Type*} [DecidableEq V] {Λ : Finset V}
    {x : V} {ω : ARWStack V} {η₀ : V → ℕ}
    (hstab : StabilizesOn Λ ω (initConfig η₀))
    (hpos : 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x) :
    ∃ α₀ : List V,
      IsWeakLegalAt Λ x (zeroSleepAt x ω) (initConfig η₀) α₀ ∧
        IsWeakStableAt Λ x (toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀) ∧
        toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀ x = .active 0 := by
  rcases hstab with ⟨β, hβ⟩
  have hext : ∀ rem : ℕ, ∀ α₀ : List V,
      IsWeakLegalAt Λ x (zeroSleepAt x ω) (initConfig η₀) α₀ →
      β.length - α₀.length ≤ rem →
      ∃ α₁ : List V,
        IsWeakLegalAt Λ x (zeroSleepAt x ω) (initConfig η₀) α₁ ∧
          IsWeakStableAt Λ x (toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₁) := by
    intro rem
    induction rem with
    | zero =>
      intro α₀ hleg hrem
      by_cases hws : IsWeakStableAt Λ x (toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀)
      · exact ⟨α₀, hleg, hws⟩
      · rcases exists_weak_step_of_not_weakStable hleg hws with ⟨z, _, hleg'⟩
        rcases liftWeakSeq_spec ω (initConfig η₀) hleg' with ⟨hleg_lift, _, _, _, hlen_lift⟩
        have hbd := length_le_of_isLegalSeq_of_isStabilizingSeq
          (isLegalSeq_of_isWeakLegalAt hleg_lift) hβ
        simp only [List.length_cons] at hlen_lift
        omega
    | succ rem ih =>
      intro α₀ hleg hrem
      by_cases hws : IsWeakStableAt Λ x (toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀)
      · exact ⟨α₀, hleg, hws⟩
      · rcases exists_weak_step_of_not_weakStable hleg hws with ⟨z, _, hleg'⟩
        rcases liftWeakSeq_spec ω (initConfig η₀) hleg' with ⟨hleg_lift, _, _, _, hlen_lift⟩
        have hbd := length_le_of_isLegalSeq_of_isStabilizingSeq
          (isLegalSeq_of_isWeakLegalAt hleg_lift) hβ
        simp only [List.length_cons] at hlen_lift
        exact ih (z :: α₀) hleg' (by simp only [List.length_cons]; omega)
  rcases hext β.length [] trivial le_rfl with ⟨α₀, hleg₀, hws₀⟩
  refine ⟨α₀, hleg₀, hws₀, ?_⟩
  rcases weakLegal_state_at_x hleg₀ with ⟨hne_sl, hpos_act⟩
  rcases hws₀ with ⟨hws_other, hws_cnt⟩
  cases hst : toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀ x with
  | sleepy => exact absurd hst hne_sl
  | active n =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [hst] at hws_cnt
      dsimp [ARWState.particleCount] at hws_cnt
      omega
  | zero =>
    exfalso
    have hod0 : wordOdom α₀ x = 0 := by
      by_contra hne0
      have hact := hpos_act (Nat.pos_of_ne_zero hne0)
      rw [hst] at hact
      exact ARWState.not_isActive_zero hact
    rcases liftWeakSeq_spec ω (initConfig η₀) hleg₀ with ⟨hleg_lift, htop_lift, hod_lift, _, _⟩
    have hstab_lift : IsStabilizingSeq Λ ω (initConfig η₀) (liftWeakSeq x (ω.sleep x) α₀) := by
      refine ⟨isLegalSeq_of_isWeakLegalAt hleg_lift, fun y hyΛ ↦ ?_⟩
      rw [htop_lift]
      by_cases hyx : y = x
      · subst hyx
        rw [hst]
        exact ARWState.not_isActive_zero
      · exact hws_other y hyΛ hyx
    have hflat0 : leastActionFlatOdometer Λ (initConfig η₀) ω x = 0 := by
      rw [leastActionFlatOdometer_eq_of_isStabilizingSeq hstab_lift, hod_lift, hod0,
        blockStart_zero, Nat.cast_zero]
    rw [hflat0] at hpos
    exact absurd hpos (by decide)

private lemma sleepField_eq_one_of_weakActive_and_sleep_pos {V : Type*} [DecidableEq V]
    {Λ : Finset V} {x : V} {ω : ARWStack V} {η₀ : V → ℕ} {α₀ : List V}
    (hleg₀ : IsWeakLegalAt Λ x (zeroSleepAt x ω) (initConfig η₀) α₀)
    (hws₀ : IsWeakStableAt Λ x (toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀))
    (hact₀ : toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀ x = .active 0)
    (hsl_pos : 0 < ω.sleep x (wordOdom α₀ x)) :
    sleepField Λ η₀ ω x = 1 := by
  have hxΛ : x ∈ Λ := by
    by_contra hx_not
    have h0 : toppleOn Λ (zeroSleepAt x ω) (initConfig η₀) α₀ x = .zero :=
      toppleOn_apply_of_notMem Λ (zeroSleepAt x ω) (initConfig η₀) α₀ hx_not
    rw [h0] at hact₀
    exact absurd hact₀ (by decide)
  rcases liftWeakSeq_spec ω (initConfig η₀) hleg₀ with ⟨hleg_lift, htop_lift, hod_lift, _, _⟩
  have hleg_x : IsLegalSeq Λ ω (initConfig η₀) (x :: liftWeakSeq x (ω.sleep x) α₀) := by
    refine ⟨isLegalSeq_of_isWeakLegalAt hleg_lift, hxΛ, ?_⟩
    rw [htop_lift, hact₀]
    exact ARWState.isActive_active_prop 0
  have hfl_sl :
      flatInstr (ω.move x) (ω.sleep x) (wordOdom (liftWeakSeq x (ω.sleep x) α₀) x) = .sleep := by
    have heq : wordOdom (liftWeakSeq x (ω.sleep x) α₀) x =
        blockStart (ω.sleep x) (wordOdom α₀ x) + 0 := by
      rw [hod_lift, add_zero]
    rw [heq]
    exact flatInstr_blockStart_add_eq_sleep (ω.move x) (ω.sleep x) hsl_pos
  have hstab_x : IsStabilizingSeq Λ ω (initConfig η₀) (x :: liftWeakSeq x (ω.sleep x) α₀) := by
    refine ⟨hleg_x, fun y hyΛ ↦ ?_⟩
    simp only [toppleOn_cons, restrictConfig_apply, ite_eq_left hyΛ, hfl_sl, applyInstr_sleep,
      htop_lift]
    by_cases hyx : y = x
    · subst hyx
      simp [sleepTrans_apply, hact₀, ARWState.not_isActive_sleepy]
    · rw [sleepTrans_apply_of_ne hyx]
      exact hws₀.left y hyΛ hyx
  rw [sleepField_eq_of_isStabilizingSeq hstab_x]
  simp [toppleOn_cons, restrictConfig_apply, hxΛ, hfl_sl, htop_lift, sleepTrans_apply, hact₀]

private lemma measurable_zeroSleepAt {V : Type*} [DecidableEq V] [MeasurableSpace V] (x : V) :
    Measurable (zeroSleepAt x : ARWStack V → ARWStack V) := by
  have hm_upd : Measurable (fun g : V → ℕ → ℕ ↦ Function.update g x 0) := by
    refine measurable_pi_iff.mpr fun z ↦ ?_
    by_cases hz : z = x
    · subst hz
      simp
    · simpa [Function.update_of_ne hz] using measurable_pi_apply z
  exact (arwStackMeasurableEquiv V).symm.measurable.comp
    (measurable_move.prodMk (hm_upd.comp measurable_sleep))

private lemma indepFun_zeroSleepAt_sleep_site {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {adj : V → Finset V} (hadj : ∀ y, (adj y).Nonempty)
    (lam : ℝ) (x : V) :
    IndepFun (zeroSleepAt x) (fun ω : ARWStack V ↦ ω.sleep x) (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  let μ₁ := moveStackMeasure adj
  let μ₂ := sleepStackMeasure V lam
  have h_sites : iIndepFun (fun z (g : V → ℕ → ℕ) ↦ g z) μ₂ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : V ↦ siteSleepStackMeasure lam)
  let S : Set V := {x}ᶜ
  let T : Set V := {x}
  have h_disj : Disjoint S T := disjoint_compl_left
  have h_blk : IndepFun (fun (g : V → ℕ → ℕ) (y : S) ↦ g y.val)
      (fun (g : V → ℕ → ℕ) (y : T) ↦ g y.val) μ₂ := by
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint h_sites
      (fun z ↦ measurable_pi_apply z) h_disj
    rwa [TauCeti.Probability.blockSigma_eq_comap_restrict,
      TauCeti.Probability.blockSigma_eq_comap_restrict] at hind
  let φ : (S → ℕ → ℕ) → (V → ℕ → ℕ) :=
    fun h z ↦ if hz : z = x then 0 else h ⟨z, hz⟩
  have hφ : Measurable φ := by
    refine measurable_pi_iff.mpr fun z ↦ ?_
    by_cases hz : z = x
    · simp [φ, hz, measurable_const]
    · simpa [φ, hz] using measurable_pi_apply (⟨z, hz⟩ : S)
  let xT : T := ⟨x, Set.mem_singleton x⟩
  let ψ : (T → ℕ → ℕ) → (ℕ → ℕ) := fun k ↦ k xT
  have hψ : Measurable ψ := measurable_pi_apply xT
  have h_upd : IndepFun (fun g : V → ℕ → ℕ ↦ Function.update g x 0)
      (fun g : V → ℕ → ℕ ↦ g x) μ₂ := by
    have hc := h_blk.comp hφ hψ
    have heq₁ : (φ ∘ fun (g : V → ℕ → ℕ) (y : S) ↦ g y.val) =
        fun g : V → ℕ → ℕ ↦ Function.update g x 0 := by
      funext g z
      by_cases hz : z = x
      · subst hz; simp [φ]
      · simp [φ, hz]
    have heq₂ : (ψ ∘ fun (g : V → ℕ → ℕ) (y : T) ↦ g y.val) = fun g : V → ℕ → ℕ ↦ g x := rfl
    rwa [heq₁, heq₂] at hc
  have hmU : Measurable (fun g : V → ℕ → ℕ ↦ Function.update g x 0) := by
    refine measurable_pi_iff.mpr fun z ↦ ?_
    by_cases hz : z = x
    · subst hz; simp
    · simpa [Function.update_of_ne hz] using measurable_pi_apply z
  let X : (V → ℕ → V) × (V → ℕ → ℕ) → ARWStack V :=
    fun p ↦ (arwStackEquiv V).symm (p.fst, Function.update p.snd x 0)
  let Y : (V → ℕ → V) × (V → ℕ → ℕ) → (ℕ → ℕ) := fun p ↦ p.snd x
  have hmX : Measurable X :=
    (arwStackMeasurableEquiv V).symm.measurable.comp
      (measurable_fst.prodMk (hmU.comp measurable_snd))
  have hmY : Measurable Y := (measurable_pi_apply x).comp measurable_snd
  have hXY_prod : IndepFun X Y (μ₁.prod μ₂) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hs₁ : MeasurableSet (X ⁻¹' A) := hmX hA
    have hs₂ : MeasurableSet (Y ⁻¹' B) := hmY hB
    have hY_eq : (μ₁.prod μ₂) (Y ⁻¹' B) = μ₂ ((fun g : V → ℕ → ℕ ↦ g x) ⁻¹' B) := by
      have hrect : Y ⁻¹' B = Set.univ ×ˢ ((fun g : V → ℕ → ℕ ↦ g x) ⁻¹' B) := by
        ext p; simp [Y]
      rw [hrect, Measure.prod_prod, measure_univ, one_mul]
    rw [Measure.prod_apply (hs₁.inter hs₂), hY_eq]
    have hsec : ∀ m : V → ℕ → V,
        μ₂ (Prod.mk m ⁻¹' (X ⁻¹' A ∩ Y ⁻¹' B)) =
          μ₂ (Prod.mk m ⁻¹' (X ⁻¹' A)) * μ₂ ((fun g : V → ℕ → ℕ ↦ g x) ⁻¹' B) := by
      intro m
      have hAm_meas : MeasurableSet {s : V → ℕ → ℕ | (arwStackEquiv V).symm (m, s) ∈ A} :=
        measurable_prodMk_left ((arwStackMeasurableEquiv V).symm.measurable hA)
      exact h_upd.measure_inter_preimage_eq_mul _ B hAm_meas hB
    simp_rw [hsec]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs₁),
      ← Measure.prod_apply hs₁]
  have hmp := measurePreserving_arwStackEquiv adj lam
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hpre₁ : zeroSleepAt x ⁻¹' A = arwStackEquiv V ⁻¹' (X ⁻¹' A) := rfl
  have hpre₂ : (fun ω : ARWStack V ↦ ω.sleep x) ⁻¹' B = arwStackEquiv V ⁻¹' (Y ⁻¹' B) := rfl
  rw [hpre₁, hpre₂, ← Set.preimage_inter,
    hmp.measure_preimage ((hmX hA).inter (hmY hB)).nullMeasurableSet,
    hmp.measure_preimage (hmX hA).nullMeasurableSet,
    hmp.measure_preimage (hmY hB).nullMeasurableSet]
  exact hXY_prod.measure_inter_preimage_eq_mul A B hA hB

private lemma measurableSet_weakActiveWord {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) (x : V) (η₀ : V → ℕ) (α₀ : List V) :
    MeasurableSet {ω₀ : ARWStack V |
      IsWeakLegalAt Λ x ω₀ (initConfig η₀) α₀ ∧
        IsWeakStableAt Λ x (toppleOn Λ ω₀ (initConfig η₀) α₀) ∧
        toppleOn Λ ω₀ (initConfig η₀) α₀ x = .active 0} := by
  have hleg_meas : ∀ β : List V,
      MeasurableSet {ω₀ : ARWStack V | IsWeakLegalAt Λ x ω₀ (initConfig η₀) β} := by
    intro β
    induction β with
    | nil => exact MeasurableSet.univ
    | cons z β ih =>
      have h1 : MeasurableSet {ω₀ : ARWStack V | z ∈ Λ} := MeasurableSet.const (z ∈ Λ)
      have h2 : MeasurableSet {ω₀ : ARWStack V |
          (toppleOn Λ ω₀ (initConfig η₀) β z).IsActive} :=
        (MeasurableSet.of_discrete : MeasurableSet {s : ARWState | s.IsActive}).preimage
          (measurable_toppleOn_apply Λ (initConfig η₀) β z)
      have h3 : MeasurableSet {ω₀ : ARWStack V |
          z = x → 2 ≤ (toppleOn Λ ω₀ (initConfig η₀) β x).particleCount} := by
        by_cases hzx : z = x
        · subst hzx
          simpa using (measurable_toppleOn_apply Λ (initConfig η₀) β z
            (MeasurableSet.of_discrete : MeasurableSet {s : ARWState | 2 ≤ s.particleCount}))
        · simp [hzx]
      exact ih.inter (h1.inter (h2.inter h3))
  have hws_meas : MeasurableSet {ω₀ : ARWStack V |
      IsWeakStableAt Λ x (toppleOn Λ ω₀ (initConfig η₀) α₀)} := by
    have h_other : MeasurableSet {ω₀ : ARWStack V |
        ∀ y ∈ Λ, y ≠ x → ¬ (toppleOn Λ ω₀ (initConfig η₀) α₀ y).IsActive} := by
      have heq : {ω₀ : ARWStack V |
          ∀ y ∈ Λ, y ≠ x → ¬ (toppleOn Λ ω₀ (initConfig η₀) α₀ y).IsActive} =
          ⋂ y ∈ Λ.filter (· ≠ x),
            {ω₀ : ARWStack V | ¬ (toppleOn Λ ω₀ (initConfig η₀) α₀ y).IsActive} := by
        ext ω₀
        simp [Finset.mem_filter]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun y _ ↦
        (MeasurableSet.of_discrete : MeasurableSet {s : ARWState | ¬ s.IsActive}).preimage
          (measurable_toppleOn_apply Λ (initConfig η₀) α₀ y)
    have h_cnt : MeasurableSet {ω₀ : ARWStack V |
        (toppleOn Λ ω₀ (initConfig η₀) α₀ x).particleCount ≤ 1} :=
      (MeasurableSet.of_discrete : MeasurableSet {s : ARWState | s.particleCount ≤ 1}).preimage
        (measurable_toppleOn_apply Λ (initConfig η₀) α₀ x)
    exact h_other.inter h_cnt
  have hact_meas : MeasurableSet {ω₀ : ARWStack V |
      toppleOn Λ ω₀ (initConfig η₀) α₀ x = .active 0} :=
    (measurableSet_singleton (ARWState.active 0)).preimage
      (measurable_toppleOn_apply Λ (initConfig η₀) α₀ x)
  exact (hleg_meas α₀).inter (hws_meas.inter hact_meas)

private lemma exists_countable_weakActiveEvents {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) (η₀ : V → ℕ) (x : V) :
    ∃ (D₀ : ℕ → Set (ARWStack V)) (kAt : ℕ → ℕ),
      (∀ n, MeasurableSet (D₀ n)) ∧
      Pairwise (Function.onFun Disjoint D₀) ∧
      (∀ n ω, zeroSleepAt x ω ∈ D₀ n → 0 < ω.sleep x (kAt n) → sleepField Λ η₀ ω x = 1) ∧
      ({ω | StabilizesOn Λ ω (initConfig η₀) ∧
          1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} ⊆
        ⋃ n, zeroSleepAt x ⁻¹' D₀ n) := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (List ↥Λ)
  classical
  let wordAt (n : ℕ) : List V :=
    if h : ∃ γ : List ↥Λ, enc γ = n then h.choose.map Subtype.val else []
  let G (n : ℕ) : Set (ARWStack V) :=
    if ∃ γ : List ↥Λ, enc γ = n then
      {ω₀ | IsWeakLegalAt Λ x ω₀ (initConfig η₀) (wordAt n) ∧
        IsWeakStableAt Λ x (toppleOn Λ ω₀ (initConfig η₀) (wordAt n)) ∧
        toppleOn Λ ω₀ (initConfig η₀) (wordAt n) x = .active 0}
    else ∅
  have hG_meas (n : ℕ) : MeasurableSet (G n) := by
    dsimp only [G]
    split_ifs
    · exact measurableSet_weakActiveWord Λ x η₀ (wordAt n)
    · exact MeasurableSet.empty
  let D₀ : ℕ → Set (ARWStack V) := disjointed G
  refine ⟨D₀, fun n ↦ wordOdom (wordAt n) x,
    fun n ↦ (MeasurableSet.disjointed hG_meas) n, disjoint_disjointed G, ?_, ?_⟩
  · intro n ω hDn hsl
    have hGn : zeroSleepAt x ω ∈ G n := disjointed_subset G n hDn
    dsimp only [G] at hGn
    split_ifs at hGn
    · rcases hGn with ⟨hleg, hws, hact⟩
      exact sleepField_eq_one_of_weakActive_and_sleep_pos hleg hws hact hsl
    · exact False.elim hGn
  · rintro ω ⟨hstab, hpos⟩
    rw [← Set.preimage_iUnion, iUnion_disjointed, Set.mem_preimage, Set.mem_iUnion]
    rcases exists_weakActive_on_zeroSleepAt hstab hpos with ⟨α₀, hleg₀, hws₀, hact₀⟩
    rcases exists_list_subtype_map
      (fun z hz ↦ mem_of_isLegalSeq (isLegalSeq_of_isWeakLegalAt hleg₀) hz) with ⟨γ, hγ⟩
    refine ⟨enc γ, ?_⟩
    have hex : ∃ γ' : List ↥Λ, enc γ' = enc γ := ⟨γ, rfl⟩
    have hchoose : hex.choose = γ := henc hex.choose_spec
    have hw : wordAt (enc γ) = α₀ := by
      dsimp only [wordAt]
      rw [dite_eq_left hex, hchoose, hγ]
    dsimp only [G]
    rw [ite_eq_left hex, hw]
    exact ⟨hleg₀, hws₀, hact₀⟩

private lemma integral_sleepField_eq_measureReal (d N : ℕ) (lam : ℝ)
    (η₀ : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) :
    (∫ ω, (sleepField (latticeBox d N) η₀ ω x : ℝ)
      ∂arwStackMeasure (latticeNeighbors d) lam) =
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | sleepField (latticeBox d N) η₀ ω x = 1} := by
  have hsf_meas : MeasurableSet {ω | sleepField (latticeBox d N) η₀ ω x = 1} :=
    measurable_sleepField (latticeBox d N) η₀ x (measurableSet_singleton 1)
  have hfun : (fun ω ↦ (sleepField (latticeBox d N) η₀ ω x : ℝ)) =
      ({ω | sleepField (latticeBox d N) η₀ ω x = 1} :
        Set (ARWStack (Fin d → ℤ))).indicator (1 : ARWStack (Fin d → ℤ) → ℝ) := by
    ext ω
    have hle1 := sleepField_le_one (latticeBox d N) η₀ ω x
    by_cases h1 : sleepField (latticeBox d N) η₀ ω x = 1
    · simp [h1]
    · have h0 : sleepField (latticeBox d N) η₀ ω x = 0 := by omega
      simp [h0]
  rw [hfun, integral_indicator_one hsf_meas]

private lemma sleepField_prob_ge_of_stabilizesOn (d N : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 ≤ lam)
    (η₀ : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) :
    (lam / (1 + lam)) *
        (arwStackMeasure (latticeNeighbors d) lam).real
          {ω | 1 ≤ leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω x} ≤
      ∫ ω, (sleepField (latticeBox d N) η₀ ω x : ℝ)
        ∂arwStackMeasure (latticeNeighbors d) lam := by
  let Λ := latticeBox d N
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have hadj := latticeNeighbors_nonempty d
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  obtain ⟨D₀, kAt, hD₀_meas, hD₀_disj, hD₀_sleep, h_odom_sub⟩ :=
    exists_countable_weakActiveEvents Λ η₀ x
  let E (n : ℕ) : Set (ARWStack (Fin d → ℤ)) := zeroSleepAt x ⁻¹' D₀ n
  let S (n : ℕ) : Set (ARWStack (Fin d → ℤ)) :=
    (fun ω : ARWStack (Fin d → ℤ) ↦ ω.sleep x) ⁻¹' {s : ℕ → ℕ | 0 < s (kAt n)}
  have hzm : Measurable (zeroSleepAt x : ARWStack (Fin d → ℤ) → ARWStack (Fin d → ℤ)) :=
    measurable_zeroSleepAt x
  have hE_meas (n : ℕ) : MeasurableSet (E n) := hzm (hD₀_meas n)
  have hS_set_meas (n : ℕ) : MeasurableSet {s : ℕ → ℕ | 0 < s (kAt n)} :=
    (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | 0 < m}).preimage
      (measurable_pi_apply (kAt n))
  have hS_meas (n : ℕ) : MeasurableSet (S n) :=
    ((measurable_pi_apply x).comp measurable_sleep) (hS_set_meas n)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun i j hij ↦
    (hD₀_disj hij).preimage (zeroSleepAt x)
  have hES_disj : Pairwise (Function.onFun Disjoint fun n ↦ E n ∩ S n) := fun i j hij ↦
    (hE_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hES_sub : (⋃ n, E n ∩ S n) ⊆ {ω | sleepField Λ η₀ ω x = 1} := by
    rintro ω ⟨_, ⟨n, rfl⟩, hEn, hSn⟩
    exact hD₀_sleep n ω hEn hSn
  have hind := indepFun_zeroSleepAt_sleep_site hadj lam x
  have hp_enn (n : ℕ) : μ (S n) = ENNReal.ofReal (lam / (1 + lam)) := by
    have hS_eq : S n = {ω | sleepInd ω.sleep x (kAt n) = 1} := by
      ext ω
      simp [S, sleepInd_eq_one_iff]
    rw [hS_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
      measureReal_sleepInd_eq_one hadj hlam x (kAt n)]
  have hES_meas_eq (n : ℕ) :
      μ (E n ∩ S n) = ENNReal.ofReal (lam / (1 + lam)) * μ (E n) := by
    rw [hind.measure_inter_preimage_eq_mul (D₀ n) {s : ℕ → ℕ | 0 < s (kAt n)}
      (hD₀_meas n) (hS_set_meas n), hp_enn n, mul_comm]
  have h_odom_le_E :
      μ {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} ≤ μ (⋃ n, E n) := by
    have hstab_ae : ∀ᵐ ω ∂μ, StabilizesOn Λ ω (initConfig η₀) :=
      ae_stabilizesOn_latticeBox d N lam η₀
    have hae_eq : μ {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} =
        μ {ω | StabilizesOn Λ ω (initConfig η₀) ∧
          1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} :=
      measure_congr (hstab_ae.mono fun _ hst ↦ ⟨fun hp ↦ ⟨hst, hp⟩, And.right⟩)
    rw [hae_eq]
    exact measure_mono h_odom_sub
  have h_sf_ge :
      ENNReal.ofReal (lam / (1 + lam)) *
          μ {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} ≤
        μ {ω | sleepField Λ η₀ ω x = 1} := by
    calc ENNReal.ofReal (lam / (1 + lam)) *
            μ {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x}
        ≤ ENNReal.ofReal (lam / (1 + lam)) * μ (⋃ n, E n) := by
          gcongr
      _ = ENNReal.ofReal (lam / (1 + lam)) * ∑' n, μ (E n) := by
          rw [measure_iUnion hE_disj hE_meas]
      _ = ∑' n, ENNReal.ofReal (lam / (1 + lam)) * μ (E n) := ENNReal.tsum_mul_left.symm
      _ = ∑' n, μ (E n ∩ S n) := tsum_congr fun n ↦ (hES_meas_eq n).symm
      _ = μ (⋃ n, E n ∩ S n) := (measure_iUnion hES_disj fun n ↦ (hE_meas n).inter (hS_meas n)).symm
      _ ≤ μ {ω | sleepField Λ η₀ ω x = 1} := measure_mono hES_sub
  have hprob_nn : 0 ≤ lam / (1 + lam) := div_nonneg hlam (by linarith)
  have h_real_le :
      (lam / (1 + lam)) * μ.real {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} ≤
        μ.real {ω | sleepField Λ η₀ ω x = 1} := by
    have hfin : ENNReal.ofReal (lam / (1 + lam)) *
        μ {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
    have htr := (ENNReal.toReal_le_toReal hfin (measure_ne_top μ _)).mpr h_sf_ge
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hprob_nn, ← measureReal_def,
      ← measureReal_def] at htr
  rw [integral_sleepField_eq_measureReal]
  exact h_real_le

private lemma totalSleepingCount_le_sum_init {V : Type*} [DecidableEq V]
    (Λ : Finset V) (η₀ : V → ℕ) (ω : ARWStack V)
    {adj : V → Finset V} (hadj : ∀ y ∈ Λ, ∀ k, ω.move y k ∈ adj y) :
    totalSleepingCount Λ η₀ ω ≤ ∑ z ∈ Λ, η₀ z := by
  by_cases hstab : StabilizesOn Λ ω (initConfig η₀)
  · have hcons := global_particle_conservation hstab hadj
    omega
  · rw [totalSleepingCount_of_not_stabilizesOn hstab]
    exact Nat.zero_le _

private lemma tendsto_inner_box_ratio (d K : ℕ) :
    Tendsto (fun N : ℕ ↦
        (((latticeBox d (N - K)).card : ℝ) / ((latticeBox d N).card : ℝ)))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ ↦
      ((2 * ((N - K : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ d) atTop (𝓝 ((1 : ℝ) ^ d)) := by
    refine Tendsto.pow ?_ d
    have hlin : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (2 * (K : ℝ)) / (2 * (N : ℝ) + 1))
        atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    rw [sub_zero] at hlin
    refine hlin.congr' ((eventually_ge_atTop K).mono fun N hN ↦ ?_)
    dsimp only
    have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    rw [Nat.cast_sub hN]
    field_simp [hpos.ne']
    ring
  rw [one_pow] at hlim
  refine hlim.congr' ((eventually_ge_atTop K).mono fun N _ ↦ ?_)
  dsimp only
  rw [card_latticeBox, card_latticeBox]
  push_cast
  rw [div_pow]

private lemma integrable_sleepField_prod (d : ℕ) [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} [IsProbabilityMeasure ν]
    (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (sleepField Λ q.fst q.snd x : ℝ))
      (ν.prod (arwStackMeasure (latticeNeighbors d) lam)) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  exact (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_sleepField_prod Λ x)).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast sleepField_le_one Λ q.fst q.snd x)

private lemma probReal_origin_le_probReal_mem_innerBox (d : ℕ) [NeZero d] {K N : ℕ} (hKN : K ≤ N)
    (lam : ℝ) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ)
    {x : Fin d → ℤ} (hx : x ∈ latticeBox d (N - K)) :
    let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
    let E0 := {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) |
      leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0}
    let A := {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) |
      1 ≤ leastActionFlatOdometer (latticeBox d N) (initConfig q.fst) q.snd x}
    1 - P.real E0 ≤ P.real A := by
  have _ := hν.left.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let Λ := latticeBox d N
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  let E0 : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0}
  have hE0_meas : MeasurableSet E0 :=
    measurable_leastActionFlatOdometer_prod (latticeBox d K) 0 (measurableSet_singleton 0)
  let A : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | 1 ≤ leastActionFlatOdometer Λ (initConfig q.fst) q.snd x}
  have hA_meas : MeasurableSet A :=
    measurable_leastActionFlatOdometer_prod Λ x
      (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (1 : ℕ∞)))
  have hAc_sub : Aᶜ ⊆ arwProdShift x ⁻¹' E0 := by
    intro ⟨η, ω⟩ hnot
    have hnot' : ¬ 1 ≤ leastActionFlatOdometer Λ (initConfig η) ω x := hnot
    have h0 : leastActionFlatOdometer Λ (initConfig η) ω x = 0 := by
      cases hv : leastActionFlatOdometer Λ (initConfig η) ω x with
      | top => exact False.elim (hnot' (by rw [hv]; exact le_top))
      | coe m =>
        cases m with
        | zero => rfl
        | succ m' =>
          exact False.elim
            (hnot' (by rw [hv]; exact ENat.natCast_le_natCast.mpr (Nat.succ_pos m')))
    have hbox_sub : (latticeBox d K).image (· + x) ⊆ Λ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      rw [mem_latticeBox_iff, siteInfNorm_le_iff] at hu hx ⊢
      intro i
      have h1 := hu i
      have h2 := hx i
      have h3 := Int.natAbs_add_le (u i) (x i)
      dsimp only [Pi.add_apply]
      omega
    have himg0 : leastActionFlatOdometer ((latticeBox d K).image (· + x))
        (initConfig η) ω x = 0 :=
      le_antisymm
        ((leastActionFlatOdometer_mono hbox_sub (restrictConfig_mono hbox_sub le_rfl)
          ω x).trans_eq h0)
        zero_le
    simpa only [E0, Set.mem_preimage, Set.mem_ofPred_eq, arwProdShift_apply,
      leastActionFlatOdometer_shift, zero_add] using himg0
  have hmp := measurePreserving_arwProdShift hν.left.isLatticeShiftInvariant lam x
  have hAc_le : P.real Aᶜ ≤ P.real E0 := by
    calc P.real Aᶜ ≤ P.real (arwProdShift x ⁻¹' E0) := measureReal_mono hAc_sub
      _ = P.real E0 := by
          rw [measureReal_def, hmp.measure_preimage hE0_meas.nullMeasurableSet, measureReal_def]
  have hcompl : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hA_meas
  linarith

private lemma sleepField_integral_ge_of_mem_innerBox (d : ℕ) [NeZero d] {K N : ℕ} (hKN : K ≤ N)
    {lam : ℝ} (hlam : 0 ≤ lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ)
    {x : Fin d → ℤ} (hx : x ∈ latticeBox d (N - K)) :
    let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
    let E0 := {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) |
      leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0}
    (lam / (1 + lam)) * (1 - P.real E0) ≤
      ∫ q, (sleepField (latticeBox d N) q.fst q.snd x : ℝ) ∂P := by
  have _ := hν.left.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let Λ := latticeBox d N
  let μ := arwStackMeasure (latticeNeighbors d) lam
  let P := ν.prod μ
  let E0 : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0}
  let A : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | 1 ≤ leastActionFlatOdometer Λ (initConfig q.fst) q.snd x}
  have hA_meas : MeasurableSet A :=
    measurable_leastActionFlatOdometer_prod Λ x
      (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (1 : ℕ∞)))
  have hA_ge := probReal_origin_le_probReal_mem_innerBox d hKN lam hν hx
  have hA_int : Integrable (A.indicator (1 : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hsec_eq (η₀ : (Fin d → ℤ) → ℕ) :
      (∫ ω, A.indicator (1 : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → ℝ) (η₀, ω) ∂μ) =
        μ.real {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} := by
    have hsec_meas : MeasurableSet
        {ω : ARWStack (Fin d → ℤ) | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} :=
      measurable_leastActionFlatOdometer Λ (initConfig η₀) x
        (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (1 : ℕ∞)))
    have hfun :
        (fun ω ↦ A.indicator (1 : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → ℝ) (η₀, ω)) =
          ({ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} :
            Set (ARWStack (Fin d → ℤ))).indicator (1 : ARWStack (Fin d → ℤ) → ℝ) := rfl
    rw [hfun, integral_indicator_one hsec_meas]
  have hA_fub : P.real A =
      ∫ η₀, μ.real {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} ∂ν := by
    rw [← integral_indicator_one hA_meas,
      integral_prod (A.indicator (1 : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → ℝ)) hA_int]
    exact integral_congr_ae (Eventually.of_forall hsec_eq)
  have hprob_nn : 0 ≤ lam / (1 + lam) := div_nonneg hlam (by linarith)
  have hsf_int := integrable_sleepField_prod d lam Λ x (ν := ν)
  calc (lam / (1 + lam)) * (1 - P.real E0)
      ≤ (lam / (1 + lam)) * P.real A := mul_le_mul_of_nonneg_left hA_ge hprob_nn
    _ = ∫ η₀, (lam / (1 + lam)) *
          μ.real {ω | 1 ≤ leastActionFlatOdometer Λ (initConfig η₀) ω x} ∂ν := by
        rw [hA_fub, integral_const_mul]
    _ ≤ ∫ η₀, (∫ ω, (sleepField Λ η₀ ω x : ℝ) ∂μ) ∂ν := by
        refine integral_mono ?_ hsf_int.integral_prod_left
          (fun η₀ ↦ sleepField_prob_ge_of_stabilizesOn d N hlam η₀ x)
        exact (hA_int.integral_prod_left.congr
          (Eventually.of_forall hsec_eq)).const_mul (lam / (1 + lam))
    _ = ∫ q, (sleepField Λ q.fst q.snd x : ℝ) ∂P := (integral_prod _ hsf_int).symm

private lemma div_one_add_mul_sub_le_density (d K : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 ≤ lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) :
    let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
    let E0 := {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) |
      leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0}
    (lam / (1 + lam)) * (1 - P.real E0) ≤ ζ := by
  rcases hν with ⟨herg, h0_int, hmean⟩
  have hν' : IsErgodicInitialLawOfDensity d ν ζ := ⟨herg, h0_int, hmean⟩
  have _ := herg.isProbabilityMeasure
  have hadj := latticeNeighbors_nonempty d
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  let μ := arwStackMeasure (latticeNeighbors d) lam
  let P := ν.prod μ
  let E0 : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0}
  have hN_bound : ∀ᶠ N : ℕ in atTop,
      (((latticeBox d (N - K)).card : ℝ) / ((latticeBox d N).card : ℝ)) *
          ((lam / (1 + lam)) * (1 - P.real E0)) ≤ ζ := by
    refine (eventually_ge_atTop K).mono fun N hKN ↦ ?_
    let Λ := latticeBox d N
    have hsf_int (x : Fin d → ℤ) := integrable_sleepField_prod d lam Λ x (ν := ν)
    have hS_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
        (totalSleepingCount Λ q.fst q.snd : ℝ)) P :=
      (integrable_const (Λ.card : ℝ)).mono'
        ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
          (measurable_totalSleepingCount_prod Λ)).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast totalSleepingCount_le_card Λ q.fst q.snd)
    have hinit_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
        ∑ z ∈ Λ, (q.fst z : ℝ)) P := by
      refine integrable_finsetSum Λ fun z _ ↦ ?_
      have hz_int : Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η z : ℝ)) ν := by
        have hmp_z := herg.isLatticeShiftInvariant z
        have heq : (fun η : (Fin d → ℤ) → ℕ ↦ (η z : ℝ)) =
            (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ∘ latticeShift z := by
          funext η; simp
        rw [heq]
        exact hmp_z.integrable_comp_of_integrable h0_int
      exact hz_int.comp_fst μ
    have hqmp : QuasiMeasurePreserving Prod.snd P μ := Measure.quasiMeasurePreserving_snd
    have h_adj_ae : ∀ᵐ q ∂P, ∀ y ∈ Λ, ∀ k : ℕ, q.snd.move y k ∈ latticeNeighbors d y :=
      hqmp.ae (ae_forall_move_mem_adj_finset hadj lam Λ)
    have hS_le_init : ∫ q, (totalSleepingCount Λ q.fst q.snd : ℝ) ∂P ≤ ζ * (Λ.card : ℝ) := by
      calc ∫ q, (totalSleepingCount Λ q.fst q.snd : ℝ) ∂P
          ≤ ∫ q, (∑ z ∈ Λ, (q.fst z : ℝ)) ∂P := by
            refine integral_mono_ae hS_int hinit_int (h_adj_ae.mono fun q hq_adj ↦ ?_)
            exact (Nat.cast_le.mpr (totalSleepingCount_le_sum_init Λ q.fst q.snd hq_adj)).trans_eq
              (Nat.cast_sum Λ q.fst)
        _ = ∫ η₀, (∫ _ω, (∑ z ∈ Λ, (η₀ z : ℝ)) ∂μ) ∂ν := integral_prod _ hinit_int
        _ = ∫ η₀, (∑ z ∈ Λ, (η₀ z : ℝ)) ∂ν := by simp [integral_const, probReal_univ]
        _ = ζ * (Λ.card : ℝ) := hν'.integral_sum_finset Λ
    have hsub : latticeBox d (N - K) ⊆ Λ := latticeBox_mono (Nat.sub_le N K)
    have hsum_ge :
        ((latticeBox d (N - K)).card : ℝ) * ((lam / (1 + lam)) * (1 - P.real E0)) ≤
          ζ * (Λ.card : ℝ) := by
      calc ((latticeBox d (N - K)).card : ℝ) * ((lam / (1 + lam)) * (1 - P.real E0))
          = ∑ _x ∈ latticeBox d (N - K), (lam / (1 + lam)) * (1 - P.real E0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ latticeBox d (N - K), ∫ q, (sleepField Λ q.fst q.snd x : ℝ) ∂P :=
            Finset.sum_le_sum fun x hx ↦
              sleepField_integral_ge_of_mem_innerBox d hKN hlam hν' hx
        _ = ∫ q, (∑ x ∈ latticeBox d (N - K), (sleepField Λ q.fst q.snd x : ℝ)) ∂P :=
            (integral_finsetSum _ fun x _ ↦ hsf_int x).symm
        _ ≤ ∫ q, (totalSleepingCount Λ q.fst q.snd : ℝ) ∂P := by
            refine integral_mono (integrable_finsetSum _ fun x _ ↦ hsf_int x) hS_int fun q ↦ ?_
            rw [totalSleepingCount_def, Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ ζ * (Λ.card : ℝ) := hS_le_init
    have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) :=
      Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hcard_pos]
    exact hsum_ge
  have hN_lim : Tendsto (fun N : ℕ ↦
      (((latticeBox d (N - K)).card : ℝ) / ((latticeBox d N).card : ℝ)) *
        ((lam / (1 + lam)) * (1 - P.real E0)))
      atTop (𝓝 (1 * ((lam / (1 + lam)) * (1 - P.real E0)))) :=
    (tendsto_inner_box_ratio d K).mul tendsto_const_nhds
  rw [one_mul] at hN_lim
  exact le_of_tendsto hN_lim hN_bound

private lemma div_one_add_le_density_of_staysActive (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 ≤ lam)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hact : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.fst q.snd) :
    lam / (1 + lam) ≤ ζ := by
  have _ := hν.left.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  let E0 (K : ℕ) : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0}
  have hE0_meas (K : ℕ) : MeasurableSet (E0 K) :=
    measurable_leastActionFlatOdometer_prod (latticeBox d K) 0 (measurableSet_singleton 0)
  have hE0_anti : Antitone E0 := fun _ _ hK q hq ↦
    le_antisymm
      ((leastActionFlatOdometer_mono (latticeBox_mono hK)
        (restrictConfig_mono (latticeBox_mono hK) le_rfl) q.snd 0).trans_eq hq)
      zero_le
  have hE0_inter : P (⋂ K, E0 K) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hact] with q hq hmem
    have htop : infiniteFlatOdometer d q.fst q.snd 0 = ⊤ :=
      (staysActive_iff_infiniteFlatOdometer q.fst q.snd).mp hq 0
    rw [infiniteFlatOdometer_def] at htop
    have hall : ∀ K, leastActionFlatOdometer (latticeBox d K) (initConfig q.fst) q.snd 0 = 0 :=
      Set.mem_iInter.mp hmem
    simp [hall] at htop
  have hE0_lim : Tendsto (fun K : ℕ ↦ P.real (E0 K)) atTop (𝓝 0) := by
    have ht_enn : Tendsto (fun K ↦ P (E0 K)) atTop (𝓝 0) := by
      rw [← hE0_inter]
      exact tendsto_measure_iInter_atTop (fun K ↦ (hE0_meas K).nullMeasurableSet)
        hE0_anti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← measureReal_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht_enn
  have hK_lim : Tendsto (fun K : ℕ ↦ (lam / (1 + lam)) * (1 - P.real (E0 K)))
      atTop (𝓝 ((lam / (1 + lam)) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hE0_lim)
  rw [sub_zero, mul_one] at hK_lim
  exact le_of_tendsto hK_lim
    (Eventually.of_forall fun K ↦ div_one_add_mul_sub_le_density d K hlam hν)

/-- **Stauffer–Taggi–Rolla universal weak-stabilization lower bound on the ARW critical density**
(proved unconditionally under standard Lean axioms; A. Stauffer and L. Taggi (2018), *The Annals
of Probability* 46(4), 2190–2220, DOI: `10.1214/17-AOP1224`, Theorem 1.3; L. T. Rolla (2020),
*Probability Surveys* 17, 478–544, DOI: `10.1214/19-PS339`, Theorem 7.1): in every dimension
`d ≥ 1` and for every `-1 ≤ lam`, `lam / (1 + lam) ≤ arwCriticalDensity d lam` (which is the
sharp real threshold of validity, since for `lam < -1` one has `lam / (1 + lam) > 1` while
`arwCriticalDensity d lam ≤ 1`; for `-1 ≤ lam ≤ 0`, `lam / (1 + lam) ≤ 0 ≤ arwCriticalDensity d lam`
under Lean's totalized division). -/
theorem div_one_add_le_arwCriticalDensity (d : ℕ) [NeZero d] {lam : ℝ} (hlam : -1 ≤ lam) :
    lam / (1 + lam) ≤ arwCriticalDensity d lam := by
  by_cases h0 : 0 ≤ lam
  · rw [arwCriticalDensity_def]
    have hne : {ρ : ℝ | 0 ≤ ρ ∧ ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ),
        IsErgodicInitialLawOfDensity d ν ζ → ρ < ζ →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
            StaysActive d q.fst q.snd}.Nonempty :=
      ⟨1, zero_le_one, fun _ _ hν hζ ↦ staysActive_ae_of_gt_one_all_dim d lam hν hζ⟩
    have _ : BddBelow {ρ : ℝ | 0 ≤ ρ ∧ ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ),
        IsErgodicInitialLawOfDensity d ν ζ → ρ < ζ →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
            StaysActive d q.fst q.snd} := ⟨0, fun _ h ↦ h.left⟩
    refine le_csInf hne ?_
    rintro ρ ⟨hρ_nn, hρ_act⟩
    by_contra hlt
    push Not at hlt
    have hprob_nn : 0 ≤ lam / (1 + lam) := div_nonneg h0 (by linarith)
    let ζ : ℝ := (ρ + lam / (1 + lam)) / 2
    have hζ_nn : 0 ≤ ζ := by dsimp only [ζ]; linarith
    have hρ_lt : ρ < ζ := by dsimp only [ζ]; linarith
    have hζ_lt : ζ < lam / (1 + lam) := by dsimp only [ζ]; linarith
    obtain ⟨ν, hν⟩ := exists_isErgodicInitialLawOfDensity_of_nonneg d hζ_nn
    have hle := div_one_add_le_density_of_staysActive d h0 hν (hρ_act ν ζ hν hρ_lt)
    linarith
  · have hle0 : lam ≤ 0 := le_of_not_ge h0
    have h1 : 0 ≤ 1 + lam := by linarith
    exact (div_nonpos_of_nonpos_of_nonneg hle0 h1).trans (arwCriticalDensity_nonneg d lam)

end WeakStabilization

/-! ### 1. Rolla–Sidoravicius–Zindy threshold sharpness and critical-density bounds -/

/-- **Non-triviality and universal upper bound of the ARW critical density on `ℤ^d`**
(proved unconditionally under standard Lean axioms by combining `div_one_add_le_arwCriticalDensity`
with `arwCriticalDensity_le_one_all_dim`; the universal lower bound `0 < arwCriticalDensity d lam`
follows from A. Stauffer and L. Taggi (2018), *The Annals of Probability* 46(4), 2190–2220,
DOI: `10.1214/17-AOP1224`, Theorem 1.3 (`d ≥ 1`; cf. L. T. Rolla and V. Sidoravicius (2012),
*Inventiones Mathematicae* 188(1), 127–150, DOI: `10.1007/s00222-011-0344-5`, Theorem 2 for
`d = 1`; V. Sidoravicius and A. Teixeira (2017), *Electronic Journal of Probability* 22,
paper no. 33, 1–35, DOI: `10.1214/17-EJP50`, Theorem 1.1 for `d ≥ 2`), while
`arwCriticalDensity d lam ≤ 1` is proved in `arwCriticalDensity_le_one_all_dim` and both bounds
are surveyed in L. T. Rolla, V. Sidoravicius, and O. Zindy (2019), *Annales Henri Poincaré*
20(6), 1823–1835, DOI: `10.1007/s00023-019-00797-0`, §1 Mathematical Overview, and L. T. Rolla
(2020), *Probability Surveys* 17, 478–544, DOI: `10.1214/19-PS339`, §1.3 & Theorem 7.1): in every
dimension `d ≥ 1` and at every positive sleep rate `lam > 0`, the critical density
`arwCriticalDensity d lam` satisfies `0 < arwCriticalDensity d lam` and
`arwCriticalDensity d lam ≤ 1`. -/
theorem rolla_sidoravicius_zindy_criticalDensity_bounds (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) :
    0 < arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1 :=
  ⟨(div_pos hlam (by linarith)).trans_le (div_one_add_le_arwCriticalDensity d (by linarith)),
    arwCriticalDensity_le_one_all_dim d lam⟩

private lemma not_div_one_add_le_arwCriticalDensity_of_lt_neg_one (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : lam < -1) :
    ¬ (lam / (1 + lam) ≤ arwCriticalDensity d lam) := by
  have hneg1 : 1 + lam < 0 := by linarith
  have hrec : 1 / (1 + lam) < 0 := div_neg_of_pos_of_neg zero_lt_one hneg1
  have hdiv : lam / (1 + lam) = 1 - 1 / (1 + lam) := by
    field_simp [hneg1.ne]
    ring
  have hle1 : arwCriticalDensity d lam ≤ 1 := arwCriticalDensity_le_one_all_dim d lam
  linarith

private example :
    (1 : ℝ) / 2 ≤ arwCriticalDensity 3 1 ∧
      0 < arwCriticalDensity 3 1 ∧ arwCriticalDensity 3 1 ≤ 1 := by
  have hlo := div_one_add_le_arwCriticalDensity 3 (lam := (1 : ℝ)) (by norm_num)
  exact ⟨by linarith, rolla_sidoravicius_zindy_criticalDensity_bounds 3 one_pos⟩

private example :
    (-1 / 2 : ℝ) / (1 + (-1 / 2)) ≤ arwCriticalDensity 3 (-1 / 2) ∧
      (-1 : ℝ) / (1 + (-1)) ≤ arwCriticalDensity 3 (-1) ∧
      ¬ ((-2 : ℝ) / (1 + (-2)) ≤ arwCriticalDensity 3 (-2)) :=
  ⟨div_one_add_le_arwCriticalDensity 3 (by norm_num),
    div_one_add_le_arwCriticalDensity 3 (by norm_num),
    not_div_one_add_le_arwCriticalDensity_of_lt_neg_one 3 (by norm_num)⟩

/-- **Universal subcritical local fixation for Activated Random Walk on `ℤ^d`**
(proved unconditionally under standard Lean axioms via symmetric synchronous capacity-excess
Poisson comparison; L. T. Rolla, V. Sidoravicius, and O. Zindy (2019), "Universality and Sharpness
in Activated Random Walks", *Annales Henri Poincaré* 20(6), 1823–1835,
DOI: `10.1007/s00023-019-00797-0`, Theorem 1): in every dimension `d ≥ 1` and at every positive
sleep rate `lam > 0`, every `ℤ^d`-ergodic initial law `ν` of finite mean density
`ζ < arwCriticalDensity d lam` fixates locally almost surely under the joint product measure
`ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem rolla_sidoravicius_zindy_subcritical_fixatesLocally (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : ζ < arwCriticalDensity d lam) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2 := by
  have _ := hlam
  exact fixatesLocally_ae_of_lt_arwCriticalDensity_all_dim d lam hν hζ

/-- **Universal supercritical sustained activity for Activated Random Walk on `ℤ^d`**
(proved unconditionally under standard Lean axioms via 1-hole-per-site freezing dynamics and
independent-walk second-moment coupling; cf. L. T. Rolla, V. Sidoravicius, and O. Zindy (2019),
"Universality and Sharpness in Activated Random Walks", *Annales Henri Poincaré* 20(6), 1823–1835,
DOI: `10.1007/s00023-019-00797-0`, Theorem 1): in every dimension `d ≥ 1` and at every positive
sleep rate `lam > 0`, every `ℤ^d`-ergodic initial law `ν` of finite mean density
`ζ > arwCriticalDensity d lam` stays active almost surely under the joint product measure
`ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem rolla_sidoravicius_zindy_supercritical_staysActive (d : ℕ) [NeZero d]
    {lam : ℝ} (_hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  staysActive_ae_of_arwCriticalDensity_lt_all_dim d lam hν hζ

/-! ### 2. Supercritical non-fixation and unique-threshold corollaries -/

section ThresholdCorollaries

/-- For `d ≥ 1` and `lam > 0`, every `ℤ^d`-ergodic initial law `ν` of supercritical density
`ζ > arwCriticalDensity d lam` fails to fixate locally almost surely (proved under standard Lean
axioms). -/
theorem rolla_sidoravicius_zindy_supercritical_not_fixatesLocally (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2 :=
  (rolla_sidoravicius_zindy_supercritical_staysActive d hlam hν hζ).mono fun q hact hfix ↦
    not_staysActive_and_fixatesLocally q.1 q.2 ⟨hact, hfix⟩

/-- Off-criticality characterization of sustained activity (`ζ ≠ arwCriticalDensity d lam`, proved
under standard Lean axioms): an ergodic initial law of density `ζ` stays active almost surely if
and only if `arwCriticalDensity d lam < ζ`. -/
theorem staysActive_ae_iff_arwCriticalDensity_lt_of_ne (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hne : ζ ≠ arwCriticalDensity d lam) :
    (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2) ↔
      arwCriticalDensity d lam < ζ := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  refine ⟨fun hact ↦ ?_, rolla_sidoravicius_zindy_supercritical_staysActive d hlam hν⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact False.elim (not_ae_and_ae_not
      (rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν hlt)
      (hact.mono fun q ha hf ↦ not_staysActive_and_fixatesLocally q.1 q.2 ⟨ha, hf⟩))
  · exact hgt

/-- Off-criticality characterization of local fixation (`ζ ≠ arwCriticalDensity d lam`, proved
under standard Lean axioms): an ergodic initial law of density `ζ` fixates locally almost surely
if and only if `ζ < arwCriticalDensity d lam`. -/
theorem fixatesLocally_ae_iff_lt_arwCriticalDensity_of_ne (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hne : ζ ≠ arwCriticalDensity d lam) :
    (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ↔
      ζ < arwCriticalDensity d lam := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  refine ⟨fun hfix ↦ ?_, rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exact False.elim (not_ae_and_ae_not hfix
      (rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν hgt))

/-- **Uniqueness of the universal ARW critical density** (proved under standard Lean axioms): if
`c : ℝ` separates almost-sure local fixation below `c` from almost-sure failure of local fixation
above `c` across all `ℤ^d`-ergodic initial laws of finite density (`d ≥ 1`, `lam > 0`), then
`c = arwCriticalDensity d lam`. -/
theorem eq_arwCriticalDensity_of_ergodic_dichotomy (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {c : ℝ}
    (hsub : ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
      ζ < c → ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2)
    (hsup : ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
      c < ζ →
        ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) :
    c = arwCriticalDensity d lam := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hnn : 0 ≤ arwCriticalDensity d lam := arwCriticalDensity_nonneg d lam
  rcases lt_trichotomy c (arwCriticalDensity d lam) with hlt | heq | hgt
  · rcases lt_or_ge c 0 with hc_neg | hc_nn
    · have h0 : IsErgodicInitialLawOfDensity d (Measure.dirac (fun _ : Fin d → ℤ ↦ (0 : ℕ))) 0 := by
        simpa using isErgodicInitialLawOfDensity_dirac_const d 0
      exact False.elim (not_ae_and_ae_not (fixatesLocally_ae_of_density_zero h0 lam)
        (hsup _ 0 h0 hc_neg))
    · let ζ := (c + arwCriticalDensity d lam) / 2
      have hζ_nonneg : 0 ≤ ζ := by dsimp only [ζ]; linarith
      have hc_lt : c < ζ := by dsimp only [ζ]; linarith
      have hζ_lt : ζ < arwCriticalDensity d lam := by dsimp only [ζ]; linarith
      obtain ⟨ν, hν⟩ := exists_isErgodicInitialLawOfDensity_of_nonneg d hζ_nonneg
      have _ := hν.1.isProbabilityMeasure
      exact False.elim (not_ae_and_ae_not
        (rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν hζ_lt)
        (hsup ν ζ hν hc_lt))
  · exact heq
  · let ζ := (arwCriticalDensity d lam + c) / 2
    have hζ_nonneg : 0 ≤ ζ := by dsimp only [ζ]; linarith
    have hcrit_lt : arwCriticalDensity d lam < ζ := by dsimp only [ζ]; linarith
    have hζ_lt_c : ζ < c := by dsimp only [ζ]; linarith
    obtain ⟨ν, hν⟩ := exists_isErgodicInitialLawOfDensity_of_nonneg d hζ_nonneg
    have _ := hν.1.isProbabilityMeasure
    exact False.elim (not_ae_and_ae_not
      (hsub ν ζ hν hζ_lt_c)
      (rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν hcrit_lt))

/-- **Existence and uniqueness of the universal ARW threshold density** (`d ≥ 1`, `lam > 0`,
proved under standard Lean axioms): `arwCriticalDensity d lam` is the unique real number `ζ_c`
(`0 ≤ ζ_c`) such that every `ℤ^d`-ergodic initial law of density `ζ < ζ_c` fixates locally almost
surely while every `ℤ^d`-ergodic initial law of density `ζ > ζ_c` fails to fixate locally almost
surely. -/
theorem existsUnique_arwThresholdDensity (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    ∃! ζ_c : ℝ, 0 ≤ ζ_c ∧
      ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
        (ζ < ζ_c →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
        (ζ_c < ζ →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) := by
  refine ⟨arwCriticalDensity d lam,
    ⟨arwCriticalDensity_nonneg d lam, fun ν ζ hν ↦
      ⟨rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν,
        rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν⟩⟩, ?_⟩
  rintro c ⟨_, hc⟩
  exact eq_arwCriticalDensity_of_ergodic_dichotomy d hlam
    (fun ν ζ hν hlt ↦ (hc ν ζ hν).1 hlt)
    (fun ν ζ hν hgt ↦ (hc ν ζ hν).2 hgt)

end ThresholdCorollaries

/-! ### 3. Unconditional base cases and hypothesis-sharpness witnesses (standard Lean axioms) -/

section BaseCaseAndSharpness

/-- **Unconditional critical-density bounds in dimensions `1 ≤ d ≤ 2`** (proved under standard
Lean axioms): for every `lam : ℝ`, `0 ≤ arwCriticalDensity d lam` and
`arwCriticalDensity d lam ≤ 1`. -/
theorem arwCriticalDensity_dim_le_two_bounds {d : ℕ} [NeZero d] (hd : d ≤ 2) (lam : ℝ) :
    0 ≤ arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1 :=
  ⟨arwCriticalDensity_nonneg d lam, arwCriticalDensity_le_one hd lam⟩

private lemma sleepSuccessProb_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    sleepSuccessProb lam = 1 :=
  Subtype.ext (by
    change 1 / (1 + max lam 0) = (1 : ℝ)
    rw [max_eq_right hlam]
    norm_num)

private lemma ae_sleep_eq_zero_of_nonpos (d : ℕ) [NeZero d] {lam : ℝ} (hlam : lam ≤ 0)
    (x : Fin d → ℤ) (k : ℕ) :
    ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam, ω.sleep x k = 0 := by
  have hm : Measurable (fun ω : ARWStack (Fin d → ℤ) ↦ ω.sleep x k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_sleep)
  have hset : {ω : ARWStack (Fin d → ℤ) | ¬ ω.sleep x k = 0} =
      (fun ω ↦ ω.sleep x k) ⁻¹' ({0} : Set ℕ)ᶜ := by
    ext ω; simp
  rw [ae_iff, hset, ← Measure.map_apply hm (measurableSet_singleton (0 : ℕ)).compl,
    map_sleep_eval_arwStackMeasure (latticeNeighbors_nonempty d) lam x k,
    sleepSuccessProb_of_nonpos hlam, TauCeti.Probability.geometricMeasure_one]
  simp

private lemma totalSleepingCount_eq_zero_of_forall_sleep_zero {V : Type*} [DecidableEq V]
    (Λ : Finset V) (η₀ : V → ℕ) {ω : ARWStack V} (h0 : ∀ x ∈ Λ, ∀ k : ℕ, ω.sleep x k = 0) :
    totalSleepingCount Λ η₀ ω = 0 := by
  rw [totalSleepingCount_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hind0 : sleepInd ω.sleep x (moveOdometer Λ η₀ ω x) = 0 := by
    have hne1 : sleepInd ω.sleep x (moveOdometer Λ η₀ ω x) ≠ 1 := fun h1 ↦ by
      rw [sleepInd_eq_one_iff, h0 x hx (moveOdometer Λ η₀ ω x)] at h1
      exact Nat.lt_irrefl 0 h1
    have hle1 := sleepInd_le_one ω.sleep x (moveOdometer Λ η₀ ω x)
    omega
  have hsf := sleepField_le_sleepInd Λ η₀ ω x
  omega

/-- **Hypothesis-sharpness witness for `0 < lam`** (proved under standard Lean axioms): when
`1 ≤ d ≤ 2` and `lam ≤ 0`, sleep instructions never occur almost surely and
`arwCriticalDensity d lam = 0`, showing that `0 < lam` cannot be omitted from the strict
positivity bound `0 < arwCriticalDensity d lam`. -/
theorem arwCriticalDensity_eq_zero_of_nonpos {d : ℕ} [NeZero d] (hd : d ≤ 2)
    {lam : ℝ} (hlam : lam ≤ 0) :
    arwCriticalDensity d lam = 0 := by
  have hall (N : ℕ) : ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam,
      ∀ x ∈ latticeBox d N, ∀ k : ℕ, ω.sleep x k = 0 :=
    (ae_ball_iff (latticeBox d N).countable_toSet).mpr fun x _ ↦
      ae_all_iff.mpr fun k ↦ ae_sleep_eq_zero_of_nonpos d hlam x k
  have hle_pos : ∀ ρ : ℝ, 0 < ρ → arwCriticalDensity d lam ≤ ρ := fun ρ hρ ↦ by
    refine arwCriticalDensity_le_of_sleeping_density_lt hd lam hρ.le (b := fun _ ↦ 0)
      tendsto_const_nhds (Eventually.of_forall fun N η₀ ↦ ?_)
    have hcard_pos : (0 : ℝ) < ((latticeBox d N).card : ℝ) :=
      Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
    have hρc_pos : 0 < ρ * ((latticeBox d N).card : ℝ) := mul_pos hρ hcard_pos
    have hzero_meas : arwStackMeasure (latticeNeighbors d) lam
        {ω | ρ * ((latticeBox d N).card : ℝ) ≤
          (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      refine (hall N).mono fun ω hω hge ↦ ?_
      change ρ * ((latticeBox d N).card : ℝ) ≤
          (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) at hge
      rw [totalSleepingCount_eq_zero_of_forall_sleep_zero (latticeBox d N) η₀ hω,
        Nat.cast_zero] at hge
      linarith
    rw [measureReal_def, hzero_meas, ENNReal.toReal_zero]
  refine le_antisymm ?_ (arwCriticalDensity_nonneg d lam)
  by_contra hgt
  push Not at hgt
  have hmid := hle_pos (arwCriticalDensity d lam / 2) (half_pos hgt)
  linarith

/-- At nonpositive sleep rate `lam ≤ 0` in dimensions `1 ≤ d ≤ 2`, every `ℤ^d`-ergodic initial
law of strictly positive density `ζ > 0` stays active almost surely. -/
theorem staysActive_ae_of_nonpos_sleep_of_pos_density {d : ℕ} [NeZero d] (hd : d ≤ 2)
    {lam : ℝ} (hlam : lam ≤ 0) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : 0 < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  staysActive_ae_of_arwCriticalDensity_lt_dim hd lam hν
    (by rwa [arwCriticalDensity_eq_zero_of_nonpos hd hlam])

private noncomputable def mixedConstDirac (d k : ℕ) (p : ℝ) : Measure ((Fin d → ℤ) → ℕ) :=
  ENNReal.ofReal (1 - p) • Measure.dirac (fun _ : Fin d → ℤ ↦ 0) +
    ENNReal.ofReal p • Measure.dirac (fun _ : Fin d → ℤ ↦ k)

private lemma mixedConstDirac_props {d k : ℕ} [NeZero d] (hd : d ≤ 2) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (lam : ℝ) :
    let ν := mixedConstDirac d k p
    IsProbabilityMeasure ν ∧
      IsLatticeShiftInvariant d ν ∧
      Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
      (∫ η, (η 0 : ℝ) ∂ν) = p * (k : ℝ) ∧
      ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
      ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) := by
  let ν₀ : Measure ((Fin d → ℤ) → ℕ) := Measure.dirac (fun _ ↦ 0)
  let νk : Measure ((Fin d → ℤ) → ℕ) := Measure.dirac (fun _ ↦ k)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (1 - p)
  let ck : ℝ≥0∞ := ENNReal.ofReal p
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hc₀_ne0 : c₀ ≠ 0 := ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1) |>.ne'
  have hck_ne0 : ck ≠ 0 := ENNReal.ofReal_pos.mpr hp0 |>.ne'
  have hc₀_lt : c₀ < ⊤ := ENNReal.ofReal_lt_top
  have hck_lt : ck < ⊤ := ENNReal.ofReal_lt_top
  have hprob : IsProbabilityMeasure (mixedConstDirac d k p) := ⟨by
    simp only [mixedConstDirac, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1.le) hp0.le]
    norm_num⟩
  have hshift : IsLatticeShiftInvariant d (mixedConstDirac d k p) := fun h ↦
    ⟨measurable_latticeShift h, Measure.ext fun s hs ↦ by
      have h0_pre :=
        ((isErgodicLatticeShift_dirac_const d 0).isLatticeShiftInvariant h).measure_preimage
          hs.nullMeasurableSet
      have hk_pre :=
        ((isErgodicLatticeShift_dirac_const d k).isLatticeShiftInvariant h).measure_preimage
          hs.nullMeasurableSet
      change (c₀ • ν₀ + ck • νk).map (latticeShift h) s = (c₀ • ν₀ + ck • νk) s
      rw [Measure.map_apply (measurable_latticeShift h) hs, add_apply, smul_apply, smul_apply,
        h0_pre, hk_pre, add_apply, smul_apply, smul_apply]⟩
  let eval0 : ((Fin d → ℤ) → ℕ) → ℝ := fun η ↦ (η 0 : ℝ)
  have heval_meas : StronglyMeasurable eval0 :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_pi_apply (0 : Fin d → ℤ)) |>.stronglyMeasurable
  have hint0 : Integrable eval0 (c₀ • ν₀) :=
    (integrable_smul_measure hc₀_ne0 hc₀_lt.ne).mpr (integrable_dirac (by simp [eval0]))
  have hintk : Integrable eval0 (ck • νk) :=
    (integrable_smul_measure hck_ne0 hck_lt.ne).mpr (integrable_dirac (by simp [eval0]))
  have hint : Integrable eval0 (mixedConstDirac d k p) :=
    integrable_add_measure.mpr ⟨hint0, hintk⟩
  have hint_eq : (∫ η, eval0 η ∂mixedConstDirac d k p) = p * (k : ℝ) := by
    change ∫ η, eval0 η ∂(c₀ • ν₀ + ck • νk) = p * (k : ℝ)
    rw [integral_add_measure hint0 hintk, integral_smul_measure, integral_smul_measure,
      integral_dirac' eval0 _ heval_meas, integral_dirac' eval0 _ heval_meas]
    simp only [eval0, c₀, ck, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le),
      ENNReal.toReal_ofReal hp0.le, smul_eq_mul, Nat.cast_zero, mul_zero, zero_add]
  have _ : IsFiniteMeasure (c₀ • ν₀) := ⟨by
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hc₀_lt⟩
  have _ : IsFiniteMeasure (ck • νk) := ⟨by
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hck_lt⟩
  have hprod_eq : (mixedConstDirac d k p).prod μ = c₀ • (ν₀.prod μ) + ck • (νk.prod μ) := by
    change (c₀ • ν₀ + ck • νk).prod μ = _
    rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]
  have hfix0 : ∀ᵐ q ∂ν₀.prod μ, FixatesLocally d q.1 q.2 :=
    fixatesLocally_ae_of_density_zero
      (by simpa using isErgodicInitialLawOfDensity_dirac_const d 0) lam
  have hnfix_k : ∀ᵐ q ∂νk.prod μ, ¬ FixatesLocally d q.1 q.2 :=
    (staysActive_ae_of_gt_one hd lam (isErgodicInitialLawOfDensity_dirac_const d k)
      (by exact_mod_cast hk)).mono fun q ha hf ↦
        not_staysActive_and_fixatesLocally q.1 q.2 ⟨ha, hf⟩
  have hae_smul {M : Measure (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ))} {c : ℝ≥0∞}
      (hc : c ≠ 0) {A : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → Prop} :
      (∀ᵐ q ∂c • M, A q) ↔ ∀ᵐ q ∂M, A q := by
    rw [ae_iff, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  have hnot_fix : ¬ (∀ᵐ q ∂(mixedConstDirac d k p).prod μ, FixatesLocally d q.1 q.2) := by
    rw [hprod_eq, ae_add_measure_iff, hae_smul hc₀_ne0, hae_smul hck_ne0]
    exact fun ⟨_, hk_fix⟩ ↦ not_ae_and_ae_not hk_fix hnfix_k
  have hnot_nfix : ¬ (∀ᵐ q ∂(mixedConstDirac d k p).prod μ, ¬ FixatesLocally d q.1 q.2) := by
    rw [hprod_eq, ae_add_measure_iff, hae_smul hc₀_ne0, hae_smul hck_ne0]
    exact fun ⟨h0_nfix, _⟩ ↦ not_ae_and_ae_not hfix0 h0_nfix
  exact ⟨hprob, hshift, hint, hint_eq, hnot_fix, hnot_nfix⟩

/-- **Hypothesis-sharpness witness for ergodicity (`IsErgodicLatticeShift`)** (proved under
standard Lean axioms): on `ℤ^2` at sleep rate `lam = 1`, the `ℤ^2`-shift-invariant probability
measure `(1 / 2) • δ_0 + (1 / 2) • δ_2` of mean density `1` satisfies neither almost-sure local
fixation nor almost-sure failure of local fixation. -/
theorem exists_shiftInvariant_nonErgodic_mixed_fixation :
    ∃ ν : Measure ((Fin 2 → ℤ) → ℕ),
      IsProbabilityMeasure ν ∧
        IsLatticeShiftInvariant 2 ν ∧
        Integrable (fun η : (Fin 2 → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
        (∫ η, (η 0 : ℝ) ∂ν) = 1 ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors 2) 1), FixatesLocally 2 q.1 q.2) ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors 2) 1),
          ¬ FixatesLocally 2 q.1 q.2) := by
  have hp := mixedConstDirac_props (d := 2) (k := 2) (le_rfl) (le_rfl)
    (p := 1 / 2) (by norm_num) (by norm_num) 1
  refine ⟨mixedConstDirac 2 2 (1 / 2), hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  rw [hp.2.2.2.1]
  norm_num

/-- **Arbitrary-density non-ergodic sharpness witness** (proved under standard Lean axioms): in
dimensions `1 ≤ d ≤ 2`, for every `lam : ℝ` and every target density `ζ ∈ (0, 3)` (spanning both
strictly subcritical and strictly supercritical densities), there exists a `ℤ^d`-shift-invariant
probability measure `ν` of mean density `ζ` that violates both almost-sure local fixation and
almost-sure failure of local fixation. -/
theorem exists_shiftInvariant_nonErgodic_mixed_fixation_of_pos_lt_three
    {d : ℕ} [NeZero d] (hd : d ≤ 2) (lam : ℝ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < 3) :
    ∃ ν : Measure ((Fin d → ℤ) → ℕ),
      IsProbabilityMeasure ν ∧
        IsLatticeShiftInvariant d ν ∧
        Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
        (∫ η, (η 0 : ℝ) ∂ν) = ζ ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
          ¬ FixatesLocally d q.1 q.2) := by
  have hp := mixedConstDirac_props (d := d) (k := 3) hd (by decide)
    (p := ζ / 3) (by linarith) (by linarith) lam
  refine ⟨mixedConstDirac d 3 (ζ / 3), hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  rw [hp.2.2.2.1]
  push_cast
  ring

end BaseCaseAndSharpness

end PaperLib.ProbabilityTheory
