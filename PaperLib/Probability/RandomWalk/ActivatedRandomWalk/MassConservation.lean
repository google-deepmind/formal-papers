/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.LabeledSync

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Mass Conservation Under Local Fixation for Activated Random Walk in All Dimensions

Unconditional proof under standard Lean axioms that in every dimension `d ≥ 1` (`[NeZero d]`) and
for every sleep parameter `lam : ℝ`, if a `ℤ^d`-shift-invariant integrable initial configuration
law `ν` fixates locally almost surely under `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`,
then the expected terminal sleeping density at the origin satisfies
`∫ η, (η 0 : ℝ) ∂ν ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂(ν.prod ℙ_λ)`.

## Main definitions

- `PaperLib.ProbabilityTheory.FinDirSpace`, `PaperLib.ProbabilityTheory.FinMultiWalkSpace`:
  finite direction-stack and auxiliary multi-walk spaces for the multi-particle finite-horizon
  involution.

## Main results

- `PaperLib.ProbabilityTheory.integral_cesaroOrigin_sq_le_of_le`: uniform second-moment bound
  `𝔼[I_{K, T}^2] ≤ M + M^2` under `arwStackMeasure (latticeNeighbors d) lam` whenever `η₀ ≤ M`
  pointwise and `1 ≤ K`.
- `PaperLib.ProbabilityTheory.integral_terminalSleepInd_ge_of_shiftInvariant_fixatesLocally`:
  mass-conservation lower bound `∫ η, (η 0 : ℝ) ∂ν ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P`
  for every `ℤ^d`-shift-invariant integrable initial law `ν` that fixates locally almost surely.
- `PaperLib.ProbabilityTheory.integral_terminalSleepInd_ge_density_of_fixatesLocally_all_dim`:
  ergodic-density specialization across all dimensions `d ≥ 1`.

## References

* L. T. Rolla and L. Tournier, *Non-fixation for biased activated random walks*, Ann. Inst. Henri
  Poincaré Probab. Stat. 54 (2018), 938–951, Proposition 2.
* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Multi-Particle Involution and Uniform Second-Moment Bound -/

section MultiParticleInvolution

private lemma siteInfNorm_add_le_aux {d : ℕ} (x y : Fin d → ℤ) :
    siteInfNorm (x + y) ≤ siteInfNorm x + siteInfNorm y := by
  rw [siteInfNorm_le_iff]
  intro i
  have hx := natAbs_le_siteInfNorm x i
  have hy := natAbs_le_siteInfNorm y i
  have htri := Int.natAbs_add_le (x i) (y i)
  dsimp only [Pi.add_apply]
  omega

private noncomputable def pActiveStep (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
    (t : ℕ) (x : Fin d → ℤ) (i : ℕ) : Bool := by
  classical
  let ω := stackOfDir dir sleep
  exact decide (x ∈ latticeBox d K ∧ i < η₀ x ∧ i < M ∧
    pMovedAt d η₀ ω (pPos d η₀ ω t) t x i = true ∧ pMoveCount d η₀ ω t x i < K)

private lemma pActiveStep_eq_true_iff {d K M : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {dir : (Fin d → ℤ) → ℕ → Fin d × Bool}
    {t : ℕ} {x : Fin d → ℤ} {i : ℕ} :
    pActiveStep d K M η₀ sleep dir t x i = true ↔
      x ∈ latticeBox d K ∧ i < η₀ x ∧ i < M ∧
      pMovedAt d η₀ (stackOfDir dir sleep) (pPos d η₀ (stackOfDir dir sleep) t) t x i = true ∧
      pMoveCount d η₀ (stackOfDir dir sleep) t x i < K := by
  unfold pActiveStep; classical exact decide_eq_true_iff

private noncomputable def moverAt (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
    (t : ℕ) (z : Fin d → ℤ) : Finset ((Fin d → ℤ) × ℕ) := by
  classical
  exact (latticeBox d K ×ˢ Finset.range M).filter fun q ↦
    pActiveStep d K M η₀ sleep dir t q.1 q.2 = true ∧
    pPos d η₀ (stackOfDir dir sleep) t q.1 q.2 = z

private lemma moverAt_subsingleton {d K M : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {dir : (Fin d → ℤ) → ℕ → Fin d × Bool}
    {t : ℕ} {z : Fin d → ℤ} {q₁ q₂ : (Fin d → ℤ) × ℕ}
    (h₁ : q₁ ∈ moverAt d K M η₀ sleep dir t z) (h₂ : q₂ ∈ moverAt d K M η₀ sleep dir t z) :
    q₁ = q₂ := by
  unfold moverAt at h₁ h₂; classical
  rcases Finset.mem_filter.mp h₁ with ⟨_, ha₁, hz₁⟩
  rcases Finset.mem_filter.mp h₂ with ⟨_, ha₂, hz₂⟩
  rcases pMovedAt_inj_at_site (pActiveStep_eq_true_iff.mp ha₁).2.2.2.1
    (pActiveStep_eq_true_iff.mp ha₂).2.2.2.1 (hz₁.trans hz₂.symm) with ⟨hx, hi⟩
  exact Prod.ext hx hi

private noncomputable def swapRoundMulti (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool)) :
    ((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool) := by
  classical
  let ω := stackOfDir p.1 sleep
  exact
    (fun z m ↦
      if h : (moverAt d K M η₀ sleep p.1 t z).Nonempty ∧ m = syncMoveOdom d η₀ ω t z then
        let q := h.1.choose
        p.2 q (pMoveCount d η₀ ω t q.1 q.2)
      else p.1 z m,
     fun q k ↦
      if pActiveStep d K M η₀ sleep p.1 t q.1 q.2 = true ∧ k = pMoveCount d η₀ ω t q.1 q.2 then
        let z := pPos d η₀ ω t q.1 q.2
        p.1 z (syncMoveOdom d η₀ ω t z)
      else p.2 q k)

private noncomputable def paddedDirMulti (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) :
    ℕ → (((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool)) →
      ((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool
  | 0, p, q, k => p.2 q k
  | t + 1, p, q, k =>
      if pActiveStep d K M η₀ sleep p.1 t q.1 q.2 = true ∧
          k = pMoveCount d η₀ (stackOfDir p.1 sleep) t q.1 q.2 then
        p.1 (pPos d η₀ (stackOfDir p.1 sleep) t q.1 q.2)
          (syncMoveOdom d η₀ (stackOfDir p.1 sleep) t
            (pPos d η₀ (stackOfDir p.1 sleep) t q.1 q.2))
      else paddedDirMulti d K M η₀ sleep t p q k

private lemma paddedDirMulti_succ (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool))
    (q : (Fin d → ℤ) × ℕ) (k : ℕ) :
    paddedDirMulti d K M η₀ sleep (t + 1) p q k =
      if pActiveStep d K M η₀ sleep p.1 t q.1 q.2 = true ∧
          k = pMoveCount d η₀ (stackOfDir p.1 sleep) t q.1 q.2 then
        p.1 (pPos d η₀ (stackOfDir p.1 sleep) t q.1 q.2)
          (syncMoveOdom d η₀ (stackOfDir p.1 sleep) t
            (pPos d η₀ (stackOfDir p.1 sleep) t q.1 q.2))
      else paddedDirMulti d K M η₀ sleep t p q k := rfl

private lemma swapRoundMulti_congr_upto (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool)) :
    let p' := swapRoundMulti d K M η₀ sleep t p
    (∀ y, ∀ j < syncMoveOdom d η₀ (stackOfDir p.1 sleep) t y, p'.1 y j = p.1 y j) ∧
    (∀ s ≤ t, (∀ y, syncMoveOdom d η₀ (stackOfDir p'.1 sleep) s y =
        syncMoveOdom d η₀ (stackOfDir p.1 sleep) s y) ∧
      (∀ x i, pPos d η₀ (stackOfDir p'.1 sleep) s x i =
        pPos d η₀ (stackOfDir p.1 sleep) s x i) ∧
      (∀ x i, pActiveStep d K M η₀ sleep p'.1 s x i =
        pActiveStep d K M η₀ sleep p.1 s x i) ∧
      (∀ x i, pMoveCount d η₀ (stackOfDir p'.1 sleep) s x i =
        pMoveCount d η₀ (stackOfDir p.1 sleep) s x i) ∧
      (∀ z, moverAt d K M η₀ sleep p'.1 s z = moverAt d K M η₀ sleep p.1 s z)) := by
  intro p'
  have hlt_dir : ∀ y, ∀ j < syncMoveOdom d η₀ (stackOfDir p.1 sleep) t y, p'.1 y j = p.1 y j := by
    intro y j hj
    dsimp only [p', swapRoundMulti]; classical
    rw [dite_eq_right fun h ↦ Nat.ne_of_lt hj h.2]
  have hmove_ω : ∀ y, ∀ j < syncMoveOdom d η₀ (stackOfDir p.1 sleep) t y,
      (stackOfDir p.1 sleep).move y j = (stackOfDir p'.1 sleep).move y j := fun y j hj ↦ by
    simp only [stackOfDir_move, hlt_dir y j hj]
  have hsleep_ω : (stackOfDir p.1 sleep).sleep = (stackOfDir p'.1 sleep).sleep :=
    funext fun _ ↦ funext fun _ ↦ rfl
  have hp_congr := pPos_congr_of_move_lt hsleep_ω hmove_ω
  have hsync := sync_congr_of_move_lt (d := d) (t := t) (η₀ := η₀) hsleep_ω hmove_ω
  refine ⟨hlt_dir, fun s hs ↦ ?_⟩
  rcases hp_congr s hs with ⟨hp_s, hm_s, hc_s⟩
  have hmo_s : ∀ y, syncMoveOdom d η₀ (stackOfDir p'.1 sleep) s y =
      syncMoveOdom d η₀ (stackOfDir p.1 sleep) s y := fun y ↦ by
    rw [syncMoveOdom_def, syncMoveOdom_def, ← hsleep_ω, (hsync s hs y).1]
  have ha_s : ∀ x i, pActiveStep d K M η₀ sleep p'.1 s x i =
      pActiveStep d K M η₀ sleep p.1 s x i := fun x i ↦ by
    rw [Bool.eq_iff_iff, pActiveStep_eq_true_iff, pActiveStep_eq_true_iff, ← hm_s x i, ← hc_s x i]
  refine ⟨hmo_s, fun x i ↦ (hp_s x i).symm, ha_s, fun x i ↦ (hc_s x i).symm, fun z ↦ ?_⟩
  unfold moverAt; classical
  congr 1; ext q; rw [ha_s q.1 q.2, hp_s q.1 q.2]

private lemma swapRoundMulti_involutive (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ) :
    Function.Involutive (swapRoundMulti d K M η₀ sleep t) := fun p ↦ by
  classical
  rcases (swapRoundMulti_congr_upto d K M η₀ sleep t p).2 t le_rfl with
    ⟨hmo, hpos, hact, hcnt, hmov⟩
  set p' := swapRoundMulti d K M η₀ sleep t p
  refine Prod.ext (funext fun z ↦ funext fun m ↦ ?_) (funext fun q ↦ funext fun k ↦ ?_)
  · dsimp only [swapRoundMulti]
    by_cases hc : (moverAt d K M η₀ sleep p.1 t z).Nonempty ∧
        m = syncMoveOdom d η₀ (stackOfDir p.1 sleep) t z
    · have hc' : (moverAt d K M η₀ sleep p'.1 t z).Nonempty ∧
          m = syncMoveOdom d η₀ (stackOfDir p'.1 sleep) t z := by
        rwa [hmov z, hmo z]
      rw [dite_eq_left hc']
      set q₀ := hc'.1.choose
      have hq₀_mem : q₀ ∈ moverAt d K M η₀ sleep p.1 t z := by
        rw [← hmov z]; exact hc'.1.choose_spec
      unfold moverAt at hq₀_mem
      rcases Finset.mem_filter.mp hq₀_mem with ⟨_, hq₀_act, hq₀_pos⟩
      rw [hcnt q₀.1 q₀.2]
      dsimp only [p', swapRoundMulti]
      rw [ite_eq_left ⟨hq₀_act, rfl⟩, hq₀_pos, ← hc.2]
    · have hc' : ¬ ((moverAt d K M η₀ sleep p'.1 t z).Nonempty ∧
          m = syncMoveOdom d η₀ (stackOfDir p'.1 sleep) t z) := by rwa [hmov z, hmo z]
      rw [dite_eq_right hc']
      dsimp only [p', swapRoundMulti]; rw [dite_eq_right hc]
  · dsimp only [swapRoundMulti]
    by_cases hc : pActiveStep d K M η₀ sleep p.1 t q.1 q.2 = true ∧
        k = pMoveCount d η₀ (stackOfDir p.1 sleep) t q.1 q.2
    · have hc' : pActiveStep d K M η₀ sleep p'.1 t q.1 q.2 = true ∧
          k = pMoveCount d η₀ (stackOfDir p'.1 sleep) t q.1 q.2 := by
        rwa [hact q.1 q.2, hcnt q.1 q.2]
      rw [ite_eq_left hc', hpos q.1 q.2, hmo]
      set z₀ := pPos d η₀ (stackOfDir p.1 sleep) t q.1 q.2
      have hq_in : q ∈ moverAt d K M η₀ sleep p.1 t z₀ := by
        unfold moverAt
        rcases pActiveStep_eq_true_iff.mp hc.1 with ⟨hqK, _, hqM, _, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqK, Finset.mem_range.mpr hqM⟩,
          hc.1, rfl⟩
      have hne_z : (moverAt d K M η₀ sleep p.1 t z₀).Nonempty := ⟨q, hq_in⟩
      dsimp only [p', swapRoundMulti]
      rw [dite_eq_left ⟨hne_z, rfl⟩]
      have hch_eq : hne_z.choose = q := moverAt_subsingleton hne_z.choose_spec hq_in
      rw [hch_eq, ← hc.2]
    · have hc' : ¬ (pActiveStep d K M η₀ sleep p'.1 t q.1 q.2 = true ∧
          k = pMoveCount d η₀ (stackOfDir p'.1 sleep) t q.1 q.2) := by
        rwa [hact q.1 q.2, hcnt q.1 q.2]
      rw [ite_eq_right hc']
      dsimp only [p', swapRoundMulti]; rw [ite_eq_right hc]

private lemma paddedDirMulti_succ_eq_swapRoundMulti (d K M : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool)) :
    paddedDirMulti d K M η₀ sleep (t + 1) p =
      paddedDirMulti d K M η₀ sleep t (swapRoundMulti d K M η₀ sleep t p) := by
  classical
  rcases swapRoundMulti_congr_upto d K M η₀ sleep t p with ⟨hlt_dir, hcongr⟩
  set p' := swapRoundMulti d K M η₀ sleep t p
  suffices ∀ r ≤ t, ∀ q k,
      paddedDirMulti d K M η₀ sleep r p' q k =
        if pActiveStep d K M η₀ sleep p.1 t q.1 q.2 = true ∧
            k = pMoveCount d η₀ (stackOfDir p.1 sleep) t q.1 q.2 then
          p.1 (pPos d η₀ (stackOfDir p.1 sleep) t q.1 q.2)
            (syncMoveOdom d η₀ (stackOfDir p.1 sleep) t
              (pPos d η₀ (stackOfDir p.1 sleep) t q.1 q.2))
        else paddedDirMulti d K M η₀ sleep r p q k by
    funext q k; rw [paddedDirMulti_succ, this t le_rfl q k]
  intro r hr
  induction r with
  | zero =>
    intro q k
    rfl
  | succ r ih =>
    intro q k
    rcases hcongr r (Nat.le_of_succ_le hr) with ⟨hmo_r, hpos_r, hact_r, hcnt_r, _⟩
    rw [paddedDirMulti_succ, paddedDirMulti_succ, hact_r q.1 q.2, hcnt_r q.1 q.2,
      hpos_r q.1 q.2, hmo_r]
    by_cases hcr : pActiveStep d K M η₀ sleep p.1 r q.1 q.2 = true ∧
        k = pMoveCount d η₀ (stackOfDir p.1 sleep) r q.1 q.2
    · rw [ite_eq_left hcr]
      have hmv_r : pMovedAt d η₀ (stackOfDir p.1 sleep)
          (pPos d η₀ (stackOfDir p.1 sleep) r) r q.1 q.2 = true :=
        (pActiveStep_eq_true_iff.mp hcr.1).2.2.2.1
      have hk_lt : k < pMoveCount d η₀ (stackOfDir p.1 sleep) t q.1 q.2 := by
        rw [hcr.2]; exact pMoveCount_lt_of_pMovedAt hmv_r hr
      have hnot_t : ¬ (pActiveStep d K M η₀ sleep p.1 t q.1 q.2 = true ∧
          k = pMoveCount d η₀ (stackOfDir p.1 sleep) t q.1 q.2) :=
        fun ⟨_, hkt⟩ ↦ Nat.ne_of_lt hk_lt hkt
      rw [ite_eq_right hnot_t, ite_eq_left hcr]
      set z_r := pPos d η₀ (stackOfDir p.1 sleep) r q.1 q.2
      have hsm_r : syncMoves d η₀ (stackOfDir p.1 sleep) r z_r :=
        (syncMoves_of_pMovedAt hmv_r).2
      have hm_lt : syncMoveOdom d η₀ (stackOfDir p.1 sleep) r z_r <
          syncMoveOdom d η₀ (stackOfDir p.1 sleep) t z_r := by
        have h1 := syncMoveOdom_succ d η₀ (stackOfDir p.1 sleep) r z_r
        rw [ite_eq_left hsm_r] at h1
        have h2 := syncMoveOdom_mono d η₀ (stackOfDir p.1 sleep) z_r hr
        omega
      exact hlt_dir z_r _ hm_lt
    · rw [ite_eq_right hcr, ih (Nat.le_of_succ_le hr) q k]
      by_cases hct : pActiveStep d K M η₀ sleep p.1 t q.1 q.2 = true ∧
          k = pMoveCount d η₀ (stackOfDir p.1 sleep) t q.1 q.2
      · rw [ite_eq_left hct, ite_eq_left hct]
      · rw [ite_eq_right hct, ite_eq_right hcr, ite_eq_right hct]

private lemma paddedDirMulti_eq_of_pActiveStep {d K M : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ}
    {p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool)}
    {T s k : ℕ} {x : Fin d → ℤ} {i : ℕ}
    (hsT : s < T) (ha : pActiveStep d K M η₀ sleep p.1 s x i = true)
    (hc : pMoveCount d η₀ (stackOfDir p.1 sleep) s x i = k) :
    paddedDirMulti d K M η₀ sleep T p (x, i) k =
      p.1 (pPos d η₀ (stackOfDir p.1 sleep) s x i)
        (syncMoveOdom d η₀ (stackOfDir p.1 sleep) s (pPos d η₀ (stackOfDir p.1 sleep) s x i)) := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [paddedDirMulti_succ]
    by_cases hs : s = T
    · subst hs; rw [ite_eq_left ⟨ha, hc.symm⟩]
    · have hmv_s := (pActiveStep_eq_true_iff.mp ha).2.2.2.1
      have hne : ¬ (pActiveStep d K M η₀ sleep p.1 T x i = true ∧
          k = pMoveCount d η₀ (stackOfDir p.1 sleep) T x i) := fun ⟨haT, hcT⟩ ↦
        hs (pMovedAt_unique hmv_s (pActiveStep_eq_true_iff.mp haT).2.2.2.1 (hc.trans hcT))
      rw [ite_eq_right hne, ih (by omega)]

private lemma pPos_eq_sum_paddedDirMulti {d K M T : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ}
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool))
    {s : ℕ} (hsT : s ≤ T) {x : Fin d → ℤ} (hx : x ∈ latticeBox d K)
    {i : ℕ} (hiη : i < η₀ x) (hiM : i < M)
    (hcnt : pMoveCount d η₀ (stackOfDir p.1 sleep) s x i ≤ K) :
    pPos d η₀ (stackOfDir p.1 sleep) s x i = x +
      ∑ j ∈ Finset.range (pMoveCount d η₀ (stackOfDir p.1 sleep) s x i),
        latticeSignedBasis d (paddedDirMulti d K M η₀ sleep T p (x, i) j) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc_succ := pMoveCount_succ d η₀ (stackOfDir p.1 sleep) s x i
    by_cases hmv : pMovedAt d η₀ (stackOfDir p.1 sleep)
        (pPos d η₀ (stackOfDir p.1 sleep) s) s x i = true
    · rw [ite_eq_left hmv] at hc_succ
      have hc_lt : pMoveCount d η₀ (stackOfDir p.1 sleep) s x i < K := by omega
      have ha : pActiveStep d K M η₀ sleep p.1 s x i = true :=
        pActiveStep_eq_true_iff.mpr ⟨hx, hiη, hiM, hmv, hc_lt⟩
      have hnbr : (stackOfDir p.1 sleep).move (pPos d η₀ (stackOfDir p.1 sleep) s x i)
          (syncMoveOdom d η₀ (stackOfDir p.1 sleep) s
            (pPos d η₀ (stackOfDir p.1 sleep) s x i)) ∈
          latticeNeighbors d (pPos d η₀ (stackOfDir p.1 sleep) s x i) :=
        stackOfDir_move_mem_latticeNeighbors p.1 sleep _ _
      have hpad := paddedDirMulti_eq_of_pActiveStep hsT ha rfl
      have hih := ih (Nat.le_of_succ_le hsT) (Nat.le_of_lt hc_lt)
      calc pPos d η₀ (stackOfDir p.1 sleep) (s + 1) x i
          = pPos d η₀ (stackOfDir p.1 sleep) s x i +
              latticeSignedBasis d (paddedDirMulti d K M η₀ sleep T p (x, i)
                (pMoveCount d η₀ (stackOfDir p.1 sleep) s x i)) := by
            rw [pPos_succ, ite_eq_left ⟨hmv, hnbr⟩, stackOfDir_move, hpad]
        _ = x + ∑ j ∈ Finset.range (pMoveCount d η₀ (stackOfDir p.1 sleep) (s + 1) x i),
              latticeSignedBasis d (paddedDirMulti d K M η₀ sleep T p (x, i) j) := by
            rw [hc_succ, Finset.sum_range_succ, hih, add_assoc]
    · rw [ite_eq_right hmv, add_zero] at hc_succ
      rw [pPos_succ, ite_eq_right (fun h ↦ hmv h.1), hc_succ]
      exact ih (Nat.le_of_succ_le hsT) (hc_succ ▸ hcnt)

/-- Finite direction-stack carrier on `latticeBox d (K + T ^ 2 + T) × Fin T`. -/
abbrev FinDirSpace (d K T : ℕ) :=
  (↥(latticeBox d (K + T ^ 2 + T)) × Fin T) → Fin d × Bool

/-- Finite multi-particle auxiliary walk carrier on `(latticeBox d K × Fin M) × Fin K`. -/
abbrev FinMultiWalkSpace (d K M : ℕ) :=
  ((↥(latticeBox d K) × Fin M) × Fin K) → Fin d × Bool

private def extFinDir {d K T : ℕ} [NeZero d] (D : FinDirSpace d K T) :
    (Fin d → ℤ) → ℕ → Fin d × Bool :=
  fun z m ↦
    if hz : z ∈ latticeBox d (K + T ^ 2 + T) then
      if hm : m < T then D (⟨z, hz⟩, ⟨m, hm⟩)
      else (0, true)
    else (0, true)

private def resFinDir {d : ℕ} (K T : ℕ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) :
    FinDirSpace d K T := fun p ↦ dir p.1.val p.2.val

private def extFinWalk {d K M : ℕ} [NeZero d] (W : FinMultiWalkSpace d K M) :
    ((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool :=
  fun q k ↦
    if hx : q.1 ∈ latticeBox d K then
      if hi : q.2 < M then
        if hk : k < K then W ((⟨q.1, hx⟩, ⟨q.2, hi⟩), ⟨k, hk⟩)
        else (0, true)
      else (0, true)
    else (0, true)

private def resFinWalk {d : ℕ} (K M : ℕ) (W : ((Fin d → ℤ) × ℕ) → ℕ → Fin d × Bool) :
    FinMultiWalkSpace d K M := fun p ↦ W (p.1.1.val, p.1.2.val) p.2.val

private lemma res_ext_pair {d K M T : ℕ} [NeZero d]
    (p : FinDirSpace d K T × FinMultiWalkSpace d K M) :
    (resFinDir K T (extFinDir p.1), resFinWalk K M (extFinWalk p.2)) = p := by
  refine Prod.ext (funext fun ⟨⟨z, hz⟩, ⟨m, hm⟩⟩ ↦ ?_)
    (funext fun ⟨⟨⟨x, hx⟩, ⟨i, hi⟩⟩, ⟨k, hk⟩⟩ ↦ ?_)
  · simp [resFinDir, extFinDir, hz, hm]
  · simp [resFinWalk, extFinWalk, hx, hi, hk]

private lemma ext_res_swapRoundMulti {d K M T : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) {t : ℕ} (ht : t < T)
    (p : FinDirSpace d K T × FinMultiWalkSpace d K M) :
    let q := swapRoundMulti d K M η₀ sleep t (extFinDir p.1, extFinWalk p.2)
    (extFinDir (resFinDir K T q.1), extFinWalk (resFinWalk K M q.2)) = q := by
  classical
  intro q
  refine Prod.ext (funext fun z ↦ funext fun m ↦ ?_) (funext fun r ↦ funext fun k ↦ ?_)
  · by_cases hm_dom : z ∈ latticeBox d (K + T ^ 2 + T) ∧ m < T
    · rcases hm_dom with ⟨hz, hm⟩
      simp [extFinDir, resFinDir, hz, hm]
    · have hno : ¬ ((moverAt d K M η₀ sleep (extFinDir p.1) t z).Nonempty ∧
          m = syncMoveOdom d η₀ (stackOfDir (extFinDir p.1) sleep) t z) := by
        rintro ⟨⟨⟨x, i⟩, hmem⟩, rfl⟩
        apply hm_dom
        unfold moverAt at hmem
        rcases Finset.mem_filter.mp hmem with ⟨_, ha, hpos_z⟩
        dsimp only at ha hpos_z
        have hxK := (pActiveStep_eq_true_iff.mp ha).1
        have hz_in : z ∈ latticeBox d (K + T ^ 2 + T) := by
          rw [mem_latticeBox_iff] at hxK ⊢
          have h1 : siteInfNorm (z - x) ≤ t := by
            have hsub := (siteInfNorm_pPos_sub_le d η₀ (stackOfDir (extFinDir p.1) sleep) t x i)
              |>.trans (pMoveCount_le d η₀ _ t x i)
            rwa [hpos_z] at hsub
          have h2 : siteInfNorm z ≤ siteInfNorm (z - x) + siteInfNorm x := by
            simpa [sub_add_cancel] using siteInfNorm_add_le_aux (z - x) x
          omega
        exact ⟨hz_in, lt_of_le_of_lt (syncMoveOdom_le d η₀ _ t z) ht⟩
      have hq1 : q.1 z m = extFinDir p.1 z m := by
        dsimp only [q, swapRoundMulti]; rw [dite_eq_right hno]
      rw [hq1]
      by_cases hz : z ∈ latticeBox d (K + T ^ 2 + T)
      · have hm : ¬ m < T := fun hm ↦ hm_dom ⟨hz, hm⟩
        simp [extFinDir, hz, hm]
      · simp [extFinDir, hz]
  · by_cases hw_dom : r.1 ∈ latticeBox d K ∧ r.2 < M ∧ k < K
    · rcases hw_dom with ⟨hx, hi, hk⟩
      simp [extFinWalk, resFinWalk, hx, hi, hk]
    · have hno : ¬ (pActiveStep d K M η₀ sleep (extFinDir p.1) t r.1 r.2 = true ∧
          k = pMoveCount d η₀ (stackOfDir (extFinDir p.1) sleep) t r.1 r.2) := by
        rintro ⟨ha, rfl⟩
        rcases pActiveStep_eq_true_iff.mp ha with ⟨hxK, _, hiM, _, hkK⟩
        exact hw_dom ⟨hxK, hiM, hkK⟩
      have hq2 : q.2 r k = extFinWalk p.2 r k := by
        dsimp only [q, swapRoundMulti]; rw [ite_eq_right hno]
      rw [hq2]
      by_cases hx : r.1 ∈ latticeBox d K
      · by_cases hi : r.2 < M
        · have hk : ¬ k < K := fun hk ↦ hw_dom ⟨hx, hi, hk⟩
          simp [extFinWalk, hx, hi, hk]
        · simp [extFinWalk, hx, hi]
      · simp [extFinWalk, hx]

private noncomputable def swapRoundMultiFin {d K M T : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ)
    (p : FinDirSpace d K T × FinMultiWalkSpace d K M) :
    FinDirSpace d K T × FinMultiWalkSpace d K M :=
  if t < T then
    let q := swapRoundMulti d K M η₀ sleep t (extFinDir p.1, extFinWalk p.2)
    (resFinDir K T q.1, resFinWalk K M q.2)
  else p

private noncomputable def paddedDirMultiFin {d K M T : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ)
    (p : FinDirSpace d K T × FinMultiWalkSpace d K M) : FinMultiWalkSpace d K M :=
  resFinWalk K M (paddedDirMulti d K M η₀ sleep t (extFinDir p.1, extFinWalk p.2))

private lemma swapRoundMultiFin_involutive {d K M T : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (t : ℕ) :
    Function.Involutive (swapRoundMultiFin (d := d) (K := K) (M := M) (T := T) η₀ sleep t) :=
  fun p ↦ by
    unfold swapRoundMultiFin
    by_cases ht : t < T
    · rw [ite_eq_left ht, ite_eq_left ht]
      dsimp only
      rw [ext_res_swapRoundMulti η₀ sleep ht p, swapRoundMulti_involutive d K M η₀ sleep t,
        res_ext_pair]
    · rw [ite_eq_right ht, ite_eq_right ht]

private lemma sum_paddedDirMultiFin_eq {d K M T : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (H : FinMultiWalkSpace d K M → ℝ) :
    ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M,
        H (paddedDirMultiFin η₀ sleep T p) =
      ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M, H p.2 := by
  suffices ∀ r ≤ T, ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M,
      H (paddedDirMultiFin η₀ sleep r p) =
      ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M, H p.2 from this T le_rfl
  intro r hr
  induction r with
  | zero =>
    refine Finset.sum_congr rfl fun p _ ↦ congrArg H ?_
    funext ⟨⟨⟨x, hx⟩, ⟨i, hi⟩⟩, ⟨k, hk⟩⟩
    simp [paddedDirMultiFin, resFinWalk, paddedDirMulti, extFinWalk, hx, hi, hk]
  | succ r ih =>
    have hstep : ∀ p : FinDirSpace d K T × FinMultiWalkSpace d K M,
        paddedDirMultiFin η₀ sleep (r + 1) p =
          paddedDirMultiFin η₀ sleep r (swapRoundMultiFin η₀ sleep r p) := fun p ↦ by
      have hr_lt : r < T := hr
      unfold paddedDirMultiFin swapRoundMultiFin
      rw [ite_eq_left hr_lt]
      dsimp only
      rw [ext_res_swapRoundMulti η₀ sleep hr_lt p, paddedDirMulti_succ_eq_swapRoundMulti]
    simp_rw [hstep]
    let perm := (swapRoundMultiFin_involutive (K := K) (M := M) (T := T) η₀ sleep r).toPerm
    have hperm : ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M,
        H (paddedDirMultiFin η₀ sleep r (perm p)) =
        ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M,
          H (paddedDirMultiFin η₀ sleep r p) :=
      Equiv.sum_comp perm (fun q ↦ H (paddedDirMultiFin η₀ sleep r q))
    change ∑ p, H (paddedDirMultiFin η₀ sleep r (perm p)) = _
    rw [hperm]
    exact ih (Nat.le_of_succ_le hr)

private lemma avg_pi_single_gen {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (hc : (Fintype.card α : ℝ) ≠ 0) (f : α → ℝ) (i : ι) :
    (∑ V : ι → α, f (V i)) / (Fintype.card (ι → α) : ℝ) =
      (∑ w : α, f w) / (Fintype.card α : ℝ) := by
  classical
  let e := Equiv.piSplitAt i (fun _ : ι ↦ α)
  have hcard : Fintype.card (ι → α) = Fintype.card α * Fintype.card ({j : ι // j ≠ i} → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsum : ∑ V : ι → α, f (V i) =
      (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) * ∑ w : α, f w := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have h1 : ∀ w : α, ∀ g : {j : ι // j ≠ i} → α, f (e.symm (w, g) i) = f w :=
      fun w g ↦ by simp [e]
    simp_rw [h1]
    rw [Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
    rw [← Finset.mul_sum]
  have hpos : (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) ≠ 0 := by
    intro h0
    have h1 : Fintype.card (ι → α) = 0 := by
      rw [hcard]
      exact mul_eq_zero_of_right _ (by exact_mod_cast h0)
    have : Nonempty α := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by exact_mod_cast hc))
    exact Fintype.card_ne_zero h1
  rw [hcard, hsum, Nat.cast_mul]; field_simp [hc, hpos]

private lemma avg_pi_pair_gen {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (hc : (Fintype.card α : ℝ) ≠ 0) (f g : α → ℝ) {i j : ι} (hij : i ≠ j) :
    (∑ V : ι → α, f (V i) * g (V j)) / (Fintype.card (ι → α) : ℝ) =
      ((∑ w : α, f w) / (Fintype.card α : ℝ)) * ((∑ w : α, g w) / (Fintype.card α : ℝ)) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by exact_mod_cast hc))
  let h : ι → α → ℝ := fun k w ↦ if k = i then f w else if k = j then g w else 1
  have hprod : ∑ V : ι → α, ∏ k : ι, h k (V k) = ∏ k : ι, ∑ w : α, h k w :=
    (Fintype.prod_sum h).symm
  have hcard : (Fintype.card (ι → α) : ℝ) = ∏ _k : ι, (Fintype.card α : ℝ) := by
    rw [Fintype.card_fun, Nat.cast_pow, Finset.prod_const, Finset.card_univ]
  have h1 : ∀ V : ι → α, f (V i) * g (V j) = ∏ k : ι, h k (V k) := fun V ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_eq_one fun k hk ↦ by
        simp [h, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1],
      mul_one]; simp [h, hij.symm]
  simp_rw [h1]; rw [hprod, hcard, ← Finset.prod_div_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun k hk ↦ by
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [h, hki, hkj, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      exact div_self hc, mul_one]
  simp [h, hij.symm]

private lemma sq_sum_fin_le_mul_sum_sq (K : ℕ) (a : Fin K → ℝ) :
    (∑ k : Fin K, a k) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, a k ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin K, ∑ j : Fin K, (a i - a j) ^ 2 =
      2 * (K : ℝ) * (∑ k : Fin K, a k ^ 2) - 2 * (∑ k : Fin K, a k) ^ 2 := by
    have h1 : ∀ i : Fin K, ∑ j : Fin K, (a i - a j) ^ 2 =
        (K : ℝ) * a i ^ 2 - 2 * a i * (∑ j : Fin K, a j) + ∑ j : Fin K, a j ^ 2 := fun i ↦ by
      have hsub : ∀ j : Fin K, (a i - a j) ^ 2 =
          (a i ^ 2 - 2 * a i * a j) + a j ^ 2 := fun _ ↦ by ring
      simp_rw [hsub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : ∑ x : Fin K, 2 * a x * ∑ j : Fin K, a j =
        2 * (∑ k : Fin K, a k) ^ 2 := by
      calc ∑ x : Fin K, 2 * a x * ∑ j : Fin K, a j
          = 2 * ((∑ x : Fin K, a x) * ∑ j : Fin K, a j) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
        _ = 2 * (∑ k : Fin K, a k) ^ 2 := by rw [sq]
    rw [hmul]; ring
  linarith

private lemma avg_finMultiWalk_sq_le {d K M : ℕ} [NeZero d] (hK : 1 ≤ K)
    {η₀ : (Fin d → ℤ) → ℕ} :
    let G : FinMultiWalkSpace d K M → ℝ := fun W ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
      ∑ q : ↥(latticeBox d K) × Fin M,
        if q.2.val < η₀ q.1.val ∧ q.1.val + ∑ j : Fin k.val,
          latticeSignedBasis d (W (q, ⟨j.val, j.isLt.trans k.isLt⟩)) = 0 then (1 : ℝ) else 0
    (∑ W : FinMultiWalkSpace d K M, G W ^ 2) /
        (Fintype.card (FinMultiWalkSpace d K M) : ℝ) ≤ (M : ℝ) + (M : ℝ) ^ 2 := by
  classical
  intro G
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  set Q := ↥(latticeBox d K) × Fin M
  set α := Fin K → Fin d × Bool
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let hit (k : Fin K) (q : Q) (w : α) : ℝ :=
    if q.2.val < η₀ q.1.val ∧ q.1.val + ∑ j : Fin k.val,
      latticeSignedBasis d (w ⟨j.val, j.isLt.trans k.isLt⟩) = (0 : Fin d → ℤ) then 1 else 0
  have hYk_sq : ∀ k : Fin K,
      (∑ V : Q → α, (∑ q : Q, hit k q (V q)) ^ 2) / (Fintype.card (Q → α) : ℝ) ≤
        (M : ℝ) + (M : ℝ) ^ 2 := fun k ↦ by
    let p_q (q : Q) : ℝ := (∑ w : α, hit k q w) / (Fintype.card α : ℝ)
    have hp0 : ∀ q : Q, 0 ≤ p_q q := fun q ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by dsimp only [hit]; split_ifs <;> positivity)
        (Nat.cast_nonneg _)
    have hsum_p : ∑ q : Q, p_q q ≤ (M : ℝ) := by
      dsimp only [p_q]
      rw [← Finset.sum_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), Finset.sum_comm]
      calc ∑ w : α, ∑ q : Q, hit k q w
          ≤ ∑ _w : α, (M : ℝ) := Finset.sum_le_sum fun w _ ↦ by
            rw [Fintype.sum_prod_type]
            set S_w : Fin d → ℤ :=
              ∑ j : Fin k.val, latticeSignedBasis d (w ⟨j.val, j.isLt.trans k.isLt⟩)
            calc ∑ x : ↥(latticeBox d K), ∑ i : Fin M, hit k (x, i) w
                ≤ ∑ x : ↥(latticeBox d K), if x.val = -S_w then (M : ℝ) else 0 :=
                  Finset.sum_le_sum fun x _ ↦ by
                    by_cases hx : x.val = -S_w
                    · rw [ite_eq_left hx]
                      calc ∑ i : Fin M, hit k (x, i) w
                          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                            dsimp only [hit]; split_ifs <;> norm_num
                        _ = (M : ℝ) := by simp
                    · rw [ite_eq_right hx]
                      refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
                      dsimp only [hit]
                      exact ite_eq_right fun ⟨_, h0⟩ ↦ hx (add_eq_zero_iff_eq_neg.mp h0)
              _ ≤ (M : ℝ) := by
                  by_cases hmem : -S_w ∈ latticeBox d K
                  · rw [Finset.sum_eq_single ⟨-S_w, hmem⟩]
                    · simp
                    · intro y _ hy
                      rw [ite_eq_right]
                      exact fun h ↦ hy (Subtype.ext h)
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  · have h0_sum : (∑ x : ↥(latticeBox d K),
                        if x.val = -S_w then (M : ℝ) else 0) = 0 :=
                      Finset.sum_eq_zero fun y _ ↦
                        ite_eq_right fun (h : y.val = -S_w) ↦ hmem (h ▸ y.property)
                    rw [h0_sum]
                    positivity
        _ = (M : ℝ) * (Fintype.card α : ℝ) := by simp [mul_comm]
    have hexp : ∑ V : Q → α, (∑ q : Q, hit k q (V q)) ^ 2 =
        ∑ q₁ : Q, ∑ q₂ : Q, ∑ V : Q → α, hit k q₁ (V q₁) * hit k q₂ (V q₂) := by
      calc _ = ∑ V : Q → α, ∑ q₁ : Q, ∑ q₂ : Q, hit k q₁ (V q₁) * hit k q₂ (V q₂) :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [sq, Finset.sum_mul_sum]
        _ = ∑ q₁ : Q, ∑ V : Q → α, ∑ q₂ : Q, hit k q₁ (V q₁) * hit k q₂ (V q₂) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hexp, Finset.sum_div]
    have hterm : ∀ q₁ : Q,
        (∑ q₂ : Q, ∑ V : Q → α, hit k q₁ (V q₁) * hit k q₂ (V q₂)) /
            (Fintype.card (Q → α) : ℝ) ≤ p_q q₁ + p_q q₁ * ∑ q₂ : Q, p_q q₂ := fun q₁ ↦ by
      rw [Finset.sum_div, Finset.mul_sum]
      calc _ ≤ ∑ q₂ : Q, ((if q₂ = q₁ then p_q q₁ else 0) + p_q q₁ * p_q q₂) :=
              Finset.sum_le_sum fun q₂ _ ↦ by
                by_cases hq : q₁ = q₂
                · subst hq
                  simp only [show ∀ V : Q → α, hit k q₁ (V q₁) * hit k q₁ (V q₁) = hit k q₁ (V q₁)
                    from fun V ↦ by dsimp only [hit]; split_ifs <;> simp, ↓reduceIte]
                  rw [avg_pi_single_gen hc (hit k q₁) q₁]
                  change p_q q₁ ≤ p_q q₁ + p_q q₁ * p_q q₁
                  nlinarith [sq_nonneg (p_q q₁)]
                · rw [avg_pi_pair_gen hc (hit k q₁) (hit k q₂) hq,
                    ite_eq_right (Ne.symm hq), zero_add]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    have hS0 : 0 ≤ ∑ q : Q, p_q q := Finset.sum_nonneg fun q _ ↦ hp0 q
    calc _ ≤ ∑ q₁ : Q, (p_q q₁ + p_q q₁ * ∑ q₂ : Q, p_q q₂) :=
            Finset.sum_le_sum fun q₁ _ ↦ hterm q₁
      _ = (∑ q : Q, p_q q) + (∑ q : Q, p_q q) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq]
      _ ≤ (M : ℝ) + (M : ℝ) ^ 2 := by nlinarith
  let e := Equiv.curry Q (Fin K) (Fin d × Bool)
  have hcs : ∀ V : Q → α, ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ q : Q, hit k q (V q)) ^ 2 ≤
      (K : ℝ)⁻¹ * ∑ k : Fin K, (∑ q : Q, hit k q (V q)) ^ 2 := fun V ↦ by
    have h1 := sq_sum_fin_le_mul_sum_sq K (fun k ↦ ∑ q : Q, hit k q (V q))
    rw [mul_pow, inv_pow]
    calc ((K : ℝ) ^ 2)⁻¹ * (∑ k : Fin K, ∑ q : Q, hit k q (V q)) ^ 2
        ≤ ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * ∑ k : Fin K, (∑ q : Q, hit k q (V q)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K : ℝ)⁻¹ * ∑ k : Fin K, (∑ q : Q, hit k q (V q)) ^ 2 := by
          field_simp [hKpos.ne']
  have hrew : ∑ W : FinMultiWalkSpace d K M, G W ^ 2 =
      ∑ V : Q → α, ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ q : Q, hit k q (V q)) ^ 2 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hrew, Fintype.card_congr e]
  calc (∑ V : Q → α, ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ q : Q, hit k q (V q)) ^ 2) /
          (Fintype.card (Q → α) : ℝ)
      ≤ (∑ V : Q → α, (K : ℝ)⁻¹ * ∑ k : Fin K, (∑ q : Q, hit k q (V q)) ^ 2) /
          (Fintype.card (Q → α) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun V _ ↦ hcs V) (Nat.cast_nonneg _)
    _ = (K : ℝ)⁻¹ * ∑ k : Fin K,
          (∑ V : Q → α, (∑ q : Q, hit k q (V q)) ^ 2) / (Fintype.card (Q → α) : ℝ) := by
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
    _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, ((M : ℝ) + (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hYk_sq k) (by positivity)
    _ = (M : ℝ) + (M : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hKpos.ne']

private lemma cesaroOrigin_le_paddedDirMultiFin {d K M T : ℕ} [NeZero d] (hK : 1 ≤ K)
    {η₀ : (Fin d → ℤ) → ℕ} (hηM : ∀ x, η₀ x ≤ M) (sleep : (Fin d → ℤ) → ℕ → ℕ)
    (p : FinDirSpace d K T × FinMultiWalkSpace d K M) :
    cesaroOrigin d K T η₀ (stackOfDir (extFinDir p.1) sleep) ≤
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ q : ↥(latticeBox d K) × Fin M,
        if q.2.val < η₀ q.1.val ∧ q.1.val + ∑ j : Fin k.val,
          latticeSignedBasis d
            (paddedDirMultiFin η₀ sleep T p (q, ⟨j.val, j.isLt.trans k.isLt⟩)) = 0
          then (1 : ℝ) else 0 := by
  classical
  let ω := stackOfDir (extFinDir p.1) sleep
  let W := paddedDirMultiFin η₀ sleep T p
  rw [cesaroOrigin_def]
  simp_rw [cesaroVisit_def]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdom_xi : ∀ x : ↥(latticeBox d K), ∀ i : Fin M,
      (if i.val < η₀ x.val ∧ K ≤ pMoveCount d η₀ ω T x.val i.val then
        (cesaroHits d K T η₀ ω x.val 0 i.val : ℝ)
      else 0) ≤
      ∑ k : Fin K,
        if i.val < η₀ x.val ∧ x.val + ∑ j : Fin k.val,
          latticeSignedBasis d (W ((x, i), ⟨j.val, j.isLt.trans k.isLt⟩)) = 0
          then (1 : ℝ) else 0 := fun x i ↦ by
    split_ifs with hc
    · have hrhs : (∑ k : Fin K,
          if i.val < η₀ x.val ∧ x.val + ∑ j : Fin k.val,
            latticeSignedBasis d (W ((x, i), ⟨j.val, j.isLt.trans k.isLt⟩)) = 0
            then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun k : Fin K ↦
            i.val < η₀ x.val ∧ x.val + ∑ j : Fin k.val,
              latticeSignedBasis d (W ((x, i), ⟨j.val, j.isLt.trans k.isLt⟩)) = 0).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      rw [cesaroHits_def, hrhs, Nat.cast_le]
      let S := (Finset.range T).filter fun s ↦
        pMovedAt d η₀ ω (pPos d η₀ ω s) s x.val i.val = true ∧
        pMoveCount d η₀ ω s x.val i.val < K ∧ pPos d η₀ ω s x.val i.val = 0
      let kOf (s : ℕ) : Fin K :=
        if hs : s ∈ S then
          ⟨pMoveCount d η₀ ω s x.val i.val, (Finset.mem_filter.mp hs).2.2.1⟩
        else ⟨0, by omega⟩
      refine Finset.card_le_card_of_injOn kOf
        (fun s hs ↦ ?_) fun s₁ hs₁ s₂ hs₂ heq ↦ ?_
      · have hs' : s ∈ S := hs
        rcases Finset.mem_filter.mp hs' with ⟨hsT, hmv, hkK, hpos0⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hc.1, ?_⟩
        have hk_val : (kOf s).val = pMoveCount d η₀ ω s x.val i.val := by
          dsimp only [kOf]; rw [dite_eq_left hs']
        have hfin_sum : ∑ j : Fin (kOf s).val,
            latticeSignedBasis d (W ((x, i), ⟨j.val, j.isLt.trans (kOf s).isLt⟩)) =
            ∑ j ∈ Finset.range (kOf s).val,
              latticeSignedBasis d (paddedDirMulti d K M η₀ sleep T
                (extFinDir p.1, extFinWalk p.2) (x.val, i.val) j) := by
          have hcongr : ∀ j : Fin (kOf s).val,
              W ((x, i), ⟨j.val, j.isLt.trans (kOf s).isLt⟩) =
                paddedDirMulti d K M η₀ sleep T
                  (extFinDir p.1, extFinWalk p.2) (x.val, i.val) j.val := fun _ ↦ rfl
          simp_rw [hcongr]
          exact Fin.sum_univ_eq_sum_range
            (fun j ↦ latticeSignedBasis d
              (paddedDirMulti d K M η₀ sleep T
                (extFinDir p.1, extFinWalk p.2) (x.val, i.val) j))
            (kOf s).val
        rw [hfin_sum, hk_val]
        have hpos_sum := pPos_eq_sum_paddedDirMulti (K := K) (M := M) (T := T)
          (extFinDir p.1, extFinWalk p.2) (Nat.le_of_lt (Finset.mem_range.mp hsT))
          x.property hc.1 i.isLt (Nat.le_of_lt hkK)
        rw [hpos0] at hpos_sum
        exact hpos_sum.symm
      · have hs₁' : s₁ ∈ S := hs₁
        have hs₂' : s₂ ∈ S := hs₂
        dsimp only [kOf] at heq
        rw [dite_eq_left hs₁', dite_eq_left hs₂'] at heq
        simp only [Fin.mk.injEq] at heq
        exact pMovedAt_unique (Finset.mem_filter.mp hs₁').2.1 (Finset.mem_filter.mp hs₂').2.1 heq
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hsum_box : ∑ x ∈ latticeBox d K, ∑ i ∈ Finset.range (η₀ x),
      (if K ≤ pMoveCount d η₀ ω T x i then (cesaroHits d K T η₀ ω x 0 i : ℝ) else 0) =
      ∑ x : ↥(latticeBox d K), ∑ i : Fin M,
        if i.val < η₀ x.val ∧ K ≤ pMoveCount d η₀ ω T x.val i.val then
          (cesaroHits d K T η₀ ω x.val 0 i.val : ℝ)
        else 0 := by
    rw [← Finset.sum_coe_sort (latticeBox d K)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsub : Finset.range (η₀ x.val) ⊆ Finset.range M := Finset.range_mono (hηM x.val)
    symm
    let g_fn : ℕ → ℝ := fun j ↦
      if j < η₀ x.val ∧ K ≤ pMoveCount d η₀ ω T x.val j then
        (cesaroHits d K T η₀ ω x.val 0 j : ℝ)
      else 0
    change (∑ i : Fin M, g_fn i.val) = _
    rw [Fin.sum_univ_eq_sum_range g_fn M,
      ← Finset.sum_subset hsub (fun j _ hj ↦ by
        have : ¬ j < η₀ x.val := mt Finset.mem_range.mpr hj; simp [g_fn, this])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [g_fn, Finset.mem_range.mp hj]
  rw [hsum_box]
  calc ∑ x : ↥(latticeBox d K), ∑ i : Fin M, _
      ≤ ∑ x : ↥(latticeBox d K), ∑ i : Fin M, ∑ k : Fin K, _ :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ hdom_xi x i
    _ = ∑ k : Fin K, ∑ q : ↥(latticeBox d K) × Fin M, _ := by
        rw [← Fintype.sum_prod_type', Finset.sum_comm]

private lemma map_resFinDir_dirStackMeasure (d K T : ℕ) [NeZero d] :
    (dirStackMeasure d).map (resFinDir (d := d) K T) =
      uniformOn (Set.univ : Set (FinDirSpace d K T)) := by
  classical
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  have hind : iIndepFun (fun q : ↥(latticeBox d (K + T ^ 2 + T)) × Fin T ↦
      fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val q.2.val) (dirStackMeasure d) := by
    have hall : iIndepFun (fun p : (Fin d → ℤ) × ℕ ↦
        fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir p.1 p.2) (dirStackMeasure d) := by
      rw [dirStackMeasure_def]
      exact iIndepFun_uncurry_infinitePi'
        (μ := fun (_ : Fin d → ℤ) (_ : ℕ) ↦ dirStepMeasure d)
        (X := fun _ _ ↦ id) (fun _ _ ↦ measurable_id)
    have hinj : Function.Injective
        (fun q : ↥(latticeBox d (K + T ^ 2 + T)) × Fin T ↦ (q.1.val, q.2.val)) := by
      rintro ⟨⟨x₁, _⟩, ⟨k₁, _⟩⟩ ⟨⟨x₂, _⟩, ⟨k₂, _⟩⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Fin.ext h.2)
    exact hall.precomp hinj
  have hmarg (q : ↥(latticeBox d (K + T ^ 2 + T)) × Fin T) :
      (dirStackMeasure d).map (fun dir ↦ dir q.1.val q.2.val) = dirStepMeasure d := by
    change (dirStackMeasure d).map ((fun s : ℕ → Fin d × Bool ↦ s q.2.val) ∘
      (fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val)) = _
    rw [← Measure.map_map (measurable_pi_apply q.2.val) (measurable_pi_apply q.1.val),
      dirStackMeasure_def, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hmeas : ∀ q : ↥(latticeBox d (K + T ^ 2 + T)) × Fin T,
      AEMeasurable (fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val q.2.val)
        (dirStackMeasure d) := fun q ↦
    ((measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)).aemeasurable
  have hpi : Measure.pi (fun _ : ↥(latticeBox d (K + T ^ 2 + T)) × Fin T ↦ dirStepMeasure d) =
      uniformOn (Set.univ : Set (FinDirSpace d K T)) := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hsing : ({f} : Set (FinDirSpace d K T)) = Set.univ.pi (fun i ↦ {f i}) := by
      ext g; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    simp only [dirStepMeasure_singleton, Finset.prod_const, Finset.card_univ]
    rw [← hsing, uniformOn_univ, Measure.count_singleton]
    simp [Fintype.card_prod, mul_comm (d : ℝ≥0∞) 2, ENNReal.inv_pow, one_div]
  change (dirStackMeasure d).map
      (fun (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
        (q : ↥(latticeBox d (K + T ^ 2 + T)) × Fin T) ↦ dir q.1.val q.2.val) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind, ← hpi]
  congr 1; funext q; exact hmarg q

private lemma integral_dir_cesaroOrigin_sq_le {d K M T : ℕ} [NeZero d] (hK : 1 ≤ K)
    {η₀ : (Fin d → ℤ) → ℕ} (hηM : ∀ x, η₀ x ≤ M) (sleep : (Fin d → ℤ) → ℕ → ℕ) :
    ∫ dir, cesaroOrigin d K T η₀ (stackOfDir dir sleep) ^ 2 ∂dirStackMeasure d ≤
      (M : ℝ) + (M : ℝ) ^ 2 := by
  classical
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  have hres_m : Measurable (resFinDir (d := d) K T) :=
    Measurable.of_eval fun q ↦ (measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)
  have hEq : ∀ dir : (Fin d → ℤ) → ℕ → Fin d × Bool,
      cesaroOrigin d K T η₀ (stackOfDir dir sleep) =
        cesaroOrigin d K T η₀ (stackOfDir (extFinDir (resFinDir K T dir)) sleep) := fun dir ↦ by
    have hbox := pPos_eq_of_eq_on_box (d := d) (R := K) (T := T)
      (η₁ := η₀) (η₂ := η₀) (ω₁ := stackOfDir dir sleep)
      (ω₂ := stackOfDir (extFinDir (resFinDir K T dir)) sleep)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) fun y hy j hj ↦ by
        have hjT : j < T := lt_of_lt_of_le hj (syncMoveOdom_le d η₀ _ T y)
        simp only [stackOfDir_move, extFinDir, resFinDir, hy, hjT, ↓reduceDIte]
    have hmv_eq : ∀ s < T, ∀ x ∈ latticeBox d K, ∀ i,
        pMovedAt d η₀ (stackOfDir dir sleep)
          (pPos d η₀ (stackOfDir dir sleep) s) s x i =
        pMovedAt d η₀ (stackOfDir (extFinDir (resFinDir K T dir)) sleep)
          (pPos d η₀ (stackOfDir (extFinDir (resFinDir K T dir)) sleep) s) s x i :=
      fun s hs x hx i ↦ by
        have hc1 := (hbox s hs.le x (latticeBox_mono (by omega) hx) i).2
        have hc2 := (hbox (s + 1) hs x (latticeBox_mono (by omega) hx) i).2
        rw [pMoveCount_succ, pMoveCount_succ, hc1] at hc2
        have hb : (if pMovedAt d η₀ (stackOfDir dir sleep)
              (pPos d η₀ (stackOfDir dir sleep) s) s x i = true then 1 else 0) =
            (if pMovedAt d η₀ (stackOfDir (extFinDir (resFinDir K T dir)) sleep)
              (pPos d η₀ (stackOfDir (extFinDir (resFinDir K T dir)) sleep) s) s x i = true
              then 1 else 0) := Nat.add_left_cancel hc2
        generalize pMovedAt d η₀ (stackOfDir dir sleep)
          (pPos d η₀ (stackOfDir dir sleep) s) s x i = b₁ at hb ⊢
        generalize pMovedAt d η₀ (stackOfDir (extFinDir (resFinDir K T dir)) sleep)
          (pPos d η₀ (stackOfDir (extFinDir (resFinDir K T dir)) sleep) s) s x i = b₂ at hb ⊢
        cases b₁ <;> cases b₂ <;> simp at hb ⊢
    rw [cesaroOrigin_def, cesaroOrigin_def]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [cesaroVisit_def, cesaroVisit_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hbox T le_rfl x (by simpa using hx) i).2]
    split_ifs
    · congr 1
      rw [cesaroHits_def, cesaroHits_def]
      congr 1; ext s
      simp only [Finset.mem_filter]
      refine and_congr_right fun hsT ↦ ?_
      have hs_lt := Finset.mem_range.mp hsT
      rw [hmv_eq s hs_lt x hx i,
        (hbox s hs_lt.le x (latticeBox_mono (by omega) hx) i).2,
        (hbox s hs_lt.le x (latticeBox_mono (by omega) hx) i).1]
    · rfl
  let f : FinDirSpace d K T → ℝ :=
    fun D ↦ cesaroOrigin d K T η₀ (stackOfDir (extFinDir D) sleep) ^ 2
  have hIntEq : (∫ dir, cesaroOrigin d K T η₀ (stackOfDir dir sleep) ^ 2 ∂dirStackMeasure d) =
      ∫ dir, f (resFinDir K T dir) ∂dirStackMeasure d :=
    integral_congr_ae (Eventually.of_forall fun dir ↦ by dsimp only [f]; rw [hEq dir])
  have hunif : ∫ D, f D ∂uniformOn (Set.univ : Set (FinDirSpace d K T)) =
      (∑ D : FinDirSpace d K T, f D) / (Fintype.card (FinDirSpace d K T) : ℝ) := by
    have h1 : uniformOn (Set.univ : Set (FinDirSpace d K T)) =
        (Fintype.card (FinDirSpace d K T) : ℝ≥0∞)⁻¹ • Measure.count := by
      refine Measure.ext fun s _ ↦ ?_
      rw [uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
    rw [h1, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, div_eq_inv_mul]
  rw [hIntEq, ← integral_map hres_m.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    map_resFinDir_dirStackMeasure d K T, hunif]
  let G : FinMultiWalkSpace d K M → ℝ := fun W ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
    ∑ q : ↥(latticeBox d K) × Fin M,
      if q.2.val < η₀ q.1.val ∧ q.1.val + ∑ j : Fin k.val,
        latticeSignedBasis d (W (q, ⟨j.val, j.isLt.trans k.isLt⟩)) = 0 then (1 : ℝ) else 0
  have hdom_avg : (∑ D : FinDirSpace d K T, f D) / (Fintype.card (FinDirSpace d K T) : ℝ) ≤
      (∑ W : FinMultiWalkSpace d K M, G W ^ 2) /
        (Fintype.card (FinMultiWalkSpace d K M) : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)]
    calc (∑ D : FinDirSpace d K T, f D) * (Fintype.card (FinMultiWalkSpace d K M) : ℝ)
        = ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M, f p.1 := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M,
            G (paddedDirMultiFin η₀ sleep T p) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦
            pow_le_pow_left₀ (cesaroOrigin_nonneg d K T η₀ _)
              (cesaroOrigin_le_paddedDirMultiFin hK hηM sleep p) 2
      _ = ∑ p : FinDirSpace d K T × FinMultiWalkSpace d K M, G p.2 ^ 2 :=
          sum_paddedDirMultiFin_eq η₀ sleep (fun W ↦ G W ^ 2)
      _ = (∑ W : FinMultiWalkSpace d K M, G W ^ 2) * (Fintype.card (FinDirSpace d K T) : ℝ) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact hdom_avg.trans (avg_finMultiWalk_sq_le hK)

/-- Uniform second-moment upper bound `𝔼[I_{K, T}^2] ≤ M + M^2` for `cesaroOrigin` under
`arwStackMeasure (latticeNeighbors d) lam` for any `η₀ ≤ M` and `1 ≤ K`. -/
theorem integral_cesaroOrigin_sq_le_of_le (d : ℕ) [NeZero d] (lam : ℝ) {K M T : ℕ}
    (hK : 1 ≤ K) {η₀ : (Fin d → ℤ) → ℕ} (hηM : ∀ x, η₀ x ≤ M) :
    ∫ ω, cesaroOrigin d K T η₀ ω ^ 2 ∂arwStackMeasure (latticeNeighbors d) lam ≤
      (M : ℝ) + (M : ℝ) ^ 2 := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let μ_dir := dirStackMeasure d
  let μ_sl := sleepStackMeasure (Fin d → ℤ) lam
  let F : ARWStack (Fin d → ℤ) → ℝ := fun ω ↦ cesaroOrigin d K T η₀ ω ^ 2
  have hF_meas : Measurable F :=
    ((measurable_cesaroOrigin_prod d K T).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  have hC : ∀ ω, |F ω| ≤ ((M * (latticeBox d K).card : ℕ) : ℝ) ^ 2 := fun ω ↦ by
    dsimp only [F]
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (cesaroOrigin_nonneg d K T η₀ ω) ?_ 2
    rw [cesaroOrigin_def]
    calc ∑ x ∈ latticeBox d K, cesaroVisit d K T η₀ ω x 0
        ≤ ∑ x ∈ latticeBox d K, (η₀ x : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ cesaroVisit_le_eval hK η₀ ω x 0
      _ ≤ ∑ _x ∈ latticeBox d K, (M : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ Nat.cast_le.mpr (hηM x)
      _ = ((M * (latticeBox d K).card : ℕ) : ℝ) := by simp [mul_comm]
  have hF_int : Integrable (fun p : ((Fin d → ℤ) → ℕ → Fin d × Bool) ×
      ((Fin d → ℤ) → ℕ → ℕ) ↦ F (stackOfDir p.1 p.2)) (μ_dir.prod μ_sl) :=
    Integrable.of_bound (hF_meas.comp (measurable_stackOfDir d)).aestronglyMeasurable
      (((M * (latticeBox d K).card : ℕ) : ℝ) ^ 2)
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC (stackOfDir p.1 p.2))
  rw [show arwStackMeasure (latticeNeighbors d) lam =
        (μ_dir.prod μ_sl).map (fun p ↦ stackOfDir p.1 p.2) from
      (map_stackOfDir_eq_arwStackMeasure d lam).symm,
    integral_map (measurable_stackOfDir d).aemeasurable hF_meas.aestronglyMeasurable,
    integral_prod_symm _ hF_int]
  calc ∫ sl, (∫ dir, F (stackOfDir dir sl) ∂μ_dir) ∂μ_sl
      ≤ ∫ _sl, ((M : ℝ) + (M : ℝ) ^ 2) ∂μ_sl :=
        integral_mono hF_int.integral_prod_right (integrable_const _)
          fun sl ↦ integral_dir_cesaroOrigin_sq_le hK hηM sl
    _ = (M : ℝ) + (M : ℝ) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end MultiParticleInvolution

/-! ### 2. Mass-Transport Synthesis and Truncation Removal -/

section MassTransportAndTruncation

private lemma le_min_add_sq_div {u A : ℝ} (hu : 0 ≤ u) (hA : 0 < A) :
    u ≤ min u A + u ^ 2 / A := by
  rcases le_or_gt u A with h | h
  · rw [min_eq_left h]; linarith [div_nonneg (sq_nonneg u) hA.le]
  · rw [min_eq_right h.le]
    have h1 : u ≤ u ^ 2 / A := (le_div_iff₀ hA).mpr (by nlinarith)
    linarith

private lemma integral_terminalSleepInd_ge_of_bdd {d : ℕ} [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} [IsProbabilityMeasure ν]
    (hshift : IsLatticeShiftInvariant d ν) {M : ℕ} (hM : ∀ᵐ η ∂ν, ∀ x, η x ≤ M)
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) :
    ∫ η, (η 0 : ℝ) ∂ν ≤
      ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let μ := arwStackMeasure (latticeNeighbors d) lam
  let P := ν.prod μ
  have hM_P : ∀ᵐ q ∂P, ∀ x, q.1 x ≤ M :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hM
  have hω_P : ∀ᵐ q ∂P, ∀ z k, q.2.move z k ∈ latticeNeighbors d z :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
  have hη0_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ (q.1 0 : ℝ)) P :=
    (integrable_const (M : ℝ)).mono'
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        ((measurable_pi_apply 0).comp measurable_fst)).aestronglyMeasurable
      (hM_P.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hq 0)
  have hts_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (terminalSleepInd d q.1 q.2 0 : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono'
      (Measurable.of_discrete.comp (measurable_terminalSleepInd 0)).aestronglyMeasurable
      (by filter_upwards [hω_P, hfix] with q hω hfq
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq 0)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let A : ℝ := 3 * ((M : ℝ) + (M : ℝ) ^ 2 + 1) / ε
  have hA_pos : 0 < A := by positivity
  have hMA_lt : ((M : ℝ) + (M : ℝ) ^ 2) / A < ε / 3 := by
    dsimp only [A]
    have hnum : 0 < (M : ℝ) + (M : ℝ) ^ 2 + 1 := by positivity
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let minOdom (K : ℕ) (q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) : ℝ :=
    min (((infiniteMoveOdometer d q.1 q.2 0).toNat : ℝ) / (K : ℝ)) A
  have hmin_meas (K : ℕ) : Measurable (minOdom K) :=
    (((Measurable.of_discrete (f := fun m : ℕ∞ ↦ (m.toNat : ℝ))).comp
      (measurable_infiniteMoveOdometer 0)).div_const (K : ℝ)).min measurable_const
  have hmin_tendsto : Tendsto (fun K : ℕ ↦ ∫ q, minOdom K q ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _q, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ A)
      (fun K ↦ (hmin_meas K).aestronglyMeasurable) (integrable_const A)
      (fun K ↦ Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (le_min (by positivity) hA_pos.le)]; exact min_le_right _ _)
      (Eventually.of_forall fun q ↦ ?_)
    have hdiv0 : Tendsto (fun K : ℕ ↦ ((infiniteMoveOdometer d q.1 q.2 0).toNat : ℝ) / (K : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h0 : min (0 : ℝ) A = 0 := min_eq_left hA_pos.le
    rw [← h0]
    exact hdiv0.min (tendsto_const_nhds (x := A))
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hmin_tendsto (ε / 3) (by positivity)
  let K : ℕ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left 1 K₀
  have hmin_K_lt : ∫ q, minOdom K q ∂P < ε / 3 := by
    have hdist := hK₀ K (le_max_right 1 K₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      le_min (by positivity) hA_pos.le)] at hdist
    exact hdist
  have hIKT_lt : ∀ T ≥ K, ∫ q, cesaroOrigin d K T q.1 q.2 ∂P < 2 * ε / 3 := fun T _ ↦ by
    have hIK_int : Integrable (fun q ↦ cesaroOrigin d K T q.1 q.2) P :=
      (integrable_const ((M * (latticeBox d K).card : ℕ) : ℝ)).mono'
        (measurable_cesaroOrigin_prod d K T).aestronglyMeasurable
        (hM_P.mono fun q hq ↦ by
          rw [Real.norm_of_nonneg (cesaroOrigin_nonneg d K T q.1 q.2), cesaroOrigin_def]
          calc ∑ x ∈ latticeBox d K, cesaroVisit d K T q.1 q.2 x 0
              ≤ ∑ _x ∈ latticeBox d K, (M : ℝ) := Finset.sum_le_sum fun x _ ↦
                (cesaroVisit_le_eval hK1 q.1 q.2 x 0).trans (Nat.cast_le.mpr (hq x))
            _ = _ := by simp [mul_comm])
    have hIK_sq_int : Integrable (fun q ↦ cesaroOrigin d K T q.1 q.2 ^ 2) P :=
      (integrable_const (((M * (latticeBox d K).card : ℕ) : ℝ) ^ 2)).mono'
        ((measurable_cesaroOrigin_prod d K T).pow_const 2).aestronglyMeasurable
        (hM_P.mono fun q hq ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (cesaroOrigin_nonneg d K T q.1 q.2) ?_ 2
          rw [cesaroOrigin_def]
          calc ∑ x ∈ latticeBox d K, cesaroVisit d K T q.1 q.2 x 0
              ≤ ∑ _x ∈ latticeBox d K, (M : ℝ) := Finset.sum_le_sum fun x _ ↦
                (cesaroVisit_le_eval hK1 q.1 q.2 x 0).trans (Nat.cast_le.mpr (hq x))
            _ = _ := by simp [mul_comm])
    have hsq_le : ∫ q, cesaroOrigin d K T q.1 q.2 ^ 2 ∂P ≤ (M : ℝ) + (M : ℝ) ^ 2 := by
      rw [integral_prod _ hIK_sq_int]
      calc ∫ η, (∫ ω, cesaroOrigin d K T η ω ^ 2 ∂μ) ∂ν
          ≤ ∫ _η, ((M : ℝ) + (M : ℝ) ^ 2) ∂ν :=
            integral_mono_ae hIK_sq_int.integral_prod_left (integrable_const _)
              (hM.mono fun η hη ↦ integral_cesaroOrigin_sq_le_of_le d lam hK1 hη)
        _ = (M : ℝ) + (M : ℝ) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hpt : ∀ᵐ q ∂P, cesaroOrigin d K T q.1 q.2 ≤
        minOdom K q + cesaroOrigin d K T q.1 q.2 ^ 2 / A := by
      filter_upwards [hω_P, hfix] with q hω hfq
      refine (le_min_add_sq_div (cesaroOrigin_nonneg d K T q.1 q.2) hA_pos).trans ?_
      have hmin_le : min (cesaroOrigin d K T q.1 q.2) A ≤ minOdom K q :=
        min_le_min_right A (cesaroOrigin_le_odom_div hK1 hω hfq)
      linarith
    have hmin_int : Integrable (minOdom K) P :=
      (integrable_const A).mono' (hmin_meas K).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_of_nonneg (le_min (by positivity) hA_pos.le)]; exact min_le_right _ _)
    calc ∫ q, cesaroOrigin d K T q.1 q.2 ∂P
        ≤ ∫ q, (minOdom K q + cesaroOrigin d K T q.1 q.2 ^ 2 / A) ∂P :=
          integral_mono_ae hIK_int (hmin_int.add (hIK_sq_int.div_const A)) hpt
      _ = (∫ q, minOdom K q ∂P) + (∫ q, cesaroOrigin d K T q.1 q.2 ^ 2 ∂P) / A := by
          rw [integral_add hmin_int (hIK_sq_int.div_const A), integral_div]
      _ ≤ (∫ q, minOdom K q ∂P) + ((M : ℝ) + (M : ℝ) ^ 2) / A := by
          linarith [div_le_div_of_nonneg_right hsq_le hA_pos.le]
      _ < 2 * ε / 3 := by linarith
  let gRem (T : ℕ) (q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) : ℝ :=
    max 0 ((∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ)) -
      (terminalSleepInd d q.1 q.2 0 : ℝ))
  have hgRem_meas (T : ℕ) : Measurable (gRem T) :=
    measurable_const.max ((Finset.measurable_sum _ fun x _ ↦
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_pMass_prod d T x 0)).sub
      (Measurable.of_discrete.comp (measurable_terminalSleepInd 0)))
  have hgRem_tendsto : Tendsto (fun T : ℕ ↦ ∫ q, gRem T q ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _q, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ((M * (latticeBox d K).card : ℕ) : ℝ))
      (fun T ↦ (hgRem_meas T).aestronglyMeasurable) (integrable_const _)
      (fun T ↦ hM_P.mono fun q hq ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (le_max_left 0 _)]
      refine max_le (by positivity) ?_
      have h1 : ∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ) ≤
          ((M * (latticeBox d K).card : ℕ) : ℝ) := by
        calc ∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ)
            ≤ ∑ _x ∈ latticeBox d K, (M : ℝ) := Finset.sum_le_sum fun x _ ↦
              Nat.cast_le.mpr ((pMass_le_eval d T q.1 q.2 x 0).trans (hq x))
          _ = _ := by simp [mul_comm]
      have h2 : (0 : ℝ) ≤ (terminalSleepInd d q.1 q.2 0 : ℝ) := Nat.cast_nonneg _
      linarith
    · filter_upwards [hω_P, hfix] with q hω hfq
      rcases particleCount_syncConfig_eventually_eq hω hfq 0 with ⟨T₀, hT₀⟩
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (max K T₀)).mono fun T hT ↦ ?_)
      dsimp only [gRem]
      have hle := sum_pMass_le_particleCount (K := K) (T := T) (η₀ := q.1) hω
      rw [(hT₀ T (le_trans (le_max_right K T₀) hT)).1] at hle
      have hle_r : ∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ) ≤
          (terminalSleepInd d q.1 q.2 0 : ℝ) := by exact_mod_cast hle
      symm; exact max_eq_left (by linarith)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hgRem_tendsto (ε / 3) (by positivity)
  let T : ℕ := max K T₁
  have hKT : K ≤ T := le_max_left K T₁
  have hgRem_T_lt : ∫ q, gRem T q ∂P < ε / 3 := by
    have hdist := hT₁ T (le_max_right K T₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ le_max_left 0 _)] at hdist
    exact hdist
  have hpMass_int (x y : Fin d → ℤ) :
      Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
        (pMass d T q.1 q.2 x y : ℝ)) P :=
    (integrable_const (M : ℝ)).mono'
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_pMass_prod d T x y)).aestronglyMeasurable
      (hM_P.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr ((pMass_le_eval d T q.1 q.2 x y).trans (hq x)))
  have hces_int (x y : Fin d → ℤ) :
      Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
        cesaroVisit d K T q.1 q.2 x y) P :=
    (integrable_const (M : ℝ)).mono'
      (measurable_cesaroVisit_prod d K T x y).aestronglyMeasurable
      (hM_P.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (cesaroVisit_nonneg d K T q.1 q.2 x y)]
        exact (cesaroVisit_le_eval hK1 q.1 q.2 x y).trans (Nat.cast_le.mpr (hq x)))
  have hpart_pt : ∀ q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ),
      (q.1 0 : ℝ) ≤ (∑ y ∈ latticeBox d K, (pMass d T q.1 q.2 0 y : ℝ)) +
        ∑ y ∈ latticeBox d K, cesaroVisit d K T q.1 q.2 0 y := fun q ↦ by
    classical
    rw [← sum_cesaroVisit_box_eq hK1 q.1 q.2]
    let S_in := (Finset.range (q.1 0)).filter fun i ↦ pPos d q.1 q.2 T 0 i ∈ latticeBox d K
    let S_out := (Finset.range (q.1 0)).filter fun i ↦ K ≤ pMoveCount d q.1 q.2 T 0 i
    have hfib : ∑ y ∈ latticeBox d K, (pMass d T q.1 q.2 0 y : ℝ) = (S_in.card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1
      have h1 := Finset.card_eq_sum_card_fiberwise (s := S_in) (t := latticeBox d K)
        (f := fun i ↦ pPos d q.1 q.2 T 0 i) fun i hi ↦
          Finset.mem_coe.mpr (Finset.mem_filter.mp hi).2
      rw [h1]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [pMass_def]; congr 1; ext i
      simp only [S_in, Finset.mem_filter]
      exact ⟨fun ⟨hi, he⟩ ↦ ⟨⟨hi, he ▸ hy⟩, he⟩, fun ⟨⟨hi, _⟩, he⟩ ↦ ⟨hi, he⟩⟩
    rw [hfib, ← Nat.cast_add]; refine Nat.cast_le.mpr ?_
    calc q.1 0 = (Finset.range (q.1 0)).card := (Finset.card_range _).symm
      _ ≤ (S_in ∪ S_out).card := Finset.card_le_card fun i hi ↦ by
          by_cases hin : pPos d q.1 q.2 T 0 i ∈ latticeBox d K
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hin⟩)
          · apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨hi, ?_⟩
            rw [mem_latticeBox_iff] at hin; push Not at hin
            have hle := siteInfNorm_pPos_sub_le d q.1 q.2 T 0 i
            rw [sub_zero] at hle; omega
      _ ≤ S_in.card + S_out.card := Finset.card_union_le _ _
  have hshift_pMass (y : Fin d → ℤ) :
      ∫ q, (pMass d T q.1 q.2 0 y : ℝ) ∂P = ∫ q, (pMass d T q.1 q.2 (-y) 0 : ℝ) ∂P := by
    have hmp := measurePreserving_arwProdShift hshift lam (-y)
    have h1 := integral_map_of_stronglyMeasurable (μ := P) hmp.measurable
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_pMass_prod d T 0 y)).stronglyMeasurable
    change ∫ q, (pMass d T q.1 q.2 0 y : ℝ) ∂P.map (arwProdShift (-y)) =
      ∫ q, (pMass d T (arwProdShift (-y) q).1 (arwProdShift (-y) q).2 0 y : ℝ) ∂P at h1
    rw [hmp.map_eq] at h1; rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun ⟨η, ω⟩ ↦ by
      dsimp only; rw [arwProdShift_apply, pMass_shift, zero_add, add_neg_cancel])
  have hshift_ces (y : Fin d → ℤ) :
      ∫ q, cesaroVisit d K T q.1 q.2 0 y ∂P = ∫ q, cesaroVisit d K T q.1 q.2 (-y) 0 ∂P := by
    have hmp := measurePreserving_arwProdShift hshift lam (-y)
    have h1 := integral_map_of_stronglyMeasurable (μ := P) hmp.measurable
      (measurable_cesaroVisit_prod d K T 0 y).stronglyMeasurable
    change ∫ q, cesaroVisit d K T q.1 q.2 0 y ∂P.map (arwProdShift (-y)) =
      ∫ q, cesaroVisit d K T (arwProdShift (-y) q).1 (arwProdShift (-y) q).2 0 y ∂P at h1
    rw [hmp.map_eq] at h1; rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun ⟨η, ω⟩ ↦ by
      dsimp only; rw [arwProdShift_apply, cesaroVisit_shift, zero_add, add_neg_cancel])
  have hreidx_pMass : ∑ y ∈ latticeBox d K, ∫ q, (pMass d T q.1 q.2 0 y : ℝ) ∂P =
      ∫ q, (∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ)) ∂P := by
    simp_rw [hshift_pMass]
    rw [integral_finsetSum _ fun x _ ↦ hpMass_int x 0]
    exact Finset.sum_nbij (fun y ↦ -y)
      (fun y hy ↦ by rw [mem_latticeBox_iff] at hy ⊢; simpa using hy)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun x hx ↦ ⟨-x, by rw [Finset.mem_coe, mem_latticeBox_iff] at hx ⊢; simpa using hx,
        neg_neg x⟩) (fun _ _ ↦ rfl)
  have hreidx_ces : ∑ y ∈ latticeBox d K, ∫ q, cesaroVisit d K T q.1 q.2 0 y ∂P =
      ∫ q, cesaroOrigin d K T q.1 q.2 ∂P := by
    simp_rw [hshift_ces, cesaroOrigin_def]
    rw [integral_finsetSum _ fun x _ ↦ hces_int x 0]
    exact Finset.sum_nbij (fun y ↦ -y)
      (fun y hy ↦ by rw [mem_latticeBox_iff] at hy ⊢; simpa using hy)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun x hx ↦ ⟨-x, by rw [Finset.mem_coe, mem_latticeBox_iff] at hx ⊢; simpa using hx,
        neg_neg x⟩) (fun _ _ ↦ rfl)
  have hinit_eq : ∫ η, (η 0 : ℝ) ∂ν = ∫ q, (q.1 0 : ℝ) ∂P := by
    rw [integral_prod _ hη0_int]; simp [integral_const]
  have hgRem_int : Integrable (gRem T) P :=
    (integrable_const ((M * (latticeBox d K).card : ℕ) : ℝ)).mono'
      (hgRem_meas T).aestronglyMeasurable
      (hM_P.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (le_max_left 0 _)]
        refine max_le (by positivity) ?_
        have h1 : ∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ) ≤
            ((M * (latticeBox d K).card : ℕ) : ℝ) := by
          calc ∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ)
              ≤ ∑ _x ∈ latticeBox d K, (M : ℝ) := Finset.sum_le_sum fun x _ ↦
                Nat.cast_le.mpr ((pMass_le_eval d T q.1 q.2 x 0).trans (hq x))
            _ = _ := by simp [mul_comm]
        have h2 : (0 : ℝ) ≤ (terminalSleepInd d q.1 q.2 0 : ℝ) := Nat.cast_nonneg _
        linarith)
  have hsum_le_ts : ∫ q, (∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ)) ∂P ≤
      (∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P) + ∫ q, gRem T q ∂P := by
    rw [← integral_add hts_int hgRem_int]
    refine integral_mono (integrable_finsetSum _ fun x _ ↦ hpMass_int x 0)
      (hts_int.add hgRem_int) fun q ↦ ?_
    dsimp only [gRem]
    linarith [le_max_right (0 : ℝ)
      ((∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ)) -
        (terminalSleepInd d q.1 q.2 0 : ℝ))]
  have hmain_le : ∫ η, (η 0 : ℝ) ∂ν ≤
      (∫ q, (∑ x ∈ latticeBox d K, (pMass d T q.1 q.2 x 0 : ℝ)) ∂P) +
        ∫ q, cesaroOrigin d K T q.1 q.2 ∂P := by
    rw [hinit_eq, ← hreidx_pMass, ← hreidx_ces,
      ← integral_finsetSum _ fun y _ ↦ hpMass_int 0 y,
      ← integral_finsetSum _ fun y _ ↦ hces_int 0 y,
      ← integral_add (integrable_finsetSum _ fun y _ ↦ hpMass_int 0 y)
        (integrable_finsetSum _ fun y _ ↦ hces_int 0 y)]
    exact integral_mono hη0_int
      ((integrable_finsetSum _ fun y _ ↦ hpMass_int 0 y).add
        (integrable_finsetSum _ fun y _ ↦ hces_int 0 y)) hpart_pt
  linarith [hIKT_lt T hKT]

/-- **Mass conservation under local fixation in all dimensions (`d ≥ 1`)**: for any
`ℤ^d`-shift-invariant integrable initial law `ν`, if `FixatesLocally` holds almost surely under
`ν.prod (arwStackMeasure (latticeNeighbors d) lam)`, then
`∫ η, (η 0 : ℝ) ∂ν ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂(ν.prod ℙ_λ)`. -/
theorem integral_terminalSleepInd_ge_of_shiftInvariant_fixatesLocally (d : ℕ) [NeZero d]
    (lam : ℝ) {ν : Measure ((Fin d → ℤ) → ℕ)} [IsProbabilityMeasure ν]
    (hshift : IsLatticeShiftInvariant d ν) (h_int : Integrable (fun η ↦ (η 0 : ℝ)) ν)
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) :
    ∫ η, (η 0 : ℝ) ∂ν ≤
      ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let μ := arwStackMeasure (latticeNeighbors d) lam
  let P := ν.prod μ
  let trunc (M : ℕ) (η : (Fin d → ℤ) → ℕ) : (Fin d → ℤ) → ℕ := fun x ↦ min (η x) M
  have htrunc_m (M : ℕ) : Measurable (trunc M) :=
    measurable_pi_iff.mpr fun x ↦
      (Measurable.of_discrete (f := fun n : ℕ ↦ min n M)).comp (measurable_pi_apply x)
  let νM (M : ℕ) : Measure ((Fin d → ℤ) → ℕ) := ν.map (trunc M)
  have _ (M : ℕ) : IsProbabilityMeasure (νM M) :=
    ⟨by dsimp only [νM]; rw [Measure.map_apply (htrunc_m M) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hνM_shift (M : ℕ) : IsLatticeShiftInvariant d (νM M) := fun h ↦ by
    refine ⟨measurable_latticeShift h, ?_⟩
    dsimp only [νM]
    rw [Measure.map_map (measurable_latticeShift h) (htrunc_m M),
      show latticeShift h ∘ trunc M = trunc M ∘ latticeShift h from rfl,
      ← Measure.map_map (htrunc_m M) (measurable_latticeShift h), (hshift h).map_eq]
  have hνM_bdd (M : ℕ) : ∀ᵐ η ∂νM M, ∀ x, η x ≤ M := by
    have hsub : {η : (Fin d → ℤ) → ℕ | ∀ x, trunc M η x ≤ M} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ _ ↦ min_le_right _ _
    have hm_set : MeasurableSet {η : (Fin d → ℤ) → ℕ | ∀ x, η x ≤ M} := by
      rw [show {η : (Fin d → ℤ) → ℕ | ∀ x, η x ≤ M} =
          ⋂ x, (fun η : (Fin d → ℤ) → ℕ ↦ η x) ⁻¹' {n : ℕ | n ≤ M} by ext; simp]
      exact MeasurableSet.iInter fun x ↦ measurable_pi_apply x MeasurableSet.of_discrete
    rw [ae_iff]
    change (ν.map (trunc M)) {η : (Fin d → ℤ) → ℕ | ∀ x, η x ≤ M}ᶜ = 0
    rw [Measure.map_apply (htrunc_m M) hm_set.compl]
    change ν {η | ∀ x, trunc M η x ≤ M}ᶜ = 0
    rw [hsub, Set.compl_univ, measure_empty]
  have hνM_fix (M : ℕ) : ∀ᵐ q ∂(νM M).prod μ, FixatesLocally d q.1 q.2 := by
    have hm_map : ((νM M).prod μ) = P.map (Prod.map (trunc M) id) := by
      dsimp only [νM, P]
      rw [← Measure.map_prod_map ν μ (htrunc_m M) measurable_id, Measure.map_id]
    rw [hm_map, ae_map_iff ((htrunc_m M).prodMap measurable_id).aemeasurable
      (measurableSet_fixatesLocally d)]
    filter_upwards [hfix] with q hfq
    exact hfq.anti (fun x ↦ min_le_left (q.1 x) M)
  have hle_M (M : ℕ) : ∫ η, min (η 0 : ℝ) (M : ℝ) ∂ν ≤
      ∫ q, (terminalSleepInd d (trunc M q.1) q.2 0 : ℝ) ∂P := by
    have h1 := integral_terminalSleepInd_ge_of_bdd lam (hνM_shift M) (hνM_bdd M) (hνM_fix M)
    have hLHS : ∫ η, (η 0 : ℝ) ∂νM M = ∫ η, min (η 0 : ℝ) (M : ℝ) ∂ν := by
      let f0 : ((Fin d → ℤ) → ℕ) → ℝ := fun η ↦ (η 0 : ℝ)
      have hf0_m : Measurable f0 :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_pi_apply 0)
      change ∫ η, f0 η ∂ν.map (trunc M) = _
      rw [integral_map (htrunc_m M).aemeasurable hf0_m.aestronglyMeasurable]
      simp [f0, trunc]
    have hRHS : ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂(νM M).prod μ =
        ∫ q, (terminalSleepInd d (trunc M q.1) q.2 0 : ℝ) ∂P := by
      have hm_map : ((νM M).prod μ) = P.map (Prod.map (trunc M) id) := by
        dsimp only [νM, P]
        rw [← Measure.map_prod_map ν μ (htrunc_m M) measurable_id, Measure.map_id]
      let f_ts : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → ℝ :=
        fun q ↦ (terminalSleepInd d q.1 q.2 0 : ℝ)
      have hf_ts_m : Measurable f_ts :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_terminalSleepInd 0)
      rw [hm_map]
      exact integral_map ((htrunc_m M).prodMap measurable_id).aemeasurable
        hf_ts_m.aestronglyMeasurable
    rwa [hLHS, hRHS] at h1
  have hLHS_lim : Tendsto (fun M : ℕ ↦ ∫ η, min (η 0 : ℝ) (M : ℝ) ∂ν) atTop
      (𝓝 (∫ η, (η 0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun η ↦ (η 0 : ℝ))
      (fun M ↦ ((Measurable.of_discrete (f := fun n : ℕ ↦ min (n : ℝ) (M : ℝ))).comp
        (measurable_pi_apply 0)).aestronglyMeasurable) h_int
      (fun M ↦ Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        exact min_le_left _ _)
      (Eventually.of_forall fun η ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop (η 0)).mono fun M hM ↦
          (min_eq_left (Nat.cast_le.mpr hM : (η 0 : ℝ) ≤ (M : ℝ))).symm))
  have hω_P : ∀ᵐ q ∂P, ∀ z k, q.2.move z k ∈ latticeNeighbors d z :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
  have hRHS_lim : Tendsto (fun M : ℕ ↦ ∫ q, (terminalSleepInd d (trunc M q.1) q.2 0 : ℝ) ∂P) atTop
      (𝓝 (∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun M ↦ (Measurable.of_discrete.comp
        ((measurable_terminalSleepInd 0).comp
          ((htrunc_m M).prodMap measurable_id))).aestronglyMeasurable)
      (integrable_const 1)
      (fun M ↦ by
        filter_upwards [hω_P, hfix] with q hω hfq
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω
          (hfq.anti (fun x ↦ min_le_left (q.1 x) M)) 0) ?_
    filter_upwards [hfix] with q hfq
    let S : Finset (Fin d → ℤ) := insert 0 (latticeNeighbors d 0)
    have hex : ∀ z : Fin d → ℤ, ∃ Nz : ℕ,
        leastActionFlatOdometer (latticeBox d Nz) (initConfig q.1) q.2 z =
          infiniteFlatOdometer d q.1 q.2 z := fun z ↦ by
      rcases exists_leastActionFlatOdometer_eq_of_lt_top
        ((infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top q.1 q.2 z).mp (hfq z)) with
        ⟨Nz, hNz⟩
      exact ⟨Nz, hNz Nz le_rfl⟩
    choose Nz hNz using hex
    let N₀ : ℕ := S.sup Nz
    let M₀ : ℕ := (latticeBox d N₀).sup q.1
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
    have hrestr : restrictConfig (latticeBox d N₀) (initConfig (trunc M q.1)) =
        restrictConfig (latticeBox d N₀) (initConfig q.1) := by
      ext y; by_cases hy : y ∈ latticeBox d N₀
      · have hle : q.1 y ≤ M := le_trans (Finset.le_sup (f := q.1) hy) hM
        simp [restrictConfig_apply, hy, trunc, min_eq_left hle]
      · simp [restrictConfig_apply, hy]
    have hfl_eq : ∀ z ∈ S, infiniteFlatOdometer d (trunc M q.1) q.2 z =
        infiniteFlatOdometer d q.1 q.2 z := fun z hz ↦ by
      apply le_antisymm
      · exact infiniteFlatOdometer_mono (fun x ↦ min_le_left (q.1 x) M) q.2 z
      · have hsub : latticeBox d (Nz z) ⊆ latticeBox d N₀ :=
          latticeBox_mono (Finset.le_sup (f := Nz) hz)
        calc infiniteFlatOdometer d q.1 q.2 z
            = leastActionFlatOdometer (latticeBox d (Nz z)) (initConfig q.1) q.2 z := (hNz z).symm
          _ ≤ leastActionFlatOdometer (latticeBox d N₀) (initConfig q.1) q.2 z :=
              leastActionFlatOdometer_mono hsub (restrictConfig_mono hsub le_rfl) q.2 z
          _ = leastActionFlatOdometer (latticeBox d N₀) (initConfig (trunc M q.1)) q.2 z :=
              leastActionFlatOdometer_mono Finset.Subset.rfl hrestr.symm.le q.2 z
                |>.antisymm (leastActionFlatOdometer_mono Finset.Subset.rfl hrestr.le q.2 z)
          _ ≤ infiniteFlatOdometer d (trunc M q.1) q.2 z :=
              leastActionFlatOdometer_le_infiniteFlatOdometer _ _ _ _
    have hmo_eq : ∀ z ∈ S, (infiniteMoveOdometer d (trunc M q.1) q.2 z).toNat =
        (infiniteMoveOdometer d q.1 q.2 z).toNat := fun z hz ↦ by
      have hfin₁ := (infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top _ _ z).mp
        (hfq.anti (fun x ↦ min_le_left (q.1 x) M) z)
      have hfin₂ := (infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top _ _ z).mp (hfq z)
      rw [infiniteMoveOdometer_toNat_eq_blockIndex hfin₁,
        infiniteMoveOdometer_toNat_eq_blockIndex hfin₂, hfl_eq z hz]
    have h0M : trunc M q.1 0 = q.1 0 := by
      have h0_in : (0 : Fin d → ℤ) ∈ latticeBox d N₀ := zero_mem_latticeBox d N₀
      exact min_eq_left (le_trans (Finset.le_sup (f := q.1) h0_in) hM)
    dsimp only
    symm; congr 1
    rw [terminalSleepInd_def, terminalSleepInd_def, h0M,
      hmo_eq 0 (Finset.mem_insert_self 0 _)]
    have hsum : ∑ y ∈ latticeNeighbors d 0,
        stepCount q.2.move y 0 (infiniteMoveOdometer d (trunc M q.1) q.2 y).toNat =
        ∑ y ∈ latticeNeighbors d 0,
          stepCount q.2.move y 0 (infiniteMoveOdometer d q.1 q.2 y).toNat :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hmo_eq y (Finset.mem_insert_of_mem hy)]
    rw [hsum]
  exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim hle_M

/-- **Mass conservation under local fixation across all dimensions `d ≥ 1`**: if an ergodic initial
law `ν` of density `ζ` fixates locally almost surely under `ν ⊗ ℙ_λ`, then
`ζ ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂(ν.prod ℙ_λ)`. -/
theorem integral_terminalSleepInd_ge_density_of_fixatesLocally_all_dim (d : ℕ) [NeZero d]
    (lam : ℝ) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) :
    ζ ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) := by
  have _ := hν.1.isProbabilityMeasure
  rw [← hν.2.2]
  exact integral_terminalSleepInd_ge_of_shiftInvariant_fixatesLocally d lam
    hν.1.isLatticeShiftInvariant hν.2.1 hfix

end MassTransportAndTruncation

end PaperLib.ProbabilityTheory
