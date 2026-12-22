/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.SynchronousToppling

/-!
# Tracked-Particle Dynamics and Finite-Horizon Involution for Synchronous ARW

Tracked-particle trajectory `trackedPos`, move indicator `trackedMoved`, cumulative move count
`trackedMoveCount`, padded direction sequence `paddedDir`, and the explicit round-by-round
involution `swapRound` / `swapRoundFin` on `ℤ^d` proving that the finite-horizon padded step
sequence of the tracked particle has the exact uniform `i.i.d.` simple symmetric random walk law.

## Main declarations

In `namespace ProbabilityTheory`:
- **Tracked particle & infinite-space involution**: `trackedPos`, `trackedPos_zero`,
  `trackedMoved`, `trackedMoved_def`, `trackedMoved_eq_true_iff`, `trackedPos_succ`,
  `siteInfNorm_trackedPos_le`, `trackedMoveCount`, `trackedMoveCount_zero`,
  `trackedMoveCount_succ`, `trackedMoveCount_mono`, `trackedMoveCount_le`,
  `trackedMoveCount_lt_of_trackedMoved`, `trackedMoved_unique`, `paddedDir`, `paddedDir_zero`,
  `paddedDir_succ`, `paddedDir_eq_of_trackedMoved`, `paddedDir_eq_dummy_of_le`,
  `tracked_congr_of_sync`, `tracked_congr_of_move_lt`, `swapRound`, `swapRound_def`,
  `swapRound_involutive`, `paddedDir_succ_eq_paddedDir_swapRound`.
- **Finite-space involution & uniform law**: `extendLatticeDir`, `extendLatticeDir_def`,
  `extendLatticeDir_apply_of_mem`, `extendDummyDir`, `extendDummyDir_def`,
  `extendDummyDir_apply_of_lt`, `paddedDirFin`, `paddedDirFin_def`, `paddedDirFin_zero`,
  `swapRoundFin`, `swapRoundFin_def`, `swapRoundFin_involutive`,
  `paddedDirFin_succ_eq_paddedDirFin_swapRoundFin`, `paddedDirFin_eq_paddedDir_of_eq_on_box`,
  `card_paddedDirFin_eq`, `card_paddedDirFin_eq_pow`, `card_paddedDirFin_ratio`.
- **Witness**: `exists_nontrivial_sync_and_swapRoundFin_witness`.

## References

* Yiping Hu, *Active Phase for Activated Random Walk on $\mathbb Z^2$*, arXiv:2203.14406 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open PaperLib.ProbabilityTheory
namespace ProbabilityTheory

/-! ### 1. Tracked Particle and Infinite-Space Involution `swapRound` -/

section TrackedParticle
variable (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ)

/-- Position of the tracked particle starting at `0` after `t` rounds of synchronous ARW. -/
noncomputable def trackedPos (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) : ℕ → Fin d → ℤ
  | 0 => 0
  | t + 1 =>
      let z := trackedPos dir t
      let ω := stackOfDir dir sleep
      if syncMoves d η₀ ω t z ∧ U t < 1 / ((syncConfig d η₀ ω t z).particleCount : ℝ) then
        ω.move z (syncMoveOdom d η₀ ω t z)
      else z

/-- At `t = 0`, the tracked particle starts at the origin `0`. -/
@[simp] theorem trackedPos_zero (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) :
    trackedPos d η₀ sleep U dir 0 = 0 := rfl

/-- Boolean indicator of whether the tracked particle moves during synchronous round `t`. -/
noncomputable def trackedMoved (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) : Bool :=
  if syncMoves d η₀ (stackOfDir dir sleep) t (trackedPos d η₀ sleep U dir t) ∧
      U t < 1 / ((syncConfig d η₀ (stackOfDir dir sleep) t
        (trackedPos d η₀ sleep U dir t)).particleCount : ℝ) then
    true
  else false

/-- Definitional expansion of `trackedMoved`. -/
theorem trackedMoved_def (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    trackedMoved d η₀ sleep U dir t =
      if syncMoves d η₀ (stackOfDir dir sleep) t (trackedPos d η₀ sleep U dir t) ∧
          U t < 1 / ((syncConfig d η₀ (stackOfDir dir sleep) t
            (trackedPos d η₀ sleep U dir t)).particleCount : ℝ) then
        true
      else false := rfl

/-- `trackedMoved ... t = true` iff `z = trackedPos t` moves and `U t < 1 / particleCount`. -/
theorem trackedMoved_eq_true_iff (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    trackedMoved d η₀ sleep U dir t = true ↔
      syncMoves d η₀ (stackOfDir dir sleep) t (trackedPos d η₀ sleep U dir t) ∧
        U t < 1 / ((syncConfig d η₀ (stackOfDir dir sleep) t
          (trackedPos d η₀ sleep U dir t)).particleCount : ℝ) := by
  rw [trackedMoved_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ (h h').elim⟩

/-- One-round recurrence for `trackedPos` expressed via `trackedMoved`. -/
theorem trackedPos_succ (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    trackedPos d η₀ sleep U dir (t + 1) =
      if trackedMoved d η₀ sleep U dir t = true then
        (stackOfDir dir sleep).move (trackedPos d η₀ sleep U dir t)
          (syncMoveOdom d η₀ (stackOfDir dir sleep) t (trackedPos d η₀ sleep U dir t))
      else trackedPos d η₀ sleep U dir t := by
  rw [trackedPos]
  by_cases h : syncMoves d η₀ (stackOfDir dir sleep) t (trackedPos d η₀ sleep U dir t) ∧
      U t < 1 / ((syncConfig d η₀ (stackOfDir dir sleep) t
        (trackedPos d η₀ sleep U dir t)).particleCount : ℝ)
  · rw [ite_eq_left h, ite_eq_left ((trackedMoved_eq_true_iff d η₀ sleep U dir t).mpr h)]
  · rw [ite_eq_right h,
      ite_eq_right fun ht ↦ h ((trackedMoved_eq_true_iff d η₀ sleep U dir t).mp ht)]

/-- The tracked particle moves by at most one lattice step per round. -/
theorem siteInfNorm_trackedPos_le (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    siteInfNorm (trackedPos d η₀ sleep U dir t) ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [trackedPos_succ]; split_ifs
    · rw [stackOfDir_move]
      exact le_trans (siteInfNorm_add_latticeSignedBasis_le _ _) (Nat.add_le_add_right ih 1)
    · exact Nat.le_succ_of_le ih

/-- Number of moves taken by the tracked particle strictly before round `t`. -/
noncomputable def trackedMoveCount (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s ↦ trackedMoved d η₀ sleep U dir s = true)).card

/-- At `t = 0`, no moves have occurred. -/
@[simp] theorem trackedMoveCount_zero (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) :
    trackedMoveCount d η₀ sleep U dir 0 = 0 := rfl

/-- One-round recurrence for `trackedMoveCount`. -/
theorem trackedMoveCount_succ (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    trackedMoveCount d η₀ sleep U dir (t + 1) = trackedMoveCount d η₀ sleep U dir t +
      if trackedMoved d η₀ sleep U dir t = true then 1 else 0 := by
  unfold trackedMoveCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- `trackedMoveCount` is monotone in `t`. -/
theorem trackedMoveCount_mono (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    trackedMoveCount d η₀ sleep U dir t₁ ≤ trackedMoveCount d η₀ sleep U dir t₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- `trackedMoveCount` after `t` rounds is at most `t`. -/
theorem trackedMoveCount_le (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    trackedMoveCount d η₀ sleep U dir t ≤ t :=
  (Finset.card_filter_le (Finset.range t) _).trans (Finset.card_range t).le

/-- Strict monotonicity across a move: `trackedMoved s = true` and `s < t` imply strict increase. -/
theorem trackedMoveCount_lt_of_trackedMoved {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {U : ℕ → ℝ} {dir : (Fin d → ℤ) → ℕ → Fin d × Bool}
    {s t : ℕ} (hs : trackedMoved d η₀ sleep U dir s = true) (hst : s < t) :
    trackedMoveCount d η₀ sleep U dir s < trackedMoveCount d η₀ sleep U dir t := by
  have h1 := trackedMoveCount_succ d η₀ sleep U dir s
  rw [ite_eq_left hs] at h1
  have hmono := trackedMoveCount_mono d η₀ sleep U dir (Nat.succ_le_of_lt hst)
  rw [h1] at hmono
  exact hmono

/-- The round `s` at which the `(k + 1)`-th move occurs is unique. -/
theorem trackedMoved_unique {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {sleep : (Fin d → ℤ) → ℕ → ℕ}
    {U : ℕ → ℝ} {dir : (Fin d → ℤ) → ℕ → Fin d × Bool} {s₁ s₂ : ℕ}
    (h₁ : trackedMoved d η₀ sleep U dir s₁ = true) (h₂ : trackedMoved d η₀ sleep U dir s₂ = true)
    (heq : trackedMoveCount d η₀ sleep U dir s₁ = trackedMoveCount d η₀ sleep U dir s₂) :
    s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (trackedMoveCount_lt_of_trackedMoved h₁ hlt))
  · rfl
  · exact absurd heq (ne_of_gt (trackedMoveCount_lt_of_trackedMoved h₂ hgt))

/-- Padded step-direction sequence of the tracked particle up to horizon `T`. -/
noncomputable def paddedDir :
    ℕ → (((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) → ℕ → Fin d × Bool
  | 0, p, k => p.2 k
  | t + 1, p, k =>
      if trackedMoved d η₀ sleep U p.1 t = true ∧ trackedMoveCount d η₀ sleep U p.1 t = k then
        p.1 (trackedPos d η₀ sleep U p.1 t)
          (syncMoveOdom d η₀ (stackOfDir p.1 sleep) t (trackedPos d η₀ sleep U p.1 t))
      else paddedDir t p k

/-- At horizon `0`, `paddedDir` returns the dummy sequence `p.2`. -/
@[simp] theorem paddedDir_zero (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool))
    (k : ℕ) : paddedDir d η₀ sleep U 0 p k = p.2 k := rfl

/-- One-round recurrence for `paddedDir`. -/
theorem paddedDir_succ (t : ℕ) (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool))
    (k : ℕ) : paddedDir d η₀ sleep U (t + 1) p k =
      if trackedMoved d η₀ sleep U p.1 t = true ∧ trackedMoveCount d η₀ sleep U p.1 t = k then
        p.1 (trackedPos d η₀ sleep U p.1 t)
          (syncMoveOdom d η₀ (stackOfDir p.1 sleep) t (trackedPos d η₀ sleep U p.1 t))
      else paddedDir d η₀ sleep U t p k := rfl

/-- Characterization of `paddedDir` at indices `k` reached by a move before horizon `T`. -/
theorem paddedDir_eq_of_trackedMoved {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {U : ℕ → ℝ}
    {p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)} {T s k : ℕ}
    (hsT : s < T) (hm : trackedMoved d η₀ sleep U p.1 s = true)
    (hc : trackedMoveCount d η₀ sleep U p.1 s = k) :
    paddedDir d η₀ sleep U T p k = p.1 (trackedPos d η₀ sleep U p.1 s)
      (syncMoveOdom d η₀ (stackOfDir p.1 sleep) s (trackedPos d η₀ sleep U p.1 s)) := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [paddedDir_succ]
    by_cases hs : s = T
    · subst hs; rw [ite_eq_left ⟨hm, hc⟩]
    · have hne : ¬ (trackedMoved d η₀ sleep U p.1 T = true ∧
          trackedMoveCount d η₀ sleep U p.1 T = k) := fun ⟨hmT, hcT⟩ ↦
        absurd (trackedMoved_unique hm hmT (hc.trans hcT.symm)) hs
      rw [ite_eq_right hne, ih (by omega)]

/-- Characterization of `paddedDir` at indices `k ≥ trackedMoveCount T` (returns dummy `p.2 k`). -/
theorem paddedDir_eq_dummy_of_le {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {U : ℕ → ℝ}
    {p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)} {T k : ℕ}
    (hk : trackedMoveCount d η₀ sleep U p.1 T ≤ k) : paddedDir d η₀ sleep U T p k = p.2 k := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [paddedDir_succ]
    have hno : ¬ (trackedMoved d η₀ sleep U p.1 T = true ∧
        trackedMoveCount d η₀ sleep U p.1 T = k) := fun ⟨hmT, hcT⟩ ↦ by
      have hsc := trackedMoveCount_succ d η₀ sleep U p.1 T
      rw [ite_eq_left hmT] at hsc; omega
    rw [ite_eq_right hno]
    exact ih (le_trans (trackedMoveCount_mono d η₀ sleep U p.1 (Nat.le_succ T)) hk)

private lemma stackOfDir_sleep_site {d : ℕ} (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (z : Fin d → ℤ) :
    (stackOfDir dir sleep).sleep z = sleep z :=
  funext fun k ↦ stackOfDir_sleep dir sleep z k

private lemma syncMoves_iff_of_syncFlatOdom_syncConfig {d s : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool} {z : Fin d → ℤ}
    (hu : syncFlatOdom d η₀ (stackOfDir dir₁ sleep) s z =
      syncFlatOdom d η₀ (stackOfDir dir₂ sleep) s z)
    (hη : syncConfig d η₀ (stackOfDir dir₁ sleep) s z =
      syncConfig d η₀ (stackOfDir dir₂ sleep) s z) :
    syncMoves d η₀ (stackOfDir dir₁ sleep) s z ↔
      syncMoves d η₀ (stackOfDir dir₂ sleep) s z := by
  rw [syncMoves_def, syncMoves_def, hη]
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [syncInstr_def, syncInstr_def, stackOfDir_sleep_site, stackOfDir_sleep_site, ← hu]
  exact flatInstr_eq_sleep_congr fun _ _ ↦ rfl

private lemma trackedMoved_congr_of_sync {d s : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {U : ℕ → ℝ} {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool}
    (hpos : trackedPos d η₀ sleep U dir₁ s = trackedPos d η₀ sleep U dir₂ s)
    (hu : syncFlatOdom d η₀ (stackOfDir dir₁ sleep) s (trackedPos d η₀ sleep U dir₁ s) =
      syncFlatOdom d η₀ (stackOfDir dir₂ sleep) s (trackedPos d η₀ sleep U dir₁ s))
    (hη : syncConfig d η₀ (stackOfDir dir₁ sleep) s (trackedPos d η₀ sleep U dir₁ s) =
      syncConfig d η₀ (stackOfDir dir₂ sleep) s (trackedPos d η₀ sleep U dir₁ s)) :
    trackedMoved d η₀ sleep U dir₁ s = trackedMoved d η₀ sleep U dir₂ s := by
  rw [Bool.eq_iff_iff, trackedMoved_eq_true_iff, trackedMoved_eq_true_iff, ← hpos, hη]
  exact and_congr_left fun _ ↦ syncMoves_iff_of_syncFlatOdom_syncConfig hu hη

private lemma trackedPos_succ_congr {d s : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {U : ℕ → ℝ} {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool}
    (hpos : trackedPos d η₀ sleep U dir₁ s = trackedPos d η₀ sleep U dir₂ s)
    (hm : trackedMoved d η₀ sleep U dir₁ s = trackedMoved d η₀ sleep U dir₂ s)
    (hu : syncFlatOdom d η₀ (stackOfDir dir₁ sleep) s (trackedPos d η₀ sleep U dir₁ s) =
      syncFlatOdom d η₀ (stackOfDir dir₂ sleep) s (trackedPos d η₀ sleep U dir₁ s))
    (hd : syncMoves d η₀ (stackOfDir dir₁ sleep) s (trackedPos d η₀ sleep U dir₁ s) →
      dir₁ (trackedPos d η₀ sleep U dir₁ s)
        (syncMoveOdom d η₀ (stackOfDir dir₁ sleep) s (trackedPos d η₀ sleep U dir₁ s)) =
      dir₂ (trackedPos d η₀ sleep U dir₁ s)
        (syncMoveOdom d η₀ (stackOfDir dir₁ sleep) s (trackedPos d η₀ sleep U dir₁ s))) :
    trackedPos d η₀ sleep U dir₁ (s + 1) = trackedPos d η₀ sleep U dir₂ (s + 1) := by
  rw [trackedPos_succ, trackedPos_succ, ← hpos, ← hm]
  by_cases hms : trackedMoved d η₀ sleep U dir₁ s = true
  · rw [ite_eq_left hms, ite_eq_left hms]
    have hmo : syncMoveOdom d η₀ (stackOfDir dir₁ sleep) s (trackedPos d η₀ sleep U dir₁ s) =
        syncMoveOdom d η₀ (stackOfDir dir₂ sleep) s (trackedPos d η₀ sleep U dir₁ s) := by
      rw [syncMoveOdom_def, syncMoveOdom_def, stackOfDir_sleep_site, stackOfDir_sleep_site, hu]
    have hmv := ((trackedMoved_eq_true_iff d η₀ sleep U dir₁ s).mp hms).1
    rw [stackOfDir_move, stackOfDir_move, ← hmo, hd hmv]
  · rw [ite_eq_right hms, ite_eq_right hms]

/-- Congruence of `trackedPos`, `trackedMoved`, and `trackedMoveCount` up to round `t` given
agreement of `syncFlatOdom`, `syncConfig`, and active directions inside the light cone. -/
theorem tracked_congr_of_sync {d t : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {sleep : (Fin d → ℤ) → ℕ → ℕ} {U : ℕ → ℝ} {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool}
    (hsync : ∀ s ≤ t, ∀ z, siteInfNorm z ≤ s →
      syncFlatOdom d η₀ (stackOfDir dir₁ sleep) s z =
        syncFlatOdom d η₀ (stackOfDir dir₂ sleep) s z ∧
      syncConfig d η₀ (stackOfDir dir₁ sleep) s z =
        syncConfig d η₀ (stackOfDir dir₂ sleep) s z)
    (hdir : ∀ s < t, ∀ z, siteInfNorm z ≤ s → syncMoves d η₀ (stackOfDir dir₁ sleep) s z →
      dir₁ z (syncMoveOdom d η₀ (stackOfDir dir₁ sleep) s z) =
        dir₂ z (syncMoveOdom d η₀ (stackOfDir dir₁ sleep) s z)) :
    ∀ s ≤ t, trackedPos d η₀ sleep U dir₁ s = trackedPos d η₀ sleep U dir₂ s ∧
      trackedMoved d η₀ sleep U dir₁ s = trackedMoved d η₀ sleep U dir₂ s ∧
      trackedMoveCount d η₀ sleep U dir₁ s = trackedMoveCount d η₀ sleep U dir₂ s := by
  intro s hs
  induction s with
  | zero =>
    have hpos0 : trackedPos d η₀ sleep U dir₁ 0 = trackedPos d η₀ sleep U dir₂ 0 := by
      rw [trackedPos_zero, trackedPos_zero]
    have hsc := hsync 0 hs _ (siteInfNorm_trackedPos_le d η₀ sleep U dir₁ 0)
    have hm0 := trackedMoved_congr_of_sync hpos0 hsc.1 hsc.2
    have hcnt0 : trackedMoveCount d η₀ sleep U dir₁ 0 = trackedMoveCount d η₀ sleep U dir₂ 0 := by
      rw [trackedMoveCount_zero, trackedMoveCount_zero]
    exact ⟨hpos0, hm0, hcnt0⟩
  | succ s ih =>
    have hs_le : s ≤ t := Nat.le_of_succ_le hs
    rcases ih hs_le with ⟨hpos, hm, hcnt⟩
    have hzn := siteInfNorm_trackedPos_le d η₀ sleep U dir₁ s
    have hsc := hsync s hs_le _ hzn
    have hpos' := trackedPos_succ_congr hpos hm hsc.1 (hdir s hs _ hzn)
    have hsc' := hsync (s + 1) hs _ (siteInfNorm_trackedPos_le d η₀ sleep U dir₁ (s + 1))
    exact ⟨hpos', trackedMoved_congr_of_sync hpos' hsc'.1 hsc'.2,
      by rw [trackedMoveCount_succ, trackedMoveCount_succ, hcnt, hm]⟩

/-- Locality of `trackedPos`, `trackedMoved`, and `trackedMoveCount` up to round `t` under strict
`< syncMoveOdom ... t` agreement. -/
theorem tracked_congr_of_move_lt {d t : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {sleep : (Fin d → ℤ) → ℕ → ℕ}
    {U : ℕ → ℝ} {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool}
    (hdir : ∀ y, ∀ j < syncMoveOdom d η₀ (stackOfDir dir₁ sleep) t y, dir₁ y j = dir₂ y j) :
    ∀ s ≤ t, trackedPos d η₀ sleep U dir₁ s = trackedPos d η₀ sleep U dir₂ s ∧
      trackedMoved d η₀ sleep U dir₁ s = trackedMoved d η₀ sleep U dir₂ s ∧
      trackedMoveCount d η₀ sleep U dir₁ s = trackedMoveCount d η₀ sleep U dir₂ s :=
  tracked_congr_of_sync
    (fun s hs z _ ↦ sync_congr_of_move_lt (d := d) (t := t) (η₀ := η₀)
      (ω₁ := stackOfDir dir₁ sleep) (ω₂ := stackOfDir dir₂ sleep) rfl
      (fun y j hj ↦ by simp [hdir y j hj]) s hs z)
    (fun s hs z _ hmv ↦ hdir z _ <| by
      have hsc := syncMoveOdom_succ d η₀ (stackOfDir dir₁ sleep) s z
      rw [ite_eq_left hmv] at hsc
      have hmono := syncMoveOdom_mono d η₀ (stackOfDir dir₁ sleep) z hs
      rw [hsc] at hmono
      exact hmono)

/-- Finite-horizon round-`t` involution `swapRound`: if `trackedPos` moves at round `t`, swap
`dir z m` with the dummy direction `γ k`; otherwise leave `(dir, γ)` unchanged. -/
noncomputable def swapRound (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) :
    ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool) :=
  let z := trackedPos d η₀ sleep U p.1 t
  let m := syncMoveOdom d η₀ (stackOfDir p.1 sleep) t z
  let k := trackedMoveCount d η₀ sleep U p.1 t
  if trackedMoved d η₀ sleep U p.1 t = true then
    (Function.update p.1 z (Function.update (p.1 z) m (p.2 k)), Function.update p.2 k (p.1 z m))
  else p

/-- Definitional expansion of `swapRound`. -/
theorem swapRound_def (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) :
    swapRound d η₀ sleep U t p =
      let z := trackedPos d η₀ sleep U p.1 t
      let m := syncMoveOdom d η₀ (stackOfDir p.1 sleep) t z
      let k := trackedMoveCount d η₀ sleep U p.1 t
      if trackedMoved d η₀ sleep U p.1 t = true then
        (Function.update p.1 z (Function.update (p.1 z) m (p.2 k)),
          Function.update p.2 k (p.1 z m))
      else p := rfl

private lemma swapRound_dir_eq_of_lt (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) :
    ∀ y, ∀ j < syncMoveOdom d η₀ (stackOfDir p.1 sleep) t y,
      p.1 y j = (swapRound d η₀ sleep U t p).1 y j := fun y j hj ↦ by
  rw [swapRound_def]; split_ifs
  · by_cases hyz : y = trackedPos d η₀ sleep U p.1 t
    · subst hyz; simp only [Function.update_self, Function.update_of_ne (ne_of_lt hj)]
    · simp only [Function.update_of_ne hyz]
  · rfl

/-- `swapRound ... t` is an involution on direction-dummy pairs. -/
theorem swapRound_involutive (t : ℕ) : Function.Involutive (swapRound d η₀ sleep U t) := by
  intro p
  let q := swapRound d η₀ sleep U t p
  set z := trackedPos d η₀ sleep U p.1 t
  set m := syncMoveOdom d η₀ (stackOfDir p.1 sleep) t z
  set k := trackedMoveCount d η₀ sleep U p.1 t
  have hlt := swapRound_dir_eq_of_lt d η₀ sleep U t p
  have htr := tracked_congr_of_move_lt (U := U) hlt t le_rfl
  have hsync := sync_congr_of_move_lt (d := d) (t := t) (η₀ := η₀)
    (ω₁ := stackOfDir p.1 sleep) (ω₂ := stackOfDir q.1 sleep) rfl
    (fun y j hj ↦ by simp only [stackOfDir_move, hlt y j hj]; rfl) t le_rfl z
  have hmo : syncMoveOdom d η₀ (stackOfDir q.1 sleep) t (trackedPos d η₀ sleep U q.1 t) = m := by
    rw [← htr.1, syncMoveOdom_def, stackOfDir_sleep_site, ← hsync.1,
      ← stackOfDir_sleep_site p.1 sleep, ← syncMoveOdom_def]
  by_cases hb : trackedMoved d η₀ sleep U p.1 t = true
  · have hb' : trackedMoved d η₀ sleep U q.1 t = true := by rw [← htr.2.1]; exact hb
    have hq_def : q = (Function.update p.1 z (Function.update (p.1 z) m (p.2 k)),
        Function.update p.2 k (p.1 z m)) := by
      dsimp only [q]; rw [swapRound_def]; exact ite_eq_left hb
    have hval : swapRound d η₀ sleep U t q =
        (Function.update q.1 z (Function.update (q.1 z) m (q.2 k)),
          Function.update q.2 k (q.1 z m)) := by
      rw [swapRound_def]; dsimp only; rw [ite_eq_left hb', hmo, ← htr.1, ← htr.2.2]
    rw [hval, congrArg Prod.fst hq_def, congrArg Prod.snd hq_def]
    refine Prod.ext (funext fun x ↦ funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · by_cases hx : x = z
      · subst hx; by_cases hj : j = m
        · subst hj; simp only [Function.update_self]
        · simp only [Function.update_self, Function.update_of_ne hj]
      · simp only [Function.update_of_ne hx]
    · by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
  · have hq : q = p := by dsimp only [q]; rw [swapRound_def]; exact ite_eq_right hb
    change swapRound d η₀ sleep U t q = p
    rw [hq, swapRound_def]; exact ite_eq_right hb

/-- Key one-round intertwining identity: advancing `paddedDir` from horizon `t` to `t + 1` is
identical to applying the involution `swapRound ... t` first. -/
theorem paddedDir_succ_eq_paddedDir_swapRound (t : ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) :
    paddedDir d η₀ sleep U (t + 1) p = paddedDir d η₀ sleep U t (swapRound d η₀ sleep U t p) := by
  by_cases hb : trackedMoved d η₀ sleep U p.1 t = true
  · let q := swapRound d η₀ sleep U t p
    set z := trackedPos d η₀ sleep U p.1 t
    set m := syncMoveOdom d η₀ (stackOfDir p.1 sleep) t z
    set k := trackedMoveCount d η₀ sleep U p.1 t
    have hlt := swapRound_dir_eq_of_lt d η₀ sleep U t p
    have htr := tracked_congr_of_move_lt (U := U) hlt
    have hsync := sync_congr_of_move_lt (d := d) (t := t) (η₀ := η₀)
      (ω₁ := stackOfDir p.1 sleep) (ω₂ := stackOfDir q.1 sleep) rfl
      (fun y j hj ↦ by simp only [stackOfDir_move, hlt y j hj]; rfl)
    have hq_def : q = (Function.update p.1 z (Function.update (p.1 z) m (p.2 k)),
        Function.update p.2 k (p.1 z m)) := by
      dsimp only [q]; rw [swapRound_def]; exact ite_eq_left hb
    have hq2 : q.2 = Function.update p.2 k (p.1 z m) := congrArg Prod.snd hq_def
    have haux : ∀ r ≤ t, ∀ j,
        paddedDir d η₀ sleep U r q j =
          if j = k then p.1 z m else paddedDir d η₀ sleep U r p j := by
      intro r hr
      induction r with
      | zero =>
        intro j; rw [paddedDir_zero, paddedDir_zero, hq2]
        by_cases hjk : j = k <;> simp [hjk]
      | succ r ih =>
        have hr_le : r ≤ t := Nat.le_of_succ_le hr
        rcases htr r hr_le with ⟨hpos, hm, hcnt⟩
        intro j; rw [paddedDir_succ, paddedDir_succ, ← hm, ← hcnt, ← hpos]
        by_cases hjk : j = k
        · subst hjk
          have hno : ¬ (trackedMoved d η₀ sleep U p.1 r = true ∧
              trackedMoveCount d η₀ sleep U p.1 r = k) := fun ⟨hmr, hcr⟩ ↦
            absurd hcr (ne_of_lt (trackedMoveCount_lt_of_trackedMoved hmr hr))
          rw [ite_eq_right hno, ite_eq_right hno, ih hr_le k, ite_eq_left rfl]
        · rw [ite_eq_right hjk]
          by_cases hc : trackedMoved d η₀ sleep U p.1 r = true ∧
              trackedMoveCount d η₀ sleep U p.1 r = j
          · rw [ite_eq_left hc, ite_eq_left hc]
            set w := trackedPos d η₀ sleep U p.1 r
            have hmo : syncMoveOdom d η₀ (stackOfDir p.1 sleep) r w =
                syncMoveOdom d η₀ (stackOfDir q.1 sleep) r w := by
              rw [syncMoveOdom_def, syncMoveOdom_def, stackOfDir_sleep_site, stackOfDir_sleep_site,
                (hsync r hr_le w).1]
            have hmlt : syncMoveOdom d η₀ (stackOfDir p.1 sleep) r w <
                syncMoveOdom d η₀ (stackOfDir p.1 sleep) t w := by
              have hmv := ((trackedMoved_eq_true_iff d η₀ sleep U p.1 r).mp hc.1).1
              have hsc := syncMoveOdom_succ d η₀ (stackOfDir p.1 sleep) r w
              rw [ite_eq_left hmv] at hsc
              have hmono := syncMoveOdom_mono d η₀ (stackOfDir p.1 sleep) w hr
              rw [hsc] at hmono
              exact hmono
            rw [← hmo, ← hlt w _ hmlt]
          · rw [ite_eq_right hc, ite_eq_right hc, ih hr_le j, ite_eq_right hjk]
    funext j; rw [haux t le_rfl j, paddedDir_succ]
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left ⟨hb, rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ hjk h.2.symm), ite_eq_right hjk]
  · have hq : swapRound d η₀ sleep U t p = p := by rw [swapRound_def]; exact ite_eq_right hb
    rw [hq]; funext j; rw [paddedDir_succ, ite_eq_right fun h ↦ hb h.1]

end TrackedParticle

/-! ### 2. Finite-Space Involution and Exact Uniform Law -/

section FiniteInvolution
variable {d : ℕ} [NeZero d]

/-- Extend a direction table on `↥(latticeBox d (2 * T)) × Fin T` to `(Fin d → ℤ) × ℕ`. -/
def extendLatticeDir {T : ℕ} (dirFin : (↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) :
    (Fin d → ℤ) → ℕ → Fin d × Bool := fun x k ↦
  if hx : x ∈ latticeBox d (2 * T) then
    if hk : k < T then dirFin (⟨x, hx⟩, ⟨k, hk⟩) else (0, true)
  else (0, true)

/-- Definitional expansion of `extendLatticeDir`. -/
theorem extendLatticeDir_def {T : ℕ}
    (dirFin : (↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) (x : Fin d → ℤ) (k : ℕ) :
    extendLatticeDir dirFin x k =
      if hx : x ∈ latticeBox d (2 * T) then
        if hk : k < T then dirFin (⟨x, hx⟩, ⟨k, hk⟩) else (0, true)
      else (0, true) := rfl

/-- Evaluation of `extendLatticeDir` inside `latticeBox d (2 * T)` and `< T`. -/
@[simp] theorem extendLatticeDir_apply_of_mem {T : ℕ}
    (dirFin : (↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool)
    {x : Fin d → ℤ} (hx : x ∈ latticeBox d (2 * T)) {k : ℕ} (hk : k < T) :
    extendLatticeDir dirFin x k = dirFin (⟨x, hx⟩, ⟨k, hk⟩) := by
  simp [extendLatticeDir_def, hx, hk]

/-- Extend a finite dummy direction vector `Fin n → Fin d × Bool` to `ℕ → Fin d × Bool`. -/
def extendDummyDir {n : ℕ} (γFin : Fin n → Fin d × Bool) : ℕ → Fin d × Bool :=
  fun k ↦ if hk : k < n then γFin ⟨k, hk⟩ else (0, true)

/-- Definitional expansion of `extendDummyDir`. -/
theorem extendDummyDir_def {n : ℕ} (γFin : Fin n → Fin d × Bool) (k : ℕ) :
    extendDummyDir γFin k = if hk : k < n then γFin ⟨k, hk⟩ else (0, true) := rfl

/-- Evaluation of `extendDummyDir` at an index `k < n`. -/
@[simp] theorem extendDummyDir_apply_of_lt {n : ℕ} (γFin : Fin n → Fin d × Bool) {k : ℕ}
    (hk : k < n) : extendDummyDir γFin k = γFin ⟨k, hk⟩ := by
  simp [extendDummyDir_def, hk]

private lemma extendLatticeDir_update {T : ℕ}
    (dirFin : (↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool)
    {z : Fin d → ℤ} (hz : z ∈ latticeBox d (2 * T)) {m : ℕ} (hm : m < T) (v : Fin d × Bool) :
    extendLatticeDir (Function.update dirFin (⟨z, hz⟩, ⟨m, hm⟩) v) =
      Function.update (extendLatticeDir dirFin) z
        (Function.update (extendLatticeDir dirFin z) m v) := by
  funext x k; by_cases hxz : x = z
  · subst hxz; by_cases hkm : k = m
    · subst hkm; simp only [extendLatticeDir_apply_of_mem _ hz hm, Function.update_self]
    · simp only [Function.update_self, Function.update_of_ne hkm]
      by_cases hk : k < T
      · rw [extendLatticeDir_apply_of_mem _ hz hk, extendLatticeDir_apply_of_mem _ hz hk,
          Function.update_of_ne (fun heq ↦ hkm (congrArg (fun a ↦ a.2.val) heq))]
      · simp only [extendLatticeDir_def, hz, hk, ↓reduceDIte]
  · simp only [Function.update_of_ne hxz]
    by_cases hx : x ∈ latticeBox d (2 * T)
    · by_cases hk : k < T
      · rw [extendLatticeDir_apply_of_mem _ hx hk, extendLatticeDir_apply_of_mem _ hx hk,
          Function.update_of_ne (fun heq ↦ hxz (congrArg (fun a ↦ a.1.val) heq))]
      · simp only [extendLatticeDir_def, hx, hk, ↓reduceDIte]
    · simp only [extendLatticeDir_def, hx, ↓reduceDIte]

private lemma extendDummyDir_update {n : ℕ} (γFin : Fin n → Fin d × Bool) {k : ℕ} (hk : k < n)
    (v : Fin d × Bool) :
    extendDummyDir (Function.update γFin ⟨k, hk⟩ v) =
      Function.update (extendDummyDir γFin) k v := by
  funext j; by_cases hjk : j = k
  · subst hjk; simp only [extendDummyDir_apply_of_lt _ hk, Function.update_self]
  · simp only [Function.update_of_ne hjk]
    by_cases hj : j < n
    · rw [extendDummyDir_apply_of_lt _ hj, extendDummyDir_apply_of_lt _ hj,
        Function.update_of_ne (fun heq ↦ hjk (congrArg Fin.val heq))]
    · simp only [extendDummyDir_def, hj, ↓reduceDIte]

private lemma extendLatticeDir_injective {T : ℕ} :
    Function.Injective (extendLatticeDir (d := d) (T := T)) := fun _ _ h ↦ by
  funext ⟨⟨x, hx⟩, ⟨k, hk⟩⟩; simpa [hx, hk] using congrFun (congrFun h x) k

private lemma extendDummyDir_injective {n : ℕ} :
    Function.Injective (extendDummyDir (d := d) (n := n)) := fun _ _ h ↦ by
  funext ⟨k, hk⟩; simpa [hk] using congrFun h k

variable (η₀ : (Fin d → ℤ) → ℕ) (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ)

/-- Finite-space padded direction sequence up to round `t`, valued in `Fin n → Fin d × Bool`. -/
noncomputable def paddedDirFin (T n t : ℕ)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool)) :
    Fin n → Fin d × Bool :=
  fun j ↦ paddedDir d η₀ sleep U t (extendLatticeDir p.1, extendDummyDir p.2) j.val

/-- Definitional expansion of `paddedDirFin`. -/
theorem paddedDirFin_def (T n t : ℕ)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool))
    (j : Fin n) :
    paddedDirFin η₀ sleep U T n t p j =
      paddedDir d η₀ sleep U t (extendLatticeDir p.1, extendDummyDir p.2) j.val := rfl

/-- At `t = 0`, `paddedDirFin` is simply the second projection `p.2`. -/
@[simp] theorem paddedDirFin_zero (T n : ℕ)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool)) :
    paddedDirFin η₀ sleep U T n 0 p = p.2 := by
  funext j; exact extendDummyDir_apply_of_lt p.2 j.isLt

/-- Finite-space round-`t` involution `swapRoundFin` on the `Fintype`
`((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool)`. -/
noncomputable def swapRoundFin (T n t : ℕ)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool)) :
    ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool) :=
  if ht : t < T then
    let dir := extendLatticeDir p.1
    let z := trackedPos d η₀ sleep U dir t
    let m := syncMoveOdom d η₀ (stackOfDir dir sleep) t z
    let k := trackedMoveCount d η₀ sleep U dir t
    if trackedMoved d η₀ sleep U dir t = true then
      if hk : k < n then
        have hz : z ∈ latticeBox d (2 * T) :=
          mem_latticeBox_iff.mpr ((siteInfNorm_trackedPos_le d η₀ sleep U dir t).trans (by omega))
        have hm : m < T := lt_of_le_of_lt (syncMoveOdom_le d η₀ (stackOfDir dir sleep) t z) ht
        (Function.update p.1 (⟨z, hz⟩, ⟨m, hm⟩) (p.2 ⟨k, hk⟩),
         Function.update p.2 ⟨k, hk⟩ (p.1 (⟨z, hz⟩, ⟨m, hm⟩)))
      else p
    else p
  else p

/-- Definitional expansion of `swapRoundFin`. -/
theorem swapRoundFin_def (T n t : ℕ)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool)) :
    swapRoundFin η₀ sleep U T n t p =
      if ht : t < T then
        let dir := extendLatticeDir p.1
        let z := trackedPos d η₀ sleep U dir t
        let m := syncMoveOdom d η₀ (stackOfDir dir sleep) t z
        let k := trackedMoveCount d η₀ sleep U dir t
        if trackedMoved d η₀ sleep U dir t = true then
          if hk : k < n then
            have hz : z ∈ latticeBox d (2 * T) :=
              mem_latticeBox_iff.mpr
                ((siteInfNorm_trackedPos_le d η₀ sleep U dir t).trans (by omega))
            have hm : m < T :=
              lt_of_le_of_lt (syncMoveOdom_le d η₀ (stackOfDir dir sleep) t z) ht
            (Function.update p.1 (⟨z, hz⟩, ⟨m, hm⟩) (p.2 ⟨k, hk⟩),
             Function.update p.2 ⟨k, hk⟩ (p.1 (⟨z, hz⟩, ⟨m, hm⟩)))
          else p
        else p
      else p := rfl

private lemma extend_swapRoundFin_eq {T n t : ℕ} (ht : t < T)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool))
    (hb : trackedMoved d η₀ sleep U (extendLatticeDir p.1) t = true)
    (hk : trackedMoveCount d η₀ sleep U (extendLatticeDir p.1) t < n) :
    (extendLatticeDir (swapRoundFin η₀ sleep U T n t p).1,
     extendDummyDir (swapRoundFin η₀ sleep U T n t p).2) =
      swapRound d η₀ sleep U t (extendLatticeDir p.1, extendDummyDir p.2) := by
  have hz : trackedPos d η₀ sleep U (extendLatticeDir p.1) t ∈ latticeBox d (2 * T) :=
    mem_latticeBox_iff.mpr ((siteInfNorm_trackedPos_le _ _ _ _ _ _).trans (by omega))
  have hm : syncMoveOdom d η₀ (stackOfDir (extendLatticeDir p.1) sleep) t
      (trackedPos d η₀ sleep U (extendLatticeDir p.1) t) < T :=
    lt_of_le_of_lt (syncMoveOdom_le _ _ _ _ _) ht
  have hdef : swapRoundFin η₀ sleep U T n t p =
      (Function.update p.1 (⟨_, hz⟩, ⟨_, hm⟩) (p.2 ⟨_, hk⟩),
       Function.update p.2 ⟨_, hk⟩ (p.1 (⟨_, hz⟩, ⟨_, hm⟩))) := by
    rw [swapRoundFin_def]; simp only [ht, hb, hk, ↓reduceDIte, ↓reduceIte]
  rw [hdef, swapRound_def]; dsimp only; rw [ite_eq_left hb]
  rw [extendLatticeDir_update _ hz hm, extendDummyDir_update _ hk,
    extendDummyDir_apply_of_lt p.2 hk, extendLatticeDir_apply_of_mem p.1 hz hm]

/-- `swapRoundFin ... T n t` is an involution for every `t < T` (and indeed every `t : ℕ`). -/
theorem swapRoundFin_involutive (T n t : ℕ) :
    Function.Involutive (swapRoundFin η₀ sleep U T n t) := by
  intro p; by_cases ht : t < T
  · by_cases hb : trackedMoved d η₀ sleep U (extendLatticeDir p.1) t = true
    · by_cases hk : trackedMoveCount d η₀ sleep U (extendLatticeDir p.1) t < n
      · let q := swapRoundFin η₀ sleep U T n t p
        have heq := extend_swapRoundFin_eq η₀ sleep U ht p hb hk
        have hlt :=
          swapRound_dir_eq_of_lt d η₀ sleep U t (extendLatticeDir p.1, extendDummyDir p.2)
        have htr := tracked_congr_of_move_lt (U := U) hlt t le_rfl
        have hq1 : extendLatticeDir q.1 =
            (swapRound d η₀ sleep U t (extendLatticeDir p.1, extendDummyDir p.2)).1 :=
          congrArg Prod.fst heq
        have hb' : trackedMoved d η₀ sleep U (extendLatticeDir q.1) t = true := by
          rw [hq1, ← htr.2.1]; exact hb
        have hk' : trackedMoveCount d η₀ sleep U (extendLatticeDir q.1) t < n := by
          rw [hq1, ← htr.2.2]; exact hk
        have heq2 := extend_swapRoundFin_eq η₀ sleep U ht q hb' hk'
        rw [heq, swapRound_involutive] at heq2
        exact Prod.ext (extendLatticeDir_injective (congrArg Prod.fst heq2))
          (extendDummyDir_injective (congrArg Prod.snd heq2))
      · have hq : swapRoundFin η₀ sleep U T n t p = p := by
          rw [swapRoundFin_def]; simp only [ht, hb, hk, ↓reduceDIte, ↓reduceIte]
        rw [hq, hq]
    · have hq : swapRoundFin η₀ sleep U T n t p = p := by
        rw [swapRoundFin_def]; rw [dite_eq_left ht, ite_eq_right hb]
      rw [hq, hq]
  · have hq : swapRoundFin η₀ sleep U T n t p = p := by
      rw [swapRoundFin_def]; rw [dite_eq_right ht]
    rw [hq, hq]

/-- One-round intertwining identity on the finite space for every `t < T`. -/
theorem paddedDirFin_succ_eq_paddedDirFin_swapRoundFin (T n : ℕ) {t : ℕ} (ht : t < T)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool)) :
    paddedDirFin η₀ sleep U T n (t + 1) p =
      paddedDirFin η₀ sleep U T n t (swapRoundFin η₀ sleep U T n t p) := by
  by_cases hb : trackedMoved d η₀ sleep U (extendLatticeDir p.1) t = true
  · by_cases hk : trackedMoveCount d η₀ sleep U (extendLatticeDir p.1) t < n
    · funext j; rw [paddedDirFin_def, paddedDirFin_def]
      rw [extend_swapRoundFin_eq η₀ sleep U ht p hb hk]
      exact congrFun (paddedDir_succ_eq_paddedDir_swapRound d η₀ sleep U t
        (extendLatticeDir p.1, extendDummyDir p.2)) j.val
    · have hq : swapRoundFin η₀ sleep U T n t p = p := by
        rw [swapRoundFin_def]; rw [dite_eq_left ht, ite_eq_left hb, dite_eq_right hk]
      rw [hq]; funext j; rw [paddedDirFin_def, paddedDirFin_def, paddedDir_succ]
      exact ite_eq_right fun h ↦ by
        have hj := j.isLt
        have hcnt : trackedMoveCount d η₀ sleep U (extendLatticeDir p.1) t = j.val := h.2
        omega
  · have hq : swapRoundFin η₀ sleep U T n t p = p := by
      rw [swapRoundFin_def]; rw [dite_eq_left ht, ite_eq_right hb]
    rw [hq]; funext j; rw [paddedDirFin_def, paddedDirFin_def, paddedDir_succ]
    exact ite_eq_right fun h ↦ hb h.1

/-- Connection between finite-space `paddedDirFin` and infinite-space `paddedDir`. -/
theorem paddedDirFin_eq_paddedDir_of_eq_on_box (T n : ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (γ : ℕ → Fin d × Bool)
    (p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) × (Fin n → Fin d × Bool))
    (hdir : ∀ (x : ↥(latticeBox d (2 * T))) (k : Fin T), dir x.val k.val = p.1 (x, k))
    (hγ : ∀ j : Fin n, γ j.val = p.2 j) :
    ∀ t ≤ T, ∀ j : Fin n,
      paddedDirFin η₀ sleep U T n t p j = paddedDir d η₀ sleep U t (dir, γ) j.val := by
  set dir₁ := extendLatticeDir p.1
  have hsync := sync_eq_of_eq_on_box (d := d) (R := T) (t := T) (η₁ := η₀) (η₂ := η₀)
    (ω₁ := stackOfDir dir₁ sleep) (ω₂ := stackOfDir dir sleep)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) fun y hy k hk ↦ by
      have hy' : y ∈ latticeBox d (2 * T) := by simpa [two_mul] using hy
      simp only [stackOfDir_move, dir₁, extendLatticeDir_apply_of_mem _ hy' hk,
        ← hdir ⟨y, hy'⟩ ⟨k, hk⟩]
  have htr := tracked_congr_of_sync (d := d) (t := T) (η₀ := η₀) (sleep := sleep) (U := U)
    (dir₁ := dir₁) (dir₂ := dir)
    (fun s hs z hzn ↦ hsync s hs z (mem_latticeBox_iff.mpr (hzn.trans hs)))
    (fun s hs z hzn _ ↦ by
      have hz2 : z ∈ latticeBox d (2 * T) := mem_latticeBox_iff.mpr (by omega)
      have hml : syncMoveOdom d η₀ (stackOfDir dir₁ sleep) s z < T :=
        lt_of_le_of_lt (syncMoveOdom_le _ _ _ _ _) hs
      dsimp only [dir₁]
      rw [extendLatticeDir_apply_of_mem _ hz2 hml, ← hdir ⟨z, hz2⟩ ⟨_, hml⟩])
  intro t ht
  induction t with
  | zero => intro j; rw [paddedDirFin_zero, paddedDir_zero]; exact (hγ j).symm
  | succ t ih =>
    intro j; have ht_le : t ≤ T := Nat.le_of_succ_le ht
    rcases htr t ht_le with ⟨hp, hm, hc⟩
    rw [paddedDirFin_def, paddedDir_succ, paddedDir_succ]
    dsimp only
    rw [← hp, ← hm, ← hc]
    split_ifs
    · set z := trackedPos d η₀ sleep U dir₁ t
      have hzb : z ∈ latticeBox d T :=
        mem_latticeBox_iff.mpr ((siteInfNorm_trackedPos_le _ _ _ _ _ _).trans ht_le)
      have hz2 : z ∈ latticeBox d (2 * T) := latticeBox_mono (by omega) hzb
      have hml : syncMoveOdom d η₀ (stackOfDir dir₁ sleep) t z < T :=
        lt_of_le_of_lt (syncMoveOdom_le _ _ _ _ _) ht
      have hmo : syncMoveOdom d η₀ (stackOfDir dir₁ sleep) t z =
          syncMoveOdom d η₀ (stackOfDir dir sleep) t z := by
        rw [syncMoveOdom_def, syncMoveOdom_def, stackOfDir_sleep_site, stackOfDir_sleep_site,
          (hsync t ht_le z hzb).1]
      rw [← hmo, extendLatticeDir_apply_of_mem _ hz2 hml, ← hdir ⟨z, hz2⟩ ⟨_, hml⟩]
    · exact ih ht_le j

private lemma card_paddedDirFin_eq_aux (T n : ℕ) (w : Fin n → Fin d × Bool) :
    ∀ t ≤ T,
      (Finset.univ.filter (fun p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
          (Fin n → Fin d × Bool) ↦ paddedDirFin η₀ sleep U T n t p = w)).card =
      (Finset.univ.filter (fun p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
          (Fin n → Fin d × Bool) ↦ p.2 = w)).card := by
  intro t ht
  induction t with
  | zero =>
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, paddedDirFin_zero]
  | succ t ih =>
    rw [← ih (Nat.le_of_succ_le ht)]
    refine Finset.card_bij (fun p _ ↦ swapRoundFin η₀ sleep U T n t p) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← paddedDirFin_succ_eq_paddedDirFin_swapRoundFin η₀ sleep U T n ht p, hp]
    · intro _ _ _ _ h; exact (swapRoundFin_involutive η₀ sleep U T n t).injective h
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨swapRoundFin η₀ sleep U T n t q, ?_, swapRoundFin_involutive η₀ sleep U T n t q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [paddedDirFin_succ_eq_paddedDirFin_swapRoundFin η₀ sleep U T n ht,
        swapRoundFin_involutive, hq]

/-- Exact cardinality invariance: `#{p | paddedDirFin T n T p = w} = #{p | p.2 = w}`. -/
theorem card_paddedDirFin_eq (T n : ℕ) (w : Fin n → Fin d × Bool) :
    (Finset.univ.filter (fun p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
        (Fin n → Fin d × Bool) ↦ paddedDirFin η₀ sleep U T n T p = w)).card =
      (Finset.univ.filter (fun p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
        (Fin n → Fin d × Bool) ↦ p.2 = w)).card :=
  card_paddedDirFin_eq_aux η₀ sleep U T n w T le_rfl

/-- Exact fiber cardinality formula: `#{p | paddedDirFin = w} = (2 * d) ^ (|B_{2T}| * T)`. -/
theorem card_paddedDirFin_eq_pow (T n : ℕ) (w : Fin n → Fin d × Bool) :
    (Finset.univ.filter (fun p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
        (Fin n → Fin d × Bool) ↦ paddedDirFin η₀ sleep U T n T p = w)).card =
      (2 * d) ^ ((latticeBox d (2 * T)).card * T) := by
  rw [card_paddedDirFin_eq]
  have hbij : (Finset.univ.filter (fun p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
      (Fin n → Fin d × Bool) ↦ p.2 = w)).card =
      Fintype.card ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h1 (hp₁.trans hp₂.symm)
    · intro f _; exact ⟨(f, w), by simp only [Finset.mem_filter, Finset.mem_univ, true_and], rfl⟩
  rw [hbij, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm d 2]

/-- Exact uniform probability ratio: `#{p | paddedDirFin T n T p = w} / |Ω| = (2 * d)⁻¹ ^ n`. -/
theorem card_paddedDirFin_ratio (T n : ℕ) (w : Fin n → Fin d × Bool) :
    ((Finset.univ.filter (fun p : ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
        (Fin n → Fin d × Bool) ↦ paddedDirFin η₀ sleep U T n T p = w)).card : ℝ) /
      (Fintype.card (((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
        (Fin n → Fin d × Bool)) : ℝ) = ((2 * (d : ℝ))⁻¹) ^ n := by
  rw [card_paddedDirFin_eq_pow, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool, mul_comm d 2]
  set a : ℝ := (2 * (d : ℝ)) ^ ((latticeBox d (2 * T)).card * T)
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have ha : a ≠ 0 := by positivity
  push_cast
  calc a / (a * (2 * (d : ℝ)) ^ n) = (a * 1) / (a * (2 * (d : ℝ)) ^ n) := by rw [mul_one]
    _ = 1 / (2 * (d : ℝ)) ^ n := mul_div_mul_left 1 _ ha
    _ = ((2 * (d : ℝ))⁻¹) ^ n := by rw [one_div, inv_pow]

end FiniteInvolution

/-! ### 3. Concrete Nontrivial Witness -/

section Witness

/-- Concrete nontrivial witness on `ℤ¹` (`d = 1`, `T = 1`, `n = 1`): one active particle at `0`
moves right to `fun _ ↦ 1`, transfers fractional mass `1`, and `swapRoundFin` acts nontrivially. -/
theorem exists_nontrivial_sync_and_swapRoundFin_witness :
    ∃ (e₁ : Fin 1 → ℤ) (η₀ : (Fin 1 → ℤ) → ℕ) (sleep : (Fin 1 → ℤ) → ℕ → ℕ) (U : ℕ → ℝ)
      (p : ((↥(latticeBox 1 (2 * 1)) × Fin 1) → Fin 1 × Bool) × (Fin 1 → Fin 1 × Bool)),
      e₁ 0 = 1 ∧
      trackedPos 1 η₀ sleep U (extendLatticeDir p.1) 1 = e₁ ∧
      trackedMoved 1 η₀ sleep U (extendLatticeDir p.1) 0 = true ∧
      fracMass 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 1 0 e₁ = 1 ∧
      swapRoundFin η₀ sleep U 1 1 0 p ≠ p ∧
      swapRoundFin η₀ sleep U 1 1 0 (swapRoundFin η₀ sleep U 1 1 0 p) = p ∧
      paddedDirFin η₀ sleep U 1 1 1 p 0 = (0, true) := by
  let e₁ : Fin 1 → ℤ := fun _ ↦ 1
  let η₀ : (Fin 1 → ℤ) → ℕ := fun x ↦ if x = 0 then 1 else 0
  let sleep : (Fin 1 → ℤ) → ℕ → ℕ := fun _ _ ↦ 0
  let U : ℕ → ℝ := fun _ ↦ 0
  let p : ((↥(latticeBox 1 (2 * 1)) × Fin 1) → Fin 1 × Bool) × (Fin 1 → Fin 1 × Bool) :=
    (fun _ ↦ (0, true), fun _ ↦ (0, false))
  refine ⟨e₁, η₀, sleep, U, p, rfl, ?_⟩
  have hη₀0 : η₀ 0 = 1 := ite_eq_left rfl
  have h0a : (syncConfig 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 0 0).IsActive := by
    rw [syncConfig_zero, hη₀0]
    exact ARWState.isActive_active_prop 0
  have h01_eq : (0 : Fin 1 → ℤ) + latticeSignedBasis 1 (0, true) = e₁ := by
    funext i; fin_cases i; simp [e₁]
  have h0i : syncInstr 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 0 0 = .move e₁ := by
    have hfi := flatInstr_blockStart_add_eq_move
      ((stackOfDir (extendLatticeDir p.1) sleep).move 0) (sleep 0) 0
    simp only [blockStart_zero, add_zero, sleep, stackOfDir_move,
      extendLatticeDir_apply_of_mem _ (zero_mem_latticeBox 1 (2 * 1)) (by decide : 0 < 1)] at hfi
    rw [syncInstr_def, syncFlatOdom_zero, stackOfDir_sleep_site, hfi, h01_eq]
  have htm : trackedMoved 1 η₀ sleep U (extendLatticeDir p.1) 0 = true := by
    rw [trackedMoved_eq_true_iff]
    refine ⟨⟨h0a, by rw [trackedPos_zero, h0i]; intro h; cases h⟩, ?_⟩
    rw [trackedPos_zero, syncConfig_zero, hη₀0, ARWState.particleCount_ofNat]
    simp only [Nat.cast_one, div_one, U]; norm_num
  have hpos1 : trackedPos 1 η₀ sleep U (extendLatticeDir p.1) 1 = e₁ := by
    rw [trackedPos_succ, ite_eq_left htm, trackedPos_zero, syncMoveOdom_zero, stackOfDir_move,
      extendLatticeDir_apply_of_mem _ (zero_mem_latticeBox 1 (2 * 1)) (by decide : 0 < 1)]
    exact h01_eq
  have hfrac : fracMass 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 1 0 e₁ = 1 := by
    rw [fracMass_succ]
    have h01 : e₁ ≠ 0 := fun h ↦ absurd (congrFun h 0) (by decide)
    have hnbr : (0 : Fin 1 → ℤ) ∈ latticeNeighbors 1 e₁ := by
      rw [mem_latticeNeighbors_iff]
      refine ⟨(0, false), ?_⟩
      funext i; fin_cases i; simp [e₁]
    have hsum : ∑ z ∈ latticeNeighbors 1 e₁,
        (if (syncConfig 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 0 z).IsActive ∧
            syncInstr 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 0 z = .move e₁ then
          fracMass 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 0 0 z /
            ((syncConfig 1 η₀ (stackOfDir (extendLatticeDir p.1) sleep) 0 z).particleCount : ℝ)
        else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin 1 → ℤ)]
      · rw [ite_eq_left ⟨h0a, h0i⟩, fracMass_zero, ite_eq_left rfl, syncConfig_zero, hη₀0,
          ARWState.particleCount_ofNat]
        simp only [Nat.cast_one, div_one]
      · intro z _ hz0; simp only [fracMass_zero, ite_eq_right hz0, zero_div, ite_self]
      · intro h; exact (h hnbr).elim
    rw [fracMass_zero, ite_eq_right h01, mul_zero, zero_add, hsum]
  have hpad : paddedDirFin η₀ sleep U 1 1 1 p 0 = (0, true) := by
    rw [paddedDirFin_def, paddedDir_succ, ite_eq_left ⟨htm, trackedMoveCount_zero _ _ _ _ _⟩,
      trackedPos_zero, syncMoveOdom_zero]
    exact extendLatticeDir_apply_of_mem p.1 (zero_mem_latticeBox 1 (2 * 1)) (by decide : 0 < 1)
  have hne : swapRoundFin η₀ sleep U 1 1 0 p ≠ p := fun heq ↦ by
    have hext := extend_swapRoundFin_eq η₀ sleep U (by decide : 0 < 1) p htm (by decide : 0 < 1)
    have h2 : extendDummyDir (swapRoundFin η₀ sleep U 1 1 0 p).2 0 = (0, true) := by
      have hsnd : extendDummyDir (swapRoundFin η₀ sleep U 1 1 0 p).2 =
          (swapRound 1 η₀ sleep U 0 (extendLatticeDir p.1, extendDummyDir p.2)).2 :=
        congrArg Prod.snd hext
      rw [congrFun hsnd 0, swapRound_def]
      dsimp only
      rw [ite_eq_left htm, trackedMoveCount_zero]
      dsimp only
      rw [Function.update_self, trackedPos_zero, syncMoveOdom_zero,
        extendLatticeDir_apply_of_mem _ (zero_mem_latticeBox 1 (2 * 1)) (by decide : 0 < 1)]
    have h3 : extendDummyDir (swapRoundFin η₀ sleep U 1 1 0 p).2 0 = (0, false) := by
      rw [heq, extendDummyDir_apply_of_lt p.2 (by decide : 0 < 1)]
    exact absurd (h2.symm.trans h3) (by decide)
  exact ⟨hpos1, htm, hfrac, hne, swapRoundFin_involutive η₀ sleep U 1 1 0 p, hpad⟩

end Witness

end ProbabilityTheory
