/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ActivityCriterion
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.TrackedWalk

/-!
# Shift-Equivariant Labeled Synchronous ARW and Cesàro Move-Visit Kernel

Deterministic shift-equivariant particle-labeling refinement of synchronous parallel activated
random walk (ARW) on `ℤ^d` (`Fin d → ℤ`) via relative-displacement tie-breaking, causal-cone
locality, joint product measurability, and the Cesàro move-visit origin kernel `cesaroOrigin`.

## Main definitions

- `PaperLib.ProbabilityTheory.pMovedAt`: shift-equivariant indicator that labeled particle `(x, i)`
  is selected as the unique mover from its current site at synchronous round `s`.
- `PaperLib.ProbabilityTheory.pPos`: position of particle `(x, i)` after `s` synchronous rounds.
- `PaperLib.ProbabilityTheory.pMoveCount`: number of moves taken by particle `(x, i)` before round
  `t`.
- `PaperLib.ProbabilityTheory.pMass`: count of particles originating at `x` located at `y` at round
  `T`.
- `PaperLib.ProbabilityTheory.cesaroHits`, `PaperLib.ProbabilityTheory.cesaroVisit`,
  `PaperLib.ProbabilityTheory.cesaroOrigin`: Cesàro move-visit kernel `I_{K, T}` over `B_K`.

## Main results

- `PaperLib.ProbabilityTheory.pPos_and_pMovedAt_shift`,
  `PaperLib.ProbabilityTheory.cesaroVisit_shift`: spatial shift equivariance under `latticeShift`
  and `arwLatticeShift`.
- `PaperLib.ProbabilityTheory.pPos_eq_of_eq_on_box`: quadratic causal-cone locality on
  `latticeBox d (R + T ^ 2 + T)`.
- `PaperLib.ProbabilityTheory.sum_pMass_le_particleCount`: particle-count upper bound at the origin
  from injectivity of the labeled configuration partition.
- `PaperLib.ProbabilityTheory.cesaroOrigin_le_odom_div`: deterministic odometer upper bound
  `cesaroOrigin d K T η₀ ω ≤ (infiniteMoveOdometer d η₀ ω 0).toNat / K` under local fixation.

## References

* L. T. Rolla and L. Tournier, *Non-fixation for biased activated random walks*, Ann. Inst. Henri
  Poincaré Probab. Stat. 54 (2018), 938–951, Proposition 2.
* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Metric and Instruction Preliminaries -/

section Preliminaries

private lemma siteInfNorm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    siteInfNorm (x + y) ≤ siteInfNorm x + siteInfNorm y := by
  rw [siteInfNorm_le_iff]
  intro i
  have hx := natAbs_le_siteInfNorm x i
  have hy := natAbs_le_siteInfNorm y i
  have htri := Int.natAbs_add_le (x i) (y i)
  dsimp only [Pi.add_apply]
  omega

private lemma flatInstr_eq_move_of_ne_sleep {V : Type*} {mv : ℕ → V} {sl : ℕ → ℕ} {u : ℕ}
    (h : flatInstr mv sl u ≠ .sleep) :
    flatInstr mv sl u = .move (mv (blockIndex sl u)) := by
  cases hfi : flatInstr mv sl u with
  | sleep => exact absurd hfi h
  | move z =>
    have hz := ((flatInstr_eq_move_iff mv sl u z).mp hfi).2
    rw [hz]

private lemma flatInstr_sub_eq_sleep_iff {d : ℕ} (mv : ℕ → Fin d → ℤ) (sl : ℕ → ℕ)
    (h : Fin d → ℤ) (u : ℕ) :
    flatInstr (fun k ↦ mv k - h) sl u = .sleep ↔ flatInstr mv sl u = .sleep := by
  rw [flatInstr_eq_sleep_iff, flatInstr_eq_sleep_iff]

end Preliminaries

/-! ### 2. Deterministic Shift-Equivariant Labeled Synchronous ARW -/

section LabeledSync

private noncomputable def relKeyCode (d : ℕ) : ((Fin d → ℤ) × ℕ) → ℕ :=
  (Encodable.ofCountable ((Fin d → ℤ) × ℕ)).encode

private lemma relKeyCode_injective (d : ℕ) : Function.Injective (relKeyCode d) :=
  (Encodable.ofCountable ((Fin d → ℤ) × ℕ)).encode_injective

private noncomputable def relAt (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (pos : (Fin d → ℤ) → ℕ → Fin d → ℤ) (s : ℕ) (z : Fin d → ℤ) : Finset ((Fin d → ℤ) × ℕ) := by
  classical
  exact ((latticeBox d s).biUnion fun δ ↦
    (Finset.range (η₀ (z + δ))).image fun j ↦ (δ, j)).filter fun p ↦ pos (z + p.1) p.2 = z

/-- Shift-equivariant indicator that labeled particle `(x, i)` moves during synchronous round `s`
given current particle positions `pos`. -/
noncomputable def pMovedAt (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (pos : (Fin d → ℤ) → ℕ → Fin d → ℤ) (s : ℕ) (x : Fin d → ℤ) (i : ℕ) : Bool := by
  classical
  let z := pos x i
  exact decide (i < η₀ x ∧ syncMoves d η₀ ω s z ∧ (x - z, i) ∈ relAt d η₀ pos s z ∧
    ∀ q ∈ relAt d η₀ pos s z, relKeyCode d (x - z, i) ≤ relKeyCode d q)

private lemma pMovedAt_eq_true_iff {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    {pos : (Fin d → ℤ) → ℕ → Fin d → ℤ} {s : ℕ} {x : Fin d → ℤ} {i : ℕ} :
    pMovedAt d η₀ ω pos s x i = true ↔
      i < η₀ x ∧ syncMoves d η₀ ω s (pos x i) ∧ (x - pos x i, i) ∈ relAt d η₀ pos s (pos x i) ∧
      ∀ q ∈ relAt d η₀ pos s (pos x i), relKeyCode d (x - pos x i, i) ≤ relKeyCode d q := by
  unfold pMovedAt; classical exact decide_eq_true_iff

/-- Position of labeled particle `(x, i)` after `s` synchronous ARW rounds. Moves are clamped to
`latticeNeighbors d` so nearest-neighbor speed bounds hold everywhere on the product space. -/
noncomputable def pPos (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    ℕ → (Fin d → ℤ) → ℕ → Fin d → ℤ
  | 0, x, _ => x
  | s + 1, x, i =>
      if pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧
          ω.move (pPos d η₀ ω s x i) (syncMoveOdom d η₀ ω s (pPos d η₀ ω s x i)) ∈
            latticeNeighbors d (pPos d η₀ ω s x i) then
        ω.move (pPos d η₀ ω s x i) (syncMoveOdom d η₀ ω s (pPos d η₀ ω s x i))
      else pPos d η₀ ω s x i

/-- Initial position of particle `(x, i)` at round `0`. -/
@[simp] theorem pPos_zero (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) (i : ℕ) : pPos d η₀ ω 0 x i = x := by rfl

/-- One-round recurrence for `pPos`. -/
theorem pPos_succ (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (s : ℕ) (x : Fin d → ℤ) (i : ℕ) :
    pPos d η₀ ω (s + 1) x i =
      if pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧
          ω.move (pPos d η₀ ω s x i) (syncMoveOdom d η₀ ω s (pPos d η₀ ω s x i)) ∈
            latticeNeighbors d (pPos d η₀ ω s x i) then
        ω.move (pPos d η₀ ω s x i) (syncMoveOdom d η₀ ω s (pPos d η₀ ω s x i))
      else pPos d η₀ ω s x i := by rfl

/-- Number of moves taken by particle `(x, i)` strictly before synchronous round `t`. -/
noncomputable def pMoveCount (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) (i : ℕ) : ℕ :=
  ((Finset.range t).filter fun s ↦ pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true).card

/-- Definitional expansion of `pMoveCount`. -/
theorem pMoveCount_def (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) (i : ℕ) :
    pMoveCount d η₀ ω t x i =
      ((Finset.range t).filter fun s ↦ pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true).card := by
  rfl

/-- At round `0`, no moves have occurred. -/
@[simp] theorem pMoveCount_zero (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) (i : ℕ) : pMoveCount d η₀ ω 0 x i = 0 := by rfl

/-- One-round recurrence for `pMoveCount`. -/
theorem pMoveCount_succ (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) (i : ℕ) :
    pMoveCount d η₀ ω (t + 1) x i = pMoveCount d η₀ ω t x i +
      if pMovedAt d η₀ ω (pPos d η₀ ω t) t x i = true then 1 else 0 := by
  rw [pMoveCount_def, pMoveCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Monotonicity of `pMoveCount` in the round index. -/
theorem pMoveCount_mono {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) (i : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pMoveCount d η₀ ω t₁ x i ≤ pMoveCount d η₀ ω t₂ x i :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- `pMoveCount` after `t` rounds is at most `t`. -/
theorem pMoveCount_le (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) (i : ℕ) : pMoveCount d η₀ ω t x i ≤ t :=
  (Finset.card_filter_le (Finset.range t) _).trans (Finset.card_range t).le

/-- Strict increase of `pMoveCount` across a round where `(x, i)` moves. -/
theorem pMoveCount_lt_of_pMovedAt {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {s t : ℕ} {x : Fin d → ℤ} {i : ℕ}
    (hs : pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true) (hst : s < t) :
    pMoveCount d η₀ ω s x i < pMoveCount d η₀ ω t x i := by
  have h1 := pMoveCount_succ d η₀ ω s x i
  rw [ite_eq_left hs] at h1
  have hmono := pMoveCount_mono η₀ ω x i (Nat.succ_le_of_lt hst)
  rw [h1] at hmono; exact hmono

/-- Uniqueness of the round at which particle `(x, i)` makes its `(k + 1)`-th move. -/
theorem pMovedAt_unique {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    {s₁ s₂ : ℕ} {x : Fin d → ℤ} {i : ℕ}
    (h₁ : pMovedAt d η₀ ω (pPos d η₀ ω s₁) s₁ x i = true)
    (h₂ : pMovedAt d η₀ ω (pPos d η₀ ω s₂) s₂ x i = true)
    (heq : pMoveCount d η₀ ω s₁ x i = pMoveCount d η₀ ω s₂ x i) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (pMoveCount_lt_of_pMovedAt h₁ hlt))
  · rfl
  · exact absurd heq (ne_of_gt (pMoveCount_lt_of_pMovedAt h₂ hgt))

/-- Every step index `k < pMoveCount d η₀ ω T x i` is attained at some moving round `s < T`. -/
theorem exists_pMovedAt_of_lt_pMoveCount {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {T k : ℕ} {x : Fin d → ℤ} {i : ℕ}
    (hk : k < pMoveCount d η₀ ω T x i) :
    ∃ s < T, pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧ pMoveCount d η₀ ω s x i = k := by
  induction T with
  | zero => simp at hk
  | succ T ih =>
    rw [pMoveCount_succ] at hk
    by_cases hm : pMovedAt d η₀ ω (pPos d η₀ ω T) T x i = true
    · rw [ite_eq_left hm] at hk
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · exact ⟨T, Nat.lt_succ_self T, hm, rfl⟩
      · rcases ih hlt with ⟨s, hsT, hms, hcs⟩
        exact ⟨s, Nat.lt_succ_of_lt hsT, hms, hcs⟩
    · rw [ite_eq_right hm, add_zero] at hk
      rcases ih hk with ⟨s, hsT, hms, hcs⟩
      exact ⟨s, Nat.lt_succ_of_lt hsT, hms, hcs⟩

/-- Displacement of `pPos` from its starting site `x` is bounded by `pMoveCount`. -/
theorem siteInfNorm_pPos_sub_le (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (s : ℕ) (x : Fin d → ℤ) (i : ℕ) :
    siteInfNorm (pPos d η₀ ω s x i - x) ≤ pMoveCount d η₀ ω s x i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pPos_succ, pMoveCount_succ]
    split_ifs with h1 h2 h2
    · rcases mem_latticeNeighbors_iff.mp h1.2 with ⟨b, hb⟩
      rw [← hb, show pPos d η₀ ω s x i + latticeSignedBasis d b - x =
        (pPos d η₀ ω s x i - x) + latticeSignedBasis d b by abel]
      exact (siteInfNorm_add_latticeSignedBasis_le _ _).trans (Nat.add_le_add_right ih 1)
    · exact absurd h1.1 h2
    · exact le_trans ih (Nat.le_succ _)
    · rw [add_zero]; exact ih

private lemma mem_relAt_iff {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    {s : ℕ} {z δ : Fin d → ℤ} {j : ℕ} :
    (δ, j) ∈ relAt d η₀ (pPos d η₀ ω s) s z ↔
      j < η₀ (z + δ) ∧ pPos d η₀ ω s (z + δ) j = z := by
  unfold relAt; classical
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  refine ⟨fun ⟨⟨δ', _, j', hj', hδ, hj⟩, hpos⟩ ↦ ?_,
    fun ⟨hj, hpos⟩ ↦ ⟨⟨δ, ?_, j, hj, rfl, rfl⟩, hpos⟩⟩
  · subst hδ; subst hj; exact ⟨hj', hpos⟩
  · rw [mem_latticeBox_iff, ← siteInfNorm_neg]
    have hneg : -δ = pPos d η₀ ω s (z + δ) j - (z + δ) := by rw [hpos]; abel
    rw [hneg]
    exact (siteInfNorm_pPos_sub_le d η₀ ω s (z + δ) j).trans (pMoveCount_le d η₀ ω s _ _)

/-- At most one labeled particle moves out of any given site `z` at synchronous round `s`. -/
theorem pMovedAt_inj_at_site {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    {pos : (Fin d → ℤ) → ℕ → Fin d → ℤ} {s : ℕ} {x₁ x₂ : Fin d → ℤ} {i₁ i₂ : ℕ}
    (h₁ : pMovedAt d η₀ ω pos s x₁ i₁ = true) (h₂ : pMovedAt d η₀ ω pos s x₂ i₂ = true)
    (hz : pos x₁ i₁ = pos x₂ i₂) : x₁ = x₂ ∧ i₁ = i₂ := by
  rcases pMovedAt_eq_true_iff.mp h₁ with ⟨_, _, hm₁, hle₁⟩
  rcases pMovedAt_eq_true_iff.mp h₂ with ⟨_, _, hm₂, hle₂⟩
  rw [hz] at hm₁ hle₁
  have hcode : relKeyCode d (x₁ - pos x₂ i₂, i₁) = relKeyCode d (x₂ - pos x₂ i₂, i₂) :=
    le_antisymm (hle₁ _ hm₂) (hle₂ _ hm₁)
  have heq := Prod.mk.inj (relKeyCode_injective d hcode)
  exact ⟨sub_left_inj.mp heq.1, heq.2⟩

/-- Whenever `(x, i)` moves at round `s`, its site `pPos d η₀ ω s x i` performs a synchronous
move and `i < η₀ x`. -/
theorem syncMoves_of_pMovedAt {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    {s : ℕ} {x : Fin d → ℤ} {i : ℕ}
    (h : pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true) :
    i < η₀ x ∧ syncMoves d η₀ ω s (pPos d η₀ ω s x i) := by
  rcases pMovedAt_eq_true_iff.mp h with ⟨hi, hsm, _, _⟩
  exact ⟨hi, hsm⟩

private lemma exists_mover_of_nonempty {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    {s : ℕ} {z : Fin d → ℤ} (hne : (relAt d η₀ (pPos d η₀ ω s) s z).Nonempty)
    (hmv : syncMoves d η₀ ω s z) :
    ∃ p ∈ relAt d η₀ (pPos d η₀ ω s) s z,
      pMovedAt d η₀ ω (pPos d η₀ ω s) s (z + p.1) p.2 = true := by
  classical
  rcases Finset.exists_min_image (relAt d η₀ (pPos d η₀ ω s) s z) (relKeyCode d) hne with
    ⟨p, hp, hmin⟩
  rcases mem_relAt_iff.mp hp with ⟨hj', hpos⟩
  have hsub : z + p.1 - pPos d η₀ ω s (z + p.1) p.2 = p.1 := by rw [hpos]; abel
  refine ⟨p, hp, pMovedAt_eq_true_iff.mpr ⟨hj', hpos.symm ▸ hmv, ?_, ?_⟩⟩
  · rw [hsub, hpos]; exact hp
  · intro q hq
    rw [hpos] at hq
    rw [hsub]
    exact hmin q hq

private lemma card_relAt_eq_particleCount {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z)
    (s : ℕ) (z : Fin d → ℤ) :
    (relAt d η₀ (pPos d η₀ ω s) s z).card = (syncConfig d η₀ ω s z).particleCount := by
  classical
  induction s generalizing z with
  | zero =>
    have hbij : (Finset.range (η₀ z)).card = (relAt d η₀ (pPos d η₀ ω 0) 0 z).card := by
      refine Finset.card_bij (fun j _ ↦ ((0 : Fin d → ℤ), j))
        (fun j hj ↦ mem_relAt_iff.mpr ⟨by simpa using Finset.mem_range.mp hj, by simp⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) fun p hp ↦ ?_
      rcases mem_relAt_iff.mp hp with ⟨hj, hpos⟩
      simp only [pPos_zero] at hpos
      have hp1 : p.1 = 0 := add_left_cancel (hpos.trans (add_zero z).symm)
      exact ⟨p.2, Finset.mem_range.mpr (by simpa [hp1] using hj), Prod.ext hp1.symm rfl⟩
    have h0 : syncConfig d η₀ ω 0 z = initConfig η₀ z := syncConfig_zero d η₀ ω z
    rw [← hbij, Finset.card_range, h0, particleCount_initConfig]
  | succ s ih =>
    let pos := pPos d η₀ ω s
    let staySet := (relAt d η₀ pos s z).filter fun p ↦ pMovedAt d η₀ ω pos s (z + p.1) p.2 = false
    let inNbrs := (latticeNeighbors d z).filter fun y ↦
      (syncConfig d η₀ ω s y).IsActive ∧ syncInstr d η₀ ω s y = .move z
    have hstay_card : staySet.card =
        (syncConfig d η₀ ω s z).particleCount - if syncMoves d η₀ ω s z then 1 else 0 := by
      by_cases hmv : syncMoves d η₀ ω s z
      · rw [ite_eq_left hmv]
        have hpos_pc : 0 < (syncConfig d η₀ ω s z).particleCount := by
          rcases ARWState.isActive_iff_exists.mp hmv.1 with ⟨n, hn⟩; rw [hn]; exact Nat.succ_pos n
        rcases exists_mover_of_nonempty (Finset.card_pos.mp (by rw [ih z]; exact hpos_pc)) hmv with
          ⟨p₀, hp₀, hmp₀⟩
        have heq_erase : staySet = (relAt d η₀ pos s z).erase p₀ := by
          ext q; simp only [staySet, Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hq, hmf⟩ ↦ ⟨fun he ↦ ?_, hq⟩, fun ⟨hne_q, hq⟩ ↦ ⟨hq, ?_⟩⟩
          · rw [he] at hmf
            exact Bool.false_ne_true (hmf.symm.trans hmp₀)
          · by_contra hmt; simp only [Bool.not_eq_false] at hmt
            have hqpos := (mem_relAt_iff.mp hq).2
            have hppos := (mem_relAt_iff.mp hp₀).2
            rcases pMovedAt_inj_at_site hmt hmp₀ (hqpos.trans hppos.symm) with ⟨hx, hi⟩
            exact hne_q (Prod.ext (add_left_cancel hx) hi)
        rw [heq_erase, Finset.card_erase_of_mem hp₀, ih z]
      · rw [ite_eq_right hmv, Nat.sub_zero, ← ih z]
        have heq_all : staySet = relAt d η₀ pos s z := Finset.filter_eq_self.mpr fun p hp ↦ by
          by_contra hmt; simp only [Bool.not_eq_false] at hmt
          have hppos := (mem_relAt_iff.mp hp).2
          have hmvy := (pMovedAt_eq_true_iff.mp hmt).2.1
          dsimp only [pos] at hmvy
          rw [hppos] at hmvy; exact hmv hmvy
        rw [heq_all]
    have hin_mover : ∀ y ∈ inNbrs, ∃ q ∈ relAt d η₀ pos s y,
        pMovedAt d η₀ ω pos s (y + q.1) q.2 = true ∧
        ω.move y (syncMoveOdom d η₀ ω s y) = z := fun y hy ↦ by
      rcases (Finset.mem_filter.mp hy).2 with ⟨ha, hι⟩
      have hns : syncInstr d η₀ ω s y ≠ .sleep := by rw [hι]; intro h; cases h
      have hmvy : syncMoves d η₀ ω s y := ⟨ha, hns⟩
      have htgt : ω.move y (syncMoveOdom d η₀ ω s y) = z := by
        rw [syncInstr_def] at hι
        exact ((flatInstr_eq_move_iff _ _ _ _).mp hι).2
      have hpos_pc : 0 < (syncConfig d η₀ ω s y).particleCount := by
        rcases ARWState.isActive_iff_exists.mp ha with ⟨n, hn⟩; rw [hn]; exact Nat.succ_pos n
      rcases exists_mover_of_nonempty (Finset.card_pos.mp (by rw [ih y]; exact hpos_pc)) hmvy with
        ⟨q, hq, hmq⟩
      exact ⟨q, hq, hmq, htgt⟩
    choose qOf hqOf_mem hqOf_mv hqOf_tgt using hin_mover
    let mapIn (y : Fin d → ℤ) : (Fin d → ℤ) × ℕ :=
      if hy : y ∈ inNbrs then (y + (qOf y hy).1 - z, (qOf y hy).2) else (0, 0)
    have hmapIn_mem : ∀ y ∈ inNbrs, mapIn y ∈ relAt d η₀ (pPos d η₀ ω (s + 1)) (s + 1) z := by
      intro y hy
      simp only [mapIn, hy, ↓reduceDIte]
      rw [mem_relAt_iff]
      rcases mem_relAt_iff.mp (hqOf_mem y hy) with ⟨hj, hpos_y⟩
      have hzadd : z + (y + (qOf y hy).1 - z) = y + (qOf y hy).1 := by abel
      rw [hzadd]
      refine ⟨hj, ?_⟩
      rw [pPos_succ, ite_eq_left ⟨hqOf_mv y hy, hω _ _⟩, hpos_y, hqOf_tgt y hy]
    have hmapIn_inj : Set.InjOn mapIn ↑inNbrs := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have hy₁' : y₁ ∈ inNbrs := hy₁; have hy₂' : y₂ ∈ inNbrs := hy₂
      simp only [mapIn, hy₁', hy₂', ↓reduceDIte, Prod.mk.injEq] at heq
      have hx_eq : y₁ + (qOf y₁ hy₁').1 = y₂ + (qOf y₂ hy₂').1 := by
        have h1 : z + (y₁ + (qOf y₁ hy₁').1 - z) = z + (y₂ + (qOf y₂ hy₂').1 - z) := by
          rw [heq.1]
        abel_nf at h1; exact h1
      have hp₁ := (mem_relAt_iff.mp (hqOf_mem y₁ hy₁')).2
      have hp₂ := (mem_relAt_iff.mp (hqOf_mem y₂ hy₂')).2
      rw [hx_eq, heq.2] at hp₁
      exact hp₁.symm.trans hp₂
    have hstay_sub : staySet ⊆ relAt d η₀ (pPos d η₀ ω (s + 1)) (s + 1) z := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpr, hmf⟩
      rcases mem_relAt_iff.mp hpr with ⟨hj, hpos_z⟩
      refine mem_relAt_iff.mpr ⟨hj, ?_⟩
      rw [pPos_succ, ite_eq_right (fun hc ↦ Bool.false_ne_true (hmf.symm.trans hc.1)), hpos_z]
    have hdisj : Disjoint staySet (inNbrs.image mapIn) :=
      Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases Finset.mem_filter.mp hp₁ with ⟨_, hmf⟩
        rcases Finset.mem_image.mp hp₂ with ⟨y, hy, rfl⟩
        simp only [mapIn, hy, ↓reduceDIte] at hmf
        have hzadd : z + (y + (qOf y hy).1 - z) = y + (qOf y hy).1 := by abel
        rw [hzadd, hqOf_mv y hy] at hmf; cases hmf
    have hunion : relAt d η₀ (pPos d η₀ ω (s + 1)) (s + 1) z = staySet ∪ inNbrs.image mapIn := by
      ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ (Finset.mem_union.mp hp).elim
        (fun h ↦ hstay_sub h) (fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩; exact hmapIn_mem y hy)⟩
      rcases mem_relAt_iff.mp hp with ⟨hj, hpos_succ⟩
      rw [pPos_succ] at hpos_succ
      by_cases hmv : pMovedAt d η₀ ω pos s (z + p.1) p.2 = true
      · rw [ite_eq_left ⟨hmv, hω _ _⟩] at hpos_succ
        set y := pos (z + p.1) p.2
        have hnbr_z : z ∈ latticeNeighbors d y := hpos_succ ▸ hω y _
        have hy_nbr : y ∈ latticeNeighbors d z := latticeNeighbors_symm.mp hnbr_z
        have hmvy : syncMoves d η₀ ω s y := (pMovedAt_eq_true_iff.mp hmv).2.1
        have hι : syncInstr d η₀ ω s y = .move z := by
          rw [syncInstr_def]
          have hns : flatInstr (ω.move y) (ω.sleep y) (syncFlatOdom d η₀ ω s y) ≠ .sleep := by
            rw [← syncInstr_def]; exact hmvy.2
          rw [flatInstr_eq_move_of_ne_sleep hns, ← syncMoveOdom_def]
          exact congrArg ARWInstr.move hpos_succ
        have hy_in : y ∈ inNbrs := Finset.mem_filter.mpr ⟨hy_nbr, hmvy.1, hι⟩
        have hp_y := (mem_relAt_iff.mp (hqOf_mem y hy_in)).2
        rcases pMovedAt_inj_at_site hmv (hqOf_mv y hy_in) hp_y.symm with ⟨hx_eq, hi_eq⟩
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨y, hy_in, ?_⟩
        simp only [mapIn, hy_in, ↓reduceDIte, ← hx_eq, ← hi_eq]
        exact Prod.ext (by abel_nf) rfl
      · rw [ite_eq_right (fun hc ↦ hmv hc.1)] at hpos_succ
        simp only [Bool.not_eq_true] at hmv
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨mem_relAt_iff.mpr ⟨hj, hpos_succ⟩, hmv⟩)
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hmapIn_inj,
      hstay_card, show inNbrs.card = syncInCount d η₀ ω s z by rw [syncInCount_def],
      particleCount_syncConfig_succ]

end LabeledSync

/-! ### 3. Shift Equivariance, Causal-Cone Locality, and Joint Measurability -/

section ShiftAndLocality

/-- Spatial shift equivariance of `pPos` and `pMovedAt` under `latticeShift` and
`arwLatticeShift`. -/
theorem pPos_and_pMovedAt_shift {d : ℕ} (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (s : ℕ) :
    (∀ x i, pPos d (latticeShift h η₀) (arwLatticeShift h ω) s x i =
      pPos d η₀ ω s (x + h) i - h) ∧
    (∀ x i, pMovedAt d (latticeShift h η₀) (arwLatticeShift h ω)
        (pPos d (latticeShift h η₀) (arwLatticeShift h ω) s) s x i =
      pMovedAt d η₀ ω (pPos d η₀ ω s) s (x + h) i) := by
  induction s with
  | zero =>
    have hpos0 : ∀ x i, pPos d (latticeShift h η₀) (arwLatticeShift h ω) 0 x i =
        pPos d η₀ ω 0 (x + h) i - h := fun x _ ↦ by simp
    refine ⟨hpos0, fun x i ↦ ?_⟩
    have hrel : ∀ z, relAt d (latticeShift h η₀)
        (pPos d (latticeShift h η₀) (arwLatticeShift h ω) 0) 0 z =
        relAt d η₀ (pPos d η₀ ω 0) 0 (z + h) := fun z ↦ by
      ext ⟨δ, j⟩; simp only [mem_relAt_iff, latticeShift_apply, pPos_zero]
      have hadd : z + δ + h = z + h + δ := by abel
      exact ⟨fun ⟨hj, he⟩ ↦ ⟨by rwa [hadd] at hj, by rw [← hadd, he]⟩,
        fun ⟨hj, he⟩ ↦ ⟨by rwa [← hadd] at hj,
          add_right_cancel (hadd.trans he)⟩⟩
    rw [Bool.eq_iff_iff, pMovedAt_eq_true_iff, pMovedAt_eq_true_iff]
    simp only [pPos_zero, latticeShift_apply, sub_self, hrel x]
    have hsm : syncMoves d (latticeShift h η₀) (arwLatticeShift h ω) 0 x ↔
        syncMoves d η₀ ω 0 (x + h) := by
      rw [syncMoves_def, syncMoves_def, latticeShift_def,
        syncConfig_shift, syncInstr_def, syncInstr_def,
        show (arwLatticeShift h ω).move x = fun k ↦ ω.move (x + h) k - h from rfl,
        show (arwLatticeShift h ω).sleep x = ω.sleep (x + h) from rfl, syncFlatOdom_shift]
      refine and_congr_right fun _ ↦ not_congr ?_
      exact flatInstr_sub_eq_sleep_iff _ _ h _
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hsm.mp h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hsm.mpr h2, h3, h4⟩⟩
  | succ s ih =>
    have hpos_s : ∀ x i, pPos d (latticeShift h η₀) (arwLatticeShift h ω) (s + 1) x i =
        pPos d η₀ ω (s + 1) (x + h) i - h := fun x i ↦ by
      rw [pPos_succ, pPos_succ, ih.2 x i, ih.1 x i]
      set z₀ := pPos d η₀ ω s (x + h) i
      have hsh_m : syncMoveOdom d (latticeShift h η₀) (arwLatticeShift h ω) s (z₀ - h) =
          syncMoveOdom d η₀ ω s z₀ := by
        rw [latticeShift_def, syncMoveOdom_shift, sub_add_cancel]
      have hnbr_iff : (arwLatticeShift h ω).move (z₀ - h) (syncMoveOdom d η₀ ω s z₀) ∈
          latticeNeighbors d (z₀ - h) ↔
          ω.move z₀ (syncMoveOdom d η₀ ω s z₀) ∈ latticeNeighbors d z₀ := by
        rw [arwLatticeShift_move, sub_add_cancel, mem_latticeNeighbors_iff,
          mem_latticeNeighbors_iff]
        exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, by
            funext coord; have hc := congrFun hb coord
            dsimp only [Pi.add_apply, Pi.sub_apply] at hc ⊢; omega⟩,
          fun ⟨b, hb⟩ ↦ ⟨b, by
            funext coord; have hc := congrFun hb coord
            dsimp only [Pi.add_apply, Pi.sub_apply] at hc ⊢; omega⟩⟩
      rw [hsh_m]
      by_cases hc : pMovedAt d η₀ ω (pPos d η₀ ω s) s (x + h) i = true ∧
          ω.move z₀ (syncMoveOdom d η₀ ω s z₀) ∈ latticeNeighbors d z₀
      · rw [ite_eq_left ⟨hc.1, hnbr_iff.mpr hc.2⟩, ite_eq_left hc, arwLatticeShift_move,
          sub_add_cancel]
      · rw [ite_eq_right fun hc' ↦ hc ⟨hc'.1, hnbr_iff.mp hc'.2⟩, ite_eq_right hc]
    refine ⟨hpos_s, fun x i ↦ ?_⟩
    have hrel : ∀ z, relAt d (latticeShift h η₀)
        (pPos d (latticeShift h η₀) (arwLatticeShift h ω) (s + 1)) (s + 1) z =
        relAt d η₀ (pPos d η₀ ω (s + 1)) (s + 1) (z + h) := fun z ↦ by
      ext ⟨δ, j⟩; simp only [mem_relAt_iff, latticeShift_apply, hpos_s]
      have hadd : z + δ + h = z + h + δ := by abel
      exact ⟨fun ⟨hj, he⟩ ↦ ⟨by simpa [hadd] using hj, by rw [← hadd, sub_eq_iff_eq_add.mp he]⟩,
        fun ⟨hj, he⟩ ↦ ⟨by simpa [hadd] using hj, by rw [hadd, he, add_sub_cancel_right]⟩⟩
    rw [Bool.eq_iff_iff, pMovedAt_eq_true_iff, pMovedAt_eq_true_iff, hpos_s x i]
    set z₀ := pPos d η₀ ω (s + 1) (x + h) i
    have hdiff : x - (z₀ - h) = x + h - z₀ := by abel
    have hzh : z₀ - h + h = z₀ := sub_add_cancel z₀ h
    have hsm : syncMoves d (latticeShift h η₀) (arwLatticeShift h ω) (s + 1) (z₀ - h) ↔
        syncMoves d η₀ ω (s + 1) z₀ := by
      rw [syncMoves_def, syncMoves_def, latticeShift_def,
        syncConfig_shift, hzh, syncInstr_def, syncInstr_def,
        show (arwLatticeShift h ω).move (z₀ - h) = fun k ↦ ω.move (z₀ - h + h) k - h from rfl,
        show (arwLatticeShift h ω).sleep (z₀ - h) = ω.sleep (z₀ - h + h) from rfl,
        syncFlatOdom_shift, hzh]
      refine and_congr_right fun _ ↦ not_congr ?_
      exact flatInstr_sub_eq_sleep_iff _ _ h _
    rw [hdiff, hrel (z₀ - h), hzh, latticeShift_apply]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hsm.mp h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hsm.mpr h2, h3, h4⟩⟩

/-- Spatial shift equivariance of `pMoveCount`. -/
theorem pMoveCount_shift {d : ℕ} (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (t : ℕ) (x : Fin d → ℤ) (i : ℕ) :
    pMoveCount d (latticeShift h η₀) (arwLatticeShift h ω) t x i =
      pMoveCount d η₀ ω t (x + h) i := by
  rw [pMoveCount_def, pMoveCount_def]; congr 1; ext s
  simp only [Finset.mem_filter, (pPos_and_pMovedAt_shift h η₀ ω s).2 x i]

/-- Whole-space `< syncMoveOdom` congruence for `pPos`, `pMovedAt`, and `pMoveCount`. -/
theorem pPos_congr_of_move_lt {d t : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {ω₁ ω₂ : ARWStack (Fin d → ℤ)} (hsleep : ω₁.sleep = ω₂.sleep)
    (hmove : ∀ y, ∀ j < syncMoveOdom d η₀ ω₁ t y, ω₁.move y j = ω₂.move y j) :
    ∀ s ≤ t, (∀ x i, pPos d η₀ ω₁ s x i = pPos d η₀ ω₂ s x i) ∧
      (∀ x i, pMovedAt d η₀ ω₁ (pPos d η₀ ω₁ s) s x i =
        pMovedAt d η₀ ω₂ (pPos d η₀ ω₂ s) s x i) ∧
      (∀ x i, pMoveCount d η₀ ω₁ s x i = pMoveCount d η₀ ω₂ s x i) := by
  have hsync := sync_congr_of_move_lt (d := d) (t := t) (η₀ := η₀) hsleep hmove
  have hsm_iff : ∀ s ≤ t, ∀ z, syncMoves d η₀ ω₁ s z ↔ syncMoves d η₀ ω₂ s z := fun s hs z ↦ by
    rw [syncMoves_def, syncMoves_def, (hsync s hs z).2]
    refine and_congr_right fun _ ↦ not_congr ?_
    rw [syncInstr_def, syncInstr_def, ← (hsync s hs z).1, hsleep,
      flatInstr_eq_sleep_iff, flatInstr_eq_sleep_iff]
  intro s hs
  induction s with
  | zero =>
    refine ⟨fun x i ↦ by rw [pPos_zero, pPos_zero], fun x i ↦ ?_,
      fun x i ↦ by rw [pMoveCount_zero, pMoveCount_zero]⟩
    have hp0 : pPos d η₀ ω₁ 0 = pPos d η₀ ω₂ 0 :=
      funext fun y ↦ funext fun j ↦ by rw [pPos_zero, pPos_zero]
    rw [Bool.eq_iff_iff, pMovedAt_eq_true_iff, pMovedAt_eq_true_iff, hp0]
    simp only [pPos_zero, hsm_iff 0 hs x]
  | succ s ih =>
    rcases ih (Nat.le_of_succ_le hs) with ⟨ihp, ihm, ihc⟩
    have hp_next : ∀ x i, pPos d η₀ ω₁ (s + 1) x i = pPos d η₀ ω₂ (s + 1) x i := fun x i ↦ by
      rw [pPos_succ, pPos_succ, ← ihm x i, ← ihp x i]
      by_cases hmv : pMovedAt d η₀ ω₁ (pPos d η₀ ω₁ s) s x i = true
      · have hz_mv : syncMoves d η₀ ω₁ s (pPos d η₀ ω₁ s x i) := (pMovedAt_eq_true_iff.mp hmv).2.1
        have hmo_eq : syncMoveOdom d η₀ ω₁ s (pPos d η₀ ω₁ s x i) =
            syncMoveOdom d η₀ ω₂ s (pPos d η₀ ω₁ s x i) := by
          rw [syncMoveOdom_def, syncMoveOdom_def, hsleep, (hsync s (Nat.le_of_succ_le hs) _).1]
        have hlt : syncMoveOdom d η₀ ω₁ s (pPos d η₀ ω₁ s x i) <
            syncMoveOdom d η₀ ω₁ t (pPos d η₀ ω₁ s x i) := by
          have h1 := syncMoveOdom_succ d η₀ ω₁ s (pPos d η₀ ω₁ s x i)
          rw [ite_eq_left hz_mv] at h1
          have h2 := syncMoveOdom_mono d η₀ ω₁ (pPos d η₀ ω₁ s x i) hs
          omega
        rw [← hmo_eq, hmove _ _ hlt]
      · rw [ite_eq_right (fun hc ↦ hmv hc.1), ite_eq_right (fun hc ↦ hmv hc.1)]
    have hpos_fun : pPos d η₀ ω₁ (s + 1) = pPos d η₀ ω₂ (s + 1) :=
      funext fun x ↦ funext fun i ↦ hp_next x i
    refine ⟨hp_next, fun x i ↦ ?_, fun x i ↦ by rw [pMoveCount_succ, pMoveCount_succ, ihc, ihm]⟩
    rw [Bool.eq_iff_iff, pMovedAt_eq_true_iff, pMovedAt_eq_true_iff, hpos_fun]
    simp only [hsm_iff (s + 1) hs]

/-- Quadratic causal-cone locality: `pPos` and `pMoveCount` inside `latticeBox d R` up to round `T`
depend only on `η`, `ω.sleep` (`< T`), and `ω.move` (`< syncMoveOdom ... T`) on
`latticeBox d (R + T ^ 2 + T)`. -/
theorem pPos_eq_of_eq_on_box {d R T : ℕ} {η₁ η₂ : (Fin d → ℤ) → ℕ}
    {ω₁ ω₂ : ARWStack (Fin d → ℤ)}
    (hη : ∀ y ∈ latticeBox d (R + T ^ 2 + T), η₁ y = η₂ y)
    (hsleep : ∀ y ∈ latticeBox d (R + T ^ 2 + T), ∀ k < T, ω₁.sleep y k = ω₂.sleep y k)
    (hmove : ∀ y ∈ latticeBox d (R + T ^ 2 + T),
      ∀ j < syncMoveOdom d η₁ ω₁ T y, ω₁.move y j = ω₂.move y j) :
    ∀ s ≤ T, ∀ x ∈ latticeBox d (R + (T ^ 2 - s ^ 2)), ∀ i,
      pPos d η₁ ω₁ s x i = pPos d η₂ ω₂ s x i ∧
      pMoveCount d η₁ ω₁ s x i = pMoveCount d η₂ ω₂ s x i := by
  have hsync := sync_congr_of_move_lt_on_box (d := d) (R := R + T ^ 2) (t := T)
    (by simpa [add_assoc] using hη) (by simpa [add_assoc] using hsleep)
    (by simpa [add_assoc] using hmove)
  have hsm_iff : ∀ s < T, ∀ z ∈ latticeBox d (R + T ^ 2),
      syncMoves d η₁ ω₁ s z ↔ syncMoves d η₂ ω₂ s z := fun s hs z hz ↦ by
    have hz' : z ∈ latticeBox d (R + T ^ 2 + (T - s)) := latticeBox_mono (by omega) hz
    have hsc := hsync s hs.le z hz'
    rw [syncMoves_def, syncMoves_def, hsc.2]
    refine and_congr_right fun _ ↦ not_congr ?_
    rw [syncInstr_def, syncInstr_def, ← hsc.1]
    exact flatInstr_eq_sleep_congr fun k hk ↦ hsleep z (latticeBox_mono (by omega) hz) k
      (lt_of_le_of_lt hk (lt_of_le_of_lt (syncFlatOdom_le d η₁ ω₁ s z) hs))
  intro s hs
  induction s with
  | zero =>
    intro x _ i
    exact ⟨by rw [pPos_zero, pPos_zero], by rw [pMoveCount_zero, pMoveCount_zero]⟩
  | succ s ih =>
    intro x hx i
    have hs_le : s ≤ T := Nat.le_of_succ_le hs
    have ih' := ih hs_le
    have hsq : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
    have hsT : s ^ 2 + 2 * s + 1 ≤ T ^ 2 := by rw [← hsq]; exact Nat.pow_le_pow_left hs 2
    have hx_norm : siteInfNorm x ≤ R + (T ^ 2 - (s ^ 2 + 2 * s + 1)) := by
      have h := mem_latticeBox_iff.mp hx; rwa [hsq] at h
    have hx_prev : x ∈ latticeBox d (R + (T ^ 2 - s ^ 2)) := mem_latticeBox_iff.mpr (by omega)
    rcases ih' x hx_prev i with ⟨ihp, ihc⟩
    set z := pPos d η₁ ω₁ s x i
    have hz_norm : siteInfNorm z ≤ R + T ^ 2 - s ^ 2 - s - 1 := by
      have h1 : siteInfNorm (z - x) ≤ s :=
        (siteInfNorm_pPos_sub_le d η₁ ω₁ s x i).trans (pMoveCount_le d η₁ ω₁ s x i)
      have h3 : siteInfNorm z ≤ siteInfNorm (z - x) + siteInfNorm x := by
        simpa [sub_add_cancel] using siteInfNorm_add_le (z - x) x
      omega
    have hz_mid : z ∈ latticeBox d (R + T ^ 2) := mem_latticeBox_iff.mpr (by omega)
    have hz_big : z ∈ latticeBox d (R + T ^ 2 + T) := mem_latticeBox_iff.mpr (by omega)
    have hx_big : x ∈ latticeBox d (R + T ^ 2 + T) := mem_latticeBox_iff.mpr (by omega)
    have hrel_z : relAt d η₁ (pPos d η₁ ω₁ s) s z = relAt d η₂ (pPos d η₂ ω₂ s) s z := by
      ext ⟨δ, j⟩; simp only [mem_relAt_iff]
      by_cases hδ : siteInfNorm δ ≤ s
      · have hzδ_in : z + δ ∈ latticeBox d (R + (T ^ 2 - s ^ 2)) := by
          rw [mem_latticeBox_iff]
          have h1 := siteInfNorm_add_le z δ; omega
        rw [hη (z + δ) (latticeBox_mono (by omega) hzδ_in), (ih' (z + δ) hzδ_in j).1]
      · push Not at hδ
        have hnot1 : pPos d η₁ ω₁ s (z + δ) j ≠ z := fun heq ↦ by
          have h1 := (siteInfNorm_pPos_sub_le d η₁ ω₁ s (z + δ) j).trans
            (pMoveCount_le d η₁ ω₁ s _ _)
          rw [heq, show z - (z + δ) = -δ by abel, siteInfNorm_neg] at h1; omega
        have hnot2 : pPos d η₂ ω₂ s (z + δ) j ≠ z := fun heq ↦ by
          have h1 := (siteInfNorm_pPos_sub_le d η₂ ω₂ s (z + δ) j).trans
            (pMoveCount_le d η₂ ω₂ s _ _)
          rw [heq, show z - (z + δ) = -δ by abel, siteInfNorm_neg] at h1; omega
        simp [hnot1, hnot2]
    have hmv_eq : pMovedAt d η₁ ω₁ (pPos d η₁ ω₁ s) s x i =
        pMovedAt d η₂ ω₂ (pPos d η₂ ω₂ s) s x i := by
      rw [Bool.eq_iff_iff, pMovedAt_eq_true_iff, pMovedAt_eq_true_iff, ← ihp, hη x hx_big,
        hsm_iff s hs z hz_mid, hrel_z]
    refine ⟨?_, by rw [pMoveCount_succ, pMoveCount_succ, ihc, hmv_eq]⟩
    rw [pPos_succ, pPos_succ, ← hmv_eq, ← ihp]
    by_cases hmv : pMovedAt d η₁ ω₁ (pPos d η₁ ω₁ s) s x i = true
    · have hz_box : z ∈ latticeBox d (R + T ^ 2 + (T - s)) := mem_latticeBox_iff.mpr (by omega)
      have hmo_eq : syncMoveOdom d η₁ ω₁ s z = syncMoveOdom d η₂ ω₂ s z := by
        rw [syncMoveOdom_def, syncMoveOdom_def, (hsync s hs_le z hz_box).1]
        exact blockIndex_congr fun k hk ↦ hsleep z hz_big k
          (lt_of_le_of_lt hk (lt_of_le_of_lt (syncFlatOdom_le d η₂ ω₂ s z) hs))
      have hz_mv : syncMoves d η₁ ω₁ s z := (pMovedAt_eq_true_iff.mp hmv).2.1
      have hlt : syncMoveOdom d η₁ ω₁ s z < syncMoveOdom d η₁ ω₁ T z := by
        have h1 := syncMoveOdom_succ d η₁ ω₁ s z; rw [ite_eq_left hz_mv] at h1
        have h2 := syncMoveOdom_mono d η₁ ω₁ z hs; omega
      rw [← hmo_eq, hmove z hz_big _ hlt]
    · rw [ite_eq_right (fun hc ↦ hmv hc.1), ite_eq_right (fun hc ↦ hmv hc.1)]

/-- Joint measurability of `pPos` and `pMoveCount` on the product configuration-stack space. -/
theorem measurable_pPos_and_count_prod {d : ℕ} (s : ℕ) (x : Fin d → ℤ) (i : ℕ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ pPos d q.1 q.2 s x i) ∧
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ pMoveCount d q.1 q.2 s x i) := by
  let R := siteInfNorm x
  let B := latticeBox d (R + s ^ 2 + s)
  let proj : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) →
      (↥B → ℕ) × (↥B × Fin s → Fin d → ℤ) × (↥B × Fin s → ℕ) :=
    fun q ↦ (fun z ↦ q.1 z.val, fun p ↦ q.2.move p.1.val p.2.val,
      fun p ↦ q.2.sleep p.1.val p.2.val)
  have hproj : Measurable proj :=
    (Measurable.of_eval fun z : ↥B ↦ (measurable_pi_apply z.val).comp measurable_fst).prodMk
    ((Measurable.of_eval fun p : ↥B × Fin s ↦
      (measurable_pi_apply p.2.val).comp
        ((measurable_pi_apply p.1.val).comp (measurable_move.comp measurable_snd))).prodMk
    (Measurable.of_eval fun p : ↥B × Fin s ↦
      (measurable_pi_apply p.2.val).comp
        ((measurable_pi_apply p.1.val).comp (measurable_sleep.comp measurable_snd))))
  let extQ : (↥B → ℕ) × (↥B × Fin s → Fin d → ℤ) × (↥B × Fin s → ℕ) →
      ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) := fun v ↦
    (fun z ↦ if hz : z ∈ B then v.1 ⟨z, hz⟩ else 0,
     ⟨fun z k ↦ if hz : z ∈ B then if hk : k < s then v.2.1 (⟨z, hz⟩, ⟨k, hk⟩) else 0 else 0,
      fun z k ↦ if hz : z ∈ B then if hk : k < s then v.2.2 (⟨z, hz⟩, ⟨k, hk⟩) else 0 else 0⟩)
  have heq : ∀ q, pPos d q.1 q.2 s x i = pPos d (extQ (proj q)).1 (extQ (proj q)).2 s x i ∧
      pMoveCount d q.1 q.2 s x i = pMoveCount d (extQ (proj q)).1 (extQ (proj q)).2 s x i :=
    fun q ↦ pPos_eq_of_eq_on_box (R := R) (T := s)
      (fun z hz ↦ by simp [extQ, proj, B, hz])
      (fun z hz k hk ↦ by simp [extQ, proj, B, hz, hk])
      (fun z hz j hj ↦ by
        have hjs : j < s := lt_of_lt_of_le hj (syncMoveOdom_le d q.1 q.2 s z)
        simp [extQ, proj, B, hz, hjs])
      s le_rfl x (mem_latticeBox_iff.mpr (by omega)) i
  exact ⟨by rw [show (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ pPos d q.1 q.2 s x i) =
      (fun v ↦ pPos d (extQ v).1 (extQ v).2 s x i) ∘ proj from funext fun q ↦ (heq q).1]
            exact Measurable.of_discrete.comp hproj,
    by rw [show (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ pMoveCount d q.1 q.2 s x i) =
      (fun v ↦ pMoveCount d (extQ v).1 (extQ v).2 s x i) ∘ proj from funext fun q ↦ (heq q).2]
       exact Measurable.of_discrete.comp hproj⟩

/-- Joint measurability of `pMovedAt` on the product configuration-stack space. -/
theorem measurable_pMovedAt_prod {d : ℕ} (s : ℕ) (x : Fin d → ℤ) (i : ℕ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      pMovedAt d q.1 q.2 (pPos d q.1 q.2 s) s x i) := by
  have heq : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      pMovedAt d q.1 q.2 (pPos d q.1 q.2 s) s x i) =
      fun q ↦ decide (pMoveCount d q.1 q.2 s x i < pMoveCount d q.1 q.2 (s + 1) x i) := by
    funext q; rw [pMoveCount_succ]
    cases pMovedAt d q.1 q.2 (pPos d q.1 q.2 s) s x i <;> simp
  rw [heq]
  exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ decide (p.1 < p.2))).comp
    ((measurable_pPos_and_count_prod s x i).2.prodMk (measurable_pPos_and_count_prod (s + 1) x i).2)

end ShiftAndLocality

/-! ### 4. Labeled Transport Mass `pMass` and Cesàro Move-Visit Kernel -/

section MassAndCesaro

/-- Count of particles starting at `x` that occupy site `y` after `T` synchronous rounds. -/
noncomputable def pMass (d T : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x y : Fin d → ℤ) : ℕ := by
  classical
  exact ((Finset.range (η₀ x)).filter fun i ↦ pPos d η₀ ω T x i = y).card

/-- Definitional expansion of `pMass`. -/
theorem pMass_def (d T : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x y : Fin d → ℤ) :
    pMass d T η₀ ω x y =
      (by classical exact ((Finset.range (η₀ x)).filter fun i ↦ pPos d η₀ ω T x i = y).card) := by
  rfl

/-- `pMass d T η₀ ω x y` never exceeds `η₀ x`. -/
theorem pMass_le_eval (d T : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x y : Fin d → ℤ) : pMass d T η₀ ω x y ≤ η₀ x := by
  rw [pMass_def]; classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- Joint measurability of `pMass` on `((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)`. -/
theorem measurable_pMass_prod (d T : ℕ) (x y : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ pMass d T q.1 q.2 x y) := by
  intro A _
  have hpre : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      pMass d T q.1 q.2 x y) ⁻¹' A =
      ⋃ n : ℕ, ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ q.1 x) ⁻¹' {n}) ∩
        ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
          ∑ i ∈ Finset.range n, if pPos d q.1 q.2 T x i = y then (1 : ℕ) else 0) ⁻¹' A) := by
    ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨q.1 x, rfl, ?_⟩, fun ⟨n, hn, h⟩ ↦ ?_⟩
    · classical simpa only [pMass_def, Finset.card_filter] using h
    · subst hn; classical simpa only [pMass_def, Finset.card_filter] using h
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hm1 : MeasurableSet
      ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ q.1 x) ⁻¹' {n}) :=
    ((measurable_pi_apply x).comp measurable_fst) (measurableSet_singleton n)
  refine hm1.inter ?_
  refine (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurable_pPos_and_count_prod T x i).1 (measurableSet_singleton y))
    measurable_const measurable_const) MeasurableSet.of_discrete

/-- Spatial shift equivariance of `pMass`. -/
theorem pMass_shift {d T : ℕ} (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) :
    pMass d T (latticeShift h η₀) (arwLatticeShift h ω) x y =
      pMass d T η₀ ω (x + h) (y + h) := by
  rw [pMass_def, pMass_def]; classical
  rw [latticeShift_apply]; congr 1; ext i
  simp only [Finset.mem_filter, (pPos_and_pMovedAt_shift h η₀ ω T).1 x i, sub_eq_iff_eq_add]

/-- Total labeled mass arriving at `0` from `latticeBox d K` at round `T` is bounded by the
synchronous particle count at `0`. -/
theorem sum_pMass_le_particleCount {d K T : ℕ}
    {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z) :
    ∑ x ∈ latticeBox d K, pMass d T η₀ ω x 0 ≤ (syncConfig d η₀ ω T 0).particleCount := by
  classical
  rw [← card_relAt_eq_particleCount hω T 0]
  let S : Finset ((Fin d → ℤ) × ℕ) :=
    (latticeBox d K).biUnion fun x ↦
      ((Finset.range (η₀ x)).filter fun i ↦ pPos d η₀ ω T x i = 0).image fun i ↦ (x, i)
  have hcard : S.card = ∑ x ∈ latticeBox d K, pMass d T η₀ ω x 0 := by
    dsimp only [S]
    rw [Finset.card_biUnion (fun x₁ _ x₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm)]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [pMass_def]
      exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  rw [← hcard]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨x, _, i, ⟨hi, hpos⟩, rfl⟩
  exact mem_relAt_iff.mpr ⟨by simpa using hi, by simpa using hpos⟩

/-- Number of moving visits of particle `(x, i)` to site `y` among its first `K` moves before
horizon `T`. -/
noncomputable def cesaroHits (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) (i : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter fun s ↦
    pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧
    pMoveCount d η₀ ω s x i < K ∧ pPos d η₀ ω s x i = y).card

/-- Definitional expansion of `cesaroHits`. -/
theorem cesaroHits_def (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) (i : ℕ) :
    cesaroHits d K T η₀ ω x y i =
      (by classical
          exact ((Finset.range T).filter fun s ↦
            pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧
            pMoveCount d η₀ ω s x i < K ∧ pPos d η₀ ω s x i = y).card) := by
  rfl

/-- Cesàro move-visit transport weight from `x` to `y` over the first `K` moves up to round `T`. -/
noncomputable def cesaroVisit (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i ∈ Finset.range (η₀ x),
    if K ≤ pMoveCount d η₀ ω T x i then (cesaroHits d K T η₀ ω x y i : ℝ) else 0

/-- Definitional expansion of `cesaroVisit`. -/
theorem cesaroVisit_def (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) :
    cesaroVisit d K T η₀ ω x y =
      (K : ℝ)⁻¹ * ∑ i ∈ Finset.range (η₀ x),
        if K ≤ pMoveCount d η₀ ω T x i then (cesaroHits d K T η₀ ω x y i : ℝ) else 0 := by
  rfl

/-- Cesàro move-visit origin kernel `I_{K, T}` summing `cesaroVisit` into `0` over `x ∈ B_K`. -/
noncomputable def cesaroOrigin (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) : ℝ :=
  ∑ x ∈ latticeBox d K, cesaroVisit d K T η₀ ω x 0

/-- Definitional expansion of `cesaroOrigin`. -/
theorem cesaroOrigin_def (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    cesaroOrigin d K T η₀ ω = ∑ x ∈ latticeBox d K, cesaroVisit d K T η₀ ω x 0 := by rfl

/-- Nonnegativity of `cesaroVisit`. -/
theorem cesaroVisit_nonneg (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) : 0 ≤ cesaroVisit d K T η₀ ω x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Nonnegativity of `cesaroOrigin`. -/
theorem cesaroOrigin_nonneg (d K T : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) : 0 ≤ cesaroOrigin d K T η₀ ω :=
  Finset.sum_nonneg fun _ _ ↦ cesaroVisit_nonneg d K T η₀ ω _ _

/-- Pointwise bound `cesaroVisit d K T η₀ ω x y ≤ η₀ x` for `1 ≤ K`. -/
theorem cesaroVisit_le_eval {d K T : ℕ} (hK : 1 ≤ K) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) :
    cesaroVisit d K T η₀ ω x y ≤ (η₀ x : ℝ) := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  rw [cesaroVisit_def, inv_mul_le_iff₀ hKpos]
  calc ∑ i ∈ Finset.range (η₀ x),
          (if K ≤ pMoveCount d η₀ ω T x i then (cesaroHits d K T η₀ ω x y i : ℝ) else 0)
      ≤ ∑ _i ∈ Finset.range (η₀ x), (K : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        split_ifs with h
        · rw [cesaroHits_def]
          refine Nat.cast_le.mpr ?_
          have hbij : ((Finset.range T).filter fun s ↦
              pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧
              pMoveCount d η₀ ω s x i < K ∧ pPos d η₀ ω s x i = y).card ≤
              (Finset.range K).card := by
            refine Finset.card_le_card_of_injOn (fun s ↦ pMoveCount d η₀ ω s x i)
              (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2.2.1)
              fun s₁ hs₁ s₂ hs₂ heq ↦
                pMovedAt_unique (Finset.mem_filter.mp hs₁).2.1 (Finset.mem_filter.mp hs₂).2.1 heq
          simpa using hbij
        · positivity
    _ = (K : ℝ) * (η₀ x : ℝ) := by simp [mul_comm]

/-- Joint measurability of `cesaroHits` on the product configuration-stack space. -/
theorem measurable_cesaroHits_prod (d K T : ℕ) (x y : Fin d → ℤ) (i : ℕ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      cesaroHits d K T q.1 q.2 x y i) := by
  have heq : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      cesaroHits d K T q.1 q.2 x y i) =
      fun q ↦ ∑ s ∈ Finset.range T,
        if pMovedAt d q.1 q.2 (pPos d q.1 q.2 s) s x i = true ∧
          pMoveCount d q.1 q.2 s x i < K ∧ pPos d q.1 q.2 s x i = y then (1 : ℕ) else 0 := by
    funext q; classical rw [cesaroHits_def, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum _ fun s _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_pMovedAt_prod s x i (measurableSet_singleton true)).inter
    (((measurable_pPos_and_count_prod s x i).2
      (MeasurableSet.of_discrete : MeasurableSet {m | m < K})).inter
      ((measurable_pPos_and_count_prod s x i).1 (measurableSet_singleton y)))

/-- Joint measurability of `cesaroVisit` on the product configuration-stack space. -/
theorem measurable_cesaroVisit_prod (d K T : ℕ) (x y : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      cesaroVisit d K T q.1 q.2 x y) := by
  intro A hA
  have hpre : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      cesaroVisit d K T q.1 q.2 x y) ⁻¹' A =
      ⋃ n : ℕ, ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ q.1 x) ⁻¹' {n}) ∩
        ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ (K : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if K ≤ pMoveCount d q.1 q.2 T x i then (cesaroHits d K T q.1 q.2 x y i : ℝ)
          else 0) ⁻¹' A) := by
    ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨q.1 x, rfl, by simpa [cesaroVisit_def] using h⟩,
      fun ⟨n, hn, h⟩ ↦ by subst hn; simpa [cesaroVisit_def] using h⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hm1 : MeasurableSet
      ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ q.1 x) ⁻¹' {n}) :=
    ((measurable_pi_apply x).comp measurable_fst) (measurableSet_singleton n)
  refine hm1.inter ?_
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)) hA
  exact Measurable.ite
    ((measurable_pPos_and_count_prod T x i).2
      (MeasurableSet.of_discrete : MeasurableSet {m | K ≤ m}))
    ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
      (measurable_cesaroHits_prod d K T x y i))
    measurable_const

/-- Joint measurability of `cesaroOrigin` on the product configuration-stack space. -/
theorem measurable_cesaroOrigin_prod (d K T : ℕ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      cesaroOrigin d K T q.1 q.2) :=
  Finset.measurable_sum _ fun x _ ↦ measurable_cesaroVisit_prod d K T x 0

/-- Spatial shift equivariance of `cesaroHits`. -/
theorem cesaroHits_shift {d K T : ℕ} (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) (i : ℕ) :
    cesaroHits d K T (latticeShift h η₀) (arwLatticeShift h ω) x y i =
      cesaroHits d K T η₀ ω (x + h) (y + h) i := by
  classical
  rw [cesaroHits_def, cesaroHits_def]
  congr 1; ext s
  simp only [Finset.mem_filter, (pPos_and_pMovedAt_shift h η₀ ω s).2 x i,
    pMoveCount_shift, (pPos_and_pMovedAt_shift h η₀ ω s).1 x i, sub_eq_iff_eq_add]

/-- Spatial shift equivariance of `cesaroVisit`. -/
theorem cesaroVisit_shift {d K T : ℕ} (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x y : Fin d → ℤ) :
    cesaroVisit d K T (latticeShift h η₀) (arwLatticeShift h ω) x y =
      cesaroVisit d K T η₀ ω (x + h) (y + h) := by
  rw [cesaroVisit_def, cesaroVisit_def, latticeShift_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pMoveCount_shift, cesaroHits_shift]

/-- Summing `cesaroVisit d K T η₀ ω 0 y` over `y ∈ B_K` counts particles starting at `0` that make
at least `K` moves before round `T`. -/
theorem sum_cesaroVisit_box_eq {d K T : ℕ} (hK : 1 ≤ K) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) :
    (by classical
      exact (((Finset.range (η₀ 0)).filter fun i ↦ K ≤ pMoveCount d η₀ ω T 0 i).card : ℝ)) =
      ∑ y ∈ latticeBox d K, cesaroVisit d K T η₀ ω 0 y := by
  classical
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  symm
  simp_rw [cesaroVisit_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (η₀ 0),
      (∑ y ∈ latticeBox d K,
        if K ≤ pMoveCount d η₀ ω T 0 i then (cesaroHits d K T η₀ ω 0 y i : ℝ) else 0) =
      if K ≤ pMoveCount d η₀ ω T 0 i then (K : ℝ) else 0 := fun i _ ↦ by
    by_cases hc : K ≤ pMoveCount d η₀ ω T 0 i
    · simp only [hc, ↓reduceIte, cesaroHits_def]
      let S := (Finset.range T).filter fun s ↦
        pMovedAt d η₀ ω (pPos d η₀ ω s) s 0 i = true ∧ pMoveCount d η₀ ω s 0 i < K
      have hfib : ∑ y ∈ latticeBox d K,
          (((Finset.range T).filter fun s ↦
            pMovedAt d η₀ ω (pPos d η₀ ω s) s 0 i = true ∧
            pMoveCount d η₀ ω s 0 i < K ∧ pPos d η₀ ω s 0 i = y).card : ℝ) = (S.card : ℝ) := by
        rw [← Nat.cast_sum]; congr 1
        have h1 := Finset.card_eq_sum_card_fiberwise (s := S) (t := latticeBox d K)
          (f := fun s ↦ pPos d η₀ ω s 0 i) fun s hs ↦ by
            have hs' : s ∈ S := hs
            have hlt := (Finset.mem_filter.mp hs').2.2
            have hle := siteInfNorm_pPos_sub_le d η₀ ω s 0 i
            rw [sub_zero] at hle
            dsimp only
            exact Finset.mem_coe.mpr (mem_latticeBox_iff.mpr (by omega))
        rw [h1]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1; ext s; simp [S, and_assoc]
      have hcard_K : S.card = K := by
        rw [← Finset.card_range K]
        refine Finset.card_bij (fun s _ ↦ pMoveCount d η₀ ω s 0 i)
          (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2.2)
          (fun s₁ hs₁ s₂ hs₂ heq ↦
            pMovedAt_unique (Finset.mem_filter.mp hs₁).2.1 (Finset.mem_filter.mp hs₂).2.1 heq)
          fun k hk ↦ ?_
        have hk_lt : k < pMoveCount d η₀ ω T 0 i := lt_of_lt_of_le (Finset.mem_range.mp hk) hc
        rcases exists_pMovedAt_of_lt_pMoveCount hk_lt with ⟨s, hsT, hms, hcs⟩
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsT, hms,
          hcs ▸ Finset.mem_range.mp hk⟩, hcs⟩
      rw [hfib, hcard_K]
    · simp [hc]
  rw [Finset.sum_congr rfl hinner, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [hK0]

private lemma syncMoveOdom_eq_card_filter_moves {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (T : ℕ) (z : Fin d → ℤ) :
    by classical exact ((Finset.range T).filter fun s ↦ syncMoves d η₀ ω s z).card =
      syncMoveOdom d η₀ ω T z := by
  classical
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.range_add_one, Finset.filter_insert, syncMoveOdom_succ]
    split_ifs <;> simp [Finset.card_insert_of_notMem, ih, Nat.add_comm]

/-- Deterministic odometer bound: under local fixation, `cesaroOrigin d K T η₀ ω` never exceeds
`(infiniteMoveOdometer d η₀ ω 0).toNat / K`. -/
theorem cesaroOrigin_le_odom_div {d K T : ℕ} (hK : 1 ≤ K)
    {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z) (hfix : FixatesLocally d η₀ ω) :
    cesaroOrigin d K T η₀ ω ≤ ((infiniteMoveOdometer d η₀ ω 0).toNat : ℝ) / (K : ℝ) := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  rw [cesaroOrigin_def, le_div_iff₀ hKpos]
  simp_rw [cesaroVisit_def]
  rw [Finset.sum_mul]
  have hmul : ∑ x ∈ latticeBox d K,
      (K : ℝ)⁻¹ * (∑ i ∈ Finset.range (η₀ x),
        if K ≤ pMoveCount d η₀ ω T x i then (cesaroHits d K T η₀ ω x 0 i : ℝ) else 0) * (K : ℝ) =
      ∑ x ∈ latticeBox d K, ∑ i ∈ Finset.range (η₀ x),
        if K ≤ pMoveCount d η₀ ω T x i then (cesaroHits d K T η₀ ω x 0 i : ℝ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_right_comm, inv_mul_cancel₀ hKpos.ne', one_mul]
  rw [hmul]
  let E : Finset ((Fin d → ℤ) × ℕ × ℕ) :=
    (latticeBox d K).biUnion fun x ↦ (Finset.range (η₀ x)).biUnion fun i ↦
      ((Finset.range T).filter fun s ↦
        pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧ pPos d η₀ ω s x i = 0).image
        fun s ↦ (x, i, s)
  have hle_E : (∑ x ∈ latticeBox d K, ∑ i ∈ Finset.range (η₀ x),
      if K ≤ pMoveCount d η₀ ω T x i then (cesaroHits d K T η₀ ω x 0 i : ℝ) else 0) ≤
      (E.card : ℝ) := by
    have hcard_E : E.card = ∑ x ∈ latticeBox d K, ∑ i ∈ Finset.range (η₀ x),
        ((Finset.range T).filter fun s ↦
          pMovedAt d η₀ ω (pPos d η₀ ω s) s x i = true ∧ pPos d η₀ ω s x i = 0).card := by
      dsimp only [E]
      rw [Finset.card_biUnion (fun x₁ _ x₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, _, _, rfl⟩; rcases hp₂ with ⟨_, _, _, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        simp only [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm)]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _
        fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [hcard_E, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · rw [cesaroHits_def]
      exact Nat.cast_le.mpr (Finset.card_le_card fun s hs ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
          (Finset.mem_filter.mp hs).2.1, (Finset.mem_filter.mp hs).2.2.2⟩)
    · exact Nat.cast_nonneg _
  have hE_odom : E.card ≤ syncMoveOdom d η₀ ω T 0 := by
    rw [← syncMoveOdom_eq_card_filter_moves η₀ ω T 0]
    refine Finset.card_le_card_of_injOn (fun p ↦ p.2.2) (fun p hp ↦ ?_) fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    · rw [Finset.mem_coe] at hp ⊢
      dsimp only [E] at hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp
      rcases hp with ⟨x, _, i, _, s, ⟨hsT, hmv, hz0⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨hsT, hz0 ▸ (syncMoves_of_pMovedAt hmv).2⟩
    · rw [Finset.mem_coe] at hp₁ hp₂
      dsimp only [E] at hp₁ hp₂
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨x₁, _, i₁, _, s₁, ⟨_, hmv₁, hz₁⟩, rfl⟩
      rcases hp₂ with ⟨x₂, _, i₂, _, s₂, ⟨_, hmv₂, hz₂⟩, rfl⟩
      dsimp only at heq; subst heq
      rcases pMovedAt_inj_at_site hmv₁ hmv₂ (hz₁.trans hz₂.symm) with ⟨rfl, rfl⟩
      rfl
  have hod_inf : syncMoveOdom d η₀ ω T 0 ≤ (infiniteMoveOdometer d η₀ ω 0).toNat := by
    have h1 := syncMoveOdom_le_infiniteMoveOdometer (η₀ := η₀) hω T 0
    rw [← ENat.natCast_toNat (hfix 0).ne] at h1
    exact ENat.natCast_le_natCast.mp h1
  exact hle_E.trans (Nat.cast_le.mpr (hE_odom.trans hod_inf))

end MassAndCesaro

end PaperLib.ProbabilityTheory
