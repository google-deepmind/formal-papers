/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.BlockCoordinateDescent.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Cyclic Block Coordinate Descent Convergence and Mordukhovich Limiting Stationarity

Global subsequence convergence and Mordukhovich limiting stationarity for cyclic block coordinate
descent (`BCD`) on composite objectives $\Phi(z) = f(z) + \sum_{i=0}^m g_i(z_i)$ over closed
product constraints $\prod_{i=0}^m X_i$ in finite-dimensional real normed spaces:

1. **Cyclic Gauss–Seidel prefix and predicates**: `Optimization.bcdPrefix`,
   `Optimization.IsCyclicBCDSeq`, `Optimization.HasUniqueBlockMinimizerAt`,
   `Optimization.HasUniqueBlockMinimizerOn`, and `Optimization.IsBlockwiseMinOn`.
2. **Cluster-point blockwise optimality**:
   `Optimization.isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq_of_uniqueAt` and
   `Optimization.isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq`
   (and their subsequence forms), proving that every accumulation point of a bounded cyclic BCD
   sequence with unique block minimizers at the limit (in particular, globally on the feasible
   product) is feasible, finite-valued, and blockwise optimal, together with the two-block (`m = 1`)
   unconditional variant `Optimization.isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq_twoBlock`.
3. **Mordukhovich limiting stationarity**:
   `Optimization.zero_mem_limitingSubdiff_of_isBlockwiseMinOn`,
   `Optimization.zero_mem_limitingSubdiff_of_clusterPt_isCyclicBCDSeq_of_uniqueAt`,
   `Optimization.zero_mem_limitingSubdiff_of_clusterPt_isCyclicBCDSeq`, and the smooth normal-cone
   corollaries `Optimization.neg_partialFDeriv_mem_limitingNormalCone_of_clusterPt` and
   `Optimization.neg_partialFDeriv_add_fderiv_mem_limitingNormalCone_of_clusterPt` (with their
   `*_of_uniqueAt` forms).

## Main declarations

- `Optimization.bcdPrefix`, `Optimization.IsCyclicBCDSeq`,
  `Optimization.HasUniqueBlockMinimizerAt`, `Optimization.HasUniqueBlockMinimizerOn`,
  `Optimization.IsBlockwiseMinOn`.
- `Optimization.isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt`,
  `Optimization.isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq_of_uniqueAt`,
  `Optimization.isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq`,
  `Optimization.isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq`,
  `Optimization.isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq_twoBlock`.
- `Optimization.zero_mem_limitingSubdiff_of_isBlockwiseMinOn`,
  `Optimization.zero_mem_limitingSubdiff_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt`,
  `Optimization.zero_mem_limitingSubdiff_of_clusterPt_isCyclicBCDSeq_of_uniqueAt`,
  `Optimization.zero_mem_limitingSubdiff_of_clusterPt_isCyclicBCDSeq`,
  `Optimization.neg_partialFDeriv_mem_frechetNormalCone_of_isBlockwiseMinOn`,
  `Optimization.neg_partialFDeriv_mem_limitingNormalCone_of_clusterPt_of_uniqueAt`,
  `Optimization.neg_partialFDeriv_add_fderiv_mem_limitingNormalCone_of_clusterPt_of_uniqueAt`,
  `Optimization.neg_partialFDeriv_mem_limitingNormalCone_of_clusterPt`,
  `Optimization.neg_partialFDeriv_add_fderiv_mem_limitingNormalCone_of_clusterPt`.

## References

* Maryam Bagherian, Albert Hung, Ivo Dinov, Joshua Welch, *Coupled Tensor-Tensor Completion
  Method with Applications in Drug Repurposing*, arXiv:2609.03190 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Optimization

/-! ### Cyclic Block Coordinate Descent Predicates and Prefix API -/

section BCDDefs

variable {m : ℕ} {E : Fin (m + 1) → Type*}

/-- The Gauss–Seidel intermediate vector combining the updated first `r` coordinates of `xNext`
with the remaining coordinates of `xCur`. -/
def bcdPrefix (xCur xNext : ∀ i, E i) (r : ℕ) : ∀ i, E i :=
  fun i ↦ if i.val < r then xNext i else xCur i

/-- Definitional equality unfolding `Optimization.bcdPrefix`. -/
theorem bcdPrefix_def (xCur xNext : ∀ i, E i) (r : ℕ) :
    bcdPrefix xCur xNext r = fun i ↦ if i.val < r then xNext i else xCur i := rfl

/-- Coordinatewise evaluation of `Optimization.bcdPrefix`. -/
@[simp, grind =]
theorem bcdPrefix_apply (xCur xNext : ∀ i, E i) (r : ℕ) (i : Fin (m + 1)) :
    bcdPrefix xCur xNext r i = if i.val < r then xNext i else xCur i := rfl

/-- At `r = 0`, `Optimization.bcdPrefix` reduces to `xCur`. -/
@[simp]
theorem bcdPrefix_zero (xCur xNext : ∀ i, E i) : bcdPrefix xCur xNext 0 = xCur := by
  ext i; simp

/-- Once `m + 1 ≤ r`, `Optimization.bcdPrefix` equals `xNext`. -/
theorem bcdPrefix_of_le (xCur xNext : ∀ i, E i) {r : ℕ} (hr : m + 1 ≤ r) :
    bcdPrefix xCur xNext r = xNext := by
  ext i; simp [lt_of_lt_of_le i.isLt hr]

/-- At `r = m + 1`, `Optimization.bcdPrefix` equals `xNext`. -/
@[simp]
theorem bcdPrefix_succ (xCur xNext : ∀ i, E i) : bcdPrefix xCur xNext (m + 1) = xNext :=
  bcdPrefix_of_le xCur xNext le_rfl

/-- Evaluating `Optimization.bcdPrefix` on a coordinate `i` with `i.1 < r` returns `xNext i`. -/
theorem bcdPrefix_apply_of_lt (xCur xNext : ∀ i, E i) {r : ℕ} {i : Fin (m + 1)} (hi : i.val < r) :
    bcdPrefix xCur xNext r i = xNext i := by simp [hi]

/-- Evaluating `Optimization.bcdPrefix` on a coordinate `i` with `r ≤ i.1` returns `xCur i`. -/
theorem bcdPrefix_apply_of_le (xCur xNext : ∀ i, E i) {r : ℕ} {i : Fin (m + 1)} (hi : r ≤ i.val) :
    bcdPrefix xCur xNext r i = xCur i := by simp [not_lt.2 hi]

/-- Updating coordinate `i` of `bcdPrefix xCur xNext i.1` with `xNext i` advances the prefix to
`i.1 + 1`. -/
@[simp]
theorem update_bcdPrefix (xCur xNext : ∀ i, E i) (i : Fin (m + 1)) :
    Function.update (bcdPrefix xCur xNext i.val) i (xNext i) =
      bcdPrefix xCur xNext (i.val + 1) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · have hval : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [hji, hlt]

/-- Updating coordinate `i` of `bcdPrefix xCur xNext i.1` with `xCur i` leaves it unchanged. -/
theorem update_bcdPrefix_self (xCur xNext : ∀ i, E i) (i : Fin (m + 1)) :
    Function.update (bcdPrefix xCur xNext i.val) i (xCur i) = bcdPrefix xCur xNext i.val := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- `Optimization.bcdPrefix` preserves product feasibility `Set.pi Set.univ X`. -/
theorem bcdPrefix_mem_pi {X : ∀ i, Set (E i)} {xCur xNext : ∀ i, E i}
    (hCur : xCur ∈ Set.pi Set.univ X) (hNext : xNext ∈ Set.pi Set.univ X) (r : ℕ) :
    bcdPrefix xCur xNext r ∈ Set.pi Set.univ X := fun i _ ↦ by
  by_cases hi : i.val < r
  · simpa only [bcdPrefix_apply_of_lt _ _ hi] using hNext i (mem_univ i)
  · simpa only [bcdPrefix_apply_of_le _ _ (not_lt.1 hi)] using hCur i (mem_univ i)

/-- A sequence `x : ℕ → ∀ i, E i` is a *cyclic block coordinate descent sequence* for `Φ` on
`Set.pi Set.univ X` if every iterate is feasible and `x (k + 1) i` minimizes `Φ` on `X i` with
earlier blocks updated to `x (k + 1)` and remaining blocks held at `x k`. -/
def IsCyclicBCDSeq (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal)
    (x : ℕ → ∀ i, E i) : Prop :=
  x 0 ∈ Set.pi Set.univ X ∧
    (∀ k, x (k + 1) ∈ Set.pi Set.univ X) ∧
    (∀ k (i : Fin (m + 1)),
      IsMinOn (fun y ↦ Φ (Function.update (bcdPrefix (x k) (x (k + 1)) i.val) i y))
        (X i) (x (k + 1) i))

/-- Definitional equality unfolding `Optimization.IsCyclicBCDSeq`. -/
theorem isCyclicBCDSeq_def (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal) (x : ℕ → ∀ i, E i) :
    IsCyclicBCDSeq X Φ x =
      (x 0 ∈ Set.pi Set.univ X ∧ (∀ k, x (k + 1) ∈ Set.pi Set.univ X) ∧
        (∀ k (i : Fin (m + 1)),
          IsMinOn (fun y ↦ Φ (Function.update (bcdPrefix (x k) (x (k + 1)) i.val) i y))
            (X i) (x (k + 1) i))) := rfl

/-- Logical characterization of `Optimization.IsCyclicBCDSeq`. -/
@[simp, grind =]
theorem isCyclicBCDSeq_iff {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} :
    IsCyclicBCDSeq X Φ x ↔
      x 0 ∈ Set.pi Set.univ X ∧ (∀ k, x (k + 1) ∈ Set.pi Set.univ X) ∧
        (∀ k (i : Fin (m + 1)),
          IsMinOn (fun y ↦ Φ (Function.update (bcdPrefix (x k) (x (k + 1)) i.val) i y))
            (X i) (x (k + 1) i)) := Iff.rfl

/-- Every iterate of a cyclic BCD sequence belongs to `Set.pi Set.univ X`. -/
theorem IsCyclicBCDSeq.mem_pi {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {x : ℕ → ∀ i, E i} (hx : IsCyclicBCDSeq X Φ x) (k : ℕ) : x k ∈ Set.pi Set.univ X := by
  cases k with | zero => exact hx.1 | succ k => exact hx.2.1 k

/-- Every coordinate of every iterate of a cyclic BCD sequence lies in its constraint set `X i`. -/
theorem IsCyclicBCDSeq.mem_coord {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {x : ℕ → ∀ i, E i} (hx : IsCyclicBCDSeq X Φ x) (k : ℕ) (i : Fin (m + 1)) : x k i ∈ X i :=
  hx.mem_pi k i (mem_univ i)

/-- Every block step of a cyclic BCD sequence minimizes the corresponding slice objective. -/
theorem IsCyclicBCDSeq.isMinOn_step {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {x : ℕ → ∀ i, E i} (hx : IsCyclicBCDSeq X Φ x) (k : ℕ) (i : Fin (m + 1)) :
    IsMinOn (fun y ↦ Φ (Function.update (bcdPrefix (x k) (x (k + 1)) i.val) i y))
      (X i) (x (k + 1) i) := hx.2.2 k i

/-- A functional `Φ` *has unique block minimizers at `xStar`* on `X` if for every block `i`,
the slice `y ↦ Φ (Function.update xStar i y)` has at most one minimizer on `X i`. -/
def HasUniqueBlockMinimizerAt (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal)
    (xStar : ∀ i, E i) : Prop :=
  ∀ i : Fin (m + 1), ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
    IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) y₁ →
    IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) y₂ → y₁ = y₂

/-- Definitional equality unfolding `Optimization.HasUniqueBlockMinimizerAt`. -/
theorem hasUniqueBlockMinimizerAt_def (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal)
    (xStar : ∀ i, E i) :
    HasUniqueBlockMinimizerAt X Φ xStar =
      (∀ i : Fin (m + 1), ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
        IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) y₁ →
        IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) y₂ → y₁ = y₂) := rfl

/-- Logical characterization of `Optimization.HasUniqueBlockMinimizerAt`. -/
@[simp, grind =]
theorem hasUniqueBlockMinimizerAt_iff {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {xStar : ∀ i, E i} :
    HasUniqueBlockMinimizerAt X Φ xStar ↔
      ∀ i : Fin (m + 1), ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
        IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) y₁ →
        IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) y₂ → y₁ = y₂ := Iff.rfl

/-- A functional `Φ` *has unique block minimizers* on `Set.pi Set.univ X` if at every feasible
base point `z` and every block `i`, the slice `y ↦ Φ (Function.update z i y)` has at most one
minimizer on `X i`. -/
def HasUniqueBlockMinimizerOn (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal) : Prop :=
  ∀ z ∈ Set.pi Set.univ X, HasUniqueBlockMinimizerAt X Φ z

/-- Definitional equality unfolding `Optimization.HasUniqueBlockMinimizerOn`. -/
theorem hasUniqueBlockMinimizerOn_def (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal) :
    HasUniqueBlockMinimizerOn X Φ =
      (∀ z ∈ Set.pi Set.univ X, ∀ i : Fin (m + 1), ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
        IsMinOn (fun y ↦ Φ (Function.update z i y)) (X i) y₁ →
        IsMinOn (fun y ↦ Φ (Function.update z i y)) (X i) y₂ → y₁ = y₂) := rfl

/-- Logical characterization of `Optimization.HasUniqueBlockMinimizerOn`. -/
@[simp, grind =]
theorem hasUniqueBlockMinimizerOn_iff {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal} :
    HasUniqueBlockMinimizerOn X Φ ↔
      ∀ z ∈ Set.pi Set.univ X, ∀ i : Fin (m + 1), ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
        IsMinOn (fun y ↦ Φ (Function.update z i y)) (X i) y₁ →
        IsMinOn (fun y ↦ Φ (Function.update z i y)) (X i) y₂ → y₁ = y₂ := Iff.rfl

/-- Global block-minimizer uniqueness implies point-level uniqueness at every feasible point. -/
theorem HasUniqueBlockMinimizerOn.at {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    (h : HasUniqueBlockMinimizerOn X Φ) {z : ∀ i, E i} (hz : z ∈ Set.pi Set.univ X) :
    HasUniqueBlockMinimizerAt X Φ z := h z hz

/-- A point `xStar` is a *blockwise (coordinatewise) minimizer* of `Φ` on `Set.pi Set.univ X` if
`xStar ∈ Set.pi Set.univ X` and `xStar i` minimizes `y ↦ Φ (Function.update xStar i y)` over
`X i` for every block `i`. -/
def IsBlockwiseMinOn (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal) (xStar : ∀ i, E i) : Prop :=
  xStar ∈ Set.pi Set.univ X ∧
    ∀ i : Fin (m + 1), ∀ y ∈ X i, Φ xStar ≤ Φ (Function.update xStar i y)

/-- Definitional equality unfolding `Optimization.IsBlockwiseMinOn`. -/
theorem isBlockwiseMinOn_def (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal)
    (xStar : ∀ i, E i) :
    IsBlockwiseMinOn X Φ xStar =
      (xStar ∈ Set.pi Set.univ X ∧
        ∀ i : Fin (m + 1), ∀ y ∈ X i, Φ xStar ≤ Φ (Function.update xStar i y)) := rfl

/-- Logical characterization of `Optimization.IsBlockwiseMinOn`. -/
@[simp, grind =]
theorem isBlockwiseMinOn_iff {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {xStar : ∀ i, E i} :
    IsBlockwiseMinOn X Φ xStar ↔
      xStar ∈ Set.pi Set.univ X ∧
        ∀ i : Fin (m + 1), ∀ y ∈ X i, Φ xStar ≤ Φ (Function.update xStar i y) := Iff.rfl

/-- Characterization of `Optimization.IsBlockwiseMinOn` in terms of `IsMinOn`. -/
theorem isBlockwiseMinOn_iff_isMinOn_update {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {xStar : ∀ i, E i} :
    IsBlockwiseMinOn X Φ xStar ↔
      xStar ∈ Set.pi Set.univ X ∧
        ∀ i : Fin (m + 1), IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) (xStar i) := by
  rw [isBlockwiseMinOn_iff]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  rw [isMinOn_iff]
  simp only [Function.update_eq_self]

end BCDDefs

/-! ### Private Analytic and Extended-Real Helpers -/

section Helpers

private lemma phi_prefix_step_le {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBCDSeq X Φ x)
    (k : ℕ) (i : Fin (m + 1)) :
    Φ (bcdPrefix (x k) (x (k + 1)) (i.val + 1)) ≤ Φ (bcdPrefix (x k) (x (k + 1)) i.val) := by
  have hmin := hx.isMinOn_step k i
  rw [isMinOn_iff] at hmin
  have hle := hmin (x k i) (hx.mem_coord k i)
  rwa [update_bcdPrefix, update_bcdPrefix_self] at hle

private lemma phi_prefix_antitone {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBCDSeq X Φ x)
    (k : ℕ) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ m + 1) :
    Φ (bcdPrefix (x k) (x (k + 1)) s) ≤ Φ (bcdPrefix (x k) (x (k + 1)) r) := by
  induction s with
  | zero => obtain rfl : r = 0 := Nat.le_zero.1 hrs; exact le_rfl
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · have hs_lt : s < m + 1 := Nat.lt_of_succ_le hs
      exact (phi_prefix_step_le hx k ⟨s, hs_lt⟩).trans (ih (Nat.lt_succ_iff.1 hlt) hs_lt.le)

private lemma phi_prefix_between {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBCDSeq X Φ x)
    (k : ℕ) {r : ℕ} (hr : r ≤ m + 1) :
    Φ (x (k + 1)) ≤ Φ (bcdPrefix (x k) (x (k + 1)) r) ∧
      Φ (bcdPrefix (x k) (x (k + 1)) r) ≤ Φ (x k) :=
  ⟨by simpa only [bcdPrefix_succ] using phi_prefix_antitone hx k hr le_rfl,
   by simpa only [bcdPrefix_zero] using phi_prefix_antitone hx k (Nat.zero_le r) hr⟩

private lemma antitone_phi_seq {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBCDSeq X Φ x) :
    Antitone (fun k ↦ Φ (x k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    simpa only [bcdPrefix_zero] using (phi_prefix_between hx k (Nat.zero_le (m + 1))).1

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]
    exact ⟨ha i (Finset.mem_insert_self i s), ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)⟩

private lemma mem_ne_top_of_sum_ereal_ne_top {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha_bot : ∀ i ∈ s, a i ≠ ⊥) (hsum : ∑ i ∈ s, a i ≠ ⊤) {i : ι} (hi : i ∈ s) :
    a i ≠ ⊤ := by
  classical
  intro htop
  have hsplit : ∑ j ∈ s, a j = a i + ∑ j ∈ s.erase i, a j := (Finset.add_sum_erase s a hi).symm
  have herase_bot := sum_ereal_ne_bot (s.erase i) fun j hj ↦ ha_bot j (Finset.mem_of_mem_erase hj)
  rw [hsplit, htop, EReal.top_add_of_ne_bot herase_bot] at hsum
  exact hsum rfl

private lemma sum_ereal_toReal {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha_bot : ∀ i ∈ s, a i ≠ ⊥) (ha_top : ∀ i ∈ s, a i ≠ ⊤) :
    ∑ i ∈ s, a i = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) ∧
      (∑ i ∈ s, a i).toReal = ∑ i ∈ s, (a i).toReal := by
  classical
  have hcoe : ∑ i ∈ s, a i = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add,
        EReal.coe_toReal (ha_top i (Finset.mem_insert_self i s))
          (ha_bot i (Finset.mem_insert_self i s)),
        ih (fun j hj ↦ ha_bot j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ ha_top j (Finset.mem_insert_of_mem hj))]
  exact ⟨hcoe, by rw [hcoe, EReal.toReal_coe]⟩

private lemma separable_ne_bot {ι : Type*} [Fintype ι] {E : ι → Type*}
    (f : (∀ i, E i) → ℝ) (g : ∀ i, E i → EReal) (hg_bot : ∀ i y, g i y ≠ ⊥) (z : ∀ i, E i) :
    (f z : EReal) + ∑ i, g i (z i) ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, sum_ereal_ne_bot Finset.univ fun i _ ↦ hg_bot i _⟩

private lemma separable_components_finite_of_ne_top {ι : Type*} [Fintype ι] {E : ι → Type*}
    {f : (∀ i, E i) → ℝ} {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) {z : ∀ i, E i}
    (htop : (f z : EReal) + ∑ i, g i (z i) ≠ ⊤) :
    (∀ i, g i (z i) ≠ ⊤) ∧
      ((f z : EReal) + ∑ i, g i (z i)).toReal = f z + ∑ i, (g i (z i)).toReal := by
  have hsum_top : ∑ i, g i (z i) ≠ ⊤ := fun ht ↦ htop (by rw [ht, EReal.coe_add_top (f z)])
  have hgi_top : ∀ i, g i (z i) ≠ ⊤ := fun i ↦
    mem_ne_top_of_sum_ereal_ne_top Finset.univ (fun j _ ↦ hg_bot j _) hsum_top (Finset.mem_univ i)
  have hcoe := (sum_ereal_toReal Finset.univ (fun j _ ↦ hg_bot j _) fun j _ ↦ hgi_top j).1
  exact ⟨hgi_top, by rw [hcoe, ← EReal.coe_add, EReal.toReal_coe]⟩

private lemma separable_update_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → EReal} (hg_bot : ∀ j y, g j y ≠ ⊥)
    {z : ∀ j, E j} {i : ι} {y : E i} (hgy : g i y ≠ ⊤) (hz : ∀ j ≠ i, g j (z j) ≠ ⊤) :
    (f (Function.update z i y) : EReal) + ∑ j, g j (Function.update z i y j) ≠ ⊤ := by
  have htop_g : ∀ j, g j (Function.update z i y j) ≠ ⊤ := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hgy
    · simpa only [Function.update_of_ne hji] using hz j hji
  have hcoe := (sum_ereal_toReal Finset.univ (fun j _ ↦ hg_bot j _) fun j _ ↦ htop_g j).1
  rw [hcoe, ← EReal.coe_add]
  exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_separable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {f : (∀ i, E i) → ℝ} (hf : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) := by
  have hf_lsc : LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
    (continuous_coe_real_ereal.comp hf).lowerSemicontinuous
  have hsum_lsc : LowerSemicontinuous (fun z : ∀ i, E i ↦ ∑ i, g i (z i)) ∧
      (∀ z : ∀ i, E i, ∑ i, g i (z i) ≠ ⊥) := by
    classical
    suffices h : ∀ s : Finset ι,
        LowerSemicontinuous (fun z : ∀ i, E i ↦ ∑ i ∈ s, g i (z i)) ∧
          (∀ z : ∀ i, E i, ∑ i ∈ s, g i (z i) ≠ ⊥) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simpa only [Finset.sum_empty] using lowerSemicontinuous_const, fun _ ↦ by simp⟩
    | insert i s hi ih =>
      have hi_lsc : LowerSemicontinuous (fun z : ∀ j, E j ↦ g i (z i)) :=
        (hg_lsc i).comp (continuous_apply i)
      refine ⟨?_, fun z ↦ ?_⟩
      · simpa only [Finset.sum_insert hi] using
          lowerSemicontinuous_add_of_ne_bot hi_lsc ih.1 (fun z ↦ hg_bot i (z i)) ih.2
      · rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]; exact ⟨hg_bot i (z i), ih.2 z⟩
  exact lowerSemicontinuous_add_of_ne_bot hf_lsc hsum_lsc.1 (fun _ ↦ EReal.coe_ne_bot _) hsum_lsc.2

private lemma lowerSemicontinuous_bddBelow_real_of_isCompact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hne : K.Nonempty) {h : α → EReal}
    (hlsc : LowerSemicontinuous h) (hbot : ∀ y, h y ≠ ⊥) :
    ∃ c : ℝ, ∀ y ∈ K, (c : EReal) ≤ h y := by
  obtain ⟨y₀, _, hy₀_min⟩ := (hlsc.lowerSemicontinuousOn K).exists_isMinOn hne hK
  rw [isMinOn_iff] at hy₀_min
  cases hy₀_eq : h y₀ with
  | bot => exact absurd hy₀_eq (hbot y₀)
  | top => exact ⟨0, fun y hy ↦ le_trans le_top (hy₀_eq ▸ hy₀_min y hy)⟩
  | coe r => exact ⟨r, fun y hy ↦ hy₀_eq ▸ hy₀_min y hy⟩

private lemma add_toReal_le_of_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → EReal} (hg_bot : ∀ j y, g j y ≠ ⊥)
    {z : ∀ j, E j} {i : ι} {a b : E i}
    (hL_top : (f (Function.update z i a) : EReal) + ∑ j, g j (Function.update z i a j) ≠ ⊤)
    (hb_top : g i b ≠ ⊤)
    (hle : (f (Function.update z i a) : EReal) + ∑ j, g j (Function.update z i a j) ≤
      (f (Function.update z i b) : EReal) + ∑ j, g j (Function.update z i b j)) :
    (g i a).toReal ≤ (g i b).toReal +
      (f (Function.update z i b) - f (Function.update z i a)) := by
  have hLa := separable_components_finite_of_ne_top hg_bot hL_top
  have hgz_top : ∀ j ≠ i, g j (z j) ≠ ⊤ := fun j hji ↦ by
    simpa only [Function.update_of_ne hji] using hLa.1 j
  have hR_top := separable_update_ne_top (f := f) hg_bot hb_top hgz_top
  have hLb := separable_components_finite_of_ne_top hg_bot hR_top
  have hcoe := EReal.toReal_le_toReal hle (separable_ne_bot f g hg_bot _) hR_top
  rw [hLa.2, hLb.2] at hcoe
  have hsplit : ∀ c : E i, ∑ j, (g j (Function.update z i c j)).toReal =
      (g i c).toReal + ∑ j ∈ Finset.univ.erase i, (g j (z j)).toReal := fun c ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit a, hsplit b] at hcoe
  linarith

private lemma dist_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (z : ∀ j, E j) (i : ι) (a b : E i) :
    dist (Function.update z i a) (Function.update z i b) ≤ dist a b := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, dist_nonneg]

private lemma tendsto_toReal_of_lowerSemicontinuous_of_eventually_lt {α : Type*}
    [TopologicalSpace α] {h : α → EReal} (hlsc : LowerSemicontinuous h)
    (hbot : ∀ y, h y ≠ ⊥) {y₀ : α} (hy₀_top : h y₀ ≠ ⊤)
    {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y₀)) (hu_top : ∀ k, h (u k) ≠ ⊤)
    (hupper : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, (h (u k)).toReal < (h y₀).toReal + ε) :
    Tendsto (fun k ↦ (h (u k)).toReal) atTop (𝓝 (h y₀).toReal) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlsc_ev : ∀ᶠ k in atTop, (((h y₀).toReal - ε : ℝ) : EReal) < h (u k) := by
    let r : ℝ := (h y₀).toReal
    have hr_eq : h y₀ = (r : EReal) := (EReal.coe_toReal hy₀_top (hbot y₀)).symm
    have hlt : ((r - ε : ℝ) : EReal) < h y₀ := by
      rw [hr_eq, EReal.coe_lt_coe_iff]
      linarith
    exact hu.eventually (hlsc y₀ _ hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlsc_ev.and (hupper ε hε))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hN k hk
  rw [← EReal.coe_toReal (hu_top k) (hbot (u k)), EReal.coe_lt_coe_iff] at hlow
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_of_isCompact_of_subseq_eq {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {K : Set α} (hK : IsCompact K) {u : ℕ → α} (huK : ∀ k, u k ∈ K)
    {xStar : α}
    (huniq : ∀ (σ : ℕ → ℕ) (yBar : α), StrictMono σ → Tendsto (u ∘ σ) atTop (𝓝 yBar) →
      yBar = xStar) :
    Tendsto u atTop (𝓝 xStar) := by
  by_contra hnot
  rw [tendsto_iff_forall_eventually_mem] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := hnot
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.1 hU_nhds
  have hfreqV : ∃ᶠ k in atTop, u k ∈ K \ V :=
    hfreq.mono fun k hk ↦ ⟨huK k, fun hkV ↦ hk (hVU hkV)⟩
  obtain ⟨σ, hσ_mono, hσ_mem⟩ := extraction_of_frequently_atTop hfreqV
  obtain ⟨yBar, hyBar_mem, τ, hτ_mono, hlim⟩ := (hK.diff hV_open).tendsto_subseq hσ_mem
  exact hyBar_mem.2 ((huniq (σ ∘ τ) yBar (hσ_mono.comp hτ_mono) hlim).symm ▸ hxV)

private lemma tendsto_phi_prefix_toReal {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {f : (∀ i, E i) → ℝ} {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥)
    {x : ℕ → ∀ i, E i} {xStar : ∀ i, E i}
    (hΦ_fin : ∀ k, ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊥ ∧
      ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊤)
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hΦ_lim : Tendsto (fun k ↦ ((f (x k) : EReal) + ∑ i, g i (x k i)).toReal) atTop
      (𝓝 ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal))
    {ψ : ℕ → ℕ} (hψ_top : Tendsto ψ atTop atTop) {r : ℕ} (hr : r ≤ m + 1) :
    Tendsto (fun k ↦ ((f (bcdPrefix (x (ψ k)) (x (ψ k + 1)) r) : EReal) +
        ∑ i, g i (bcdPrefix (x (ψ k)) (x (ψ k + 1)) r i)).toReal)
      atTop (𝓝 ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hΦ_lim.comp ((tendsto_add_atTop_nat 1).comp hψ_top)) (hΦ_lim.comp hψ_top)
    (fun k ↦ ?_) (fun k ↦ ?_)
  · have hbt := phi_prefix_between hx_bcd (ψ k) hr
    have htop : ((f (bcdPrefix (x (ψ k)) (x (ψ k + 1)) r) : EReal) +
        ∑ i, g i (bcdPrefix (x (ψ k)) (x (ψ k + 1)) r i)) ≠ ⊤ :=
      (hbt.2.trans_lt (lt_top_iff_ne_top.2 (hΦ_fin (ψ k)).2)).ne
    exact EReal.toReal_le_toReal hbt.1 (hΦ_fin (ψ k + 1)).1 htop
  · exact EReal.toReal_le_toReal (phi_prefix_between hx_bcd (ψ k) hr).2
      (separable_ne_bot f g hg_bot _) (hΦ_fin (ψ k)).2

end Helpers

/-! ### Cluster-Point Blockwise Optimality -/

section ClusterPointOptimality

private lemma bcd_subseq_base_facts {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    (xStar ∈ Set.pi Set.univ X) ∧ (∀ k, Φ (x k) ≠ ⊥ ∧ Φ (x k) ≠ ⊤) ∧
    (Φ xStar ≠ ⊥ ∧ Φ xStar ≠ ⊤) ∧ (∀ i, g i (xStar i) ≠ ⊤) ∧
    (∀ i, Tendsto (fun k ↦ (g i (x (φ (k + 1)) i)).toReal) atTop (𝓝 (g i (xStar i)).toReal)) ∧
    Tendsto (fun k ↦ (Φ (x k)).toReal) atTop (𝓝 (Φ xStar).toReal) := by
  intro Φ
  have hΦ_lsc : LowerSemicontinuous Φ := lowerSemicontinuous_separable hf_cont hg_bot hg_lsc
  have hxStar_pi : xStar ∈ Set.pi Set.univ X :=
    (isClosed_set_pi fun i _ ↦ hX_closed i).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ hx_bcd.mem_pi (φ k))
  have hΦ_anti : Antitone (fun k ↦ Φ (x k)) := antitone_phi_seq hx_bcd
  have hΦ_fin : ∀ k, Φ (x k) ≠ ⊥ ∧ Φ (x k) ≠ ⊤ := fun k ↦
    ⟨separable_ne_bot f g hg_bot (x k), ((hΦ_anti (Nat.zero_le k)).trans_lt hx0_top).ne⟩
  have hΦ_xStar_bot : Φ xStar ≠ ⊥ := separable_ne_bot f g hg_bot xStar
  have hΦ_xStar_le0 : Φ xStar ≤ Φ (x 0) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    obtain ⟨k, hk⟩ := (hφ_lim.eventually (hΦ_lsc xStar (t : EReal) ht2)).exists
    exact ht1.not_ge (hk.le.trans (hΦ_anti (Nat.zero_le (φ k))))
  have hΦ_xStar_top : Φ xStar ≠ ⊤ := (hΦ_xStar_le0.trans_lt hx0_top).ne
  have hg_xStar_top : ∀ i, g i (xStar i) ≠ ⊤ :=
    (separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).1
  let Kcoord : ∀ i, Set (E i) := fun i ↦ closure (Set.range (fun k ↦ x k i))
  have hKcoord_comp : ∀ i, IsCompact (Kcoord i) := fun i ↦ by
    obtain ⟨R, hR⟩ := hx_bdd.subset_closedBall 0
    refine (Metric.isBounded_iff_subset_closedBall (0 : E i) |>.2
      ⟨R, fun y hy ↦ ?_⟩).isCompact_closure
    rcases hy with ⟨k, rfl⟩
    have hk := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hk ⊢
    exact (norm_le_pi_norm (x k) i).trans hk
  have hx_mem_K : ∀ k i, x k i ∈ Kcoord i := fun k i ↦ subset_closure ⟨k, rfl⟩
  have hxStar_mem_K : ∀ i, xStar i ∈ Kcoord i := fun i ↦
    isClosed_closure.mem_of_tendsto ((continuous_apply i).tendsto xStar |>.comp hφ_lim)
      (Eventually.of_forall fun k ↦ hx_mem_K (φ k) i)
  let Kprod : Set (∀ i, E i) := Set.pi Set.univ Kcoord
  have hKprod_comp : IsCompact Kprod := isCompact_univ_pi hKcoord_comp
  have hf_unif : UniformContinuousOn f Kprod :=
    hKprod_comp.uniformContinuousOn_of_continuous hf_cont.continuousOn
  have hΦ_bdd_below : ∃ c : ℝ, ∀ k, c ≤ (Φ (x k)).toReal := by
    have hKc : ∀ i, ∃ c : ℝ, ∀ y ∈ Kcoord i, (c : EReal) ≤ g i y := fun i ↦
      lowerSemicontinuous_bddBelow_real_of_isCompact (hKcoord_comp i) ⟨x 0 i, hx_mem_K 0 i⟩
        (hg_lsc i) (hg_bot i)
    choose cg hcg using hKc
    obtain ⟨cf, hcf⟩ := lowerSemicontinuous_bddBelow_real_of_isCompact hKprod_comp
      ⟨x 0, fun i _ ↦ hx_mem_K 0 i⟩ (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
      fun _ ↦ EReal.coe_ne_bot _
    refine ⟨cf + ∑ i, cg i, fun k ↦ ?_⟩
    have hle : ((cf + ∑ i, cg i : ℝ) : EReal) ≤ Φ (x k) := by
      have hcoe : ((∑ i, cg i : ℝ) : EReal) = ∑ i, (cg i : EReal) := by
        clear hcf hcg hΦ_xStar_le0 hx_bcd
        induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]
      rw [EReal.coe_add, hcoe]
      exact add_le_add (hcf (x k) fun i _ ↦ hx_mem_K k i)
        (Finset.sum_le_sum fun i _ ↦ hcg i (x k i) (hx_mem_K k i))
    rwa [← EReal.coe_toReal (hΦ_fin k).2 (hΦ_fin k).1, EReal.coe_le_coe_iff] at hle
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_lim : Tendsto (x ∘ ψ) atTop (𝓝 xStar) := hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hψ_pos : ∀ k, 1 ≤ ψ k := fun k ↦
    Nat.succ_le_of_lt ((Nat.zero_le (φ k)).trans_lt (hφ_mono (Nat.lt_succ_self k)))
  have hg_sub_lim : ∀ i, Tendsto (fun k ↦ (g i (x (ψ k) i)).toReal) atTop
      (𝓝 (g i (xStar i)).toReal) := fun i ↦ by
    refine tendsto_toReal_of_lowerSemicontinuous_of_eventually_lt (hg_lsc i) (hg_bot i)
      (hg_xStar_top i) ((continuous_apply i).tendsto xStar |>.comp hψ_lim)
      (fun k ↦ (separable_components_finite_of_ne_top hg_bot (hΦ_fin (ψ k)).2).1 i)
      fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hf_unif ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      ((continuous_apply i).tendsto xStar |>.comp hψ_lim) δ hδ
    refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
    let p : ℕ := ψ k - 1
    have hp_succ : p + 1 = ψ k := Nat.sub_add_cancel (hψ_pos k)
    let w : ∀ j, E j := bcdPrefix (x p) (x (ψ k)) i.val
    have hw_step : Φ (Function.update w i (x (ψ k) i)) ≤ Φ (Function.update w i (xStar i)) := by
      have hmin := hx_bcd.isMinOn_step p i
      rw [isMinOn_iff] at hmin
      simpa only [w, hp_succ] using hmin (xStar i) (hxStar_pi i (mem_univ i))
    have hLw_top : Φ (Function.update w i (x (ψ k) i)) ≠ ⊤ := by
      have hupd : Function.update w i (x (ψ k) i) = bcdPrefix (x p) (x (p + 1)) (i.val + 1) := by
        simpa only [w, hp_succ] using update_bcdPrefix (x p) (x (p + 1)) i
      rw [hupd]
      exact ((phi_prefix_between hx_bcd p i.isLt).2.trans_lt
        (lt_top_iff_ne_top.2 (hΦ_fin p).2)).ne
    have hdiff_g := add_toReal_le_of_update_le hg_bot hLw_top (hg_xStar_top i) hw_step
    have hw_mem_K : ∀ j, w j ∈ Kcoord j := fun j ↦ by
      by_cases hj : j.val < i.val
      · simpa only [w, bcdPrefix_apply_of_lt _ _ hj] using hx_mem_K (ψ k) j
      · simpa only [w, bcdPrefix_apply_of_le _ _ (not_lt.1 hj)] using hx_mem_K p j
    have hupd_mem_K : ∀ a ∈ Kcoord i, Function.update w i a ∈ Kprod := fun a ha j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using ha
      · simpa only [Function.update_of_ne hji] using hw_mem_K j
    have hdist_lt : dist (Function.update w i (xStar i)) (Function.update w i (x (ψ k) i)) < δ :=
      (dist_update_le w i (xStar i) (x (ψ k) i)).trans_lt (by rw [dist_comm]; exact hN k hk)
    have hf_lt := hδ_unif _ (hupd_mem_K _ (hxStar_mem_K i)) _
      (hupd_mem_K _ (hx_mem_K (ψ k) i)) hdist_lt
    rw [Real.dist_eq] at hf_lt
    linarith [(abs_lt.1 hf_lt).2]
  have hΦ_sub_lim : Tendsto (fun k ↦ (Φ (x (ψ k))).toReal) atTop (𝓝 (Φ xStar).toReal) := by
    have hf_lim := (hf_cont.tendsto xStar).comp hψ_lim
    have hsum_lim := tendsto_finsetSum Finset.univ fun i _ ↦ hg_sub_lim i
    rw [(separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).2]
    exact (hf_lim.add hsum_lim).congr fun k ↦
      ((separable_components_finite_of_ne_top hg_bot (hΦ_fin (ψ k)).2).2).symm
  have hΦ_full_lim : Tendsto (fun k ↦ (Φ (x k)).toReal) atTop (𝓝 (Φ xStar).toReal) := by
    have hanti_real : Antitone (fun k ↦ (Φ (x k)).toReal) := fun a b hab ↦
      EReal.toReal_le_toReal (hΦ_anti hab) (hΦ_fin b).1 (hΦ_fin a).2
    obtain ⟨c, hc⟩ := hΦ_bdd_below
    have hci := tendsto_atTop_ciInf hanti_real ⟨c, fun _ ⟨k, hk⟩ ↦ hk ▸ hc k⟩
    have h_eq : ⨅ k, (Φ (x k)).toReal = (Φ xStar).toReal := tendsto_nhds_unique
      (hci.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))) hΦ_sub_lim
    rwa [h_eq] at hci
  exact ⟨hxStar_pi, hΦ_fin, ⟨hΦ_xStar_bot, hΦ_xStar_top⟩, hg_xStar_top, hg_sub_lim, hΦ_full_lim⟩

private lemma isMinOn_block_of_prefix_tendsto {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥)
    {x : ℕ → ∀ i, E i} {xStar : ∀ i, E i}
    (hΦ_fin : ∀ k, ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊥ ∧
      ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊤)
    (hΦ_xStar_top : (f xStar : EReal) + ∑ i, g i (xStar i) ≠ ⊤)
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hΦ_lim : Tendsto (fun k ↦ ((f (x k) : EReal) + ∑ i, g i (x k i)).toReal) atTop
      (𝓝 ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal))
    {ψ : ℕ → ℕ} (hψ_top : Tendsto ψ atTop atTop)
    {w : ℕ → ∀ i, E i} {i : Fin (m + 1)}
    (hw_eq : ∀ k, w k = bcdPrefix (x (ψ k)) (x (ψ k + 1)) i.val)
    (hw_coord_lim : ∀ j ≠ i, Tendsto (fun k ↦ w k j) atTop (𝓝 (xStar j)))
    (hg_w_lim : ∀ j ≠ i, Tendsto (fun k ↦ (g j (w k j)).toReal) atTop
      (𝓝 (g j (xStar j)).toReal)) :
    IsMinOn (fun y ↦ (f (Function.update xStar i y) : EReal) +
        ∑ j, g j (Function.update xStar i y j)) (X i) (xStar i) := by
  let Φ : (∀ j, E j) → EReal := fun z ↦ (f z : EReal) + ∑ j, g j (z j)
  have hg_xStar_top : ∀ j, g j (xStar j) ≠ ⊤ :=
    (separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).1
  have hw_top : ∀ k (j : Fin (m + 1)), g j (w k j) ≠ ⊤ := fun k j ↦ by
    have hlt_top : Φ (bcdPrefix (x (ψ k)) (x (ψ k + 1)) i.val) ≠ ⊤ :=
      ((phi_prefix_between hx_bcd (ψ k) (Nat.le_of_lt i.isLt)).2.trans_lt
        (lt_top_iff_ne_top.2 (hΦ_fin (ψ k)).2)).ne
    rw [← hw_eq k] at hlt_top
    exact (separable_components_finite_of_ne_top hg_bot hlt_top).1 j
  rw [isMinOn_iff]
  intro y hyXi
  simp only [Function.update_eq_self]
  by_cases hgy_top : g i y = ⊤
  · have hsum : ∑ j, g j (Function.update xStar i y j) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, hgy_top]
      exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun j _ ↦ hg_bot j _)
    rw [hsum, EReal.coe_add_top]
    exact le_top
  have hLHS_lim := tendsto_phi_prefix_toReal hg_bot hΦ_fin hx_bcd hΦ_lim hψ_top
    (i.isLt : i.val + 1 ≤ m + 1)
  have hupd_lim : Tendsto (fun k ↦ Function.update (w k) i y) atTop
      (𝓝 (Function.update xStar i y)) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using tendsto_const_nhds
    · simpa only [Function.update_of_ne hji] using hw_coord_lim j hji
  have htop_wy : ∀ k, Φ (Function.update (w k) i y) ≠ ⊤ := fun k ↦
    separable_update_ne_top hg_bot hgy_top fun j _ ↦ hw_top k j
  have htop_xy : Φ (Function.update xStar i y) ≠ ⊤ :=
    separable_update_ne_top hg_bot hgy_top fun j _ ↦ hg_xStar_top j
  have hRHS_lim : Tendsto (fun k ↦ (Φ (Function.update (w k) i y)).toReal) atTop
      (𝓝 (Φ (Function.update xStar i y)).toReal) := by
    have hf_y := (hf_cont.tendsto _).comp hupd_lim
    have hsum_y : Tendsto (fun k ↦ ∑ j, (g j (Function.update (w k) i y j)).toReal) atTop
        (𝓝 (∑ j, (g j (Function.update xStar i y j)).toReal)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using tendsto_const_nhds
      · simpa only [Function.update_of_ne hji] using hg_w_lim j hji
    rw [(separable_components_finite_of_ne_top hg_bot htop_xy).2]
    exact (hf_y.add hsum_y).congr fun k ↦
      ((separable_components_finite_of_ne_top hg_bot (htop_wy k)).2).symm
  have hle_real : (Φ xStar).toReal ≤ (Φ (Function.update xStar i y)).toReal := by
    refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall fun k ↦ ?_)
    have hmin := hx_bcd.isMinOn_step (ψ k) i
    rw [isMinOn_iff] at hmin
    have hle := hmin y hyXi
    rw [← hw_eq k] at hle
    have hupd_eq : Function.update (w k) i (x (ψ k + 1) i) =
        bcdPrefix (x (ψ k)) (x (ψ k + 1)) (i.val + 1) := by
      rw [hw_eq k, update_bcdPrefix]
    dsimp only [Nat.succ_eq_add_one]
    rw [← hupd_eq]
    exact EReal.toReal_le_toReal hle (separable_ne_bot f g hg_bot _) (htop_wy k)
  have hΦ_star_top : Φ xStar ≠ ⊤ := hΦ_xStar_top
  change Φ xStar ≤ Φ (Function.update xStar i y)
  rw [← EReal.coe_toReal hΦ_star_top (separable_ne_bot f g hg_bot xStar),
    ← EReal.coe_toReal htop_xy (separable_ne_bot f g hg_bot _), EReal.coe_le_coe_iff]
  exact hle_real

/-- **Subsequence convergence of cyclic block coordinate descent under limit-point uniqueness**:
along any convergent subsequence `x (φ k) → xStar` of a bounded cyclic BCD sequence with unique
block minimizers at `xStar` for $\Phi(z) = f(z) + \sum_{i=0}^m g_i(z_i)$ over closed blocks $X_i$,
the limit `xStar` is feasible, has finite objective value, and is blockwise minimal on
$\prod_i X_i$. -/
theorem isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i}
    (huniq : HasUniqueBlockMinimizerAt X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) xStar)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ IsBlockwiseMinOn X Φ xStar := by
  intro Φ
  obtain ⟨hxStar_pi, hΦ_fin, ⟨hΦ_xStar_bot, hΦ_xStar_top⟩, _, hg_sub_lim, hΦ_full_lim⟩ :=
    bcd_subseq_base_facts hX_closed hf_cont hg_bot hg_lsc hx_bcd hx0_top hx_bdd hφ_mono hφ_lim
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_top : Tendsto ψ atTop atTop :=
    hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hψ_lim : Tendsto (x ∘ ψ) atTop (𝓝 xStar) := hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hΦ_lsc : LowerSemicontinuous Φ := lowerSemicontinuous_separable hf_cont hg_bot hg_lsc
  have hK_comp : ∀ i, IsCompact (closure (Set.range (fun k ↦ x k i))) := fun i ↦ by
    obtain ⟨R, hR⟩ := hx_bdd.subset_closedBall 0
    refine (Metric.isBounded_iff_subset_closedBall (0 : E i) |>.2
      ⟨R, fun y hy ↦ ?_⟩).isCompact_closure
    rcases hy with ⟨k, rfl⟩
    have hk := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hk ⊢
    exact (norm_le_pi_norm (x k) i).trans hk
  have hind : ∀ r : ℕ, r ≤ m + 1 →
      (∀ j : Fin (m + 1), j.val < r →
        Tendsto (fun k ↦ x (ψ k + 1) j) atTop (𝓝 (xStar j)) ∧
        Tendsto (fun k ↦ (g j (x (ψ k + 1) j)).toReal) atTop (𝓝 (g j (xStar j)).toReal) ∧
        IsMinOn (fun y ↦ Φ (Function.update xStar j y)) (X j) (xStar j)) := by
    intro r
    induction r with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ r ih =>
      intro hr
      have ih' := ih (Nat.le_of_succ_le hr)
      let i : Fin (m + 1) := ⟨r, hr⟩
      let w : ℕ → ∀ j, E j := fun k ↦ bcdPrefix (x (ψ k)) (x (ψ k + 1)) i.val
      have hw_coord : ∀ j : Fin (m + 1),
          Tendsto (fun k ↦ w k j) atTop (𝓝 (xStar j)) ∧
          Tendsto (fun k ↦ (g j (w k j)).toReal) atTop (𝓝 (g j (xStar j)).toReal) := fun j ↦ by
        by_cases hj : j.val < r
        · have hij := ih' j hj
          have hcongr : ∀ k, w k j = x (ψ k + 1) j := fun k ↦ bcdPrefix_apply_of_lt _ _ hj
          exact ⟨hij.1.congr fun k ↦ (hcongr k).symm, hij.2.1.congr fun k ↦ by rw [hcongr k]⟩
        · have hcongr : ∀ k, w k j = x (ψ k) j := fun k ↦
            bcdPrefix_apply_of_le _ _ (not_lt.1 hj)
          exact ⟨((continuous_apply j).tendsto xStar |>.comp hψ_lim).congr fun k ↦ (hcongr k).symm,
            (hg_sub_lim j).congr fun k ↦ by rw [hcongr k]⟩
      have hw_lim : Tendsto w atTop (𝓝 xStar) := tendsto_pi_nhds.2 fun j ↦ (hw_coord j).1
      have hmin_i := isMinOn_block_of_prefix_tendsto hf_cont hg_bot hΦ_fin hΦ_xStar_top hx_bcd
        hΦ_full_lim hψ_top (fun _ ↦ rfl) (fun j _ ↦ (hw_coord j).1) (fun j _ ↦ (hw_coord j).2)
      have hv_lim : Tendsto (fun k ↦ x (ψ k + 1) i) atTop (𝓝 (xStar i)) := by
        refine tendsto_of_isCompact_of_subseq_eq (hK_comp i)
          (fun k ↦ subset_closure ⟨ψ k + 1, rfl⟩) fun σ yBar hσ_mono hσ_lim ↦ ?_
        have hyBar_Xi : yBar ∈ X i := (hX_closed i).mem_of_tendsto hσ_lim
          (Eventually.of_forall fun k ↦ hx_bcd.mem_coord (ψ (σ k) + 1) i)
        have hupd_lim : Tendsto (fun k ↦ bcdPrefix (x (ψ (σ k))) (x (ψ (σ k) + 1)) (i.val + 1))
            atTop (𝓝 (Function.update xStar i yBar)) :=
          ((hw_lim.comp hσ_mono.tendsto_atTop).update i hσ_lim).congr fun k ↦
            update_bcdPrefix (x (ψ (σ k))) (x (ψ (σ k) + 1)) i
        have hval_lim := tendsto_phi_prefix_toReal hg_bot hΦ_fin hx_bcd hΦ_full_lim
          (hψ_top.comp hσ_mono.tendsto_atTop) (i.isLt : i.val + 1 ≤ m + 1)
        have hle_star : Φ (Function.update xStar i yBar) ≤ Φ xStar := by
          by_contra hgt
          push Not at hgt
          obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
          have hev_lsc :=
            hupd_lim.eventually (hΦ_lsc (Function.update xStar i yBar) (t : EReal) ht2)
          have hlt_t : (Φ xStar).toReal < t := by
            dsimp only [Φ] at ht1 ⊢
            let r : ℝ := ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal
            have hr_eq : (f xStar : EReal) + ∑ i, g i (xStar i) = (r : EReal) :=
              (EReal.coe_toReal hΦ_xStar_top hΦ_xStar_bot).symm
            rw [hr_eq, EReal.coe_lt_coe_iff] at ht1
            exact ht1
          obtain ⟨k, hkl, hkv⟩ := (hev_lsc.and (hval_lim.eventually (Iio_mem_nhds hlt_t))).exists
          have htop_mid : Φ (bcdPrefix (x (ψ (σ k))) (x (ψ (σ k) + 1)) (i.val + 1)) ≠ ⊤ :=
            ((phi_prefix_between hx_bcd (ψ (σ k)) (i.isLt : i.val + 1 ≤ m + 1)).2.trans_lt
              (lt_top_iff_ne_top.2 (hΦ_fin (ψ (σ k))).2)).ne
          change (t : EReal) < Φ (bcdPrefix (x (ψ (σ k))) (x (ψ (σ k) + 1)) (i.val + 1)) at hkl
          rw [← EReal.coe_toReal htop_mid (separable_ne_bot f g hg_bot _),
            EReal.coe_lt_coe_iff] at hkl
          dsimp only [Φ] at hkl
          dsimp only [Function.comp_apply, Nat.succ_eq_add_one] at hkv
          linarith
        have hyBar_min : IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) yBar := by
          rw [isMinOn_iff] at hmin_i ⊢
          intro y hyXi
          exact hle_star.trans (by simpa only [Function.update_eq_self] using hmin_i y hyXi)
        exact huniq i yBar hyBar_Xi (xStar i) (hxStar_pi i (mem_univ i)) hyBar_min hmin_i
      have hgi_lim : Tendsto (fun k ↦ (g i (x (ψ k + 1) i)).toReal) atTop
          (𝓝 (g i (xStar i)).toReal) := by
        have hLHS_lim := tendsto_phi_prefix_toReal hg_bot hΦ_fin hx_bcd hΦ_full_lim hψ_top
          (i.isLt : i.val + 1 ≤ m + 1)
        have hupd_full : Tendsto (fun k ↦ bcdPrefix (x (ψ k)) (x (ψ k + 1)) (i.val + 1))
            atTop (𝓝 xStar) := by
          have hcomp := hw_lim.update i hv_lim
          rw [Function.update_eq_self] at hcomp
          exact hcomp.congr fun k ↦ update_bcdPrefix (x (ψ k)) (x (ψ k + 1)) i
        have hdiff := (hLHS_lim.sub ((hf_cont.tendsto xStar).comp hupd_full)).sub
          (tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ (hw_coord j).2)
        have hstar_eq : (Φ xStar).toReal - f xStar -
            ∑ j ∈ Finset.univ.erase i, (g j (xStar j)).toReal = (g i (xStar i)).toReal := by
          rw [(separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).2,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          ring
        have hk_eq : ∀ k, (Φ (bcdPrefix (x (ψ k)) (x (ψ k + 1)) (i.val + 1))).toReal -
            f (bcdPrefix (x (ψ k)) (x (ψ k + 1)) (i.val + 1)) -
            ∑ j ∈ Finset.univ.erase i, (g j (w k j)).toReal = (g i (x (ψ k + 1) i)).toReal := by
          intro k
          have htop_mid : Φ (bcdPrefix (x (ψ k)) (x (ψ k + 1)) (i.val + 1)) ≠ ⊤ :=
            ((phi_prefix_between hx_bcd (ψ k) (i.isLt : i.val + 1 ≤ m + 1)).2.trans_lt
              (lt_top_iff_ne_top.2 (hΦ_fin (ψ k)).2)).ne
          have hfin := (separable_components_finite_of_ne_top hg_bot htop_mid).2
          have hupd_eq := (update_bcdPrefix (x (ψ k)) (x (ψ k + 1)) i).symm
          have hsum_split : ∑ j, (g j (bcdPrefix (x (ψ k)) (x (ψ k + 1)) (i.val + 1) j)).toReal =
              (g i (x (ψ k + 1) i)).toReal +
                ∑ j ∈ Finset.univ.erase i, (g j (w k j)).toReal := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hupd_eq, Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hfin, hsum_split]; ring
        rw [hstar_eq] at hdiff
        exact hdiff.congr hk_eq
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
      · exact ih' j hlt
      · obtain rfl : j = i := Fin.ext heq; exact ⟨hv_lim, hgi_lim, hmin_i⟩
  refine ⟨hxStar_pi, lt_top_iff_ne_top.2 hΦ_xStar_top, hΦ_xStar_bot, ?_⟩
  rw [isBlockwiseMinOn_iff_isMinOn_update]
  exact ⟨hxStar_pi, fun i ↦ (hind (m + 1) le_rfl i i.isLt).2.2⟩

/-- **Subsequence convergence of cyclic block coordinate descent**: along any convergent
subsequence `x (φ k) → xStar` of a bounded cyclic BCD sequence with unique block minimizers for
$\Phi(z) = f(z) + \sum_{i=0}^m g_i(z_i)$ over closed blocks $X_i$, the limit `xStar` is feasible,
has finite objective value, and is blockwise minimal on $\prod_i X_i$. -/
theorem isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (huniq : HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)))
    {xStar : ∀ i, E i} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ IsBlockwiseMinOn X Φ xStar := by
  have hxStar_pi : xStar ∈ Set.pi Set.univ X :=
    (isClosed_set_pi fun i _ ↦ hX_closed i).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ hx_bcd.mem_pi (φ k))
  exact isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt hX_closed hf_cont hg_bot
    hg_lsc hx_bcd hx0_top hx_bdd (huniq.at hxStar_pi) hφ_mono hφ_lim

/-- **Cluster-point blockwise optimality under limit-point uniqueness**: every accumulation point
`xStar` (`MapClusterPt xStar atTop x`) of a bounded cyclic BCD sequence having unique block
minimizers at `xStar` is feasible, finite-valued, and blockwise minimal. -/
theorem isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq_of_uniqueAt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i}
    (huniq : HasUniqueBlockMinimizerAt X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) xStar)
    (hclust : MapClusterPt xStar atTop x) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ IsBlockwiseMinOn X Φ xStar := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  exact isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt hX_closed hf_cont hg_bot
    hg_lsc hx_bcd hx0_top hx_bdd huniq hφ_mono hφ_lim

/-- **Cluster-point blockwise optimality of cyclic block coordinate descent**: every
accumulation point `xStar` (`MapClusterPt xStar atTop x`) of a bounded cyclic BCD sequence with
unique block minimizers is feasible, finite-valued, and blockwise minimal. -/
theorem isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (huniq : HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)))
    {xStar : ∀ i, E i} (hclust : MapClusterPt xStar atTop x) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ IsBlockwiseMinOn X Φ xStar := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  exact isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq hX_closed hf_cont hg_bot hg_lsc
    hx_bcd hx0_top hx_bdd huniq hφ_mono hφ_lim

/-- **Two-block unconditional cluster-point optimality (Grippo–Sciandrone)**: for `2` blocks
(`m = 1`, `Fin 2`), every accumulation point `xStar` of a bounded cyclic BCD sequence is blockwise
minimal without requiring `Optimization.HasUniqueBlockMinimizerOn`. -/
theorem isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq_twoBlock {E : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i} (hclust : MapClusterPt xStar atTop x) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ IsBlockwiseMinOn X Φ xStar := by
  intro Φ
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  obtain ⟨hxStar_pi, hΦ_fin, ⟨hΦ_xStar_bot, hΦ_xStar_top⟩, _, hg_sub_lim, hΦ_full_lim⟩ :=
    bcd_subseq_base_facts hX_closed hf_cont hg_bot hg_lsc hx_bcd hx0_top hx_bdd hφ_mono hφ_lim
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_top : Tendsto ψ atTop atTop := hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hψ_lim : Tendsto (x ∘ ψ) atTop (𝓝 xStar) := hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hψ_pos : ∀ k, 1 ≤ ψ k := fun k ↦
    Nat.succ_le_of_lt ((Nat.zero_le (φ k)).trans_lt (hφ_mono (Nat.lt_succ_self k)))
  have hmin0 := isMinOn_block_of_prefix_tendsto hf_cont hg_bot hΦ_fin hΦ_xStar_top hx_bcd
    hΦ_full_lim hψ_top (i := (0 : Fin 2)) (w := fun k ↦ bcdPrefix (x (ψ k)) (x (ψ k + 1)) 0)
    (fun _ ↦ rfl)
    (fun j _ ↦ ((continuous_apply j).tendsto xStar |>.comp hψ_lim).congr
      fun k ↦ by simp only [bcdPrefix_zero, Function.comp_apply])
    (fun j _ ↦ (hg_sub_lim j).congr fun k ↦ by simp only [bcdPrefix_zero]; rfl)
  let p : ℕ → ℕ := fun k ↦ ψ k - 1
  have hp_succ : ∀ k, p k + 1 = ψ k := fun k ↦ Nat.sub_add_cancel (hψ_pos k)
  have hp_top : Tendsto p atTop atTop := tendsto_atTop_atTop.2 fun N ↦ by
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.1 hψ_top (N + 1)
    exact ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK k hk)⟩
  have hmin1 := isMinOn_block_of_prefix_tendsto hf_cont hg_bot hΦ_fin hΦ_xStar_top hx_bcd
    hΦ_full_lim hp_top (i := (1 : Fin 2)) (w := fun k ↦ bcdPrefix (x (p k)) (x (p k + 1)) 1)
    (fun _ ↦ rfl)
    (fun j hj ↦ by
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      exact ((continuous_apply (0 : Fin 2)).tendsto xStar |>.comp hψ_lim).congr
        fun k ↦ by simp [hp_succ])
    (fun j hj ↦ by
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      exact (hg_sub_lim 0).congr fun k ↦ by simp [hp_succ]; rfl)
  refine ⟨hxStar_pi, lt_top_iff_ne_top.2 hΦ_xStar_top, hΦ_xStar_bot, ?_⟩
  rw [isBlockwiseMinOn_iff_isMinOn_update]
  refine ⟨hxStar_pi, fun i ↦ ?_⟩
  fin_cases i
  · exact hmin0
  · exact hmin1

end ClusterPointOptimality

/-! ### Mordukhovich Limiting Stationarity and Smooth Normal-Cone Corollaries -/

section LimitingStationarity

private lemma charIndicator_pi_univ {ι : Type*} [Fintype ι] {E : ι → Type*}
    (X : ∀ i, Set (E i)) (z : ∀ i, E i) :
    VariationalAnalysis.charIndicator (Set.pi Set.univ X) z =
      ∑ i, VariationalAnalysis.charIndicator (X i) (z i) := by
  by_cases hz : z ∈ Set.pi Set.univ X
  · rw [VariationalAnalysis.charIndicator_of_mem hz]
    exact (Finset.sum_eq_zero fun i _ ↦
      VariationalAnalysis.charIndicator_of_mem (hz i (mem_univ i))).symm
  · rw [VariationalAnalysis.charIndicator_of_notMem hz]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
    obtain ⟨i₀, hi₀⟩ := hz
    classical
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      VariationalAnalysis.charIndicator_of_notMem hi₀]
    exact EReal.top_add_of_ne_bot
      (sum_ereal_ne_bot _ fun j _ ↦ VariationalAnalysis.charIndicator_ne_bot (X j) (z j))

private lemma blockSlice_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : (∀ j, E j) → ℝ} {xStar : ∀ j, E j} (hf : ContDiff ℝ 1 f) (i : ι) :
    HasFDerivAt (fun y ↦ f (xStar + blockLiftCLM E i (y - xStar i)))
      ((fderiv ℝ f xStar).comp (blockLiftCLM E i)) (xStar i) ∧
    ContDiffAt ℝ 1 (fun y ↦ f (xStar + blockLiftCLM E i (y - xStar i))) (xStar i) := by
  let φ : E i → ∀ j, E j := fun y ↦ xStar + blockLiftCLM E i (y - xStar i)
  have hφ_at : φ (xStar i) = xStar := by simp [φ]
  let hφ_deriv := ((blockLiftCLM E i).hasFDerivAt.comp (xStar i)
    ((hasFDerivAt_id (xStar i)).sub_const (xStar i))).const_add xStar
  have hf_deriv : HasFDerivAt f (fderiv ℝ f xStar) (φ (xStar i)) := by
    rw [hφ_at]
    exact (hf.differentiable one_ne_zero xStar).hasFDerivAt
  have hφ_c1 : ContDiffAt ℝ 1 φ (xStar i) := contDiffAt_const.add
    ((blockLiftCLM E i).contDiff.contDiffAt.comp (xStar i) (contDiffAt_id.sub contDiffAt_const))
  exact ⟨hf_deriv.comp (xStar i) hφ_deriv, hf.contDiffAt.comp (xStar i) hφ_c1⟩

private lemma clm_eq_sum_comp_blockLiftCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (L : (∀ j, E j) →L[ℝ] ℝ) :
    L = ∑ i : ι, (L.comp (blockLiftCLM E i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) i) := by
  ext v
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, blockLiftCLM_apply]
  have hv : ∑ i : ι, Pi.single i (v i) = v := by ext j; simp
  rw [← map_sum, hv]

/-- **Mordukhovich limiting stationarity from blockwise optimality**: if `f` is `C¹`, every
`g i` avoids `⊥`, and `xStar` is a finite-valued blockwise minimizer of
`Φ(z) = f(z) + ∑ i, g i (z i)` on `Set.pi Set.univ X`, then
`0 ∈ VariationalAnalysis.limitingSubdiff (Φ + charIndicator (Set.pi Set.univ X)) xStar`. -/
theorem zero_mem_limitingSubdiff_of_isBlockwiseMinOn {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥)
    {xStar : ∀ i, E i}
    (hmin : IsBlockwiseMinOn X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) xStar)
    (htop : (f xStar : EReal) + ∑ i, g i (xStar i) ≠ ⊤) :
    (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) xStar := by
  let ψ : ∀ i, E i → EReal := fun i y ↦ g i y + VariationalAnalysis.charIndicator (X i) y
  have hobj_eq : (fun z : ∀ i, E i ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) =
      fun z ↦ (∑ i, ψ i (z i)) + (f z : EReal) := by
    ext z
    rw [charIndicator_pi_univ X z, add_assoc, ← Finset.sum_add_distrib, add_comm (f z : EReal)]
  rw [hobj_eq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf.contDiffAt,
    zero_sub]
  have h_sum_eq : -fderiv ℝ f xStar =
      ∑ i : Fin (m + 1), (-((fderiv ℝ f xStar).comp (blockLiftCLM E i))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := E) i) := by
    simpa only [ContinuousLinearMap.neg_comp] using
      clm_eq_sum_comp_blockLiftCLM (-fderiv ℝ f xStar)
  rw [h_sum_eq]
  refine VariationalAnalysis.mem_limitingSubdiff_sum_pi fun i ↦ ?_
  obtain ⟨hslice_deriv, hslice_c1⟩ := blockSlice_hasFDerivAt hf i
  let f_i : E i → ℝ := fun y ↦ f (xStar + blockLiftCLM E i (y - xStar i))
  have hf_eq : -((fderiv ℝ f xStar).comp (blockLiftCLM E i)) = 0 - fderiv ℝ f_i (xStar i) := by
    rw [zero_sub, hslice_deriv.fderiv]
  rw [hf_eq, ← VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hslice_c1]
  have hxStar_Xi : xStar i ∈ X i := (isBlockwiseMinOn_iff.1 hmin).1 i (mem_univ i)
  have hgi_top : g i (xStar i) ≠ ⊤ := (separable_components_finite_of_ne_top hg_bot htop).1 i
  have hval_bot : ψ i (xStar i) + (f_i (xStar i) : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hg_bot i _,
      VariationalAnalysis.charIndicator_ne_bot (X i) _⟩, EReal.coe_ne_bot _⟩
  have hval_top : ψ i (xStar i) + (f_i (xStar i) : EReal) ≠ ⊤ := by
    dsimp only [ψ, f_i]
    rw [VariationalAnalysis.charIndicator_of_mem hxStar_Xi, add_zero]
    exact EReal.add_ne_top hgi_top (EReal.coe_ne_top _)
  refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn
    hval_bot hval_top Filter.univ_mem ?_
  rw [isMinOn_iff]
  intro y _
  by_cases hyXi : y ∈ X i
  · have hblk : (f xStar : EReal) + ∑ j, g j (xStar j) ≤
        (f (Function.update xStar i y) : EReal) + ∑ j, g j (Function.update xStar i y j) :=
      (isBlockwiseMinOn_iff.1 hmin).2 i y hyXi
    rw [← add_blockLiftCLM_sub_eq_update xStar i y] at hblk
    have hrest_top : ∀ j ∈ Finset.univ.erase i, g j (xStar j) ≠ ⊤ := fun j _ ↦
      (separable_components_finite_of_ne_top hg_bot htop).1 j
    let c : ℝ := ∑ j ∈ Finset.univ.erase i, (g j (xStar j)).toReal
    have hc : ∑ j ∈ Finset.univ.erase i, g j (xStar j) = (c : EReal) :=
      (sum_ereal_toReal (Finset.univ.erase i) (fun j _ ↦ hg_bot j _) hrest_top).1
    have hL_eq : (f xStar : EReal) + ∑ j, g j (xStar j) =
        (g i (xStar i) + (f_i (xStar i) : EReal)) + (c : EReal) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hc]
      simp only [f_i, sub_self, map_zero, add_zero]; abel
    have hR_eq : (f (xStar + blockLiftCLM E i (y - xStar i)) : EReal) +
          ∑ j, g j ((xStar + blockLiftCLM E i (y - xStar i)) j) =
        (g i y + (f_i y : EReal)) + (c : EReal) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hcoord_erase : ∑ j ∈ Finset.univ.erase i,
            g j ((xStar + blockLiftCLM E i (y - xStar i)) j) = (c : EReal) := by
        rw [← hc]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [show (xStar + blockLiftCLM E i (y - xStar i)) i = y by simp, hcoord_erase]
      dsimp only [f_i]; abel
    rw [hL_eq, hR_eq] at hblk
    have hle_cancel : g i (xStar i) + (f_i (xStar i) : EReal) ≤ g i y + (f_i y : EReal) := by
      have hadd := add_le_add_right hblk ((-c : ℝ) : EReal)
      have hcancel : ∀ a : EReal, ((-c : ℝ) : EReal) + (a + (c : EReal)) = a := fun a ↦ by
        cases a with
        | bot => simp
        | top => simp
        | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
      rwa [hcancel, hcancel] at hadd
    simpa only [ψ, VariationalAnalysis.charIndicator_of_mem hxStar_Xi,
      VariationalAnalysis.charIndicator_of_mem hyXi, add_zero] using hle_cancel
  · dsimp only [ψ]
    rw [VariationalAnalysis.charIndicator_of_notMem hyXi,
      EReal.add_top_of_ne_bot (hg_bot i y), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- **Mordukhovich limiting stationarity under limit-point uniqueness**: combines
`Optimization.isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt` and
`Optimization.zero_mem_limitingSubdiff_of_isBlockwiseMinOn`. -/
theorem zero_mem_limitingSubdiff_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i}
    (huniq : HasUniqueBlockMinimizerAt X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) xStar)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) xStar := by
  obtain ⟨-, htop, -, hmin⟩ := isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt
    hX_closed hf.continuous hg_bot hg_lsc hx_bcd hx0_top hx_bdd huniq hφ_mono hφ_lim
  exact zero_mem_limitingSubdiff_of_isBlockwiseMinOn hf hg_bot hmin htop.ne

/-- **Mordukhovich limiting stationarity of cyclic BCD subsequence limits**: combines
`Optimization.isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq` and
`Optimization.zero_mem_limitingSubdiff_of_isBlockwiseMinOn`. -/
theorem zero_mem_limitingSubdiff_of_tendsto_subseq_isCyclicBCDSeq {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (huniq : HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)))
    {xStar : ∀ i, E i} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) xStar := by
  obtain ⟨-, htop, -, hmin⟩ := isBlockwiseMinOn_of_tendsto_subseq_isCyclicBCDSeq hX_closed
    hf.continuous hg_bot hg_lsc hx_bcd hx0_top hx_bdd huniq hφ_mono hφ_lim
  exact zero_mem_limitingSubdiff_of_isBlockwiseMinOn hf hg_bot hmin htop.ne

/-- **Mordukhovich limiting stationarity of cyclic BCD accumulation points under limit-point
uniqueness**: every accumulation point `xStar` having unique block minimizers at `xStar` satisfies
`0 ∈ limitingSubdiff (Φ + charIndicator (Set.pi Set.univ X)) xStar`. -/
theorem zero_mem_limitingSubdiff_of_clusterPt_isCyclicBCDSeq_of_uniqueAt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i}
    (huniq : HasUniqueBlockMinimizerAt X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) xStar)
    (hclust : MapClusterPt xStar atTop x) :
    (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) xStar := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  exact zero_mem_limitingSubdiff_of_tendsto_subseq_isCyclicBCDSeq_of_uniqueAt hX_closed hf hg_bot
    hg_lsc hx_bcd hx0_top hx_bdd huniq hφ_mono hφ_lim

/-- **Mordukhovich limiting stationarity of cyclic BCD accumulation points**: every accumulation
point `xStar` (`MapClusterPt xStar atTop x`) of a bounded cyclic BCD sequence with unique block
minimizers satisfies `0 ∈ limitingSubdiff (Φ + charIndicator (Set.pi Set.univ X)) xStar`. -/
theorem zero_mem_limitingSubdiff_of_clusterPt_isCyclicBCDSeq {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (huniq : HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)))
    {xStar : ∀ i, E i} (hclust : MapClusterPt xStar atTop x) :
    (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) xStar := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  exact zero_mem_limitingSubdiff_of_tendsto_subseq_isCyclicBCDSeq hX_closed hf hg_bot hg_lsc
    hx_bcd hx0_top hx_bdd huniq hφ_mono hφ_lim

/-- Block Fréchet normal-cone optimality from blockwise optimality when each `h i` is `C¹`. -/
theorem neg_partialFDeriv_add_fderiv_mem_frechetNormalCone_of_isBlockwiseMinOn {m : ℕ}
    {E : Fin (m + 1) → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ∀ i, E i → ℝ} (hh : ∀ i, ContDiff ℝ 1 (h i)) {xStar : ∀ i, E i}
    (hmin : IsBlockwiseMinOn X (fun z ↦ (f z : EReal) + ∑ i, (h i (z i) : EReal)) xStar)
    (i : Fin (m + 1)) :
    -((fderiv ℝ f xStar).comp (blockLiftCLM E i) + fderiv ℝ (h i) (xStar i)) ∈
      VariationalAnalysis.frechetNormalCone (X i) (xStar i) := by
  have hxStar_Xi : xStar i ∈ X i := (isBlockwiseMinOn_iff.1 hmin).1 i (mem_univ i)
  let c : ℝ := ∑ j ∈ Finset.univ.erase i, h j (xStar j)
  let φ_i : E i → ℝ := fun y ↦ f (xStar + blockLiftCLM E i (y - xStar i)) + h i y
  have hmin_φ : IsLocalMinOn φ_i (X i) (xStar i) :=
      eventually_nhdsWithin_of_forall fun y hyXi ↦ by
    have hblk : (f xStar : EReal) + ∑ j, (h j (xStar j) : EReal) ≤
        (f (Function.update xStar i y) : EReal) +
          ∑ j, (h j (Function.update xStar i y j) : EReal) :=
      (isBlockwiseMinOn_iff.1 hmin).2 i y hyXi
    rw [← add_blockLiftCLM_sub_eq_update xStar i y] at hblk
    have hL : (f xStar : EReal) + ∑ j, (h j (xStar j) : EReal) =
        ((φ_i (xStar i) + c : ℝ) : EReal) := by
      have hcoe : ∑ j, (h j (xStar j) : EReal) = ((∑ j, h j (xStar j) : ℝ) : EReal) :=
        (sum_ereal_toReal Finset.univ (fun _ _ ↦ EReal.coe_ne_bot _)
          (fun _ _ ↦ EReal.coe_ne_top _)).1
      rw [hcoe, ← EReal.coe_add]
      congr 1; dsimp only [φ_i, c]
      rw [sub_self, map_zero, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    have hR : (f (xStar + blockLiftCLM E i (y - xStar i)) : EReal) +
          ∑ j, (h j ((xStar + blockLiftCLM E i (y - xStar i)) j) : EReal) =
        ((φ_i y + c : ℝ) : EReal) := by
      have hcoe : ∑ j, (h j ((xStar + blockLiftCLM E i (y - xStar i)) j) : EReal) =
          ((∑ j, h j ((xStar + blockLiftCLM E i (y - xStar i)) j) : ℝ) : EReal) :=
        (sum_ereal_toReal Finset.univ (fun _ _ ↦ EReal.coe_ne_bot _)
          (fun _ _ ↦ EReal.coe_ne_top _)).1
      rw [hcoe, ← EReal.coe_add]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hcoord_erase : ∑ j ∈ Finset.univ.erase i,
            h j ((xStar + blockLiftCLM E i (y - xStar i)) j) = c :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [show (xStar + blockLiftCLM E i (y - xStar i)) i = y by simp, hcoord_erase]
      dsimp only [φ_i]; ring
    rw [hL, hR, EReal.coe_le_coe_iff] at hblk
    exact add_le_add_iff_right c |>.1 hblk
  exact VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    hxStar_Xi hmin_φ ((blockSlice_hasFDerivAt hf i).1.add
      (((hh i).differentiable one_ne_zero (xStar i)).hasFDerivAt))

/-- Block Fréchet normal-cone optimality for purely smooth objectives (`g = 0`). -/
theorem neg_partialFDeriv_mem_frechetNormalCone_of_isBlockwiseMinOn {m : ℕ}
    {E : Fin (m + 1) → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f) {xStar : ∀ i, E i}
    (hmin : IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) xStar) (i : Fin (m + 1)) :
    -((fderiv ℝ f xStar).comp (blockLiftCLM E i)) ∈
      VariationalAnalysis.frechetNormalCone (X i) (xStar i) := by
  have hzero : (fun z : ∀ j, E j ↦ (f z : EReal) + ∑ j : Fin (m + 1), ((0 : ℝ) : EReal)) =
      fun z ↦ (f z : EReal) := by ext z; simp
  have res := neg_partialFDeriv_add_fderiv_mem_frechetNormalCone_of_isBlockwiseMinOn hf
    (h := fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (by simpa only [hzero] using hmin) i
  have hf0 : fderiv ℝ (fun _ : E i ↦ (0 : ℝ)) (xStar i) = 0 := by simp
  rw [hf0, add_zero] at res
  exact res

/-- **Smooth block limiting normal-cone corollary with separable `C¹` terms under limit-point
uniqueness**: at any accumulation point `xStar` having unique block minimizers at `xStar`, the
negative block differential lies in `limitingNormalCone (X i) (xStar i)`. -/
theorem neg_partialFDeriv_add_fderiv_mem_limitingNormalCone_of_clusterPt_of_uniqueAt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ∀ i, E i → ℝ} (hh : ∀ i, ContDiff ℝ 1 (h i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, (h i (z i) : EReal)) x)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i}
    (huniq :
      HasUniqueBlockMinimizerAt X (fun z ↦ (f z : EReal) + ∑ i, (h i (z i) : EReal)) xStar)
    (hclust : MapClusterPt xStar atTop x) (i : Fin (m + 1)) :
    -((fderiv ℝ f xStar).comp (blockLiftCLM E i) + fderiv ℝ (h i) (xStar i)) ∈
      VariationalAnalysis.limitingNormalCone (X i) (xStar i) := by
  have hx0_top : (f (x 0) : EReal) + ∑ j, (h j (x 0 j) : EReal) < ⊤ := by
    have hcoe : ∑ j, (h j (x 0 j) : EReal) = ((∑ j, h j (x 0 j) : ℝ) : EReal) :=
      (sum_ereal_toReal Finset.univ (fun _ _ ↦ EReal.coe_ne_bot _)
        (fun _ _ ↦ EReal.coe_ne_top _)).1
    rw [hcoe, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  obtain ⟨-, -, -, hmin⟩ := isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq_of_uniqueAt hX_closed
    hf.continuous (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun j ↦ (continuous_coe_real_ereal.comp (hh j).continuous).lowerSemicontinuous)
    hx_bcd hx0_top hx_bdd huniq hclust
  exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone (X i) (xStar i)
    (neg_partialFDeriv_add_fderiv_mem_frechetNormalCone_of_isBlockwiseMinOn hf hh hmin i)

/-- **Smooth block limiting normal-cone corollary with separable `C¹` terms**: at any
accumulation point `xStar` of a bounded cyclic BCD sequence with unique block minimizers for
`f z + ∑ i, h i (z i)`, the negative block differential lies in
`limitingNormalCone (X i) (xStar i)`. -/
theorem neg_partialFDeriv_add_fderiv_mem_limitingNormalCone_of_clusterPt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ∀ i, E i → ℝ} (hh : ∀ i, ContDiff ℝ 1 (h i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal) + ∑ i, (h i (z i) : EReal)) x)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (huniq : HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal) + ∑ i, (h i (z i) : EReal)))
    {xStar : ∀ i, E i} (hclust : MapClusterPt xStar atTop x) (i : Fin (m + 1)) :
    -((fderiv ℝ f xStar).comp (blockLiftCLM E i) + fderiv ℝ (h i) (xStar i)) ∈
      VariationalAnalysis.limitingNormalCone (X i) (xStar i) := by
  have hx0_top : (f (x 0) : EReal) + ∑ j, (h j (x 0 j) : EReal) < ⊤ := by
    have hcoe : ∑ j, (h j (x 0 j) : EReal) = ((∑ j, h j (x 0 j) : ℝ) : EReal) :=
      (sum_ereal_toReal Finset.univ (fun _ _ ↦ EReal.coe_ne_bot _)
        (fun _ _ ↦ EReal.coe_ne_top _)).1
    rw [hcoe, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  obtain ⟨-, -, -, hmin⟩ := isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq hX_closed hf.continuous
    (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun j ↦ (continuous_coe_real_ereal.comp (hh j).continuous).lowerSemicontinuous)
    hx_bcd hx0_top hx_bdd huniq hclust
  exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone (X i) (xStar i)
    (neg_partialFDeriv_add_fderiv_mem_frechetNormalCone_of_isBlockwiseMinOn hf hh hmin i)

/-- **Smooth block limiting normal-cone corollary under limit-point uniqueness**: at any
accumulation point `xStar` having unique block minimizers at `xStar`,
`-(fderiv ℝ f xStar).comp (blockLiftCLM E i) ∈ limitingNormalCone (X i) (xStar i)`. -/
theorem neg_partialFDeriv_mem_limitingNormalCone_of_clusterPt_of_uniqueAt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal)) x)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {xStar : ∀ i, E i}
    (huniq : HasUniqueBlockMinimizerAt X (fun z ↦ (f z : EReal)) xStar)
    (hclust : MapClusterPt xStar atTop x) (i : Fin (m + 1)) :
    -((fderiv ℝ f xStar).comp (blockLiftCLM E i)) ∈
      VariationalAnalysis.limitingNormalCone (X i) (xStar i) := by
  have hzero : (fun z : ∀ j, E j ↦ (f z : EReal) + ∑ j : Fin (m + 1), ((0 : ℝ) : EReal)) =
      fun z ↦ (f z : EReal) := by ext z; simp
  have res := neg_partialFDeriv_add_fderiv_mem_limitingNormalCone_of_clusterPt_of_uniqueAt
    hX_closed hf (h := fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (by simpa only [hzero] using hx_bcd)
    hx_bdd (by simpa only [hzero] using huniq) hclust i
  have hf0 : fderiv ℝ (fun _ : E i ↦ (0 : ℝ)) (xStar i) = 0 := by simp
  rw [hf0, add_zero] at res
  exact res

/-- **Smooth block limiting normal-cone corollary**: at any accumulation point `xStar` of a
bounded cyclic BCD sequence with unique block minimizers for a `C¹` objective `f`, the negative
partial Fréchet derivative `-(fderiv ℝ f xStar).comp (blockLiftCLM E i)` lies in
`VariationalAnalysis.limitingNormalCone (X i) (xStar i)` for every block `i`. -/
theorem neg_partialFDeriv_mem_limitingNormalCone_of_clusterPt {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal)) x)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (huniq : HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal)))
    {xStar : ∀ i, E i} (hclust : MapClusterPt xStar atTop x) (i : Fin (m + 1)) :
    -((fderiv ℝ f xStar).comp (blockLiftCLM E i)) ∈
      VariationalAnalysis.limitingNormalCone (X i) (xStar i) := by
  have hzero : (fun z : ∀ j, E j ↦ (f z : EReal) + ∑ j : Fin (m + 1), ((0 : ℝ) : EReal)) =
      fun z ↦ (f z : EReal) := by ext z; simp
  have res := neg_partialFDeriv_add_fderiv_mem_limitingNormalCone_of_clusterPt hX_closed hf
    (h := fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (by simpa only [hzero] using hx_bcd)
    hx_bdd (by simpa only [hzero] using huniq) hclust i
  have hf0 : fderiv ℝ (fun _ : E i ↦ (0 : ℝ)) (xStar i) = 0 := by simp
  rw [hf0, add_zero] at res
  exact res

end LimitingStationarity

end Optimization
