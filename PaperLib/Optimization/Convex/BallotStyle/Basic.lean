/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Ballot Styles, Valid Ballots, and Swap Voting-Machine Tallies

Foundational combinatorial definitions for ballot styles, overvote-free ballot sets, candidate
selection counts, honest voting-machine tallies, and candidate-target swap misconfiguration
models.

## Main declarations

- `Optimization.BallotStyle`: ballot style partitioning a finite set of candidates across a
  nonempty finite set of contests with per-contest vote limits `1 ≤ v_c ≤ |𝒩_c|`.
- `Optimization.BallotStyle.card_candidates_pos`, `Optimization.BallotStyle.candidates_nonempty`,
  `Optimization.BallotStyle.cand_nonempty`, `Optimization.BallotStyle.card_cand_pos`,
  `Optimization.BallotStyle.contest_eq_of_mem`, `Optimization.BallotStyle.existsUnique_contest`,
  `Optimization.BallotStyle.contestOf`, `Optimization.BallotStyle.mem_candidates_contestOf`,
  `Optimization.BallotStyle.contestOf_eq_iff`, `Optimization.BallotStyle.biUnion_candidates`,
  `Optimization.BallotStyle.sum_card_candidates`: partition and cardinality properties of contests.
- `Optimization.voteCount`, `Optimization.voteCount_eq_sum_ite`,
  `Optimization.voteCount_eq_card_filter`, `Optimization.voteCount_le_length`,
  `Optimization.voteCount_zero`, `Optimization.VotingMachine`, `Optimization.swapSet`,
  `Optimization.mem_swapSet_iff`, `Optimization.mem_swapSet_iff_exists_ne`,
  `Optimization.card_swapSet`: raw target vote counts, voting-machine tally functions, and the
  set of non-identity candidate bijections.
- `Optimization.BallotStyle.IsNoncompetitive`, `Optimization.BallotStyle.IsCompetitive`,
  `Optimization.BallotStyle.isCompetitive_or_isNoncompetitive`,
  `Optimization.BallotStyle.not_isCompetitive_iff_isNoncompetitive`,
  `Optimization.BallotStyle.contestCount`, `Optimization.BallotStyle.validBallots`,
  `Optimization.BallotStyle.empty_mem_validBallots`,
  `Optimization.BallotStyle.singleton_mem_validBallots`,
  `Optimization.BallotStyle.subset_mem_validBallots`: contest competitiveness, per-contest ballot
  counts, and the downward-closed set of overvote-free ballots.
- `Optimization.BallotStyle.honestTally`, `Optimization.BallotStyle.honestTally_eq_voteCount`,
  `Optimization.BallotStyle.IsOperatingIncorrectly`, `Optimization.BallotStyle.swapContestCount`,
  `Optimization.BallotStyle.swapTally`, `Optimization.BallotStyle.swapTally_one`,
  `Optimization.BallotStyle.swapUncertaintySet`: honest and swap-misconfigured voting-machine
  tallies and the swap uncertainty set.
- `Optimization.BallotStyle.exists_nondegenerate`: concrete non-degenerate ballot-style witness
  with both competitive and noncompetitive contests, a valid ballot deck, and a detectable swap
  machine.

## References

* Braden L. Crimmins, J. Alex Halderman, Bradley Sturt, *Improving the Security of United States
  Elections with Robust Optimization*, arXiv:2308.02306 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace Optimization

/-- A ballot style partitioning a finite set of candidates `Cand` across a nonempty finite set of
contests `Contest`, with per-contest vote limits `1 ≤ v_c ≤ |𝒩_c|`. -/
@[ext]
structure BallotStyle (Cand Contest : Type*) [Fintype Cand] [Fintype Contest] where
  /-- For each contest `c`, the finite set `𝒩_c` of candidates appearing in `c`. -/
  candidates : Contest → Finset Cand
  /-- For each contest `c`, the maximum number `v_c` of candidates a voter may select. -/
  maxVotes : Contest → ℕ
  /-- Every ballot style contains at least one contest. -/
  contest_nonempty : Nonempty Contest
  /-- Every candidate appears in at least one contest. -/
  exists_contest : ∀ i : Cand, ∃ c : Contest, i ∈ candidates c
  /-- Distinct contests have disjoint candidate sets. -/
  pairwiseDisjoint : Pairwise fun c₁ c₂ ↦ Disjoint (candidates c₁) (candidates c₂)
  /-- Every contest permits at least one selection (`1 ≤ v_c`). -/
  one_le_maxVotes : ∀ c : Contest, 1 ≤ maxVotes c
  /-- The selection limit in each contest does not exceed its candidate count (`v_c ≤ |𝒩_c|`). -/
  maxVotes_le_card : ∀ c : Contest, maxVotes c ≤ (candidates c).card

section VoteCount

/-- Total number of ballots in a deck `β` that select target `i` (`|{b : i ∈ β_b}|`). -/
noncomputable def voteCount {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) : ℕ := by
  classical
  exact (Finset.univ.filter fun b : Fin B ↦ i ∈ β b).card

theorem voteCount_eq_sum_ite {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (i : Cand) [DecidablePred fun b : Fin B ↦ i ∈ β b] :
    voteCount β i = ∑ b : Fin B, if i ∈ β b then 1 else 0 := by
  classical
  rw [voteCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : i ∈ β b <;> simp [h]

theorem voteCount_eq_card_filter {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (i : Cand) [DecidablePred fun b : Fin B ↦ i ∈ β b] :
    voteCount β i = (Finset.univ.filter fun b : Fin B ↦ i ∈ β b).card := by
  rw [voteCount_eq_sum_ite, Finset.card_filter]

theorem voteCount_le_length {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) :
    voteCount β i ≤ B := by
  classical
  rw [voteCount]
  calc
    (Finset.univ.filter fun b : Fin B ↦ i ∈ β b).card ≤ (Finset.univ : Finset (Fin B)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = B := by simp

@[simp]
theorem voteCount_zero {Cand : Type*} (β : Fin 0 → Finset Cand) (i : Cand) :
    voteCount β i = 0 := by
  classical
  simp [voteCount]

end VoteCount

/-- A voting-machine tally function mapping any deck `(β_1, …, β_B)` to candidate vote totals. -/
abbrev VotingMachine (Cand : Type*) := ∀ (B : ℕ), (Fin B → Finset Cand) → Cand → ℕ

section SwapSet

/-- The finite set `Σ` of all non-identity bijections `σ : Cand ≃ Cand`. -/
noncomputable def swapSet (Cand : Type*) [Fintype Cand] : Finset (Equiv.Perm Cand) := by
  classical
  exact Finset.univ.erase 1

@[simp]
theorem mem_swapSet_iff {Cand : Type*} [Fintype Cand] {σ : Equiv.Perm Cand} :
    σ ∈ swapSet Cand ↔ σ ≠ 1 := by
  classical
  simp [swapSet]

/-- A permutation belongs to `Σ` if and only if it moves at least one candidate. -/
theorem mem_swapSet_iff_exists_ne {Cand : Type*} [Fintype Cand] {σ : Equiv.Perm Cand} :
    σ ∈ swapSet Cand ↔ ∃ i : Cand, σ i ≠ i := by
  rw [mem_swapSet_iff, ne_eq, Equiv.ext_iff, not_forall]
  rfl

/-- The number of non-identity candidate-target bijections is `|Σ| = N! - 1`. -/
theorem card_swapSet (Cand : Type*) [Fintype Cand] :
    (swapSet Cand).card = (Fintype.card Cand).factorial - 1 := by
  classical
  simp [swapSet, Fintype.card_perm]

end SwapSet

section BallotStyleAPI

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Every contest in a ballot style contains at least one candidate. -/
theorem card_candidates_pos (S : BallotStyle Cand Contest) (c : Contest) :
    0 < (S.candidates c).card :=
  lt_of_lt_of_le (Nat.succ_pos 0) ((S.one_le_maxVotes c).trans (S.maxVotes_le_card c))

/-- Every contest's candidate set is nonempty. -/
theorem candidates_nonempty (S : BallotStyle Cand Contest) (c : Contest) :
    (S.candidates c).Nonempty :=
  Finset.card_pos.mp (S.card_candidates_pos c)

/-- Every ballot style has at least one candidate. -/
theorem cand_nonempty (S : BallotStyle Cand Contest) : Nonempty Cand := by
  obtain ⟨c⟩ := S.contest_nonempty
  obtain ⟨i, _⟩ := S.candidates_nonempty c
  exact ⟨i⟩

/-- The total number of candidates in any ballot style is positive. -/
theorem card_cand_pos (S : BallotStyle Cand Contest) : 0 < Fintype.card Cand :=
  @Fintype.card_pos Cand _ S.cand_nonempty

/-- Two contests sharing a candidate must be equal. -/
theorem contest_eq_of_mem (S : BallotStyle Cand Contest) {c₁ c₂ : Contest} {i : Cand}
    (h₁ : i ∈ S.candidates c₁) (h₂ : i ∈ S.candidates c₂) : c₁ = c₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (S.pairwiseDisjoint hne) h₁ h₂

/-- Each candidate belongs to a unique contest. -/
theorem existsUnique_contest (S : BallotStyle Cand Contest) (i : Cand) :
    ∃! c : Contest, i ∈ S.candidates c := by
  obtain ⟨c, hc⟩ := S.exists_contest i
  exact ⟨c, hc, fun c' hc' ↦ S.contest_eq_of_mem hc' hc⟩

/-- The unique contest containing candidate `i`. -/
noncomputable def contestOf (S : BallotStyle Cand Contest) (i : Cand) : Contest :=
  (S.exists_contest i).choose

@[simp]
theorem mem_candidates_contestOf (S : BallotStyle Cand Contest) (i : Cand) :
    i ∈ S.candidates (S.contestOf i) :=
  (S.exists_contest i).choose_spec

theorem contestOf_eq_iff (S : BallotStyle Cand Contest) {i : Cand} {c : Contest} :
    S.contestOf i = c ↔ i ∈ S.candidates c := by
  constructor
  · rintro rfl
    exact S.mem_candidates_contestOf i
  · intro hi
    exact S.contest_eq_of_mem (S.mem_candidates_contestOf i) hi

/-- The contest candidate sets partition the full candidate set. -/
@[simp]
theorem biUnion_candidates (S : BallotStyle Cand Contest) [DecidableEq Cand] :
    Finset.univ.biUnion S.candidates = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact S.exists_contest i

/-- Summing contest cardinalities yields the total number of candidates. -/
theorem sum_card_candidates (S : BallotStyle Cand Contest) :
    ∑ c : Contest, (S.candidates c).card = Fintype.card Cand := by
  classical
  have hdisj : ((Finset.univ : Finset Contest) : Set Contest).PairwiseDisjoint S.candidates :=
    fun _ _ _ _ hne ↦ S.pairwiseDisjoint hne
  rw [← Finset.card_biUnion hdisj, S.biUnion_candidates, Finset.card_univ]

/-- A contest `c` is noncompetitive if `|𝒩_c| = v_c`. -/
def IsNoncompetitive (S : BallotStyle Cand Contest) (c : Contest) : Prop :=
  (S.candidates c).card = S.maxVotes c

@[simp]
theorem isNoncompetitive_iff (S : BallotStyle Cand Contest) (c : Contest) :
    S.IsNoncompetitive c ↔ (S.candidates c).card = S.maxVotes c := by
  rfl

/-- A contest `c` is competitive if `v_c < |𝒩_c|`. -/
def IsCompetitive (S : BallotStyle Cand Contest) (c : Contest) : Prop :=
  S.maxVotes c < (S.candidates c).card

@[simp]
theorem isCompetitive_iff (S : BallotStyle Cand Contest) (c : Contest) :
    S.IsCompetitive c ↔ S.maxVotes c < (S.candidates c).card := by
  rfl

/-- Every contest in a ballot style is either competitive or noncompetitive. -/
theorem isCompetitive_or_isNoncompetitive (S : BallotStyle Cand Contest) (c : Contest) :
    S.IsCompetitive c ∨ S.IsNoncompetitive c := by
  rcases lt_or_eq_of_le (S.maxVotes_le_card c) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

theorem not_isCompetitive_iff_isNoncompetitive (S : BallotStyle Cand Contest) (c : Contest) :
    ¬ S.IsCompetitive c ↔ S.IsNoncompetitive c := by
  simp only [isCompetitive_iff, isNoncompetitive_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h (S.maxVotes_le_card c), fun h ↦ h.le⟩

/-- Number of targets in contest `c` selected by a filled-out ballot `β` (`|𝒩_c ∩ β|`). -/
noncomputable def contestCount (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) : ℕ := by
  classical
  exact (S.candidates c ∩ β).card

theorem contestCount_eq_card_inter (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) [DecidableEq Cand] :
    S.contestCount c β = (S.candidates c ∩ β).card := by
  classical
  rw [contestCount]
  congr 1
  ext i
  simp

theorem contestCount_eq_card_filter (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) [DecidablePred (· ∈ β)] :
    S.contestCount c β = ((S.candidates c).filter (· ∈ β)).card := by
  classical
  rw [contestCount]
  congr 1
  ext i
  simp

theorem contestCount_le_card_candidates (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) :
    S.contestCount c β ≤ (S.candidates c).card := by
  classical
  rw [contestCount]
  exact Finset.card_le_card Finset.inter_subset_left

@[simp]
theorem contestCount_empty (S : BallotStyle Cand Contest) (c : Contest) :
    S.contestCount c ∅ = 0 := by
  classical
  simp [contestCount]

/-- The set `ℬ` of filled-out ballots that do not overvote any contest. -/
def validBallots (S : BallotStyle Cand Contest) : Set (Finset Cand) :=
  {β | ∀ c : Contest, S.contestCount c β ≤ S.maxVotes c}

theorem validBallots_def (S : BallotStyle Cand Contest) :
    S.validBallots = {β | ∀ c : Contest, S.contestCount c β ≤ S.maxVotes c} := by
  rfl

theorem mem_validBallots_iff (S : BallotStyle Cand Contest) {β : Finset Cand} :
    β ∈ S.validBallots ↔ ∀ c : Contest, S.contestCount c β ≤ S.maxVotes c := by
  rfl

/-- The empty ballot never overvotes any contest. -/
theorem empty_mem_validBallots (S : BallotStyle Cand Contest) : ∅ ∈ S.validBallots := by
  simp [mem_validBallots_iff]

/-- Any singleton ballot `{i}` belongs to `ℬ` because `1 ≤ v_c` for every contest `c`. -/
theorem singleton_mem_validBallots (S : BallotStyle Cand Contest) (i : Cand) :
    ({i} : Finset Cand) ∈ S.validBallots := by
  classical
  rw [mem_validBallots_iff]
  intro c
  rw [contestCount]
  calc
    (S.candidates c ∩ {i}).card ≤ ({i} : Finset Cand).card :=
      Finset.card_le_card Finset.inter_subset_right
    _ = 1 := Finset.card_singleton i
    _ ≤ S.maxVotes c := S.one_le_maxVotes c

/-- Any subset of an overvote-free ballot is also overvote-free. -/
theorem subset_mem_validBallots (S : BallotStyle Cand Contest) {β₁ β₂ : Finset Cand}
    (hsub : β₁ ⊆ β₂) (hβ₂ : β₂ ∈ S.validBallots) : β₁ ∈ S.validBallots := by
  classical
  rw [mem_validBallots_iff] at hβ₂ ⊢
  intro c
  have hc := hβ₂ c
  rw [contestCount] at hc ⊢
  exact (Finset.card_le_card (Finset.inter_subset_inter_left hsub)).trans hc

/-- Output `T*_i(β_1, …, β_B)` of a properly operating voting machine for candidate `i`. -/
noncomputable def honestTally (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) : ℕ := by
  classical
  exact ∑ b : Fin B,
    if i ∈ β b ∧ S.contestCount (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i) then 1 else 0

/-- Characterization of `T*_i` directly in terms of the contest `c` containing candidate `i`. -/
theorem honestTally_of_mem_candidates (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) {c : Contest} {i : Cand} (hi : i ∈ S.candidates c)
    [∀ b, Decidable (i ∈ β b)] :
    S.honestTally β i =
      ∑ b : Fin B, if i ∈ β b ∧ S.contestCount c (β b) ≤ S.maxVotes c then 1 else 0 := by
  classical
  rw [honestTally, S.contestOf_eq_iff.mpr hi]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : i ∈ β b ∧ S.contestCount c (β b) ≤ S.maxVotes c <;> simp [h]

theorem honestTally_eq_sum_ite (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) [∀ b, Decidable (i ∈ β b)] :
    S.honestTally β i =
      ∑ b : Fin B,
        if i ∈ β b ∧ S.contestCount (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i)
        then 1 else 0 :=
  S.honestTally_of_mem_candidates β (S.mem_candidates_contestOf i)

/-- For an overvote-free deck `β_1, …, β_B ∈ ℬ`, the honest tally `T*_i(β_1, …, β_B)` equals
the raw number of ballots selecting target `i`. -/
theorem honestTally_eq_voteCount (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots) (i : Cand) :
    S.honestTally β i = voteCount β i := by
  classical
  rw [S.honestTally_eq_sum_ite β i, voteCount_eq_sum_ite]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hle : S.contestCount (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i) :=
    (S.mem_validBallots_iff.mp (hβ b)) (S.contestOf i)
  by_cases hm : i ∈ β b <;> simp [hm, hle]

/-- A voting machine `T̂` is operating incorrectly if its output differs from `T*` on some deck
and candidate. -/
def IsOperatingIncorrectly (S : BallotStyle Cand Contest)
    (T_hat : VotingMachine Cand) : Prop :=
  ∃ (B : ℕ) (β : Fin B → Finset Cand) (i : Cand), T_hat B β i ≠ S.honestTally β i

theorem isOperatingIncorrectly_iff (S : BallotStyle Cand Contest)
    (T_hat : VotingMachine Cand) :
    S.IsOperatingIncorrectly T_hat ↔
      ∃ (B : ℕ) (β : Fin B → Finset Cand) (i : Cand), T_hat B β i ≠ S.honestTally β i := by
  rfl

/-- Number of candidates `j ∈ 𝒩_c` whose mapped target `σ(j)` is marked on ballot `β`
(`|{σ(j) ∈ β : j ∈ 𝒩_c}|`). -/
noncomputable def swapContestCount (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (c : Contest) (β : Finset Cand) : ℕ := by
  classical
  exact ((S.candidates c).filter fun j ↦ σ j ∈ β).card

theorem swapContestCount_eq_card_filter (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (c : Contest) (β : Finset Cand) [DecidablePred fun j : Cand ↦ σ j ∈ β] :
    S.swapContestCount σ c β = ((S.candidates c).filter fun j ↦ σ j ∈ β).card := by
  classical
  rw [swapContestCount]
  congr 1
  ext j
  simp

@[simp]
theorem swapContestCount_one (S : BallotStyle Cand Contest) (c : Contest) (β : Finset Cand) :
    S.swapContestCount 1 c β = S.contestCount c β := by
  classical
  rw [swapContestCount, contestCount_eq_card_filter]
  rfl

theorem swapContestCount_le_card_candidates (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : Contest) (β : Finset Cand) :
    S.swapContestCount σ c β ≤ (S.candidates c).card := by
  classical
  rw [swapContestCount]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Output `T^σ_i(β_1, …, β_B)` of a voting machine configured with bijection `σ`. -/
noncomputable def swapTally (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) : ℕ := by
  classical
  exact ∑ b : Fin B,
    if σ i ∈ β b ∧ S.swapContestCount σ (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i)
    then 1 else 0

theorem swapTally_of_mem_candidates (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) {c : Contest} {i : Cand} (hi : i ∈ S.candidates c)
    [∀ b, Decidable (σ i ∈ β b)] :
    S.swapTally σ β i =
      ∑ b : Fin B, if σ i ∈ β b ∧ S.swapContestCount σ c (β b) ≤ S.maxVotes c then 1 else 0 := by
  classical
  rw [swapTally, S.contestOf_eq_iff.mpr hi]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : σ i ∈ β b ∧ S.swapContestCount σ c (β b) ≤ S.maxVotes c <;> simp [h]

theorem swapTally_eq_sum_ite (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) [∀ b, Decidable (σ i ∈ β b)] :
    S.swapTally σ β i =
      ∑ b : Fin B,
        if σ i ∈ β b ∧ S.swapContestCount σ (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i)
        then 1 else 0 :=
  S.swapTally_of_mem_candidates σ β (S.mem_candidates_contestOf i)

/-- Under the identity bijection `1`, `T^1` coincides with the honest machine `T*`. -/
@[simp]
theorem swapTally_one (S : BallotStyle Cand Contest) {B : ℕ} (β : Fin B → Finset Cand) :
    S.swapTally 1 β = S.honestTally β := by
  classical
  ext i
  rw [swapTally, honestTally]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [swapContestCount_one]
  rfl

/-- The swap uncertainty set `𝒰 = {T^σ : σ ∈ Σ}` of all misconfigured candidate-swap machines. -/
def swapUncertaintySet (S : BallotStyle Cand Contest) : Set (VotingMachine Cand) :=
  {T_hat | ∃ σ ∈ swapSet Cand, ∀ (B : ℕ) (β : Fin B → Finset Cand), T_hat B β = S.swapTally σ β}

theorem swapUncertaintySet_def (S : BallotStyle Cand Contest) :
    S.swapUncertaintySet =
      {T_hat | ∃ σ ∈ swapSet Cand,
        ∀ (B : ℕ) (β : Fin B → Finset Cand), T_hat B β = S.swapTally σ β} := by
  rfl

theorem mem_swapUncertaintySet_iff (S : BallotStyle Cand Contest) {T_hat : VotingMachine Cand} :
    T_hat ∈ S.swapUncertaintySet ↔
      ∃ σ ∈ swapSet Cand, ∀ (B : ℕ) (β : Fin B → Finset Cand), T_hat B β = S.swapTally σ β := by
  rfl

/-- Concrete non-degenerate ballot-style witness on three candidates and two contests (one
competitive and one noncompetitive), with a valid singleton ballot deck and a transposition
producing a detectable misconfigured voting machine in `swapUncertaintySet`. -/
theorem exists_nondegenerate :
    ∃ (S : BallotStyle (Fin 3) (Fin 2)) (β : Fin 1 → Finset (Fin 3))
      (σ : Equiv.Perm (Fin 3)),
      S.IsCompetitive 0 ∧ S.IsNoncompetitive 1 ∧
        (∀ b : Fin 1, β b ∈ S.validBallots) ∧
        σ ∈ swapSet (Fin 3) ∧
        S.swapTally σ β ≠ S.honestTally β ∧
        S.IsOperatingIncorrectly (fun _ β' ↦ S.swapTally σ β') ∧
        (fun _ β' ↦ S.swapTally σ β') ∈ S.swapUncertaintySet := by
  let S : BallotStyle (Fin 3) (Fin 2) :=
    { candidates := fun c ↦ if c = 0 then {0, 1} else {2}
      maxVotes := fun _ ↦ 1
      contest_nonempty := ⟨0⟩
      exists_contest := fun i ↦ by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
      pairwiseDisjoint := fun c₁ c₂ hne ↦ by
        fin_cases c₁ <;> fin_cases c₂
        · exact (hne rfl).elim
        · decide
        · decide
        · exact (hne rfl).elim
      one_le_maxVotes := fun _ ↦ le_rfl
      maxVotes_le_card := fun c ↦ by
        fin_cases c <;> decide }
  let β : Fin 1 → Finset (Fin 3) := fun _ ↦ {0}
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hval : ∀ b : Fin 1, β b ∈ S.validBallots := fun _ ↦ S.singleton_mem_validBallots 0
  have hσ : σ ∈ swapSet (Fin 3) := by
    rw [mem_swapSet_iff_exists_ne]
    exact ⟨0, by decide⟩
  have hhonest : S.honestTally β 0 = 1 := by
    rw [S.honestTally_eq_voteCount hval 0, voteCount_eq_card_filter]
    decide
  have hswap : S.swapTally σ β 0 = 0 := by
    have h0 : (0 : Fin 3) ∈ S.candidates 0 := by decide
    rw [S.swapTally_of_mem_candidates σ β h0]
    have hnotmem : ∀ b : Fin 1, σ 0 ∉ β b := fun _ ↦ by decide
    simp [hnotmem]
  have hne0 : S.swapTally σ β 0 ≠ S.honestTally β 0 := by
    rw [hswap, hhonest]
    decide
  refine ⟨S, β, σ, ?_, ?_, hval, hσ, ?_, ?_, ?_⟩
  · rw [isCompetitive_iff]
    decide
  · rw [isNoncompetitive_iff]
    decide
  · intro heq
    exact hne0 (congrFun heq 0)
  · rw [isOperatingIncorrectly_iff]
    exact ⟨1, β, 0, hne0⟩
  · rw [mem_swapUncertaintySet_iff]
    exact ⟨σ, hσ, fun _ _ ↦ rfl⟩

end BallotStyle

end BallotStyleAPI

end Optimization
