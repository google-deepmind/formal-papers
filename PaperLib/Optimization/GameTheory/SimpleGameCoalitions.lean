module

public import PaperLib.Optimization.GameTheory.SimpleGame
public import Mathlib.Order.Antichain
public import Mathlib.Order.Minimal

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Minimal Winning Coalitions, Dual Simple Games, Isbell Desirability, and Coalition Power Indices

This module develops the combinatorial theory of minimal winning coalitions, blocking coalitions,
dual simple games, Isbell's desirability preorder, and minimal-winning-coalition power indices
(the Public Good Index and the Deegan–Packel Index) for monotone simple cooperative games over
universe-polymorphic finite player types `ι` under standard Lean axioms.

## Main declarations

- `Finset.minCoalitions`, `Finset.mem_minCoalitions_iff_minimal`,
  `Finset.isAntichain_minCoalitions`, `Finset.exists_mem_minCoalitions_subset`,
  `Finset.minCoalitions_nonempty`, `Finset.minCoalitions_eq_self_of_isAntichain`.
- `GameTheory.Coalition.SimpleGame.ext_winning`,
  `GameTheory.Coalition.SimpleGame.winningCoalitions`,
  `GameTheory.Coalition.SimpleGame.minWinningCoalitions`,
  `GameTheory.Coalition.SimpleGame.ext_minWinningCoalitions`,
  `GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions`,
  `GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions`,
  `GameTheory.Coalition.SimpleGame.minWinningCoalitionsOf`,
  `GameTheory.Coalition.SimpleGame.sum_card_minWinningCoalitionsOf_eq_sum_card`,
  `GameTheory.Coalition.SimpleGame.sum_card_minWinningCoalitionsOf_pos`.
- `GameTheory.Coalition.SimpleGame.IsBlocking`,
  `GameTheory.Coalition.SimpleGame.blockingCoalitions`,
  `GameTheory.Coalition.SimpleGame.minBlockingCoalitions`,
  `GameTheory.Coalition.SimpleGame.dual`, `GameTheory.Coalition.SimpleGame.toGame_dual`,
  `GameTheory.Coalition.SimpleGame.dual_dual`,
  `GameTheory.Coalition.SimpleGame.winningCoalitions_dual`,
  `GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual`,
  `GameTheory.Coalition.SimpleGame.minBlockingCoalitions_dual`.
- `GameTheory.Coalition.SimpleGame.Desirable`,
  `GameTheory.Coalition.SimpleGame.StrictlyDesirable`,
  `GameTheory.Coalition.SimpleGame.EquallyDesirable`,
  `GameTheory.Coalition.SimpleGame.desirable_dual_iff`,
  `GameTheory.Coalition.SimpleGame.desirable_ofWeightedMajority`,
  `GameTheory.Coalition.SimpleGame.total_desirable_ofWeightedMajority`.
- `GameTheory.Coalition.SimpleGame.publicGoodIndex`,
  `GameTheory.Coalition.SimpleGame.sum_publicGoodIndex`,
  `GameTheory.Coalition.SimpleGame.publicGoodIndex_le_publicGoodIndex_iff`,
  `GameTheory.Coalition.SimpleGame.deeganPackelIndex`,
  `GameTheory.Coalition.SimpleGame.sum_deeganPackelIndex`.

## References

* Michele Aleandri, Vito Fragnelli, Stefano Moretti, *Lexicographic Ranking based on Minimal
  Winning Coalitions*, arXiv:2207.07302 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Inclusion-minimal coalitions -/

namespace Finset

/-- The subfamily of inclusion-minimal coalitions in a finite family `ℱ : Finset (Finset ι)`. -/
def minCoalitions {ι : Type*} [DecidableEq ι] (ℱ : Finset (Finset ι)) : Finset (Finset ι) :=
  ℱ.filter fun F ↦ ¬ ∃ G ∈ ℱ, G ⊂ F

theorem minCoalitions_def {ι : Type*} [DecidableEq ι] (ℱ : Finset (Finset ι)) :
    minCoalitions ℱ = ℱ.filter fun F ↦ ¬ ∃ G ∈ ℱ, G ⊂ F := by
  rfl

theorem mem_minCoalitions {ι : Type*} [DecidableEq ι] {ℱ : Finset (Finset ι)} {F : Finset ι} :
    F ∈ minCoalitions ℱ ↔ F ∈ ℱ ∧ ∀ G ∈ ℱ, ¬ G ⊂ F := by
  simp [minCoalitions]

/-- Membership in `Finset.minCoalitions ℱ` coincides with order-theoretic minimality
`Minimal (· ∈ ℱ) F` with respect to coalition inclusion. -/
theorem mem_minCoalitions_iff_minimal {ι : Type*} [DecidableEq ι]
    {ℱ : Finset (Finset ι)} {F : Finset ι} :
    F ∈ minCoalitions ℱ ↔ Minimal (· ∈ ℱ) F := by
  rw [mem_minCoalitions, minimal_iff_forall_lt]
  exact and_congr_right fun _ ↦
    ⟨fun h y hyF hy ↦ h y hy hyF, fun h G hG hGF ↦ h hGF hG⟩

/-- Every inclusion-minimal coalition of `ℱ` belongs to `ℱ`. -/
theorem minCoalitions_subset {ι : Type*} [DecidableEq ι] (ℱ : Finset (Finset ι)) :
    minCoalitions ℱ ⊆ ℱ :=
  filter_subset _ _

/-- The family `Finset.minCoalitions ℱ` forms an antichain under coalition inclusion. -/
theorem isAntichain_minCoalitions {ι : Type*} [DecidableEq ι] (ℱ : Finset (Finset ι)) :
    IsAntichain (· ⊆ ·) (minCoalitions ℱ : Set (Finset ι)) := by
  intro F hF G hG hne hFG
  rw [mem_coe, mem_minCoalitions] at hF hG
  exact hG.2 F hF.1 (hFG.ssubset_of_ne hne)

/-- Every coalition `F ∈ ℱ` contains an inclusion-minimal coalition `G ∈ minCoalitions ℱ`. -/
theorem exists_mem_minCoalitions_subset {ι : Type*} [DecidableEq ι]
    {ℱ : Finset (Finset ι)} {F : Finset ι} (hF : F ∈ ℱ) :
    ∃ G ∈ minCoalitions ℱ, G ⊆ F := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases hmin : ∀ G ∈ ℱ, ¬ G ⊂ F
    · exact ⟨F, mem_minCoalitions.mpr ⟨hF, hmin⟩, Subset.rfl⟩
    · push Not at hmin
      obtain ⟨H, hH, hHF⟩ := hmin
      obtain ⟨G, hG, hGH⟩ := ih H hHF hH
      exact ⟨G, hG, hGH.trans hHF.subset⟩

/-- If `ℱ` is nonempty, then `Finset.minCoalitions ℱ` is nonempty. -/
theorem minCoalitions_nonempty {ι : Type*} [DecidableEq ι]
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    (minCoalitions ℱ).Nonempty := by
  obtain ⟨F, hF⟩ := hℱ
  obtain ⟨G, hG, _⟩ := exists_mem_minCoalitions_subset hF
  exact ⟨G, hG⟩

/-- For any antichain `ℱ` of finite coalitions, `Finset.minCoalitions ℱ = ℱ`. -/
theorem minCoalitions_eq_self_of_isAntichain {ι : Type*} [DecidableEq ι]
    {ℱ : Finset (Finset ι)} (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset ι))) :
    minCoalitions ℱ = ℱ := by
  ext F
  rw [mem_minCoalitions]
  exact ⟨And.left, fun hF ↦ ⟨hF, fun G hG hGF ↦ hℱ hG hF hGF.ne hGF.subset⟩⟩

end Finset

namespace GameTheory.Coalition

/-! ### 2. Minimal winning coalitions and reconstruction -/

section MinWinningCoalitions

/-- Two simple games with the same winning coalitions are equal. -/
theorem SimpleGame.ext_winning {ι : Type*} [Fintype ι] {G₁ G₂ : SimpleGame ι}
    (h : ∀ S, S ∈ G₁.winning ↔ S ∈ G₂.winning) : G₁ = G₂ := by
  ext S
  exact h S

/-- The finite set of all winning coalitions of a simple game `G`. -/
noncomputable def SimpleGame.winningCoalitions {ι : Type*} [Fintype ι]
    (G : SimpleGame ι) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun S ↦ S ∈ G.winning

theorem SimpleGame.winningCoalitions_def {ι : Type*} [Fintype ι] (G : SimpleGame ι) :
    G.winningCoalitions =
      @Finset.filter (Finset ι) (fun S ↦ S ∈ G.winning) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem SimpleGame.mem_winningCoalitions {ι : Type*} [Fintype ι]
    {G : SimpleGame ι} {S : Finset ι} :
    S ∈ G.winningCoalitions ↔ S ∈ G.winning := by
  classical
  simp [winningCoalitions]

/-- The family `G.winningCoalitions` is nonempty, as it contains `Finset.univ`. -/
theorem SimpleGame.winningCoalitions_nonempty {ι : Type*} [Fintype ι] (G : SimpleGame ι) :
    G.winningCoalitions.Nonempty :=
  ⟨Finset.univ, G.mem_winningCoalitions.mpr G.univ_mem⟩

/-- The finite family of inclusion-minimal winning coalitions of a simple game `G`. -/
noncomputable def SimpleGame.minWinningCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) : Finset (Finset ι) :=
  Finset.minCoalitions G.winningCoalitions

theorem SimpleGame.minWinningCoalitions_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    G.minWinningCoalitions = Finset.minCoalitions G.winningCoalitions := by
  rfl

theorem SimpleGame.mem_minWinningCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {S : Finset ι} :
    S ∈ G.minWinningCoalitions ↔ S ∈ G.winning ∧ ∀ T, T ⊂ S → T ∉ G.winning := by
  rw [minWinningCoalitions_def, Finset.mem_minCoalitions, mem_winningCoalitions]
  exact and_congr_right fun _ ↦
    ⟨fun h T hTS hT ↦ h T (G.mem_winningCoalitions.mpr hT) hTS,
      fun h T hT hTS ↦ h T hTS (G.mem_winningCoalitions.mp hT)⟩

/-- Membership in `G.minWinningCoalitions` coincides with `Minimal (· ∈ G.winning) S`. -/
theorem SimpleGame.mem_minWinningCoalitions_iff_minimal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : SimpleGame ι} {S : Finset ι} :
    S ∈ G.minWinningCoalitions ↔ Minimal (· ∈ G.winning) S := by
  rw [minWinningCoalitions_def, Finset.mem_minCoalitions_iff_minimal]
  simp only [mem_winningCoalitions]

/-- Every minimal winning coalition is winning. -/
theorem SimpleGame.winning_of_mem_minWinningCoalitions
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : SimpleGame ι} {S : Finset ι}
    (hS : S ∈ G.minWinningCoalitions) : S ∈ G.winning :=
  (G.mem_minWinningCoalitions.mp hS).1

/-- Every minimal winning coalition is nonempty. -/
theorem SimpleGame.nonempty_of_mem_minWinningCoalitions
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : SimpleGame ι} {S : Finset ι}
    (hS : S ∈ G.minWinningCoalitions) : S.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  rintro rfl
  exact G.empty_notMem (G.winning_of_mem_minWinningCoalitions hS)

/-- Every minimal winning coalition has strictly positive cardinality. -/
theorem SimpleGame.card_pos_of_mem_minWinningCoalitions
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : SimpleGame ι} {S : Finset ι}
    (hS : S ∈ G.minWinningCoalitions) : 0 < S.card :=
  (G.nonempty_of_mem_minWinningCoalitions hS).card_pos

/-- Every simple game possesses at least one minimal winning coalition. -/
theorem SimpleGame.minWinningCoalitions_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) : G.minWinningCoalitions.Nonempty :=
  Finset.minCoalitions_nonempty G.winningCoalitions_nonempty

/-- The number of minimal winning coalitions in any simple game is strictly positive. -/
theorem SimpleGame.card_minWinningCoalitions_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) : 0 < G.minWinningCoalitions.card :=
  G.minWinningCoalitions_nonempty.card_pos

/-- The minimal winning coalitions of `G` form an antichain under inclusion. -/
theorem SimpleGame.isAntichain_minWinningCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    IsAntichain (· ⊆ ·) (G.minWinningCoalitions : Set (Finset ι)) :=
  Finset.isAntichain_minCoalitions G.winningCoalitions

/-- A coalition is winning iff it contains a minimal winning coalition. -/
theorem SimpleGame.mem_winning_iff_exists_mem_minWinningCoalitions
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : SimpleGame ι} {S : Finset ι} :
    S ∈ G.winning ↔ ∃ W ∈ G.minWinningCoalitions, W ⊆ S := by
  constructor
  · intro hS
    exact Finset.exists_mem_minCoalitions_subset (G.mem_winningCoalitions.mpr hS)
  · rintro ⟨W, hW, hWS⟩
    exact G.mono hWS (G.winning_of_mem_minWinningCoalitions hW)

/-- A simple game is uniquely determined by its family of minimal winning coalitions. -/
theorem SimpleGame.ext_minWinningCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G₁ G₂ : SimpleGame ι} (h : G₁.minWinningCoalitions = G₂.minWinningCoalitions) :
    G₁ = G₂ := by
  apply SimpleGame.ext_winning
  intro S
  rw [G₁.mem_winning_iff_exists_mem_minWinningCoalitions,
    G₂.mem_winning_iff_exists_mem_minWinningCoalitions, h]

/-- Reconstructs a simple game from a nonempty family `ℳ` of nonempty coalitions by declaring
supersets of members of `ℳ` to be winning. -/
def SimpleGame.ofMinWinningCoalitions {ι : Type*} [Fintype ι]
    (ℳ : Finset (Finset ι)) (h_nonempty : ℳ.Nonempty) (h_no_empty : ∅ ∉ ℳ) :
    SimpleGame ι where
  winning := {S : Finset ι | ∃ W ∈ ℳ, W ⊆ S}
  empty_notMem := by
    rintro ⟨W, hW, hW0⟩
    exact h_no_empty (Finset.subset_empty.mp hW0 ▸ hW)
  univ_mem := by
    obtain ⟨W, hW⟩ := h_nonempty
    exact ⟨W, hW, Finset.subset_univ W⟩
  mono := by
    rintro S T hST ⟨W, hW, hWS⟩
    exact ⟨W, hW, hWS.trans hST⟩

theorem SimpleGame.ofMinWinningCoalitions_def {ι : Type*} [Fintype ι]
    (ℳ : Finset (Finset ι)) (h_nonempty : ℳ.Nonempty) (h_no_empty : ∅ ∉ ℳ) :
    (SimpleGame.ofMinWinningCoalitions ℳ h_nonempty h_no_empty).winning =
      {S : Finset ι | ∃ W ∈ ℳ, W ⊆ S} := by
  rfl

theorem SimpleGame.mem_ofMinWinningCoalitions_iff {ι : Type*} [Fintype ι]
    (ℳ : Finset (Finset ι)) (h_nonempty : ℳ.Nonempty) (h_no_empty : ∅ ∉ ℳ)
    {S : Finset ι} :
    S ∈ (ofMinWinningCoalitions ℳ h_nonempty h_no_empty).winning ↔ ∃ W ∈ ℳ, W ⊆ S := by
  rfl

/-- If `ℳ` is a nonempty antichain not containing `∅`, then the minimal winning coalitions of
`SimpleGame.ofMinWinningCoalitions ℳ h_nonempty h_no_empty` recover `ℳ` exactly. -/
@[simp]
theorem SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ℳ : Finset (Finset ι)}
    (h_nonempty : ℳ.Nonempty) (h_no_empty : ∅ ∉ ℳ)
    (h_anti : IsAntichain (· ⊆ ·) (ℳ : Set (Finset ι))) :
    (ofMinWinningCoalitions ℳ h_nonempty h_no_empty).minWinningCoalitions = ℳ := by
  ext S
  rw [mem_minWinningCoalitions, mem_ofMinWinningCoalitions_iff]
  constructor
  · rintro ⟨⟨W, hW, hWS⟩, hmin⟩
    by_cases hEq : W = S
    · exact hEq ▸ hW
    · exact absurd ⟨W, hW, Finset.Subset.rfl⟩ (hmin W (hWS.ssubset_of_ne hEq))
  · intro hS
    refine ⟨⟨S, hS, Finset.Subset.rfl⟩, ?_⟩
    rintro T hTS ⟨W, hW, hWT⟩
    have hWS : W ⊂ S := hWT.trans_ssubset hTS
    exact h_anti hW hS hWS.ne hWS.subset

/-- The subfamily of minimal winning coalitions of `G` containing player `i`. -/
noncomputable def SimpleGame.minWinningCoalitionsOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) : Finset (Finset ι) :=
  G.minWinningCoalitions.filter fun W ↦ i ∈ W

theorem SimpleGame.minWinningCoalitionsOf_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    G.minWinningCoalitionsOf i = G.minWinningCoalitions.filter fun W ↦ i ∈ W := by
  rfl

@[simp, grind =]
theorem SimpleGame.mem_minWinningCoalitionsOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {i : ι} {W : Finset ι} :
    W ∈ G.minWinningCoalitionsOf i ↔ W ∈ G.minWinningCoalitions ∧ i ∈ W := by
  simp [minWinningCoalitionsOf]

/-- Double-counting identity: summing `|(G.minWinningCoalitionsOf i)|` over all players `i` equals
the sum of cardinalities of all minimal winning coalitions of `G`. -/
theorem SimpleGame.sum_card_minWinningCoalitionsOf_eq_sum_card
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    ∑ i : ι, (G.minWinningCoalitionsOf i).card =
      ∑ W ∈ G.minWinningCoalitions, W.card := by
  simp_rw [minWinningCoalitionsOf_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext i
  simp

/-- The total membership count `∑ i : ι, (G.minWinningCoalitionsOf i).card` is strictly positive
for every simple game `G`. -/
theorem SimpleGame.sum_card_minWinningCoalitionsOf_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    0 < ∑ i : ι, (G.minWinningCoalitionsOf i).card := by
  rw [G.sum_card_minWinningCoalitionsOf_eq_sum_card]
  obtain ⟨W, hW⟩ := G.minWinningCoalitions_nonempty
  exact lt_of_lt_of_le (G.card_pos_of_mem_minWinningCoalitions hW)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hW)

end MinWinningCoalitions

/-! ### 3. Blocking coalitions and dual simple game -/

section BlockingAndDual

/-- Coalition `B` is blocking in simple game `G` if its complement `Finset.univ \ B` is losing. -/
def SimpleGame.IsBlocking {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (B : Finset ι) : Prop :=
  Finset.univ \ B ∉ G.winning

theorem SimpleGame.isBlocking_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (B : Finset ι) :
    G.IsBlocking B = (Finset.univ \ B ∉ G.winning) := by
  rfl

theorem SimpleGame.isBlocking_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {B : Finset ι} :
    G.IsBlocking B ↔ Finset.univ \ B ∉ G.winning := by
  rfl

/-- The finite family of all blocking coalitions of a simple game `G`. -/
noncomputable def SimpleGame.blockingCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun B ↦ G.IsBlocking B

theorem SimpleGame.blockingCoalitions_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    G.blockingCoalitions =
      @Finset.filter (Finset ι) (fun B ↦ G.IsBlocking B) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem SimpleGame.mem_blockingCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {B : Finset ι} :
    B ∈ G.blockingCoalitions ↔ G.IsBlocking B := by
  classical
  simp [blockingCoalitions]

/-- The finite family of inclusion-minimal blocking coalitions of a simple game `G`. -/
noncomputable def SimpleGame.minBlockingCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) : Finset (Finset ι) :=
  Finset.minCoalitions G.blockingCoalitions

theorem SimpleGame.minBlockingCoalitions_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    G.minBlockingCoalitions = Finset.minCoalitions G.blockingCoalitions := by
  rfl

theorem SimpleGame.mem_minBlockingCoalitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {B : Finset ι} :
    B ∈ G.minBlockingCoalitions ↔ G.IsBlocking B ∧ ∀ C, C ⊂ B → ¬ G.IsBlocking C := by
  rw [minBlockingCoalitions_def, Finset.mem_minCoalitions, mem_blockingCoalitions]
  exact and_congr_right fun _ ↦
    ⟨fun h C hCB hC ↦ h C (G.mem_blockingCoalitions.mpr hC) hCB,
      fun h C hC hCB ↦ h C hCB (G.mem_blockingCoalitions.mp hC)⟩

/-- The dual simple game `G.dual`, whose winning coalitions are the blocking coalitions of `G`. -/
def SimpleGame.dual {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    SimpleGame ι where
  winning := {B : Finset ι | Finset.univ \ B ∉ G.winning}
  empty_notMem := by
    simp only [Set.mem_ofPred_eq, Finset.sdiff_empty, not_not]
    exact G.univ_mem
  univ_mem := by
    simp only [Set.mem_ofPred_eq, Finset.sdiff_self]
    exact G.empty_notMem
  mono := by
    intro S T hST hS hT
    exact hS (G.mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl hST) hT)

theorem SimpleGame.dual_def {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.dual.winning = {B : Finset ι | Finset.univ \ B ∉ G.winning} := by
  rfl

@[simp, grind =]
theorem SimpleGame.mem_dual_winning {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (B : Finset ι) :
    B ∈ G.dual.winning ↔ Finset.univ \ B ∉ G.winning := by
  rfl

/-- Characteristic value identity for the dual simple game:
`G.dual.toGame B = G.toGame Finset.univ - G.toGame (Finset.univ \ B)`. -/
theorem SimpleGame.toGame_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (B : Finset ι) :
    G.dual.toGame B = G.toGame Finset.univ - G.toGame (Finset.univ \ B) := by
  rw [G.toGame_univ]
  by_cases h : Finset.univ \ B ∈ G.winning
  · have hB : B ∉ G.dual.winning := by simp [h]
    rw [G.dual.toGame_of_notMem hB, G.toGame_of_mem h, sub_self]
  · have hB : B ∈ G.dual.winning := by simp [h]
    rw [G.dual.toGame_of_mem hB, G.toGame_of_notMem h, sub_zero]

/-- Dualizing a simple game twice recovers the original game: `G.dual.dual = G`. -/
@[simp]
theorem SimpleGame.dual_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.dual.dual = G := by
  ext B
  simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)]

/-- The winning coalitions of `G.dual` coincide with the blocking coalitions of `G`. -/
@[simp]
theorem SimpleGame.winningCoalitions_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    G.dual.winningCoalitions = G.blockingCoalitions := by
  ext B
  simp [isBlocking_iff]

/-- The minimal winning coalitions of `G.dual` coincide with the minimal blocking coalitions
of `G`. -/
@[simp]
theorem SimpleGame.minWinningCoalitions_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    G.dual.minWinningCoalitions = G.minBlockingCoalitions := by
  rw [minWinningCoalitions_def, winningCoalitions_dual, minBlockingCoalitions_def]

/-- The minimal blocking coalitions of `G.dual` coincide with the minimal winning coalitions
of `G`. -/
@[simp]
theorem SimpleGame.minBlockingCoalitions_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    G.dual.minBlockingCoalitions = G.minWinningCoalitions := by
  rw [← G.dual.minWinningCoalitions_dual, G.dual_dual]

end BlockingAndDual

/-! ### 4. Isbell desirability relation -/

section Desirability

/-- Isbell's desirability preorder on players: player `i` is at least as desirable as player `j`
in `G` if whenever `S ∪ {j}` is winning (with `i, j ∉ S`), `S ∪ {i}` is also winning. -/
def SimpleGame.Desirable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) : Prop :=
  ∀ S : Finset ι, i ∉ S → j ∉ S → S ∪ {j} ∈ G.winning → S ∪ {i} ∈ G.winning

theorem SimpleGame.desirable_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.Desirable i j =
      (∀ S : Finset ι, i ∉ S → j ∉ S → S ∪ {j} ∈ G.winning → S ∪ {i} ∈ G.winning) := by
  rfl

theorem SimpleGame.desirable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.Desirable i j ↔
      ∀ S : Finset ι, i ∉ S → j ∉ S → S ∪ {j} ∈ G.winning → S ∪ {i} ∈ G.winning := by
  rfl

/-- Reflexivity of Isbell's desirability relation. -/
theorem SimpleGame.desirable_refl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) : G.Desirable i i :=
  fun _ _ _ h ↦ h

/-- Transitivity of Isbell's desirability relation. -/
theorem SimpleGame.desirable_trans {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) {i j k : ι} (hij : G.Desirable i j) (hjk : G.Desirable j k) :
    G.Desirable i k := by
  intro S hi hk hSk
  by_cases hik : i = k
  · exact hik ▸ hSk
  · by_cases hij_eq : i = j
    · exact hij_eq ▸ hjk S (hij_eq ▸ hi) hk hSk
    · by_cases hjk_eq : j = k
      · exact hij S hi (hjk_eq ▸ hk) (hjk_eq ▸ hSk)
      · by_cases hj : j ∈ S
        · let S' : Finset ι := S.erase j
          have hi' : i ∉ S' := fun h ↦ hi (Finset.erase_subset j S h)
          have hj' : j ∉ S' := Finset.notMem_erase j S
          have hk' : k ∉ S' := fun h ↦ hk (Finset.erase_subset j S h)
          have hS'j : S' ∪ {j} = S := by
            ext x
            by_cases hxj : x = j <;> simp [S', hxj, hj]
          have h1 : (S' ∪ {k}) ∪ {j} ∈ G.winning := by
            have heq : (S' ∪ {k}) ∪ {j} = S ∪ {k} := by
              rw [Finset.union_right_comm, hS'j]
            exact heq ▸ hSk
          have h2 : (S' ∪ {k}) ∪ {i} ∈ G.winning := by
            refine hij (S' ∪ {k}) ?_ ?_ h1
            · simp [hi', hik]
            · simp [hj', hjk_eq]
          have h3 : (S' ∪ {i}) ∪ {k} ∈ G.winning := by
            rwa [Finset.union_right_comm]
          have h4 : (S' ∪ {i}) ∪ {j} ∈ G.winning := by
            refine hjk (S' ∪ {i}) ?_ ?_ h3
            · simp [hj', Ne.symm hij_eq]
            · simp [hk', Ne.symm hik]
          rwa [Finset.union_right_comm, hS'j] at h4
        · exact hij S hi hj (hjk S hj hk hSk)

/-- Coalition-substitution characterization of desirability: `G.Desirable i j` holds iff
replacing `j ∈ S` by `i ∉ S` in any winning coalition `S` preserves winningness. -/
theorem SimpleGame.desirable_iff_sdiff_union {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.Desirable i j ↔
      ∀ S : Finset ι, j ∈ S → i ∉ S → S ∈ G.winning → (S \ {j}) ∪ {i} ∈ G.winning := by
  constructor
  · intro hij S hj hi hS
    have hi' : i ∉ S \ {j} := fun h ↦ hi (Finset.sdiff_subset h)
    have hj' : j ∉ S \ {j} := Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self j)
    have hSj : (S \ {j}) ∪ {j} = S := by
      ext x
      by_cases hxj : x = j <;> simp [hxj, hj]
    exact hij (S \ {j}) hi' hj' (by simpa only [hSj] using hS)
  · intro h S hi hj hSj
    by_cases hij_eq : i = j
    · exact hij_eq ▸ hSj
    · have hjU : j ∈ S ∪ {j} := Finset.mem_union_right S (Finset.mem_singleton_self j)
      have hiU : i ∉ S ∪ {j} := by
        simp [hi, hij_eq]
      have hsub : (S ∪ {j}) \ {j} = S := by
        ext x
        by_cases hxj : x = j <;> simp [hxj, hj]
      have h1 := h (S ∪ {j}) hjU hiU hSj
      rwa [hsub] at h1

/-- Strict desirability relation: `i` is strictly more desirable than `j` in `G`. -/
def SimpleGame.StrictlyDesirable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) : Prop :=
  G.Desirable i j ∧
    ∃ T : Finset ι, i ∉ T ∧ j ∉ T ∧ T ∪ {i} ∈ G.winning ∧ T ∪ {j} ∉ G.winning

theorem SimpleGame.strictlyDesirable_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.StrictlyDesirable i j = (G.Desirable i j ∧
      ∃ T : Finset ι, i ∉ T ∧ j ∉ T ∧ T ∪ {i} ∈ G.winning ∧ T ∪ {j} ∉ G.winning) := by
  rfl

theorem SimpleGame.strictlyDesirable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.StrictlyDesirable i j ↔ G.Desirable i j ∧
      ∃ T : Finset ι, i ∉ T ∧ j ∉ T ∧ T ∪ {i} ∈ G.winning ∧ T ∪ {j} ∉ G.winning := by
  rfl

/-- Strict desirability `G.StrictlyDesirable i j` is equivalent to
`G.Desirable i j ∧ ¬ G.Desirable j i`. -/
theorem SimpleGame.strictlyDesirable_iff_desirable_and_not_desirable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (i j : ι) :
    G.StrictlyDesirable i j ↔ G.Desirable i j ∧ ¬ G.Desirable j i := by
  rw [strictlyDesirable_iff, desirable_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨T, hi, hj, hTi, hTj⟩ hji
    exact hTj (hji T hj hi hTi)
  · intro hnot
    by_contra hex
    apply hnot
    intro T hj hi hTi
    by_contra hTj
    exact hex ⟨T, hi, hj, hTi, hTj⟩

/-- Symmetric desirability (equal desirability) relation between players `i` and `j`. -/
def SimpleGame.EquallyDesirable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) : Prop :=
  G.Desirable i j ∧ G.Desirable j i

theorem SimpleGame.equallyDesirable_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.EquallyDesirable i j = (G.Desirable i j ∧ G.Desirable j i) := by
  rfl

@[simp, grind =]
theorem SimpleGame.equallyDesirable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.EquallyDesirable i j ↔ G.Desirable i j ∧ G.Desirable j i := by
  rfl

/-- Two players `i` and `j` are equally desirable iff adjoining `i` vs `j` to any coalition `S`
disjoint from `{i, j}` yields the same winning status. -/
theorem SimpleGame.equallyDesirable_iff_winning
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (i j : ι) :
    G.EquallyDesirable i j ↔
      ∀ S : Finset ι, i ∉ S → j ∉ S → (S ∪ {i} ∈ G.winning ↔ S ∪ {j} ∈ G.winning) := by
  rw [equallyDesirable_iff]
  constructor
  · rintro ⟨hij, hji⟩ S hi hj
    exact ⟨fun hSi ↦ hji S hj hi hSi, fun hSj ↦ hij S hi hj hSj⟩
  · intro h
    exact ⟨fun S hi hj hSj ↦ (h S hi hj).mpr hSj, fun S hj hi hSi ↦ (h S hi hj).mp hSi⟩

/-- Two players `i` and `j` are equally desirable iff adjoining `i` vs `j` to any coalition `W`
disjoint from `{i, j}` preserves membership in `G.minWinningCoalitions`. -/
theorem SimpleGame.equallyDesirable_iff_minWinningCoalitions
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (i j : ι) :
    G.EquallyDesirable i j ↔
      ∀ W : Finset ι, i ∉ W → j ∉ W →
        (W ∪ {i} ∈ G.minWinningCoalitions ↔ W ∪ {j} ∈ G.minWinningCoalitions) := by
  constructor
  · intro hij
    have hdir : ∀ a b : ι, G.EquallyDesirable a b →
        ∀ W : Finset ι, a ∉ W → b ∉ W →
          W ∪ {a} ∈ G.minWinningCoalitions → W ∪ {b} ∈ G.minWinningCoalitions := by
      intro a b hab W ha hb hWa
      rw [mem_minWinningCoalitions] at hWa ⊢
      have hwin_ab := (G.equallyDesirable_iff_winning a b).mp hab
      refine ⟨(hwin_ab W ha hb).mp hWa.1, fun T hTWb hT ↦ ?_⟩
      by_cases hbT : b ∈ T
      · let T' : Finset ι := T.erase b
        have haT' : a ∉ T' := fun h ↦ by
          rcases Finset.mem_union.mp (hTWb.subset (Finset.erase_subset b T h)) with haW | hab_mem
          · exact ha haW
          · exact Finset.ne_of_mem_erase h (Finset.mem_singleton.mp hab_mem)
        have hbT' : b ∉ T' := Finset.notMem_erase b T
        have hT'b : T' ∪ {b} = T := by
          ext x
          by_cases hxb : x = b <;> simp [T', hxb, hbT]
        have hT'W : T' ⊂ W := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩
          · have hxWb : x ∈ W ∪ {b} := hTWb.subset (Finset.erase_subset b T hx)
            refine (Finset.mem_union.mp hxWb).resolve_right fun hxb ↦ ?_
            rw [Finset.mem_singleton] at hxb
            exact hbT' (hxb ▸ hx)
          · exact hTWb.ne (by rw [← hT'b, hEq])
        have hT'a : T' ∪ {a} ⊂ W ∪ {a} := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.union_subset_union_left hT'W.subset, fun hEq ↦ hT'W.ne ?_⟩
          ext x
          have hmem := Finset.ext_iff.mp hEq x
          simp only [Finset.mem_union, Finset.mem_singleton] at hmem
          constructor
          · exact fun hx ↦ hT'W.subset hx
          · intro hx
            have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
            exact (hmem.mpr (Or.inl hx)).resolve_right hxa
        exact hWa.2 (T' ∪ {a}) hT'a ((hwin_ab T' haT' hbT').mpr (hT'b ▸ hT))
      · have hTW : T ⊆ W := fun x hx ↦ by
          refine (Finset.mem_union.mp (hTWb.subset hx)).resolve_right fun hxb ↦ ?_
          rw [Finset.mem_singleton] at hxb
          exact hbT (hxb ▸ hx)
        have hTWa : T ⊂ W ∪ {a} := by
          rw [Finset.union_comm, ← Finset.insert_eq a W]
          exact hTW.trans_ssubset (Finset.ssubset_insert ha)
        exact hWa.2 T hTWa hT
    intro W hi hj
    exact ⟨hdir i j hij W hi hj, hdir j i ⟨hij.2, hij.1⟩ W hj hi⟩
  · intro h
    rw [equallyDesirable_iff_winning]
    have hdir : ∀ a b : ι,
        (∀ W : Finset ι, a ∉ W → b ∉ W →
          (W ∪ {a} ∈ G.minWinningCoalitions ↔ W ∪ {b} ∈ G.minWinningCoalitions)) →
        ∀ S : Finset ι, a ∉ S → b ∉ S → S ∪ {a} ∈ G.winning → S ∪ {b} ∈ G.winning := by
      intro a b hab S ha hb hSa
      obtain ⟨M, hM, hMSa⟩ := G.mem_winning_iff_exists_mem_minWinningCoalitions.mp hSa
      by_cases haM : a ∈ M
      · let W : Finset ι := M.erase a
        have haW : a ∉ W := Finset.notMem_erase a M
        have hbW : b ∉ W := fun h ↦ by
          rcases Finset.mem_union.mp (hMSa (Finset.erase_subset a M h)) with hbS | hba_mem
          · exact hb hbS
          · exact Finset.ne_of_mem_erase h (Finset.mem_singleton.mp hba_mem)
        have hWa : W ∪ {a} = M := by
          ext x
          by_cases hxa : x = a <;> simp [W, hxa, haM]
        have hWb : W ∪ {b} ∈ G.minWinningCoalitions := (hab W haW hbW).mp (hWa ▸ hM)
        have hWS : W ⊆ S := fun x hx ↦ by
          refine (Finset.mem_union.mp (hMSa (Finset.erase_subset a M hx))).resolve_right
            fun hxa ↦ ?_
          rw [Finset.mem_singleton] at hxa
          exact haW (hxa ▸ hx)
        exact G.mono (Finset.union_subset_union_left hWS)
          (G.winning_of_mem_minWinningCoalitions hWb)
      · have hMS : M ⊆ S := fun x hx ↦ by
          refine (Finset.mem_union.mp (hMSa hx)).resolve_right fun hxa ↦ ?_
          rw [Finset.mem_singleton] at hxa
          exact haM (hxa ▸ hx)
        exact G.mono (hMS.trans Finset.subset_union_left)
          (G.winning_of_mem_minWinningCoalitions hM)
    intro S hi hj
    exact ⟨hdir i j h S hi hj, hdir j i (fun W hj' hi' ↦ (h W hi' hj').symm) S hj hi⟩

/-- Passing to the dual simple game `G.dual` preserves Isbell desirability. -/
theorem SimpleGame.desirable_dual_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.dual.Desirable i j ↔ G.Desirable i j := by
  have hdir : ∀ H : SimpleGame ι, H.Desirable i j → H.dual.Desirable i j := by
    intro H hij
    rw [H.dual.desirable_iff_sdiff_union]
    intro S hj hi hS hW
    rw [H.mem_dual_winning] at hS
    have hij_eq : i ≠ j := fun h ↦ hi (h ▸ hj)
    let T : Finset ι := Finset.univ \ ((S \ {j}) ∪ {i})
    have hjT : j ∈ T := by
      simp [T, hij_eq.symm]
    have hiT : i ∉ T := by
      simp [T]
    have hTS : (T \ {j}) ∪ {i} = Finset.univ \ S := by
      ext x
      simp only [T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_singleton, true_and]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hxi]
        · simp [hxi, hxj]
    have hwin : (T \ {j}) ∪ {i} ∈ H.winning :=
      (H.desirable_iff_sdiff_union i j).mp hij T hjT hiT hW
    exact hS (hTS ▸ hwin)
  refine ⟨fun h ↦ ?_, hdir G⟩
  have h' := hdir G.dual h
  rwa [G.dual_dual] at h'

/-- Passing to the dual simple game `G.dual` preserves equal desirability. -/
theorem SimpleGame.equallyDesirable_dual_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.dual.EquallyDesirable i j ↔ G.EquallyDesirable i j := by
  simp only [equallyDesirable_iff, desirable_dual_iff]

/-- Passing to the dual simple game `G.dual` preserves strict desirability. -/
theorem SimpleGame.strictlyDesirable_dual_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i j : ι) :
    G.dual.StrictlyDesirable i j ↔ G.StrictlyDesirable i j := by
  simp only [strictlyDesirable_iff_desirable_and_not_desirable, desirable_dual_iff]

/-- In a weighted majority game, higher weight implies desirability: if `w j ≤ w i`, then
`i` is at least as desirable as `j`. -/
theorem SimpleGame.desirable_ofWeightedMajority {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} {w : ι → ℝ} (hq : 0 < q) (hw : ∀ i, 0 ≤ w i) (huniv : q ≤ ∑ i, w i)
    {i j : ι} (hij : w j ≤ w i) :
    (SimpleGame.ofWeightedMajority q w hq hw huniv).Desirable i j := by
  intro S hi hj hSj
  rw [mem_ofWeightedMajority_iff, Finset.sum_union (Finset.disjoint_singleton_right.mpr hi),
    Finset.sum_singleton]
  rw [mem_ofWeightedMajority_iff, Finset.sum_union (Finset.disjoint_singleton_right.mpr hj),
    Finset.sum_singleton] at hSj
  linarith

/-- Isbell's desirability preorder is total on every weighted majority game. -/
theorem SimpleGame.total_desirable_ofWeightedMajority
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} {w : ι → ℝ} (hq : 0 < q) (hw : ∀ i, 0 ≤ w i) (huniv : q ≤ ∑ i, w i)
    (i j : ι) :
    (SimpleGame.ofWeightedMajority q w hq hw huniv).Desirable i j ∨
      (SimpleGame.ofWeightedMajority q w hq hw huniv).Desirable j i := by
  rcases le_total (w j) (w i) with hij | hji
  · exact Or.inl (desirable_ofWeightedMajority hq hw huniv hij)
  · exact Or.inr (desirable_ofWeightedMajority hq hw huniv hji)

end Desirability

/-! ### 5. Public Good Index and Deegan–Packel Index -/

section CoalitionPowerIndices

/-- The Public Good Index (Holler 1982, Holler–Packel 1983) of player `i` in a simple game `G`,
defined as the share of minimal winning coalition memberships held by `i`. -/
noncomputable def SimpleGame.publicGoodIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) : ℝ :=
  ((G.minWinningCoalitionsOf i).card : ℝ) /
    (∑ j : ι, ((G.minWinningCoalitionsOf j).card : ℝ))

theorem SimpleGame.publicGoodIndex_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    G.publicGoodIndex i =
      ((G.minWinningCoalitionsOf i).card : ℝ) /
        (∑ j : ι, ((G.minWinningCoalitionsOf j).card : ℝ)) := by
  rfl

/-- Nonnegativity of the Public Good Index. -/
theorem SimpleGame.publicGoodIndex_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    0 ≤ G.publicGoodIndex i := by
  rw [publicGoodIndex_def]
  positivity

/-- Efficiency of the Public Good Index: the Public Good Indices of all players sum to `1`. -/
theorem SimpleGame.sum_publicGoodIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    ∑ i : ι, G.publicGoodIndex i = 1 := by
  simp_rw [publicGoodIndex_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hpos : (0 : ℝ) < ∑ j : ι, ((G.minWinningCoalitionsOf j).card : ℝ) := by
    exact_mod_cast G.sum_card_minWinningCoalitionsOf_pos
  exact mul_inv_cancel₀ hpos.ne'

/-- Order preservation of the Public Good Index: `G.publicGoodIndex i ≤ G.publicGoodIndex j`
iff player `i` belongs to at most as many minimal winning coalitions as player `j`. -/
theorem SimpleGame.publicGoodIndex_le_publicGoodIndex_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (i j : ι) :
    G.publicGoodIndex i ≤ G.publicGoodIndex j ↔
      (G.minWinningCoalitionsOf i).card ≤ (G.minWinningCoalitionsOf j).card := by
  simp_rw [publicGoodIndex_def]
  have hpos : (0 : ℝ) < ∑ k : ι, ((G.minWinningCoalitionsOf k).card : ℝ) := by
    exact_mod_cast G.sum_card_minWinningCoalitionsOf_pos
  rw [div_le_div_iff_of_pos_right hpos, Nat.cast_le]

/-- Strict order preservation of the Public Good Index: `G.publicGoodIndex i < G.publicGoodIndex j`
iff player `i` belongs to strictly fewer minimal winning coalitions than player `j`. -/
theorem SimpleGame.publicGoodIndex_lt_publicGoodIndex_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (i j : ι) :
    G.publicGoodIndex i < G.publicGoodIndex j ↔
      (G.minWinningCoalitionsOf i).card < (G.minWinningCoalitionsOf j).card := by
  simp_rw [publicGoodIndex_def]
  have hpos : (0 : ℝ) < ∑ k : ι, ((G.minWinningCoalitionsOf k).card : ℝ) := by
    exact_mod_cast G.sum_card_minWinningCoalitionsOf_pos
  rw [div_lt_div_iff_of_pos_right hpos, Nat.cast_lt]

/-- The Deegan–Packel Index (Deegan–Packel 1978) of player `i` in a simple game `G`, averaging
equal shares `1 / |W|` over all minimal winning coalitions `W` containing `i`. -/
noncomputable def SimpleGame.deeganPackelIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) : ℝ :=
  (∑ W ∈ G.minWinningCoalitionsOf i, (1 : ℝ) / (W.card : ℝ)) /
    (G.minWinningCoalitions.card : ℝ)

theorem SimpleGame.deeganPackelIndex_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    G.deeganPackelIndex i =
      (∑ W ∈ G.minWinningCoalitionsOf i, (1 : ℝ) / (W.card : ℝ)) /
        (G.minWinningCoalitions.card : ℝ) := by
  rfl

/-- Nonnegativity of the Deegan–Packel Index. -/
theorem SimpleGame.deeganPackelIndex_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    0 ≤ G.deeganPackelIndex i := by
  rw [deeganPackelIndex_def]
  positivity

/-- Efficiency of the Deegan–Packel Index: the Deegan–Packel Indices of all players sum to `1`. -/
theorem SimpleGame.sum_deeganPackelIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    ∑ i : ι, G.deeganPackelIndex i = 1 := by
  simp_rw [deeganPackelIndex_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hnum : (∑ i : ι, ∑ W ∈ G.minWinningCoalitionsOf i, (1 : ℝ) / (W.card : ℝ)) =
      (G.minWinningCoalitions.card : ℝ) := by
    simp_rw [minWinningCoalitionsOf_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ W ∈ G.minWinningCoalitions,
        (∑ i : ι, if i ∈ W then (1 : ℝ) / (W.card : ℝ) else 0) = 1 := by
      intro W hW
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : ι ↦ i ∈ W) = W := by
        ext i
        simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      have hWpos : (0 : ℝ) < (W.card : ℝ) :=
        Nat.cast_pos.mpr (G.card_pos_of_mem_minWinningCoalitions hW)
      exact mul_one_div_cancel hWpos.ne'
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [div_eq_mul_inv] at hnum
  rw [hnum]
  have hcard : (0 : ℝ) < (G.minWinningCoalitions.card : ℝ) :=
    Nat.cast_pos.mpr G.card_minWinningCoalitions_pos
  exact mul_inv_cancel₀ hcard.ne'

end CoalitionPowerIndices

end GameTheory.Coalition
