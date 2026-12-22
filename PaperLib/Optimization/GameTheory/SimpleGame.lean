module

public import PaperLib.Optimization.GameTheory.CoalitionInteraction
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple Cooperative Games, Weighted Majority Games, and the Shapley–Shubik Power Index

This module develops the theory of feasible allocations, subgame restrictions, monotone simple
cooperative games, weighted majority games, sequential arrival permutations, and the
Shapley–Shubik power index over universe-polymorphic finite player types `ι` under standard Lean
axioms.

## Main declarations

- `GameTheory.Coalition.feasibleAllocations`,
  `GameTheory.Coalition.shapleyValue_mem_feasibleAllocations`,
  `GameTheory.Coalition.restrictGame`,
  `GameTheory.Coalition.shapleyValue_restrictGame_univ`,
  `GameTheory.Coalition.shapleyValue_restrictGame_singleton`,
  `GameTheory.Coalition.shapleyValue_fin_two`,
  `GameTheory.Coalition.shapleyValue_fin_two_of_empty_eq_zero`.
- `GameTheory.Coalition.SimpleGame`, `GameTheory.Coalition.SimpleGame.toGame`,
  `GameTheory.Coalition.SimpleGame.IsPivotal`,
  `GameTheory.Coalition.SimpleGame.ofWeightedMajority`.
- `GameTheory.Coalition.arrivalPredecessors`,
  `GameTheory.Coalition.shapleyValue_eq_sum_perm`,
  `GameTheory.Coalition.SimpleGame.shapleyShubikIndex`,
  `GameTheory.Coalition.SimpleGame.shapleyShubikIndex_nonneg`,
  `GameTheory.Coalition.SimpleGame.sum_shapleyShubikIndex_eq_one`,
  `GameTheory.Coalition.SimpleGame.shapleyShubikIndex_eq_ncard_pivotal_div_factorial`,
  `GameTheory.Coalition.SimpleGame.shapleyShubikIndex_eq_card_pivotal_div_factorial`.
- `GameTheory.Coalition.SimpleGame.dictator`, `GameTheory.Coalition.SimpleGame.unanimity`,
  `GameTheory.Coalition.SimpleGame.shapleyShubikIndex_dictator_ne_unanimity_fin_two`.

## References

* Ivan Eryganov, Jaroslav Hrdina, Aleš Návrat, *Quantization of Two- and Three-player
  Cooperative Games Based on QRA*, arXiv:2310.18067 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace GameTheory.Coalition

/-! ### 1. Feasible allocations and subgame restrictions -/

section FeasibleAndRestrict

/-- The set `X*(ι, v)` of feasible payoff allocations `x : ι → ℝ` of a transferable-utility
cooperative game `v : Finset ι → ℝ`, characterized by `∑ i, x i ≤ v Finset.univ`. -/
def feasibleAllocations {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) : Set (ι → ℝ) :=
  {x | ∑ i, x i ≤ v Finset.univ}

theorem feasibleAllocations_def {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) :
    feasibleAllocations v = {x | ∑ i, x i ≤ v Finset.univ} := by
  rfl

@[simp, grind =]
theorem mem_feasibleAllocations_iff {ι : Type*} [Fintype ι] {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ feasibleAllocations v ↔ ∑ i, x i ≤ v Finset.univ := by
  rfl

/-- For any zero-normalized cooperative game (`v ∅ = 0`), the Shapley value vector lies in the
set of feasible allocations `feasibleAllocations v`. -/
theorem shapleyValue_mem_feasibleAllocations {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (h0 : v ∅ = 0) :
    shapleyValue v ∈ feasibleAllocations v := by
  rw [mem_feasibleAllocations_iff, sum_shapleyValue, h0, sub_zero]

/-- Subgame restriction `v_S : Finset S → ℝ` of a cooperative game `v : Finset ι → ℝ` to a
coalition `S : Finset ι`, sending `T : Finset S` to `v` at the underlying subset of `ι`. -/
def restrictGame {ι : Type*} (v : Finset ι → ℝ) (S : Finset ι) : Finset S → ℝ :=
  fun T ↦ v (T.map (Function.Embedding.subtype (· ∈ S)))

theorem restrictGame_def {ι : Type*} (v : Finset ι → ℝ) (S : Finset ι) :
    restrictGame v S = fun T ↦ v (T.map (Function.Embedding.subtype (· ∈ S))) := by
  rfl

@[simp, grind =]
theorem restrictGame_apply {ι : Type*} (v : Finset ι → ℝ) (S : Finset ι) (T : Finset S) :
    restrictGame v S T = v (T.map (Function.Embedding.subtype (· ∈ S))) := by
  rfl

/-- Evaluating `restrictGame v S` at the empty subcoalition `∅` yields `v ∅`. -/
theorem restrictGame_empty {ι : Type*} (v : Finset ι → ℝ) (S : Finset ι) :
    restrictGame v S ∅ = v ∅ := by
  simp

/-- Evaluating `restrictGame v S` at the full subcoalition `Finset.univ` recovers `v S`. -/
theorem restrictGame_univ {ι : Type*} (v : Finset ι → ℝ) (S : Finset ι) :
    restrictGame v S Finset.univ = v S := by
  simp only [restrictGame_apply]
  congr 1
  ext x
  simp

/-- Evaluating `restrictGame v S` at a singleton `{x}` yields `v {x.1}`. -/
theorem restrictGame_singleton {ι : Type*} (v : Finset ι → ℝ) (S : Finset ι) (x : S) :
    restrictGame v S {x} = v {x.val} := by
  simp

/-- Restricting a game `v` to the grand coalition `Finset.univ` preserves every player's Shapley
value. -/
theorem shapleyValue_restrictGame_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    shapleyValue (restrictGame v Finset.univ) ⟨i, Finset.mem_univ i⟩ = shapleyValue v i := by
  let e : (Finset.univ : Finset ι) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hEq : restrictGame v Finset.univ = fun T ↦ v (T.map e.toEmbedding) := rfl
  rw [hEq]
  exact shapleyValue_comp_equiv e v ⟨i, Finset.mem_univ i⟩

/-- On a singleton coalition `{i}`, the Shapley value of the sole member `i` in the restricted
game `restrictGame v {i}` equals `v {i} - v ∅`. -/
theorem shapleyValue_restrictGame_singleton {ι : Type*} [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    shapleyValue (restrictGame v {i}) ⟨i, Finset.mem_singleton_self i⟩ = v {i} - v ∅ := by
  have hsum := sum_shapleyValue (restrictGame v {i})
  rw [restrictGame_univ, restrictGame_empty] at hsum
  have huniv : (Finset.univ : Finset ({i} : Finset ι)) = {⟨i, Finset.mem_singleton_self i⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp hx
  simpa only [huniv, Finset.sum_singleton] using hsum

/-- On a singleton coalition `{i}` in a zero-normalized game (`v ∅ = 0`), the restricted Shapley
value of `i` equals `v {i}`. -/
theorem shapleyValue_restrictGame_singleton_of_empty_eq_zero {ι : Type*} [DecidableEq ι]
    {v : Finset ι → ℝ} (h0 : v ∅ = 0) (i : ι) :
    shapleyValue (restrictGame v {i}) ⟨i, Finset.mem_singleton_self i⟩ = v {i} := by
  rw [shapleyValue_restrictGame_singleton, h0, sub_zero]

/-- Explicit closed-form Shapley value for two-player games on `Fin 2` via `Finset.univ.erase i`. -/
theorem shapleyValue_fin_two_erase (v : Finset (Fin 2) → ℝ) (i : Fin 2) :
    shapleyValue v i =
      (v {i} - v ∅) / 2 + (v Finset.univ - v (Finset.univ.erase i)) / 2 := by
  fin_cases i
  · dsimp only
    rw [Fin.zero_eta]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hpow : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
    have hins : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
    rw [shapleyValue_def, herase, hpow,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {1})]
    simp only [Fintype.card_fin, Finset.card_empty, Finset.card_singleton, shapleyWeight_def,
      Nat.factorial, hins]
    norm_num
    ring
  · dsimp only
    rw [Fin.mk_one]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hpow : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
    have hins : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
    rw [shapleyValue_def, herase, hpow,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
    simp only [Fintype.card_fin, Finset.card_empty, Finset.card_singleton, shapleyWeight_def,
      Nat.factorial, hins]
    norm_num
    ring

/-- Explicit closed-form Shapley value for two-player games on `Fin 2` in terms of the opposing
singleton `{1 - i}`. -/
theorem shapleyValue_fin_two (v : Finset (Fin 2) → ℝ) (i : Fin 2) :
    shapleyValue v i = (v {i} - v ∅) / 2 + (v Finset.univ - v {1 - i}) / 2 := by
  rw [shapleyValue_fin_two_erase]
  have h : (Finset.univ : Finset (Fin 2)).erase i = {1 - i} := by
    fin_cases i <;> decide
  rw [h]

/-- Closed-form Shapley value for zero-normalized (`v ∅ = 0`) two-player games on `Fin 2`. -/
theorem shapleyValue_fin_two_of_empty_eq_zero {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0)
    (i : Fin 2) :
    shapleyValue v i = v {i} / 2 + (v Finset.univ - v (Finset.univ.erase i)) / 2 := by
  rw [shapleyValue_fin_two_erase, h0, sub_zero]

end FeasibleAndRestrict

/-! ### 2. Simple games, pivotal players, and weighted majority games -/

section SimpleGames

/-- A monotone simple cooperative game (Isbell 1958, Peleg–Sudhölter 2007) on a finite player
type `ι`, specified by its family `winning` of winning coalitions such that `∅` is losing,
`Finset.univ` is winning, and supersets of winning coalitions are winning. -/
@[ext]
structure SimpleGame (ι : Type*) [Fintype ι] where
  /-- The set of winning coalitions. -/
  winning : Set (Finset ι)
  /-- The empty coalition is not winning. -/
  empty_notMem : ∅ ∉ winning
  /-- The grand coalition `Finset.univ` is winning. -/
  univ_mem : Finset.univ ∈ winning
  /-- Monotonicity: any superset of a winning coalition is winning. -/
  mono : ∀ ⦃S T : Finset ι⦄, S ⊆ T → S ∈ winning → T ∈ winning

/-- The player set `ι` of any `SimpleGame ι` is nonempty, since `Finset.univ ∈ G.winning` whereas
`∅ ∉ G.winning`. -/
theorem SimpleGame.nonempty {ι : Type*} [Fintype ι] (G : SimpleGame ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have heq : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  exact G.empty_notMem (heq ▸ G.univ_mem)

/-- Characteristic value function `v : Finset ι → ℝ` associated with a simple game `G`, assigning
worth `1` to winning coalitions and `0` to losing coalitions. -/
noncomputable def SimpleGame.toGame {ι : Type*} [Fintype ι] (G : SimpleGame ι)
    (S : Finset ι) : ℝ :=
  @ite ℝ (S ∈ G.winning) (Classical.propDecidable _) 1 0

theorem SimpleGame.toGame_def {ι : Type*} [Fintype ι] (G : SimpleGame ι) (S : Finset ι) :
    G.toGame S = @ite ℝ (S ∈ G.winning) (Classical.propDecidable _) 1 0 := by
  rfl

theorem SimpleGame.toGame_eq_ite {ι : Type*} [Fintype ι] (G : SimpleGame ι) (S : Finset ι)
    [Decidable (S ∈ G.winning)] :
    G.toGame S = if S ∈ G.winning then 1 else 0 := by
  rw [toGame_def]
  congr

@[simp, grind =]
theorem SimpleGame.toGame_of_mem {ι : Type*} [Fintype ι] {G : SimpleGame ι} {S : Finset ι}
    (h : S ∈ G.winning) : G.toGame S = 1 := by
  simp [SimpleGame.toGame, h]

@[simp, grind =]
theorem SimpleGame.toGame_of_notMem {ι : Type*} [Fintype ι] {G : SimpleGame ι} {S : Finset ι}
    (h : S ∉ G.winning) : G.toGame S = 0 := by
  simp [SimpleGame.toGame, h]

@[simp]
theorem SimpleGame.toGame_empty {ι : Type*} [Fintype ι] (G : SimpleGame ι) :
    G.toGame ∅ = 0 :=
  G.toGame_of_notMem G.empty_notMem

@[simp]
theorem SimpleGame.toGame_univ {ι : Type*} [Fintype ι] (G : SimpleGame ι) :
    G.toGame Finset.univ = 1 :=
  G.toGame_of_mem G.univ_mem

theorem SimpleGame.toGame_nonneg {ι : Type*} [Fintype ι] (G : SimpleGame ι) (S : Finset ι) :
    0 ≤ G.toGame S := by
  by_cases h : S ∈ G.winning <;> simp [h]

theorem SimpleGame.toGame_le_one {ι : Type*} [Fintype ι] (G : SimpleGame ι) (S : Finset ι) :
    G.toGame S ≤ 1 := by
  by_cases h : S ∈ G.winning <;> simp [h]

/-- Monotonicity of the characteristic game `G.toGame` with respect to coalition inclusion. -/
theorem SimpleGame.toGame_mono {ι : Type*} [Fintype ι] (G : SimpleGame ι)
    {S T : Finset ι} (hST : S ⊆ T) :
    G.toGame S ≤ G.toGame T := by
  by_cases hS : S ∈ G.winning
  · simp [hS, G.mono hST hS]
  · simp [hS, G.toGame_nonneg T]

/-- Player `i` is pivotal to coalition `S` in simple game `G` if `S` is losing (`S ∉ G.winning`)
while adjoining `i` produces a winning coalition (`insert i S ∈ G.winning`). -/
def SimpleGame.IsPivotal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (S : Finset ι) (i : ι) : Prop :=
  S ∉ G.winning ∧ insert i S ∈ G.winning

@[simp, grind =]
theorem SimpleGame.isPivotal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (S : Finset ι) (i : ι) :
    G.IsPivotal S i ↔ S ∉ G.winning ∧ insert i S ∈ G.winning := by
  rfl

/-- Any player pivotal to `S` cannot already belong to `S`. -/
theorem SimpleGame.IsPivotal.notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {S : Finset ι} {i : ι} (h : G.IsPivotal S i) : i ∉ S := by
  intro hi
  rw [SimpleGame.isPivotal_iff, Finset.insert_eq_of_mem hi] at h
  exact h.1 h.2

/-- Marginal contribution of a pivotal player `i` to coalition `S` equals `1`. -/
theorem SimpleGame.toGame_insert_sub_eq_one_of_isPivotal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {S : Finset ι} {i : ι} (h : G.IsPivotal S i) :
    G.toGame (insert i S) - G.toGame S = 1 := by
  rw [G.toGame_of_mem h.2, G.toGame_of_notMem h.1, sub_zero]

/-- Marginal contribution of a non-pivotal player `i` to coalition `S` vanishes. -/
theorem SimpleGame.toGame_insert_sub_eq_zero_of_not_isPivotal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : SimpleGame ι} {S : Finset ι} {i : ι} (h : ¬ G.IsPivotal S i) :
    G.toGame (insert i S) - G.toGame S = 0 := by
  by_cases hS : S ∈ G.winning
  · have hins : insert i S ∈ G.winning := G.mono (Finset.subset_insert i S) hS
    rw [G.toGame_of_mem hins, G.toGame_of_mem hS, sub_self]
  · have hins : insert i S ∉ G.winning := fun hi ↦ h ⟨hS, hi⟩
    rw [G.toGame_of_notMem hins, G.toGame_of_notMem hS, sub_self]

/-- In any simple game `G`, the marginal contribution `G.toGame (insert i S) - G.toGame S` is the
`{0, 1}` indicator of `G.IsPivotal S i`. -/
theorem SimpleGame.toGame_insert_sub_eq_ite_isPivotal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (S : Finset ι) (i : ι) [Decidable (G.IsPivotal S i)] :
    G.toGame (insert i S) - G.toGame S = if G.IsPivotal S i then 1 else 0 := by
  split_ifs with h
  · exact G.toGame_insert_sub_eq_one_of_isPivotal h
  · exact G.toGame_insert_sub_eq_zero_of_not_isPivotal h

/-- The weighted majority simple game `(ι; q; w)` (Shapley–Shubik 1954, Neyman 1988) associated
with a positive quota `0 < q` and nonnegative player weights `w : ι → ℝ` whose total meets the
quota (`q ≤ ∑ i, w i`), where `S` is winning iff `q ≤ ∑ i ∈ S, w i`. -/
def SimpleGame.ofWeightedMajority {ι : Type*} [Fintype ι] (q : ℝ) (w : ι → ℝ)
    (hq : 0 < q) (hw : ∀ i, 0 ≤ w i) (huniv : q ≤ ∑ i, w i) : SimpleGame ι where
  winning := {S : Finset ι | q ≤ ∑ i ∈ S, w i}
  empty_notMem := by simp [not_le.mpr hq]
  univ_mem := huniv
  mono _ _ hST hS := hS.trans (Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hw i)

@[simp, grind =]
theorem SimpleGame.mem_ofWeightedMajority_iff {ι : Type*} [Fintype ι] {q : ℝ} {w : ι → ℝ}
    {hq : 0 < q} {hw : ∀ i, 0 ≤ w i} {huniv : q ≤ ∑ i, w i} {S : Finset ι} :
    S ∈ (SimpleGame.ofWeightedMajority q w hq hw huniv).winning ↔ q ≤ ∑ i ∈ S, w i := by
  rfl

/-- Explicit quota characterization of pivotal players in `SimpleGame.ofWeightedMajority`. -/
theorem SimpleGame.isPivotal_ofWeightedMajority_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} {w : ι → ℝ} {hq : 0 < q} {hw : ∀ i, 0 ≤ w i} {huniv : q ≤ ∑ i, w i}
    {S : Finset ι} {i : ι} :
    (SimpleGame.ofWeightedMajority q w hq hw huniv).IsPivotal S i ↔
      ∑ j ∈ S, w j < q ∧ q ≤ ∑ j ∈ insert i S, w j := by
  simp [SimpleGame.IsPivotal]

end SimpleGames

/-! ### 3. Sequential arrival permutations and the Shapley–Shubik power index -/

section ArrivalAndShapleyShubik

/-- Given a linear order on the finite player set `ι` and a permutation `σ : Equiv.Perm ι` mapping
each arrival position `r : ι` to the player `σ r` arriving at position `r`,
`arrivalPredecessors σ i` is the coalition of players arriving strictly before `i`
(`σ.symm j < σ.symm i`). -/
def arrivalPredecessors {ι : Type*} [Fintype ι] [LinearOrder ι]
    (σ : Equiv.Perm ι) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j ↦ σ.symm j < σ.symm i)

@[simp, grind =]
theorem mem_arrivalPredecessors_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (σ : Equiv.Perm ι) (i j : ι) :
    j ∈ arrivalPredecessors σ i ↔ σ.symm j < σ.symm i := by
  simp [arrivalPredecessors]

/-- No player precedes itself in any arrival permutation `σ`. -/
theorem notMem_arrivalPredecessors_self {ι : Type*} [Fintype ι] [LinearOrder ι]
    (σ : Equiv.Perm ι) (i : ι) :
    i ∉ arrivalPredecessors σ i := by
  simp

/-- The predecessor coalition `arrivalPredecessors σ i` is contained in `Finset.univ.erase i`. -/
theorem arrivalPredecessors_subset_erase {ι : Type*} [Fintype ι] [LinearOrder ι]
    (σ : Equiv.Perm ι) (i : ι) :
    arrivalPredecessors σ i ⊆ Finset.univ.erase i := by
  intro j hj
  rw [Finset.mem_erase]
  exact ⟨fun hji ↦ absurd (hji ▸ hj) (notMem_arrivalPredecessors_self σ i), Finset.mem_univ j⟩

private lemma card_filter_lt_fin {n : ℕ} (r : Fin n) :
    (Finset.univ.filter (fun x : Fin n ↦ x < r)).card = r.val := by
  have heq : Finset.univ.filter (fun x : Fin n ↦ x < r) =
      (Finset.range r.val).attach.map
        ⟨fun x ↦ ⟨x.val, (Finset.mem_range.mp x.property).trans r.isLt⟩, fun x y h ↦ by
          ext; exact Fin.mk.inj h⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists]
    exact ⟨fun hx ↦ ⟨x.val, Finset.mem_range.mpr hx, rfl⟩,
      fun ⟨a, ha, hax⟩ ↦ hax ▸ Finset.mem_range.mp ha⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma card_filter_gt_fin {n : ℕ} (r : Fin n) :
    (Finset.univ.filter (fun x : Fin n ↦ r < x)).card = n - r.val - 1 := by
  have hpart : (Finset.univ : Finset (Fin n)) =
      insert r (Finset.univ.filter (fun x : Fin n ↦ x < r) ∪
        Finset.univ.filter (fun x : Fin n ↦ r < x)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy x r with hlt | rfl | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hgt)
  have hnotMem : r ∉ Finset.univ.filter (fun x : Fin n ↦ x < r) ∪
      Finset.univ.filter (fun x : Fin n ↦ r < x) := by simp
  have hdisj : Disjoint (Finset.univ.filter (fun x : Fin n ↦ x < r))
      (Finset.univ.filter (fun x : Fin n ↦ r < x)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hc := congrArg Finset.card hpart
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnotMem,
    Finset.card_union_of_disjoint hdisj, card_filter_lt_fin] at hc
  omega

private lemma card_arrivalPredecessors_eq_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (arrivalPredecessors σ i).card = (σ.symm i).val := by
  rw [← card_filter_lt_fin (σ.symm i)]
  refine Finset.card_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.symm.injective h)
    (fun r hr ↦ ⟨σ r, ?_, σ.symm_apply_apply r⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_arrivalPredecessors_iff σ i j).mp hj⟩
  · rw [mem_arrivalPredecessors_iff, σ.symm_apply_apply]
    exact (Finset.mem_filter.mp hr).2

private lemma card_fiber_arrivalPredecessors_fin {n : ℕ} (i : Fin n) {U : Finset (Fin n)}
    (hU : U ∈ (Finset.univ.erase i).powerset) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivalPredecessors σ i = U)).card =
      Nat.factorial U.card * Nat.factorial (n - U.card - 1) := by
  have hUsub : U ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hU
  have hiU : i ∉ U := fun hi ↦ (Finset.mem_erase.mp (hUsub hi)).1 rfl
  have hs_lt : U.card < n := by
    calc
      U.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hUsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      _ < n := Nat.sub_lt (Fin.pos i) Nat.one_pos
  let r₀ : Fin n := ⟨U.card, hs_lt⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r < r₀)
  let B : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r₀ < r)
  let W : Finset (Fin n) := (Finset.univ.erase i) \ U
  have hA_card : A.card = U.card := card_filter_lt_fin r₀
  have hB_card : B.card = n - U.card - 1 := card_filter_gt_fin r₀
  have hW_card : W.card = n - U.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hmemW : ∀ j : Fin n, j ∉ U → j ≠ i → j ∈ W := fun j hjU hji ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjU⟩
  let fib := {σ : Equiv.Perm (Fin n) // arrivalPredecessors σ i = U}
  let mkPerm : (U ≃ A) × (W ≃ B) → fib := fun ⟨eU, eW⟩ ↦
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun j ↦
          if hjU : j ∈ U then (eU ⟨j, hjU⟩).val
          else if hji : j = i then r₀
          else (eW ⟨j, hmemW j hjU hji⟩).val
        invFun := fun r ↦
          if hrA : r < r₀ then (eU.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrA⟩⟩).val
          else if hrr : r = r₀ then i
          else (eW.symm ⟨r, Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, lt_of_le_of_ne (not_lt.mp hrA) (Ne.symm hrr)⟩⟩).val
        left_inv := fun j ↦ by
          by_cases hjU : j ∈ U
          · have hrA : (eU ⟨j, hjU⟩).val < r₀ := (Finset.mem_filter.mp (eU ⟨j, hjU⟩).property).2
            simp only [hjU, ↓reduceDIte, hrA, Subtype.coe_eta, Equiv.symm_apply_apply]
          · by_cases hji : j = i
            · subst hji; simp [hjU]
            · have hrB : r₀ < (eW ⟨j, hmemW j hjU hji⟩).val :=
                (Finset.mem_filter.mp (eW ⟨j, hmemW j hjU hji⟩).property).2
              have hnlt : ¬ (eW ⟨j, hmemW j hjU hji⟩).val < r₀ := not_lt.mpr hrB.le
              have hne : (eW ⟨j, hmemW j hjU hji⟩).val ≠ r₀ := ne_of_gt hrB
              simp only [hjU, hji, ↓reduceDIte, hnlt, hne, Subtype.coe_eta,
                Equiv.symm_apply_apply]
        right_inv := fun r ↦ by
          by_cases hrA : r < r₀
          · have hu : (eU.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrA⟩⟩).val ∈ U :=
              (eU.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrA⟩⟩).property
            simp only [hrA, ↓reduceDIte, hu, Subtype.coe_eta, Equiv.apply_symm_apply]
          · by_cases hrr : r = r₀
            · subst hrr; simp [hiU]
            · have hw : (eW.symm ⟨r, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ r, lt_of_le_of_ne (not_lt.mp hrA) (Ne.symm hrr)⟩⟩).val ∈ W :=
                (eW.symm ⟨r, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ r, lt_of_le_of_ne (not_lt.mp hrA) (Ne.symm hrr)⟩⟩).property
              have hwU := (Finset.mem_sdiff.mp hw).2
              have hwi := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
              simp only [hrA, hrr, ↓reduceDIte, hwU, hwi, Subtype.coe_eta,
                Equiv.apply_symm_apply] }
    ⟨τ.symm, by
      ext j
      rw [mem_arrivalPredecessors_iff, Equiv.symm_symm]
      have hτi : τ i = r₀ := by simp [τ, hiU]
      rw [hτi]
      by_cases hjU : j ∈ U
      · have hrA : (eU ⟨j, hjU⟩).val < r₀ := (Finset.mem_filter.mp (eU ⟨j, hjU⟩).property).2
        simp [τ, hjU, hrA]
      · by_cases hji : j = i
        · subst hji; simp [τ, hiU]
        · have hrB : r₀ < (eW ⟨j, hmemW j hjU hji⟩).val :=
            (Finset.mem_filter.mp (eW ⟨j, hmemW j hjU hji⟩).property).2
          simp [τ, hjU, hji, not_lt.mpr hrB.le]⟩
  have hbij : Function.Bijective mkPerm := by
    refine ⟨fun ⟨eU₁, eW₁⟩ ⟨eU₂, eW₂⟩ hEq ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
    · have hsymm : (mkPerm ⟨eU₁, eW₁⟩).val.symm = (mkPerm ⟨eU₂, eW₂⟩).val.symm :=
        congrArg (fun x : fib ↦ x.val.symm) hEq
      refine Prod.ext (Equiv.ext fun ⟨j, hjU⟩ ↦ Subtype.ext ?_)
        (Equiv.ext fun ⟨j, hjW⟩ ↦ Subtype.ext ?_)
      · have hj := Equiv.congr_fun hsymm j
        simpa [mkPerm, hjU] using hj
      · have hjU : j ∉ U := (Finset.mem_sdiff.mp hjW).2
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hjW).1).1
        have hj := Equiv.congr_fun hsymm j
        simpa [mkPerm, hjU, hji] using hj
    · have hval : σ.symm i = r₀ := by
        ext
        rw [← card_arrivalPredecessors_eq_val σ i, hσ]
      have hmapU : ∀ j ∈ U, σ.symm j ∈ A := fun j hjU ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hval, ← mem_arrivalPredecessors_iff, hσ]
        exact hjU
      have hinvU : ∀ r ∈ A, σ r ∈ U := fun r hrA ↦ by
        rw [← hσ, mem_arrivalPredecessors_iff, σ.symm_apply_apply, hval]
        exact (Finset.mem_filter.mp hrA).2
      have hmapW : ∀ j ∈ W, σ.symm j ∈ B := fun j hjW ↦ by
        have hjU : j ∉ U := (Finset.mem_sdiff.mp hjW).2
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hjW).1).1
        have hnlt : ¬ σ.symm j < r₀ := by
          rw [← hval, ← mem_arrivalPredecessors_iff, hσ]
          exact hjU
        have hne : σ.symm j ≠ r₀ := fun he ↦ hji (σ.symm.injective (he.trans hval.symm))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne)⟩
      have hinvW : ∀ r ∈ B, σ r ∈ W := fun r hrB ↦ by
        have hgt : r₀ < r := (Finset.mem_filter.mp hrB).2
        have hnU : σ r ∉ U := by
          rw [← hσ, mem_arrivalPredecessors_iff, σ.symm_apply_apply, hval]
          exact not_lt.mpr hgt.le
        have hne : σ r ≠ i := fun he ↦ ne_of_gt hgt (by rw [← hval, ← he, σ.symm_apply_apply])
        exact hmemW (σ r) hnU hne
      let eU : U ≃ A :=
        { toFun := fun x ↦ ⟨σ.symm x.val, hmapU x.val x.property⟩
          invFun := fun r ↦ ⟨σ r.val, hinvU r.val r.property⟩
          left_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.val)
          right_inv := fun r ↦ Subtype.ext (σ.symm_apply_apply r.val) }
      let eW : W ≃ B :=
        { toFun := fun x ↦ ⟨σ.symm x.val, hmapW x.val x.property⟩
          invFun := fun r ↦ ⟨σ r.val, hinvW r.val r.property⟩
          left_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.val)
          right_inv := fun r ↦ Subtype.ext (σ.symm_apply_apply r.val) }
      refine ⟨⟨eU, eW⟩, Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun j ↦ ?_))⟩
      by_cases hjU : j ∈ U
      · simp [mkPerm, eU, hjU]
      · by_cases hji : j = i
        · subst hji; simp [mkPerm, hiU, hval]
        · simp [mkPerm, eW, hjU, hji]
  let eUA : U ≃ A :=
    (U.orderIsoOfFin rfl).toEquiv.symm.trans (A.orderIsoOfFin hA_card).toEquiv
  let eWB : W ≃ B :=
    (W.orderIsoOfFin rfl).toEquiv.symm.trans
      (B.orderIsoOfFin (hB_card.trans hW_card.symm)).toEquiv
  let fibEquiv : fib ≃ Equiv.Perm U × Equiv.Perm W :=
    (Equiv.ofBijective mkPerm hbij).symm.trans
      (Equiv.prodCongr (Equiv.equivCongr (Equiv.refl U) eUA.symm)
        (Equiv.equivCongr (Equiv.refl W) eWB.symm))
  have hcard : Fintype.card fib =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivalPredecessors σ i = U)).card := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (Fintype.card_subtype (fun σ : Equiv.Perm (Fin n) ↦ arrivalPredecessors σ i = U))
  rw [← hcard, Fintype.card_congr fibEquiv, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hW_card]

private lemma shapleyValue_eq_sum_perm_fin {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue v i =
      ((Nat.factorial n : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          (v (insert i (arrivalPredecessors σ i)) - v (arrivalPredecessors σ i)) := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      arrivalPredecessors σ i ∈ (Finset.univ.erase i).powerset := fun σ _ ↦
    Finset.mem_powerset.mpr (arrivalPredecessors_subset_erase σ i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun σ ↦ v (insert i (arrivalPredecessors σ i)) - v (arrivalPredecessors σ i)),
    Finset.mul_sum, shapleyValue_def, Fintype.card_fin]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hconst : ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) ↦ arrivalPredecessors σ i = U),
        (v (insert i (arrivalPredecessors σ i)) - v (arrivalPredecessors σ i)) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivalPredecessors σ i = U),
        (v (insert i U) - v U) :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, card_fiber_arrivalPredecessors_fin i hU, nsmul_eq_mul,
    shapleyWeight_def, div_eq_inv_mul, mul_assoc]

/-- Sequential-arrival permutation formula for the Shapley value (Shapley 1953): averaging player
`i`'s marginal contribution `v (insert i (arrivalPredecessors σ i)) - v (arrivalPredecessors σ i)`
uniformly over all `|ι|!` arrival permutations `σ : Equiv.Perm ι` equals `shapleyValue v i`. -/
theorem shapleyValue_eq_sum_perm {ι : Type*} [Fintype ι] [LinearOrder ι]
    (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      ((Nat.factorial (Fintype.card ι) : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm ι,
          (v (insert i (arrivalPredecessors σ i)) - v (arrivalPredecessors σ i)) := by
  let subIso : (Finset.univ : Finset ι) ≃o ι :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  let e : Fin (Fintype.card ι) ≃o ι :=
    (Finset.univ.orderIsoOfFin (Finset.card_univ (α := ι))).trans subIso
  let v' : Finset (Fin (Fintype.card ι)) → ℝ := fun S ↦ v (S.map e.toEquiv.toEmbedding)
  have hcomp : shapleyValue v i = shapleyValue v' (e.symm i) := by
    have h := shapleyValue_comp_equiv e.toEquiv v (e.symm i)
    simpa only [v', OrderIso.coe_toEquiv, OrderIso.apply_symm_apply] using h.symm
  rw [hcomp, shapleyValue_eq_sum_perm_fin]
  congr 1
  refine Equiv.sum_comp (Equiv.permCongr e.toEquiv).symm
    (fun τ ↦ v' (insert (e.symm i) (arrivalPredecessors τ (e.symm i))) -
      v' (arrivalPredecessors τ (e.symm i))) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hpred : (arrivalPredecessors ((Equiv.permCongr e.toEquiv).symm σ) (e.symm i)).map
      e.toEquiv.toEmbedding = arrivalPredecessors σ i := by
    ext j
    simp only [Finset.mem_map, mem_arrivalPredecessors_iff, Equiv.coe_toEmbedding,
      OrderIso.coe_toEquiv]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hsymm1 : ((Equiv.permCongr e.toEquiv).symm σ).symm k = e.symm (σ.symm (e k)) := rfl
      have hsymm2 : ((Equiv.permCongr e.toEquiv).symm σ).symm (e.symm i) =
          e.symm (σ.symm (e (e.symm i))) := rfl
      rw [hsymm1, hsymm2, e.apply_symm_apply, OrderIso.lt_iff_lt] at hk
      exact hk
    · intro hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      change e.symm (σ.symm (e (e.symm j))) < e.symm (σ.symm (e (e.symm i)))
      rw [e.apply_symm_apply, e.apply_symm_apply, OrderIso.lt_iff_lt]
      exact hj
  have hins : (insert (e.symm i)
      (arrivalPredecessors ((Equiv.permCongr e.toEquiv).symm σ) (e.symm i))).map
        e.toEquiv.toEmbedding = insert i (arrivalPredecessors σ i) := by
    rw [Finset.map_insert, hpred]
    simp
  simp only [v', hins, hpred]

/-- The Shapley–Shubik power index (Shapley–Shubik 1954) of player `i` in a simple game `G`,
defined as the Shapley value of `G.toGame` at `i`. -/
noncomputable def SimpleGame.shapleyShubikIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) : ℝ :=
  shapleyValue G.toGame i

theorem SimpleGame.shapleyShubikIndex_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    G.shapleyShubikIndex i = shapleyValue G.toGame i := by
  rfl

/-- Nonnegativity of the Shapley–Shubik power index. -/
theorem SimpleGame.shapleyShubikIndex_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    0 ≤ G.shapleyShubikIndex i := by
  rw [shapleyShubikIndex_def, shapleyValue_def]
  refine Finset.sum_nonneg fun U _ ↦ mul_nonneg (shapleyWeight_nonneg _ _) ?_
  exact sub_nonneg.mpr (G.toGame_mono (Finset.subset_insert i U))

/-- Efficiency of the Shapley–Shubik power index: the power indices of all players sum to `1`. -/
theorem SimpleGame.sum_shapleyShubikIndex_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) :
    ∑ i : ι, G.shapleyShubikIndex i = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ G.shapleyShubikIndex_def i, sum_shapleyValue,
    G.toGame_univ, G.toGame_empty, sub_zero]

/-- Every player's Shapley–Shubik power index lies in `[0, 1]`. -/
theorem SimpleGame.shapleyShubikIndex_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) (i : ι) :
    G.shapleyShubikIndex i ≤ 1 := by
  rw [← G.sum_shapleyShubikIndex_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ G.shapleyShubikIndex_nonneg j) (Finset.mem_univ i)

/-- Pivotal-permutation counting formula for the Shapley–Shubik power index (Finset filter form):
`G.shapleyShubikIndex i` equals the fraction of arrival permutations `σ : Equiv.Perm ι` in which
`i` is pivotal to `arrivalPredecessors σ i`. -/
theorem SimpleGame.shapleyShubikIndex_eq_card_pivotal_div_factorial {ι : Type*} [Fintype ι]
    [LinearOrder ι] (G : SimpleGame ι) (i : ι)
    [DecidablePred fun σ : Equiv.Perm ι ↦ G.IsPivotal (arrivalPredecessors σ i) i] :
    G.shapleyShubikIndex i =
      ((Finset.univ.filter
        (fun σ : Equiv.Perm ι ↦ G.IsPivotal (arrivalPredecessors σ i) i)).card : ℝ) /
        (Nat.factorial (Fintype.card ι) : ℝ) := by
  rw [shapleyShubikIndex_def, shapleyValue_eq_sum_perm, div_eq_inv_mul]
  congr 1
  have hsum : (∑ σ : Equiv.Perm ι,
        (G.toGame (insert i (arrivalPredecessors σ i)) - G.toGame (arrivalPredecessors σ i))) =
      ∑ σ : Equiv.Perm ι,
        if G.IsPivotal (arrivalPredecessors σ i) i then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun σ _ ↦
      G.toGame_insert_sub_eq_ite_isPivotal (arrivalPredecessors σ i) i
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Pivotal-permutation counting formula for the Shapley–Shubik power index (`Set.ncard` form,
requiring no decidability hypothesis on `G.winning`). -/
theorem SimpleGame.shapleyShubikIndex_eq_ncard_pivotal_div_factorial {ι : Type*} [Fintype ι]
    [LinearOrder ι] (G : SimpleGame ι) (i : ι) :
    G.shapleyShubikIndex i =
      (({σ : Equiv.Perm ι | G.IsPivotal (arrivalPredecessors σ i) i}).ncard : ℝ) /
        (Nat.factorial (Fintype.card ι) : ℝ) := by
  classical
  let s : Finset (Equiv.Perm ι) :=
    Finset.univ.filter (fun σ : Equiv.Perm ι ↦ G.IsPivotal (arrivalPredecessors σ i) i)
  rw [G.shapleyShubikIndex_eq_card_pivotal_div_factorial i]
  have hset : ({σ : Equiv.Perm ι | G.IsPivotal (arrivalPredecessors σ i) i}) = (s : Set _) := by
    ext σ
    simp [s]
  rw [hset, Set.ncard_coe_finset]

end ArrivalAndShapleyShubik

/-! ### 4. Dictatorship and unanimity simple-game benchmarks -/

section Benchmarks

/-- The dictatorship simple game on `ι` with dictator `d : ι`, in which a coalition is winning
iff it contains `d`. -/
def SimpleGame.dictator {ι : Type*} [Fintype ι] (d : ι) : SimpleGame ι where
  winning := {S : Finset ι | d ∈ S}
  empty_notMem := by simp
  univ_mem := Finset.mem_univ d
  mono _ _ hST hd := hST hd

@[simp, grind =]
theorem SimpleGame.mem_dictator_iff {ι : Type*} [Fintype ι] {d : ι} {S : Finset ι} :
    S ∈ (SimpleGame.dictator d).winning ↔ d ∈ S := by
  rfl

/-- In `SimpleGame.dictator d`, the dictator `d` has Shapley–Shubik index `1` and every other
player has index `0`. -/
theorem SimpleGame.shapleyShubikIndex_dictator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d i : ι) :
    (SimpleGame.dictator d).shapleyShubikIndex i = if i = d then 1 else 0 := by
  have hgame : (SimpleGame.dictator d).toGame = unanimityGame {d} := by
    ext S
    by_cases hd : d ∈ S <;> simp [unanimityGame_apply, hd]
  rw [shapleyShubikIndex_def, hgame, shapleyValue_unanimityGame]
  simp

/-- The unanimity simple game associated with a nonempty coalition `T : Finset ι`, in which `S` is
winning iff `T ⊆ S`. -/
def SimpleGame.unanimity {ι : Type*} [Fintype ι] {T : Finset ι} (hT : T.Nonempty) :
    SimpleGame ι where
  winning := {S : Finset ι | T ⊆ S}
  empty_notMem := by simp [Finset.subset_empty, hT.ne_empty]
  univ_mem := Finset.subset_univ T
  mono _ _ hST hTS := hTS.trans hST

@[simp, grind =]
theorem SimpleGame.mem_unanimity_iff {ι : Type*} [Fintype ι] {T : Finset ι} {hT : T.Nonempty}
    {S : Finset ι} :
    S ∈ (SimpleGame.unanimity hT).winning ↔ T ⊆ S := by
  rfl

/-- Characteristic game of `SimpleGame.unanimity hT` coincides with `unanimityGame T`. -/
theorem SimpleGame.toGame_unanimity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} (hT : T.Nonempty) :
    (SimpleGame.unanimity hT).toGame = unanimityGame T := by
  ext S
  by_cases hTS : T ⊆ S <;> simp [unanimityGame_apply, hTS]

/-- In `SimpleGame.unanimity hT`, members of `T` receive Shapley–Shubik power index `1 / |T|` and
outsiders receive `0`. -/
theorem SimpleGame.shapleyShubikIndex_unanimity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} (hT : T.Nonempty) (i : ι) :
    (SimpleGame.unanimity hT).shapleyShubikIndex i = if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  rw [shapleyShubikIndex_def, toGame_unanimity, shapleyValue_unanimityGame]

/-- Concrete separation on `Fin 2`: the Shapley–Shubik index profile of `SimpleGame.dictator 0`
differs from that of the grand-coalition unanimity simple game. -/
theorem SimpleGame.shapleyShubikIndex_dictator_ne_unanimity_fin_two :
    (SimpleGame.dictator (0 : Fin 2)).shapleyShubikIndex ≠
      (SimpleGame.unanimity (Finset.univ_nonempty (α := Fin 2))).shapleyShubikIndex := by
  intro hEq
  have h0 := congrFun hEq 0
  rw [shapleyShubikIndex_dictator, shapleyShubikIndex_unanimity] at h0
  norm_num at h0

end Benchmarks

end GameTheory.Coalition
