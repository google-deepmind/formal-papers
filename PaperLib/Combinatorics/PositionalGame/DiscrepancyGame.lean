module

public import PaperLib.Combinatorics.PositionalGame.MakerBreaker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Positional Discrepancy Games

The Alon–Krivelevich–Spencer–Szabó (2005) positional discrepancy game on a finite board
$B \subseteq X$ with indexed edge family $e : \iota \to \mathcal{P}(X)$ and target tolerances
$b : \iota \to \mathbb{R}$. Balancer (claiming $P$) and Unbalancer (claiming $N$) alternately claim
unclaimed vertices of $B \setminus (P \cup N)$, starting with Balancer. Balancer wins the
two-sided game if $\lvert \lvert P \cap e_i \rvert - \lvert N \cap e_i \rvert \rvert \le b_i$ for
all $i$, and wins the one-sided lower game if
$\lvert N \cap e_i \rvert - \lvert P \cap e_i \rvert \le b_i$ for all $i$.

## Main declarations

- **Game API & invariants**: `Combinatorics.discrepancy`, `Combinatorics.BalancerWinsFrom`,
  `Combinatorics.BalancerWins`, `Combinatorics.BalancerLowerWinsFrom`,
  `Combinatorics.BalancerLowerWins`, `Combinatorics.balancerWins_of_invariant`,
  `Combinatorics.balancerLowerWins_of_invariant` (plus `*From_of_invariant`, `discrepancy_*`).
- **Bridges**: `Combinatorics.BalancerLowerWinsFrom.exists_partition_of_makerWinsAfterBreaker`,
  `Combinatorics.BalancerLowerWins.not_makerWinsAfterBreaker`,
  `Combinatorics.BalancerLowerWinsFrom.exists_full_partition_of_strategy`.
- **AKSS05 bounds & witnesses**: `Combinatorics.balancerLowerWins_of_sum_exp_le_one`,
  `Combinatorics.balancerWins_of_sum_exp_le_half`,
  `Combinatorics.balancerWins_of_sqrt_two_mul_log_le`,
  `Combinatorics.balancerWins_hypergraph_of_sum_exp_le_half`, and `Fin 3`/`Fin 4` witnesses.

## References

* Zhong Huang, Yusuke Kobayashi, Yaping Mao, Bo Ning, Xiumin Wang, *On the two problems in
  Ramsey achievement games*, arXiv:2408.01479 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Discrepancy Function and Basic API -/

section DiscrepancyFunction

variable {X : Type*} [DecidableEq X]

/-- The signed **discrepancy** of stone sets `(P, N)` on an edge `e : Finset X`,
defined as `((P ∩ e).card : ℝ) - ((N ∩ e).card : ℝ)`. -/
noncomputable def discrepancy (P N e : Finset X) : ℝ :=
  ((P ∩ e).card : ℝ) - ((N ∩ e).card : ℝ)

/-- Definitional unfolding of `Combinatorics.discrepancy`. -/
lemma discrepancy_def (P N e : Finset X) :
    discrepancy P N e = ((P ∩ e).card : ℝ) - ((N ∩ e).card : ℝ) := by rw [discrepancy]

/-- Discrepancy when the first player holds no vertices. -/
@[simp]
lemma discrepancy_empty_left (N e : Finset X) :
    discrepancy ∅ N e = -((N ∩ e).card : ℝ) := by simp [discrepancy]

/-- Discrepancy when the second player holds no vertices. -/
@[simp]
lemma discrepancy_empty_right (P e : Finset X) :
    discrepancy P ∅ e = ((P ∩ e).card : ℝ) := by simp [discrepancy]

/-- Discrepancy vanishes when both players hold the same set. -/
@[simp]
lemma discrepancy_self (P e : Finset X) : discrepancy P P e = 0 := by simp [discrepancy]

/-- Swapping the two players negates `Combinatorics.discrepancy`. -/
lemma discrepancy_swap (P N e : Finset X) :
    discrepancy N P e = -discrepancy P N e := by simp [discrepancy]

/-- Adding an edge vertex not already in `P` increases `discrepancy P N e` by `1`. -/
lemma discrepancy_insert_left_of_mem {P N e : Finset X} {u : X} (huP : u ∉ P) (hue : u ∈ e) :
    discrepancy (insert u P) N e = discrepancy P N e + 1 := by
  have hI : insert u P ∩ e = insert u (P ∩ e) := by ext x; aesop
  have huI : u ∉ P ∩ e := fun h ↦ huP (Finset.mem_inter.mp h).1
  simp only [discrepancy, hI, Finset.card_insert_of_notMem huI, Nat.cast_add, Nat.cast_one]; ring

/-- Adding a non-edge vertex to `P` leaves `discrepancy P N e` unchanged. -/
lemma discrepancy_insert_left_of_notMem {P N e : Finset X} {u : X} (hue : u ∉ e) :
    discrepancy (insert u P) N e = discrepancy P N e := by
  simp [discrepancy, show insert u P ∩ e = P ∩ e by ext x; aesop]

/-- Adding an edge vertex not already in `N` decreases `discrepancy P N e` by `1`. -/
lemma discrepancy_insert_right_of_mem {P N e : Finset X} {v : X} (hvN : v ∉ N) (hve : v ∈ e) :
    discrepancy P (insert v N) e = discrepancy P N e - 1 := by
  rw [← neg_inj, ← discrepancy_swap, discrepancy_insert_left_of_mem hvN hve, discrepancy_swap]; ring

/-- Adding a non-edge vertex to `N` leaves `discrepancy P N e` unchanged. -/
lemma discrepancy_insert_right_of_notMem {P N e : Finset X} {v : X} (hve : v ∉ e) :
    discrepancy P (insert v N) e = discrepancy P N e := by
  rw [← neg_inj, ← discrepancy_swap, discrepancy_insert_left_of_notMem hve, discrepancy_swap]

/-- The absolute discrepancy on an edge `e` is always bounded above by `e.card`. -/
lemma abs_discrepancy_le {P N e : Finset X} : |discrepancy P N e| ≤ (e.card : ℝ) := by
  have hLe (S : Finset X) : ((S ∩ e).card : ℝ) ≤ e.card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have hP := hLe P; have hN := hLe N; rw [discrepancy, abs_le]
  constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (P ∩ e).card),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ (N ∩ e).card)]

end DiscrepancyFunction

/-! ### 2. Positional Discrepancy Game Predicates and Invariants -/

section GamePredicates

variable {X : Type*} [DecidableEq X] {ι : Type*}

/-- Balancer (holding `P`, moving first against Unbalancer's `N` on board `B`) can force the
two-sided discrepancy bound `|discrepancy P N (e i)| ≤ b i` for all `i : ι` by the end of play. -/
inductive BalancerWinsFrom (B : Finset X) (e : ι → Finset X) (b : ι → ℝ) :
    Finset X → Finset X → Prop where
  /-- Terminal board: no unclaimed vertices remain and every two-sided discrepancy bound holds. -/
  | empty {P N : Finset X} (hEmpty : B \ (P ∪ N) = ∅)
      (hBound : ∀ i, |discrepancy P N (e i)| ≤ b i) : BalancerWinsFrom B e b P N
  /-- Balancer claims `u ∈ B \ (P ∪ N)`; if that fills the board then every bound holds, and
  otherwise for every Unbalancer reply `v` Balancer wins from `(insert u P, insert v N)`. -/
  | step {P N : Finset X} (u : X) (hu : u ∈ B \ (P ∪ N))
      (hLast : B \ (insert u P ∪ N) = ∅ → ∀ i, |discrepancy (insert u P) N (e i)| ≤ b i)
      (hNext : ∀ v ∈ B \ (insert u P ∪ N), BalancerWinsFrom B e b (insert u P) (insert v N)) :
      BalancerWinsFrom B e b P N

/-- Balancer (moving first from `(∅, ∅)` on board `B`) can force the two-sided discrepancy bound
`|discrepancy P N (e i)| ≤ b i` for all `i : ι`. -/
def BalancerWins (B : Finset X) (e : ι → Finset X) (b : ι → ℝ) : Prop :=
  BalancerWinsFrom B e b ∅ ∅

/-- Definitional unfolding of `Combinatorics.BalancerWins`. -/
lemma balancerWins_def (B : Finset X) (e : ι → Finset X) (b : ι → ℝ) :
    BalancerWins B e b ↔ BalancerWinsFrom B e b ∅ ∅ := by rw [BalancerWins]

/-- Unfolding characterization of `Combinatorics.BalancerWinsFrom`. -/
lemma balancerWinsFrom_iff {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {P N : Finset X} :
    BalancerWinsFrom B e b P N ↔
      (B \ (P ∪ N) = ∅ ∧ ∀ i, |discrepancy P N (e i)| ≤ b i) ∨
      ∃ u ∈ B \ (P ∪ N),
        (B \ (insert u P ∪ N) = ∅ ∧ ∀ i, |discrepancy (insert u P) N (e i)| ≤ b i) ∨
        ((B \ (insert u P ∪ N)).Nonempty ∧
          ∀ v ∈ B \ (insert u P ∪ N), BalancerWinsFrom B e b (insert u P) (insert v N)) :=
  ⟨fun | .empty hE hB => Or.inl ⟨hE, hB⟩
       | .step u hu hL hN => (B \ (insert u P ∪ N)).eq_empty_or_nonempty.elim
           (fun hE ↦ Or.inr ⟨u, hu, Or.inl ⟨hE, hL hE⟩⟩)
           (fun hne ↦ Or.inr ⟨u, hu, Or.inr ⟨hne, hN⟩⟩),
   fun | Or.inl ⟨hE, hB⟩ => .empty hE hB
       | Or.inr ⟨u, hu, Or.inl ⟨hE, hB⟩⟩ =>
           .step u hu (fun _ ↦ hB) fun v hv ↦ absurd (hE ▸ hv) (Finset.notMem_empty v)
       | Or.inr ⟨u, hu, Or.inr ⟨hne, hN⟩⟩ => .step u hu (fun hE ↦ absurd hE hne.ne_empty) hN⟩

/-- On an empty board, `BalancerWinsFrom` holds iff all target discrepancy bounds already hold. -/
lemma balancerWinsFrom_empty_board_iff (e : ι → Finset X) (b : ι → ℝ) (P N : Finset X) :
    BalancerWinsFrom (∅ : Finset X) e b P N ↔ ∀ i, |discrepancy P N (e i)| ≤ b i :=
  ⟨fun | .empty _ hB => hB | .step _ hu _ _ => by simp at hu, .empty (by simp)⟩

/-- On an empty board, `BalancerWins` holds iff all target bounds are nonnegative. -/
lemma balancerWins_empty_board_iff (e : ι → Finset X) (b : ι → ℝ) :
    BalancerWins (∅ : Finset X) e b ↔ ∀ i, 0 ≤ b i := by
  simp [balancerWins_def, balancerWinsFrom_empty_board_iff]

/-- Balancer (holding `P`, moving first against Unbalancer's `N` on board `B`) can force the
one-sided discrepancy bound `discrepancy N P (e i) ≤ b i` for all `i : ι` by the end of play. -/
inductive BalancerLowerWinsFrom (B : Finset X) (e : ι → Finset X) (b : ι → ℝ) :
    Finset X → Finset X → Prop where
  /-- Terminal board: no unclaimed vertices remain and every one-sided discrepancy bound holds. -/
  | empty {P N : Finset X} (hEmpty : B \ (P ∪ N) = ∅)
      (hBound : ∀ i, discrepancy N P (e i) ≤ b i) : BalancerLowerWinsFrom B e b P N
  /-- Balancer claims `u ∈ B \ (P ∪ N)`; if that fills the board then every one-sided bound
  holds, and otherwise for every reply `v` Balancer wins from `(insert u P, insert v N)`. -/
  | step {P N : Finset X} (u : X) (hu : u ∈ B \ (P ∪ N))
      (hLast : B \ (insert u P ∪ N) = ∅ → ∀ i, discrepancy N (insert u P) (e i) ≤ b i)
      (hNext : ∀ v ∈ B \ (insert u P ∪ N),
        BalancerLowerWinsFrom B e b (insert u P) (insert v N)) :
      BalancerLowerWinsFrom B e b P N

/-- Balancer (moving first from `(∅, ∅)` on board `B`) can force the one-sided discrepancy bound
`discrepancy N P (e i) ≤ b i` for all `i : ι`. -/
def BalancerLowerWins (B : Finset X) (e : ι → Finset X) (b : ι → ℝ) : Prop :=
  BalancerLowerWinsFrom B e b ∅ ∅

/-- Definitional unfolding of `Combinatorics.BalancerLowerWins`. -/
lemma balancerLowerWins_def (B : Finset X) (e : ι → Finset X) (b : ι → ℝ) :
    BalancerLowerWins B e b ↔ BalancerLowerWinsFrom B e b ∅ ∅ := by rw [BalancerLowerWins]

/-- Unfolding characterization of `Combinatorics.BalancerLowerWinsFrom`. -/
lemma balancerLowerWinsFrom_iff {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {P N : Finset X} :
    BalancerLowerWinsFrom B e b P N ↔
      (B \ (P ∪ N) = ∅ ∧ ∀ i, discrepancy N P (e i) ≤ b i) ∨
      ∃ u ∈ B \ (P ∪ N),
        (B \ (insert u P ∪ N) = ∅ ∧ ∀ i, discrepancy N (insert u P) (e i) ≤ b i) ∨
        ((B \ (insert u P ∪ N)).Nonempty ∧
          ∀ v ∈ B \ (insert u P ∪ N), BalancerLowerWinsFrom B e b (insert u P) (insert v N)) :=
  ⟨fun | .empty hE hB => Or.inl ⟨hE, hB⟩
       | .step u hu hL hN => (B \ (insert u P ∪ N)).eq_empty_or_nonempty.elim
           (fun hE ↦ Or.inr ⟨u, hu, Or.inl ⟨hE, hL hE⟩⟩)
           (fun hne ↦ Or.inr ⟨u, hu, Or.inr ⟨hne, hN⟩⟩),
   fun | Or.inl ⟨hE, hB⟩ => .empty hE hB
       | Or.inr ⟨u, hu, Or.inl ⟨hE, hB⟩⟩ =>
           .step u hu (fun _ ↦ hB) fun v hv ↦ absurd (hE ▸ hv) (Finset.notMem_empty v)
       | Or.inr ⟨u, hu, Or.inr ⟨hne, hN⟩⟩ => .step u hu (fun hE ↦ absurd hE hne.ne_empty) hN⟩

/-- On an empty board, `BalancerLowerWinsFrom` holds iff all one-sided bounds already hold. -/
lemma balancerLowerWinsFrom_empty_board_iff (e : ι → Finset X) (b : ι → ℝ) (P N : Finset X) :
    BalancerLowerWinsFrom (∅ : Finset X) e b P N ↔ ∀ i, discrepancy N P (e i) ≤ b i :=
  ⟨fun | .empty _ hB => hB | .step _ hu _ _ => by simp at hu, .empty (by simp)⟩

/-- On an empty board, `BalancerLowerWins` holds iff all target bounds are nonnegative. -/
lemma balancerLowerWins_empty_board_iff (e : ι → Finset X) (b : ι → ℝ) :
    BalancerLowerWins (∅ : Finset X) e b ↔ ∀ i, 0 ≤ b i := by
  simp [balancerLowerWins_def, balancerLowerWinsFrom_empty_board_iff]

/-- A two-sided winning strategy from `(P, N)` yields a one-sided winning strategy from `(P, N)`. -/
theorem BalancerWinsFrom.to_balancerLowerWinsFrom {B : Finset X} {e : ι → Finset X}
    {b : ι → ℝ} {P N : Finset X} (h : BalancerWinsFrom B e b P N) :
    BalancerLowerWinsFrom B e b P N := by
  induction h with
  | empty hE hB =>
    exact .empty hE fun i ↦ by rw [discrepancy_swap]; exact (neg_le_abs _).trans (hB i)
  | step u hu hL _ ih =>
    exact .step u hu (fun hE i ↦ by rw [discrepancy_swap]; exact (neg_le_abs _).trans (hL hE i)) ih

/-- A two-sided winning strategy from `(∅, ∅)` yields a one-sided winning strategy. -/
theorem BalancerWins.to_balancerLowerWins {B : Finset X} {e : ι → Finset X} {b : ι → ℝ}
    (h : BalancerWins B e b) : BalancerLowerWins B e b :=
  BalancerWinsFrom.to_balancerLowerWinsFrom h

private lemma card_sdiff_two_step_lt {B P N : Finset X} {u v : X} (hu : u ∈ B \ (P ∪ N)) :
    (B \ (insert u P ∪ insert v N)).card < (B \ (P ∪ N)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ by simpa using hSub hu⟩
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto

private lemma insert_disjoint_of_sdiff {B P N : Finset X} (hP : P ⊆ B) (hN : N ⊆ B)
    (hDisj : Disjoint P N) {u : X} (hu : u ∈ B \ (P ∪ N)) :
    insert u P ⊆ B ∧ N ⊆ B ∧ Disjoint (insert u P) N :=
  have huM := Finset.mem_sdiff.mp hu
  ⟨Finset.insert_subset_iff.mpr ⟨huM.1, hP⟩, hN,
    Finset.disjoint_insert_left.mpr ⟨fun h ↦ huM.2 (Finset.mem_union_right _ h), hDisj⟩⟩

private lemma two_step_invariants {B P N : Finset X} (hP : P ⊆ B) (hN : N ⊆ B)
    (hDisj : Disjoint P N) {u v : X} (hu : u ∈ B \ (P ∪ N)) (hv : v ∈ B \ (insert u P ∪ N)) :
    insert u P ⊆ B ∧ insert v N ⊆ B ∧ Disjoint (insert u P) (insert v N) :=
  let ⟨hP', _, hD'⟩ := insert_disjoint_of_sdiff hP hN hDisj hu
  have hvM := Finset.mem_sdiff.mp hv
  ⟨hP', Finset.insert_subset_iff.mpr ⟨hvM.1, hN⟩,
    Finset.disjoint_insert_right.mpr ⟨fun h ↦ hvM.2 (Finset.mem_union_left _ h), hD'⟩⟩

private lemma game_of_invariant (B : Finset X) (G Inv T : Finset X → Finset X → Prop)
    (hBase : ∀ P N, B \ (P ∪ N) = ∅ → T P N → G P N)
    (hStepG : ∀ P N u, u ∈ B \ (P ∪ N) → (B \ (insert u P ∪ N) = ∅ → T (insert u P) N) →
      (∀ v ∈ B \ (insert u P ∪ N), G (insert u P) (insert v N)) → G P N)
    (hDone : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → B \ (P ∪ N) = ∅ → Inv P N → T P N)
    (hStep : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → (B \ (P ∪ N)).Nonempty → Inv P N →
      ∃ u ∈ B \ (P ∪ N), (B \ (insert u P ∪ N) = ∅ ∧ T (insert u P) N) ∨
        ((B \ (insert u P ∪ N)).Nonempty ∧
          ∀ v ∈ B \ (insert u P ∪ N), Inv (insert u P) (insert v N))) :
    ∀ {P N : Finset X}, P ⊆ B → N ⊆ B → Disjoint P N → Inv P N → G P N := by
  intro P N hP hN hDisj hInv
  induction hCard : (B \ (P ∪ N)).card using Nat.strong_induction_on generalizing P N with
  | ind n ih =>
    rcases (B \ (P ∪ N)).eq_empty_or_nonempty with hEmp | hne
    · exact hBase P N hEmp (hDone P N hP hN hDisj hEmp hInv)
    · obtain ⟨u, hu, ⟨hEmp', hT'⟩ | ⟨hne', hNextInv⟩⟩ := hStep P N hP hN hDisj hne hInv
      · exact hStepG P N u hu (fun _ ↦ hT') fun v hv ↦ absurd (hEmp' ▸ hv) (Finset.notMem_empty v)
      · refine hStepG P N u hu (fun hEmp' ↦ absurd hEmp' hne'.ne_empty) fun v hv ↦ ?_
        obtain ⟨hP', hN', hDisj'⟩ := two_step_invariants hP hN hDisj hu hv
        exact ih _ (hCard ▸ card_sdiff_two_step_lt hu) hP' hN' hDisj' (hNextInv v hv) rfl

/-- **Invariant principle for `Combinatorics.BalancerWinsFrom`**: any invariant `Inv P N` on
disjoint board subsets `(P, N)` yielding the discrepancy bound on a full board and a reply-safe
move `u` when unclaimed elements remain induces a two-sided winning strategy. -/
theorem balancerWinsFrom_of_invariant (B : Finset X) (e : ι → Finset X) (b : ι → ℝ)
    (Inv : Finset X → Finset X → Prop)
    (hDone : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → B \ (P ∪ N) = ∅ → Inv P N →
      ∀ i, |discrepancy P N (e i)| ≤ b i)
    (hStep : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → (B \ (P ∪ N)).Nonempty → Inv P N →
      ∃ u ∈ B \ (P ∪ N),
        (B \ (insert u P ∪ N) = ∅ ∧ ∀ i, |discrepancy (insert u P) N (e i)| ≤ b i) ∨
        ((B \ (insert u P ∪ N)).Nonempty ∧
          ∀ v ∈ B \ (insert u P ∪ N), Inv (insert u P) (insert v N))) :
    ∀ {P N : Finset X}, P ⊆ B → N ⊆ B → Disjoint P N → Inv P N → BalancerWinsFrom B e b P N :=
  game_of_invariant B (BalancerWinsFrom B e b) Inv (fun P N ↦ ∀ i, |discrepancy P N (e i)| ≤ b i)
    (fun _ _ ↦ BalancerWinsFrom.empty) (fun _ _ ↦ BalancerWinsFrom.step) hDone hStep

/-- **Invariant principle for `Combinatorics.BalancerWins`** starting from `(∅, ∅)`. -/
theorem balancerWins_of_invariant (B : Finset X) (e : ι → Finset X) (b : ι → ℝ)
    (Inv : Finset X → Finset X → Prop) (hInit : Inv ∅ ∅)
    (hDone : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → B \ (P ∪ N) = ∅ → Inv P N →
      ∀ i, |discrepancy P N (e i)| ≤ b i)
    (hStep : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → (B \ (P ∪ N)).Nonempty → Inv P N →
      ∃ u ∈ B \ (P ∪ N),
        (B \ (insert u P ∪ N) = ∅ ∧ ∀ i, |discrepancy (insert u P) N (e i)| ≤ b i) ∨
        ((B \ (insert u P ∪ N)).Nonempty ∧
          ∀ v ∈ B \ (insert u P ∪ N), Inv (insert u P) (insert v N))) :
    BalancerWins B e b :=
  balancerWinsFrom_of_invariant B e b Inv hDone hStep
    (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _) hInit

/-- **Invariant principle for `Combinatorics.BalancerLowerWinsFrom`**: one-sided analogue of
`Combinatorics.balancerWinsFrom_of_invariant`. -/
theorem balancerLowerWinsFrom_of_invariant (B : Finset X) (e : ι → Finset X) (b : ι → ℝ)
    (Inv : Finset X → Finset X → Prop)
    (hDone : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → B \ (P ∪ N) = ∅ → Inv P N →
      ∀ i, discrepancy N P (e i) ≤ b i)
    (hStep : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → (B \ (P ∪ N)).Nonempty → Inv P N →
      ∃ u ∈ B \ (P ∪ N),
        (B \ (insert u P ∪ N) = ∅ ∧ ∀ i, discrepancy N (insert u P) (e i) ≤ b i) ∨
        ((B \ (insert u P ∪ N)).Nonempty ∧
          ∀ v ∈ B \ (insert u P ∪ N), Inv (insert u P) (insert v N))) :
    ∀ {P N : Finset X}, P ⊆ B → N ⊆ B → Disjoint P N → Inv P N →
      BalancerLowerWinsFrom B e b P N :=
  game_of_invariant B (BalancerLowerWinsFrom B e b) Inv
    (fun P N ↦ ∀ i, discrepancy N P (e i) ≤ b i)
    (fun _ _ ↦ BalancerLowerWinsFrom.empty) (fun _ _ ↦ BalancerLowerWinsFrom.step) hDone hStep

/-- **Invariant principle for `Combinatorics.BalancerLowerWins`** starting from `(∅, ∅)`. -/
theorem balancerLowerWins_of_invariant (B : Finset X) (e : ι → Finset X) (b : ι → ℝ)
    (Inv : Finset X → Finset X → Prop) (hInit : Inv ∅ ∅)
    (hDone : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → B \ (P ∪ N) = ∅ → Inv P N →
      ∀ i, discrepancy N P (e i) ≤ b i)
    (hStep : ∀ P N, P ⊆ B → N ⊆ B → Disjoint P N → (B \ (P ∪ N)).Nonempty → Inv P N →
      ∃ u ∈ B \ (P ∪ N),
        (B \ (insert u P ∪ N) = ∅ ∧ ∀ i, discrepancy N (insert u P) (e i) ≤ b i) ∨
        ((B \ (insert u P ∪ N)).Nonempty ∧
          ∀ v ∈ B \ (insert u P ∪ N), Inv (insert u P) (insert v N))) :
    BalancerLowerWins B e b :=
  balancerLowerWinsFrom_of_invariant B e b Inv hDone hStep
    (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _) hInit

end GamePredicates

/-! ### 3. Opponent-Obstruction Bridges -/

section ObstructionBridge

variable {X : Type*} [DecidableEq X] {ι : Type*}

private lemma sdiff_eq_of_partition {B P N : Finset X} (hP : P ⊆ B) (hDisj : Disjoint P N)
    (hEmpty : B \ (P ∪ N) = ∅) : B \ N = P := by
  ext x; simp only [Finset.mem_sdiff]
  refine ⟨fun ⟨hxB, hxN⟩ ↦ by_contra fun hxP ↦
    Finset.notMem_empty x (hEmpty ▸ by simp [hxB, hxP, hxN]),
    fun hxP ↦ ⟨hP hxP, Finset.disjoint_left.mp hDisj hxP⟩⟩

/-- **Maker–Breaker obstruction bridge**: if Balancer has a one-sided winning strategy from
`(P, N)` and Maker (playing Unbalancer `N` second against Balancer `P`) has a winning strategy
for an upward-closed family `ℱ` from `(N, P)`, then there exists a full board subset `S ⊆ B` in
`ℱ` satisfying `discrepancy S (B \ S) (e i) ≤ b i` for every `i`. -/
theorem BalancerLowerWinsFrom.exists_partition_of_makerWinsAfterBreaker
    {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {k : ℕ} {P N : Finset X}
    (hP : P ⊆ B) (hN : N ⊆ B) (hDisj : Disjoint P N)
    (hBal : BalancerLowerWinsFrom B e b P N)
    (hMaker : MakerWinsAfterBreaker B ℱ k N P) :
    ∃ S ⊆ B, S ∈ ℱ ∧ ∀ i, discrepancy S (B \ S) (e i) ≤ b i := by
  induction hBal generalizing k with
  | @empty P N hEmpty hBound =>
    have hBN := sdiff_eq_of_partition hP hDisj hEmpty
    cases hMaker with
    | done hNℱ => exact ⟨N, hN, hNℱ, fun i ↦ by simpa [hBN] using hBound i⟩
    | step hne _ =>
      rw [Finset.union_comm, hEmpty] at hne; exact False.elim (Finset.not_nonempty_empty hne)
  | @step P N u hu hLast _ ih =>
    obtain ⟨hP', _, hDisj'⟩ := insert_disjoint_of_sdiff hP hN hDisj hu
    have hu' : u ∈ B \ (N ∪ P) := by rwa [Finset.union_comm]
    have hNWin (hNℱ : N ∈ ℱ) : ∃ S ⊆ B, S ∈ ℱ ∧ ∀ i, discrepancy S (B \ S) (e i) ≤ b i := by
      rcases (B \ (insert u P ∪ N)).eq_empty_or_nonempty with hEmp' | ⟨v₀, hv₀⟩
      · exact ⟨N, hN, hNℱ, fun i ↦ by
          simpa [sdiff_eq_of_partition hP' hDisj' hEmp'] using hLast hEmp' i⟩
      · obtain ⟨hP'', hN'', hDisj''⟩ := two_step_invariants hP hN hDisj hu hv₀
        exact ih v₀ hv₀ hP'' hN'' hDisj''
          (MakerWinsAfterBreaker.done (k := 0) (hℱ (Finset.subset_insert v₀ N) hNℱ))
    cases hMaker with
    | done hNℱ => exact hNWin hNℱ
    | step _ hNextMaker => cases hNextMaker u hu' with
      | done hNℱ => exact hNWin hNℱ
      | step v hv hAfter =>
        have hv' : v ∈ B \ (insert u P ∪ N) := by rwa [Finset.union_comm]
        obtain ⟨hP'', hN'', hDisj''⟩ := two_step_invariants hP hN hDisj hu hv'
        exact ih v hv' hP'' hN'' hDisj'' hAfter

/-- **Contrapositive Maker–Breaker obstruction**: if Balancer has a one-sided winning strategy
`BalancerLowerWins B e b` and every `S ⊆ B` in an upward-closed family `ℱ` violates at least one
bound `b i < discrepancy S (B \ S) (e i)`, then Maker cannot win the Breaker-start game
`MakerWinsAfterBreaker B ℱ k ∅ ∅` in any number of moves `k`. -/
theorem BalancerLowerWins.not_makerWinsAfterBreaker
    {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {ℱ : Set (Finset X)}
    (hBal : BalancerLowerWins B e b) (hℱ : IsUpperSet ℱ)
    (hExceed : ∀ S ⊆ B, S ∈ ℱ → ∃ i, b i < discrepancy S (B \ S) (e i)) (k : ℕ) :
    ¬ MakerWinsAfterBreaker B ℱ k ∅ ∅ := by
  intro hMaker
  obtain ⟨S, hSB, hSℱ, hLe⟩ := hBal.exists_partition_of_makerWinsAfterBreaker
    hℱ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _) hMaker
  obtain ⟨i, hi⟩ := hExceed S hSB hSℱ; exact hi.not_ge (hLe i)

/-- **Strategy-reply partition witness**: given any legal Unbalancer move-selection rule `reply`
from `(P', N')`, any `BalancerLowerWinsFrom B e b P N` yields a full partition `(B \ S, S)` of
`B` extending `(P, N)` (with `N ⊆ S` and `Disjoint P S`) satisfying
`discrepancy S (B \ S) (e i) ≤ b i` for every `i`. -/
theorem BalancerLowerWinsFrom.exists_full_partition_of_strategy
    {B : Finset X} {e : ι → Finset X} {b : ι → ℝ}
    (reply : Finset X → Finset X → X)
    (hReply : ∀ P' N', P' ⊆ B → N' ⊆ B → Disjoint P' N' →
      (B \ (P' ∪ N')).Nonempty → reply P' N' ∈ B \ (P' ∪ N'))
    {P N : Finset X} (hP : P ⊆ B) (hN : N ⊆ B) (hDisj : Disjoint P N)
    (hBal : BalancerLowerWinsFrom B e b P N) :
    ∃ S ⊆ B, N ⊆ S ∧ Disjoint P S ∧ ∀ i, discrepancy S (B \ S) (e i) ≤ b i := by
  induction hBal with
  | @empty P N hEmpty hBound =>
    exact ⟨N, hN, subset_rfl, hDisj, fun i ↦ by
      simpa [sdiff_eq_of_partition hP hDisj hEmpty] using hBound i⟩
  | @step P N u hu hLast _ ih =>
    obtain ⟨hP', _, hDisj'⟩ := insert_disjoint_of_sdiff hP hN hDisj hu
    rcases (B \ (insert u P ∪ N)).eq_empty_or_nonempty with hEmpty' | hne'
    · exact ⟨N, hN, subset_rfl, hDisj, fun i ↦ by
        simpa [sdiff_eq_of_partition hP' hDisj' hEmpty'] using hLast hEmpty' i⟩
    · have hv := hReply (insert u P) N hP' hN hDisj' hne'
      obtain ⟨hP'', hN'', hDisj''⟩ := two_step_invariants hP hN hDisj hu hv
      obtain ⟨S, hSB, hNS, hDisjS, hBoundS⟩ := ih _ hv hP'' hN'' hDisj''
      exact ⟨S, hSB, (Finset.subset_insert _ N).trans hNS,
        Finset.disjoint_of_subset_left (Finset.subset_insert u P) hDisjS, hBoundS⟩

end ObstructionBridge

/-! ### 4. Alon–Krivelevich–Spencer–Szabó Hyperbolic-Cosine Potential Method -/

section PotentialMethod

variable {X : Type*} [DecidableEq X] {ι : Type*}

private noncomputable def akssLambda (B : Finset X) (e : ι → Finset X) (b : ι → ℝ) (i : ι) :
    ℝ := b i / ((e i ∩ B).card : ℝ)

private noncomputable def akssWeight (B : Finset X) (e : ι → Finset X) (b : ι → ℝ)
    (P N : Finset X) (i : ι) : ℝ :=
  Real.exp (akssLambda B e b i * (discrepancy P N (e i) - b i)) *
    (Real.cosh (akssLambda B e b i)) ^ (e i ∩ (B \ (P ∪ N))).card

private lemma akssWeight_nonneg (B : Finset X) (e : ι → Finset X) (b : ι → ℝ)
    (P N : Finset X) (i : ι) : 0 ≤ akssWeight B e b P N i :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.cosh_pos _).le _)

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_nonneg ?_ (Real.cosh_pos x).le
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

private lemma akssLambda_pos {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {i : ι}
    (hNe : (e i ∩ B).Nonempty) (hb : 0 < b i) : 0 < akssLambda B e b i :=
  div_pos hb (Nat.cast_pos.mpr hNe.card_pos)

private lemma card_inter_sdiff_insert_left {B P N e : Finset X} {u : X} (hu : u ∈ B \ (P ∪ N)) :
    (e ∩ (B \ (P ∪ N))).card =
      (e ∩ (B \ (insert u P ∪ N))).card + if u ∈ e then 1 else 0 := by
  have hEq : e ∩ (B \ (insert u P ∪ N)) = (e ∩ (B \ (P ∪ N))).erase u := by ext x; aesop
  rw [hEq]; by_cases hue : u ∈ e
  · simp [hue, Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hue, hu⟩)]
  · simp [hue, show u ∉ e ∩ (B \ (P ∪ N)) from fun h ↦ hue (Finset.mem_inter.mp h).1]

private lemma akssWeight_insert_left {B : Finset X} {e : ι → Finset X} {b : ι → ℝ}
    {P N : Finset X} {u : X} (hu : u ∈ B \ (P ∪ N)) (i : ι) :
    akssWeight B e b (insert u P) N i =
      akssWeight B e b P N i * (1 + if u ∈ e i then Real.tanh (akssLambda B e b i) else 0) := by
  have huP : u ∉ P := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
  have hCard := card_inter_sdiff_insert_left (e := e i) hu
  by_cases hue : u ∈ e i <;> simp only [hue, ↓reduceIte] at hCard ⊢ <;> unfold akssWeight
  · rw [hCard, pow_succ, discrepancy_insert_left_of_mem huP hue,
      show akssLambda B e b i * (discrepancy P N (e i) + 1 - b i) =
        akssLambda B e b i * (discrepancy P N (e i) - b i) + akssLambda B e b i by ring,
      Real.exp_add, Real.tanh_eq_sinh_div_cosh, one_add_div (Real.cosh_pos _).ne',
      Real.cosh_add_sinh]; field_simp
  · rw [hCard, Nat.add_zero, discrepancy_insert_left_of_notMem hue]; ring

private lemma akssWeight_insert_right {B : Finset X} {e : ι → Finset X} {b : ι → ℝ}
    {P N : Finset X} {v : X} (hv : v ∈ B \ (P ∪ N)) (i : ι) :
    akssWeight B e b P (insert v N) i =
      akssWeight B e b P N i * (1 - if v ∈ e i then Real.tanh (akssLambda B e b i) else 0) := by
  have hvN : v ∉ N := fun h ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h)
  have hCard := card_inter_sdiff_insert_left (e := e i)
    (show v ∈ B \ (N ∪ P) by rwa [Finset.union_comm])
  rw [Finset.union_comm (insert v N) P, Finset.union_comm N P] at hCard
  by_cases hve : v ∈ e i <;> simp only [hve, ↓reduceIte] at hCard ⊢ <;> unfold akssWeight
  · rw [hCard, pow_succ, discrepancy_insert_right_of_mem hvN hve,
      show akssLambda B e b i * (discrepancy P N (e i) - 1 - b i) =
        akssLambda B e b i * (discrepancy P N (e i) - b i) + -akssLambda B e b i by ring,
      Real.exp_add, Real.tanh_eq_sinh_div_cosh, one_sub_div (Real.cosh_pos _).ne',
      Real.cosh_sub_sinh]; field_simp
  · rw [hCard, Nat.add_zero, discrepancy_insert_right_of_notMem hve]; ring

private lemma akssWeight_empty_le {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {i : ι}
    (hNe : (e i ∩ B).Nonempty) :
    akssWeight B e b ∅ ∅ i ≤ Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ))) := by
  have hkNe : ((e i ∩ B).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNe.card_pos).ne'
  have hCoshPow : (Real.cosh (akssLambda B e b i)) ^ (e i ∩ B).card ≤
      Real.exp (((e i ∩ B).card : ℝ) * (akssLambda B e b i ^ 2 / 2)) :=
    Real.exp_natCast_mul _ _ ▸ pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
  calc akssWeight B e b ∅ ∅ i
      = Real.exp (akssLambda B e b i * (0 - b i)) * _ := by simp [akssWeight]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCoshPow (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold akssLambda; field_simp; ring

private lemma akss_terminal_le {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {P N : Finset X}
    {i : ι} (hEmp : B \ (P ∪ N) = ∅) (hLam : 0 < akssLambda B e b i)
    (hW : akssWeight B e b P N i ≤ 1) : discrepancy P N (e i) ≤ b i := by
  have hExpLe : Real.exp (akssLambda B e b i * (discrepancy P N (e i) - b i)) ≤ Real.exp 0 := by
    simpa [akssWeight, hEmp] using hW
  nlinarith [Real.exp_le_exp.mp hExpLe]

private lemma mem_sdiff_of_insert_left {B P N : Finset X} {u v : X}
    (hv : v ∈ B \ (insert u P ∪ N)) : v ∈ B \ (P ∪ N) := by
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hv ⊢; tauto

private lemma akssWeight_two_step_le {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {i : ι}
    (hb : 0 ≤ b i) {P N : Finset X} {u v : X}
    (hu : u ∈ B \ (P ∪ N)) (hv : v ∈ B \ (insert u P ∪ N)) :
    akssWeight B e b (insert u P) (insert v N) i ≤ akssWeight B e b P N i +
      (if u ∈ e i then Real.tanh (akssLambda B e b i) * akssWeight B e b P N i else 0) -
      (if v ∈ e i then Real.tanh (akssLambda B e b i) * akssWeight B e b P N i else 0) := by
  rw [akssWeight_insert_right hv, akssWeight_insert_left hu]
  have hw := akssWeight_nonneg B e b P N i
  have hTanh : 0 ≤ Real.tanh (akssLambda B e b i) :=
    tanh_nonneg_of_nonneg (div_nonneg hb (Nat.cast_nonneg _))
  have hSq := mul_nonneg hw (mul_nonneg hTanh hTanh)
  by_cases hue : u ∈ e i <;> by_cases hve : v ∈ e i <;> simp [hue, hve] <;> nlinarith

private lemma akssWeight_two_step_swap_le {B : Finset X} {e : ι → Finset X} {b : ι → ℝ} {i : ι}
    (hb : 0 ≤ b i) {P N : Finset X} {u v : X}
    (hu : u ∈ B \ (P ∪ N)) (hv : v ∈ B \ (insert u P ∪ N)) :
    akssWeight B e b (insert v N) (insert u P) i ≤ akssWeight B e b N P i -
      (if u ∈ e i then Real.tanh (akssLambda B e b i) * akssWeight B e b N P i else 0) +
      (if v ∈ e i then Real.tanh (akssLambda B e b i) * akssWeight B e b N P i else 0) := by
  have hv' : v ∈ B \ (N ∪ P) := by rw [Finset.union_comm]; exact mem_sdiff_of_insert_left hv
  have hu' : u ∈ B \ (insert v N ∪ P) := by
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hu hv ⊢; tauto
  linarith [akssWeight_two_step_le (e := e) (i := i) hb hv' hu']

/-- **AKSS05 one-sided discrepancy bound (arbitrary board parity)**: on any finite board `B`
(even or odd cardinality), if every edge meets `B` and `b i > 0` satisfies
`∑ i, Real.exp (-(b i)^2 / (2 * ((e i ∩ B).card : ℝ))) ≤ 1`, then Balancer has a winning
strategy keeping `discrepancy N P (e i) ≤ b i` for all `i`. -/
theorem balancerLowerWins_of_sum_exp_le_one [Fintype ι]
    (B : Finset X) (e : ι → Finset X) (b : ι → ℝ)
    (hNonempty : ∀ i, (e i ∩ B).Nonempty) (hb : ∀ i, 0 < b i)
    (hSum : ∑ i, Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ))) ≤ 1) :
    BalancerLowerWins B e b := by
  let Φ : Finset X → Finset X → ℝ := fun P N ↦ ∑ i, akssWeight B e b N P i
  have hDone : ∀ P N, B \ (P ∪ N) = ∅ → Φ P N ≤ 1 → ∀ i, discrepancy N P (e i) ≤ b i :=
    fun P N hEmp hΦ i ↦ akss_terminal_le (by rwa [Finset.union_comm])
      (akssLambda_pos (hNonempty i) (hb i)) ((Finset.single_le_sum
        (fun j _ ↦ akssWeight_nonneg B e b N P j) (Finset.mem_univ i)).trans hΦ)
  refine balancerLowerWins_of_invariant B e b (fun P N ↦ Φ P N ≤ 1)
    ((Finset.sum_le_sum fun i _ ↦ akssWeight_empty_le (hNonempty i)).trans hSum)
    (fun P N _ _ _ ↦ hDone P N) fun P N _ _ _ hne hΦ ↦ ?_
  let score : X → ℝ := fun x ↦
    ∑ i, if x ∈ e i then Real.tanh (akssLambda B e b i) * akssWeight B e b N P i else 0
  obtain ⟨u, hu, hMax⟩ := Finset.exists_max_image (B \ (P ∪ N)) score hne
  refine ⟨u, hu, ?_⟩
  rcases (B \ (insert u P ∪ N)).eq_empty_or_nonempty with hEmp' | hne'
  · refine Or.inl ⟨hEmp', hDone (insert u P) N hEmp' ((Finset.sum_le_sum fun j _ ↦ ?_).trans hΦ)⟩
    rw [akssWeight_insert_right (show u ∈ B \ (N ∪ P) by rwa [Finset.union_comm])]
    have hw := akssWeight_nonneg B e b N P j
    have hTanh : 0 ≤ Real.tanh (akssLambda B e b j) :=
      tanh_nonneg_of_nonneg (div_nonneg (hb j).le (Nat.cast_nonneg _))
    by_cases hje : u ∈ e j <;> simp [hje]; nlinarith
  · refine Or.inr ⟨hne', fun v hv ↦ ?_⟩
    have hSumStep : Φ (insert u P) (insert v N) ≤ Φ P N - score u + score v :=
      (Finset.sum_le_sum fun i _ ↦ akssWeight_two_step_swap_le (hb i).le hu hv).trans_eq
        (by simp only [Φ, score, Finset.sum_add_distrib, Finset.sum_sub_distrib])
    linarith [hMax v (mem_sdiff_of_insert_left hv)]

/-- **AKSS05 Theorem 1.1 (two-sided discrepancy bound)**: on a finite board `B` of even
cardinality, if every edge meets `B` and `b i ≥ 0` satisfies
`∑ i, Real.exp (-(b i)^2 / (2 * ((e i ∩ B).card : ℝ))) ≤ 1 / 2`, then Balancer has a winning
strategy keeping `|discrepancy P N (e i)| ≤ b i` for all `i`. -/
theorem balancerWins_of_sum_exp_le_half [Fintype ι]
    (B : Finset X) (hEven : Even B.card) (e : ι → Finset X) (b : ι → ℝ)
    (hNonempty : ∀ i, (e i ∩ B).Nonempty) (hb : ∀ i, 0 ≤ b i)
    (hSum : ∑ i, Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ))) ≤ 1 / 2) :
    BalancerWins B e b := by
  have hbPos : ∀ i, 0 < b i := fun i ↦ lt_of_le_of_ne (hb i) fun hEq ↦ by
    have hLe := (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ i)).trans hSum
    rw [← hEq] at hLe; norm_num at hLe
  let Φ (P N : Finset X) : ℝ := ∑ i, (akssWeight B e b P N i + akssWeight B e b N P i)
  refine balancerWins_of_invariant B e b (fun P N ↦ P.card = N.card ∧ Φ P N ≤ 1) ⟨rfl, ?_⟩ ?_ ?_
  · calc Φ ∅ ∅ ≤ ∑ i, (Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ))) +
          Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ)))) := Finset.sum_le_sum fun i _ ↦
            add_le_add (akssWeight_empty_le (hNonempty i)) (akssWeight_empty_le (hNonempty i))
      _ ≤ 1 := by simp only [← two_mul, ← Finset.mul_sum]; linarith
  · intro P N _ _ _ hEmp ⟨_, hΦ⟩ i
    have hSumLe : akssWeight B e b P N i + akssWeight B e b N P i ≤ 1 := (Finset.single_le_sum
      (fun j _ ↦ add_nonneg (akssWeight_nonneg B e b P N j) (akssWeight_nonneg B e b N P j))
      (Finset.mem_univ i)).trans hΦ
    have hLam := akssLambda_pos (hNonempty i) (hbPos i)
    have hPlus := akss_terminal_le hEmp hLam
      ((le_add_of_nonneg_right (akssWeight_nonneg B e b N P i)).trans hSumLe)
    have hMinus := akss_terminal_le (by rwa [Finset.union_comm]) hLam
      ((le_add_of_nonneg_left (akssWeight_nonneg B e b P N i)).trans hSumLe)
    rw [discrepancy_swap] at hMinus; exact abs_le.mpr ⟨by linarith, hPlus⟩
  · intro P N hP hN hDisj hne ⟨hCardEq, hΦ⟩
    let score : X → ℝ := fun x ↦ ∑ i, if x ∈ e i then
      Real.tanh (akssLambda B e b i) * (akssWeight B e b P N i - akssWeight B e b N P i) else 0
    obtain ⟨u, hu, hMin⟩ := Finset.exists_min_image (B \ (P ∪ N)) score hne
    have hne' : (B \ (insert u P ∪ N)).Nonempty := by
      obtain ⟨k, hk⟩ := hEven
      have hE1 : Even (B \ (P ∪ N)).card := ⟨k - P.card, by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hP hN),
          Finset.card_union_of_disjoint hDisj, hCardEq]; omega⟩
      have hE2 : (B \ (insert u P ∪ N)).card + 1 = (B \ (P ∪ N)).card := by
        rw [show B \ (insert u P ∪ N) = (B \ (P ∪ N)).erase u by ext x; aesop,
          Finset.card_erase_add_one hu]
      obtain ⟨m, hm⟩ := hE1; exact Finset.card_pos.mp (by have := hne.card_pos; omega)
    refine ⟨u, hu, Or.inr ⟨hne', fun v hv ↦ ?_⟩⟩
    have hPt : ∀ i, akssWeight B e b (insert u P) (insert v N) i +
        akssWeight B e b (insert v N) (insert u P) i ≤
        (akssWeight B e b P N i + akssWeight B e b N P i) +
        (if u ∈ e i then Real.tanh (akssLambda B e b i) *
          (akssWeight B e b P N i - akssWeight B e b N P i) else 0) -
        (if v ∈ e i then Real.tanh (akssLambda B e b i) *
          (akssWeight B e b P N i - akssWeight B e b N P i) else 0) := fun i ↦ by
      have h1 := akssWeight_two_step_le (e := e) (hb i) hu hv
      have h2 := akssWeight_two_step_swap_le (e := e) (hb i) hu hv
      by_cases hue : u ∈ e i <;> by_cases hve : v ∈ e i <;>
        simp [hue, hve] at h1 h2 ⊢ <;> linarith
    have hSumStep : Φ (insert u P) (insert v N) ≤ Φ P N + score u - score v :=
      (Finset.sum_le_sum fun i _ ↦ hPt i).trans_eq
        (by simp only [Φ, score, Finset.sum_sub_distrib, Finset.sum_add_distrib])
    exact ⟨by simp [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_sdiff.mp hu).2
      (Finset.mem_union_left _ h), Finset.card_insert_of_notMem fun h ↦ (Finset.mem_sdiff.mp hv).2
      (Finset.mem_union_right _ h), hCardEq], by linarith [hMin v (mem_sdiff_of_insert_left hv)]⟩

/-- **Logarithmic threshold corollary of AKSS05 Theorem 1.1**: on an even-cardinality finite
board `B`, if every edge meets `B` and `Real.sqrt (2 * Real.log (2 * m) * |e_i ∩ B|) ≤ b_i`
for all `i` (where `m = Fintype.card ι`), then `BalancerWins B e b`. -/
theorem balancerWins_of_sqrt_two_mul_log_le [Fintype ι]
    (B : Finset X) (hEven : Even B.card) (e : ι → Finset X) (b : ι → ℝ)
    (hNonempty : ∀ i, (e i ∩ B).Nonempty)
    (hBound : ∀ i,
      Real.sqrt (2 * Real.log (2 * (Fintype.card ι : ℝ)) * ((e i ∩ B).card : ℝ)) ≤ b i) :
    BalancerWins B e b := by
  by_cases hEmp : IsEmpty ι
  · exact balancerWins_of_sum_exp_le_half B hEven e b hNonempty
      (fun i ↦ False.elim (hEmp.false i)) (by simp)
  · rw [not_isEmpty_iff] at hEmp
    have hmPos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    refine balancerWins_of_sum_exp_le_half B hEven e b hNonempty
      (fun i ↦ (Real.sqrt_nonneg _).trans (hBound i)) ?_
    have hTerm : ∀ i, Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ))) ≤
        1 / (2 * (Fintype.card ι : ℝ)) := fun i ↦ by
      have hkPos : (0 : ℝ) < (e i ∩ B).card := Nat.cast_pos.mpr (hNonempty i).card_pos
      have hArg : 0 ≤ 2 * Real.log (2 * Fintype.card ι) * (e i ∩ B).card := by
        have : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hkPos.le
      have hSq := (Real.sq_sqrt hArg).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hBound i) 2)
      have hDiv : -(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ)) ≤ -Real.log (2 * Fintype.card ι) := by
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
      exact (Real.exp_le_exp.mpr hDiv).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), one_div])
    exact (Finset.sum_le_sum fun i _ ↦ hTerm i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

/-- **Hypergraph specialization of AKSS05 Theorem 1.1**: for a Mathlib `Hypergraph X` with
finite vertex set of even cardinality and nonempty hyperedges, if
`∑ᶠ e ∈ H.edgeSet, Real.exp (-(b e)^2 / (2 * e.ncard)) ≤ 1 / 2`, then Balancer wins the
discrepancy game on `H`. -/
theorem balancerWins_hypergraph_of_sum_exp_le_half
    {H : Hypergraph X} (hV : H.vertexSet.Finite) (hEven : Even H.vertexSet.ncard)
    (hNonempty : ∀ e ∈ H.edgeSet, e.Nonempty) (b : Set X → ℝ)
    (hb : ∀ e ∈ H.edgeSet, 0 ≤ b e)
    (hSum : (∑ᶠ e ∈ H.edgeSet, Real.exp (-(b e) ^ 2 / (2 * (e.ncard : ℝ)))) ≤ 1 / 2) :
    BalancerWins hV.toFinset
      (fun f : H.edgeSet ↦ (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.property)).toFinset)
      (fun f : H.edgeSet ↦ b f.val) := by
  classical
  have hE : H.edgeSet.Finite := hV.powerset.subset H.edgeSet_subset_powerset_vertexSet
  let _ : Fintype H.edgeSet := hE.fintype
  have hEven' : Even hV.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card H.vertexSet hV]
  let ef : H.edgeSet → Finset X :=
    fun f ↦ (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.property)).toFinset
  have hInter : ∀ f, ef f ∩ hV.toFinset = ef f := fun f ↦ Finset.inter_eq_left.mpr fun x hx ↦
    (Set.Finite.mem_toFinset _).mpr
      (H.subset_vertexSet_of_mem_edgeSet f.property ((Set.Finite.mem_toFinset _).mp hx))
  refine balancerWins_of_sum_exp_le_half hV.toFinset hEven' ef (fun f ↦ b f.val)
    (fun f ↦ by rw [hInter f]; obtain ⟨x, hx⟩ := hNonempty f.val f.property
                exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩) (fun f ↦ hb f.val f.property) ?_
  have hCard : ∀ f, (ef f ∩ hV.toFinset).card = f.val.ncard := fun f ↦ by
    rw [hInter f, ← Set.ncard_eq_toFinset_card f.val
      (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.property))]
  have hSumEq : (∑ f : H.edgeSet, Real.exp (-(b f.val) ^ 2 / (2 * (f.val.ncard : ℝ)))) =
      ∑ᶠ e ∈ H.edgeSet, Real.exp (-(b e) ^ 2 / (2 * (e.ncard : ℝ))) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hE, ← Finset.sum_coe_sort hE.toFinset]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun e ↦ (Set.Finite.mem_toFinset hE).symm) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl fun f _ ↦ by rw [hCard f], hSumEq]; exact hSum

end PotentialMethod

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness on `Fin 4`**: there exists a `2`-edge family on the `4`-element board
satisfying all hypotheses of `Combinatorics.balancerWins_of_sqrt_two_mul_log_le` (and hence
`Combinatorics.BalancerWins`). -/
theorem exists_balancerWins_fin_four :
    ∃ (e : Fin 2 → Finset (Fin 4)) (b : Fin 2 → ℝ),
      Even (Finset.univ : Finset (Fin 4)).card ∧
      (∀ i, (e i ∩ Finset.univ).Nonempty) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, Real.sqrt (2 * Real.log (2 * (Fintype.card (Fin 2) : ℝ)) *
        ((e i ∩ Finset.univ).card : ℝ)) ≤ b i) ∧
      BalancerWins (Finset.univ : Finset (Fin 4)) e b := by
  let e : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  let b : Fin 2 → ℝ := fun _ ↦ 3
  have hNe : ∀ i, (e i ∩ Finset.univ).Nonempty := fun i ↦ by fin_cases i <;> simp [e]
  have hBound : ∀ i, Real.sqrt (2 * Real.log (2 * (Fintype.card (Fin 2) : ℝ)) *
      ((e i ∩ Finset.univ).card : ℝ)) ≤ b i := fun i ↦ by
    rw [show ((e i ∩ Finset.univ).card : ℝ) = 2 by fin_cases i <;> simp [e], Fintype.card_fin]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num [b], ?_⟩
    have hLog4 : Real.log (2 * ((2 : ℕ) : ℝ)) = 2 * Real.log 2 := by norm_num [← Real.log_four_eq]
    have hLt := Real.log_two_lt_d9; rw [hLog4]; norm_num [b]; nlinarith
  exact ⟨e, b, ⟨2, by decide⟩, hNe, fun _ ↦ by norm_num [b], hBound,
    balancerWins_of_sqrt_two_mul_log_le Finset.univ ⟨2, by decide⟩ e b hNe hBound⟩

/-- **Odd-board non-vacuity witness on `Fin 3`**:
`Combinatorics.balancerLowerWins_of_sum_exp_le_one` applies to a `2`-edge family on the
odd-cardinality board `Fin 3`. -/
theorem exists_balancerLowerWins_fin_three :
    ∃ (e : Fin 2 → Finset (Fin 3)) (b : Fin 2 → ℝ),
      Odd (Finset.univ : Finset (Fin 3)).card ∧
      (∀ i, (e i ∩ Finset.univ).Nonempty) ∧ (∀ i, 0 < b i) ∧
      ∑ i, Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ Finset.univ).card : ℝ))) ≤ 1 ∧
      BalancerLowerWins (Finset.univ : Finset (Fin 3)) e b := by
  let e : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
  let b : Fin 2 → ℝ := fun _ ↦ 2
  have hNe : ∀ i, (e i ∩ Finset.univ).Nonempty := fun i ↦ by fin_cases i <;> simp [e]
  have hSum : ∑ i, Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ Finset.univ).card : ℝ))) ≤ 1 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 2 : ℝ)) fun i _ ↦ ?_).trans_eq (by norm_num)
    rw [show ((e i ∩ Finset.univ).card : ℝ) = 2 by fin_cases i <;> simp [e]]
    norm_num [b]; exact Real.exp_neg_one_lt_half.le
  exact ⟨e, b, ⟨1, by decide⟩, hNe, fun _ ↦ by norm_num [b], hSum,
    balancerLowerWins_of_sum_exp_le_one Finset.univ e b hNe (fun _ ↦ by norm_num [b]) hSum⟩

/-- **Sharpness counterexample on `Fin 4`**: with `m = 2`, `e 0 = {0, 1}`, `e 1 = {0, 2}`, and
`b = fun _ ↦ 1`, we have `b i ≤ √(2 ln(2m) |e_i|)`, yet Unbalancer forces discrepancy `±2` so
`¬ BalancerWins Finset.univ e b`. -/
theorem not_balancerWins_reversed_sqrt_fin_four :
    ∃ (e : Fin 2 → Finset (Fin 4)) (b : Fin 2 → ℝ),
      Even (Finset.univ : Finset (Fin 4)).card ∧
      (∀ i, (e i ∩ Finset.univ).Nonempty) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, b i ≤ Real.sqrt (2 * Real.log (2 * (Fintype.card (Fin 2) : ℝ)) *
        ((e i ∩ Finset.univ).card : ℝ))) ∧
      ¬ BalancerWins (Finset.univ : Finset (Fin 4)) e b := by
  let e : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {0, 2}
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hNe : ∀ i, (e i ∩ Finset.univ).Nonempty := fun i ↦ by fin_cases i <;> simp [e]
  have hBound : ∀ i, b i ≤ Real.sqrt (2 * Real.log (2 * (Fintype.card (Fin 2) : ℝ)) *
      ((e i ∩ Finset.univ).card : ℝ)) := fun i ↦ by
    rw [show ((e i ∩ Finset.univ).card : ℝ) = 2 by fin_cases i <;> simp [e], Fintype.card_fin]
    refine Real.le_sqrt_of_sq_le ?_
    have hLog4 : Real.log (2 * ((2 : ℕ) : ℝ)) = 2 * Real.log 2 := by norm_num [← Real.log_four_eq]
    have hGt := Real.log_two_gt_d9; rw [hLog4]; norm_num [b]; nlinarith
  refine ⟨e, b, ⟨2, by decide⟩, hNe, fun _ ↦ by norm_num [b], hBound, ?_⟩
  rw [balancerWins_def]; intro hW; cases hW with
  | empty hEmp _ => exact Finset.notMem_empty (0 : Fin 4) (hEmp ▸ by decide)
  | step u _ _ hNext2 =>
    let opp : Fin 4 → Fin 4 :=
      fun x ↦ if x = 0 then 3 else if x = 1 then 2 else if x = 2 then 1 else 0
    have hPair : opp u ∈ Finset.univ \ (insert u ∅ ∪ ∅) := by fin_cases u <;> decide
    cases hNext2 (opp u) hPair with
    | empty hEmp _ => fin_cases u <;> revert hEmp <;> decide
    | step u' hu' _ hNext4 =>
      have hPair' : opp u' ∈ Finset.univ \ (insert u' {u} ∪ {opp u}) := by
        fin_cases u <;> fin_cases u' <;> simp [opp] at hu' ⊢
      cases hNext4 (opp u') hPair' with
      | empty _ hB =>
        have hNot {P N s : Finset (Fin 4)}
            (h : (P ∩ s).card + 2 ≤ (N ∩ s).card ∨ (N ∩ s).card + 2 ≤ (P ∩ s).card) :
            ¬ (|discrepancy P N s| ≤ 1) := fun hLe ↦ by
          rw [discrepancy_def, abs_le] at hLe
          rcases h with h | h <;> have := Nat.cast_le (α := ℝ).mpr h <;> push_cast at * <;> linarith
        fin_cases u <;> fin_cases u' <;> simp [opp] at hu'
        all_goals first | exact hNot (by decide) (hB 0) | exact hNot (by decide) (hB 1)
      | step v'' hv'' _ _ =>
        fin_cases u <;> fin_cases u' <;> simp [opp] at hu' hv'' <;> fin_cases v'' <;> simp at hv''

end Witnesses

end Combinatorics
