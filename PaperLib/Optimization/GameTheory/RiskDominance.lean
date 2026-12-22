module

public import PaperLib.Optimization.GameTheory.FixationProbability
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise and Multiplayer Risk Dominance in Finite Populations

This module develops finite-population risk dominance for symmetric pairwise games and
hypergeometric multiplayer games under the Fermi birth-death imitation process:

1. **Pairwise average payoffs and risk dominance**:
   `GameTheory.pairwiseAvgPayoff` defines the finite-population average payoff of a focal strategy
   $i$ against an opponent strategy $j$ in a well-mixed population of size $Z$ with $x$ players of
   type $i$. `GameTheory.sum_pairwiseAvgPayoff_sub` evaluates the exact cumulative payoff
   difference over interior states $1 \le x \le Z - 1$, yielding the finite-population risk
   dominance condition `GameTheory.IsRiskDominant` and its strict counterpart
   `GameTheory.IsStrictRiskDominant`. Combining this identity with `GameTheory.fermiFixationProb`
   and `GameTheory.fermiFixationProb_congr` proves the explicit finite-population fixation
   inequality `GameTheory.fermiFixationProb_lt_of_isStrictRiskDominant_of_bound` and its
   asymptotic threshold theorem `GameTheory.exists_fermiFixationProb_lt_of_isStrictRiskDominant`.
2. **Binomial and hypergeometric summation identities**:
   `GameTheory.sum_choose_sub_mul_choose` establishes the Chu-Vandermonde-type summation identity
   $\sum_{x=1}^Z \binom{x-1}{k} \binom{Z-x}{N-1-k} = \binom{Z}{N}$. From this identity and the
   symmetry `GameTheory.hypergeometricWeight_sub_eq`, we derive the exact interior state sums
   `GameTheory.sum_Icc_hypergeometricWeight_focal` and
   `GameTheory.sum_Icc_hypergeometricWeight_opp` for `TauCeti.Probability.hypergeometricWeight`.
3. **Multiplayer hypergeometric payoffs and risk dominance**:
   `GameTheory.multiplayerAvgFocalPayoff` and `GameTheory.multiplayerAvgOppPayoff` define the
   expected payoffs of focal and opponent strategies in $N$-player interactions sampled without
   replacement from a population of size $Z$. They recover pairwise payoffs at $N = 2$
   (`GameTheory.multiplayerAvgFocalPayoff_two`, `GameTheory.multiplayerAvgOppPayoff_two`),
   satisfy the role-reversal identities `GameTheory.multiplayerAvgOppPayoff_sub_eq_focal` and
   `GameTheory.multiplayerAvgFocalPayoff_sub_eq_opp`, and obey the exact cumulative payoff sum
   `GameTheory.sum_multiplayerAvgPayoff_sub`. This characterizes multiplayer risk dominance
   (`GameTheory.IsMultiplayerRiskDominant`, `GameTheory.IsStrictMultiplayerRiskDominant`) and
   establishes the finite-population and asymptotic Fermi fixation dominance theorems
   `GameTheory.fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant_of_bound`,
   `GameTheory.fermiFixationProb_swapped_lt_of_isStrictMultiplayerRiskDominant_of_bound`,
   `GameTheory.exists_fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant`, and
   `GameTheory.exists_fermiFixationProb_swapped_lt_of_isStrictMultiplayerRiskDominant`.
4. **Concrete witnesses**:
   Explicit two-strategy coordination games on `Fin 2` and three-player games verify both
   positive finite-population fixation inequalities with nontrivial population thresholds and
   symmetric sharpness witnesses.

All results are proved under standard Lean axioms.

## Main declarations

- `GameTheory.pairwiseAvgPayoff`, `GameTheory.pairwiseAvgPayoff_opp_eq`,
  `GameTheory.sum_pairwiseAvgPayoff_sub`
- `GameTheory.IsRiskDominant`, `GameTheory.IsStrictRiskDominant`,
  `GameTheory.fermiFixationProb_congr`,
  `GameTheory.fermiFixationProb_lt_of_isStrictRiskDominant_of_bound`,
  `GameTheory.exists_fermiFixationProb_lt_of_isStrictRiskDominant`
- `GameTheory.sum_choose_sub_mul_choose`, `GameTheory.hypergeometricWeight_sub_eq`,
  `GameTheory.sum_Icc_hypergeometricWeight_focal`,
  `GameTheory.sum_Icc_hypergeometricWeight_opp`
- `GameTheory.multiplayerAvgFocalPayoff`, `GameTheory.multiplayerAvgOppPayoff`,
  `GameTheory.multiplayerAvgOppPayoff_sub_eq_focal`,
  `GameTheory.multiplayerAvgFocalPayoff_sub_eq_opp`,
  `GameTheory.multiplayerAvgFocalPayoff_two`, `GameTheory.multiplayerAvgOppPayoff_two`,
  `GameTheory.sum_multiplayerAvgFocalPayoff`, `GameTheory.sum_multiplayerAvgOppPayoff`,
  `GameTheory.sum_multiplayerAvgPayoff_sub`
- `GameTheory.IsMultiplayerRiskDominant`, `GameTheory.IsStrictMultiplayerRiskDominant`,
  `GameTheory.sum_range_eq_sum_Icc_sub`,
  `GameTheory.fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant_of_bound`,
  `GameTheory.fermiFixationProb_swapped_lt_of_isStrictMultiplayerRiskDominant_of_bound`,
  `GameTheory.exists_fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant`,
  `GameTheory.exists_fermiFixationProb_swapped_lt_of_isStrictMultiplayerRiskDominant`

## References

* Ogbo Ndidi Bianca, Aiman Elgarig, The Anh Han, *Evolution of Coordination in Pairwise and
  Multi-player Interactions via Prior Commitments*, arXiv:2009.11727 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace GameTheory

open scoped BigOperators
open TauCeti.Probability

/-! ### Pairwise Average Payoffs and Risk Dominance -/

/-- The average pairwise payoff of a focal player of type `i` in a well-mixed population of size
`Z` containing `x` players of type `i` and `Z - x` players of type `j`, under payoff matrix `π`. -/
noncomputable def pairwiseAvgPayoff {α : Type*} (π : α → α → ℝ) (i j : α) (Z x : ℕ) : ℝ :=
  (((x : ℝ) - 1) * π i i + ((Z : ℝ) - x) * π i j) / ((Z : ℝ) - 1)

/-- Unapplied definitional equation for `pairwiseAvgPayoff`. -/
theorem pairwiseAvgPayoff_def {α : Type*} :
    (pairwiseAvgPayoff (α := α)) = fun (π : α → α → ℝ) i j (Z x : ℕ) ↦
      (((x : ℝ) - 1) * π i i + ((Z : ℝ) - x) * π i j) / ((Z : ℝ) - 1) := by
  rfl

/-- Evaluation formula for `pairwiseAvgPayoff`. -/
@[simp, grind =]
theorem pairwiseAvgPayoff_apply {α : Type*} (π : α → α → ℝ) (i j : α) (Z x : ℕ) :
    pairwiseAvgPayoff π i j Z x =
      (((x : ℝ) - 1) * π i i + ((Z : ℝ) - x) * π i j) / ((Z : ℝ) - 1) := by
  rfl

/-- Evaluation of the opponent strategy `j`'s average pairwise payoff when there are `x ≤ Z`
players of strategy `i` (so `Z - x` players of strategy `j`). -/
theorem pairwiseAvgPayoff_opp_eq {α : Type*} (π : α → α → ℝ) (i j : α) {Z x : ℕ} (hx : x ≤ Z) :
    pairwiseAvgPayoff π j i Z (Z - x) =
      (((Z : ℝ) - x - 1) * π j j + (x : ℝ) * π j i) / ((Z : ℝ) - 1) := by
  rw [pairwiseAvgPayoff_apply, Nat.cast_sub hx]
  ring

private lemma sum_Icc_cast_eq (n : ℕ) :
    ∑ x ∈ Finset.Icc 1 n, (x : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    push_cast
    ring

/-- Exact cumulative payoff difference between strategies `i` and `j` summed over all interior
states `1 ≤ x ≤ Z - 1` of a population of size `Z ≥ 2`. -/
theorem sum_pairwiseAvgPayoff_sub {α : Type*} (π : α → α → ℝ) (i j : α) {Z : ℕ} (hZ : 2 ≤ Z) :
    ∑ x ∈ Finset.Icc 1 (Z - 1),
        (pairwiseAvgPayoff π i j Z x - pairwiseAvgPayoff π j i Z (Z - x)) =
      (Z : ℝ) / 2 * (π i i + π i j - (π j i + π j j)) - (π i i - π j j) := by
  have hZ1 : (Z : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
    linarith
  have hterm : ∀ x ∈ Finset.Icc 1 (Z - 1),
      pairwiseAvgPayoff π i j Z x - pairwiseAvgPayoff π j i Z (Z - x) =
        ((π i i - π i j - π j i + π j j) * (x : ℝ) +
          ((Z : ℝ) * π i j - π i i - ((Z : ℝ) - 1) * π j j)) / ((Z : ℝ) - 1) := by
    intro x hx
    have hxZ : x ≤ Z := by
      have := (Finset.mem_Icc.mp hx).2
      omega
    rw [pairwiseAvgPayoff_apply, pairwiseAvgPayoff_opp_eq π i j hxZ]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, show Z - 1 + 1 - 1 = Z - 1 by omega, nsmul_eq_mul,
    sum_Icc_cast_eq (Z - 1)]
  have hsub : ((Z - 1 : ℕ) : ℝ) = (Z : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Z)]
    simp
  rw [hsub]
  field_simp [hZ1]
  ring

/-- Strategy `i` risk-dominates strategy `j` in a symmetric pairwise game `π` if
`π j i + π j j ≤ π i i + π i j`. -/
def IsRiskDominant {α : Type*} (π : α → α → ℝ) (i j : α) : Prop :=
  π j i + π j j ≤ π i i + π i j

/-- Unapplied definitional equation for `IsRiskDominant`. -/
theorem isRiskDominant_def {α : Type*} :
    (IsRiskDominant (α := α)) = fun π i j ↦ π j i + π j j ≤ π i i + π i j := by
  rfl

/-- Characterization of `IsRiskDominant`. -/
@[simp, grind =]
theorem isRiskDominant_iff {α : Type*} (π : α → α → ℝ) (i j : α) :
    IsRiskDominant π i j ↔ π j i + π j j ≤ π i i + π i j := by
  rfl

/-- Strategy `i` strictly risk-dominates strategy `j` in a symmetric pairwise game `π` if
`π j i + π j j < π i i + π i j`. -/
def IsStrictRiskDominant {α : Type*} (π : α → α → ℝ) (i j : α) : Prop :=
  π j i + π j j < π i i + π i j

/-- Unapplied definitional equation for `IsStrictRiskDominant`. -/
theorem isStrictRiskDominant_def {α : Type*} :
    (IsStrictRiskDominant (α := α)) = fun π i j ↦ π j i + π j j < π i i + π i j := by
  rfl

/-- Characterization of `IsStrictRiskDominant`. -/
@[simp, grind =]
theorem isStrictRiskDominant_iff {α : Type*} (π : α → α → ℝ) (i j : α) :
    IsStrictRiskDominant π i j ↔ π j i + π j j < π i i + π i j := by
  rfl

/-- Strict risk dominance implies weak risk dominance. -/
theorem IsStrictRiskDominant.isRiskDominant {α : Type*} {π : α → α → ℝ} {i j : α}
    (h : IsStrictRiskDominant π i j) : IsRiskDominant π i j :=
  le_of_lt h

/-- Strict risk dominance is asymmetric. -/
theorem IsStrictRiskDominant.not_symm {α : Type*} {π : α → α → ℝ} {i j : α}
    (h : IsStrictRiskDominant π i j) : ¬ IsStrictRiskDominant π j i := by
  rw [isStrictRiskDominant_iff] at h ⊢
  linarith

/-- Weak risk dominance is reflexive. -/
theorem isRiskDominant_self {α : Type*} (π : α → α → ℝ) (i : α) : IsRiskDominant π i i := by
  rw [isRiskDominant_iff]

/-- Two pairs of payoff functions agreeing on all interior states `1 ≤ x ≤ Z - 1` induce the
same Fermi fixation probability. -/
theorem fermiFixationProb_congr {Z : ℕ} {β : ℝ} {f₁ g₁ f₂ g₂ : ℕ → ℝ}
    (hf : ∀ x ∈ Finset.Icc 1 (Z - 1), f₁ x = f₂ x)
    (hg : ∀ x ∈ Finset.Icc 1 (Z - 1), g₁ x = g₂ x) :
    fermiFixationProb Z β f₁ g₁ = fermiFixationProb Z β f₂ g₂ := by
  rw [fermiFixationProb_eq_inv_sum_exp, fermiFixationProb_eq_inv_sum_exp]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkIcc : k ∈ Finset.Icc 1 (Z - 1) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      le_trans (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hm).2⟩
  rw [hf k hkIcc, hg k hkIcc]

/-- Explicit finite-population fixation dominance for pairwise games under the Fermi process:
whenever `Z ≥ 2`, `β > 0`, and `2 * (π i i - π j j) < Z * ((π i i + π i j) - (π j i + π j j))`,
the fixation probability of `i` invading `j` strictly exceeds that of `j` invading `i`. -/
theorem fermiFixationProb_lt_of_isStrictRiskDominant_of_bound {α : Type*}
    (π : α → α → ℝ) (i j : α) {Z : ℕ} {β : ℝ} (hβ : 0 < β) (hZ : 2 ≤ Z)
    (hBound : 2 * (π i i - π j j) < (Z : ℝ) * ((π i i + π i j) - (π j i + π j j))) :
    fermiFixationProb Z β (pairwiseAvgPayoff π j i Z)
        (fun y ↦ pairwiseAvgPayoff π i j Z (Z - y)) <
      fermiFixationProb Z β (pairwiseAvgPayoff π i j Z)
        (fun x ↦ pairwiseAvgPayoff π j i Z (Z - x)) := by
  have hcongr :
      fermiFixationProb Z β (fun y ↦ pairwiseAvgPayoff π j i Z (Z - (Z - y)))
          (fun y ↦ pairwiseAvgPayoff π i j Z (Z - y)) =
        fermiFixationProb Z β (pairwiseAvgPayoff π j i Z)
          (fun y ↦ pairwiseAvgPayoff π i j Z (Z - y)) := by
    refine fermiFixationProb_congr (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    have hyZ : y ≤ Z := by
      have := (Finset.mem_Icc.mp hy).2
      omega
    rw [Nat.sub_sub_self hyZ]
  rw [← hcongr,
    fermiFixationProb_lt_iff hβ (pairwiseAvgPayoff π i j Z)
      (fun x ↦ pairwiseAvgPayoff π j i Z (Z - x)),
    sum_pairwiseAvgPayoff_sub π i j hZ]
  linarith

/-- If strategy `i` strictly risk-dominates strategy `j`, then for every positive selection
intensity `β > 0` there exists a population threshold `Z₀ ≥ 2` such that for all `Z ≥ Z₀`,
a single `i`-mutant has strictly higher Fermi fixation probability invading `j` than a single
`j`-mutant invading `i`. -/
theorem exists_fermiFixationProb_lt_of_isStrictRiskDominant {α : Type*}
    (π : α → α → ℝ) (i j : α) {β : ℝ} (hRD : IsStrictRiskDominant π i j) (hβ : 0 < β) :
    ∃ Z₀ : ℕ, 2 ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      fermiFixationProb Z β (pairwiseAvgPayoff π j i Z)
          (fun y ↦ pairwiseAvgPayoff π i j Z (Z - y)) <
        fermiFixationProb Z β (pairwiseAvgPayoff π i j Z)
          (fun x ↦ pairwiseAvgPayoff π j i Z (Z - x)) := by
  have hΔ : 0 < (π i i + π i j) - (π j i + π j j) := by
    rw [isStrictRiskDominant_iff] at hRD
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (π i i - π j j) / ((π i i + π i j) - (π j i + π j j)))
  refine ⟨max 2 n, le_max_left 2 n, fun Z hZ ↦ ?_⟩
  have hZ2 : 2 ≤ Z := le_trans (le_max_left 2 n) hZ
  have hZn : (n : ℝ) ≤ (Z : ℝ) := by exact_mod_cast le_trans (le_max_right 2 n) hZ
  have hdiv : 2 * (π i i - π j j) / ((π i i + π i j) - (π j i + π j j)) < (Z : ℝ) :=
    lt_of_lt_of_le hn hZn
  have hBound : 2 * (π i i - π j j) < (Z : ℝ) * ((π i i + π i j) - (π j i + π j j)) :=
    (div_lt_iff₀ hΔ).mp hdiv
  exact fermiFixationProb_lt_of_isStrictRiskDominant_of_bound π i j hβ hZ2 hBound

/-! ### Chu-Vandermonde and Hypergeometric Summation -/

/-- Chu-Vandermonde-type summation identity for binomial coefficients:
`∑_{x=1}^Z C(x - 1, k) * C(Z - x, N - 1 - k) = C(Z, N)` for `1 ≤ N` and `k ≤ N - 1`. -/
theorem sum_choose_sub_mul_choose (Z N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N - 1) :
    ∑ x ∈ Finset.Icc 1 Z, (x - 1).choose k * (Z - x).choose (N - 1 - k) = Z.choose N := by
  induction Z generalizing N k with
  | zero =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
    simp
  | succ Z ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Z + 1)]
    have hchoose : (Z + 1).choose N = Z.choose (N - 1) + Z.choose N := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
      simp [Nat.choose_succ_succ]
    by_cases hk_eq : k = N - 1
    · subst hk_eq
      have hsub0 : N - 1 - (N - 1) = 0 := Nat.sub_self (N - 1)
      simp only [hsub0, Nat.choose_zero_right, mul_one, Nat.add_sub_cancel]
      have hih := ih N (N - 1) hN le_rfl
      simp only [hsub0, Nat.choose_zero_right, mul_one] at hih
      rw [hih, hchoose, add_comm]
    · have hk_lt : k < N - 1 := lt_of_le_of_ne hk hk_eq
      have hm : (N - 2 - k) + 1 = N - 1 - k := by omega
      have htop : (Z + 1 - 1).choose k * (Z + 1 - (Z + 1)).choose (N - 1 - k) = 0 := by
        rw [Nat.sub_self, ← hm, Nat.choose_zero_succ, mul_zero]
      rw [htop, add_zero]
      have hsplit : ∀ x ∈ Finset.Icc 1 Z,
          (x - 1).choose k * (Z + 1 - x).choose (N - 1 - k) =
            (x - 1).choose k * (Z - x).choose (N - 2 - k) +
              (x - 1).choose k * (Z - x).choose (N - 1 - k) := by
        intro x hx
        have hxZ : x ≤ Z := (Finset.mem_Icc.mp hx).2
        have hZx : Z + 1 - x = (Z - x) + 1 := by omega
        rw [hZx, ← hm, Nat.choose_succ_succ (Z - x) (N - 2 - k), mul_add, add_comm]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have h1 := ih (N - 1) k (by omega) (by omega)
      have h2 := ih N k hN hk
      have hsub_eq : N - 1 - 1 - k = N - 2 - k := by omega
      rw [hsub_eq] at h1
      rw [h1, h2, hchoose]

/-- Complement symmetry of hypergeometric weights under `x ↦ Z - y` and `k ↦ N - 1 - k`. -/
theorem hypergeometricWeight_sub_eq {Z N y k : ℕ} (hy₁ : 1 ≤ y) (hy₂ : y ≤ Z) (hk : k ≤ N - 1) :
    (hypergeometricWeight (Z - 1) (Z - y) (N - 1) k).toReal =
      (hypergeometricWeight (Z - 1) (y - 1) (N - 1) (N - 1 - k)).toReal := by
  have hk' : N - 1 - k ≤ N - 1 := Nat.sub_le (N - 1) k
  rw [hypergeometricWeight_of_le hk, hypergeometricWeight_of_le hk']
  have h1 : Z - 1 - (Z - y) = y - 1 := by omega
  have h2 : Z - 1 - (y - 1) = Z - y := by omega
  have h3 : N - 1 - (N - 1 - k) = k := Nat.sub_sub_self hk
  rw [h1, h2, h3, mul_comm]

/-- Interior state sum of the focal hypergeometric weights over `1 ≤ x ≤ Z - 1`. -/
theorem sum_Icc_hypergeometricWeight_focal {Z N k : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ Z)
    (hk : k ≤ N - 1) :
    ∑ x ∈ Finset.Icc 1 (Z - 1),
        (hypergeometricWeight (Z - 1) (x - 1) (N - 1) k).toReal =
      (Z : ℝ) / N - if k = N - 1 then 1 else 0 := by
  have hden_pos : 0 < (Z - 1).choose (N - 1) := Nat.choose_pos (by omega)
  have hden_ne : ((Z - 1).choose (N - 1) : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hterm : ∀ x ∈ Finset.Icc 1 (Z - 1),
      (hypergeometricWeight (Z - 1) (x - 1) (N - 1) k).toReal =
        (((x - 1).choose k * (Z - x).choose (N - 1 - k) : ℕ) : ℝ) /
          ((Z - 1).choose (N - 1) : ℝ) := by
    intro x hx
    have hx₁ : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    rw [hypergeometricWeight_of_le hk, show Z - 1 - (x - 1) = Z - x by omega,
      ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hfull := sum_choose_sub_mul_choose Z N k hN hk
  have hZ1 : 1 ≤ Z := le_trans hN hNZ
  have hsplit : ∑ x ∈ Finset.Icc 1 Z, (x - 1).choose k * (Z - x).choose (N - 1 - k) =
      (∑ x ∈ Finset.Icc 1 (Z - 1), (x - 1).choose k * (Z - x).choose (N - 1 - k)) +
        (Z - 1).choose k * (Z - Z).choose (N - 1 - k) := by
    have hZeq : Z = (Z - 1) + 1 := by omega
    conv_lhs => rw [hZeq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (Z - 1) + 1), ← hZeq]
  have hsum_nat :
      ∑ x ∈ Finset.Icc 1 (Z - 1), (x - 1).choose k * (Z - x).choose (N - 1 - k) +
        (Z - 1).choose k * (0 : ℕ).choose (N - 1 - k) = Z.choose N := by
    simpa [Nat.sub_self] using hsplit.symm.trans hfull
  have hsum_real :
      (∑ x ∈ Finset.Icc 1 (Z - 1),
          (((x - 1).choose k * (Z - x).choose (N - 1 - k) : ℕ) : ℝ)) =
        (Z.choose N : ℝ) - (((Z - 1).choose k * (0 : ℕ).choose (N - 1 - k) : ℕ) : ℝ) := by
    have hcast :
        (∑ x ∈ Finset.Icc 1 (Z - 1),
            (((x - 1).choose k * (Z - x).choose (N - 1 - k) : ℕ) : ℝ)) +
          (((Z - 1).choose k * (0 : ℕ).choose (N - 1 - k) : ℕ) : ℝ) = (Z.choose N : ℝ) := by
      exact_mod_cast hsum_nat
    linarith
  have habsorb : (Z : ℝ) * ((Z - 1).choose (N - 1) : ℝ) = (Z.choose N : ℝ) * (N : ℝ) := by
    have hnat : Z * (Z - 1).choose (N - 1) = Z.choose N * N := by
      have h := Nat.add_one_mul_choose_eq (Z - 1) (N - 1)
      have hZeq : Z - 1 + 1 = Z := by omega
      have hNeq : N - 1 + 1 = N := by omega
      simpa [hZeq, hNeq] using h
    exact_mod_cast hnat
  have hratio : (Z.choose N : ℝ) / ((Z - 1).choose (N - 1) : ℝ) = (Z : ℝ) / (N : ℝ) := by
    rw [div_eq_div_iff hden_ne hN_ne, habsorb]
  rw [hsum_real, sub_div, hratio]
  congr 1
  by_cases hkeq : k = N - 1
  · subst hkeq
    simp [hden_ne]
  · have hpos : 0 < N - 1 - k := by omega
    have hzero : (0 : ℕ).choose (N - 1 - k) = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
      rw [hm, Nat.choose_zero_succ]
    simp [hkeq, hzero]

/-- Interior state sum of the opponent hypergeometric weights over `1 ≤ x ≤ Z - 1`. -/
theorem sum_Icc_hypergeometricWeight_opp {Z N k : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ Z)
    (hk : k ≤ N - 1) :
    ∑ x ∈ Finset.Icc 1 (Z - 1),
        (hypergeometricWeight (Z - 1) x (N - 1) k).toReal =
      (Z : ℝ) / N - if k = 0 then 1 else 0 := by
  have hbij :
      ∑ x ∈ Finset.Icc 1 (Z - 1), (hypergeometricWeight (Z - 1) x (N - 1) k).toReal =
        ∑ y ∈ Finset.Icc 1 (Z - 1),
          (hypergeometricWeight (Z - 1) (Z - y) (N - 1) k).toReal := by
    refine Finset.sum_nbij (fun x ↦ Z - x) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨hx₁, hx₂⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_Icc.mp hx₁).2
      have h2 := (Finset.mem_Icc.mp hx₂).2
      dsimp only at heq
      omega
    · intro y hy
      rcases Finset.mem_Icc.mp hy with ⟨hy₁, hy₂⟩
      exact ⟨Z - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro x hx
      have hxZ : x ≤ Z := by
        have := (Finset.mem_Icc.mp hx).2
        omega
      rw [Nat.sub_sub_self hxZ]
  rw [hbij]
  have hsymm : ∀ y ∈ Finset.Icc 1 (Z - 1),
      (hypergeometricWeight (Z - 1) (Z - y) (N - 1) k).toReal =
        (hypergeometricWeight (Z - 1) (y - 1) (N - 1) (N - 1 - k)).toReal := by
    intro y hy
    rcases Finset.mem_Icc.mp hy with ⟨hy₁, hy₂⟩
    exact hypergeometricWeight_sub_eq hy₁ (by omega) hk
  rw [Finset.sum_congr rfl hsymm, sum_Icc_hypergeometricWeight_focal hN hNZ (Nat.sub_le (N - 1) k)]
  have hiff : N - 1 - k = N - 1 ↔ k = 0 := by omega
  simp [hiff]

/-! ### Multiplayer Hypergeometric Payoffs and Risk Dominance -/

/-- Expected payoff of a focal player in an `N`-player interaction sampled without replacement
from a population of size `Z` containing `x` focal-type players, where `pFocal m` is the focal
payoff in a group containing `m` focal-type players (including the focal player itself). -/
noncomputable def multiplayerAvgFocalPayoff (N Z x : ℕ) (pFocal : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (hypergeometricWeight (Z - 1) (x - 1) (N - 1) k).toReal * pFocal (k + 1)

/-- Unapplied definitional equation for `multiplayerAvgFocalPayoff`. -/
theorem multiplayerAvgFocalPayoff_def :
    multiplayerAvgFocalPayoff = fun N Z x pFocal ↦
      ∑ k ∈ Finset.range N,
        (hypergeometricWeight (Z - 1) (x - 1) (N - 1) k).toReal * pFocal (k + 1) := by
  rfl

/-- Evaluation formula for `multiplayerAvgFocalPayoff`. -/
@[simp, grind =]
theorem multiplayerAvgFocalPayoff_apply (N Z x : ℕ) (pFocal : ℕ → ℝ) :
    multiplayerAvgFocalPayoff N Z x pFocal =
      ∑ k ∈ Finset.range N,
        (hypergeometricWeight (Z - 1) (x - 1) (N - 1) k).toReal * pFocal (k + 1) := by
  rfl

/-- Expected payoff of an opponent player in an `N`-player interaction sampled without
replacement from a population of size `Z` containing `x` focal-type players, where `pOpp k` is
the opponent payoff in a group containing `k` focal-type players. -/
noncomputable def multiplayerAvgOppPayoff (N Z x : ℕ) (pOpp : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (hypergeometricWeight (Z - 1) x (N - 1) k).toReal * pOpp k

/-- Unapplied definitional equation for `multiplayerAvgOppPayoff`. -/
theorem multiplayerAvgOppPayoff_def :
    multiplayerAvgOppPayoff = fun N Z x pOpp ↦
      ∑ k ∈ Finset.range N,
        (hypergeometricWeight (Z - 1) x (N - 1) k).toReal * pOpp k := by
  rfl

/-- Evaluation formula for `multiplayerAvgOppPayoff`. -/
@[simp, grind =]
theorem multiplayerAvgOppPayoff_apply (N Z x : ℕ) (pOpp : ℕ → ℝ) :
    multiplayerAvgOppPayoff N Z x pOpp =
      ∑ k ∈ Finset.range N,
        (hypergeometricWeight (Z - 1) x (N - 1) k).toReal * pOpp k := by
  rfl

/-- Role reversal for opponent payoffs: when `1 ≤ y ≤ Z`, the opponent average payoff at state
`Z - y` equals the focal average payoff at state `y` with reflected payoff profile
`m ↦ pOpp (N - m)`. -/
theorem multiplayerAvgOppPayoff_sub_eq_focal {N Z y : ℕ} (hy₁ : 1 ≤ y) (hy₂ : y ≤ Z)
    (pOpp : ℕ → ℝ) :
    multiplayerAvgOppPayoff N Z (Z - y) pOpp =
      multiplayerAvgFocalPayoff N Z y (fun m ↦ pOpp (N - m)) := by
  rw [multiplayerAvgOppPayoff_apply, multiplayerAvgFocalPayoff_apply, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hk' : N - 1 - k ≤ N - 1 := Nat.sub_le (N - 1) k
  rw [hypergeometricWeight_sub_eq hy₁ hy₂ hk', Nat.sub_sub_self (by omega : k ≤ N - 1),
    show N - 1 - k = N - (k + 1) by omega]

/-- Role reversal for focal payoffs: when `y ≤ Z - 1`, the focal average payoff at state
`Z - y` equals the opponent average payoff at state `y` with reflected payoff profile
`k ↦ pFocal (N - k)`. -/
theorem multiplayerAvgFocalPayoff_sub_eq_opp {N Z y : ℕ} (hy : y ≤ Z - 1) (pFocal : ℕ → ℝ) :
    multiplayerAvgFocalPayoff N Z (Z - y) pFocal =
      multiplayerAvgOppPayoff N Z y (fun k ↦ pFocal (N - k)) := by
  rw [multiplayerAvgFocalPayoff_apply, multiplayerAvgOppPayoff_apply, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hk1 : N - 1 - k ≤ N - 1 := Nat.sub_le (N - 1) k
  have hk2 : k ≤ N - 1 := by omega
  have hw :
      (hypergeometricWeight (Z - 1) (Z - y - 1) (N - 1) (N - 1 - k)).toReal =
        (hypergeometricWeight (Z - 1) y (N - 1) k).toReal := by
    rw [hypergeometricWeight_of_le hk1, hypergeometricWeight_of_le hk2]
    have h1 : Z - 1 - (Z - y - 1) = y := by omega
    have h2 : Z - 1 - y = Z - y - 1 := by omega
    have h3 : N - 1 - (N - 1 - k) = k := Nat.sub_sub_self hk2
    rw [h1, h2, h3, mul_comm]
  rw [hw, show N - 1 - k + 1 = N - k by omega]

/-- At `N = 2`, `multiplayerAvgFocalPayoff` recovers `pairwiseAvgPayoff` on interior states
`1 ≤ x ≤ Z - 1`. -/
theorem multiplayerAvgFocalPayoff_two {α : Type*} (π : α → α → ℝ) (i j : α)
    {Z x : ℕ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ Z - 1)
    {pFocal : ℕ → ℝ} (h1 : pFocal 1 = π i j) (h2 : pFocal 2 = π i i) :
    multiplayerAvgFocalPayoff 2 Z x pFocal = pairwiseAvgPayoff π i j Z x := by
  rw [multiplayerAvgFocalPayoff_apply, Finset.sum_range_succ, Finset.sum_range_one,
    pairwiseAvgPayoff_apply, h1, h2]
  rw [hypergeometricWeight_of_le (by omega : 0 ≤ 2 - 1),
    hypergeometricWeight_of_le (by omega : 1 ≤ 2 - 1)]
  simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
    mul_one, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hsub1 : Z - 1 - (x - 1) = Z - x := by omega
  rw [hsub1, Nat.cast_sub (by omega : x ≤ Z), Nat.cast_sub (by omega : 1 ≤ Z),
    Nat.cast_sub hx₁]
  simp only [Nat.cast_one]
  ring

/-- At `N = 2`, `multiplayerAvgOppPayoff` recovers the opponent's `pairwiseAvgPayoff` on interior
states `1 ≤ x ≤ Z - 1`. -/
theorem multiplayerAvgOppPayoff_two {α : Type*} (π : α → α → ℝ) (i j : α)
    {Z x : ℕ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ Z - 1)
    {pOpp : ℕ → ℝ} (h0 : pOpp 0 = π j j) (h1 : pOpp 1 = π j i) :
    multiplayerAvgOppPayoff 2 Z x pOpp = pairwiseAvgPayoff π j i Z (Z - x) := by
  rw [multiplayerAvgOppPayoff_apply, Finset.sum_range_succ, Finset.sum_range_one,
    pairwiseAvgPayoff_opp_eq π i j (by omega : x ≤ Z), h0, h1]
  rw [hypergeometricWeight_of_le (by omega : 0 ≤ 2 - 1),
    hypergeometricWeight_of_le (by omega : 1 ≤ 2 - 1)]
  simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
    mul_one, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [Nat.cast_sub hx₂, Nat.cast_sub (by omega : 1 ≤ Z)]
  simp only [Nat.cast_one]
  ring

private lemma sum_range_shift_eq_sum_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range N, f (k + 1) = ∑ m ∈ Finset.Icc 1 N, f m := by
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    dsimp only at h
    omega
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm₁, hm₂⟩
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro _ _
    rfl

/-- Exact sum of the focal multiplayer average payoff over interior states `1 ≤ x ≤ Z - 1`. -/
theorem sum_multiplayerAvgFocalPayoff {N Z : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ Z) (pFocal : ℕ → ℝ) :
    ∑ x ∈ Finset.Icc 1 (Z - 1), multiplayerAvgFocalPayoff N Z x pFocal =
      (Z : ℝ) / N * (∑ k ∈ Finset.Icc 1 N, pFocal k) - pFocal N := by
  simp only [multiplayerAvgFocalPayoff_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range N,
      ∑ x ∈ Finset.Icc 1 (Z - 1),
          (hypergeometricWeight (Z - 1) (x - 1) (N - 1) k).toReal * pFocal (k + 1) =
        ((Z : ℝ) / N) * pFocal (k + 1) - if k = N - 1 then pFocal (k + 1) else 0 := by
    intro k hk
    have hkN : k ≤ N - 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [← Finset.sum_mul, sum_Icc_hypergeometricWeight_focal hN hNZ hkN]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_range_shift_eq_sum_Icc,
    Finset.sum_ite_eq' (Finset.range N) (N - 1) (fun k ↦ pFocal (k + 1))]
  have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  simp [hmem, show N - 1 + 1 = N by omega]

/-- Exact sum of the opponent multiplayer average payoff over interior states `1 ≤ x ≤ Z - 1`. -/
theorem sum_multiplayerAvgOppPayoff {N Z : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ Z) (pOpp : ℕ → ℝ) :
    ∑ x ∈ Finset.Icc 1 (Z - 1), multiplayerAvgOppPayoff N Z x pOpp =
      (Z : ℝ) / N * (∑ k ∈ Finset.range N, pOpp k) - pOpp 0 := by
  simp only [multiplayerAvgOppPayoff_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range N,
      ∑ x ∈ Finset.Icc 1 (Z - 1),
          (hypergeometricWeight (Z - 1) x (N - 1) k).toReal * pOpp k =
        ((Z : ℝ) / N) * pOpp k - if k = 0 then pOpp k else 0 := by
    intro k hk
    have hkN : k ≤ N - 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [← Finset.sum_mul, sum_Icc_hypergeometricWeight_opp hN hNZ hkN]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' (Finset.range N) 0 pOpp]
  have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  simp [hmem]

/-- Exact cumulative payoff difference for an `N`-player game summed over interior states
`1 ≤ x ≤ Z - 1`. -/
theorem sum_multiplayerAvgPayoff_sub {N Z : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ Z)
    (pFocal pOpp : ℕ → ℝ) :
    ∑ x ∈ Finset.Icc 1 (Z - 1),
        (multiplayerAvgFocalPayoff N Z x pFocal - multiplayerAvgOppPayoff N Z x pOpp) =
      (Z : ℝ) / N * (∑ k ∈ Finset.Icc 1 N, pFocal k - ∑ k ∈ Finset.range N, pOpp k) -
        (pFocal N - pOpp 0) := by
  rw [Finset.sum_sub_distrib, sum_multiplayerAvgFocalPayoff hN hNZ pFocal,
    sum_multiplayerAvgOppPayoff hN hNZ pOpp]
  ring

/-- The focal strategy is multiplayer risk-dominant in an `N`-player game if
`∑_{k=0}^{N-1} pOpp k ≤ ∑_{k=1}^N pFocal k`. -/
def IsMultiplayerRiskDominant (N : ℕ) (pFocal pOpp : ℕ → ℝ) : Prop :=
  ∑ k ∈ Finset.range N, pOpp k ≤ ∑ k ∈ Finset.Icc 1 N, pFocal k

/-- Unapplied definitional equation for `IsMultiplayerRiskDominant`. -/
theorem isMultiplayerRiskDominant_def :
    IsMultiplayerRiskDominant = fun N pFocal pOpp ↦
      ∑ k ∈ Finset.range N, pOpp k ≤ ∑ k ∈ Finset.Icc 1 N, pFocal k := by
  rfl

/-- Characterization of `IsMultiplayerRiskDominant`. -/
@[simp, grind =]
theorem isMultiplayerRiskDominant_iff (N : ℕ) (pFocal pOpp : ℕ → ℝ) :
    IsMultiplayerRiskDominant N pFocal pOpp ↔
      ∑ k ∈ Finset.range N, pOpp k ≤ ∑ k ∈ Finset.Icc 1 N, pFocal k := by
  rfl

/-- The focal strategy is strictly multiplayer risk-dominant in an `N`-player game if
`∑_{k=0}^{N-1} pOpp k < ∑_{k=1}^N pFocal k`. -/
def IsStrictMultiplayerRiskDominant (N : ℕ) (pFocal pOpp : ℕ → ℝ) : Prop :=
  ∑ k ∈ Finset.range N, pOpp k < ∑ k ∈ Finset.Icc 1 N, pFocal k

/-- Unapplied definitional equation for `IsStrictMultiplayerRiskDominant`. -/
theorem isStrictMultiplayerRiskDominant_def :
    IsStrictMultiplayerRiskDominant = fun N pFocal pOpp ↦
      ∑ k ∈ Finset.range N, pOpp k < ∑ k ∈ Finset.Icc 1 N, pFocal k := by
  rfl

/-- Characterization of `IsStrictMultiplayerRiskDominant`. -/
@[simp, grind =]
theorem isStrictMultiplayerRiskDominant_iff (N : ℕ) (pFocal pOpp : ℕ → ℝ) :
    IsStrictMultiplayerRiskDominant N pFocal pOpp ↔
      ∑ k ∈ Finset.range N, pOpp k < ∑ k ∈ Finset.Icc 1 N, pFocal k := by
  rfl

/-- Strict multiplayer risk dominance implies weak multiplayer risk dominance. -/
theorem IsStrictMultiplayerRiskDominant.isMultiplayerRiskDominant {N : ℕ} {pFocal pOpp : ℕ → ℝ}
    (h : IsStrictMultiplayerRiskDominant N pFocal pOpp) :
    IsMultiplayerRiskDominant N pFocal pOpp :=
  le_of_lt h

/-- At `N = 2`, `IsMultiplayerRiskDominant` coincides with pairwise `IsRiskDominant`. -/
theorem isMultiplayerRiskDominant_two_iff_isRiskDominant {α : Type*} (π : α → α → ℝ)
    (i j : α) {pFocal pOpp : ℕ → ℝ} (hf1 : pFocal 1 = π i j) (hf2 : pFocal 2 = π i i)
    (ho0 : pOpp 0 = π j j) (ho1 : pOpp 1 = π j i) :
    IsMultiplayerRiskDominant 2 pFocal pOpp ↔ IsRiskDominant π i j := by
  rw [isMultiplayerRiskDominant_iff, isRiskDominant_iff, ← sum_range_shift_eq_sum_Icc,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    hf1, hf2, ho0, ho1, add_comm (π j j), add_comm (π i j)]

/-- At `N = 2`, `IsStrictMultiplayerRiskDominant` coincides with pairwise
`IsStrictRiskDominant`. -/
theorem isStrictMultiplayerRiskDominant_two_iff_isStrictRiskDominant {α : Type*} (π : α → α → ℝ)
    (i j : α) {pFocal pOpp : ℕ → ℝ} (hf1 : pFocal 1 = π i j) (hf2 : pFocal 2 = π i i)
    (ho0 : pOpp 0 = π j j) (ho1 : pOpp 1 = π j i) :
    IsStrictMultiplayerRiskDominant 2 pFocal pOpp ↔ IsStrictRiskDominant π i j := by
  rw [isStrictMultiplayerRiskDominant_iff, isStrictRiskDominant_iff, ← sum_range_shift_eq_sum_Icc,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    hf1, hf2, ho0, ho1, add_comm (π j j), add_comm (π i j)]

/-- Reindexing identity relating `∑ k ∈ Finset.range N, f k` to
`∑ m ∈ Finset.Icc 1 N, f (N - m)`. -/
theorem sum_range_eq_sum_Icc_sub {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range N, f k = ∑ m ∈ Finset.Icc 1 N, f (N - m) := by
  rw [← Finset.sum_range_reflect, ← sum_range_shift_eq_sum_Icc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show N - 1 - k = N - (k + 1) by omega]

/-- Reversed Fermi fixation probability in an `N`-player game expressed equivalently with
swapped focal and opponent hypergeometric payoff functions. -/
theorem fermiFixationProb_multiplayer_reverse_eq (N Z : ℕ) (β : ℝ) (pFocal pOpp : ℕ → ℝ) :
    fermiFixationProb Z β (fun y ↦ multiplayerAvgOppPayoff N Z (Z - y) pOpp)
        (fun y ↦ multiplayerAvgFocalPayoff N Z (Z - y) pFocal) =
      fermiFixationProb Z β (fun y ↦ multiplayerAvgFocalPayoff N Z y (fun m ↦ pOpp (N - m)))
        (fun y ↦ multiplayerAvgOppPayoff N Z y (fun k ↦ pFocal (N - k))) := by
  refine fermiFixationProb_congr (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rcases Finset.mem_Icc.mp hy with ⟨hy₁, hy₂⟩
    exact multiplayerAvgOppPayoff_sub_eq_focal hy₁ (by omega) pOpp
  · exact multiplayerAvgFocalPayoff_sub_eq_opp (Finset.mem_Icc.mp hy).2 pFocal

/-- Explicit finite-population fixation dominance for `N`-player hypergeometric games under the
Fermi process. -/
theorem fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant_of_bound {N Z : ℕ} {β : ℝ}
    (pFocal pOpp : ℕ → ℝ) (hN : 1 ≤ N) (hNZ : N ≤ Z) (hβ : 0 < β)
    (hBound : (N : ℝ) * (pFocal N - pOpp 0) <
      (Z : ℝ) * (∑ k ∈ Finset.Icc 1 N, pFocal k - ∑ k ∈ Finset.range N, pOpp k)) :
    fermiFixationProb Z β (fun y ↦ multiplayerAvgOppPayoff N Z (Z - y) pOpp)
        (fun y ↦ multiplayerAvgFocalPayoff N Z (Z - y) pFocal) <
      fermiFixationProb Z β (fun x ↦ multiplayerAvgFocalPayoff N Z x pFocal)
        (fun x ↦ multiplayerAvgOppPayoff N Z x pOpp) := by
  rw [fermiFixationProb_lt_iff hβ (fun x ↦ multiplayerAvgFocalPayoff N Z x pFocal)
        (fun x ↦ multiplayerAvgOppPayoff N Z x pOpp),
    sum_multiplayerAvgPayoff_sub hN hNZ pFocal pOpp]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hNpos]
  linarith

/-- Swapped-role form of `fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant_of_bound`,
expressing the reverse invasion via `multiplayerAvgFocalPayoff` and `multiplayerAvgOppPayoff`
evaluated at state `y` with reflected payoff profiles. -/
theorem fermiFixationProb_swapped_lt_of_isStrictMultiplayerRiskDominant_of_bound {N Z : ℕ}
    {β : ℝ} (pFocal pOpp : ℕ → ℝ) (hN : 1 ≤ N) (hNZ : N ≤ Z) (hβ : 0 < β)
    (hBound : (N : ℝ) * (pFocal N - pOpp 0) <
      (Z : ℝ) * (∑ k ∈ Finset.Icc 1 N, pFocal k - ∑ k ∈ Finset.range N, pOpp k)) :
    fermiFixationProb Z β (fun y ↦ multiplayerAvgFocalPayoff N Z y (fun m ↦ pOpp (N - m)))
        (fun y ↦ multiplayerAvgOppPayoff N Z y (fun k ↦ pFocal (N - k))) <
      fermiFixationProb Z β (fun x ↦ multiplayerAvgFocalPayoff N Z x pFocal)
        (fun x ↦ multiplayerAvgOppPayoff N Z x pOpp) := by
  rw [← fermiFixationProb_multiplayer_reverse_eq]
  exact fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant_of_bound pFocal pOpp hN hNZ hβ
    hBound

/-- Asymptotic population threshold theorem for strict multiplayer risk dominance under the
Fermi process. -/
theorem exists_fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant {N : ℕ} {β : ℝ}
    (pFocal pOpp : ℕ → ℝ) (hN : 1 ≤ N) (hRD : IsStrictMultiplayerRiskDominant N pFocal pOpp)
    (hβ : 0 < β) :
    ∃ Z₀ : ℕ, N ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      fermiFixationProb Z β (fun y ↦ multiplayerAvgOppPayoff N Z (Z - y) pOpp)
          (fun y ↦ multiplayerAvgFocalPayoff N Z (Z - y) pFocal) <
        fermiFixationProb Z β (fun x ↦ multiplayerAvgFocalPayoff N Z x pFocal)
          (fun x ↦ multiplayerAvgOppPayoff N Z x pOpp) := by
  have hΔ : 0 < ∑ k ∈ Finset.Icc 1 N, pFocal k - ∑ k ∈ Finset.range N, pOpp k := by
    rw [isStrictMultiplayerRiskDominant_iff] at hRD
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((N : ℝ) * (pFocal N - pOpp 0) /
      (∑ k ∈ Finset.Icc 1 N, pFocal k - ∑ k ∈ Finset.range N, pOpp k))
  refine ⟨max N n, le_max_left N n, fun Z hZ ↦ ?_⟩
  have hNZ : N ≤ Z := le_trans (le_max_left N n) hZ
  have hZn : (n : ℝ) ≤ (Z : ℝ) := by exact_mod_cast le_trans (le_max_right N n) hZ
  have hBound : (N : ℝ) * (pFocal N - pOpp 0) <
      (Z : ℝ) * (∑ k ∈ Finset.Icc 1 N, pFocal k - ∑ k ∈ Finset.range N, pOpp k) :=
    (div_lt_iff₀ hΔ).mp (lt_of_lt_of_le hn hZn)
  exact fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant_of_bound pFocal pOpp hN hNZ hβ
    hBound

/-- Swapped-role form of `exists_fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant`. -/
theorem exists_fermiFixationProb_swapped_lt_of_isStrictMultiplayerRiskDominant {N : ℕ} {β : ℝ}
    (pFocal pOpp : ℕ → ℝ) (hN : 1 ≤ N) (hRD : IsStrictMultiplayerRiskDominant N pFocal pOpp)
    (hβ : 0 < β) :
    ∃ Z₀ : ℕ, N ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      fermiFixationProb Z β (fun y ↦ multiplayerAvgFocalPayoff N Z y (fun m ↦ pOpp (N - m)))
          (fun y ↦ multiplayerAvgOppPayoff N Z y (fun k ↦ pFocal (N - k))) <
        fermiFixationProb Z β (fun x ↦ multiplayerAvgFocalPayoff N Z x pFocal)
          (fun x ↦ multiplayerAvgOppPayoff N Z x pOpp) := by
  obtain ⟨Z₀, hZ₀, h⟩ :=
    exists_fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant pFocal pOpp hN hRD hβ
  refine ⟨Z₀, hZ₀, fun Z hZ ↦ ?_⟩
  rw [← fermiFixationProb_multiplayer_reverse_eq]
  exact h Z hZ

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Positive two-strategy coordination witness: strategy `0` strictly risk-dominates strategy `1`
under the payoff matrix `[[4, 0], [2, 1]]`. -/
theorem isStrictRiskDominant_coordination_fin2 :
    IsStrictRiskDominant
      (fun i j : Fin 2 ↦ match i, j with | 0, 0 => (4 : ℝ) | 0, 1 => 0 | 1, 0 => 2 | 1, 1 => 1)
      0 1 := by
  rw [isStrictRiskDominant_iff]
  norm_num

/-- Explicit finite-population fixation inequality for the two-strategy coordination witness:
for every population size `Z ≥ 7` and selection intensity `β > 0`, strategy `0` has strictly
higher Fermi fixation probability invading strategy `1` than conversely. -/
theorem fermiFixationProb_lt_coordination_fin2 {Z : ℕ} {β : ℝ} (hZ : 7 ≤ Z) (hβ : 0 < β) :
    let π : Fin 2 → Fin 2 → ℝ := fun i j ↦
      match i, j with | 0, 0 => 4 | 0, 1 => 0 | 1, 0 => 2 | 1, 1 => 1
    fermiFixationProb Z β (pairwiseAvgPayoff π 1 0 Z)
        (fun y ↦ pairwiseAvgPayoff π 0 1 Z (Z - y)) <
      fermiFixationProb Z β (pairwiseAvgPayoff π 0 1 Z)
        (fun x ↦ pairwiseAvgPayoff π 1 0 Z (Z - x)) := by
  intro π
  apply fermiFixationProb_lt_of_isStrictRiskDominant_of_bound π 0 1 hβ (by omega)
  have hZreal : (7 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  simp only [π]
  linarith

/-- Negative symmetric sharpness witness on `Fin 2`: in the symmetric coordination game
`[[2, 0], [0, 2]]`, neither strategy strictly risk-dominates the other. -/
theorem not_isStrictRiskDominant_symmetric_fin2 :
    ¬ IsStrictRiskDominant
      (fun i j : Fin 2 ↦ match i, j with | 0, 0 => (2 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2)
      0 1 := by
  rw [isStrictRiskDominant_iff]
  norm_num

/-- Positive `N = 3` multiplayer risk-dominance witness with linear payoffs
`pFocal k = k` and `pOpp k = k` (giving sums `6 > 3`). -/
theorem isStrictMultiplayerRiskDominant_linear_three :
    IsStrictMultiplayerRiskDominant 3 (fun k ↦ (k : ℝ)) (fun k ↦ (k : ℝ)) := by
  rw [isStrictMultiplayerRiskDominant_iff]
  simp [Finset.sum_Icc_succ_top, Finset.sum_range_succ]

/-- Explicit finite-population fixation inequality for the `N = 3` linear payoff witness: for
every population size `Z ≥ 4` and selection intensity `β > 0`, the focal strategy strictly
dominates the reverse invasion under the Fermi process. -/
theorem fermiFixationProb_lt_linear_three {Z : ℕ} {β : ℝ} (hZ : 4 ≤ Z) (hβ : 0 < β) :
    fermiFixationProb Z β
        (fun y ↦ multiplayerAvgFocalPayoff 3 Z y (fun m ↦ ((3 - m : ℕ) : ℝ)))
        (fun y ↦ multiplayerAvgOppPayoff 3 Z y (fun k ↦ ((3 - k : ℕ) : ℝ))) <
      fermiFixationProb Z β
        (fun x ↦ multiplayerAvgFocalPayoff 3 Z x (fun k ↦ (k : ℝ)))
        (fun x ↦ multiplayerAvgOppPayoff 3 Z x (fun k ↦ (k : ℝ))) := by
  apply fermiFixationProb_swapped_lt_of_isStrictMultiplayerRiskDominant_of_bound
    (fun k ↦ (k : ℝ)) (fun k ↦ (k : ℝ)) (by omega) (by omega) hβ
  have hZreal : (4 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  simp [Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  linarith

/-- Negative `N = 3` multiplayer risk-dominance witness: identical constant payoffs `1` fail
strict multiplayer risk dominance. -/
theorem not_isStrictMultiplayerRiskDominant_const_three :
    ¬ IsStrictMultiplayerRiskDominant 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  rw [isStrictMultiplayerRiskDominant_iff]
  simp

end GameTheory

end
