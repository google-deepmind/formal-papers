module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound
public import PaperLib.Probability.Decision.OnlineRegret.RadonStateMinimax
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Sequential Rademacher Complexity and Time-Varying-Set Online Minimax Regret

This module develops sequential Rademacher complexity on complete binary trees and proves the
non-asymptotic online minimax regret upper bound against adaptive adversaries with time-varying
closed feasible action sets, following Rakhlin, Sridharan, and Tewari (2010), *Online Learning:
Random Averages, Combinatorial Parameters, and Learnability*.

## Main declarations

- `ProbabilityTheory.BinaryTree`, `ProbabilityTheory.sequentialRademacherSum`,
  `ProbabilityTheory.sequentialRademacherComplexity`: complete binary trees, per-sign-path
  sequential Rademacher suprema, and the horizon-$T$ sequential Rademacher complexity together
  with zero-horizon, nonnegativity, and uniform-bound APIs.
- `ProbabilityTheory.exists_causal_radonState_strategy_regret_le_two_mul_sequentialRademacher`,
  `ProbabilityTheory.exists_causal_radon_strategy_regret_le_two_mul_sequentialRademacher`,
  `ProbabilityTheory.exists_causal_pmf_strategy_regret_le_two_mul_sequentialRademacher`:
  causal $T$-round Radon-state, regular Borel probability measure, and finite-action `PMF`
  strategies achieving regret at most $2\,\mathfrak{R}_T(\ell)$ uniformly over all time-varying
  closed action-set sequences with nonempty intersection.
- `ProbabilityTheory.exists_nontrivial_sequentialRademacher_witness`: concrete non-degenerate
  witness on `Fin 2` with horizon $T = 2$ and exact complexity $\mathfrak{R}_2(\ell) = 1$.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Section:
  - `ProbabilityTheory.BinaryTree`,
    `ProbabilityTheory.sequentialRademacherSum`,
    `ProbabilityTheory.sequentialRademacherComplexity`.
  - `ProbabilityTheory.sequentialRademacherSum_zero`,
    `ProbabilityTheory.sequentialRademacherSum_le`,
    `ProbabilityTheory.sequentialRademacherComplexity_zero`,
    `ProbabilityTheory.sequentialRademacherComplexity_le`,
    `ProbabilityTheory.sequentialRademacherComplexity_nonneg`.
  -
    `ProbabilityTheory.exists_causal_radonState_strategy_regret_le_two_mul_sequentialRademacher`,
    `ProbabilityTheory.exists_causal_radon_strategy_regret_le_two_mul_sequentialRademacher`.
  -
    `ProbabilityTheory.exists_causal_pmf_strategy_regret_le_two_mul_sequentialRademacher`.
  -
    `ProbabilityTheory.exists_nontrivial_sequentialRademacher_witness`.

## References

* Karthik Sridharan, Seung Won Wilson Yoo, *Online Learning with Unknown Constraints*,
  arXiv:2403.04033 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal Pointwise Topology
open MeasureTheory Set

namespace ProbabilityTheory

private lemma abs_sSup_le_of_bdd {s : Set ℝ} {C : ℝ}
    (hne : s.Nonempty) (hbdd : ∀ r ∈ s, |r| ≤ C) : |sSup s| ≤ C := by
  rcases hne with ⟨r₀, hr₀⟩
  have hup : BddAbove s := ⟨C, fun r hr ↦ (abs_le.mp (hbdd r hr)).2⟩
  refine abs_le.mpr ⟨(abs_le.mp (hbdd r₀ hr₀)).1.trans (le_csSup hup hr₀),
    csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ (abs_le.mp (hbdd r hr)).2⟩

private lemma abs_sInf_le_of_bdd {s : Set ℝ} {C : ℝ}
    (hne : s.Nonempty) (hbdd : ∀ r ∈ s, |r| ≤ C) : |sInf s| ≤ C := by
  rcases hne with ⟨r₀, hr₀⟩
  have hlow : BddBelow s := ⟨-C, fun r hr ↦ (abs_le.mp (hbdd r hr)).1⟩
  refine abs_le.mpr ⟨le_csInf ⟨r₀, hr₀⟩ fun r hr ↦ (abs_le.mp (hbdd r hr)).1,
    (csInf_le hlow hr₀).trans (abs_le.mp (hbdd r₀ hr₀)).2⟩

/-! ### Complete binary trees and sequential Rademacher complexity -/

section SequentialRademacher

/-- A complete $\alpha$-valued binary tree of depth $T$: at level $t \in \mathrm{Fin}\,T$, the
node label depends on the prefix of $t$ preceding Boolean signs. -/
abbrev BinaryTree (α : Type*) (T : ℕ) :=
  ∀ t : Fin T, (Fin t.val → Bool) → α

private abbrev treeAt {α : Type*} {T : ℕ} (tree : BinaryTree α T)
    (ε : Fin T → Bool) (t : Fin T) : α :=
  tree t fun s ↦ ε ⟨s.val, lt_trans s.isLt t.isLt⟩

/-- The supremum over actions $a \in A$ of the Rademacher-weighted loss sum along the sign path
$\varepsilon : \mathrm{Fin}\,T \to \mathrm{Bool}$ through trees `xTree` and `yTree`. -/
noncomputable def sequentialRademacherSum {A X Y : Type*} (ℓ : A → X → Y → ℝ) {T : ℕ}
    (xTree : BinaryTree X T) (yTree : BinaryTree Y T) (ε : Fin T → Bool) : ℝ :=
  sSup {r : ℝ | ∃ a : A, r = ∑ t : Fin T,
    rademacherSign (ε t) *
      ℓ a (xTree t fun s ↦ ε ⟨s.val, lt_trans s.isLt t.isLt⟩)
          (yTree t fun s ↦ ε ⟨s.val, lt_trans s.isLt t.isLt⟩)}

/-- Definitional equality for `ProbabilityTheory.sequentialRademacherSum`. -/
theorem sequentialRademacherSum_def {A X Y : Type*} (ℓ : A → X → Y → ℝ) {T : ℕ}
    (xTree : BinaryTree X T) (yTree : BinaryTree Y T) (ε : Fin T → Bool) :
    sequentialRademacherSum ℓ xTree yTree ε =
      sSup {r : ℝ | ∃ a : A, r = ∑ t : Fin T,
        rademacherSign (ε t) *
          ℓ a (xTree t fun s ↦ ε ⟨s.val, lt_trans s.isLt t.isLt⟩)
              (yTree t fun s ↦ ε ⟨s.val, lt_trans s.isLt t.isLt⟩)} := by
  rfl

/-- At horizon $T = 0$, the sequential Rademacher sum vanishes identically. -/
@[simp]
theorem sequentialRademacherSum_zero {A X Y : Type*} (ℓ : A → X → Y → ℝ)
    (xTree : BinaryTree X 0) (yTree : BinaryTree Y 0) (ε : Fin 0 → Bool) :
    sequentialRademacherSum ℓ xTree yTree ε = 0 := by
  rw [sequentialRademacherSum_def]
  by_cases hA : Nonempty A
  · rcases hA with ⟨a₀⟩
    have hset : {r : ℝ | ∃ a : A, r = ∑ t : Fin 0,
        rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)} = {0} := by
      ext r; exact ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨a₀, by simpa using h⟩⟩
    rw [hset, csSup_singleton]
  · have : IsEmpty A := not_nonempty_iff.mp hA
    have hset : {r : ℝ | ∃ a : A, r = ∑ t : Fin 0,
        rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)} = ∅ := by
      ext r; simp
    rw [hset, Real.sSup_empty]

private lemma sum_rad_loss_le {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ : ∀ a x y, |ℓ a x y| ≤ B) {T : ℕ}
    (xTree : BinaryTree X T) (yTree : BinaryTree Y T) (ε : Fin T → Bool) (a : A) :
    ∑ t : Fin T, rademacherSign (ε t) *
      ℓ a (treeAt xTree ε t) (treeAt yTree ε t) ≤ B * T := by
  calc ∑ t : Fin T, rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)
      ≤ ∑ t : Fin T, |rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)| :=
        Finset.sum_le_sum fun t _ ↦ le_abs_self _
    _ ≤ ∑ _t : Fin T, B := Finset.sum_le_sum fun t _ ↦ by
        rw [abs_mul, abs_rademacherSign, one_mul]; exact hℓ _ _ _
    _ = B * T := by simp [mul_comm]

private lemma sequentialRademacherSum_bddAbove {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ : ∀ a x y, |ℓ a x y| ≤ B) {T : ℕ}
    (xTree : BinaryTree X T) (yTree : BinaryTree Y T) (ε : Fin T → Bool) :
    BddAbove {r : ℝ | ∃ a : A, r = ∑ t : Fin T,
      rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)} :=
  ⟨B * T, by rintro r ⟨a, rfl⟩; exact sum_rad_loss_le hℓ xTree yTree ε a⟩

/-- Uniform upper bound $B T$ on `sequentialRademacherSum` when $|\ell| \le B$. -/
theorem sequentialRademacherSum_le {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hℓ : ∀ a x y, |ℓ a x y| ≤ B) {T : ℕ}
    (xTree : BinaryTree X T) (yTree : BinaryTree Y T) (ε : Fin T → Bool) :
    sequentialRademacherSum ℓ xTree yTree ε ≤ B * T := by
  rw [sequentialRademacherSum_def]
  by_cases hA : Nonempty A
  · rcases hA with ⟨a₀⟩
    exact csSup_le ⟨_, a₀, rfl⟩ fun r ⟨a, hr⟩ ↦ hr ▸ sum_rad_loss_le hℓ xTree yTree ε a
  · have : IsEmpty A := not_nonempty_iff.mp hA
    have hset : {r : ℝ | ∃ a : A, r = ∑ t : Fin T,
        rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)} = ∅ := by
      ext r; simp
    rw [hset, Real.sSup_empty]; positivity

/-- The horizon-$T$ sequential Rademacher complexity of a loss function $\ell : A \to X \to Y \to
\mathbb{R}$, defined as the supremum over complete binary trees of the uniform average over
Rademacher sign paths of `sequentialRademacherSum`. -/
noncomputable def sequentialRademacherComplexity {A X Y : Type*} (ℓ : A → X → Y → ℝ)
    (T : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (xTree : BinaryTree X T) (yTree : BinaryTree Y T),
    r = ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree yTree ε}

/-- Definitional equality for `ProbabilityTheory.sequentialRademacherComplexity`. -/
theorem sequentialRademacherComplexity_def {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ) :
    sequentialRademacherComplexity ℓ T =
      sSup {r : ℝ | ∃ (xTree : BinaryTree X T) (yTree : BinaryTree Y T),
        r = ((2 : ℝ)⁻¹ ^ T) *
          ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree yTree ε} := by
  rfl

/-- At horizon $T = 0$, the sequential Rademacher complexity vanishes identically. -/
@[simp]
theorem sequentialRademacherComplexity_zero {A X Y : Type*} (ℓ : A → X → Y → ℝ) :
    sequentialRademacherComplexity ℓ 0 = 0 := by
  rw [sequentialRademacherComplexity_def]
  have hset : {r : ℝ | ∃ (xTree : BinaryTree X 0) (yTree : BinaryTree Y 0),
      r = ((2 : ℝ)⁻¹ ^ 0) *
        ∑ ε : Fin 0 → Bool, sequentialRademacherSum ℓ xTree yTree ε} = {0} := by
    ext r
    refine ⟨fun ⟨_, _, h⟩ ↦ by simpa using h, fun h ↦ ?_⟩
    exact ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, by simpa using h⟩
  rw [hset, csSup_singleton]

private lemma inv_two_pow_mul_card_bool (T : ℕ) :
    ((2 : ℝ)⁻¹ ^ T) * (Fintype.card (Fin T → Bool) : ℝ) = 1 := by
  simp [Fintype.card_pi, inv_pow, inv_mul_cancel₀]

private lemma avg_sequentialRademacherSum_le {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hℓ : ∀ a x y, |ℓ a x y| ≤ B) {T : ℕ}
    (xTree : BinaryTree X T) (yTree : BinaryTree Y T) :
    ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree yTree ε ≤ B * T := by
  calc ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree yTree ε
      ≤ ((2 : ℝ)⁻¹ ^ T) * ∑ _ε : Fin T → Bool, (B * T) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ε _ ↦ sequentialRademacherSum_le hB hℓ xTree yTree ε)
          (by positivity)
    _ = (((2 : ℝ)⁻¹ ^ T) * (Fintype.card (Fin T → Bool) : ℝ)) * (B * T) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    _ = B * T := by rw [inv_two_pow_mul_card_bool, one_mul]

private lemma sequentialRademacherComplexity_bddAbove {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hℓ : ∀ a x y, |ℓ a x y| ≤ B) (T : ℕ) :
    BddAbove {r : ℝ | ∃ (xTree : BinaryTree X T) (yTree : BinaryTree Y T),
      r = ((2 : ℝ)⁻¹ ^ T) *
        ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree yTree ε} :=
  ⟨B * T, by rintro r ⟨xTree, yTree, rfl⟩; exact avg_sequentialRademacherSum_le hB hℓ xTree yTree⟩

/-- Uniform upper bound $\mathfrak{R}_T(\ell) \le B T$ when $|\ell| \le B$. -/
theorem sequentialRademacherComplexity_le {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hℓ : ∀ a x y, |ℓ a x y| ≤ B) (T : ℕ) :
    sequentialRademacherComplexity ℓ T ≤ B * T := by
  rw [sequentialRademacherComplexity_def]
  by_cases hne : ({r : ℝ | ∃ (xTree : BinaryTree X T) (yTree : BinaryTree Y T),
      r = ((2 : ℝ)⁻¹ ^ T) *
        ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree yTree ε}).Nonempty
  · exact csSup_le hne fun r ⟨xTree, yTree, hr⟩ ↦
      hr ▸ avg_sequentialRademacherSum_le hB hℓ xTree yTree
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity

private def flipSignAt {T : ℕ} (t : Fin T) : Equiv.Perm (Fin T → Bool) where
  toFun ε := Function.update ε t (!ε t)
  invFun ε := Function.update ε t (!ε t)
  left_inv ε := by
    ext s; rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]
  right_inv ε := by
    ext s; rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]

/-- Nonnegativity of `sequentialRademacherComplexity` for any nonempty action set and uniformly
bounded loss. -/
theorem sequentialRademacherComplexity_nonneg {A X Y : Type*} [Nonempty A]
    {ℓ : A → X → Y → ℝ} {B : ℝ} (hℓ : ∀ a x y, |ℓ a x y| ≤ B) (T : ℕ) :
    0 ≤ sequentialRademacherComplexity ℓ T := by
  rw [sequentialRademacherComplexity_def]
  by_cases hne : ({r : ℝ | ∃ (xTree : BinaryTree X T) (yTree : BinaryTree Y T),
      r = ((2 : ℝ)⁻¹ ^ T) *
        ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree yTree ε}).Nonempty
  · rcases hne with ⟨r, xTree, yTree, rfl⟩
    have hℓ' : ∀ a x y, |ℓ a x y| ≤ max B 0 := fun a x y ↦ (hℓ a x y).trans (le_max_left B 0)
    refine le_trans ?_
      (le_csSup (sequentialRademacherComplexity_bddAbove (le_max_right B 0) hℓ' T)
        ⟨xTree, yTree, rfl⟩)
    obtain ⟨a₀⟩ := ‹Nonempty A›
    refine mul_nonneg (by positivity) ?_
    have hzero : ∑ ε : Fin T → Bool, ∑ t : Fin T,
        rademacherSign (ε t) * ℓ a₀ (treeAt xTree ε t) (treeAt yTree ε t) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      set g : (Fin T → Bool) → ℝ := fun ε ↦
        rademacherSign (ε t) * ℓ a₀ (treeAt xTree ε t) (treeAt yTree ε t)
      have hflip : ∀ ε, g (flipSignAt t ε) = -g ε := fun ε ↦ by
        have hpref : (fun s : Fin t.val ↦ flipSignAt t ε ⟨s.val, lt_trans s.isLt t.isLt⟩) =
            fun s : Fin t.val ↦ ε ⟨s.val, lt_trans s.isLt t.isLt⟩ := by
          ext s
          have hne : (⟨s.val, lt_trans s.isLt t.isLt⟩ : Fin T) ≠ t := Fin.ne_of_lt s.isLt
          simp [flipSignAt, Function.update_of_ne hne]
        dsimp only [g, treeAt]
        rw [hpref]
        have hself : flipSignAt t ε t = !ε t := by simp [flipSignAt]
        rw [hself, rademacherSign_not, neg_mul]
      have hperm := Equiv.sum_comp (flipSignAt t) g
      simp only [hflip, Finset.sum_neg_distrib] at hperm
      linarith
    rw [← hzero]
    exact Finset.sum_le_sum fun ε _ ↦
      le_csSup (sequentialRademacherSum_bddAbove hℓ' xTree yTree ε) ⟨a₀, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

end SequentialRademacher

/-! ### $T$-round time-varying-set minimax game and sequential symmetrization -/

section MinimaxRegret

private noncomputable def minimaxStepValue {A X Y : Type*}
    (ℓ : A → X → Y → ℝ) (Vnext : Set A → (A → ℝ) → ℝ)
    (I : Set A) (L : A → ℝ) (x : X) (S : Set A) : ℝ :=
  sSup {r : ℝ | ∃ q ∈ finSuppProbSet Y,
    r = sInf {v : ℝ | ∃ a ∈ S,
      v = ∑' y : Y, q y * (ℓ a x y + Vnext (I ∩ S) fun a' ↦ L a' + ℓ a' x y)}}

private noncomputable def minimaxGameValue {A X Y : Type*} [TopologicalSpace A]
    (ℓ : A → X → Y → ℝ) : ℕ → Set A → (A → ℝ) → ℝ
  | 0, I, L => sSup {r : ℝ | ∃ a ∈ I, r = -L a}
  | k + 1, I, L =>
      sSup {r : ℝ | ∃ (x : X) (S : Set A), IsClosed S ∧ (I ∩ S).Nonempty ∧
        r = minimaxStepValue ℓ (minimaxGameValue ℓ k) I L x S}

private lemma abs_minimaxStepValue_le {A X Y : Type*} [Nonempty Y]
    {ℓ : A → X → Y → ℝ} {Vnext : Set A → (A → ℝ) → ℝ} {I S : Set A} {L : A → ℝ} {x : X}
    {C : ℝ} (hS : S.Nonempty)
    (hterm : ∀ a y, |ℓ a x y + Vnext (I ∩ S) (fun a' ↦ L a' + ℓ a' x y)| ≤ C) :
    |minimaxStepValue ℓ Vnext I L x S| ≤ C := by
  rcases nonempty_finSuppProbSet (Y := Y) with ⟨q₀, hq₀⟩
  rcases hS with ⟨a₀, ha₀⟩
  refine abs_sSup_le_of_bdd ⟨_, q₀, hq₀, rfl⟩ fun r ⟨q, hq, hr⟩ ↦ hr ▸
    abs_sInf_le_of_bdd ⟨_, a₀, ha₀, rfl⟩ fun v ⟨a, _, hv⟩ ↦ hv ▸
      abs_tsum_mul_le_of_mem_finSuppProbSet hq (hterm a)

private lemma abs_minimaxGameValue_le {A X Y : Type*} [TopologicalSpace A]
    [Nonempty X] [Nonempty Y] {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hℓ : ∀ a x y, |ℓ a x y| ≤ B) :
    ∀ (k : ℕ) {I : Set A} (_hI : I.Nonempty) {L : A → ℝ} {M : ℝ} (_hM : 0 ≤ M)
      (_hL : ∀ a, |L a| ≤ M),
      |minimaxGameValue ℓ k I L| ≤ M + 2 * k * B
  | 0, I, hI, L, M, _, hL => by
      rcases hI with ⟨a₀, ha₀⟩
      rw [minimaxGameValue]
      have habs : |sSup {r : ℝ | ∃ a ∈ I, r = -L a}| ≤ M :=
        abs_sSup_le_of_bdd ⟨_, a₀, ha₀, rfl⟩ fun r ⟨a, _, hr⟩ ↦ by
          rw [hr, abs_neg]; exact hL a
      simpa using habs
  | k + 1, I, hI, L, M, hM, hL => by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine abs_sSup_le_of_bdd
        ⟨_, x₀, Set.univ, isClosed_univ, by simpa using hI, rfl⟩ ?_
      rintro r ⟨x, S, _, hIS, rfl⟩
      refine abs_minimaxStepValue_le (hIS.mono Set.inter_subset_right) fun a y ↦ ?_
      have hV := abs_minimaxGameValue_le hB hℓ k hIS (add_nonneg hM hB)
        (L := fun a' ↦ L a' + ℓ a' x y) fun a' ↦
          (abs_add_le _ _).trans (add_le_add (hL a') (hℓ a' x y))
      have h1 := (abs_add_le _ _).trans (add_le_add (hℓ a x y) hV)
      push_cast; linarith

private noncomputable def treeDiffSum {A X Y : Type*} (ℓ : A → X → Y → ℝ) {k : ℕ}
    (xTree : BinaryTree X k) (yTree y'Tree : BinaryTree Y k)
    (ε : Fin k → Bool) (a : A) : ℝ :=
  ∑ t : Fin k, rademacherSign (ε t) *
    (ℓ a (treeAt xTree ε t) (treeAt y'Tree ε t) - ℓ a (treeAt xTree ε t) (treeAt yTree ε t))

private noncomputable def symmetrizedTreeAvg {A X Y : Type*} (ℓ : A → X → Y → ℝ) {k : ℕ}
    (I : Set A) (L : A → ℝ) (xTree : BinaryTree X k) (yTree y'Tree : BinaryTree Y k) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ ε : Fin k → Bool,
    sSup {r : ℝ | ∃ a ∈ I, r = -L a + treeDiffSum ℓ xTree yTree y'Tree ε a}

private noncomputable def symmetrizedTreeValue {A X Y : Type*} (ℓ : A → X → Y → ℝ)
    (k : ℕ) (I : Set A) (L : A → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (xTree : BinaryTree X k) (yTree y'Tree : BinaryTree Y k),
    r = symmetrizedTreeAvg ℓ I L xTree yTree y'Tree}

private def glueTree {α : Type*} {k : ℕ} (root : α)
    (left right : BinaryTree α k) : BinaryTree α (k + 1) :=
  fun t ↦ Fin.cases (fun _ ↦ root)
    (fun i p ↦
      if p ⟨0, Nat.zero_lt_succ i.val⟩ then
        left i fun s ↦ p ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩
      else
        right i fun s ↦ p ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)
    t

private lemma treeAt_glue_zero {α : Type*} {k : ℕ} (root : α)
    (left right : BinaryTree α k) (ε : Fin (k + 1) → Bool) :
    treeAt (glueTree root left right) ε 0 = root := rfl

private lemma treeAt_glue_succ_true {α : Type*} {k : ℕ} (root : α)
    (left right : BinaryTree α k) (ε' : Fin k → Bool) (i : Fin k) :
    treeAt (glueTree root left right) (Fin.cons (α := fun _ ↦ Bool) true ε') i.succ =
      treeAt left ε' i := by
  dsimp only [treeAt, glueTree, Fin.cases_succ]
  have hcond : Fin.cons (α := fun _ ↦ Bool) true ε'
      ⟨0, lt_trans (Nat.zero_lt_succ i.val) i.succ.isLt⟩ = true := by
    change Fin.cons (α := fun _ ↦ Bool) true ε' 0 = true
    exact Fin.cons_zero _ _
  simp only [hcond, ↓reduceIte]
  rfl

private lemma treeAt_glue_succ_false {α : Type*} {k : ℕ} (root : α)
    (left right : BinaryTree α k) (ε' : Fin k → Bool) (i : Fin k) :
    treeAt (glueTree root left right) (Fin.cons (α := fun _ ↦ Bool) false ε') i.succ =
      treeAt right ε' i := by
  dsimp only [treeAt, glueTree, Fin.cases_succ]
  have hcond : Fin.cons (α := fun _ ↦ Bool) false ε'
      ⟨0, lt_trans (Nat.zero_lt_succ i.val) i.succ.isLt⟩ = false := by
    change Fin.cons (α := fun _ ↦ Bool) false ε' 0 = false
    exact Fin.cons_zero _ _
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rfl

private lemma treeDiffSum_bdd {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ : ∀ a x y, |ℓ a x y| ≤ B) {k : ℕ}
    (xTree : BinaryTree X k) (yTree y'Tree : BinaryTree Y k)
    (ε : Fin k → Bool) (a : A) :
    |treeDiffSum ℓ xTree yTree y'Tree ε a| ≤ 2 * k * B := by
  calc |treeDiffSum ℓ xTree yTree y'Tree ε a|
      ≤ ∑ t : Fin k, |rademacherSign (ε t) *
          (ℓ a (treeAt xTree ε t) (treeAt y'Tree ε t) -
           ℓ a (treeAt xTree ε t) (treeAt yTree ε t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin k, (2 * B) := Finset.sum_le_sum fun t _ ↦ by
        rw [abs_mul, abs_rademacherSign, one_mul]
        have h1 := hℓ a (treeAt xTree ε t) (treeAt y'Tree ε t)
        have h2 := hℓ a (treeAt xTree ε t) (treeAt yTree ε t)
        linarith [abs_sub (ℓ a (treeAt xTree ε t) (treeAt y'Tree ε t))
          (ℓ a (treeAt xTree ε t) (treeAt yTree ε t))]
    _ = 2 * k * B := by simp; ring

private lemma symmetrizedTreeValue_bddAbove {A X Y : Type*} {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ : ∀ a x y, |ℓ a x y| ≤ B) (k : ℕ) {I : Set A} (hI : I.Nonempty)
    {L : A → ℝ} {M : ℝ} (hL : ∀ a, |L a| ≤ M) :
    BddAbove {r : ℝ | ∃ (xTree : BinaryTree X k) (yTree y'Tree : BinaryTree Y k),
      r = symmetrizedTreeAvg ℓ I L xTree yTree y'Tree} := by
  refine ⟨M + 2 * k * B, ?_⟩
  rintro r ⟨xTree, yTree, y'Tree, rfl⟩
  rcases hI with ⟨a₀, ha₀⟩
  have hterm : ∀ ε : Fin k → Bool,
      sSup {r' : ℝ | ∃ a ∈ I, r' = -L a + treeDiffSum ℓ xTree yTree y'Tree ε a} ≤
        M + 2 * k * B := fun ε ↦
    csSup_le ⟨_, a₀, ha₀, rfl⟩ fun r' ⟨a, _, hr'⟩ ↦ by
      rw [hr']
      linarith [(abs_le.mp (hL a)).1,
        (abs_le.mp (treeDiffSum_bdd hℓ xTree yTree y'Tree ε a)).2]
  calc symmetrizedTreeAvg ℓ I L xTree yTree y'Tree
      ≤ ((2 : ℝ)⁻¹ ^ k) * ∑ _ε : Fin k → Bool, (M + 2 * k * B) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hterm ε) (by positivity)
    _ = (((2 : ℝ)⁻¹ ^ k) * (Fintype.card (Fin k → Bool) : ℝ)) * (M + 2 * k * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    _ = M + 2 * k * B := by rw [inv_two_pow_mul_card_bool, one_mul]

private lemma nonempty_binaryTree {α : Type*} [Nonempty α] (k : ℕ) : Nonempty (BinaryTree α k) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨fun _ _ ↦ a⟩

private lemma symmetrizedTreeAvg_glue {A X Y : Type*} (ℓ : A → X → Y → ℝ) {k : ℕ}
    (I : Set A) (L : A → ℝ) (x : X) (y y' : Y)
    (xL xR : BinaryTree X k) (yL yR y'L y'R : BinaryTree Y k) :
    symmetrizedTreeAvg ℓ I L (glueTree x xL xR) (glueTree y yL yR) (glueTree y' y'L y'R) =
      (2 : ℝ)⁻¹ *
        (symmetrizedTreeAvg ℓ I (fun a ↦ L a - (ℓ a x y' - ℓ a x y)) xL yL y'L +
         symmetrizedTreeAvg ℓ I (fun a ↦ L a + (ℓ a x y' - ℓ a x y)) xR yR y'R) := by
  dsimp only [symmetrizedTreeAvg]
  have hsplit : ∀ f : (Fin (k + 1) → Bool) → ℝ,
      ∑ ε : Fin (k + 1) → Bool, f ε =
        (∑ ε' : Fin k → Bool, f (Fin.cons (α := fun _ ↦ Bool) true ε')) +
        (∑ ε' : Fin k → Bool, f (Fin.cons (α := fun _ ↦ Bool) false ε')) := fun f ↦ by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) ↦ Bool) f, Fintype.sum_prod_type]
    simp [Fin.consEquiv]
  rw [hsplit]
  have htrue : ∀ ε' : Fin k → Bool,
      sSup {r : ℝ | ∃ a ∈ I, r = -L a +
        treeDiffSum ℓ (glueTree x xL xR) (glueTree y yL yR) (glueTree y' y'L y'R)
          (Fin.cons (α := fun _ ↦ Bool) true ε') a} =
      sSup {r : ℝ | ∃ a ∈ I, r = -(L a - (ℓ a x y' - ℓ a x y)) +
        treeDiffSum ℓ xL yL y'L ε' a} := fun ε' ↦ by
    have hpt : ∀ a : A, -L a +
        treeDiffSum ℓ (glueTree x xL xR) (glueTree y yL yR) (glueTree y' y'L y'R)
          (Fin.cons (α := fun _ ↦ Bool) true ε') a =
        -(L a - (ℓ a x y' - ℓ a x y)) + treeDiffSum ℓ xL yL y'L ε' a := fun a ↦ by
      dsimp only [treeDiffSum]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, rademacherSign_true, one_mul,
        treeAt_glue_zero, treeAt_glue_succ_true]
      ring
    simp_rw [hpt]
  have hfalse : ∀ ε' : Fin k → Bool,
      sSup {r : ℝ | ∃ a ∈ I, r = -L a +
        treeDiffSum ℓ (glueTree x xL xR) (glueTree y yL yR) (glueTree y' y'L y'R)
          (Fin.cons (α := fun _ ↦ Bool) false ε') a} =
      sSup {r : ℝ | ∃ a ∈ I, r = -(L a + (ℓ a x y' - ℓ a x y)) +
        treeDiffSum ℓ xR yR y'R ε' a} := fun ε' ↦ by
    have hpt : ∀ a : A, -L a +
        treeDiffSum ℓ (glueTree x xL xR) (glueTree y yL yR) (glueTree y' y'L y'R)
          (Fin.cons (α := fun _ ↦ Bool) false ε') a =
        -(L a + (ℓ a x y' - ℓ a x y)) + treeDiffSum ℓ xR yR y'R ε' a := fun a ↦ by
      dsimp only [treeDiffSum]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, rademacherSign_false,
        treeAt_glue_zero, treeAt_glue_succ_false]
      ring
    simp_rw [hpt]
  simp_rw [htrue, hfalse]
  rw [pow_succ']; ring

private lemma minimaxGameValue_le_symmetrizedTreeValue {A X Y : Type*} [TopologicalSpace A]
    [Nonempty X] [Nonempty Y] {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hℓ : ∀ a x y, |ℓ a x y| ≤ B) :
    ∀ (k : ℕ) {I : Set A} (_hI : I.Nonempty) {L : A → ℝ} {M : ℝ} (_hM : 0 ≤ M)
      (_hL : ∀ a, |L a| ≤ M),
      minimaxGameValue ℓ k I L ≤ symmetrizedTreeValue ℓ k I L
  | 0, I, _, L, _, _, _ => by
      simp only [minimaxGameValue, symmetrizedTreeValue, symmetrizedTreeAvg, treeDiffSum]
      have hset : {r : ℝ | ∃ (xTree : BinaryTree X 0) (yTree y'Tree : BinaryTree Y 0),
          r = ((2 : ℝ)⁻¹ ^ 0) * ∑ ε : Fin 0 → Bool,
            sSup {r' : ℝ | ∃ a ∈ I, r' = -L a + ∑ t : Fin 0,
              rademacherSign (ε t) * (ℓ a (treeAt xTree ε t) (treeAt y'Tree ε t) -
                ℓ a (treeAt xTree ε t) (treeAt yTree ε t))}} =
          {sSup {r' : ℝ | ∃ a ∈ I, r' = -L a}} := by
        ext r
        refine ⟨fun ⟨_, _, _, h⟩ ↦ by simpa using h, fun h ↦
          ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, by simpa using h⟩⟩
      rw [hset, csSup_singleton]
  | k + 1, I, hI, L, M, hM, hL => by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      simp only [minimaxGameValue]
      refine csSup_le ⟨_, x₀, Set.univ, isClosed_univ, by simpa using hI, rfl⟩ ?_
      rintro r ⟨x, S, _, hIS, rfl⟩
      rcases nonempty_finSuppProbSet (Y := Y) with ⟨q₀, hq₀⟩
      refine csSup_le ⟨_, q₀, hq₀, rfl⟩ ?_
      rintro r' ⟨q, hq, rfl⟩
      set s : Finset Y := (mem_finSuppProbSet_iff.mp hq).1.toFinset
      have hq_nonneg : ∀ y : Y, 0 ≤ q y := (mem_finSuppProbSet_iff.mp hq).2.1
      set c : ℝ := sInf {v : ℝ | ∃ a ∈ S, v = ∑ y' ∈ s, q y' * ℓ a x y'}
      have hsum_q : ∑ y ∈ s, q y = 1 := finset_sum_eq_one_of_mem_finSuppProbSet hq
      have hS : S.Nonempty := hIS.mono Set.inter_subset_right
      have hlow_c : BddBelow {v : ℝ | ∃ a ∈ S, v = ∑ y' ∈ s, q y' * ℓ a x y'} :=
        ⟨-B, fun v ⟨a, _, hv⟩ ↦ by
          rw [hv, ← tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq]
          exact (abs_le.mp (abs_tsum_mul_le_of_mem_finSuppProbSet hq (hℓ a x))).1⟩
      have hsplit_inf :
          sInf {v : ℝ | ∃ a ∈ S,
            v = ∑' y : Y, q y *
              (ℓ a x y + minimaxGameValue ℓ k (I ∩ S) fun a' ↦ L a' + ℓ a' x y)} =
          c + ∑ y ∈ s, q y * minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) := by
        have hrew : ∀ a : A,
            (∑' y : Y, q y *
              (ℓ a x y + minimaxGameValue ℓ k (I ∩ S) fun a' ↦ L a' + ℓ a' x y)) =
            (∑ y ∈ s, q y * ℓ a x y) +
              ∑ y ∈ s, q y *
                minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) := fun a ↦ by
          rw [tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq]
          simp_rw [mul_add]; rw [Finset.sum_add_distrib]
        rcases hS with ⟨a₀, ha₀⟩
        have hlow_full : BddBelow {v : ℝ | ∃ a ∈ S,
            v = ∑' y : Y, q y *
              (ℓ a x y + minimaxGameValue ℓ k (I ∩ S) fun a' ↦ L a' + ℓ a' x y)} :=
          ⟨-B + ∑ y ∈ s, q y * minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y),
            fun v ⟨a, _, hv⟩ ↦ by
              rw [hv, hrew a]
              have h1 : -B ≤ ∑ y' ∈ s, q y' * ℓ a x y' := by
                rw [← tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq]
                exact (abs_le.mp (abs_tsum_mul_le_of_mem_finSuppProbSet hq (hℓ a x))).1
              linarith⟩
        refine le_antisymm ?_ (le_csInf ⟨_, a₀, ha₀, rfl⟩ fun v ⟨a, ha, hv⟩ ↦ by
          rw [hv, hrew a]; linarith [csInf_le hlow_c ⟨a, ha, rfl⟩])
        have hle : sInf {v : ℝ | ∃ a ∈ S,
            v = ∑' y : Y, q y *
              (ℓ a x y + minimaxGameValue ℓ k (I ∩ S) fun a' ↦ L a' + ℓ a' x y)} -
            ∑ y ∈ s, q y * minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) ≤ c :=
          le_csInf ⟨_, a₀, ha₀, rfl⟩ fun v ⟨a, ha, hv⟩ ↦ by
            have h1 := csInf_le hlow_full ⟨a, ha, rfl⟩
            rw [hrew a] at h1; linarith [hv]
        linarith
      rw [hsplit_inf]
      obtain ⟨xT0⟩ := nonempty_binaryTree (α := X) k
      obtain ⟨yT0⟩ := nonempty_binaryTree (α := Y) k
      let G : Y → Y → ℝ := fun y y' ↦
        symmetrizedTreeValue ℓ k I (fun a' ↦ L a' - (ℓ a' x y' - ℓ a' x y))
      have hF : ∀ y ∈ s,
          c + minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) ≤
            ∑ y' ∈ s, q y' * G y y' := fun y _ ↦ by
        have hIH := minimaxGameValue_le_symmetrizedTreeValue hB hℓ k hIS (add_nonneg hM hB)
          (L := fun a' ↦ L a' + ℓ a' x y) fun a' ↦
            (abs_add_le _ _).trans (add_le_add (hL a') (hℓ a' x y))
        refine le_trans (add_le_add le_rfl hIH) ?_
        have hle_sup : symmetrizedTreeValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) ≤
            (∑ y' ∈ s, q y' * G y y') - c := by
          refine csSup_le ⟨_, xT0, yT0, yT0, rfl⟩ ?_
          rintro _ ⟨xTree, yTree, y'Tree, rfl⟩
          have hε_bound : ∀ ε : Fin k → Bool,
              c + sSup {r' : ℝ | ∃ a ∈ I ∩ S,
                r' = -(L a + ℓ a x y) + treeDiffSum ℓ xTree yTree y'Tree ε a} ≤
              ∑ y' ∈ s, q y' * sSup {r' : ℝ | ∃ a ∈ I,
                r' = -(L a - (ℓ a x y' - ℓ a x y)) +
                  treeDiffSum ℓ xTree yTree y'Tree ε a} := fun ε ↦ by
            rcases hIS with ⟨a₁, ha₁⟩
            suffices h : sSup {r' : ℝ | ∃ a ∈ I ∩ S,
                r' = -(L a + ℓ a x y) + treeDiffSum ℓ xTree yTree y'Tree ε a} ≤
              (∑ y' ∈ s, q y' * sSup {r' : ℝ | ∃ a ∈ I,
                r' = -(L a - (ℓ a x y' - ℓ a x y)) +
                  treeDiffSum ℓ xTree yTree y'Tree ε a}) - c by linarith
            refine csSup_le ⟨_, a₁, ha₁, rfl⟩ fun r' ⟨a, haIS, hr'⟩ ↦ ?_
            have hc_le : c ≤ ∑ y' ∈ s, q y' * ℓ a x y' := csInf_le hlow_c ⟨a, haIS.2, rfl⟩
            have hbdd_y' : ∀ y' : Y, BddAbove {r'' : ℝ | ∃ a' ∈ I,
                r'' = -(L a' - (ℓ a' x y' - ℓ a' x y)) +
                  treeDiffSum ℓ xTree yTree y'Tree ε a'} := fun y' ↦
              ⟨M + 2 * B + 2 * k * B, fun r'' ⟨a', _, hr''⟩ ↦ by
                rw [hr'']
                linarith [(abs_le.mp (hL a')).1, (abs_le.mp (hℓ a' x y')).2,
                  (abs_le.mp (hℓ a' x y)).1,
                  (abs_le.mp (treeDiffSum_bdd hℓ xTree yTree y'Tree ε a')).2]⟩
            have hconst : ∑ y' ∈ s, q y' *
                (-L a - ℓ a x y + treeDiffSum ℓ xTree yTree y'Tree ε a) =
                -L a - ℓ a x y + treeDiffSum ℓ xTree yTree y'Tree ε a := by
              rw [← Finset.sum_mul, hsum_q, one_mul]
            have hexp :
                (∑ y' ∈ s, q y' * ℓ a x y') - (L a + ℓ a x y) +
                  treeDiffSum ℓ xTree yTree y'Tree ε a =
                ∑ y' ∈ s, q y' * (-(L a - (ℓ a x y' - ℓ a x y)) +
                  treeDiffSum ℓ xTree yTree y'Tree ε a) := by
              calc (∑ y' ∈ s, q y' * ℓ a x y') - (L a + ℓ a x y) +
                    treeDiffSum ℓ xTree yTree y'Tree ε a
                  = (∑ y' ∈ s, q y' * ℓ a x y') +
                      ∑ y' ∈ s, q y' *
                        (-L a - ℓ a x y + treeDiffSum ℓ xTree yTree y'Tree ε a) := by
                    rw [hconst]; ring
                _ = ∑ y' ∈ s, q y' * (-(L a - (ℓ a x y' - ℓ a x y)) +
                      treeDiffSum ℓ xTree yTree y'Tree ε a) := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun y' _ ↦ by ring
            have hsum_le :
                ∑ y' ∈ s, q y' * (-(L a - (ℓ a x y' - ℓ a x y)) +
                  treeDiffSum ℓ xTree yTree y'Tree ε a) ≤
                ∑ y' ∈ s, q y' * sSup {r'' : ℝ | ∃ a' ∈ I,
                  r'' = -(L a' - (ℓ a' x y' - ℓ a' x y)) +
                    treeDiffSum ℓ xTree yTree y'Tree ε a'} :=
              Finset.sum_le_sum fun y' _ ↦
                mul_le_mul_of_nonneg_left (le_csSup (hbdd_y' y') ⟨a, haIS.1, rfl⟩) (hq_nonneg y')
            rw [hr']; linarith
          have hc_avg : c = ((2 : ℝ)⁻¹ ^ k) * ∑ _ε : Fin k → Bool, c := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_two_pow_mul_card_bool, one_mul]
          have havg_le :
              c + symmetrizedTreeAvg ℓ (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) xTree yTree y'Tree ≤
              ∑ y' ∈ s, q y' * G y y' := by
            calc c + symmetrizedTreeAvg ℓ (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) xTree yTree y'Tree
                = ((2 : ℝ)⁻¹ ^ k) * ∑ ε : Fin k → Bool,
                    (c + sSup {r' : ℝ | ∃ a ∈ I ∩ S,
                      r' = -(L a + ℓ a x y) + treeDiffSum ℓ xTree yTree y'Tree ε a}) := by
                  dsimp only [symmetrizedTreeAvg]
                  conv_lhs => rw [hc_avg]
                  rw [← mul_add, ← Finset.sum_add_distrib]
              _ ≤ ((2 : ℝ)⁻¹ ^ k) * ∑ ε : Fin k → Bool,
                    ∑ y' ∈ s, q y' * sSup {r' : ℝ | ∃ a ∈ I,
                      r' = -(L a - (ℓ a x y' - ℓ a x y)) +
                        treeDiffSum ℓ xTree yTree y'Tree ε a} :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun ε _ ↦ hε_bound ε) (by positivity)
              _ = ∑ y' ∈ s, q y' *
                    symmetrizedTreeAvg ℓ I (fun a' ↦ L a' - (ℓ a' x y' - ℓ a' x y))
                      xTree yTree y'Tree := by
                  rw [Finset.sum_comm, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y' _ ↦ ?_
                  dsimp only [symmetrizedTreeAvg]; rw [← Finset.mul_sum]; ring
              _ ≤ ∑ y' ∈ s, q y' * G y y' :=
                  Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
                    (le_csSup (symmetrizedTreeValue_bddAbove hℓ k hI (M := M + 2 * B) fun a' ↦ by
                      linarith [hL a', hℓ a' x y', hℓ a' x y,
                        abs_sub (ℓ a' x y') (ℓ a' x y),
                        abs_sub (L a') (ℓ a' x y' - ℓ a' x y)]) ⟨xTree, yTree, y'Tree, rfl⟩)
                    (hq_nonneg y')
          linarith
        linarith
      have hpair_le : ∀ y y' : Y,
          (2 : ℝ)⁻¹ * (G y y' + G y' y) ≤ symmetrizedTreeValue ℓ (k + 1) I L := fun y y' ↦ by
        have hbdd_next := symmetrizedTreeValue_bddAbove hℓ (k + 1) hI hL
        have hrew : G y' y =
            symmetrizedTreeValue ℓ k I (fun a' ↦ L a' + (ℓ a' x y' - ℓ a' x y)) :=
          congrArg (symmetrizedTreeValue ℓ k I) (funext fun a' ↦ by ring)
        rw [hrew]
        have hL_le : ∀ (xR : BinaryTree X k) (yR y'R : BinaryTree Y k),
            G y y' ≤ 2 * symmetrizedTreeValue ℓ (k + 1) I L -
              symmetrizedTreeAvg ℓ I (fun a' ↦ L a' + (ℓ a' x y' - ℓ a' x y))
                xR yR y'R := fun xR yR y'R ↦
          csSup_le ⟨_, xT0, yT0, yT0, rfl⟩ fun _ ⟨xL, yL, y'L, hr⟩ ↦ by
            have hle : symmetrizedTreeAvg ℓ I L
                (glueTree x xL xR) (glueTree y yL yR) (glueTree y' y'L y'R) ≤
                symmetrizedTreeValue ℓ (k + 1) I L :=
              le_csSup hbdd_next
                ⟨glueTree x xL xR, glueTree y yL yR, glueTree y' y'L y'R, rfl⟩
            rw [symmetrizedTreeAvg_glue] at hle; linarith [hr]
        have hR_le : symmetrizedTreeValue ℓ k I (fun a' ↦ L a' + (ℓ a' x y' - ℓ a' x y)) ≤
            2 * symmetrizedTreeValue ℓ (k + 1) I L - G y y' :=
          csSup_le ⟨_, xT0, yT0, yT0, rfl⟩ fun _ ⟨xR, yR, y'R, hr⟩ ↦ by
            linarith [hL_le xR yR y'R, hr]
        linarith
      have hdbl : c + ∑ y ∈ s, q y * minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y) ≤
          ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * G y y' := by
        calc c + ∑ y ∈ s, q y * minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y)
            = ∑ y ∈ s, q y * (c + minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y)) := by
              have hc' : c = ∑ y ∈ s, q y * c := by rw [← Finset.sum_mul, hsum_q, one_mul]
              conv_lhs => rw [hc']
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
          _ ≤ ∑ y ∈ s, q y * ∑ y' ∈ s, q y' * G y y' :=
              Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hF y hy) (hq_nonneg y)
          _ = ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * G y y' := Finset.sum_congr rfl fun y _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y' _ ↦ by ring
      have hswap : ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * G y y' =
          ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * G y' y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring
      have hsym : ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * G y y' =
          ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * ((2 : ℝ)⁻¹ * (G y y' + G y' y)) := by
        have h2 : (∑ y ∈ s, ∑ y' ∈ s, q y * q y' * G y y') +
            (∑ y ∈ s, ∑ y' ∈ s, q y * q y' * G y' y) =
            2 * ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * ((2 : ℝ)⁻¹ * (G y y' + G y' y)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y' _ ↦ by ring
        linarith [hswap, h2]
      have hqq_sum : ∑ y ∈ s, ∑ y' ∈ s, q y * q y' = 1 := by
        calc ∑ y ∈ s, ∑ y' ∈ s, q y * q y'
            = ∑ y ∈ s, q y * ∑ y' ∈ s, q y' :=
              Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
          _ = 1 := by rw [hsum_q]; simp [hsum_q]
      calc c + ∑ y ∈ s, q y * minimaxGameValue ℓ k (I ∩ S) (fun a' ↦ L a' + ℓ a' x y)
          ≤ ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * ((2 : ℝ)⁻¹ * (G y y' + G y' y)) := by
            rw [← hsym]; exact hdbl
        _ ≤ ∑ y ∈ s, ∑ y' ∈ s, q y * q y' * symmetrizedTreeValue ℓ (k + 1) I L :=
            Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun y' _ ↦
              mul_le_mul_of_nonneg_left (hpair_le y y') (mul_nonneg (hq_nonneg y) (hq_nonneg y'))
        _ = (∑ y ∈ s, ∑ y' ∈ s, q y * q y') * symmetrizedTreeValue ℓ (k + 1) I L := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul ..).symm
        _ = symmetrizedTreeValue ℓ (k + 1) I L := by rw [hqq_sum, one_mul]

private def negTree {α : Type*} {T : ℕ} (tree : BinaryTree α T) : BinaryTree α T :=
  fun t p ↦ tree t fun s ↦ !p s

private def negSigns (T : ℕ) : Equiv.Perm (Fin T → Bool) where
  toFun ε := fun t ↦ !ε t
  invFun ε := fun t ↦ !ε t
  left_inv ε := by ext t; simp
  right_inv ε := by ext t; simp

private lemma symmetrizedTreeValue_univ_zero_le {A X Y : Type*} [Nonempty A] [Nonempty X]
    [Nonempty Y] {ℓ : A → X → Y → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hℓ : ∀ a x y, |ℓ a x y| ≤ B) (T : ℕ) :
    symmetrizedTreeValue ℓ T Set.univ 0 ≤ 2 * sequentialRademacherComplexity ℓ T := by
  obtain ⟨xT0⟩ := nonempty_binaryTree (α := X) T
  obtain ⟨yT0⟩ := nonempty_binaryTree (α := Y) T
  refine csSup_le ⟨_, xT0, yT0, yT0, rfl⟩ ?_
  rintro r ⟨xTree, yTree, y'Tree, rfl⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hε_le : ∀ ε : Fin T → Bool,
      sSup {r' : ℝ | ∃ a ∈ (Set.univ : Set A),
        r' = -(0 : A → ℝ) a + treeDiffSum ℓ xTree yTree y'Tree ε a} ≤
      sequentialRademacherSum ℓ xTree y'Tree ε +
        sequentialRademacherSum ℓ (negTree xTree) (negTree yTree) (negSigns T ε) := fun ε ↦
    csSup_le ⟨_, a₀, trivial, rfl⟩ fun r' ⟨a, _, hr'⟩ ↦ by
      have h1 : ∑ t : Fin T,
          rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt y'Tree ε t) ≤
          sequentialRademacherSum ℓ xTree y'Tree ε :=
        le_csSup (sequentialRademacherSum_bddAbove hℓ xTree y'Tree ε) ⟨a, rfl⟩
      have h2 : ∑ t : Fin T, rademacherSign (negSigns T ε t) *
          ℓ a (treeAt (negTree xTree) (negSigns T ε) t)
              (treeAt (negTree yTree) (negSigns T ε) t) ≤
          sequentialRademacherSum ℓ (negTree xTree) (negTree yTree) (negSigns T ε) :=
        le_csSup (sequentialRademacherSum_bddAbove hℓ (negTree xTree) (negTree yTree)
          (negSigns T ε)) ⟨a, rfl⟩
      have h2_eq : ∑ t : Fin T, rademacherSign (negSigns T ε t) *
          ℓ a (treeAt (negTree xTree) (negSigns T ε) t)
              (treeAt (negTree yTree) (negSigns T ε) t) =
          -(∑ t : Fin T,
            rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by
          simp [treeAt, negTree, negSigns, rademacherSign_not]
      have hdiff : -(0 : A → ℝ) a + treeDiffSum ℓ xTree yTree y'Tree ε a =
          (∑ t : Fin T, rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt y'Tree ε t)) -
          (∑ t : Fin T, rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)) := by
        simp only [Pi.zero_apply, neg_zero, zero_add, treeDiffSum, mul_sub,
          Finset.sum_sub_distrib]
      rw [hr']; linarith
  have hbdd_rc := sequentialRademacherComplexity_bddAbove hB hℓ T
  have havg1 : ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool,
      sequentialRademacherSum ℓ xTree y'Tree ε ≤ sequentialRademacherComplexity ℓ T :=
    le_csSup hbdd_rc ⟨xTree, y'Tree, rfl⟩
  have havg2 : ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool,
      sequentialRademacherSum ℓ (negTree xTree) (negTree yTree) (negSigns T ε) ≤
      sequentialRademacherComplexity ℓ T := by
    rw [Equiv.sum_comp (negSigns T)
      (fun ε ↦ sequentialRademacherSum ℓ (negTree xTree) (negTree yTree) ε)]
    exact le_csSup hbdd_rc ⟨negTree xTree, negTree yTree, rfl⟩
  calc symmetrizedTreeAvg ℓ Set.univ 0 xTree yTree y'Tree
      ≤ ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool,
          (sequentialRademacherSum ℓ xTree y'Tree ε +
            sequentialRademacherSum ℓ (negTree xTree) (negTree yTree) (negSigns T ε)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hε_le ε) (by positivity)
    _ = ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool, sequentialRademacherSum ℓ xTree y'Tree ε +
        ((2 : ℝ)⁻¹ ^ T) * ∑ ε : Fin T → Bool,
          sequentialRademacherSum ℓ (negTree xTree) (negTree yTree) (negSigns T ε) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ 2 * sequentialRademacherComplexity ℓ T := by linarith

/-- **Causal Radon-state strategy achieving $2\,\mathfrak{R}_T(\ell)$ minimax regret**: for any
compact topological action space $A$, arbitrary nonempty context/outcome spaces $X, Y$, bounded
continuous-in-$A$ loss $\ell$, and horizon $T$, there exists a causal strategy outputting a Radon
probability state $\varphi_t \in \mathrm{radonProbStates}(A_t)$ at each round $t$ whose cumulative
regret against every time-varying closed action-set sequence with nonempty intersection is at most
$2\,\mathfrak{R}_T(\ell)$. -/
theorem exists_causal_radonState_strategy_regret_le_two_mul_sequentialRademacher
    {A X Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] [Nonempty X] [Nonempty Y]
    {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ_bdd : ∀ a x y, |ℓ a x y| ≤ B)
    (hℓ_cont : ∀ x y, Continuous fun a ↦ ℓ a x y)
    (T : ℕ) :
    ∃ φ : ∀ t : Fin T, (Fin t.val → X × Set A × Y) → X → Set A → WeakDual ℝ C(A, ℝ),
      (∀ t h x S, IsClosed S → S.Nonempty → φ t h x S ∈ radonProbStates S) ∧
      ∀ (x : Fin T → X) (A_seq : Fin T → Set A) (y : Fin T → Y),
        (∀ t, IsClosed (A_seq t)) → (⋂ t : Fin T, A_seq t).Nonempty →
        (∑ t : Fin T,
          φ t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
            A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
            (x t) (A_seq t) ⟨fun a ↦ ℓ a (x t) (y t), hℓ_cont (x t) (y t)⟩) -
          sInf {r : ℝ | ∃ a ∈ ⋂ t : Fin T, A_seq t, r = ∑ t : Fin T, ℓ a (x t) (y t)} ≤
        2 * sequentialRademacherComplexity ℓ T := by
  classical
  have hB : 0 ≤ B := by
    obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact (abs_nonneg _).trans (hℓ_bdd a₀ x₀ y₀)
  let histInter : ∀ {m : ℕ}, (Fin m → X × Set A × Y) → Set A := fun hist ↦ ⋂ s, (hist s).2.1
  let histLoss : ∀ {m : ℕ}, (Fin m → X × Set A × Y) → A → ℝ :=
    fun hist a ↦ ∑ s, ℓ a (hist s).1 (hist s).2.2
  have histLoss_bdd : ∀ {m : ℕ} (hist : Fin m → X × Set A × Y) (a : A),
      |histLoss hist a| ≤ m * B := fun {m} hist a ↦ by
    calc |∑ s : Fin m, ℓ a (hist s).1 (hist s).2.2|
        ≤ ∑ s : Fin m, |ℓ a (hist s).1 (hist s).2.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin m, B := Finset.sum_le_sum fun s _ ↦ hℓ_bdd _ _ _
      _ = m * B := by simp
  have hex : ∀ (t : Fin T) (hist : Fin t.val → X × Set A × Y) (x_t : X) (S : Set A),
      IsClosed S → (histInter hist ∩ S).Nonempty →
      ∃ φStar ∈ radonProbStates S, ∀ y_t : Y,
        φStar ⟨fun a ↦ ℓ a x_t y_t, hℓ_cont x_t y_t⟩ +
          minimaxGameValue ℓ (T - 1 - t.val) (histInter hist ∩ S)
            (fun a ↦ histLoss hist a + ℓ a x_t y_t) ≤
        minimaxStepValue ℓ (minimaxGameValue ℓ (T - 1 - t.val))
          (histInter hist) (histLoss hist) x_t S := fun t hist x_t S _ hIS ↦
    exists_radonProbState_oneStep_minimax (hIS.mono Set.inter_subset_right)
      (fun y_t ↦ hℓ_cont x_t y_t) (fun a y_t ↦ hℓ_bdd a x_t y_t)
      (Mψ := (t.val * B + B) + 2 * (T - 1 - t.val : ℕ) * B) fun y_t ↦
        abs_minimaxGameValue_le hB hℓ_bdd (T - 1 - t.val) hIS (by positivity) fun a ↦
          (abs_add_le _ _).trans (add_le_add (histLoss_bdd hist a) (hℓ_bdd a x_t y_t))
  let strat : ∀ t : Fin T, (Fin t.val → X × Set A × Y) → X → Set A → WeakDual ℝ C(A, ℝ) :=
    fun t hist x_t S ↦
      if h : IsClosed S ∧ (histInter hist ∩ S).Nonempty then (hex t hist x_t S h.1 h.2).choose
      else if hne : S.Nonempty then evalState hne.some
      else evalState (Classical.arbitrary A)
  refine ⟨strat, ?_, ?_⟩
  · intro t hist x_t S _ hSne
    dsimp only [strat]
    split_ifs with h1
    · exact (hex t hist x_t S h1.1 h1.2).choose_spec.1
    · exact evalState_mem_radonProbStates hSne.some_mem
  · intro x A_seq y hAcl hAinter
    let prefInter : ∀ k : ℕ, k ≤ T → Set A :=
      fun k hk ↦ ⋂ s : Fin k, A_seq ⟨s.val, lt_of_lt_of_le s.isLt hk⟩
    let prefLoss : ∀ k : ℕ, k ≤ T → A → ℝ :=
      fun k hk a ↦ ∑ s : Fin k, ℓ a (x ⟨s.val, lt_of_lt_of_le s.isLt hk⟩)
        (y ⟨s.val, lt_of_lt_of_le s.isLt hk⟩)
    let V : ℕ → ℝ := fun k ↦
      if hk : k ≤ T then minimaxGameValue ℓ (T - k) (prefInter k hk) (prefLoss k hk) else 0
    have hprefInter_succ : ∀ t : Fin T,
        prefInter (t.val + 1) t.isLt = prefInter t.val t.isLt.le ∩ A_seq t := fun t ↦ by
      ext a
      simp only [prefInter, Set.mem_iInter, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨fun s ↦ h ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩,
        h ⟨t.val, Nat.lt_succ_self t.val⟩⟩, fun ⟨h1, h2⟩ s ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp s.isLt with hlt | heq
      · exact h1 ⟨s.val, hlt⟩
      · have hs : (⟨s.val, lt_of_lt_of_le s.isLt t.isLt⟩ : Fin T) = t := Fin.ext heq; rwa [hs]
    have hprefLoss_succ : ∀ t : Fin T,
        prefLoss (t.val + 1) t.isLt = fun a ↦
          prefLoss t.val t.isLt.le a + ℓ a (x t) (y t) := fun t ↦ by
      ext a; dsimp only [prefLoss]; rw [Fin.sum_univ_castSucc]; rfl
    have hround : ∀ t : Fin T,
        strat t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
          A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
          (x t) (A_seq t) ⟨fun a ↦ ℓ a (x t) (y t), hℓ_cont (x t) (y t)⟩ ≤
        V t.val - V (t.val + 1) := fun t ↦ by
      set hist : Fin t.val → X × Set A × Y := fun s ↦
        (x ⟨s.val, lt_trans s.isLt t.isLt⟩, A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩,
          y ⟨s.val, lt_trans s.isLt t.isLt⟩)
      have hIS : (histInter hist ∩ A_seq t).Nonempty := by
        change (prefInter t.val t.isLt.le ∩ A_seq t).Nonempty
        rw [← hprefInter_succ t]
        exact hAinter.mono fun a ha ↦ Set.mem_iInter.mpr fun s ↦
          Set.mem_iInter.mp ha ⟨s.val, lt_of_lt_of_le s.isLt t.isLt⟩
      have hcond : IsClosed (A_seq t) ∧ (histInter hist ∩ A_seq t).Nonempty := ⟨hAcl t, hIS⟩
      have hspec := (hex t hist (x t) (A_seq t) hcond.1 hcond.2).choose_spec.2 (y t)
      have hstrat : strat t hist (x t) (A_seq t) =
          (hex t hist (x t) (A_seq t) hcond.1 hcond.2).choose := by
        dsimp only [strat]; rw [dite_eq_left_of_eq_true (eq_true hcond)]
      rw [← hstrat] at hspec
      have hk_eq : T - t.val = (T - 1 - t.val) + 1 := by omega
      have hk_next : T - (t.val + 1) = T - 1 - t.val := by omega
      have hbdd_step : BddAbove {r : ℝ | ∃ (x' : X) (S' : Set A),
          IsClosed S' ∧ (histInter hist ∩ S').Nonempty ∧
          r = minimaxStepValue ℓ (minimaxGameValue ℓ (T - 1 - t.val))
            (histInter hist) (histLoss hist) x' S'} :=
        ⟨t.val * B + 2 * ((T - 1 - t.val) + 1 : ℕ) * B, fun r ⟨x', S', _, hIS', hr⟩ ↦ hr ▸
          (abs_le.mp (abs_minimaxStepValue_le (hIS'.mono Set.inter_subset_right) fun a y' ↦ by
            have h1 := abs_minimaxGameValue_le hB hℓ_bdd (T - 1 - t.val) hIS' (by positivity)
              (L := fun a' ↦ histLoss hist a' + ℓ a' x' y') (M := t.val * B + B) fun a' ↦
                (abs_add_le _ _).trans (add_le_add (histLoss_bdd hist a') (hℓ_bdd a' x' y'))
            have h2 := (abs_add_le _ _).trans (add_le_add (hℓ_bdd a x' y') h1)
            push_cast; linarith)).2⟩
      have hstep_le : minimaxStepValue ℓ (minimaxGameValue ℓ (T - 1 - t.val))
          (histInter hist) (histLoss hist) (x t) (A_seq t) ≤ V t.val := by
        dsimp only [V]; rw [dite_eq_left_of_eq_true (eq_true t.isLt.le), hk_eq]
        exact le_csSup hbdd_step ⟨x t, A_seq t, hAcl t, hIS, rfl⟩
      have ht_succ : t.val + 1 ≤ T := t.isLt
      have hVnext : V (t.val + 1) =
          minimaxGameValue ℓ (T - 1 - t.val) (histInter hist ∩ A_seq t)
            (fun a ↦ histLoss hist a + ℓ a (x t) (y t)) := by
        dsimp only [V]
        rw [dite_eq_left_of_eq_true (eq_true ht_succ), hk_next, hprefInter_succ t, hprefLoss_succ t]
      linarith
    have htele : (∑ t : Fin T,
        strat t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
          A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
          (x t) (A_seq t) ⟨fun a ↦ ℓ a (x t) (y t), hℓ_cont (x t) (y t)⟩) ≤ V 0 - V T := by
      calc _ ≤ ∑ t : Fin T, (V t.val - V (t.val + 1)) := Finset.sum_le_sum fun t _ ↦ hround t
        _ = ∑ i ∈ Finset.range T, (V i - V (i + 1)) :=
            Fin.sum_univ_eq_sum_range (fun i ↦ V i - V (i + 1)) T
        _ = V 0 - V T := Finset.sum_range_sub' V T
    have hV0 : V 0 = minimaxGameValue ℓ T Set.univ 0 := by
      have hI0 : prefInter 0 (Nat.zero_le T) = Set.univ := by ext a; simp [prefInter]
      have hL0 : prefLoss 0 (Nat.zero_le T) = 0 := by ext a; simp [prefLoss]
      dsimp only [V]
      rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le T)), Nat.sub_zero, hI0, hL0]
    have hVT : V T = -sInf {r : ℝ | ∃ a ∈ ⋂ t : Fin T, A_seq t,
        r = ∑ t : Fin T, ℓ a (x t) (y t)} := by
      have hIT : prefInter T le_rfl = ⋂ t : Fin T, A_seq t := by ext a; simp [prefInter]
      have hLT : prefLoss T le_rfl = fun a ↦ ∑ t : Fin T, ℓ a (x t) (y t) := by
        ext a; simp [prefLoss]
      have hneg_set : {r : ℝ | ∃ a ∈ ⋂ t : Fin T, A_seq t,
          r = -∑ t : Fin T, ℓ a (x t) (y t)} =
          -{r : ℝ | ∃ a ∈ ⋂ t : Fin T, A_seq t, r = ∑ t : Fin T, ℓ a (x t) (y t)} := by
        ext r; simp only [Set.mem_neg, Set.mem_ofPred_eq]
        exact ⟨fun ⟨a, ha, hr⟩ ↦ ⟨a, ha, by linarith⟩, fun ⟨a, ha, hr⟩ ↦ ⟨a, ha, by linarith⟩⟩
      dsimp only [V]
      rw [dite_eq_left_of_eq_true (eq_true (le_refl T)), Nat.sub_self, hIT, hLT, minimaxGameValue,
        hneg_set, Real.sSup_neg]
    have hV0_le : minimaxGameValue ℓ T Set.univ 0 ≤ 2 * sequentialRademacherComplexity ℓ T :=
      (minimaxGameValue_le_symmetrizedTreeValue hB hℓ_bdd T Set.univ_nonempty
        le_rfl (M := 0) fun _ ↦ by simp).trans
        (symmetrizedTreeValue_univ_zero_le hB hℓ_bdd T)
    linarith

/-- **Causal regular Borel probability measure strategy achieving $2\,\mathfrak{R}_T(\ell)$
minimax regret**: on any compact Hausdorff Borel space $A$, there exists a causal strategy
producing regular Borel probability measures $p_t$ supported on each closed nonempty $A_t$
($p_t(A_t^c) = 0$) whose expected cumulative regret against any time-varying closed action-set
sequence with nonempty intersection is at most $2\,\mathfrak{R}_T(\ell)$. -/
theorem exists_causal_radon_strategy_regret_le_two_mul_sequentialRademacher
    {A X Y : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [Nonempty X] [Nonempty Y]
    {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ_bdd : ∀ a x y, |ℓ a x y| ≤ B)
    (hℓ_cont : ∀ x y, Continuous fun a ↦ ℓ a x y)
    (T : ℕ) :
    ∃ p : ∀ t : Fin T, (Fin t.val → X × Set A × Y) → X → Set A → Measure A,
      (∀ t h x S, IsClosed S → S.Nonempty →
        IsProbabilityMeasure (p t h x S) ∧ (p t h x S).Regular ∧ p t h x S Sᶜ = 0) ∧
      ∀ (x : Fin T → X) (A_seq : Fin T → Set A) (y : Fin T → Y),
        (∀ t, IsClosed (A_seq t)) → (⋂ t : Fin T, A_seq t).Nonempty →
        (∑ t : Fin T,
          ∫ a, ℓ a (x t) (y t) ∂(p t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
            A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
            (x t) (A_seq t))) -
          sInf {r : ℝ | ∃ a ∈ ⋂ t : Fin T, A_seq t, r = ∑ t : Fin T, ℓ a (x t) (y t)} ≤
        2 * sequentialRademacherComplexity ℓ T := by
  classical
  obtain ⟨φ, hφ_mem, hφ_regret⟩ :=
    exists_causal_radonState_strategy_regret_le_two_mul_sequentialRademacher hℓ_bdd hℓ_cont T
  let p : ∀ t : Fin T, (Fin t.val → X × Set A × Y) → X → Set A → Measure A :=
    fun t h x S ↦
      if hc : IsClosed S ∧ S.Nonempty then
        (exists_regular_probMeasure_of_mem_radonProbStates (hφ_mem t h x S hc.1 hc.2)).choose
      else Measure.dirac (Classical.arbitrary A)
  refine ⟨p, fun t h x S hScl hSne ↦ ?_, fun x A_seq y hAcl hAinter ↦ ?_⟩
  · have hc : IsClosed S ∧ S.Nonempty := ⟨hScl, hSne⟩
    dsimp only [p]; rw [dite_eq_left_of_eq_true (eq_true hc)]
    have hs := (exists_regular_probMeasure_of_mem_radonProbStates
      (hφ_mem t h x S hScl hSne)).choose_spec
    exact ⟨hs.1, hs.2.1, hs.2.2.2 hScl⟩
  · have hsum_eq : (∑ t : Fin T,
        ∫ a, ℓ a (x t) (y t) ∂(p t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
          A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
          (x t) (A_seq t))) =
      ∑ t : Fin T,
        φ t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
          A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
          (x t) (A_seq t) ⟨fun a ↦ ℓ a (x t) (y t), hℓ_cont (x t) (y t)⟩ :=
      Finset.sum_congr rfl fun t _ ↦ by
        have hc : IsClosed (A_seq t) ∧ (A_seq t).Nonempty :=
          ⟨hAcl t, hAinter.mono (Set.iInter_subset A_seq t)⟩
        dsimp only [p]; rw [dite_eq_left_of_eq_true (eq_true hc)]
        exact (exists_regular_probMeasure_of_mem_radonProbStates
          (hφ_mem t _ (x t) (A_seq t) hc.1 hc.2)).choose_spec.2.2.1
          ⟨fun a ↦ ℓ a (x t) (y t), hℓ_cont (x t) (y t)⟩
    rw [hsum_eq]; exact hφ_regret x A_seq y hAcl hAinter

/-- **Finite-action `PMF` specialization**: for any nonempty finite action space `A` (with no
topology required from the caller) and bounded loss $\ell$, there exists a causal strategy
outputting `PMF A` distributions supported on each nonempty action set $A_t$ whose expected
cumulative regret against any time-varying action-set sequence with nonempty intersection is at
most $2\,\mathfrak{R}_T(\ell)$. -/
theorem exists_causal_pmf_strategy_regret_le_two_mul_sequentialRademacher
    {A X Y : Type*} [Fintype A] [Nonempty A] [Nonempty X] [Nonempty Y]
    {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ_bdd : ∀ a x y, |ℓ a x y| ≤ B)
    (T : ℕ) :
    ∃ p : ∀ t : Fin T, (Fin t.val → X × Set A × Y) → X → Set A → PMF A,
      (∀ t h x S, S.Nonempty → (p t h x S).support ⊆ S) ∧
      ∀ (x : Fin T → X) (A_seq : Fin T → Set A) (y : Fin T → Y),
        (⋂ t : Fin T, A_seq t).Nonempty →
        (∑ t : Fin T, ∑ a : A,
          (p t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
            A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
            (x t) (A_seq t) a).toReal * ℓ a (x t) (y t)) -
          sInf {r : ℝ | ∃ a ∈ ⋂ t : Fin T, A_seq t, r = ∑ t : Fin T, ℓ a (x t) (y t)} ≤
        2 * sequentialRademacherComplexity ℓ T := by
  classical
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have _ : CompactSpace A := Finite.compactSpace
  have hℓ_cont : ∀ x y, Continuous fun a : A ↦ ℓ a x y := fun _ _ ↦ continuous_of_discreteTopology
  obtain ⟨φ, hφ_mem, hφ_regret⟩ :=
    exists_causal_radonState_strategy_regret_le_two_mul_sequentialRademacher hℓ_bdd hℓ_cont T
  let δ : A → C(A, ℝ) := fun a ↦ ⟨fun b ↦ if b = a then 1 else 0, continuous_of_discreteTopology⟩
  have hδ_sum : (∑ a : A, δ a) = (1 : C(A, ℝ)) := by ext b; simp [δ]
  have hstate_pmf : ∀ (S : Set A) (ψ : WeakDual ℝ C(A, ℝ)), ψ ∈ radonProbStates S →
      ∃ q : PMF A, q.support ⊆ S ∧
        ∀ f : A → ℝ, ∑ a : A, (q a).toReal * f a = ψ ⟨f, continuous_of_discreteTopology⟩ := by
    intro S ψ hψ
    have hnonneg : ∀ a : A, 0 ≤ ψ (δ a) := fun a ↦
      radonProbStates_nonneg hψ fun b ↦ by dsimp only [δ]; split_ifs <;> norm_num
    have hsum_enn : ∑ a : A, ENNReal.ofReal (ψ (δ a)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg a), ← map_sum, hδ_sum,
        (mem_radonProbStates_iff.mp hψ).1, ENNReal.ofReal_one]
    refine ⟨PMF.ofFintype (fun a ↦ ENNReal.ofReal (ψ (δ a))) hsum_enn, ?_, ?_⟩
    · intro a ha
      rw [PMF.mem_support_iff, PMF.ofFintype_apply] at ha
      by_contra haS
      have hzero : ψ (δ a) = 0 := by
        simpa using radonProbStates_congr_on hψ (f := δ a) (g := 0) fun b hb ↦ by
          have hba : b ≠ a := fun hEq ↦ haS (hEq ▸ hb)
          change (if b = a then (1 : ℝ) else 0) = 0; simp [hba]
      exact ha (by simp [hzero])
    · intro f
      have hf_decomp : (⟨f, continuous_of_discreteTopology⟩ : C(A, ℝ)) =
          ∑ a : A, f a • δ a := by ext b; simp [δ]
      rw [hf_decomp, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnonneg a),
          map_smul, smul_eq_mul, mul_comm]
  let p : ∀ t : Fin T, (Fin t.val → X × Set A × Y) → X → Set A → PMF A :=
    fun t h x S ↦
      if hne : S.Nonempty then
        (hstate_pmf S (φ t h x S) (hφ_mem t h x S (isClosed_discrete S) hne)).choose
      else PMF.pure (Classical.arbitrary A)
  refine ⟨p, fun t h x S hSne ↦ ?_, fun x A_seq y hAinter ↦ ?_⟩
  · dsimp only [p]; rw [dite_eq_left_of_eq_true (eq_true hSne)]
    exact (hstate_pmf S (φ t h x S) (hφ_mem t h x S (isClosed_discrete S) hSne)).choose_spec.1
  · have hsum_eq : (∑ t : Fin T, ∑ a : A,
        (p t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
          A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
          (x t) (A_seq t) a).toReal * ℓ a (x t) (y t)) =
      ∑ t : Fin T,
        φ t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
          A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
          (x t) (A_seq t) ⟨fun a ↦ ℓ a (x t) (y t), hℓ_cont (x t) (y t)⟩ :=
      Finset.sum_congr rfl fun t _ ↦ by
        have hne : (A_seq t).Nonempty := hAinter.mono (Set.iInter_subset A_seq t)
        dsimp only [p]; rw [dite_eq_left_of_eq_true (eq_true hne)]
        exact (hstate_pmf (A_seq t) _ (hφ_mem t _ (x t) (A_seq t)
          (isClosed_discrete _) hne)).choose_spec.2 (fun a ↦ ℓ a (x t) (y t))
    rw [hsum_eq]; exact hφ_regret x A_seq y (fun t ↦ isClosed_discrete (A_seq t)) hAinter

end MinimaxRegret

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- Concrete non-degenerate intended-domain witness on `Fin 2` at horizon $T = 2$: the binary
signed-parity loss satisfies $|\ell| \le 1$, has exact nonzero sequential Rademacher complexity
$\mathfrak{R}_2(\ell) = 1$, and admits a causal `PMF (Fin 2)` strategy satisfying the
$2\,\mathfrak{R}_2(\ell)$ regret bound uniformly over time-varying action-set sequences. -/
theorem exists_nontrivial_sequentialRademacher_witness :
    let ℓ : Fin 2 → Bool → Bool → ℝ :=
      fun a x y ↦ if a = 0 then rademacherSign (xor x y) else -rademacherSign (xor x y)
    (∀ a x y, |ℓ a x y| ≤ 1) ∧
    sequentialRademacherComplexity ℓ 2 = 1 ∧
    0 < sequentialRademacherComplexity ℓ 2 ∧
    ∃ p : ∀ t : Fin 2, (Fin t.val → Bool × Set (Fin 2) × Bool) → Bool → Set (Fin 2) → PMF (Fin 2),
      (∀ t h x S, S.Nonempty → (p t h x S).support ⊆ S) ∧
      ∀ (x : Fin 2 → Bool) (A_seq : Fin 2 → Set (Fin 2)) (y : Fin 2 → Bool),
        (⋂ t : Fin 2, A_seq t).Nonempty →
        (∑ t : Fin 2, ∑ a : Fin 2,
          (p t (fun s ↦ (x ⟨s.val, lt_trans s.isLt t.isLt⟩,
            A_seq ⟨s.val, lt_trans s.isLt t.isLt⟩, y ⟨s.val, lt_trans s.isLt t.isLt⟩))
            (x t) (A_seq t) a).toReal * ℓ a (x t) (y t)) -
          sInf {r : ℝ | ∃ a ∈ ⋂ t : Fin 2, A_seq t, r = ∑ t : Fin 2, ℓ a (x t) (y t)} ≤
        2 * sequentialRademacherComplexity ℓ 2 := by
  dsimp only
  let ℓ : Fin 2 → Bool → Bool → ℝ :=
    fun a x y ↦ if a = 0 then rademacherSign (xor x y) else -rademacherSign (xor x y)
  have hℓ_bdd : ∀ a x y, |ℓ a x y| ≤ 1 := fun a x y ↦ by
    dsimp only [ℓ]; split_ifs <;> simp [abs_rademacherSign]
  have hsum_exact : ∀ (xTree : BinaryTree Bool 2) (yTree : BinaryTree Bool 2),
      ((2 : ℝ)⁻¹ ^ 2) * ∑ ε : Fin 2 → Bool, sequentialRademacherSum ℓ xTree yTree ε = 1 := by
    intro xTree yTree
    have hpair : ∀ ε : Fin 2 → Bool,
        sequentialRademacherSum ℓ xTree yTree ε =
          |rademacherSign (ε 0) * rademacherSign (xor (xTree 0 Fin.elim0) (yTree 0 Fin.elim0)) +
           rademacherSign (ε 1) *
             rademacherSign (xor (xTree 1 fun _ ↦ ε 0) (yTree 1 fun _ ↦ ε 0))| := fun ε ↦ by
      rw [sequentialRademacherSum_def]
      set v : ℝ :=
        rademacherSign (ε 0) * rademacherSign (xor (xTree 0 Fin.elim0) (yTree 0 Fin.elim0)) +
        rademacherSign (ε 1) *
          rademacherSign (xor (xTree 1 fun _ ↦ ε 0) (yTree 1 fun _ ↦ ε 0))
      have h0 : (fun s : Fin (0 : Fin 2).val ↦
          ε ⟨s.val, lt_trans s.isLt (0 : Fin 2).isLt⟩) = Fin.elim0 := by
        ext s; exact Fin.elim0 s
      have h1 : (fun s : Fin (1 : Fin 2).val ↦ ε ⟨s.val, lt_trans s.isLt (1 : Fin 2).isLt⟩) =
          fun _ ↦ ε 0 := by ext s; fin_cases s; rfl
      have ha0 : ∑ t : Fin 2, rademacherSign (ε t) * ℓ 0 (treeAt xTree ε t) (treeAt yTree ε t) =
          v := by rw [Fin.sum_univ_two]; dsimp only [treeAt, ℓ, v]; rw [h0, h1]; simp
      have ha1 : ∑ t : Fin 2, rademacherSign (ε t) * ℓ 1 (treeAt xTree ε t) (treeAt yTree ε t) =
          -v := by
        rw [Fin.sum_univ_two]; dsimp only [treeAt, ℓ, v]; rw [h0, h1]; simp; ring
      have hset : {r : ℝ | ∃ a : Fin 2, r = ∑ t : Fin 2,
          rademacherSign (ε t) * ℓ a (treeAt xTree ε t) (treeAt yTree ε t)} = {v, -v} := by
        ext r
        refine ⟨fun ⟨a, hr⟩ ↦ by
            fin_cases a
            · exact Or.inl (hr.trans ha0)
            · exact Or.inr (hr.trans ha1),
          fun h ↦ h.elim (fun hr ↦ ⟨0, hr.trans ha0.symm⟩)
            (fun hr ↦ ⟨1, hr.trans ha1.symm⟩)⟩
      rw [hset, sSup_pair, ← abs_eq_max_neg]
    simp_rw [hpair]
    have hcomp := Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 ↦ Bool)
      (fun ε : Fin 2 → Bool ↦
        |rademacherSign (ε 0) * rademacherSign (xor (xTree 0 Fin.elim0) (yTree 0 Fin.elim0)) +
         rademacherSign (ε 1) *
           rademacherSign (xor (xTree 1 fun _ ↦ ε 0) (yTree 1 fun _ ↦ ε 0))|)
    rw [← hcomp, Fintype.sum_prod_type]
    have hinner : ∀ b0 : Bool,
        ∑ ε1 : Fin 1 → Bool,
          |rademacherSign (Fin.cons (α := fun _ ↦ Bool) b0 ε1 0) *
              rademacherSign (xor (xTree 0 Fin.elim0) (yTree 0 Fin.elim0)) +
           rademacherSign (Fin.cons (α := fun _ ↦ Bool) b0 ε1 1) *
              rademacherSign (xor (xTree 1 fun _ ↦ Fin.cons (α := fun _ ↦ Bool) b0 ε1 0)
                (yTree 1 fun _ ↦ Fin.cons (α := fun _ ↦ Bool) b0 ε1 0))| = 2 := fun b0 ↦ by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
      simp only [Fin.cons_zero, Fin.cons_one, Equiv.funUnique_symm_apply, Fintype.sum_bool]
      cases b0 <;>
        cases xor (xTree 0 Fin.elim0) (yTree 0 Fin.elim0) <;>
        cases xor (xTree 1 fun _ ↦ true) (yTree 1 fun _ ↦ true) <;>
        cases xor (xTree 1 fun _ ↦ false) (yTree 1 fun _ ↦ false) <;>
        norm_num
    simp only [Fin.consEquiv_apply, hinner, Fintype.sum_bool]
    norm_num
  have hrc : sequentialRademacherComplexity ℓ 2 = 1 := by
    rw [sequentialRademacherComplexity_def]
    have hset : {r : ℝ | ∃ (xTree : BinaryTree Bool 2) (yTree : BinaryTree Bool 2),
        r = ((2 : ℝ)⁻¹ ^ 2) * ∑ ε : Fin 2 → Bool, sequentialRademacherSum ℓ xTree yTree ε} =
        {1} := by
      ext r
      refine ⟨fun ⟨xT, yT, hr⟩ ↦ hr.trans (hsum_exact xT yT),
        fun hr ↦ ⟨fun _ _ ↦ false, fun _ _ ↦ false, hr.trans (hsum_exact _ _).symm⟩⟩
    rw [hset, csSup_singleton]
  exact ⟨hℓ_bdd, hrc, by linarith,
    exists_causal_pmf_strategy_regret_le_two_mul_sequentialRademacher hℓ_bdd 2⟩

end Witness

end ProbabilityTheory
