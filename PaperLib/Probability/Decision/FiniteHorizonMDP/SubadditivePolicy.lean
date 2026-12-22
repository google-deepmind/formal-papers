module

public import PaperLib.Probability.Decision.FiniteHorizonMDP.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Subadditive Dynamic Programming and Puterman's Monotone Optimal Policy Theorem

Bivariate subadditivity and superadditivity, discrete upper-tail transition kernels, exact
discrete Abel summation by parts, first-order stochastic dominance, expectation preservation of
subadditivity, Topkis's antitone selection theorem, and Puterman's finite-horizon monotone optimal
policy theorem (together with the superadditive monotone dual and `Fin 2` sharpness witnesses).

## Main declarations

- `ProbabilityTheory.IsSubadditiveOn`, `ProbabilityTheory.IsSuperadditiveOn`: bivariate
  subadditivity (antitone differences) and superadditivity (isotone differences) on $S \times A'$.
- `ProbabilityTheory.pmfUpperTail`, `ProbabilityTheory.upperTailKernel`: discrete upper-tail
  distribution and Markov transition kernel $q_t(k \mid s, a) = \sum_{j \ge k} P_t(j \mid s, a)$.
- `ProbabilityTheory.pmf_expectation_eq_summation_by_parts`,
  `ProbabilityTheory.pmf_expectation_le_iff_pmfUpperTail_le`,
  `ProbabilityTheory.isSubadditiveOn_expectation_of_upperTail`,
  `ProbabilityTheory.isSuperadditiveOn_expectation_of_upperTail`: discrete summation by parts,
  first-order stochastic dominance, and preservation of subadditivity/superadditivity under
  expectation against monotone value functions.
- `ProbabilityTheory.topkisMaxRule`, `ProbabilityTheory.topkisMinRule`,
  `ProbabilityTheory.topkisMaxRule_antitone`, `ProbabilityTheory.topkisMinRule_antitone`:
  Topkis's antitone maximizer selection theorems for subadditive functions.
- `ProbabilityTheory.puterman_antitone_optimal_policy`,
  `ProbabilityTheory.puterman_monotone_optimal_policy_of_superadditive`: Puterman's finite-horizon
  monotone optimal policy theorem (subadditive antitone version and superadditive isotone dual),
  paired with `Fin 2` sharpness counterexamples.

## References

* Amin Asadi, Sarah Nurre Pinkley, *A Monotone Approximate Dynamic Programming Approach for the
  Stochastic Scheduling, Allocation, and Inventory Replenishment Problem: Applications to Drone
  and Electric Vehicle Battery Swap Stations*, arXiv:2105.07026 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Bivariate Subadditivity, Superadditivity, and Discrete Upper-Tail Kernels -/

section SubadditivityAndUpperTails

variable {S A : Type*}

/-- Bivariate subadditivity (antitone differences) of $g : S \times A \to \mathbb{R}$ on
$S \times A'$: for $s_1 \le s_2$ and $a_1 \le a_2$ in $A'$,
$g(s_2, a_2) + g(s_1, a_1) \le g(s_2, a_1) + g(s_1, a_2)$. -/
def IsSubadditiveOn [Preorder S] [Preorder A] (A' : Set A) (g : S → A → ℝ) : Prop :=
  ∀ ⦃s₁ s₂ : S⦄, s₁ ≤ s₂ → ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≤ a₂ →
    g s₂ a₂ + g s₁ a₁ ≤ g s₂ a₁ + g s₁ a₂

/-- Definitional unfolding of `ProbabilityTheory.IsSubadditiveOn`. -/
lemma isSubadditiveOn_def [Preorder S] [Preorder A] (A' : Set A) (g : S → A → ℝ) :
    IsSubadditiveOn A' g =
      (∀ ⦃s₁ s₂ : S⦄, s₁ ≤ s₂ → ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≤ a₂ →
        g s₂ a₂ + g s₁ a₁ ≤ g s₂ a₁ + g s₁ a₂) := (rfl)

/-- Characterization of `ProbabilityTheory.IsSubadditiveOn`. -/
@[simp, grind =]
lemma isSubadditiveOn_iff [Preorder S] [Preorder A] {A' : Set A} {g : S → A → ℝ} :
    IsSubadditiveOn A' g ↔
      ∀ ⦃s₁ s₂ : S⦄, s₁ ≤ s₂ → ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≤ a₂ →
        g s₂ a₂ + g s₁ a₁ ≤ g s₂ a₁ + g s₁ a₂ := Iff.rfl

/-- Bivariate superadditivity (isotone differences) of $g : S \times A \to \mathbb{R}$ on
$S \times A'$: for $s_1 \le s_2$ and $a_1 \le a_2$ in $A'$,
$g(s_2, a_1) + g(s_1, a_2) \le g(s_2, a_2) + g(s_1, a_1)$. -/
def IsSuperadditiveOn [Preorder S] [Preorder A] (A' : Set A) (g : S → A → ℝ) : Prop :=
  ∀ ⦃s₁ s₂ : S⦄, s₁ ≤ s₂ → ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≤ a₂ →
    g s₂ a₁ + g s₁ a₂ ≤ g s₂ a₂ + g s₁ a₁

/-- Definitional unfolding of `ProbabilityTheory.IsSuperadditiveOn`. -/
lemma isSuperadditiveOn_def [Preorder S] [Preorder A] (A' : Set A) (g : S → A → ℝ) :
    IsSuperadditiveOn A' g =
      (∀ ⦃s₁ s₂ : S⦄, s₁ ≤ s₂ → ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≤ a₂ →
        g s₂ a₁ + g s₁ a₂ ≤ g s₂ a₂ + g s₁ a₁) := (rfl)

/-- Characterization of `ProbabilityTheory.IsSuperadditiveOn`. -/
@[simp, grind =]
lemma isSuperadditiveOn_iff [Preorder S] [Preorder A] {A' : Set A} {g : S → A → ℝ} :
    IsSuperadditiveOn A' g ↔
      ∀ ⦃s₁ s₂ : S⦄, s₁ ≤ s₂ → ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≤ a₂ →
        g s₂ a₁ + g s₁ a₂ ≤ g s₂ a₂ + g s₁ a₁ := Iff.rfl

/-- Superadditivity of $g$ is equivalent to subadditivity of $-g$. -/
lemma isSubadditiveOn_neg_iff [Preorder S] [Preorder A] (A' : Set A) (g : S → A → ℝ) :
    IsSubadditiveOn A' (fun s a ↦ -g s a) ↔ IsSuperadditiveOn A' g := by
  simp only [isSubadditiveOn_iff, isSuperadditiveOn_iff]
  constructor <;> intro h s₁ s₂ hs a₁ ha₁ a₂ ha₂ ha <;> linarith [h hs a₁ ha₁ a₂ ha₂ ha]

/-- Reversing the action order converts superadditivity into subadditivity. -/
lemma isSubadditiveOn_orderDual_iff [Preorder S] [Preorder A] (A' : Set A) (g : S → A → ℝ) :
    IsSubadditiveOn (OrderDual.ofDual ⁻¹' A') (fun s (a : Aᵒᵈ) ↦ g s (OrderDual.ofDual a)) ↔
      IsSuperadditiveOn A' g := by
  simp only [isSubadditiveOn_iff, isSuperadditiveOn_iff, Set.mem_preimage]
  constructor
  · intro h s₁ s₂ hs a₁ ha₁ a₂ ha₂ ha
    exact h hs (OrderDual.toDual a₂) ha₂ (OrderDual.toDual a₁) ha₁ ha
  · intro h s₁ s₂ hs a₁ ha₁ a₂ ha₂ ha
    exact h hs (OrderDual.ofDual a₂) ha₂ (OrderDual.ofDual a₁) ha₁ ha

/-- Sum of two subadditive functions is subadditive. -/
lemma IsSubadditiveOn.add [Preorder S] [Preorder A] {A' : Set A} {g₁ g₂ : S → A → ℝ}
    (h₁ : IsSubadditiveOn A' g₁) (h₂ : IsSubadditiveOn A' g₂) :
    IsSubadditiveOn A' (fun s a ↦ g₁ s a + g₂ s a) :=
  fun _ _ hs a₁ ha₁ a₂ ha₂ ha ↦ by linarith [h₁ hs a₁ ha₁ a₂ ha₂ ha, h₂ hs a₁ ha₁ a₂ ha₂ ha]

/-- Sum of two superadditive functions is superadditive. -/
lemma IsSuperadditiveOn.add [Preorder S] [Preorder A] {A' : Set A} {g₁ g₂ : S → A → ℝ}
    (h₁ : IsSuperadditiveOn A' g₁) (h₂ : IsSuperadditiveOn A' g₂) :
    IsSuperadditiveOn A' (fun s a ↦ g₁ s a + g₂ s a) :=
  fun _ _ hs a₁ ha₁ a₂ ha₂ ha ↦ by linarith [h₁ hs a₁ ha₁ a₂ ha₂ ha, h₂ hs a₁ ha₁ a₂ ha₂ ha]

/-- Nonnegative scalar multiples preserve subadditivity. -/
lemma IsSubadditiveOn.const_smul [Preorder S] [Preorder A] {A' : Set A} {g : S → A → ℝ}
    (hg : IsSubadditiveOn A' g) {c : ℝ} (hc : 0 ≤ c) :
    IsSubadditiveOn A' (fun s a ↦ c * g s a) :=
  fun _ _ hs a₁ ha₁ a₂ ha₂ ha ↦ by nlinarith [hg hs a₁ ha₁ a₂ ha₂ ha]

/-- Separable functions $(s, a) \mapsto u(s) + w(a)$ are both subadditive and superadditive. -/
lemma isSubadditiveOn_separable [Preorder S] [Preorder A] (A' : Set A)
    (u : S → ℝ) (w : A → ℝ) :
    IsSubadditiveOn A' (fun s a ↦ u s + w a) ∧ IsSuperadditiveOn A' (fun s a ↦ u s + w a) :=
  ⟨fun _ _ _ _ _ _ _ _ ↦ by ring_nf; rfl, fun _ _ _ _ _ _ _ _ ↦ by ring_nf; rfl⟩

/-- Discrete upper-tail function $q_P(k) = \sum_{j \ge k} P(j)$ for a `PMF S`. -/
def pmfUpperTail [Fintype S] [Preorder S] (P : PMF S) (k : S) : ℝ :=
  have := Classical.propDecidable
  ∑ j ∈ Finset.univ.filter (fun j : S ↦ k ≤ j), (P j).toReal

/-- Definitional unfolding of `ProbabilityTheory.pmfUpperTail`. -/
lemma pmfUpperTail_def [Fintype S] [Preorder S] (P : PMF S) (k : S) :
    pmfUpperTail P k =
      have := Classical.propDecidable
      ∑ j ∈ Finset.univ.filter (fun j : S ↦ k ≤ j), (P j).toReal := (rfl)

/-- Nonnegativity of `pmfUpperTail`. -/
lemma pmfUpperTail_nonneg [Fintype S] [Preorder S] (P : PMF S) (k : S) :
    0 ≤ pmfUpperTail P k := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `pmfUpperTail P k ≤ 1`. -/
lemma pmfUpperTail_le_one [Fintype S] [Preorder S] (P : PMF S) (k : S) :
    pmfUpperTail P k ≤ 1 := by
  classical
  calc
    pmfUpperTail P k ≤ ∑ j : S, (P j).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := PMF.sum_toReal_eq_one P

/-- At the minimum element of `S`, `pmfUpperTail` equals `1`. -/
lemma pmfUpperTail_eq_one_of_le [Fintype S] [Preorder S] (P : PMF S) {k : S}
    (hk : ∀ j : S, k ≤ j) : pmfUpperTail P k = 1 := by
  classical
  simp [pmfUpperTail, Finset.filter_true_of_mem (fun j _ ↦ hk j), PMF.sum_toReal_eq_one]

/-- `pmfUpperTail` is antitone in the threshold $k$. -/
lemma pmfUpperTail_antitone [Fintype S] [Preorder S] (P : PMF S) :
    Antitone (pmfUpperTail P) := by
  classical
  intro k₁ k₂ h12
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact h12.trans hj

/-- Discrete upper-tail transition kernel $q(k \mid s, a) = \sum_{j \ge k} P(j \mid s, a)$. -/
def upperTailKernel [Fintype S] [Preorder S] (P : S → A → PMF S) (k s : S) (a : A) : ℝ :=
  pmfUpperTail (P s a) k

/-- Definitional unfolding of `ProbabilityTheory.upperTailKernel`. -/
lemma upperTailKernel_def [Fintype S] [Preorder S] (P : S → A → PMF S) (k s : S) (a : A) :
    upperTailKernel P k s a = pmfUpperTail (P s a) k := (rfl)

/-- Evaluation formula for `upperTailKernel`. -/
@[simp, grind =]
lemma upperTailKernel_apply [Fintype S] [Preorder S] (P : S → A → PMF S) (k s : S) (a : A) :
    upperTailKernel P k s a = pmfUpperTail (P s a) k := (rfl)

end SubadditivityAndUpperTails

/-! ### Discrete Summation by Parts and First-Order Stochastic Dominance -/

section SummationByParts

private lemma sum_filter_succ_ge (n : ℕ) (a : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) ↦ k.succ ≤ i), a i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ k ≤ i), a i.succ := by
  rw [Finset.sum_filter, Finset.sum_filter]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [not_le.mpr (Fin.succ_pos k), ↓reduceIte, zero_add, Fin.succ_le_succ_iff]

private lemma fin_summation_by_parts_aux : ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ),
    ∑ i : Fin (n + 1), a i * b i =
      b 0 * (∑ i : Fin (n + 1), a i) +
        ∑ j : Fin n, (b j.succ - b j.castSucc) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ j.succ ≤ i), a i)
  | 0, a, b => by simp [mul_comm]
  | n + 1, a, b => by
    have ih := fin_summation_by_parts_aux n (fun i : Fin (n + 1) ↦ a i.succ)
      (fun i : Fin (n + 1) ↦ b i.succ)
    have hsplit : ∑ i : Fin (n + 2), a i * b i =
        a 0 * b 0 + ∑ i : Fin (n + 1), a i.succ * b i.succ := Fin.sum_univ_succ _
    have hq0 : ∑ i : Fin (n + 2), a i = a 0 + ∑ i : Fin (n + 1), a i.succ := Fin.sum_univ_succ _
    have hhead : ∑ j : Fin (n + 1), (b j.succ - b j.castSucc) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) ↦ j.succ ≤ i), a i) =
        (b 1 - b 0) * (∑ i : Fin (n + 1), a i.succ) +
          ∑ j : Fin n, (b j.succ.succ - b j.castSucc.succ) *
            (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ j.succ ≤ i), a i.succ) := by
      rw [Fin.sum_univ_succ]
      have hfirst : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) ↦ (0 : Fin (n + 1)).succ ≤ i),
          a i) = ∑ i : Fin (n + 1), a i.succ := by
        rw [sum_filter_succ_ge]
        simp
      rw [hfirst]
      have hsucc0 : (0 : Fin (n + 1)).succ = 1 := rfl
      have hcast0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
      rw [hsucc0, hcast0]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_filter_succ_ge]
      rfl
    rw [hsplit, ih, hq0, hhead]
    have hb1 : b (0 : Fin (n + 1)).succ = b 1 := rfl
    rw [hb1]
    ring

/-- Exact discrete Abel summation by parts on a nonempty finite linearly ordered state space:
$\mathbb{E}_P[v] = v(s_0) + \sum_{i=1}^{m-1} (v(s_i) - v(s_{i-1})) q_P(s_i)$,
where $s_0 < s_1 < \dots < s_{m-1}$ lists $S$ in strictly increasing order. -/
theorem pmf_expectation_eq_summation_by_parts {S : Type*} [Fintype S] [LinearOrder S]
    [Nonempty S] (P : PMF S) (v : S → ℝ) :
    ∑ j : S, (P j).toReal * v j =
      v ((Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
          ⟨0, Fintype.card_pos⟩) +
        ∑ i : Fin (Fintype.card S - 1),
          (v ((Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
                ⟨i.val + 1, by omega⟩) -
            v ((Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
                ⟨i.val, by omega⟩)) *
            pmfUpperTail P
              ((Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
                ⟨i.val + 1, by omega⟩) := by
  have hm : 0 < Fintype.card S := Fintype.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let e₀ := (Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
  let e : Fin (n + 1) ≃o S :=
    { toFun := fun i ↦ (e₀ (Fin.castOrderIso hn.symm i)).val
      invFun := fun s ↦ (Fin.castOrderIso hn.symm).symm (e₀.symm ⟨s, Finset.mem_univ s⟩)
      left_inv := fun i ↦ by
        rw [OrderIso.symm_apply_eq, OrderIso.symm_apply_eq]
      right_inv := fun s ↦ by simp
      map_rel_iff' := fun {i j} ↦ by
        change e₀ (Fin.castOrderIso hn.symm i) ≤ e₀ (Fin.castOrderIso hn.symm j) ↔ i ≤ j
        rw [OrderIso.le_iff_le, OrderIso.le_iff_le] }
  have hL : ∑ j : S, (P j).toReal * v j = ∑ i : Fin (n + 1), (P (e i)).toReal * v (e i) := by
    rw [← Equiv.sum_comp e.toEquiv (fun j ↦ (P j).toReal * v j)]
    rfl
  have haux := fin_summation_by_parts_aux n (fun i ↦ (P (e i)).toReal) (fun i ↦ v (e i))
  have hsum1 : ∑ i : Fin (n + 1), (P (e i)).toReal = 1 := by
    rw [← PMF.sum_toReal_eq_one P]
    exact Equiv.sum_comp e.toEquiv (fun j ↦ (P j).toReal)
  have htail : ∀ k : Fin (n + 1),
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ k ≤ i), (P (e i)).toReal) =
        pmfUpperTail P (e k) := by
    intro k
    classical
    rw [pmfUpperTail_def]
    refine Finset.sum_nbij' (fun i ↦ e i) (fun j ↦ e.symm j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact e.monotone hi
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using e.symm.monotone hj
    · intro i _; simp
    · intro j _; simp
    · intro i _; rfl
  rw [hL, haux, hsum1, mul_one]
  congr 1
  refine Finset.sum_nbij' (fun j : Fin n ↦ ⟨j.val, by omega⟩)
    (fun j : Fin (Fintype.card S - 1) ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro j _; simp
  · intro j _; simp
  · intro j _; ext; rfl
  · intro j _; ext; rfl
  · intro j _
    rw [htail j.succ]
    rfl

/-- First-order stochastic dominance on a finite linearly ordered state space:
$q_{P_1} \le q_{P_2}$ pointwise if and only if $\mathbb{E}_{P_1}[v] \le \mathbb{E}_{P_2}[v]$
for every monotone non-decreasing $v : S \to \mathbb{R}$. -/
theorem pmf_expectation_le_iff_pmfUpperTail_le {S : Type*} [Fintype S] [LinearOrder S]
    [Nonempty S] (P₁ P₂ : PMF S) :
    (∀ k : S, pmfUpperTail P₁ k ≤ pmfUpperTail P₂ k) ↔
      ∀ v : S → ℝ, Monotone v → ∑ j : S, (P₁ j).toReal * v j ≤ ∑ j : S, (P₂ j).toReal * v j := by
  constructor
  · intro hq v hv
    rw [pmf_expectation_eq_summation_by_parts P₁ v, pmf_expectation_eq_summation_by_parts P₂ v]
    refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    set s := (Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
    have hle : s ⟨i.val, by omega⟩ ≤ s ⟨i.val + 1, by omega⟩ :=
      s.monotone (Fin.mk_le_mk.mpr (by omega))
    have hvdiff : 0 ≤ v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩) :=
      sub_nonneg.mpr (hv hle)
    exact mul_le_mul_of_nonneg_left (hq _) hvdiff
  · intro hexp k
    classical
    let v : S → ℝ := fun j ↦ if k ≤ j then 1 else 0
    have hv : Monotone v := by
      intro j₁ j₂ h12
      dsimp [v]
      split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 (h1.trans h12))
      · exact zero_le_one
      · rfl
    have hev : ∀ P : PMF S, ∑ j : S, (P j).toReal * v j = pmfUpperTail P k := fun P ↦ by
      rw [pmfUpperTail_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [v]
      split_ifs <;> simp
    have h := hexp v hv
    rwa [hev P₁, hev P₂] at h

/-- Preservation of bivariate subadditivity under expectation: if $v : S \to \mathbb{R}$ is
monotone non-decreasing and every $q(k \mid s, a)$ is subadditive on $S \times A'$, then
$(s, a) \mapsto \sum_{j \in S} P(j \mid s, a)\,v(j)$ is subadditive on $S \times A'$. -/
theorem isSubadditiveOn_expectation_of_upperTail {S A : Type*} [Fintype S] [LinearOrder S]
    [Nonempty S] [Preorder A] (A' : Set A) (P : S → A → PMF S) (v : S → ℝ) (hv : Monotone v)
    (hq : ∀ k : S, IsSubadditiveOn A' (upperTailKernel P k)) :
    IsSubadditiveOn A' (fun s a ↦ ∑ j : S, (P s a j).toReal * v j) := by
  intro s₁ s₂ hs a₁ ha₁ a₂ ha₂ ha
  simp only [pmf_expectation_eq_summation_by_parts _ v]
  set s := (Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
  have hstep : ∀ i : Fin (Fintype.card S - 1),
      (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₂ a₂) (s ⟨i.val + 1, by omega⟩) +
        (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₁ a₁) (s ⟨i.val + 1, by omega⟩) ≤
      (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₂ a₁) (s ⟨i.val + 1, by omega⟩) +
        (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₁ a₂) (s ⟨i.val + 1, by omega⟩) := fun i ↦ by
    have hle : s ⟨i.val, by omega⟩ ≤ s ⟨i.val + 1, by omega⟩ :=
      s.monotone (Fin.mk_le_mk.mpr (by omega))
    have hvdiff : 0 ≤ v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩) :=
      sub_nonneg.mpr (hv hle)
    have hsub := hq (s ⟨i.val + 1, by omega⟩) hs a₁ ha₁ a₂ ha₂ ha
    simp only [upperTailKernel_apply] at hsub
    nlinarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
  simp only [Finset.sum_add_distrib] at hsum_le
  linarith

/-- Preservation of bivariate superadditivity under expectation against a monotone value
function. -/
theorem isSuperadditiveOn_expectation_of_upperTail {S A : Type*} [Fintype S] [LinearOrder S]
    [Nonempty S] [Preorder A] (A' : Set A) (P : S → A → PMF S) (v : S → ℝ) (hv : Monotone v)
    (hq : ∀ k : S, IsSuperadditiveOn A' (upperTailKernel P k)) :
    IsSuperadditiveOn A' (fun s a ↦ ∑ j : S, (P s a j).toReal * v j) := by
  intro s₁ s₂ hs a₁ ha₁ a₂ ha₂ ha
  simp only [pmf_expectation_eq_summation_by_parts _ v]
  set s := (Finset.univ : Finset S).orderIsoOfFin Finset.card_univ
  have hstep : ∀ i : Fin (Fintype.card S - 1),
      (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₂ a₁) (s ⟨i.val + 1, by omega⟩) +
        (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₁ a₂) (s ⟨i.val + 1, by omega⟩) ≤
      (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₂ a₂) (s ⟨i.val + 1, by omega⟩) +
        (v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩)) *
          pmfUpperTail (P s₁ a₁) (s ⟨i.val + 1, by omega⟩) := fun i ↦ by
    have hle : s ⟨i.val, by omega⟩ ≤ s ⟨i.val + 1, by omega⟩ :=
      s.monotone (Fin.mk_le_mk.mpr (by omega))
    have hvdiff : 0 ≤ v (s ⟨i.val + 1, by omega⟩) - v (s ⟨i.val, by omega⟩) :=
      sub_nonneg.mpr (hv hle)
    have hsup := hq (s ⟨i.val + 1, by omega⟩) hs a₁ ha₁ a₂ ha₂ ha
    simp only [upperTailKernel_apply] at hsup
    nlinarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
  simp only [Finset.sum_add_distrib] at hsum_le
  linarith

end SummationByParts

/-! ### Structured Kernels with Monotone Subadditive Upper Tails -/

section StructuredTailKernels

/-- Stochastically ordered convex-mixture kernels: if $q_{P_0} \le q_{P_1}$ and
$\lambda : S \times A \to [0, 1]$ is monotone in $s$ and subadditive on $S \times A'$, then the
mixture kernel $(1 - \lambda(s, a)) P_0 + \lambda(s, a) P_1$ has monotone and subadditive
upper tails for every $k \in S$. -/
theorem isSubadditiveOn_upperTailKernel_mixture {S A : Type*} [Fintype S] [Preorder S]
    [Preorder A] (A' : Set A) (P₀ P₁ : PMF S) (lam : S → A → ℝ)
    (hq : ∀ k : S, pmfUpperTail P₀ k ≤ pmfUpperTail P₁ k)
    (hmono : ∀ a ∈ A', Monotone (fun s ↦ lam s a))
    (hsub : IsSubadditiveOn A' lam)
    (P : S → A → PMF S)
    (hP : ∀ s a j, (P s a j).toReal =
      (1 - lam s a) * (P₀ j).toReal + lam s a * (P₁ j).toReal) :
    ∀ k : S, (∀ a ∈ A', Monotone (fun s ↦ upperTailKernel P k s a)) ∧
      IsSubadditiveOn A' (upperTailKernel P k) := by
  classical
  intro k
  have hq_eq : ∀ s a, upperTailKernel P k s a =
      pmfUpperTail P₀ k + lam s a * (pmfUpperTail P₁ k - pmfUpperTail P₀ k) := by
    intro s a
    rw [upperTailKernel_apply, pmfUpperTail_def, pmfUpperTail_def, pmfUpperTail_def]
    simp_rw [hP s a, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hdiff : 0 ≤ pmfUpperTail P₁ k - pmfUpperTail P₀ k := sub_nonneg.mpr (hq k)
  refine ⟨fun a ha s₁ s₂ hs ↦ ?_, fun s₁ s₂ hs a₁ ha₁ a₂ ha₂ ha ↦ ?_⟩
  · dsimp only
    rw [hq_eq, hq_eq]
    gcongr
    exact hmono a ha hs
  · rw [hq_eq, hq_eq, hq_eq, hq_eq]
    nlinarith [hsub hs a₁ ha₁ a₂ ha₂ ha]

/-- Maximum-coupled disturbance kernels: if $P(\cdot \mid s, a)$ is the pushforward of $\mu$ along
$w \mapsto \max(g(s, w), h(a, w))$ with $g(\cdot, w)$ monotone on $S$ and $h(\cdot, w)$ monotone
on $A'$, then $q(k \mid \cdot, \cdot)$ is monotone in $s$ and subadditive on $S \times A'$ for
every $k \in S$. -/
theorem isSubadditiveOn_upperTailKernel_maxDisturbance {S A W : Type*} [Fintype S]
    [LinearOrder S] [Preorder A] [Finite W] (A' : Set A) (μ : PMF W)
    (g : S → W → S) (h : A → W → S)
    (hg : ∀ w, Monotone (fun s ↦ g s w))
    (hh : ∀ w, ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≤ a₂ → h a₁ w ≤ h a₂ w) :
    let P := fhDisturbanceKernel μ (fun s a w ↦ max (g s w) (h a w))
    ∀ k : S, (∀ a ∈ A', Monotone (fun s ↦ upperTailKernel P k s a)) ∧
      IsSubadditiveOn A' (upperTailKernel P k) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  intro P k
  let v : S → ℝ := fun j ↦ if k ≤ j then 1 else 0
  have hsum_eq : ∀ s a, upperTailKernel P k s a =
      ∑ w : W, (μ w).toReal * v (max (g s w) (h a w)) := fun s a ↦ by
    have hdist := fhActionVal_disturbance_eq (fun _ ↦ μ) (fun _ s a w ↦ max (g s w) (h a w))
      (fun _ _ _ _ ↦ 0) 0 v s a
    simp only [fhActionVal_def, fhDisturbanceReward_def, mul_zero, Finset.sum_const_zero,
      zero_add] at hdist
    calc
      upperTailKernel P k s a = ∑ j : S, (P s a j).toReal * v j := by
        rw [upperTailKernel_apply, pmfUpperTail_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [v]
        split_ifs <;> simp
      _ = ∑ w : W, (μ w).toReal * v (max (g s w) (h a w)) := hdist
  have h1_sub : ∀ w s a, v (max (g s w) (h a w)) =
      1 - (if g s w < k then 1 else 0) * (if h a w < k then 1 else 0) := fun w s a ↦ by
    dsimp [v]
    by_cases hg_lt : g s w < k <;> by_cases hh_lt : h a w < k
    · have hnot : ¬ k ≤ max (g s w) (h a w) := not_le.mpr (max_lt hg_lt hh_lt)
      simp [hg_lt, hh_lt, hnot]
    · have hle : k ≤ max (g s w) (h a w) := le_max_of_le_right (not_lt.mp hh_lt)
      simp [hg_lt, hh_lt, hle]
    · have hle : k ≤ max (g s w) (h a w) := le_max_of_le_left (not_lt.mp hg_lt)
      simp [hg_lt, hh_lt, hle]
    · have hle : k ≤ max (g s w) (h a w) := le_max_of_le_left (not_lt.mp hg_lt)
      simp [hg_lt, hh_lt, hle]
  refine ⟨fun a _ s₁ s₂ hs ↦ ?_, fun s₁ s₂ hs a₁ ha₁ a₂ ha₂ ha ↦ ?_⟩
  · dsimp only
    rw [hsum_eq, hsum_eq]
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [h1_sub, h1_sub]
    have hmono_u : (if g s₂ w < k then (1 : ℝ) else 0) ≤ if g s₁ w < k then 1 else 0 := by
      split_ifs with h2 h1
      · rfl
      · exact False.elim (h1 (lt_of_le_of_lt (hg w hs) h2))
      · exact zero_le_one
      · rfl
    have hnonneg_v : 0 ≤ (if h a w < k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    nlinarith
  · simp only [hsum_eq]
    have hterm : ∀ w : W, v (max (g s₂ w) (h a₂ w)) + v (max (g s₁ w) (h a₁ w)) ≤
        v (max (g s₂ w) (h a₁ w)) + v (max (g s₁ w) (h a₂ w)) := fun w ↦ by
      rw [h1_sub, h1_sub, h1_sub, h1_sub]
      have hu : (if g s₂ w < k then (1 : ℝ) else 0) ≤ if g s₁ w < k then 1 else 0 := by
        split_ifs with h2 h1
        · rfl
        · exact False.elim (h1 (lt_of_le_of_lt (hg w hs) h2))
        · exact zero_le_one
        · rfl
      have hv_le : (if h a₂ w < k then (1 : ℝ) else 0) ≤ if h a₁ w < k then 1 else 0 := by
        split_ifs with h2 h1
        · rfl
        · exact False.elim (h1 (lt_of_le_of_lt (hh w a₁ ha₁ a₂ ha₂ ha) h2))
        · exact zero_le_one
        · rfl
      nlinarith
    have hsum_le : ∑ w : W, (μ w).toReal * (v (max (g s₂ w) (h a₂ w)) +
        v (max (g s₁ w) (h a₁ w))) ≤
        ∑ w : W, (μ w).toReal * (v (max (g s₂ w) (h a₁ w)) +
          v (max (g s₁ w) (h a₂ w))) :=
      Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hterm w) ENNReal.toReal_nonneg
    simp only [mul_add, Finset.sum_add_distrib] at hsum_le
    linarith

end StructuredTailKernels

/-! ### Topkis Antitone Selection and Puterman's Monotone Optimal Policy Theorem -/

section TopkisAndPuterman

variable {S A : Type*}

/-- Nonempty finite set of maximizers of $g(s, \cdot)$ over $A'$. -/
def topkisMaxSet (A' : Finset A) (g : S → A → ℝ) (s : S) : Finset A :=
  A'.filter (fun a ↦ ∀ b ∈ A', g s b ≤ g s a)

/-- Nonemptiness of the finite maximizer set `topkisMaxSet A' g s` when `A'` is nonempty. -/
lemma topkisMaxSet_nonempty (A' : Finset A) (hA' : A'.Nonempty)
    (g : S → A → ℝ) (s : S) : (topkisMaxSet A' g s).Nonempty := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A' (g s) hA'
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, hmax⟩⟩

/-- Greatest maximizer $d^*(s) = \max \arg\max_{a \in A'} g(s, a)$. -/
def topkisMaxRule [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty) (g : S → A → ℝ)
    (s : S) : A :=
  (A'.filter (fun a ↦ ∀ b ∈ A', g s b ≤ g s a)).max'
    (topkisMaxSet_nonempty A' hA' g s)

/-- Least maximizer $d_*(s) = \min \arg\max_{a \in A'} g(s, a)$. -/
def topkisMinRule [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty) (g : S → A → ℝ)
    (s : S) : A :=
  (A'.filter (fun a ↦ ∀ b ∈ A', g s b ≤ g s a)).min'
    (topkisMaxSet_nonempty A' hA' g s)

/-- `topkisMaxRule` belongs to $A'$ and attains the maximum over $A'$. -/
lemma topkisMaxRule_mem_and_max [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty)
    (g : S → A → ℝ) (s : S) :
    topkisMaxRule A' hA' g s ∈ A' ∧
      ∀ b ∈ A', g s b ≤ g s (topkisMaxRule A' hA' g s) := by
  have hm := Finset.max'_mem (topkisMaxSet A' g s) (topkisMaxSet_nonempty A' hA' g s)
  exact Finset.mem_filter.mp hm

/-- `topkisMinRule` belongs to $A'$ and attains the maximum over $A'$. -/
lemma topkisMinRule_mem_and_max [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty)
    (g : S → A → ℝ) (s : S) :
    topkisMinRule A' hA' g s ∈ A' ∧
      ∀ b ∈ A', g s b ≤ g s (topkisMinRule A' hA' g s) := by
  have hm := Finset.min'_mem (topkisMaxSet A' g s) (topkisMaxSet_nonempty A' hA' g s)
  exact Finset.mem_filter.mp hm

private lemma topkis_exchange_of_subadditive [Preorder S] [LinearOrder A] {A' : Set A}
    {g : S → A → ℝ} (hg : IsSubadditiveOn A' g) {s₁ s₂ : S} (hs : s₁ ≤ s₂)
    {a₁ a₂ : A} (ha₁ : a₁ ∈ A') (ha₂ : a₂ ∈ A')
    (hmax₁ : ∀ b ∈ A', g s₁ b ≤ g s₁ a₁) (hmax₂ : ∀ b ∈ A', g s₂ b ≤ g s₂ a₂) :
    (∀ b ∈ A', g s₁ b ≤ g s₁ (max a₁ a₂)) ∧ (∀ b ∈ A', g s₂ b ≤ g s₂ (min a₁ a₂)) := by
  rcases le_total a₂ a₁ with h21 | h12
  · rw [max_eq_left h21, min_eq_right h21]
    exact ⟨hmax₁, hmax₂⟩
  · have hsub := hg hs a₁ ha₁ a₂ ha₂ h12
    have hle1 : g s₁ a₂ ≤ g s₁ a₁ := hmax₁ a₂ ha₂
    have hle2 : g s₂ a₁ ≤ g s₂ a₂ := hmax₂ a₁ ha₁
    have heq1 : g s₁ (max a₁ a₂) = g s₁ a₁ := by rw [max_eq_right h12]; linarith
    have heq2 : g s₂ (min a₁ a₂) = g s₂ a₂ := by rw [min_eq_left h12]; linarith
    exact ⟨fun b hb ↦ by rw [heq1]; exact hmax₁ b hb, fun b hb ↦ by rw [heq2]; exact hmax₂ b hb⟩

/-- Topkis antitone maximizer selection (greatest maximizer): if $g$ is subadditive on
$S \times A'$, then $d^*(s) = \max \arg\max_{a \in A'} g(s, a)$ is antitone on $(S, \le)$. -/
theorem topkisMaxRule_antitone [Preorder S] [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty)
    {g : S → A → ℝ} (hg : IsSubadditiveOn (A' : Set A) g) :
    Antitone (topkisMaxRule A' hA' g) := by
  intro s₁ s₂ hs
  obtain ⟨h1m, h1max⟩ := topkisMaxRule_mem_and_max A' hA' g s₁
  obtain ⟨h2m, h2max⟩ := topkisMaxRule_mem_and_max A' hA' g s₂
  have hex := (topkis_exchange_of_subadditive hg hs h1m h2m h1max h2max).1
  have hmem_max : max (topkisMaxRule A' hA' g s₁) (topkisMaxRule A' hA' g s₂) ∈
      topkisMaxSet A' g s₁ := by
    refine Finset.mem_filter.mpr ⟨?_, hex⟩
    rcases le_total (topkisMaxRule A' hA' g s₁) (topkisMaxRule A' hA' g s₂) with h | h
    · rw [max_eq_right h]; exact h2m
    · rw [max_eq_left h]; exact h1m
  have hle := Finset.le_max' (topkisMaxSet A' g s₁) _ hmem_max
  exact (le_max_right _ _).trans hle

/-- Topkis antitone maximizer selection (least maximizer): if $g$ is subadditive on
$S \times A'$, then $d_*(s) = \min \arg\max_{a \in A'} g(s, a)$ is antitone on $(S, \le)$. -/
theorem topkisMinRule_antitone [Preorder S] [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty)
    {g : S → A → ℝ} (hg : IsSubadditiveOn (A' : Set A) g) :
    Antitone (topkisMinRule A' hA' g) := by
  intro s₁ s₂ hs
  obtain ⟨h1m, h1max⟩ := topkisMinRule_mem_and_max A' hA' g s₁
  obtain ⟨h2m, h2max⟩ := topkisMinRule_mem_and_max A' hA' g s₂
  have hex := (topkis_exchange_of_subadditive hg hs h1m h2m h1max h2max).2
  have hmem_min : min (topkisMinRule A' hA' g s₁) (topkisMinRule A' hA' g s₂) ∈
      topkisMaxSet A' g s₂ := by
    refine Finset.mem_filter.mpr ⟨?_, hex⟩
    rcases le_total (topkisMinRule A' hA' g s₁) (topkisMinRule A' hA' g s₂) with h | h
    · rw [min_eq_left h]; exact h1m
    · rw [min_eq_right h]; exact h2m
  have hle := Finset.min'_le (topkisMaxSet A' g s₂) _ hmem_min
  exact hle.trans (min_le_left _ _)

/-- Puterman's finite-horizon monotone optimal policy theorem (Theorem 4.7.4): on a nonempty
finite linearly ordered state space $(S, \le)$, linearly ordered action space $(A, \le)$, and
constant nonempty finite action set $A' \subseteq A$, Puterman's five conditions imply that:
1. every optimal value function $V_t^*$ is monotone non-decreasing on $S$;
2. every stagewise optimal $Q$-function $Q_t(V_{t+1}^*)$ is subadditive on $S \times A'$;
3. both the greatest and least greedy policies $\pi^*$ and $\pi_*$ are stagewise Bellman-greedy
   optimal policies ($V_t^{\pi^*} = V_t^{\pi_*} = V_t^*$) and stagewise antitone on $S$. -/
theorem puterman_antitone_optimal_policy [Fintype S] [LinearOrder S] [Nonempty S]
    [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty)
    (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (rN : S → ℝ) (N : ℕ)
    (hrMono : ∀ t < N, ∀ a ∈ A', Monotone (fun s ↦ r t s a))
    (hqMono : ∀ t < N, ∀ k : S, ∀ a ∈ A', Monotone (fun s ↦ upperTailKernel (P t) k s a))
    (hrSub : ∀ t < N, IsSubadditiveOn (A' : Set A) (r t))
    (hqSub : ∀ t < N, ∀ k : S, IsSubadditiveOn (A' : Set A) (upperTailKernel (P t) k))
    (hrN : Monotone rN) :
    let hfeas : ℕ → S → A'.Nonempty := fun _ _ ↦ hA'
    let VStar := fhOptValue (fun _ _ ↦ A') hfeas P r rN N
    let πMax : ℕ → S → A := fun t ↦ topkisMaxRule A' hA' (fhActionVal P r t (VStar (t + 1)))
    let πMin : ℕ → S → A := fun t ↦ topkisMinRule A' hA' (fhActionVal P r t (VStar (t + 1)))
    (∀ t ≤ N, Monotone (VStar t)) ∧
      (∀ t < N, IsSubadditiveOn (A' : Set A) (fhActionVal P r t (VStar (t + 1)))) ∧
      IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN N πMax ∧
      IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN N πMin ∧
      (∀ t ≤ N, fhPolicyValue P r rN N πMax t = VStar t ∧
        fhPolicyValue P r rN N πMin t = VStar t) ∧
      (∀ t < N, Antitone (πMax t) ∧ Antitone (πMin t)) := by
  intro hfeas VStar πMax πMin
  have hVmono : ∀ t ≤ N, Monotone (VStar t) := by
    suffices h : ∀ d t : ℕ, t ≤ N → N - t = d → Monotone (VStar t) from
      fun t ht ↦ h (N - t) t ht rfl
    intro d
    induction d with
    | zero =>
      intro t ht h0
      have hteq : t = N := by omega
      subst hteq
      dsimp [VStar]
      rw [fhOptValue_terminal]
      exact hrN
    | succ d ih =>
      intro t ht htd
      have hlt : t < N := by omega
      dsimp [VStar]
      rw [fhOptValue_step (fun _ _ ↦ A') hfeas P r rN N hlt]
      refine fhOptBellmanOp_mono_of_dominating (fun _ _ ↦ A') hfeas P r t _ ?_
      intro s₁ s₂ h12 a ha
      refine ⟨a, ha, ?_⟩
      rw [fhActionVal_def, fhActionVal_def]
      have hrew : r t s₁ a ≤ r t s₂ a := hrMono t hlt a ha h12
      have hexp : ∑ j : S, (P t s₁ a j).toReal * VStar (t + 1) j ≤
          ∑ j : S, (P t s₂ a j).toReal * VStar (t + 1) j := by
        refine (pmf_expectation_le_iff_pmfUpperTail_le (P t s₁ a) (P t s₂ a)).mp ?_
          (VStar (t + 1)) (ih (t + 1) (by omega) (by omega))
        intro j
        exact hqMono t hlt j a ha h12
      exact add_le_add hrew hexp
  have hQsub : ∀ t < N, IsSubadditiveOn (A' : Set A) (fhActionVal P r t (VStar (t + 1))) := by
    intro t ht
    have hV1 : Monotone (VStar (t + 1)) := hVmono (t + 1) (by omega)
    have hexp : IsSubadditiveOn (A' : Set A)
        (fun s a ↦ ∑ j : S, (P t s a j).toReal * VStar (t + 1) j) :=
      isSubadditiveOn_expectation_of_upperTail (A' : Set A) (P t) (VStar (t + 1)) hV1
        (hqSub t ht)
    have hq_eq : fhActionVal P r t (VStar (t + 1)) =
        fun s a ↦ r t s a + ∑ j : S, (P t s a j).toReal * VStar (t + 1) j := by
      ext s a
      exact fhActionVal_def P r t (VStar (t + 1)) s a
    rw [hq_eq]
    exact (hrSub t ht).add hexp
  have hGreedyMax : IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN N πMax := fun t _ ↦
    (isFhStageGreedy_iff_forall (feas := fun _ _ ↦ A') (hfeas := hfeas) P r).mpr
      ⟨fun s ↦ (topkisMaxRule_mem_and_max A' hA' _ s).1,
       fun s a ha ↦ (topkisMaxRule_mem_and_max A' hA' _ s).2 a ha⟩
  have hGreedyMin : IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN N πMin := fun t _ ↦
    (isFhStageGreedy_iff_forall (feas := fun _ _ ↦ A') (hfeas := hfeas) P r).mpr
      ⟨fun s ↦ (topkisMinRule_mem_and_max A' hA' _ s).1,
       fun s a ha ↦ (topkisMinRule_mem_and_max A' hA' _ s).2 a ha⟩
  have hEqMax := ((fhPolicyValue_eq_fhOptValue_iff_greedy (fun _ _ ↦ A') hfeas P r rN N).mpr
    hGreedyMax).2
  have hEqMin := ((fhPolicyValue_eq_fhOptValue_iff_greedy (fun _ _ ↦ A') hfeas P r rN N).mpr
    hGreedyMin).2
  refine ⟨hVmono, hQsub, hGreedyMax, hGreedyMin, fun t ht ↦ ⟨hEqMax t ht, hEqMin t ht⟩,
    fun t ht ↦ ⟨topkisMaxRule_antitone A' hA' (hQsub t ht),
      topkisMinRule_antitone A' hA' (hQsub t ht)⟩⟩

/-- Superadditive dual of Puterman's theorem: replacing subadditivity by superadditivity in
stage rewards and upper-tail kernels yields stagewise monotone non-decreasing optimal greedy
policies $\pi^*$ and $\pi_*$. -/
theorem puterman_monotone_optimal_policy_of_superadditive [Fintype S] [LinearOrder S] [Nonempty S]
    [LinearOrder A] (A' : Finset A) (hA' : A'.Nonempty)
    (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (rN : S → ℝ) (N : ℕ)
    (hrMono : ∀ t < N, ∀ a ∈ A', Monotone (fun s ↦ r t s a))
    (hqMono : ∀ t < N, ∀ k : S, ∀ a ∈ A', Monotone (fun s ↦ upperTailKernel (P t) k s a))
    (hrSup : ∀ t < N, IsSuperadditiveOn (A' : Set A) (r t))
    (hqSup : ∀ t < N, ∀ k : S, IsSuperadditiveOn (A' : Set A) (upperTailKernel (P t) k))
    (hrN : Monotone rN) :
    let hfeas : ℕ → S → A'.Nonempty := fun _ _ ↦ hA'
    let VStar := fhOptValue (fun _ _ ↦ A') hfeas P r rN N
    let πMax : ℕ → S → A := fun t ↦ topkisMaxRule A' hA' (fhActionVal P r t (VStar (t + 1)))
    let πMin : ℕ → S → A := fun t ↦ topkisMinRule A' hA' (fhActionVal P r t (VStar (t + 1)))
    (∀ t ≤ N, Monotone (VStar t)) ∧
      (∀ t < N, IsSuperadditiveOn (A' : Set A) (fhActionVal P r t (VStar (t + 1)))) ∧
      (∀ t ≤ N, fhPolicyValue P r rN N πMax t = VStar t ∧
        fhPolicyValue P r rN N πMin t = VStar t) ∧
      (∀ t < N, Monotone (πMax t) ∧ Monotone (πMin t)) := by
  intro hfeas VStar πMax πMin
  let A'd : Finset Aᵒᵈ := A'.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  have hA'd : A'd.Nonempty := hA'.map
  have hmem_d : ∀ a : Aᵒᵈ, a ∈ A'd ↔ OrderDual.ofDual a ∈ A' := fun a ↦ by
    simp [A'd]
  let Pd : ℕ → S → Aᵒᵈ → PMF S := fun t s a ↦ P t s (OrderDual.ofDual a)
  let rd : ℕ → S → Aᵒᵈ → ℝ := fun t s a ↦ r t s (OrderDual.ofDual a)
  have hres := puterman_antitone_optimal_policy A'd hA'd Pd rd rN N
    (fun t ht a ha ↦ hrMono t ht _ ((hmem_d a).mp ha))
    (fun t ht k a ha ↦ hqMono t ht k _ ((hmem_d a).mp ha))
    (fun t ht ↦ by
      rw [show (A'd : Set Aᵒᵈ) = OrderDual.ofDual ⁻¹' (A' : Set A) by ext a; simp [A'd]]
      exact (isSubadditiveOn_orderDual_iff (A' : Set A) (r t)).mpr (hrSup t ht))
    (fun t ht k ↦ by
      rw [show (A'd : Set Aᵒᵈ) = OrderDual.ofDual ⁻¹' (A' : Set A) by ext a; simp [A'd]]
      exact (isSubadditiveOn_orderDual_iff (A' : Set A) (upperTailKernel (P t) k)).mpr
        (hqSup t ht k))
    hrN
  have hV_eq : ∀ t, fhOptValue (fun _ _ ↦ A'd) (fun _ _ ↦ hA'd) Pd rd rN N t = VStar t := by
    suffices h : ∀ d t : ℕ, t ≤ N → N - t = d →
        fhOptValue (fun _ _ ↦ A'd) (fun _ _ ↦ hA'd) Pd rd rN N t = VStar t by
      intro t
      by_cases ht : t ≤ N
      · exact h (N - t) t ht rfl
      · have hgt : N ≤ t := by omega
        dsimp [VStar]
        rw [fhOptValue_of_le (fun _ _ ↦ A'd) _ _ _ _ _ hgt,
          fhOptValue_of_le (fun _ _ ↦ A') _ _ _ _ _ hgt]
    intro d
    induction d with
    | zero =>
      intro t ht h0
      have hteq : t = N := by omega
      subst hteq
      dsimp [VStar]
      rw [fhOptValue_terminal, fhOptValue_terminal]
    | succ d ih =>
      intro t ht htd
      have hlt : t < N := by omega
      dsimp [VStar]
      rw [fhOptValue_step (fun _ _ ↦ A'd) _ _ _ _ _ hlt,
        fhOptValue_step (fun _ _ ↦ A') _ _ _ _ _ hlt, ih (t + 1) (by omega) (by omega)]
      ext s
      simp only [fhOptBellmanOp_apply, A'd, Finset.sup'_map, Function.comp_def]
      rfl
  have hVmono : ∀ t ≤ N, Monotone (VStar t) := fun t ht ↦ by
    rw [← hV_eq t]; exact hres.1 t ht
  have hQsup : ∀ t < N, IsSuperadditiveOn (A' : Set A) (fhActionVal P r t (VStar (t + 1))) := by
    intro t ht
    have hsub := hres.2.1 t ht
    rw [show (A'd : Set Aᵒᵈ) = OrderDual.ofDual ⁻¹' (A' : Set A) by ext a; simp [A'd],
      hV_eq (t + 1)] at hsub
    exact (isSubadditiveOn_orderDual_iff (A' : Set A)
      (fhActionVal P r t (VStar (t + 1)))).mp hsub
  have hGreedyMax : IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN N πMax := fun t _ ↦
    (isFhStageGreedy_iff_forall (feas := fun _ _ ↦ A') (hfeas := hfeas) P r).mpr
      ⟨fun s ↦ (topkisMaxRule_mem_and_max A' hA' _ s).1,
       fun s a ha ↦ (topkisMaxRule_mem_and_max A' hA' _ s).2 a ha⟩
  have hGreedyMin : IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN N πMin := fun t _ ↦
    (isFhStageGreedy_iff_forall (feas := fun _ _ ↦ A') (hfeas := hfeas) P r).mpr
      ⟨fun s ↦ (topkisMinRule_mem_and_max A' hA' _ s).1,
       fun s a ha ↦ (topkisMinRule_mem_and_max A' hA' _ s).2 a ha⟩
  have hEqMax := ((fhPolicyValue_eq_fhOptValue_iff_greedy (fun _ _ ↦ A') hfeas P r rN N).mpr
    hGreedyMax).2
  have hEqMin := ((fhPolicyValue_eq_fhOptValue_iff_greedy (fun _ _ ↦ A') hfeas P r rN N).mpr
    hGreedyMin).2
  have hMonoRules : ∀ t < N, Monotone (πMax t) ∧ Monotone (πMin t) := by
    intro t ht
    have hsub := hres.2.1 t ht
    rw [hV_eq (t + 1)] at hsub
    have hmax_dual : Antitone (topkisMaxRule A'd hA'd
        (fhActionVal Pd rd t (VStar (t + 1)))) :=
      topkisMaxRule_antitone A'd hA'd hsub
    have hmin_dual : Antitone (topkisMinRule A'd hA'd
        (fhActionVal Pd rd t (VStar (t + 1)))) :=
      topkisMinRule_antitone A'd hA'd hsub
    have hset_eq : ∀ s : S, topkisMaxSet A'd (fhActionVal Pd rd t (VStar (t + 1))) s =
        (topkisMaxSet A' (fhActionVal P r t (VStar (t + 1))) s).map
          ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ := fun s ↦ by
      ext a
      simp only [topkisMaxSet, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨ha, hmax⟩
        refine ⟨OrderDual.ofDual a, ⟨(hmem_d a).mp ha, fun b hb ↦ ?_⟩, rfl⟩
        exact hmax (OrderDual.toDual b) ((hmem_d (OrderDual.toDual b)).mpr hb)
      · rintro ⟨b, ⟨hb, hmax⟩, rfl⟩
        refine ⟨(hmem_d (OrderDual.toDual b)).mpr hb, fun c hc ↦ ?_⟩
        exact hmax (OrderDual.ofDual c) ((hmem_d c).mp hc)
    have hmax_swap : ∀ s : S,
        OrderDual.ofDual (topkisMinRule A'd hA'd (fhActionVal Pd rd t (VStar (t + 1))) s) =
          πMax t s := fun s ↦ by
      apply le_antisymm
      · refine Finset.le_max' (topkisMaxSet A' (fhActionVal P r t (VStar (t + 1))) s) _ ?_
        have hm := Finset.min'_mem (topkisMaxSet A'd (fhActionVal Pd rd t (VStar (t + 1))) s)
          (topkisMaxSet_nonempty A'd hA'd _ s)
        have hm' : topkisMinRule A'd hA'd (fhActionVal Pd rd t (VStar (t + 1))) s ∈
            (topkisMaxSet A' (fhActionVal P r t (VStar (t + 1))) s).map
              ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ := (hset_eq s) ▸ hm
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hm'
        simpa [← hbeq] using hb
      · have hmem : OrderDual.toDual (topkisMaxRule A' hA'
            (fhActionVal P r t (VStar (t + 1))) s) ∈
            topkisMaxSet A'd (fhActionVal Pd rd t (VStar (t + 1))) s := by
          rw [hset_eq s, Finset.mem_map]
          exact ⟨topkisMaxRule A' hA' (fhActionVal P r t (VStar (t + 1))) s,
            Finset.max'_mem (topkisMaxSet A' _ s) (topkisMaxSet_nonempty A' hA' _ s), rfl⟩
        exact Finset.min'_le (topkisMaxSet A'd _ s) _ hmem
    have hmin_swap : ∀ s : S,
        OrderDual.ofDual (topkisMaxRule A'd hA'd (fhActionVal Pd rd t (VStar (t + 1))) s) =
          πMin t s := fun s ↦ by
      apply le_antisymm
      · have hmem : OrderDual.toDual (topkisMinRule A' hA'
            (fhActionVal P r t (VStar (t + 1))) s) ∈
            topkisMaxSet A'd (fhActionVal Pd rd t (VStar (t + 1))) s := by
          rw [hset_eq s, Finset.mem_map]
          exact ⟨topkisMinRule A' hA' (fhActionVal P r t (VStar (t + 1))) s,
            Finset.min'_mem (topkisMaxSet A' _ s) (topkisMaxSet_nonempty A' hA' _ s), rfl⟩
        exact Finset.le_max' (topkisMaxSet A'd _ s) _ hmem
      · refine Finset.min'_le (topkisMaxSet A' (fhActionVal P r t (VStar (t + 1))) s) _ ?_
        have hm := Finset.max'_mem (topkisMaxSet A'd (fhActionVal Pd rd t (VStar (t + 1))) s)
          (topkisMaxSet_nonempty A'd hA'd _ s)
        have hm' : topkisMaxRule A'd hA'd (fhActionVal Pd rd t (VStar (t + 1))) s ∈
            (topkisMaxSet A' (fhActionVal P r t (VStar (t + 1))) s).map
              ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ := (hset_eq s) ▸ hm
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hm'
        simpa [← hbeq] using hb
    refine ⟨fun s₁ s₂ h12 ↦ ?_, fun s₁ s₂ h12 ↦ ?_⟩
    · rw [← hmax_swap s₁, ← hmax_swap s₂]
      exact hmin_dual h12
    · rw [← hmin_swap s₁, ← hmin_swap s₂]
      exact hmax_dual h12
  exact ⟨hVmono, hQsup, fun t ht ↦ ⟨hEqMax t ht, hEqMin t ht⟩, hMonoRules⟩

end TopkisAndPuterman

/-! ### Sharpness Counterexamples on `Fin 2` -/

section PutermanSharpness

/-- Sharpness witness 1 on `Fin 2`: when reward subadditivity (Puterman condition 3) fails while
conditions 1, 2, 4, and 5 hold, every antitone policy is strictly suboptimal. -/
theorem exists_not_antitone_optPolicy_without_reward_subadditive :
    ∃ (P : ℕ → Fin 2 → Fin 2 → PMF (Fin 2)) (r : ℕ → Fin 2 → Fin 2 → ℝ) (rN : Fin 2 → ℝ),
      (∀ t < 1, ∀ a : Fin 2, Monotone (fun s ↦ r t s a)) ∧
      (∀ t < 1, ∀ k a : Fin 2, Monotone (fun s ↦ upperTailKernel (P t) k s a)) ∧
      (∀ t < 1, ∀ k : Fin 2, IsSubadditiveOn Set.univ (upperTailKernel (P t) k)) ∧
      Monotone rN ∧
      (∀ π : ℕ → Fin 2 → Fin 2, Antitone (π 0) →
        ∃ s : Fin 2, fhPolicyValue P r rN 1 π 0 s <
          fhOptValue (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty) P r rN 1 0 s) := by
  let P : ℕ → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ s _ ↦ PMF.pure s
  let r : ℕ → Fin 2 → Fin 2 → ℝ := fun _ s a ↦
    if s = 0 then (if a = 0 then 1 else 0) else (if a = 0 then 1 else 2)
  let rN : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨P, r, rN, ?_, ?_, ?_, fun _ _ _ ↦ le_rfl, fun π hanti ↦ ?_⟩
  · intro _ _ a s₁ s₂ h12
    fin_cases a <;> fin_cases s₁ <;> fin_cases s₂ <;> simp [r] at h12 ⊢
  · intro _ _ k a s₁ s₂ h12
    fin_cases k <;> fin_cases a <;> fin_cases s₁ <;> fin_cases s₂ <;>
      simp [P, upperTailKernel, pmfUpperTail, Finset.sum_filter, Fin.sum_univ_two,
        PMF.pure_apply] at h12 ⊢
  · intro _ _ k s₁ s₂ hs a₁ _ a₂ _ ha
    fin_cases k <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases a₁ <;> fin_cases a₂ <;>
      simp [P, upperTailKernel, pmfUpperTail, Finset.sum_filter, Fin.sum_univ_two,
        PMF.pure_apply] at hs ha ⊢
  · have hq : ∀ s a : Fin 2, fhActionVal P r 0 rN s a = r 0 s a := fun s a ↦ by
      rw [fhActionVal_def]; simp [rN]
    by_cases h0 : π 0 0 = 0
    · by_cases h1 : π 0 1 = 0
      · refine ⟨1, ?_⟩
        rw [fhPolicyValue_step P r rN 1 π (by decide), fhOptValue_step _ _ P r rN 1 (by decide),
          fhPolicyValue_terminal, fhOptValue_terminal, fhPolicyBellmanOp_apply, hq, h1]
        have hopt : (2 : ℝ) ≤ fhOptBellmanOp (fun _ _ ↦ Finset.univ)
            (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 1 := by
          refine le_trans ?_ (fhActionVal_le_fhOptBellmanOp (fun _ _ ↦ Finset.univ)
            (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 1 (Finset.mem_univ (1 : Fin 2)))
          rw [hq]; norm_num [r]
        have hpol : r 0 1 0 = 1 := by norm_num [r]
        linarith
      · have h1' : π 0 1 = 1 := by omega
        have hlt := hanti (by decide : (0 : Fin 2) ≤ 1)
        omega
    · have h0' : π 0 0 = 1 := by omega
      refine ⟨0, ?_⟩
      rw [fhPolicyValue_step P r rN 1 π (by decide), fhOptValue_step _ _ P r rN 1 (by decide),
        fhPolicyValue_terminal, fhOptValue_terminal, fhPolicyBellmanOp_apply, hq, h0']
      have hopt : (1 : ℝ) ≤ fhOptBellmanOp (fun _ _ ↦ Finset.univ)
          (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 0 := by
        refine le_trans ?_ (fhActionVal_le_fhOptBellmanOp (fun _ _ ↦ Finset.univ)
          (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 0 (Finset.mem_univ (0 : Fin 2)))
        rw [hq]; norm_num [r]
      have hpol : r 0 0 1 = 0 := by norm_num [r]
      linarith

/-- Sharpness witness 2 on `Fin 2`: when upper-tail subadditivity (Puterman condition 4) fails
while conditions 1, 2, 3, and 5 hold, every antitone policy is strictly suboptimal. -/
theorem exists_not_antitone_optPolicy_without_tail_subadditive :
    ∃ (P : ℕ → Fin 2 → Fin 2 → PMF (Fin 2)) (r : ℕ → Fin 2 → Fin 2 → ℝ) (rN : Fin 2 → ℝ),
      (∀ t < 1, ∀ a : Fin 2, Monotone (fun s ↦ r t s a)) ∧
      (∀ t < 1, ∀ k a : Fin 2, Monotone (fun s ↦ upperTailKernel (P t) k s a)) ∧
      (∀ t < 1, IsSubadditiveOn Set.univ (r t)) ∧
      Monotone rN ∧
      (∀ π : ℕ → Fin 2 → Fin 2, Antitone (π 0) →
        ∃ s : Fin 2, fhPolicyValue P r rN 1 π 0 s <
          fhOptValue (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty) P r rN 1 0 s) := by
  let halfPMF : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ENNReal))
      (by rw [Fin.sum_univ_two, ENNReal.add_halves])
  let P : ℕ → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ s a ↦
    if s = 0 ∧ a = 0 then halfPMF
    else if s = 0 ∧ a = 1 then PMF.pure 0
    else if s = 1 ∧ a = 0 then halfPMF
    else PMF.pure 1
  let r : ℕ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
  let rN : Fin 2 → ℝ := fun s ↦ if s = 1 then 1 else 0
  have hhalf : ∀ i : Fin 2, (halfPMF i).toReal = 1 / 2 := fun i ↦ by
    simp [halfPMF, PMF.ofFintype_apply]
  refine ⟨P, r, rN, fun _ _ _ _ _ _ ↦ le_rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ ↦ le_rfl, ?_, ?_⟩
  · intro _ _ k a s₁ s₂ h12
    fin_cases k <;> fin_cases a <;> fin_cases s₁ <;> fin_cases s₂
    all_goals simp only [upperTailKernel_apply, pmfUpperTail_def, Finset.sum_filter,
      Fin.sum_univ_two, P] at h12 ⊢
    all_goals try exact False.elim (absurd h12 (by decide))
    all_goals try exact le_rfl
    all_goals simp [PMF.pure_apply]
  · intro s₁ s₂ h12
    fin_cases s₁ <;> fin_cases s₂ <;> simp [rN] at h12 ⊢
  · intro π hanti
    have hval : ∀ s a : Fin 2, fhActionVal P r 0 rN s a =
        if s = 0 ∧ a = 0 then 1 / 2 else if s = 0 ∧ a = 1 then 0 else
        if s = 1 ∧ a = 0 then 1 / 2 else 1 := fun s a ↦ by
      rw [fhActionVal_def]
      fin_cases s <;> fin_cases a <;>
        simp [P, r, rN, PMF.pure_apply, hhalf]
    by_cases h0 : π 0 0 = 0
    · by_cases h1 : π 0 1 = 0
      · refine ⟨1, ?_⟩
        rw [fhPolicyValue_step P r rN 1 π (by decide), fhOptValue_step _ _ P r rN 1 (by decide),
          fhPolicyValue_terminal, fhOptValue_terminal, fhPolicyBellmanOp_apply]
        have hopt : (1 : ℝ) ≤ fhOptBellmanOp (fun _ _ ↦ Finset.univ)
            (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 1 := by
          refine le_trans ?_ (fhActionVal_le_fhOptBellmanOp (fun _ _ ↦ Finset.univ)
            (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 1 (Finset.mem_univ (1 : Fin 2)))
          rw [hval]; simp
        have hpol : fhActionVal P r 0 rN 1 (π 0 1) = 1 / 2 := by
          rw [hval, h1]; simp
        linarith
      · have h1' : π 0 1 = 1 := by omega
        have hlt := hanti (by decide : (0 : Fin 2) ≤ 1)
        omega
    · have h0' : π 0 0 = 1 := by omega
      refine ⟨0, ?_⟩
      rw [fhPolicyValue_step P r rN 1 π (by decide), fhOptValue_step _ _ P r rN 1 (by decide),
        fhPolicyValue_terminal, fhOptValue_terminal, fhPolicyBellmanOp_apply]
      have hopt : (1 / 2 : ℝ) ≤ fhOptBellmanOp (fun _ _ ↦ Finset.univ)
          (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 0 := by
        refine le_trans ?_ (fhActionVal_le_fhOptBellmanOp (fun _ _ ↦ Finset.univ)
          (fun _ _ ↦ Finset.univ_nonempty) P r 0 rN 0 (Finset.mem_univ (0 : Fin 2)))
        rw [hval]; simp
      have hpol : fhActionVal P r 0 rN 0 (π 0 0) = 0 := by
        rw [hval, h0']; simp
      linarith

end PutermanSharpness

end ProbabilityTheory

end
end
