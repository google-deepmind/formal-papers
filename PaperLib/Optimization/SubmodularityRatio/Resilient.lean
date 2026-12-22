module

public import PaperLib.Optimization.SubmodularityRatio.CurvatureGreedy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oblivious and Two-Stage Resilient Greedy Set Maximization

Two-stage resilient greedy algorithms and worst-case approximation guarantees for maximizing
monotone (weakly submodular or submodular) set functions `f : Finset E → ℝ` over a finite ground
pool `D` subject to cardinality selection budget `K` and adversarial deletion budget `A < K`,
proved under standard Lean axioms:

1. **Top-`p` singleton selection and cut-set augmentation**: `Optimization.IsTopSingletonSet`,
   `Optimization.topSingletonSeq`, `Optimization.topSingletonSet`,
   `Optimization.topSingletonSet_isTopSingletonSet`, `Optimization.sum_le_sum_of_topSingleton`,
   and `Optimization.exists_cutSet_subset`.
2. **Bogunovic–Zhao–Cevher (2018) oblivious-greedy maximization**:
   `Optimization.IsObliviousGreedyRun`, `Optimization.obliviousGreedySet`,
   `Optimization.obliviousGreedySet_isObliviousGreedyRun`, `Optimization.obliviousBalanceProb`,
   `Optimization.obliviousGreedyFactor`, `Optimization.obliviousGreedyFactor_mono`,
   `Optimization.IsObliviousGreedyRun.approx`, `Optimization.obliviousGreedySet_approx`, and
   `Optimization.obliviousGreedySet_approx_of_ceil`.
3. **Tzoumas–Jadbabaie–Pappas (2018) two-stage resilient greedy maximization**:
   `Optimization.resilientBalanceFactor`, `Optimization.resilientGreedyFactor`,
   `Optimization.IsResilientGreedyRun`, `Optimization.resilientGreedySet`,
   `Optimization.resilientGreedySet_isResilientGreedyRun`,
   `Optimization.IsResilientGreedyRun.approx`, `Optimization.resilientGreedySet_approx`, and a
   concrete `Fin 3` witness (`Optimization.exists_resilientGreedySet_fin_three`).

## Main declarations

* `Optimization.IsTopSingletonSet`, `Optimization.topSingletonSeq`, `Optimization.topSingletonSet`,
  `Optimization.topSingletonSet_isTopSingletonSet`, `Optimization.sum_le_sum_of_topSingleton`,
  `Optimization.exists_cutSet_subset`.
* `Optimization.IsObliviousGreedyRun`, `Optimization.obliviousGreedySet`,
  `Optimization.obliviousGreedySet_isObliviousGreedyRun`, `Optimization.obliviousBalanceProb`,
  `Optimization.obliviousGreedyFactor`, `Optimization.obliviousGreedyFactor_mono`,
  `Optimization.IsObliviousGreedyRun.approx`, `Optimization.obliviousGreedySet_approx`,
  `Optimization.obliviousGreedySet_approx_of_ceil`.
* `Optimization.resilientBalanceFactor`, `Optimization.resilientGreedyFactor`,
  `Optimization.IsResilientGreedyRun`, `Optimization.resilientGreedySet`,
  `Optimization.resilientGreedySet_isResilientGreedyRun`,
  `Optimization.IsResilientGreedyRun.approx`, `Optimization.resilientGreedySet_approx`.
* `Optimization.exists_resilientGreedySet_fin_three`.

## References

* Jayanth Bhargav, Shreyas Sundaram, Mahsa Ghasemi, *Robust Information Selection for Hypothesis
  Testing with Misclassification Penalties*, arXiv:2502.14738 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Optimization

/-! ### Top-`p` singleton selection and adversarial cut-set augmentation -/

section TopSingleton
variable {E : Type*} [DecidableEq E]

/-- A subset `S ⊆ D` is a top-`p` singleton set for score `score : E → ℝ` if `S ⊆ D`,
`S.card = min p D.card`, and every element in `S` scores at least as high as every element
in `D \ S`. -/
def IsTopSingletonSet (score : E → ℝ) (D : Finset E) (p : ℕ) (S : Finset E) : Prop :=
  S ⊆ D ∧ S.card = min p D.card ∧ ∀ x ∈ S, ∀ y ∈ D \ S, score y ≤ score x

theorem isTopSingletonSet_def (score : E → ℝ) (D : Finset E) (p : ℕ) (S : Finset E) :
    IsTopSingletonSet score D p S =
      (S ⊆ D ∧ S.card = min p D.card ∧ ∀ x ∈ S, ∀ y ∈ D \ S, score y ≤ score x) := by rfl

theorem isTopSingletonSet_iff {score : E → ℝ} {D S : Finset E} {p : ℕ} :
    IsTopSingletonSet score D p S ↔
      S ⊆ D ∧ S.card = min p D.card ∧ ∀ x ∈ S, ∀ y ∈ D \ S, score y ≤ score x := by rfl

/-- Canonical top-`p` singleton selection sequence over ground pool `D`. -/
noncomputable def topSingletonSeq (score : E → ℝ) (D : Finset E) : ℕ → Finset E
  | 0 => ∅
  | i + 1 => greedyPoolStep (fun x _ ↦ score x) (D \ topSingletonSeq score D i)
      (topSingletonSeq score D i)

/-- Canonical top-`p` singleton subset of `D` under `score : E → ℝ`. -/
noncomputable def topSingletonSet (score : E → ℝ) (D : Finset E) (p : ℕ) : Finset E :=
  topSingletonSeq score D (min p D.card)

theorem topSingletonSet_def (score : E → ℝ) (D : Finset E) (p : ℕ) :
    topSingletonSet score D p = topSingletonSeq score D (min p D.card) := by rfl

private lemma topSingletonSeq_subset (score : E → ℝ) (D : Finset E) (i : ℕ) :
    topSingletonSeq score D i ⊆ D := by
  induction i with
  | zero => exact Finset.empty_subset D
  | succ j ih =>
    by_cases hne : (D \ topSingletonSeq score D j).Nonempty
    · obtain ⟨m, hm, heq, _⟩ := exists_mem_greedyPoolStep
        (score := fun x _ ↦ score x) (S := topSingletonSeq score D j) hne
      rw [topSingletonSeq, heq]
      exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, ih⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [topSingletonSeq, hne, greedyPoolStep_of_empty]
      exact ih

/-- Every `topSingletonSet score D p` is contained in `D`. -/
theorem topSingletonSet_subset (score : E → ℝ) (D : Finset E) (p : ℕ) :
    topSingletonSet score D p ⊆ D :=
  topSingletonSeq_subset score D (min p D.card)

private lemma topSingletonSeq_spec (score : E → ℝ) (D : Finset E) :
    ∀ i ≤ D.card,
      (topSingletonSeq score D i).card = i ∧
        ∀ x ∈ topSingletonSeq score D i, ∀ y ∈ D \ topSingletonSeq score D i,
          score y ≤ score x := by
  intro i hi
  induction i with
  | zero => simp [topSingletonSeq]
  | succ j ih =>
    have hj : j < D.card := Nat.lt_of_succ_le hi
    obtain ⟨hcard_j, htop_j⟩ := ih hj.le
    have hsdiff_ne : (D \ topSingletonSeq score D j).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hcard_le : D.card ≤ (topSingletonSeq score D j).card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨m, hm, heq, hm_max⟩ := exists_mem_greedyPoolStep
      (score := fun x _ ↦ score x) (S := topSingletonSeq score D j) hsdiff_ne
    have hm_not : m ∉ topSingletonSeq score D j := (Finset.mem_sdiff.mp hm).2
    have hsucc_eq : topSingletonSeq score D (j + 1) = insert m (topSingletonSeq score D j) := heq
    refine ⟨?_, ?_⟩
    · rw [hsucc_eq, Finset.card_insert_of_notMem hm_not, hcard_j]
    · intro x hx y hy
      have hy_old : y ∈ D \ topSingletonSeq score D j := by
        rcases Finset.mem_sdiff.mp hy with ⟨hyD, hy_new⟩
        rw [hsucc_eq, Finset.mem_insert, not_or] at hy_new
        exact Finset.mem_sdiff.mpr ⟨hyD, hy_new.2⟩
      rw [hsucc_eq, Finset.mem_insert] at hx
      rcases hx with rfl | hx_old
      · exact hm_max y hy_old
      · exact (hm_max y hy_old).trans (htop_j x hx_old m hm)

/-- The canonical `topSingletonSet score D p` satisfies `IsTopSingletonSet score D p`. -/
theorem topSingletonSet_isTopSingletonSet (score : E → ℝ) (D : Finset E) (p : ℕ) :
    IsTopSingletonSet score D p (topSingletonSet score D p) := by
  refine ⟨topSingletonSet_subset score D p, ?_⟩
  exact topSingletonSeq_spec score D (min p D.card) (min_le_right p D.card)

/-- Cardinality of `topSingletonSet score D p` equals `min p D.card`. -/
theorem card_topSingletonSet (score : E → ℝ) (D : Finset E) (p : ℕ) :
    (topSingletonSet score D p).card = min p D.card :=
  (topSingletonSet_isTopSingletonSet score D p).2.1

/-- Weighted sum comparison across a top-`m₀` singleton partition: if `S₀` is a top-`m₀`
singleton set on `D`, `T ⊆ D \ S₀`, `0 ≤ β`, `β * T.card ≤ (S₀ \ S₀').card`, and
scores on `T` and `S₀ \ S₀'` are nonnegative, then
`β * ∑ y ∈ T, score y ≤ ∑ x ∈ S₀ \ S₀', score x`. -/
theorem sum_le_sum_of_topSingleton {score : E → ℝ} {D S₀ S₀' T : Finset E} {m₀ : ℕ}
    (htop : IsTopSingletonSet score D m₀ S₀) (hTD : T ⊆ D \ S₀)
    {β : ℝ} (hβ : 0 ≤ β) (hcard : β * (T.card : ℝ) ≤ ((S₀ \ S₀').card : ℝ))
    (hT_nonneg : ∀ y ∈ T, 0 ≤ score y) (hS_nonneg : ∀ x ∈ S₀ \ S₀', 0 ≤ score x) :
    β * (∑ y ∈ T, score y) ≤ ∑ x ∈ S₀ \ S₀', score x := by
  have htop' := isTopSingletonSet_iff.mp htop
  by_cases hT : T = ∅
  · subst hT
    simp only [Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg hS_nonneg
  · have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
    obtain ⟨y₀, hy₀, hy₀_max⟩ := T.exists_max_image score hTne
    have hy₀_pos : 0 ≤ score y₀ := hT_nonneg y₀ hy₀
    have hy₀_D : y₀ ∈ D \ S₀ := hTD hy₀
    have hsum_T : ∑ y ∈ T, score y ≤ (T.card : ℝ) * score y₀ := by
      calc
        ∑ y ∈ T, score y ≤ ∑ _y ∈ T, score y₀ := Finset.sum_le_sum hy₀_max
        _ = (T.card : ℝ) * score y₀ := by simp
    have hsum_S : ((S₀ \ S₀').card : ℝ) * score y₀ ≤ ∑ x ∈ S₀ \ S₀', score x := by
      calc
        ((S₀ \ S₀').card : ℝ) * score y₀ = ∑ _x ∈ S₀ \ S₀', score y₀ := by simp
        _ ≤ ∑ x ∈ S₀ \ S₀', score x :=
          Finset.sum_le_sum fun x hx ↦ htop'.2.2 x (Finset.sdiff_subset hx) y₀ hy₀_D
    calc
      β * (∑ y ∈ T, score y)
          ≤ β * ((T.card : ℝ) * score y₀) := mul_le_mul_of_nonneg_left hsum_T hβ
      _ = (β * (T.card : ℝ)) * score y₀ := by ring
      _ ≤ ((S₀ \ S₀').card : ℝ) * score y₀ := mul_le_mul_of_nonneg_right hcard hy₀_pos
      _ ≤ ∑ x ∈ S₀ \ S₀', score x := hsum_S

/-- Given `I_star`, `S₀`, and budget `A` with `(I_star ∩ S₀).card ≤ A`, there exists a subset
`B ⊆ I_star` containing `I_star ∩ S₀` such that `B.card ≤ A` and
`(I_star \ B).card ≤ I_star.card - A`. -/
theorem exists_cutSet_subset (I_star S₀ : Finset E) {A : ℕ}
    (hinter : (I_star ∩ S₀).card ≤ A) :
    ∃ B ⊆ I_star, I_star ∩ S₀ ⊆ B ∧ B.card ≤ A ∧ (I_star \ B).card ≤ I_star.card - A := by
  set B₀ := I_star ∩ S₀
  obtain ⟨B₁, hB₁_sub, hB₁_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left (I_star \ S₀).card (A - B₀.card))
  have hdisj : Disjoint B₀ B₁ :=
    Finset.disjoint_left.mpr fun x hx0 hx1 ↦
      (Finset.mem_sdiff.mp (hB₁_sub hx1)).2 (Finset.mem_inter.mp hx0).2
  have hB_sub : B₀ ∪ B₁ ⊆ I_star :=
    Finset.union_subset Finset.inter_subset_left (hB₁_sub.trans Finset.sdiff_subset)
  refine ⟨B₀ ∪ B₁, hB_sub, Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hB₁_card]
    omega
  · have hsplit : B₀.card + (I_star \ S₀).card = I_star.card :=
      Finset.card_inter_add_card_sdiff I_star S₀
    rw [Finset.card_sdiff_of_subset hB_sub, Finset.card_union_of_disjoint hdisj, hB₁_card]
    omega

end TopSingleton

/-! ### Bogunovic–Zhao–Cevher oblivious-greedy approximation guarantee -/

section ObliviousGreedy
variable {E : Type*} [DecidableEq E]

/-- Relational trajectory predicate for the Bogunovic–Zhao–Cevher two-stage oblivious greedy
algorithm on `(f, D)` with total cardinality budget `K` and first-stage top-singleton size `m₀`:
1. `S₀` is a top-`m₀` singleton set on `D` under `fun x ↦ f {x}`.
2. `(seq₁, S₁)` is a valid constrained greedy run on `D \ S₀` up to cardinality `K - m₀`.
3. `I = S₀ ∪ S₁`. -/
def IsObliviousGreedyRun (f : Finset E → ℝ) (D : Finset E) (K m₀ : ℕ)
    (S₀ : Finset E) (seq₁ : ℕ → Finset E) (S₁ I : Finset E) : Prop :=
  IsTopSingletonSet (fun x ↦ f {x}) D m₀ S₀ ∧
    IsGreedyFamilyRun f (D \ S₀) {S : Finset E | S ⊆ D \ S₀ ∧ S.card ≤ K - m₀} seq₁ S₁ ∧
    I = S₀ ∪ S₁

theorem isObliviousGreedyRun_def (f : Finset E → ℝ) (D : Finset E) (K m₀ : ℕ)
    (S₀ : Finset E) (seq₁ : ℕ → Finset E) (S₁ I : Finset E) :
    IsObliviousGreedyRun f D K m₀ S₀ seq₁ S₁ I =
      (IsTopSingletonSet (fun x ↦ f {x}) D m₀ S₀ ∧
        IsGreedyFamilyRun f (D \ S₀)
          {S : Finset E | S ⊆ D \ S₀ ∧ S.card ≤ K - m₀} seq₁ S₁ ∧
        I = S₀ ∪ S₁) := by rfl

theorem isObliviousGreedyRun_iff {f : Finset E → ℝ} {D S₀ S₁ I : Finset E} {K m₀ : ℕ}
    {seq₁ : ℕ → Finset E} :
    IsObliviousGreedyRun f D K m₀ S₀ seq₁ S₁ I ↔
      IsTopSingletonSet (fun x ↦ f {x}) D m₀ S₀ ∧
        IsGreedyFamilyRun f (D \ S₀)
          {S : Finset E | S ⊆ D \ S₀ ∧ S.card ≤ K - m₀} seq₁ S₁ ∧
        I = S₀ ∪ S₁ := by rfl

/-- The output `I` of an `IsObliviousGreedyRun` is contained in `D`. -/
theorem IsObliviousGreedyRun.subset {f : Finset E → ℝ} {D S₀ S₁ I : Finset E} {K m₀ : ℕ}
    {seq₁ : ℕ → Finset E} (hrun : IsObliviousGreedyRun f D K m₀ S₀ seq₁ S₁ I) :
    I ⊆ D := by
  rcases isObliviousGreedyRun_iff.mp hrun with ⟨h1, h2, h3⟩
  rw [h3]
  exact Finset.union_subset (isTopSingletonSet_iff.mp h1).1 (h2.subset.trans Finset.sdiff_subset)

/-- When `m₀ ≤ K`, the output `I` of an `IsObliviousGreedyRun` has cardinality at most `K`. -/
theorem IsObliviousGreedyRun.card_le {f : Finset E → ℝ} {D S₀ S₁ I : Finset E} {K m₀ : ℕ}
    {seq₁ : ℕ → Finset E} (hrun : IsObliviousGreedyRun f D K m₀ S₀ seq₁ S₁ I) (hm₀ : m₀ ≤ K) :
    I.card ≤ K := by
  rcases isObliviousGreedyRun_iff.mp hrun with ⟨h1, h2, h3⟩
  rw [h3]
  have hdisj : Disjoint S₀ S₁ :=
    Finset.disjoint_left.mpr fun x hx0 hx1 ↦ (Finset.mem_sdiff.mp (h2.subset hx1)).2 hx0
  rw [Finset.card_union_of_disjoint hdisj, (isTopSingletonSet_iff.mp h1).2.1, h2.card_eq_min]
  omega

/-- Canonical two-stage oblivious greedy subset `S₀ ∪ S₁` on `(f, D)` with budgets `(K, m₀)`. -/
noncomputable def obliviousGreedySet (f : Finset E → ℝ) (D : Finset E) (K m₀ : ℕ) : Finset E :=
  let S₀ := topSingletonSet (fun x ↦ f {x}) D m₀
  let S₁ := greedyFamilyOut f (D \ S₀) {S : Finset E | S ⊆ D \ S₀ ∧ S.card ≤ K - m₀}
  S₀ ∪ S₁

theorem obliviousGreedySet_def (f : Finset E → ℝ) (D : Finset E) (K m₀ : ℕ) :
    obliviousGreedySet f D K m₀ =
      topSingletonSet (fun x ↦ f {x}) D m₀ ∪
        greedyFamilyOut f (D \ topSingletonSet (fun x ↦ f {x}) D m₀)
          {S : Finset E |
            S ⊆ D \ topSingletonSet (fun x ↦ f {x}) D m₀ ∧ S.card ≤ K - m₀} := by rfl

/-- The canonical `obliviousGreedySet` is realized by an `IsObliviousGreedyRun`. -/
theorem obliviousGreedySet_isObliviousGreedyRun (f : Finset E → ℝ) (D : Finset E) (K m₀ : ℕ) :
    IsObliviousGreedyRun f D K m₀ (topSingletonSet (fun x ↦ f {x}) D m₀)
      (greedyFamilySeq f (D \ topSingletonSet (fun x ↦ f {x}) D m₀)
        {S : Finset E | S ⊆ D \ topSingletonSet (fun x ↦ f {x}) D m₀ ∧ S.card ≤ K - m₀})
      (greedyFamilyOut f (D \ topSingletonSet (fun x ↦ f {x}) D m₀)
        {S : Finset E | S ⊆ D \ topSingletonSet (fun x ↦ f {x}) D m₀ ∧ S.card ≤ K - m₀})
      (obliviousGreedySet f D K m₀) :=
  ⟨topSingletonSet_isTopSingletonSet (fun x ↦ f {x}) D m₀,
    greedyFamilyOut_isGreedyFamilyRun f _ _, rfl⟩

/-- `obliviousGreedySet f D K m₀` is contained in `D`. -/
theorem obliviousGreedySet_subset (f : Finset E → ℝ) (D : Finset E) (K m₀ : ℕ) :
    obliviousGreedySet f D K m₀ ⊆ D :=
  (obliviousGreedySet_isObliviousGreedyRun f D K m₀).subset

/-- When `m₀ ≤ K`, `obliviousGreedySet f D K m₀` has cardinality at most `K`. -/
theorem card_obliviousGreedySet_le (f : Finset E → ℝ) (D : Finset E) {K m₀ : ℕ}
    (hm₀ : m₀ ≤ K) : (obliviousGreedySet f D K m₀).card ≤ K :=
  (obliviousGreedySet_isObliviousGreedyRun f D K m₀).card_le hm₀

/-- Intermediate probability parameter `P = ((β - 1) * ν * (1 - α)) / (1 + (β - 1) * ν * (1 - α))`
in the Bogunovic–Zhao–Cevher oblivious-greedy bound. -/
noncomputable def obliviousBalanceProb (β ν α : ℝ) : ℝ :=
  (β - 1) * ν * (1 - α) / (1 + (β - 1) * ν * (1 - α))

theorem obliviousBalanceProb_def (β ν α : ℝ) :
    obliviousBalanceProb β ν α =
      (β - 1) * ν * (1 - α) / (1 + (β - 1) * ν * (1 - α)) := by rfl

/-- `obliviousBalanceProb β ν α` is nonnegative when `1 ≤ β`, `0 ≤ ν`, and `α ≤ 1`. -/
theorem obliviousBalanceProb_nonneg {β ν α : ℝ} (hβ : 1 ≤ β) (hν : 0 ≤ ν) (hα : α ≤ 1) :
    0 ≤ obliviousBalanceProb β ν α := by
  have hη : 0 ≤ (β - 1) * ν * (1 - α) := mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ) hν)
    (sub_nonneg.mpr hα)
  rw [obliviousBalanceProb_def]
  exact div_nonneg hη (by linarith)

/-- Worst-case approximation factor
`κ * P * (1 - exp (-γ * (K - m₀) / (K - A))) / (1 + P * (1 - exp (-γ * (K - m₀) / (K - A))))`
for the two-stage oblivious greedy algorithm with first-stage size `m₀`. -/
noncomputable def obliviousGreedyFactor (γ κ α ν β : ℝ) (K A m₀ : ℕ) : ℝ :=
  let P := obliviousBalanceProb β ν α
  let E := 1 - Real.exp (-γ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))
  κ * P * E / (1 + P * E)

theorem obliviousGreedyFactor_def (γ κ α ν β : ℝ) (K A m₀ : ℕ) :
    obliviousGreedyFactor γ κ α ν β K A m₀ =
      obliviousBalanceProb β ν α * κ *
          (1 - Real.exp (-γ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))) /
        (1 + obliviousBalanceProb β ν α *
          (1 - Real.exp (-γ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ)))) := by
  simp only [obliviousGreedyFactor]
  ring

private lemma one_sub_exp_neg_mul_div_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (a b : ℕ) :
    0 ≤ 1 - Real.exp (-γ * (a : ℝ) / (b : ℝ)) := by
  have hdiv : 0 ≤ γ * (a : ℝ) / (b : ℝ) :=
    div_nonneg (mul_nonneg hγ (Nat.cast_nonneg a)) (Nat.cast_nonneg b)
  have hneg : -γ * (a : ℝ) / (b : ℝ) ≤ 0 := by
    have : -γ * (a : ℝ) / (b : ℝ) = -(γ * (a : ℝ) / (b : ℝ)) := by ring
    linarith
  have hexp : Real.exp (-γ * (a : ℝ) / (b : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
  linarith

/-- `obliviousGreedyFactor` is nonnegative for nonnegative ratios and `α ≤ 1`, `1 ≤ β`. -/
theorem obliviousGreedyFactor_nonneg {γ κ α ν β : ℝ} (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hα : α ≤ 1) (hν : 0 ≤ ν) (hβ : 1 ≤ β) (K A m₀ : ℕ) :
    0 ≤ obliviousGreedyFactor γ κ α ν β K A m₀ := by
  rw [obliviousGreedyFactor_def]
  set P := obliviousBalanceProb β ν α
  set E := 1 - Real.exp (-γ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))
  have hP0 : 0 ≤ P := obliviousBalanceProb_nonneg hβ hν hα
  have hE0 : 0 ≤ E := one_sub_exp_neg_mul_div_nonneg hγ (K - m₀) (K - A)
  have hPE0 : 0 ≤ P * E := mul_nonneg hP0 hE0
  exact div_nonneg (mul_nonneg (mul_nonneg hP0 hκ) hE0) (by linarith)

/-- `obliviousGreedyFactor` is at most `1` when `0 ≤ γ`, `κ ≤ 1`, `α ≤ 1`, `0 ≤ ν`, `1 ≤ β`. -/
theorem obliviousGreedyFactor_le_one {γ κ α ν β : ℝ} (hγ : 0 ≤ γ)
    (hκ1 : κ ≤ 1) (hα : α ≤ 1) (hν : 0 ≤ ν) (hβ : 1 ≤ β) (K A m₀ : ℕ) :
    obliviousGreedyFactor γ κ α ν β K A m₀ ≤ 1 := by
  rw [obliviousGreedyFactor_def]
  set P := obliviousBalanceProb β ν α
  set E := 1 - Real.exp (-γ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))
  have hP0 : 0 ≤ P := obliviousBalanceProb_nonneg hβ hν hα
  have hE0 : 0 ≤ E := one_sub_exp_neg_mul_div_nonneg hγ (K - m₀) (K - A)
  have hPE0 : 0 ≤ P * E := mul_nonneg hP0 hE0
  have hden : 0 < 1 + P * E := by linarith
  rw [div_le_one hden]
  nlinarith

private lemma div_one_add_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (1 + x) ≤ y / (1 + y) := by
  have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ h1x h1y]
  nlinarith

/-- Monotonicity of `obliviousGreedyFactor` in `(γ, κ, α, ν)`: increasing `γ`, `κ`, `ν` and
decreasing `α` (subject to `0 ≤ γ₁ ≤ γ₂`, `0 ≤ κ₁ ≤ κ₂`, `α₂ ≤ α₁ ≤ 1`, `0 ≤ ν₁ ≤ ν₂`, `1 ≤ β`)
increases `obliviousGreedyFactor`. -/
theorem obliviousGreedyFactor_mono {γ₁ γ₂ κ₁ κ₂ α₁ α₂ ν₁ ν₂ β : ℝ} {K A m₀ : ℕ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂)
    (hα : α₂ ≤ α₁) (hα₁ : α₁ ≤ 1) (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) (hβ : 1 ≤ β) :
    obliviousGreedyFactor γ₁ κ₁ α₁ ν₁ β K A m₀ ≤
      obliviousGreedyFactor γ₂ κ₂ α₂ ν₂ β K A m₀ := by
  set η₁ := (β - 1) * ν₁ * (1 - α₁)
  set η₂ := (β - 1) * ν₂ * (1 - α₂)
  set P₁ := obliviousBalanceProb β ν₁ α₁
  set P₂ := obliviousBalanceProb β ν₂ α₂
  set E₁ := 1 - Real.exp (-γ₁ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))
  set E₂ := 1 - Real.exp (-γ₂ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))
  have hη₁ : 0 ≤ η₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ) hν₁) (sub_nonneg.mpr hα₁)
  have hη : η₁ ≤ η₂ := by
    have h1 : (β - 1) * ν₁ ≤ (β - 1) * ν₂ := mul_le_mul_of_nonneg_left hν (sub_nonneg.mpr hβ)
    exact mul_le_mul h1 (by linarith) (sub_nonneg.mpr hα₁)
      (mul_nonneg (sub_nonneg.mpr hβ) (hν₁.trans hν))
  have hP₁ : 0 ≤ P₁ := obliviousBalanceProb_nonneg hβ hν₁ hα₁
  have hP : P₁ ≤ P₂ := by
    dsimp only [P₁, P₂]
    rw [obliviousBalanceProb_def, obliviousBalanceProb_def]
    exact div_one_add_mono hη₁ hη
  have hE₁ : 0 ≤ E₁ := one_sub_exp_neg_mul_div_nonneg hγ₁ (K - m₀) (K - A)
  have hE : E₁ ≤ E₂ := by
    have hmul : γ₁ * ((K - m₀ : ℕ) : ℝ) ≤ γ₂ * ((K - m₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
    have hdiv : γ₁ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) ≤
        γ₂ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)
    have hneg : -γ₂ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) ≤
        -γ₁ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) := by
      have hid1 : -γ₁ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) =
          -(γ₁ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ)) := by ring
      have hid2 : -γ₂ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) =
          -(γ₂ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ)) := by ring
      rw [hid1, hid2]
      linarith
    have hexp := Real.exp_le_exp.mpr hneg
    linarith
  have hPE₁ : 0 ≤ P₁ * E₁ := mul_nonneg hP₁ hE₁
  have hPE : P₁ * E₁ ≤ P₂ * E₂ := mul_le_mul hP hE hE₁ (hP₁.trans hP)
  have hfrac : P₁ * E₁ / (1 + P₁ * E₁) ≤ P₂ * E₂ / (1 + P₂ * E₂) :=
    div_one_add_mono hPE₁ hPE
  have hfrac₁ : 0 ≤ P₁ * E₁ / (1 + P₁ * E₁) := div_nonneg hPE₁ (by linarith)
  rw [obliviousGreedyFactor_def, obliviousGreedyFactor_def]
  have hid1 : P₁ * κ₁ * E₁ / (1 + P₁ * E₁) = κ₁ * (P₁ * E₁ / (1 + P₁ * E₁)) := by ring
  have hid2 : P₂ * κ₂ * E₂ / (1 + P₂ * E₂) = κ₂ * (P₂ * E₂ / (1 + P₂ * E₂)) := by ring
  rw [hid1, hid2]
  exact mul_le_mul hκ hfrac hfrac₁ (hκ₁.trans hκ)

/-- When `A = c * K` and `m₀ = β * A` hold without ceiling rounding (`c < 1`, `0 < K`),
`((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) = (1 - β * c) / (1 - c)`. -/
theorem sub_div_sub_eq_of_exact_mul {K A m₀ : ℕ} {β c : ℝ} (hK : 0 < K) (hc : c < 1)
    (hA : (A : ℝ) = c * K) (hm₀ : (m₀ : ℝ) = β * A) (hm₀K : m₀ ≤ K) (hAK : A ≤ K) :
    ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) = (1 - β * c) / (1 - c) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1c : (1 : ℝ) - c ≠ 0 := sub_ne_zero.mpr hc.ne'
  rw [Nat.cast_sub hm₀K, Nat.cast_sub hAK, hm₀, hA]
  field_simp [hK_pos.ne', h1c]

private lemma greedy_defect_le_pow_any {P x : ℝ} {r : ℕ} {a : ℕ → ℝ}
    (hx1 : x ≤ 1) (hstep : ∀ i < r, x * (P - ∑ j ∈ Finset.range i, a j) ≤ a i) :
    ∀ m ≤ r, P - ∑ j ∈ Finset.range m, a j ≤ (1 - x) ^ m * P := by
  intro m hm
  induction m with
  | zero => simp
  | succ m' ih =>
    have hm' : m' < r := Nat.lt_of_succ_le hm
    have hih := ih hm'.le
    have hst := hstep m' hm'
    rw [Finset.sum_range_succ, pow_succ']
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul := mul_le_mul_of_nonneg_left hih h1x
    linarith

/-- **Bogunovic–Zhao–Cevher (2018) Oblivious-Greedy Approximation Theorem**: let
`f : Finset E → ℝ` be monotone with `0 ≤ f ∅`, let `D` be a finite ground pool, and let `I` be
produced by an `IsObliviousGreedyRun` on `(f, D, K, m₀)` where `A < K`, `1 ≤ β`,
`(A : ℝ) + (β - 1) * A ≤ m₀` (in particular `m₀ = Nat.ceil (β * A)`), and `m₀ ≤ K`. Then for
any attack set `I' ⊆ I` (`I'.card ≤ A`), any feasible benchmark `I_star ⊆ D` (`I_star.card ≤ K`),
and its worst-case attack set `I'_star ⊆ I_star` (`I'_star.card ≤ A`),
`obliviousGreedyFactor γ κ α ν β K A m₀ * f (I_star \ I'_star) ≤ f (I \ I')`,
where `γ = submodularityRatio f D (K - A)`, `κ = bipartiteSubadditivityRatio f D`,
`α = invGenCurvature f D`, and `ν = superadditivityRatio f D`. -/
theorem IsObliviousGreedyRun.approx [Fintype E] {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f ∅) {D : Finset E} {K A m₀ : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β)
    (hm₀_low : (A : ℝ) + (β - 1) * (A : ℝ) ≤ (m₀ : ℝ)) (hm₀_high : m₀ ≤ K)
    {S₀ : Finset E} {seq₁ : ℕ → Finset E} {S₁ I : Finset E}
    (hrun : IsObliviousGreedyRun f D K m₀ S₀ seq₁ S₁ I)
    {I' I_star I'_star : Finset E} (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A → f (I_star \ I'_star) ≤ f (I_star \ B)) :
    obliviousGreedyFactor (submodularityRatio f D (K - A))
        (bipartiteSubadditivityRatio f D) (invGenCurvature f D)
        (superadditivityRatio f D) β K A m₀ * f (I_star \ I'_star) ≤ f (I \ I') := by
  rcases isObliviousGreedyRun_iff.mp hrun with ⟨hrun1, hrun2, hrun3⟩
  have hrun1' := isTopSingletonSet_iff.mp hrun1
  let γ := submodularityRatio f D (K - A)
  let κ := bipartiteSubadditivityRatio f D
  let α := invGenCurvature f D
  let ν := superadditivityRatio f D
  let η := (β - 1) * ν * (1 - α)
  let P := obliviousBalanceProb β ν α
  let E_fac := 1 - Real.exp (-γ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))
  have hf_nonneg : ∀ S : Finset E, 0 ≤ f S := fun S ↦ hf0.trans (hf_mono (Finset.empty_subset S))
  have hγ0 : 0 ≤ γ := hf_mono.submodularityRatio_nonneg D (K - A)
  have hγ1 : γ ≤ 1 := submodularityRatio_le_one f D (by omega)
  have hκ0 : 0 ≤ κ := bipartiteSubadditivityRatio_nonneg fun S _ ↦ hf_nonneg S
  have hκ1 : κ ≤ 1 := bipartiteSubadditivityRatio_le_one f D
  have hα1 : α ≤ 1 := invGenCurvature_le_one hf_mono D
  have hν0 : 0 ≤ ν := superadditivityRatio_nonneg fun S _ ↦ hf_nonneg S
  have hη0 : 0 ≤ η := mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ) hν0) (sub_nonneg.mpr hα1)
  have hP0 : 0 ≤ P := obliviousBalanceProb_nonneg hβ hν0 hα1
  have hP_def : P = η / (1 + η) := obliviousBalanceProb_def β ν α
  have hE0 : 0 ≤ E_fac := one_sub_exp_neg_mul_div_nonneg hγ0 (K - m₀) (K - A)
  have hE1 : E_fac ≤ 1 := by
    have hexp : 0 < Real.exp (-γ * ((K - m₀ : ℕ) : ℝ) / ((K - A : ℕ) : ℝ)) := Real.exp_pos _
    linarith
  by_cases hDK : D.card ≤ K
  · have hI_eq_D : I = D := by
      have hdisj : Disjoint S₀ S₁ :=
        Finset.disjoint_left.mpr fun x hx0 hx1 ↦ (Finset.mem_sdiff.mp (hrun2.subset hx1)).2 hx0
      have hcard_I : I.card = D.card := by
        rw [hrun3, Finset.card_union_of_disjoint hdisj, hrun1'.2.1, hrun2.card_eq_min,
          Finset.card_sdiff_of_subset hrun1'.1]
        omega
      exact Finset.eq_of_subset_of_card_le hrun.subset hcard_I.ge
    have hB_card : (I' ∩ I_star).card ≤ A :=
      (Finset.card_le_card Finset.inter_subset_left).trans hI'card
    have hopt := hI'star_min (I' ∩ I_star) Finset.inter_subset_right hB_card
    have hsdiff_sub : I_star \ (I' ∩ I_star) ⊆ I \ I' := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
      exact Finset.mem_sdiff.mpr
        ⟨hI_eq_D ▸ hIstar_sub hx1, fun hm ↦ hx2 (Finset.mem_inter.mpr ⟨hm, hx1⟩)⟩
    have hval_le : f (I_star \ I'_star) ≤ f (I \ I') := hopt.trans (hf_mono hsdiff_sub)
    have hfac_le : obliviousGreedyFactor γ κ α ν β K A m₀ ≤ 1 :=
      obliviousGreedyFactor_le_one hγ0 hκ1 hα1 hν0 hβ K A m₀
    exact (mul_le_of_le_one_left (hf_nonneg _) hfac_le).trans hval_le
  · push Not at hDK
    have hm₀_lt_D : m₀ < D.card := lt_of_le_of_lt hm₀_high hDK
    have hS₀_card : S₀.card = m₀ := by rw [hrun1'.2.1, min_eq_left hm₀_lt_D.le]
    let V := f (I \ I')
    let I'₀ := I' ∩ S₀
    let I'₁ := I' \ S₀
    have hI'₀_sub : I'₀ ⊆ S₀ := Finset.inter_subset_right
    have hI'₁_sub : I'₁ ⊆ S₁ := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxI', hxS₀⟩
      have hxI := hI'sub hxI'
      rw [hrun3, Finset.mem_union] at hxI
      rcases hxI with h | h
      · exact False.elim (hxS₀ h)
      · exact h
    have hI'₁_D : I'₁ ⊆ D \ S₀ := hI'₁_sub.trans hrun2.subset
    have hI'_split : I'₀.card + I'₁.card = I'.card := Finset.card_inter_add_card_sdiff I' S₀
    have hcard_rel : (β - 1) * (I'₁.card : ℝ) ≤ ((S₀ \ I'₀).card : ℝ) := by
      have hsdiff0 : (S₀ \ I'₀).card = m₀ - I'₀.card := by
        rw [Finset.card_sdiff_of_subset hI'₀_sub, hS₀_card]
      have hcast0 : I'₀.card + I'₁.card ≤ A := hI'_split.le.trans hI'card
      have hcast_r : ((S₀ \ I'₀).card : ℝ) = (m₀ : ℝ) - (I'₀.card : ℝ) := by
        rw [hsdiff0]
        have : I'₀.card ≤ m₀ := (Finset.card_le_card hI'₀_sub).trans_eq hS₀_card
        exact Nat.cast_sub this
      have h1 : (I'₀.card : ℝ) + (I'₁.card : ℝ) ≤ (A : ℝ) := by exact_mod_cast hcast0
      have h2 : (I'₁.card : ℝ) ≤ (A : ℝ) := by
        have : I'₁.card ≤ A := by omega
        exact_mod_cast this
      nlinarith
    have hS₀_rem_le : f (S₀ \ I'₀) ≤ V := by
      refine hf_mono (Finset.subset_sdiff.mpr ⟨Finset.sdiff_subset.trans (hrun3 ▸
        Finset.subset_union_left), ?_⟩)
      exact Finset.disjoint_left.mpr fun x hx hxm ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hxm, Finset.sdiff_subset hx⟩)
    have hS₁_rem_le : f (S₁ \ I'₁) ≤ V := by
      refine hf_mono (Finset.subset_sdiff.mpr ⟨Finset.sdiff_subset.trans (hrun3 ▸
        Finset.subset_union_right), ?_⟩)
      exact Finset.disjoint_left.mpr fun x hx hxm ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr
        ⟨hxm, (Finset.mem_sdiff.mp (hrun2.subset (Finset.sdiff_subset hx))).2⟩)
    have hcurv_S₁ : (1 - α) * (f S₁ - f (S₁ \ I'₁)) ≤ ∑ y ∈ I'₁, f {y} :=
      one_sub_invGenCurvature_mul_sdiff_le hf_mono hf0
        (hrun2.subset.trans Finset.sdiff_subset) hI'₁_sub
    have htop_sum : (β - 1) * ∑ y ∈ I'₁, f {y} ≤ ∑ x ∈ S₀ \ I'₀, f {x} :=
      sum_le_sum_of_topSingleton hrun1 hI'₁_D (sub_nonneg.mpr hβ) hcard_rel
        (fun y _ ↦ hf_nonneg {y}) (fun x _ ↦ hf_nonneg {x})
    have hsuper_S₀ : ν * ∑ x ∈ S₀ \ I'₀, f {x} ≤ f (S₀ \ I'₀) :=
      superadditivityRatio_mul_sum_le (fun T _ ↦ hf_nonneg T)
        (Finset.sdiff_subset.trans hrun1'.1)
    have hP_fS₁ : P * f S₁ ≤ V := by
      have hη_bound : η * (f S₁ - V) ≤ V := by
        calc
          η * (f S₁ - V)
              ≤ η * (f S₁ - f (S₁ \ I'₁)) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left hS₁_rem_le (f S₁)) hη0
          _ = (β - 1) * ν * ((1 - α) * (f S₁ - f (S₁ \ I'₁))) := by ring
          _ ≤ (β - 1) * ν * ∑ y ∈ I'₁, f {y} :=
            mul_le_mul_of_nonneg_left hcurv_S₁ (mul_nonneg (sub_nonneg.mpr hβ) hν0)
          _ = ν * ((β - 1) * ∑ y ∈ I'₁, f {y}) := by ring
          _ ≤ ν * ∑ x ∈ S₀ \ I'₀, f {x} := mul_le_mul_of_nonneg_left htop_sum hν0
          _ ≤ f (S₀ \ I'₀) := hsuper_S₀
          _ ≤ V := hS₀_rem_le
      have h1η : (0 : ℝ) < 1 + η := by linarith
      rw [hP_def, div_mul_eq_mul_div, div_le_iff₀ h1η]
      linarith
    have hinter_le : (I_star ∩ I'₀).card ≤ A :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        ((Finset.card_le_card Finset.inter_subset_left).trans hI'card)
    obtain ⟨B, hB_sub, hB_inter, hB_card, hZB_card⟩ :=
      exists_cutSet_subset I_star I'₀ hinter_le
    let Z := I_star \ B
    let Z₀ := Z ∩ S₀
    let Z₁ := Z \ S₀
    have hopt_Z : f (I_star \ I'_star) ≤ f Z := hI'star_min B hB_sub hB_card
    have hZ_union : Z₀ ∪ Z₁ = Z := by
      ext x
      simp only [Z₀, Z₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ S₀ <;> simp [hx]
    have hZ_disj : Disjoint Z₀ Z₁ :=
      Finset.disjoint_left.mpr fun x h0 h1 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h0).2
    have hZ₀_D : Z₀ ⊆ D := Finset.inter_subset_left.trans (Finset.sdiff_subset.trans hIstar_sub)
    have hZ₁_D : Z₁ ⊆ D := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hIstar_sub)
    have hbip : κ * f Z ≤ f Z₀ + f Z₁ := by
      have h := bipartiteSubadditivityRatio_mul_le (fun S _ ↦ hf_nonneg S) hZ₀_D hZ₁_D hZ_disj
      rwa [hZ_union] at h
    have hZ₀_sub : Z₀ ⊆ I \ I' := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxZ, hxS₀⟩
      rcases Finset.mem_sdiff.mp hxZ with ⟨hxIs, hxB⟩
      refine Finset.mem_sdiff.mpr ⟨hrun3 ▸ Finset.mem_union_left S₁ hxS₀, fun hxI' ↦ ?_⟩
      exact hxB (hB_inter (Finset.mem_inter.mpr ⟨hxIs, Finset.mem_inter.mpr ⟨hxI', hxS₀⟩⟩))
    have hZ₀_le : f Z₀ ≤ V := hf_mono hZ₀_sub
    have hE_fZ₁ : E_fac * f Z₁ ≤ f S₁ := by
      by_cases hm₀K : m₀ = K
      · have hE_zero : E_fac = 0 := by simp [E_fac, hm₀K]
        rw [hE_zero, zero_mul]
        exact hf_nonneg S₁
      · have hm₀_lt_K : m₀ < K := lt_of_le_of_ne hm₀_high hm₀K
        set r := K - m₀
        have hr_le_pool : r ≤ (D \ S₀).card := by
          rw [Finset.card_sdiff_of_subset hrun1'.1, hS₀_card]
          omega
        obtain ⟨hpref, hS₁_eq⟩ := IsGreedyFamilyRun.card_prefix_and_out_eq hrun2
        rw [min_eq_left hr_le_pool] at hpref hS₁_eq
        have hrun2' := isGreedyFamilyRun_iff.mp hrun2
        have hZ₁_pool : Z₁ ⊆ D \ S₀ := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxZ, hxS₀⟩
          exact Finset.mem_sdiff.mpr ⟨hIstar_sub (Finset.sdiff_subset hxZ), hxS₀⟩
        have hZ₁_card : Z₁.card ≤ K - A :=
          (Finset.card_le_card Finset.sdiff_subset).trans
            (hZB_card.trans (Nat.sub_le_sub_right hIstar_card A))
        let a : ℕ → ℝ := fun j ↦ f (seq₁ (j + 1)) - f (seq₁ j)
        let P₀ : ℝ := f Z₁ - f ∅
        have hP₀_nonneg : 0 ≤ P₀ := sub_nonneg.mpr (hf_mono (Finset.empty_subset Z₁))
        have hk_pos : (0 : ℝ) < ((K - A : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1_le_k : (1 : ℝ) ≤ ((K - A : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - A)
        let x : ℝ := γ / ((K - A : ℕ) : ℝ)
        have hx1 : x ≤ 1 := (div_le_one hk_pos).mpr (hγ1.trans h1_le_k)
        have hstep : ∀ j < r, x * (P₀ - ∑ i ∈ Finset.range j, a i) ≤ a j := by
          intro j hj
          have hcand_ne := (hpref j hj.le).2 hj
          rcases isGreedyFamilyStep_iff.mp (hrun2'.2.1 j) with ⟨hemp, _⟩ |
              ⟨m, _, hins, hmax⟩
          · exact False.elim (hcand_ne.ne_empty hemp)
          · have hsub_cand : Z₁ \ seq₁ j ⊆
                greedyCandidates (D \ S₀)
                  {S : Finset E | S ⊆ D \ S₀ ∧ S.card ≤ r} (seq₁ j) := by
              intro y hy
              rcases Finset.mem_sdiff.mp hy with ⟨hyZ₁, hyseq⟩
              refine mem_greedyCandidates_iff.mpr ⟨hZ₁_pool hyZ₁, hyseq, ?_⟩
              refine ⟨Finset.insert_subset_iff.mpr ⟨hZ₁_pool hyZ₁, hrun2.seq_subset j⟩, ?_⟩
              rw [Finset.card_insert_of_notMem hyseq, (hpref j hj.le).1]
              exact hj
            have hseq_sub_D : seq₁ j ⊆ D := (hrun2.seq_subset j).trans Finset.sdiff_subset
            have hsdiff_card : (Z₁ \ seq₁ j).card ≤ K - A :=
              (Finset.card_le_card Finset.sdiff_subset).trans hZ₁_card
            have hsr := hf_mono.submodularityRatio_mul_contractSetFn_le hseq_sub_D
              hsdiff_card (Finset.disjoint_sdiff : Disjoint (seq₁ j) (Z₁ \ seq₁ j))
            have hcontr_ge : f Z₁ - f (seq₁ j) ≤ contractSetFn f (seq₁ j) (Z₁ \ seq₁ j) := by
              rw [contractSetFn_def, Finset.sdiff_union_self_eq_union]
              exact sub_le_sub_right (hf_mono Finset.subset_union_left) _
            have hsum_le : ∑ y ∈ Z₁ \ seq₁ j, marginalReturn f y (seq₁ j) ≤
                ((K - A : ℕ) : ℝ) * a j := by
              have ha_nonneg : 0 ≤ a j :=
                sub_nonneg.mpr (hf_mono (hrun2.seq_mono (Nat.le_succ j)))
              have h1 : ∑ y ∈ Z₁ \ seq₁ j, marginalReturn f y (seq₁ j) ≤
                  ∑ _y ∈ Z₁ \ seq₁ j, a j := by
                refine Finset.sum_le_sum fun y hy ↦ ?_
                have hle := hmax y (hsub_cand hy)
                have hmr_m : marginalReturn f m (seq₁ j) = a j := by
                  rw [marginalReturn_def, ← hins]
                exact hle.trans_eq hmr_m
              calc
                ∑ y ∈ Z₁ \ seq₁ j, marginalReturn f y (seq₁ j)
                    ≤ ((Z₁ \ seq₁ j).card : ℝ) * a j := by
                  simpa [Finset.sum_const, nsmul_eq_mul] using h1
                _ ≤ ((K - A : ℕ) : ℝ) * a j :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hsdiff_card) ha_nonneg
            have htel : ∑ i ∈ Finset.range j, a i = f (seq₁ j) - f ∅ :=
              sum_step_gains_of_seq_zero f hrun2'.1 j
            have hdef_eq : P₀ - ∑ i ∈ Finset.range j, a i = f Z₁ - f (seq₁ j) := by
              rw [htel]
              ring
            rw [hdef_eq]
            have hmul : γ * (f Z₁ - f (seq₁ j)) ≤ ((K - A : ℕ) : ℝ) * a j :=
              (mul_le_mul_of_nonneg_left hcontr_ge hγ0).trans (hsr.trans hsum_le)
            calc
              x * (f Z₁ - f (seq₁ j))
                  = (γ * (f Z₁ - f (seq₁ j))) / ((K - A : ℕ) : ℝ) := by ring
              _ ≤ (((K - A : ℕ) : ℝ) * a j) / ((K - A : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hmul hk_pos.le
              _ = a j := by field_simp [hk_pos.ne']
        have hdef := greedy_defect_le_pow_any hx1 hstep r le_rfl
        have htel_r : ∑ j ∈ Finset.range r, a j = f S₁ - f ∅ := by
          rw [hS₁_eq]
          exact sum_step_gains_of_seq_zero f hrun2'.1 r
        have hpow_le : (1 - x) ^ r ≤ Real.exp (-γ * ((r : ℕ) : ℝ) / ((K - A : ℕ) : ℝ)) := by
          have h1x_le : 1 - x ≤ Real.exp (-x) := by
            have := Real.add_one_le_exp (-x)
            linarith
          have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hx1) h1x_le r
          rw [← Real.exp_natCast_mul] at h1
          have hexp_arg : (r : ℝ) * (-x) = -γ * ((r : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) := by
            simp only [x]
            ring
          rwa [hexp_arg] at h1
        have hE_P₀ : E_fac * P₀ ≤ f S₁ - f ∅ := by
          have hmul_pow : (1 - x) ^ r * P₀ ≤
              Real.exp (-γ * ((r : ℕ) : ℝ) / ((K - A : ℕ) : ℝ)) * P₀ :=
            mul_le_mul_of_nonneg_right hpow_le hP₀_nonneg
          rw [htel_r] at hdef
          have : (1 - Real.exp (-γ * ((r : ℕ) : ℝ) / ((K - A : ℕ) : ℝ))) * P₀ ≤
              f S₁ - f ∅ := by linarith
          exact this
        have hE_empty : E_fac * f ∅ ≤ f ∅ := mul_le_of_le_one_left hf0 hE1
        have hsplit_Z₁ : E_fac * f Z₁ = E_fac * P₀ + E_fac * f ∅ := by
          simp only [P₀]
          ring
        linarith
    have h1 : P * E_fac * f Z₁ ≤ V := by
      calc
        P * E_fac * f Z₁ = P * (E_fac * f Z₁) := by ring
        _ ≤ P * f S₁ := mul_le_mul_of_nonneg_left hE_fZ₁ hP0
        _ ≤ V := hP_fS₁
    have h2 : P * E_fac * f Z₀ ≤ P * E_fac * V :=
      mul_le_mul_of_nonneg_left hZ₀_le (mul_nonneg hP0 hE0)
    have h3 : κ * P * E_fac * f (I_star \ I'_star) ≤ (1 + P * E_fac) * V := by
      calc
        κ * P * E_fac * f (I_star \ I'_star)
            ≤ κ * P * E_fac * f Z :=
          mul_le_mul_of_nonneg_left hopt_Z (mul_nonneg (mul_nonneg hκ0 hP0) hE0)
        _ = P * E_fac * (κ * f Z) := by ring
        _ ≤ P * E_fac * (f Z₀ + f Z₁) :=
          mul_le_mul_of_nonneg_left hbip (mul_nonneg hP0 hE0)
        _ = P * E_fac * f Z₀ + P * E_fac * f Z₁ := by ring
        _ ≤ P * E_fac * V + V := add_le_add h2 h1
        _ = (1 + P * E_fac) * V := by ring
    have hden_pos : 0 < 1 + P * E_fac := by
      have := mul_nonneg hP0 hE0
      linarith
    rw [obliviousGreedyFactor_def]
    have hnum_eq : P * κ * E_fac / (1 + P * E_fac) * f (I_star \ I'_star) =
        (κ * P * E_fac * f (I_star \ I'_star)) / (1 + P * E_fac) := by ring
    rw [hnum_eq, div_le_iff₀ hden_pos]
    have hcomm : V * (1 + P * E_fac) = (1 + P * E_fac) * V := by ring
    rw [hcomm]
    exact h3

/-- Specialization of `IsObliviousGreedyRun.approx` to the canonical `obliviousGreedySet`. -/
theorem obliviousGreedySet_approx [Fintype E] {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f ∅) {D : Finset E} {K A m₀ : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β)
    (hm₀_low : (A : ℝ) + (β - 1) * (A : ℝ) ≤ (m₀ : ℝ)) (hm₀_high : m₀ ≤ K)
    {I' I_star I'_star : Finset E} (hI'sub : I' ⊆ obliviousGreedySet f D K m₀)
    (hI'card : I'.card ≤ A) (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A → f (I_star \ I'_star) ≤ f (I_star \ B)) :
    obliviousGreedyFactor (submodularityRatio f D (K - A))
        (bipartiteSubadditivityRatio f D) (invGenCurvature f D)
        (superadditivityRatio f D) β K A m₀ * f (I_star \ I'_star) ≤
      f (obliviousGreedySet f D K m₀ \ I') :=
  (obliviousGreedySet_isObliviousGreedyRun f D K m₀).approx hf_mono hf0 hAK hβ hm₀_low hm₀_high
    hI'sub hI'card hIstar_sub hIstar_card hI'star_min

/-- Specialization of `obliviousGreedySet_approx` to `m₀ = Nat.ceil (β * A)`. -/
theorem obliviousGreedySet_approx_of_ceil [Fintype E] {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf0 : 0 ≤ f ∅) {D : Finset E} {K A : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β)
    (hceil : Nat.ceil (β * (A : ℝ)) ≤ K) {I' I_star I'_star : Finset E}
    (hI'sub : I' ⊆ obliviousGreedySet f D K (Nat.ceil (β * (A : ℝ))))
    (hI'card : I'.card ≤ A) (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A → f (I_star \ I'_star) ≤ f (I_star \ B)) :
    obliviousGreedyFactor (submodularityRatio f D (K - A))
        (bipartiteSubadditivityRatio f D) (invGenCurvature f D)
        (superadditivityRatio f D) β K A (Nat.ceil (β * (A : ℝ))) * f (I_star \ I'_star) ≤
      f (obliviousGreedySet f D K (Nat.ceil (β * (A : ℝ))) \ I') := by
  have hm₀_low : (A : ℝ) + (β - 1) * (A : ℝ) ≤ (Nat.ceil (β * (A : ℝ)) : ℝ) := by
    have h1 : (A : ℝ) + (β - 1) * (A : ℝ) = β * (A : ℝ) := by ring
    rw [h1]
    exact Nat.le_ceil (β * (A : ℝ))
  exact obliviousGreedySet_approx hf_mono hf0 hAK hβ hm₀_low hceil hI'sub hI'card
    hIstar_sub hIstar_card hI'star_min

end ObliviousGreedy

/-! ### Tzoumas–Jadbabaie–Pappas two-stage resilient submodular greedy -/

section ResilientGreedy
variable {E : Type*} [DecidableEq E]

/-- Budget-balancing factor `max (1 / (1 + A)) (1 / (K - A))` appearing in the
Tzoumas–Jadbabaie–Pappas two-stage resilient submodular greedy guarantee. -/
noncomputable def resilientBalanceFactor (K A : ℕ) : ℝ :=
  max (1 / (1 + (A : ℝ))) (1 / ((K - A : ℕ) : ℝ))

theorem resilientBalanceFactor_def (K A : ℕ) :
    resilientBalanceFactor K A = max (1 / (1 + (A : ℝ))) (1 / ((K - A : ℕ) : ℝ)) := by rfl

/-- `resilientBalanceFactor K A` is strictly positive for all `K A : ℕ`. -/
theorem resilientBalanceFactor_pos (K A : ℕ) :
    0 < resilientBalanceFactor K A := by
  rw [resilientBalanceFactor_def]
  have h1 : (0 : ℝ) < 1 / (1 + (A : ℝ)) := by positivity
  exact lt_of_lt_of_le h1 (le_max_left _ _)

/-- `resilientBalanceFactor K A ≤ 1` whenever `A < K`. -/
theorem resilientBalanceFactor_le_one {K A : ℕ} (hAK : A < K) :
    resilientBalanceFactor K A ≤ 1 := by
  rw [resilientBalanceFactor_def]
  have hA : (1 : ℝ) ≤ 1 + (A : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) A]
  have hKA : (1 : ℝ) ≤ ((K - A : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - A)
  exact max_le ((div_le_one (by positivity)).mpr hA) ((div_le_one (by positivity)).mpr hKA)

/-- Universal lower bound `2 / (K + 1) ≤ resilientBalanceFactor K A` whenever `A < K`. -/
theorem two_div_le_resilientBalanceFactor {K A : ℕ} (hAK : A < K) :
    2 / ((K : ℝ) + 1) ≤ resilientBalanceFactor K A := by
  rw [resilientBalanceFactor_def]
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hA1_pos : (0 : ℝ) < 1 + (A : ℝ) := by positivity
  have hKA_pos : (0 : ℝ) < ((K - A : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (1 + (A : ℝ)) + ((K - A : ℕ) : ℝ) = (K : ℝ) + 1 := by
    rw [Nat.cast_sub hAK.le]
    ring
  by_cases hle : 1 + (A : ℝ) ≤ ((K - A : ℕ) : ℝ)
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_div_iff₀ hK1_pos hA1_pos]
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [div_le_div_iff₀ hK1_pos hKA_pos]
    linarith

/-- Worst-case approximation factor
`max (1 - c) (resilientBalanceFactor K A) * curvatureExpFactor c` for the
Tzoumas–Jadbabaie–Pappas two-stage resilient greedy algorithm. -/
noncomputable def resilientGreedyFactor (c : ℝ) (K A : ℕ) : ℝ :=
  max (1 - c) (resilientBalanceFactor K A) * curvatureExpFactor c

theorem resilientGreedyFactor_def (c : ℝ) (K A : ℕ) :
    resilientGreedyFactor c K A =
      max (1 - c) (resilientBalanceFactor K A) * curvatureExpFactor c := by rfl

/-- `resilientGreedyFactor c K A` is nonnegative for `0 ≤ c`. -/
theorem resilientGreedyFactor_nonneg {c : ℝ} (hc0 : 0 ≤ c) (K A : ℕ) :
    0 ≤ resilientGreedyFactor c K A := by
  rw [resilientGreedyFactor_def]
  exact mul_nonneg (le_trans (resilientBalanceFactor_pos K A).le (le_max_right _ _))
    (curvatureExpFactor_nonneg hc0)

/-- `resilientGreedyFactor c K A ≤ 1` for `0 ≤ c` and `A < K`. -/
theorem resilientGreedyFactor_le_one {c : ℝ} (hc0 : 0 ≤ c) {K A : ℕ} (hAK : A < K) :
    resilientGreedyFactor c K A ≤ 1 := by
  rw [resilientGreedyFactor_def]
  have hmax_le : max (1 - c) (resilientBalanceFactor K A) ≤ 1 :=
    max_le (by linarith) (resilientBalanceFactor_le_one hAK)
  exact (mul_le_mul hmax_le (curvatureExpFactor_le_one hc0)
    (curvatureExpFactor_nonneg hc0) zero_le_one).trans_eq (one_mul 1)

/-- Antitonicity of `resilientGreedyFactor` in curvature `c`: if `0 ≤ c₁ ≤ c₂`, then
`resilientGreedyFactor c₂ K A ≤ resilientGreedyFactor c₁ K A`. -/
theorem resilientGreedyFactor_anti {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hcc : c₁ ≤ c₂) (K A : ℕ) :
    resilientGreedyFactor c₂ K A ≤ resilientGreedyFactor c₁ K A := by
  rw [resilientGreedyFactor_def, resilientGreedyFactor_def]
  have hmax_le : max (1 - c₂) (resilientBalanceFactor K A) ≤
      max (1 - c₁) (resilientBalanceFactor K A) :=
    max_le_max_right _ (by linarith)
  have hmax₁_nonneg : 0 ≤ max (1 - c₁) (resilientBalanceFactor K A) :=
    le_trans (resilientBalanceFactor_pos K A).le (le_max_right _ _)
  exact mul_le_mul hmax_le (curvatureExpFactor_anti hc₁ hcc)
    (curvatureExpFactor_nonneg (hc₁.trans hcc)) hmax₁_nonneg

/-- Explicit division identity for `resilientGreedyFactor` when `c ≠ 0`. -/
theorem resilientGreedyFactor_eq_div {c : ℝ} (hc : c ≠ 0) (K A : ℕ) :
    resilientGreedyFactor c K A =
      (max (1 - c) (resilientBalanceFactor K A) / c) * (1 - Real.exp (-c)) := by
  rw [resilientGreedyFactor_def, curvatureExpFactor_def]
  simp only [hc, ↓reduceIte]
  ring

/-- Relational trajectory predicate for the Tzoumas–Jadbabaie–Pappas two-stage resilient greedy
algorithm on `(g, D)` with selection budget `K` and adversarial deletion budget `A`:
1. `A₁` is a top-`A` singleton set on `D` under `fun x ↦ g {x}`.
2. `(seq₂, A₂)` is a valid constrained greedy run on `D \ A₁` up to cardinality `K - A₁.card`.
3. `I = A₁ ∪ A₂`. -/
def IsResilientGreedyRun (g : Finset E → ℝ) (D : Finset E) (K A : ℕ)
    (A₁ : Finset E) (seq₂ : ℕ → Finset E) (A₂ I : Finset E) : Prop :=
  IsTopSingletonSet (fun x ↦ g {x}) D A A₁ ∧
    IsGreedyFamilyRun g (D \ A₁)
      {S : Finset E | S ⊆ D \ A₁ ∧ S.card ≤ K - A₁.card} seq₂ A₂ ∧
    I = A₁ ∪ A₂

theorem isResilientGreedyRun_def (g : Finset E → ℝ) (D : Finset E) (K A : ℕ)
    (A₁ : Finset E) (seq₂ : ℕ → Finset E) (A₂ I : Finset E) :
    IsResilientGreedyRun g D K A A₁ seq₂ A₂ I =
      (IsTopSingletonSet (fun x ↦ g {x}) D A A₁ ∧
        IsGreedyFamilyRun g (D \ A₁)
          {S : Finset E | S ⊆ D \ A₁ ∧ S.card ≤ K - A₁.card} seq₂ A₂ ∧
        I = A₁ ∪ A₂) := by rfl

theorem isResilientGreedyRun_iff {g : Finset E → ℝ} {D A₁ A₂ I : Finset E} {K A : ℕ}
    {seq₂ : ℕ → Finset E} :
    IsResilientGreedyRun g D K A A₁ seq₂ A₂ I ↔
      IsTopSingletonSet (fun x ↦ g {x}) D A A₁ ∧
        IsGreedyFamilyRun g (D \ A₁)
          {S : Finset E | S ⊆ D \ A₁ ∧ S.card ≤ K - A₁.card} seq₂ A₂ ∧
        I = A₁ ∪ A₂ := by rfl

/-- The output `I` of an `IsResilientGreedyRun` is contained in `D`. -/
theorem IsResilientGreedyRun.subset {g : Finset E → ℝ} {D A₁ A₂ I : Finset E} {K A : ℕ}
    {seq₂ : ℕ → Finset E} (hrun : IsResilientGreedyRun g D K A A₁ seq₂ A₂ I) :
    I ⊆ D := by
  rcases isResilientGreedyRun_iff.mp hrun with ⟨h1, h2, h3⟩
  rw [h3]
  exact Finset.union_subset (isTopSingletonSet_iff.mp h1).1 (h2.subset.trans Finset.sdiff_subset)

/-- When `A ≤ K`, the output `I` of an `IsResilientGreedyRun` has cardinality at most `K`. -/
theorem IsResilientGreedyRun.card_le {g : Finset E → ℝ} {D A₁ A₂ I : Finset E} {K A : ℕ}
    {seq₂ : ℕ → Finset E} (hrun : IsResilientGreedyRun g D K A A₁ seq₂ A₂ I) (hAK : A ≤ K) :
    I.card ≤ K := by
  rcases isResilientGreedyRun_iff.mp hrun with ⟨h1, h2, h3⟩
  rw [h3]
  have hdisj : Disjoint A₁ A₂ :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (h2.subset hx2)).2 hx1
  rw [Finset.card_union_of_disjoint hdisj, h2.card_eq_min]
  have hA1 : A₁.card = min A D.card := (isTopSingletonSet_iff.mp h1).2.1
  omega

/-- When `A ≤ K ≤ D.card`, the output `I` of an `IsResilientGreedyRun` has cardinality `K`. -/
theorem IsResilientGreedyRun.card_eq {g : Finset E → ℝ} {D A₁ A₂ I : Finset E} {K A : ℕ}
    {seq₂ : ℕ → Finset E} (hrun : IsResilientGreedyRun g D K A A₁ seq₂ A₂ I)
    (hAK : A ≤ K) (hKD : K ≤ D.card) : I.card = K := by
  rcases isResilientGreedyRun_iff.mp hrun with ⟨h1, h2, h3⟩
  have h1' := isTopSingletonSet_iff.mp h1
  rw [h3]
  have hdisj : Disjoint A₁ A₂ :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (h2.subset hx2)).2 hx1
  rw [Finset.card_union_of_disjoint hdisj, h2.card_eq_min, Finset.card_sdiff_of_subset h1'.1]
  have hA1 : A₁.card = min A D.card := h1'.2.1
  omega

/-- Canonical two-stage resilient greedy subset `A₁ ∪ A₂` on `(g, D)` with budgets `(K, A)`. -/
noncomputable def resilientGreedySet (g : Finset E → ℝ) (D : Finset E) (K A : ℕ) : Finset E :=
  let A₁ := topSingletonSet (fun x ↦ g {x}) D A
  let A₂ := greedyFamilyOut g (D \ A₁) {S : Finset E | S ⊆ D \ A₁ ∧ S.card ≤ K - A₁.card}
  A₁ ∪ A₂

theorem resilientGreedySet_def (g : Finset E → ℝ) (D : Finset E) (K A : ℕ) :
    resilientGreedySet g D K A =
      topSingletonSet (fun x ↦ g {x}) D A ∪
        greedyFamilyOut g (D \ topSingletonSet (fun x ↦ g {x}) D A)
          {S : Finset E | S ⊆ D \ topSingletonSet (fun x ↦ g {x}) D A ∧
            S.card ≤ K - (topSingletonSet (fun x ↦ g {x}) D A).card} := by rfl

/-- The canonical `resilientGreedySet` is realized by an `IsResilientGreedyRun`. -/
theorem resilientGreedySet_isResilientGreedyRun (g : Finset E → ℝ) (D : Finset E) (K A : ℕ) :
    IsResilientGreedyRun g D K A (topSingletonSet (fun x ↦ g {x}) D A)
      (greedyFamilySeq g (D \ topSingletonSet (fun x ↦ g {x}) D A)
        {S : Finset E | S ⊆ D \ topSingletonSet (fun x ↦ g {x}) D A ∧
          S.card ≤ K - (topSingletonSet (fun x ↦ g {x}) D A).card})
      (greedyFamilyOut g (D \ topSingletonSet (fun x ↦ g {x}) D A)
        {S : Finset E | S ⊆ D \ topSingletonSet (fun x ↦ g {x}) D A ∧
          S.card ≤ K - (topSingletonSet (fun x ↦ g {x}) D A).card})
      (resilientGreedySet g D K A) :=
  ⟨topSingletonSet_isTopSingletonSet (fun x ↦ g {x}) D A,
    greedyFamilyOut_isGreedyFamilyRun g _ _, rfl⟩

/-- `resilientGreedySet g D K A` is contained in `D`. -/
theorem resilientGreedySet_subset (g : Finset E → ℝ) (D : Finset E) (K A : ℕ) :
    resilientGreedySet g D K A ⊆ D :=
  (resilientGreedySet_isResilientGreedyRun g D K A).subset

/-- When `A ≤ K`, `resilientGreedySet g D K A` has cardinality at most `K`. -/
theorem card_resilientGreedySet_le (g : Finset E → ℝ) (D : Finset E) {K A : ℕ}
    (hAK : A ≤ K) : (resilientGreedySet g D K A).card ≤ K :=
  (resilientGreedySet_isResilientGreedyRun g D K A).card_le hAK

/-- **Tzoumas–Jadbabaie–Pappas (2018) Two-Stage Resilient Submodular Greedy Theorem**: let
`g : Finset E → ℝ` be normalized (`g ∅ = 0`), monotone, and submodular, let `D` be a finite
ground pool, let `A < K`, and let `I = A₁ ∪ A₂` be produced by an `IsResilientGreedyRun` on
`(g, D, K, A)`. Then for any attack set `I' ⊆ I` (`I'.card ≤ A`), any feasible benchmark
`I_star ⊆ D` (`I_star.card ≤ K`), and its worst-case attack set `I'_star` satisfying
`∀ B ⊆ I_star, B.card ≤ A → g (I_star \ I'_star) ≤ g (I_star \ B)`,
`resilientGreedyFactor (submodularCurvature g D) K A * g (I_star \ I'_star) ≤ g (I \ I')`. -/
theorem IsResilientGreedyRun.approx {g : Finset E → ℝ} (hg0 : g ∅ = 0)
    (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g) {D : Finset E} {K A : ℕ}
    (hAK : A < K) {A₁ : Finset E} {seq₂ : ℕ → Finset E} {A₂ I : Finset E}
    (hrun : IsResilientGreedyRun g D K A A₁ seq₂ A₂ I)
    {I' I_star I'_star : Finset E} (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A → g (I_star \ I'_star) ≤ g (I_star \ B)) :
    resilientGreedyFactor (submodularCurvature g D) K A * g (I_star \ I'_star) ≤ g (I \ I') := by
  rcases isResilientGreedyRun_iff.mp hrun with ⟨hrun1, hrun2, hrun3⟩
  have hrun1' := isTopSingletonSet_iff.mp hrun1
  have hg_nonneg : ∀ S : Finset E, 0 ≤ g S := fun S ↦ hg0 ▸ hg_mono (Finset.empty_subset S)
  set c := submodularCurvature g D
  have hc0 : 0 ≤ c := submodularCurvature_nonneg hg_mono hg_sub D
  have hc1 : c ≤ 1 := submodularCurvature_le_one hg_mono D
  by_cases hDK : D.card ≤ K
  · have hI_eq_D : I = D := by
      have hdisj : Disjoint A₁ A₂ :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (hrun2.subset hx2)).2 hx1
      have hcard_I : I.card = D.card := by
        rw [hrun3, Finset.card_union_of_disjoint hdisj, hrun2.card_eq_min,
          Finset.card_sdiff_of_subset hrun1'.1]
        have hA1 : A₁.card = min A D.card := hrun1'.2.1
        omega
      exact Finset.eq_of_subset_of_card_le hrun.subset hcard_I.ge
    have hB_card : (I' ∩ I_star).card ≤ A :=
      (Finset.card_le_card Finset.inter_subset_left).trans hI'card
    have hopt := hI'star_min (I' ∩ I_star) Finset.inter_subset_right hB_card
    have hsdiff_sub : I_star \ (I' ∩ I_star) ⊆ I \ I' := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
      exact Finset.mem_sdiff.mpr
        ⟨hI_eq_D ▸ hIstar_sub hx1, fun hm ↦ hx2 (Finset.mem_inter.mpr ⟨hm, hx1⟩)⟩
    have hval_le : g (I_star \ I'_star) ≤ g (I \ I') := hopt.trans (hg_mono hsdiff_sub)
    have hfac_le : resilientGreedyFactor c K A ≤ 1 := resilientGreedyFactor_le_one hc0 hAK
    exact (mul_le_of_le_one_left (hg_nonneg _) hfac_le).trans hval_le
  · push Not at hDK
    have hA_lt_D : A < D.card := lt_trans hAK hDK
    have hA₁_card : A₁.card = A := by rw [hrun1'.2.1, min_eq_left hA_lt_D.le]
    have hstep1 : curvatureExpFactor c * g (I_star \ I'_star) ≤ g A₂ := by
      have hinter : (I_star ∩ A₁).card ≤ A :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq hA₁_card
      obtain ⟨B, hB_sub, hB_inter, hB_card, hT_card⟩ :=
        exists_cutSet_subset I_star A₁ hinter
      let T := I_star \ B
      have hT_sub : T ⊆ D \ A₁ := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxIs, hxB⟩
        exact Finset.mem_sdiff.mpr
          ⟨hIstar_sub hxIs, fun hxA1 ↦ hxB (hB_inter (Finset.mem_inter.mpr ⟨hxIs, hxA1⟩))⟩
      have hT_card' : T.card ≤ K - A := hT_card.trans (Nat.sub_le_sub_right hIstar_card A)
      have hrun2' : IsGreedyFamilyRun g (D \ A₁)
          {S : Finset E | S ⊆ D \ A₁ ∧ S.card ≤ K - A} seq₂ A₂ := hA₁_card ▸ hrun2
      have hcc := (IsGreedyFamilyRun.approx_of_submodularCurvature hg_mono hg_sub
        (by omega : 1 ≤ K - A) hrun2' hT_sub hT_card').2
      rw [hg0, sub_zero, sub_zero] at hcc
      have hcurv_le : submodularCurvature g (D \ A₁) ≤ c :=
        submodularCurvature_mono hg_mono hg_sub Finset.sdiff_subset
      have hce_le : curvatureExpFactor c ≤ curvatureExpFactor (submodularCurvature g (D \ A₁)) :=
        curvatureExpFactor_anti (submodularCurvature_nonneg hg_mono hg_sub (D \ A₁)) hcurv_le
      have hopt : g (I_star \ I'_star) ≤ g T := hI'star_min B hB_sub hB_card
      calc
        curvatureExpFactor c * g (I_star \ I'_star)
            ≤ curvatureExpFactor c * g T :=
          mul_le_mul_of_nonneg_left hopt (curvatureExpFactor_nonneg hc0)
        _ ≤ curvatureExpFactor (submodularCurvature g (D \ A₁)) * g T :=
          mul_le_mul_of_nonneg_right hce_le (hg_nonneg T)
        _ ≤ g A₂ := hcc
    have hstep2 : max (1 - c) (resilientBalanceFactor K A) * g A₂ ≤ g (I \ I') := by
      let V := g (I \ I')
      let I'₁ := I' ∩ A₁
      let I'₂ := I' \ A₁
      have hI'₁_sub : I'₁ ⊆ A₁ := Finset.inter_subset_right
      have hI'₂_sub : I'₂ ⊆ A₂ := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxI', hxA₁⟩
        have hxI := hI'sub hxI'
        rw [hrun3, Finset.mem_union] at hxI
        rcases hxI with h | h
        · exact False.elim (hxA₁ h)
        · exact h
      have hI'₂_D : I'₂ ⊆ D \ A₁ := hI'₂_sub.trans hrun2.subset
      have hI'_split : I'₁.card + I'₂.card = I'.card := Finset.card_inter_add_card_sdiff I' A₁
      have hcard_I'₂ : I'₂.card ≤ (A₁ \ I'₁).card := by
        rw [Finset.card_sdiff_of_subset hI'₁_sub, hA₁_card]
        omega
      have hA₁_rem_sub : A₁ \ I'₁ ⊆ I \ I' := by
        refine Finset.subset_sdiff.mpr ⟨Finset.sdiff_subset.trans (hrun3 ▸
          Finset.subset_union_left), ?_⟩
        exact Finset.disjoint_left.mpr fun x hx hxm ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hxm, Finset.sdiff_subset hx⟩)
      have hA₂_rem_sub : A₂ \ I'₂ ⊆ I \ I' := by
        refine Finset.subset_sdiff.mpr ⟨Finset.sdiff_subset.trans (hrun3 ▸
          Finset.subset_union_right), ?_⟩
        exact Finset.disjoint_left.mpr fun x hx hxm ↦ (Finset.mem_sdiff.mp hx).2
          (Finset.mem_sdiff.mpr
            ⟨hxm, (Finset.mem_sdiff.mp (hrun2.subset (Finset.sdiff_subset hx))).2⟩)
      have hdisj_rem : Disjoint (A₂ \ I'₂) (A₁ \ I'₁) :=
        Finset.disjoint_left.mpr fun x hx2 hx1 ↦
          (Finset.mem_sdiff.mp (hrun2.subset (Finset.sdiff_subset hx2))).2
            (Finset.sdiff_subset hx1)
      by_cases hI'₂_emp : I'₂ = ∅
      · have hA₂_sub : A₂ ⊆ I \ I' := by
          have heq : A₂ \ I'₂ = A₂ := by simp [hI'₂_emp]
          exact heq ▸ hA₂_rem_sub
        have hmax_le : max (1 - c) (resilientBalanceFactor K A) ≤ 1 :=
          max_le (by linarith) (resilientBalanceFactor_le_one hAK)
        exact (mul_le_of_le_one_left (hg_nonneg A₂) hmax_le).trans (hg_mono hA₂_sub)
      · have hI'₂_ne : I'₂.Nonempty := Finset.ne_empty_iff_nonempty.mp hI'₂_emp
        have hA₁_rem_ne : (A₁ \ I'₁).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.card_pos.mpr hI'₂_ne
          omega
        obtain ⟨x₀, hx₀⟩ := hA₁_rem_ne
        have hx₀_le_V : g {x₀} ≤ V :=
          hg_mono (Finset.singleton_subset_iff.mpr (hA₁_rem_sub hx₀))
        have hy_le_V : ∀ y ∈ D \ A₁, g {y} ≤ V := fun y hy ↦
          (hrun1'.2.2 x₀ (Finset.sdiff_subset hx₀) y hy).trans hx₀_le_V
        have hA₂_split : g A₂ ≤ g (A₂ \ I'₂) + ∑ y ∈ I'₂, g {y} := by
          have hunion : g A₂ ≤ g (A₂ \ I'₂) + g I'₂ := by
            have h := submodular_union_le_add_of_disjoint hg0 hg_sub
              (Finset.sdiff_disjoint : Disjoint (A₂ \ I'₂) I'₂)
            rwa [Finset.sdiff_union_of_subset hI'₂_sub] at h
          exact hunion.trans (add_le_add le_rfl (submodular_le_sum_singleton hg0 hg_sub I'₂))
        have hbound_1 : (1 - c) * g A₂ ≤ V := by
          have htop : ∑ y ∈ I'₂, g {y} ≤ ∑ x ∈ A₁ \ I'₁, g {x} := by
            have h := sum_le_sum_of_topSingleton hrun1 hI'₂_D zero_le_one
              (by simpa using (by exact_mod_cast hcard_I'₂ :
                (I'₂.card : ℝ) ≤ ((A₁ \ I'₁).card : ℝ)))
              (fun y _ ↦ hg_nonneg {y}) (fun x _ ↦ hg_nonneg {x})
            simpa using h
          have hcurv : (1 - c) * ∑ x ∈ A₁ \ I'₁, g {x} ≤
              g ((A₂ \ I'₂) ∪ (A₁ \ I'₁)) - g (A₂ \ I'₂) := by
            have h := one_sub_submodularCurvature_mul_sum_le hg_mono hg_sub
              (Finset.sdiff_subset.trans (hrun2.subset.trans Finset.sdiff_subset))
              (Finset.sdiff_subset.trans hrun1'.1) hdisj_rem
            have hmr : ∀ x ∈ A₁ \ I'₁, marginalReturn g x ∅ = g {x} := by
              intro x _
              rw [marginalReturn_def, hg0, sub_zero]
              rfl
            rwa [Finset.sum_congr rfl hmr] at h
          have hunion_le : g ((A₂ \ I'₂) ∪ (A₁ \ I'₁)) ≤ V :=
            hg_mono (Finset.union_subset hA₂_rem_sub hA₁_rem_sub)
          have h1c_nonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc1
          have hg_rem_nonneg : 0 ≤ g (A₂ \ I'₂) := hg_nonneg _
          have hstep_a : (1 - c) * g A₂ ≤
              (1 - c) * g (A₂ \ I'₂) + (1 - c) * ∑ x ∈ A₁ \ I'₁, g {x} := by
            calc
              (1 - c) * g A₂
                  ≤ (1 - c) * (g (A₂ \ I'₂) + ∑ y ∈ I'₂, g {y}) :=
                mul_le_mul_of_nonneg_left hA₂_split h1c_nonneg
              _ = (1 - c) * g (A₂ \ I'₂) + (1 - c) * ∑ y ∈ I'₂, g {y} := by ring
              _ ≤ (1 - c) * g (A₂ \ I'₂) + (1 - c) * ∑ x ∈ A₁ \ I'₁, g {x} :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left htop h1c_nonneg)
          nlinarith
        have hbound_2 : (1 / (1 + (A : ℝ))) * g A₂ ≤ V := by
          have h1A_pos : (0 : ℝ) < 1 + (A : ℝ) := by positivity
          have hsum_V : ∑ y ∈ I'₂, g {y} ≤ (I'₂.card : ℝ) * V := by
            calc
              ∑ y ∈ I'₂, g {y} ≤ ∑ _y ∈ I'₂, V :=
                Finset.sum_le_sum fun y hy ↦ hy_le_V y (hI'₂_D hy)
              _ = (I'₂.card : ℝ) * V := by simp
          have hI'₂_le_A : (I'₂.card : ℝ) ≤ (A : ℝ) := by
            have : I'₂.card ≤ A := by omega
            exact_mod_cast this
          have hV_nonneg : 0 ≤ V := hg_nonneg _
          have hrem_le_V : g (A₂ \ I'₂) ≤ V := hg_mono hA₂_rem_sub
          have hprod : g A₂ ≤ (1 + (A : ℝ)) * V := by nlinarith
          rw [one_div, inv_mul_le_iff₀ h1A_pos]
          exact hprod
        have hbound_3 : (1 / ((K - A : ℕ) : ℝ)) * g A₂ ≤ V := by
          have hKA_pos : (0 : ℝ) < ((K - A : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsum_A₂ : g A₂ ≤ (A₂.card : ℝ) * V := by
            calc
              g A₂ ≤ ∑ y ∈ A₂, g {y} := submodular_le_sum_singleton hg0 hg_sub A₂
              _ ≤ ∑ _y ∈ A₂, V :=
                Finset.sum_le_sum fun y hy ↦ hy_le_V y (hrun2.subset hy)
              _ = (A₂.card : ℝ) * V := by simp
          have hA₂_card : (A₂.card : ℝ) ≤ ((K - A : ℕ) : ℝ) := by
            have : A₂.card ≤ K - A := by
              rw [hrun2.card_eq_min, hA₁_card]
              exact min_le_left _ _
            exact_mod_cast this
          have hV_nonneg : 0 ≤ V := hg_nonneg _
          have hprod : g A₂ ≤ ((K - A : ℕ) : ℝ) * V :=
            hsum_A₂.trans (mul_le_mul_of_nonneg_right hA₂_card hV_nonneg)
          rw [one_div, inv_mul_le_iff₀ hKA_pos]
          exact hprod
        have hbal : resilientBalanceFactor K A * g A₂ ≤ V := by
          rw [resilientBalanceFactor_def, max_mul_of_nonneg _ _ (hg_nonneg A₂)]
          exact max_le hbound_2 hbound_3
        rw [max_mul_of_nonneg _ _ (hg_nonneg A₂)]
        exact max_le hbound_1 hbal
    have hmax_nonneg : 0 ≤ max (1 - c) (resilientBalanceFactor K A) :=
      le_trans (resilientBalanceFactor_pos K A).le (le_max_right _ _)
    calc
      resilientGreedyFactor c K A * g (I_star \ I'_star)
          = max (1 - c) (resilientBalanceFactor K A) *
              (curvatureExpFactor c * g (I_star \ I'_star)) := by
            rw [resilientGreedyFactor_def]
            ring
      _ ≤ max (1 - c) (resilientBalanceFactor K A) * g A₂ :=
            mul_le_mul_of_nonneg_left hstep1 hmax_nonneg
      _ ≤ g (I \ I') := hstep2

/-- Specialization of `IsResilientGreedyRun.approx` to the canonical `resilientGreedySet`. -/
theorem resilientGreedySet_approx {g : Finset E → ℝ} (hg0 : g ∅ = 0)
    (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g) {D : Finset E} {K A : ℕ}
    (hAK : A < K) {I' I_star I'_star : Finset E} (hI'sub : I' ⊆ resilientGreedySet g D K A)
    (hI'card : I'.card ≤ A) (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A → g (I_star \ I'_star) ≤ g (I_star \ B)) :
    resilientGreedyFactor (submodularCurvature g D) K A * g (I_star \ I'_star) ≤
      g (resilientGreedySet g D K A \ I') :=
  (resilientGreedySet_isResilientGreedyRun g D K A).approx hg0 hg_mono hg_sub hAK
    hI'sub hI'card hIstar_sub hIstar_card hI'star_min

end ResilientGreedy

/-! ### Concrete `Fin 3` witness for two-stage resilient greedy maximization -/

section Witness

/-- Concrete `Fin 3` witness of a normalized monotone submodular function `g` on `D = Finset.univ`
with strictly fractional curvature `submodularCurvature g Finset.univ = 1 / 2`, selection budget
`K = 2`, deletion budget `A = 1`, explicit `resilientGreedySet` cardinality `2`, and universal
resilient guarantee against every size-`≤ 1` adversarial deletion `I'`. -/
theorem exists_resilientGreedySet_fin_three :
    ∃ g : Finset (Fin 3) → ℝ,
      g ∅ = 0 ∧ Monotone g ∧ TauCeti.IsSubmodular g ∧
        submodularCurvature g Finset.univ = 1 / 2 ∧
        (resilientGreedySet g Finset.univ 2 1).card = 2 ∧
        ∀ I' ⊆ resilientGreedySet g Finset.univ 2 1, I'.card ≤ 1 →
          resilientGreedyFactor (submodularCurvature g Finset.univ) 2 1 *
            g (({0, 1} : Finset (Fin 3)) \ {0}) ≤
          g (resilientGreedySet g Finset.univ 2 1 \ I') := by
  let g : Finset (Fin 3) → ℝ := fun S ↦
    (if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then (1 : ℝ) else 0) + (S.card : ℝ)
  have h0 : g ∅ = 0 := by simp [g]
  have hg_mono : Monotone g := by
    intro A B hAB
    dsimp [g]
    have h1 : (if (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A then (1 : ℝ) else 0) ≤
        if (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B then (1 : ℝ) else 0 := by
      by_cases hA : (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A
      · have hB : (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B := hA.imp (fun h ↦ hAB h) (fun h ↦ hAB h)
        simp [hA, hB]
      · simp only [hA, ↓reduceIte]
        split_ifs <;> norm_num
    have h2 : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hAB
    linarith
  have hg_sub : TauCeti.IsSubmodular g := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    dsimp [g]
    have h1 :
        (if (0 : Fin 3) ∈ A ⊔ B ∨ (1 : Fin 3) ∈ A ⊔ B then (1 : ℝ) else 0) +
          (if (0 : Fin 3) ∈ A ⊓ B ∨ (1 : Fin 3) ∈ A ⊓ B then (1 : ℝ) else 0) ≤
        (if (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A then (1 : ℝ) else 0) +
          (if (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B then (1 : ℝ) else 0) := by
      by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;>
        by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases h1B : (1 : Fin 3) ∈ B <;>
        simp [h0A, h1A, h0B, h1B]
    have h2 : ((A ⊔ B).card : ℝ) + ((A ⊓ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A B
    linarith
  have hu : g (Finset.univ : Finset (Fin 3)) = 4 := by simp [g]; norm_num
  have hs0 : g ((Finset.univ : Finset (Fin 3)) \ {0}) = 3 := by
    have hc : ((Finset.univ : Finset (Fin 3)) \ {0}).card = 2 := by decide
    simp [g, hc]; norm_num
  have hs1 : g ((Finset.univ : Finset (Fin 3)) \ {1}) = 3 := by
    have hc : ((Finset.univ : Finset (Fin 3)) \ {1}).card = 2 := by decide
    simp [g, hc]; norm_num
  have hs2 : g ((Finset.univ : Finset (Fin 3)) \ {2}) = 3 := by
    have hc : ((Finset.univ : Finset (Fin 3)) \ {2}).card = 2 := by decide
    simp [g, hc]; norm_num
  have hg0 : g ({0} : Finset (Fin 3)) = 2 := by simp [g]; norm_num
  have hg1 : g ({1} : Finset (Fin 3)) = 2 := by simp [g]; norm_num
  have hg2 : g ({2} : Finset (Fin 3)) = 1 := by simp [g]
  have hcurv : submodularCurvature g Finset.univ = 1 / 2 := by
    have huniv : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hpos : ∀ e ∈ (Finset.univ : Finset (Fin 3)), g {e} ≠ 0 := by
      intro e _
      fin_cases e
      · change g ({0} : Finset (Fin 3)) ≠ 0; rw [hg0]; norm_num
      · change g ({1} : Finset (Fin 3)) ≠ 0; rw [hg1]; norm_num
      · change g ({2} : Finset (Fin 3)) ≠ 0; rw [hg2]; norm_num
    rw [submodularCurvature_eq_of_map_empty h0 huniv hpos]
    have hinf_eq : (Finset.univ : Finset (Fin 3)).inf' huniv
        (fun e ↦ (g Finset.univ - g (Finset.univ \ {e})) / g {e}) = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · have hle := Finset.inf'_le
          (fun e ↦ (g Finset.univ - g (Finset.univ \ {e})) / g {e})
          (Finset.mem_univ (0 : Fin 3))
        have hr0 : (g (Finset.univ : Finset (Fin 3)) -
            g ((Finset.univ : Finset (Fin 3)) \ {0})) / g ({0} : Finset (Fin 3)) = 1 / 2 := by
          rw [hu, hs0, hg0]
          norm_num
        exact hle.trans_eq hr0
      · rw [Finset.le_inf'_iff]
        intro e _
        fin_cases e
        · change (1 / 2 : ℝ) ≤ (g Finset.univ - g (Finset.univ \ {0})) / g {0}
          rw [hu, hs0, hg0]; norm_num
        · change (1 / 2 : ℝ) ≤ (g Finset.univ - g (Finset.univ \ {1})) / g {1}
          rw [hu, hs1, hg1]; norm_num
        · change (1 / 2 : ℝ) ≤ (g Finset.univ - g (Finset.univ \ {2})) / g {2}
          rw [hu, hs2, hg2]; norm_num
    rw [hinf_eq]
    norm_num
  have hcard : (resilientGreedySet g Finset.univ 2 1).card = 2 :=
    (resilientGreedySet_isResilientGreedyRun g Finset.univ 2 1).card_eq (by omega) (by decide)
  have hmin : ∀ B ⊆ ({0, 1} : Finset (Fin 3)), B.card ≤ 1 →
      g (({0, 1} : Finset (Fin 3)) \ {0}) ≤ g (({0, 1} : Finset (Fin 3)) \ B) := by
    intro B hB_sub hB_card
    have hval0 : g (({0, 1} : Finset (Fin 3)) \ {0}) = 2 := by
      have heq : ({0, 1} : Finset (Fin 3)) \ {0} = {1} := by decide
      rw [heq, hg1]
    rw [hval0]
    by_cases hB0 : B = ∅
    · subst hB0
      have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      simp [g, hcard01]
    · have hB_ne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB0
      obtain ⟨b, hb⟩ := hB_ne
      have hB_eq : B = {b} := by
        have h1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
        have hcard1 : B.card = 1 := le_antisymm hB_card h1
        exact (Finset.card_eq_one.mp hcard1).elim fun c hc ↦ by
          rw [hc] at hb ⊢
          have := Finset.mem_singleton.mp hb
          rw [this]
      subst hB_eq
      have hb01 := hB_sub (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb01
      rcases hb01 with rfl | rfl
      · have heq : ({0, 1} : Finset (Fin 3)) \ {0} = {1} := by decide
        rw [heq, hg1]
      · have heq : ({0, 1} : Finset (Fin 3)) \ {1} = {0} := by decide
        rw [heq, hg0]
  refine ⟨g, h0, hg_mono, hg_sub, hcurv, hcard, fun I' hI'sub hI'card ↦ ?_⟩
  exact resilientGreedySet_approx h0 hg_mono hg_sub (by omega : 1 < 2)
    hI'sub hI'card (Finset.subset_univ _) (by decide) hmin

end Witness

end Optimization
