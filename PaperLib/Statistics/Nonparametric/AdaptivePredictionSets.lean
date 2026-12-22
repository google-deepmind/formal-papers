/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Adaptive Prediction Sets Nonconformity Scores

This module develops Adaptive Prediction Sets ($\mathrm{APS}$) nonconformity scores for finite
multi-class label spaces, establishing prefix-sum evaluations, monotonicity, endpoint bounds, and
tie-invariance of top-$k$ interval scores across nonincreasing rearrangements.

## Main definitions

* `ProbabilityTheory.descendingSortPerm`: canonical permutation sorting a finite real tuple in
  nonincreasing order, breaking ties stably by original index.
* `ProbabilityTheory.apsScore`: the Adaptive Prediction Sets ($\mathrm{APS}$) cumulative
  nonconformity score $\sum_{i \le \pi^{-1}(y)} p(\pi(i))$.
* `ProbabilityTheory.topKClassFinset`: the finset of top-$k$ classes under a permutation $\pi$.

## Main results

* `ProbabilityTheory.descendingSortPerm_def`,
  `ProbabilityTheory.antitone_comp_descendingSortPerm`,
  `ProbabilityTheory.apply_descendingSortPerm_zero_eq_sup'`: definitional expansion, antitone
  ordering, and maximum attainment at index `0` for `ProbabilityTheory.descendingSortPerm`.
* `ProbabilityTheory.apsScore_def`, `ProbabilityTheory.apsScore_apply_perm`,
  `ProbabilityTheory.apsScore_apply_perm_zero`, `ProbabilityTheory.apsScore_nonneg_of_nonneg`,
  `ProbabilityTheory.apsScore_le_sum_of_nonneg`, `ProbabilityTheory.apsScore_apply_perm_last`,
  `ProbabilityTheory.apsScore_apply_perm_sub_one`, `ProbabilityTheory.monotone_apsScore_comp_perm`:
  prefix-sum evaluation, endpoint identities, bounds under nonnegativity, and monotonicity of the
  $\mathrm{APS}$ score.
* `ProbabilityTheory.topKClassFinset_def`, `ProbabilityTheory.mem_topKClassFinset_iff`,
  `ProbabilityTheory.topKClassFinset_nonempty`, `ProbabilityTheory.sup'_apsScore_topKClassFinset`,
  `ProbabilityTheory.sup'_apsScore_topKClassFinset_eq_of_antitone`: top-$k$ class finset
  characterizations and tie-invariance of the maximum $\mathrm{APS}$ score over top-$k$ intervals
  across all nonincreasing rearrangements.

## References

* Y. Romano, M. Sesia, and E. J. Candès, *Classification with Valid and Adaptive Coverage*,
  Adv. Neural Inf. Process. Syst. **33** (2020), 3581–3591.
* A. N. Angelopoulos and S. Bates, *Conformal Prediction: A Gentle Introduction*, Found. Trends
  Mach. Learn. **16** (2023), no. 4, 494–591, doi:10.1561/2200000101.
* Disha Ghandwani, Neeraj Sarna, Yuanyuan Li, Yang Lin, *An In-Depth Examination of Risk
  Assessment in Multi-Class Classification Algorithms*, arXiv:2412.04166 (2024) (source licensed
  under CC BY 4.0).

## Tags

adaptive prediction sets, conformal prediction, nonconformity score, nonparametric statistics
-/

public section

open scoped Finset

namespace ProbabilityTheory

section AdaptivePredictionSets

/-- Canonical permutation sorting a finite real tuple $p : \mathrm{Fin}\,K \to \mathbb{R}$ in
nonincreasing order, breaking ties stably by original index. -/
@[expose] noncomputable def descendingSortPerm {K : ℕ} (p : Fin K → ℝ) : Equiv.Perm (Fin K) :=
  Tuple.sortDesc p

/-- Definitional expansion of `ProbabilityTheory.descendingSortPerm`. -/
theorem descendingSortPerm_def {K : ℕ} (p : Fin K → ℝ) :
    descendingSortPerm p = Tuple.sort (OrderDual.toDual ∘ p) := rfl

/-- Composing a finite real tuple with `ProbabilityTheory.descendingSortPerm` yields an antitone
(nonincreasing) sequence. -/
theorem antitone_comp_descendingSortPerm {K : ℕ} (p : Fin K → ℝ) :
    Antitone (p ∘ descendingSortPerm p) :=
  Tuple.antitone_sortDesc p

/-- For $K \ge 1$, the first entry under `ProbabilityTheory.descendingSortPerm` attains the
maximum of $p$. -/
theorem apply_descendingSortPerm_zero_eq_sup' {K : ℕ} [NeZero K] (p : Fin K → ℝ) :
    p (descendingSortPerm p 0) = Finset.univ.sup' Finset.univ_nonempty p := by
  refine le_antisymm (Finset.le_sup' p (Finset.mem_univ _)) (Finset.sup'_le _ _ fun c _ ↦ ?_)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    antitone_comp_descendingSortPerm p (Fin.zero_le ((descendingSortPerm p).symm c))

/-- The Adaptive Prediction Sets ($\mathrm{APS}$) nonconformity score of class
$y \in \mathrm{Fin}\,K$ under class-score tuple $p : \mathrm{Fin}\,K \to \mathbb{R}$ and
permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\,K)$, defined as the cumulative sum
$\sum_{i \le \pi^{-1}(y)} p(\pi(i))$. -/
@[expose] def apsScore {K : ℕ} (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (y : Fin K) : ℝ :=
  ∑ i : Fin K, if i ≤ π.symm y then p (π i) else 0

/-- Definitional expansion of `ProbabilityTheory.apsScore`. -/
theorem apsScore_def {K : ℕ} (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (y : Fin K) :
    apsScore p π y = ∑ i : Fin K, if i ≤ π.symm y then p (π i) else 0 := rfl

/-- Evaluation of `ProbabilityTheory.apsScore` at $\pi(k)$ as a prefix sum over `Finset.Iic k`. -/
@[simp, grind =]
theorem apsScore_apply_perm {K : ℕ} (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (k : Fin K) :
    apsScore p π (π k) = ∑ i ∈ Finset.Iic k, p (π i) := by
  rw [apsScore_def, π.symm_apply_apply, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]

/-- At rank $0$ under $\pi$, `ProbabilityTheory.apsScore` equals $p(\pi(0))$. -/
theorem apsScore_apply_perm_zero {K : ℕ} [NeZero K] (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) :
    apsScore p π (π 0) = p (π 0) := by
  rw [apsScore_apply_perm, show Finset.Iic (0 : Fin K) = {0} from Finset.Iic_bot,
    Finset.sum_singleton]

/-- When all entries of $p$ are nonnegative, `ProbabilityTheory.apsScore` is nonnegative. -/
theorem apsScore_nonneg_of_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ c, 0 ≤ p c)
    (π : Equiv.Perm (Fin K)) (y : Fin K) :
    0 ≤ apsScore p π y := by
  rw [apsScore_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hp (π i), le_rfl]

/-- When all entries of $p$ are nonnegative, `ProbabilityTheory.apsScore` is bounded above by the
total sum $\sum_c p(c)$. -/
theorem apsScore_le_sum_of_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ c, 0 ≤ p c)
    (π : Equiv.Perm (Fin K)) (y : Fin K) :
    apsScore p π y ≤ ∑ c : Fin K, p c := by
  rw [apsScore_def]
  calc
    ∑ i : Fin K, (if i ≤ π.symm y then p (π i) else 0)
        ≤ ∑ i : Fin K, p (π i) :=
      Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [le_rfl, hp (π i)]
    _ = ∑ c : Fin K, p c := Equiv.sum_comp π p

/-- At the final rank `Fin.last K`, `ProbabilityTheory.apsScore` equals the total sum
$\sum_c p(c)$. -/
theorem apsScore_apply_perm_last {K : ℕ} (p : Fin (K + 1) → ℝ) (π : Equiv.Perm (Fin (K + 1))) :
    apsScore p π (π (Fin.last K)) = ∑ c : Fin (K + 1), p c := by
  rw [apsScore_apply_perm]
  have huniv : Finset.Iic (Fin.last K) = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Fin.le_last, Finset.mem_univ]
  rw [huniv, Equiv.sum_comp π p]

/-- At the final rank $K - 1$ for $K \ge 1$, `ProbabilityTheory.apsScore` equals the total sum
$\sum_c p(c)$. -/
theorem apsScore_apply_perm_sub_one {K : ℕ} [NeZero K] (p : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) :
    apsScore p π (π ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos⟩) = ∑ c : Fin K, p c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K)
  exact apsScore_apply_perm_last p π

/-- When all entries of $p$ are nonnegative, $k \mapsto s_{\mathrm{APS}}(p, \pi, \pi(k))$ is
monotone nondecreasing. -/
theorem monotone_apsScore_comp_perm {K : ℕ} {p : Fin K → ℝ} (hp : ∀ c, 0 ≤ p c)
    (π : Equiv.Perm (Fin K)) :
    Monotone (fun k : Fin K ↦ apsScore p π (π k)) := by
  intro k₁ k₂ hk
  simp only [apsScore_apply_perm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hk)
    fun i _ _ ↦ hp (π i)

/-- The finset of top-$k$ classes $\{\pi(0), \dots, \pi(k - 1)\}$ under permutation $\pi$. -/
@[expose] def topKClassFinset {K : ℕ} (π : Equiv.Perm (Fin K)) (k : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun y ↦ (π.symm y : ℕ) < k

/-- Definitional expansion of `ProbabilityTheory.topKClassFinset`. -/
theorem topKClassFinset_def {K : ℕ} (π : Equiv.Perm (Fin K)) (k : ℕ) :
    topKClassFinset π k = Finset.univ.filter fun y ↦ (π.symm y : ℕ) < k := rfl

/-- Membership characterization for `ProbabilityTheory.topKClassFinset`. -/
@[simp, grind =]
theorem mem_topKClassFinset_iff {K : ℕ} (π : Equiv.Perm (Fin K)) (k : ℕ) (y : Fin K) :
    y ∈ topKClassFinset π k ↔ (π.symm y : ℕ) < k := by
  simp only [topKClassFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Whenever $0 < k \le K$, the top-$k$ class finset under any permutation $\pi$ is nonempty. -/
theorem topKClassFinset_nonempty {K k : ℕ} (hk : 0 < k) (hkK : k ≤ K) (π : Equiv.Perm (Fin K)) :
    (topKClassFinset π k).Nonempty := by
  refine ⟨π ⟨0, lt_of_lt_of_le hk hkK⟩, ?_⟩
  simp only [mem_topKClassFinset_iff, Equiv.symm_apply_apply, hk]

/-- For $0 < k \le K$ and nonnegative $p$, the maximum $\mathrm{APS}$ score over the top-$k$
classes under $\pi$ equals the prefix sum $\sum_{j=0}^{k-1} p(\pi(j))$. -/
theorem sup'_apsScore_topKClassFinset {K k : ℕ} (hk : 0 < k) (hkK : k ≤ K)
    {p : Fin K → ℝ} (hp : ∀ c, 0 ≤ p c) (π : Equiv.Perm (Fin K)) :
    (topKClassFinset π k).sup' (topKClassFinset_nonempty hk hkK π) (apsScore p π) =
      ∑ j : Fin k, p (π ⟨j.val, lt_of_lt_of_le j.isLt hkK⟩) := by
  let kLast : Fin K := ⟨k - 1, by omega⟩
  have hkLast_mem : π kLast ∈ topKClassFinset π k := by
    simp only [mem_topKClassFinset_iff, Equiv.symm_apply_apply, kLast]
    omega
  have hsup :
      (topKClassFinset π k).sup' (topKClassFinset_nonempty hk hkK π) (apsScore p π) =
        apsScore p π (π kLast) := by
    refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_)
      (Finset.le_sup' (apsScore p π) hkLast_mem)
    rw [mem_topKClassFinset_iff] at hy
    have hle : π.symm y ≤ kLast := Fin.le_def.mpr (Nat.le_sub_one_of_lt hy)
    simpa only [Equiv.apply_symm_apply] using monotone_apsScore_comp_perm hp π hle
  rw [hsup, apsScore_apply_perm]
  refine (Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt hkK⟩ : Fin K))
    (fun j _ ↦ Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega)))
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  have hi_le : (i : ℕ) ≤ k - 1 := Fin.le_def.mp (Finset.mem_Iic.mp hi)
  exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Top-$k$ interval tie-invariance: for $0 < k \le K$ and nonnegative $p$, any two permutations
$\pi_1, \pi_2$ sorting $p$ in nonincreasing order yield the exact same maximum $\mathrm{APS}$
score over their respective top-$k$ class intervals. -/
theorem sup'_apsScore_topKClassFinset_eq_of_antitone {K k : ℕ} (hk : 0 < k) (hkK : k ≤ K)
    {p : Fin K → ℝ} (hp : ∀ c, 0 ≤ p c) {π₁ π₂ : Equiv.Perm (Fin K)}
    (hπ₁ : Antitone (p ∘ π₁)) (hπ₂ : Antitone (p ∘ π₂)) :
    (topKClassFinset π₁ k).sup' (topKClassFinset_nonempty hk hkK π₁) (apsScore p π₁) =
      (topKClassFinset π₂ k).sup' (topKClassFinset_nonempty hk hkK π₂) (apsScore p π₂) := by
  rw [sup'_apsScore_topKClassFinset hk hkK hp π₁, sup'_apsScore_topKClassFinset hk hkK hp π₂]
  have hm₁ : Monotone ((OrderDual.toDual ∘ p) ∘ π₁) := monotone_toDual_comp_iff.mpr hπ₁
  have hm₂ : Monotone ((OrderDual.toDual ∘ p) ∘ π₂) := monotone_toDual_comp_iff.mpr hπ₂
  have h_eq := Tuple.unique_monotone hm₁ hm₂
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg OrderDual.ofDual (congrFun h_eq ⟨j.val, lt_of_lt_of_le j.isLt hkK⟩)

end AdaptivePredictionSets

end ProbabilityTheory
