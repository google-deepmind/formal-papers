/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ColoringBoundary
public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.SuitablePair

/-!
# Graph-Coloring Differential Privacy and Optimal Private Extensions

This module develops the graph-coloring formulation of binary $(L, U)$-privacy and
$(\varepsilon, \delta)$-differential privacy on connected simple graphs, establishing the multi-step
shortest-path characterization, necessary and sufficient extensibility conditions from
boundary-hitting sets, closed-form optimal extensions, and concrete finite-graph witnesses.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.restrictKernel`: restriction of a mechanism `M : V → Q → ℝ` to a vertex
  subset `A : Set V`.
* `InformationTheory.IsLUPrivate`: `(L, U)`-privacy of a mechanism on a simple graph `G`.
* `InformationTheory.UtilityDominates`: pointwise true-color utility dominance with respect to a
  vertex coloring `T : V → Q`.
* `InformationTheory.IsOptimalLUExtension`, `InformationTheory.IsOptimalDPExtension`: utility-
  optimal `(L, U)`-private and `(ε, δ)`-differentially private extensions of a partial mechanism on
  `H : Set V`.
* `InformationTheory.optimalLUExtension`, `InformationTheory.optimalDPExtension`: canonical
  shortest-path infimum extensions of a partial binary mechanism from `H` to `V`.

## Main results

* **Restriction and DP equivalence**: `InformationTheory.IsDiscreteMarkovKernel.restrict` and
  `InformationTheory.isLUPrivate_dp_iff_isApproxDP` (exact equivalence between
  $(L_{\mathrm{DP}}, U_{\mathrm{DP}})$-privacy and $(\varepsilon, \delta)$-differential privacy on
  two-element output spaces).
* **Multi-step path characterization**: `InformationTheory.isLUPrivate_iff_forall_mem_Icc` and
  single-color upper-bound criterion `InformationTheory.isLUPrivate_iff_forall_le_iterate`.
* **Optimal private extensions**: `InformationTheory.optimalDPExtension_apply_of_notMem`,
  `InformationTheory.isOptimalLUExtension_optimalLUExtension`,
  `InformationTheory.existsUnique_isOptimalLUExtension_iff`,
  `InformationTheory.isOptimalDPExtension_optimalDPExtension`, and
  `InformationTheory.existsUnique_isOptimalDPExtension_iff`.
* **Concrete finite-graph witnesses**: positive optimal extension witness on `pathGraph 3`
  (`InformationTheory.exists_isOptimalDPExtension_pathGraph_three`) and negative extensibility
  witness on `pathGraph 4` (`InformationTheory.not_exists_isApproxDP_extension_pathGraph_four`).

## References

* P. Kairouz, S. Oh, and P. Viswanath, *The Composition Theorem for Differential Privacy*, IEEE
  Transactions on Information Theory (2017), `doi:10.1109/tit.2017.2685505`, `arXiv:1311.0776`.
* J. Dong, A. Roth, and W. Su, *Gaussian Differential Privacy*, Journal of the Royal Statistical
  Society Series B (Statistical Methodology) (2022), `doi:10.1111/rssb.12454`, `arXiv:1905.02383`.
* C. Borgs, J. Chayes, A. Smith, and I. Zadik, *Revealing Network Structure, Confidentially:
  Improved Rates for Node-Private Graphon Estimation*, IEEE 59th Annual Symposium on Foundations of
  Computer Science (FOCS 2018), `doi:10.1109/focs.2018.00057`, `arXiv:1810.02183`.
* C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and
  Trends in Theoretical Computer Science **9** (2014), no. 3–4, 211–407,
  `doi:10.1561/0400000042`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `doi:10.1002/047174882x`, ISBN `978-0-471-24195-9`.
* A. Torkamani, J. Ebrahimi, P. Sadeghi, R. G. L. D'Oliveira, and M. Médard, *Optimal Binary
  Differential Privacy via Graphs* (2023).
* Sahel Torkamani, Javad B. Ebrahimi, Parastoo Sadeghi, Rafael G. L. D'Oliveira, Muriel Médard,
  *Optimal Binary Differential Privacy via Graphs*, arXiv:2310.20486 (2023) (source licensed
  under CC BY 4.0).

## Tags

differential privacy, graph coloring, boundary-hitting set, suitable pair, optimal mechanism
-/

public section

open scoped BigOperators

namespace InformationTheory

open ProbabilityTheory SimpleGraph

/-! ### Two-Color Probability Helpers -/

section TwoColorHelpers

private lemma univ_eq_pair_of_ne {Q : Type*} [Fintype Q] [DecidableEq Q]
    (hQ : Fintype.card Q = 2) {j₀ j₁ : Q} (hne : j₁ ≠ j₀) :
    (Finset.univ : Finset Q) = {j₀, j₁} := by
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  rw [Finset.card_pair hne.symm]
  exact hQ.le

private lemma eq_or_eq_of_card_eq_two {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {j₀ j₁ : Q} (hne : j₁ ≠ j₀) (j : Q) :
    j = j₀ ∨ j = j₁ := by
  classical
  have huniv := univ_eq_pair_of_ne hQ hne
  have hj : j ∈ ({j₀, j₁} : Finset Q) := huniv ▸ Finset.mem_univ j
  simpa using hj

private lemma finset_eq_cases_of_card_eq_two {Q : Type*} [Fintype Q] [DecidableEq Q]
    (hQ : Fintype.card Q = 2) {j₀ j₁ : Q} (hne : j₁ ≠ j₀) (S : Finset Q) :
    S = ∅ ∨ S = {j₀} ∨ S = {j₁} ∨ S = {j₀, j₁} := by
  by_cases hj₀ : j₀ ∈ S <;> by_cases hj₁ : j₁ ∈ S
  · refine Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm
      (univ_eq_pair_of_ne hQ hne ▸ Finset.subset_univ S) ?_)))
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_)
      (Finset.singleton_subset_iff.mpr hj₀)))
    rcases eq_or_eq_of_card_eq_two hQ hne x with hxj | hxj
    · rw [hxj]
      exact Finset.mem_singleton_self j₀
    · rw [hxj] at hx
      exact absurd hx hj₁
  · refine Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_)
      (Finset.singleton_subset_iff.mpr hj₁))))
    rcases eq_or_eq_of_card_eq_two hQ hne x with hxj | hxj
    · rw [hxj] at hx
      exact absurd hx hj₀
    · rw [hxj]
      exact Finset.mem_singleton_self j₁
  · refine Or.inl (Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_)
    rcases eq_or_eq_of_card_eq_two hQ hne x with hxj | hxj
    · rw [hxj] at hx
      exact hj₀ hx
    · rw [hxj] at hx
      exact hj₁ hx

private lemma isProbDist_add_eq_one_of_ne {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {P : Q → ℝ} (hP : IsProbDist P) {j₀ j₁ : Q} (hne : j₁ ≠ j₀) :
    P j₀ + P j₁ = 1 := by
  classical
  have hsum := hP.sum_eq_one
  rw [univ_eq_pair_of_ne hQ hne, Finset.sum_pair hne.symm] at hsum
  exact hsum

private lemma isProbDist_eq_one_sub_of_ne {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {P : Q → ℝ} (hP : IsProbDist P) {j₀ j₁ : Q} (hne : j₁ ≠ j₀) :
    P j₁ = 1 - P j₀ := by
  linarith [isProbDist_add_eq_one_of_ne hQ hP hne]

private lemma isProbDist_mem_Icc {Q : Type*} [Fintype Q]
    {P : Q → ℝ} (hP : IsProbDist P) (j : Q) :
    P j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hP.nonneg j, hP.le_one j⟩

private lemma eq_of_isProbDist_eq_at {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {P₁ P₂ : Q → ℝ} (h₁ : IsProbDist P₁) (h₂ : IsProbDist P₂)
    {j₀ : Q} (heq : P₁ j₀ = P₂ j₀) : P₁ = P₂ := by
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
  funext j
  rcases eq_or_eq_of_card_eq_two hQ hne j with rfl | rfl
  · exact heq
  · rw [isProbDist_eq_one_sub_of_ne hQ h₁ hne, isProbDist_eq_one_sub_of_ne hQ h₂ hne, heq]

private lemma isProbDist_binary {Q : Type*} [Fintype Q] [DecidableEq Q]
    (hQ : Fintype.card Q = 2) (j₀ : Q) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (fun j : Q ↦ if j = j₀ then p else 1 - p) := by
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · split_ifs
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
  · rw [univ_eq_pair_of_ne hQ hne, Finset.sum_pair hne.symm]
    simp [hne]

end TwoColorHelpers

/-! ### Mechanisms, $(L, U)$-Privacy, and Optimal Extensions -/

section GraphPrivacyDefs

variable {V Q : Type*}

/-- Restriction of a mechanism `M : V → Q → ℝ` to a vertex subset `A : Set V`. -/
@[expose] def restrictKernel (M : V → Q → ℝ) (A : Set V) : A → Q → ℝ :=
  fun u ↦ M u.val

/-- Definitional expansion of `InformationTheory.restrictKernel`. -/
theorem restrictKernel_def (M : V → Q → ℝ) (A : Set V) :
    restrictKernel M A = fun u ↦ M u.val := rfl

/-- Pointwise evaluation of `InformationTheory.restrictKernel`. -/
@[simp, grind =]
theorem restrictKernel_apply (M : V → Q → ℝ) (A : Set V) (u : A) (j : Q) :
    restrictKernel M A u j = M u.val j := rfl

/-- Restriction of a discrete Markov kernel to any subset is again a discrete Markov kernel. -/
theorem IsDiscreteMarkovKernel.restrict [Fintype Q] {M : V → Q → ℝ}
    (hM : IsDiscreteMarkovKernel M) (A : Set V) :
    IsDiscreteMarkovKernel (restrictKernel M A) :=
  fun u ↦ hM u.val

/-- A mechanism `M : V → Q → ℝ` is `(L, U)`-private on `G : SimpleGraph V` if for every
adjacent pair `G.Adj u v` and every color `j : Q`, `M v j ∈ [L (M u j), U (M u j)]`. -/
@[expose] def IsLUPrivate (G : SimpleGraph V) (L U : ℝ → ℝ) (M : V → Q → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ j : Q, M v j ∈ Set.Icc (L (M u j)) (U (M u j))

/-- Definitional expansion of `InformationTheory.IsLUPrivate`. -/
theorem isLUPrivate_def (G : SimpleGraph V) (L U : ℝ → ℝ) (M : V → Q → ℝ) :
    IsLUPrivate G L U M =
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ j : Q, M v j ∈ Set.Icc (L (M u j)) (U (M u j))) := rfl

/-- Characterization of `InformationTheory.IsLUPrivate`. -/
@[simp, grind =]
theorem isLUPrivate_iff (G : SimpleGraph V) (L U : ℝ → ℝ) (M : V → Q → ℝ) :
    IsLUPrivate G L U M ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ j : Q, M v j ∈ Set.Icc (L (M u j)) (U (M u j)) := Iff.rfl

/-- Mechanism `M₁` utility-dominates `M₂` with respect to `T : V → Q` if `M₁` achieves at
least as high true-output probability `M₁ v (T v) ≥ M₂ v (T v)` at every vertex `v : V`. -/
@[expose] def UtilityDominates (T : V → Q) (M₁ M₂ : V → Q → ℝ) : Prop :=
  ∀ v : V, M₂ v (T v) ≤ M₁ v (T v)

/-- Definitional expansion of `InformationTheory.UtilityDominates`. -/
theorem utilityDominates_def (T : V → Q) (M₁ M₂ : V → Q → ℝ) :
    UtilityDominates T M₁ M₂ = (∀ v : V, M₂ v (T v) ≤ M₁ v (T v)) := rfl

/-- Characterization of `InformationTheory.UtilityDominates`. -/
@[simp, grind =]
theorem utilityDominates_iff (T : V → Q) (M₁ M₂ : V → Q → ℝ) :
    UtilityDominates T M₁ M₂ ↔ ∀ v : V, M₂ v (T v) ≤ M₁ v (T v) := Iff.rfl

/-- A mechanism `M : V → Q → ℝ` is an optimal `(L, U)`-private extension of `M' : H → Q → ℝ`
with respect to `G` and `T` if `M` is an `(L, U)`-private Markov kernel extending `M'` that
utility-dominates every other `(L, U)`-private Markov kernel extending `M'`. -/
@[expose] def IsOptimalLUExtension [Fintype Q] (G : SimpleGraph V) (T : V → Q) (L U : ℝ → ℝ)
    (H : Set V) (M' : H → Q → ℝ) (M : V → Q → ℝ) : Prop :=
  IsDiscreteMarkovKernel M ∧ IsLUPrivate G L U M ∧ restrictKernel M H = M' ∧
    ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsLUPrivate G L U M₂ →
      restrictKernel M₂ H = M' → UtilityDominates T M M₂

/-- Definitional expansion of `InformationTheory.IsOptimalLUExtension`. -/
theorem isOptimalLUExtension_def [Fintype Q] (G : SimpleGraph V) (T : V → Q) (L U : ℝ → ℝ)
    (H : Set V) (M' : H → Q → ℝ) (M : V → Q → ℝ) :
    IsOptimalLUExtension G T L U H M' M =
      (IsDiscreteMarkovKernel M ∧ IsLUPrivate G L U M ∧ restrictKernel M H = M' ∧
        ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsLUPrivate G L U M₂ →
          restrictKernel M₂ H = M' → UtilityDominates T M M₂) := rfl

/-- Characterization of `InformationTheory.IsOptimalLUExtension`. -/
@[simp, grind =]
theorem isOptimalLUExtension_iff [Fintype Q] (G : SimpleGraph V) (T : V → Q) (L U : ℝ → ℝ)
    (H : Set V) (M' : H → Q → ℝ) (M : V → Q → ℝ) :
    IsOptimalLUExtension G T L U H M' M ↔
      IsDiscreteMarkovKernel M ∧ IsLUPrivate G L U M ∧ restrictKernel M H = M' ∧
        ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsLUPrivate G L U M₂ →
          restrictKernel M₂ H = M' → UtilityDominates T M M₂ := Iff.rfl

/-- A mechanism `M : V → Q → ℝ` is an optimal `(ε, δ)`-differentially private extension of
`M' : H → Q → ℝ` with respect to `G` and `T` if `M` is an `(ε, δ)`-DP Markov kernel extending
`M'` that utility-dominates every other `(ε, δ)`-DP Markov kernel extending `M'`. -/
@[expose] def IsOptimalDPExtension [Fintype Q] (G : SimpleGraph V) (T : V → Q) (ε δ : ℝ)
    (H : Set V) (M' : H → Q → ℝ) (M : V → Q → ℝ) : Prop :=
  IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ ∧ restrictKernel M H = M' ∧
    ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsApproxDP G.Adj M₂ ε δ →
      restrictKernel M₂ H = M' → UtilityDominates T M M₂

/-- Definitional expansion of `InformationTheory.IsOptimalDPExtension`. -/
theorem isOptimalDPExtension_def [Fintype Q] (G : SimpleGraph V) (T : V → Q) (ε δ : ℝ)
    (H : Set V) (M' : H → Q → ℝ) (M : V → Q → ℝ) :
    IsOptimalDPExtension G T ε δ H M' M =
      (IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ ∧ restrictKernel M H = M' ∧
        ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsApproxDP G.Adj M₂ ε δ →
          restrictKernel M₂ H = M' → UtilityDominates T M M₂) := rfl

/-- Characterization of `InformationTheory.IsOptimalDPExtension`. -/
@[simp, grind =]
theorem isOptimalDPExtension_iff [Fintype Q] (G : SimpleGraph V) (T : V → Q) (ε δ : ℝ)
    (H : Set V) (M' : H → Q → ℝ) (M : V → Q → ℝ) :
    IsOptimalDPExtension G T ε δ H M' M ↔
      IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ ∧ restrictKernel M H = M' ∧
        ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsApproxDP G.Adj M₂ ε δ →
          restrictKernel M₂ H = M' → UtilityDominates T M M₂ := Iff.rfl

end GraphPrivacyDefs

/-! ### Multi-Step Path Characterization and DP Equivalence -/

section PathCharacterization

variable {V Q : Type*}

private lemma upper_dp_of_isApproxDP [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} {M : V → Q → ℝ} (hM : IsDiscreteMarkovKernel M)
    {ε δ : ℝ} (hDP : IsApproxDP G.Adj M ε δ) {u v : V} (hadj : G.Adj u v) (j : Q) :
    M v j ≤ dpUpperFn ε δ (M u j) := by
  rw [isApproxDP_iff] at hDP
  obtain ⟨j', hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have h1 : M v j ≤ Real.exp ε * M u j + δ := by
    simpa using hDP hadj.symm {j}
  have h2 : M v j ≤ (Real.exp ε + δ - 1 + M u j) / Real.exp ε := by
    have hcomp : M u j' ≤ Real.exp ε * M v j' + δ := by
      simpa using hDP hadj {j'}
    rw [isProbDist_eq_one_sub_of_ne hQ (hM u) hne,
      isProbDist_eq_one_sub_of_ne hQ (hM v) hne] at hcomp
    rw [le_div_iff₀ hexp_pos]
    linarith
  rw [dpUpperFn_apply]
  exact le_min h1 (le_min h2 (hM.le_one v j))

/-- On a two-element output space `Q`, `(L_DP, U_DP)`-privacy on `G` coincides with
`(ε, δ)`-differential privacy with respect to `G.Adj` for all `ε ≥ 0` and `δ ≥ 0`. -/
theorem isLUPrivate_dp_iff_isApproxDP [Fintype Q] (hQ : Fintype.card Q = 2)
    (G : SimpleGraph V) (M : V → Q → ℝ) (hM : IsDiscreteMarkovKernel M)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) :
    IsLUPrivate G (dpLowerFn ε δ) (dpUpperFn ε δ) M ↔ IsApproxDP G.Adj M ε δ := by
  classical
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Q)
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
  constructor
  · intro hLU
    rw [isApproxDP_iff]
    intro u v hadj S
    rcases finset_eq_cases_of_card_eq_two hQ hne S with rfl | rfl | rfl | rfl
    · simpa using hδ0
    · simpa [dpUpperFn_apply] using le_trans (hLU hadj.symm j₀).2 (min_le_left _ _)
    · simpa [dpUpperFn_apply] using le_trans (hLU hadj.symm j₁).2 (min_le_left _ _)
    · have hu : ∑ y ∈ ({j₀, j₁} : Finset Q), M u y = 1 :=
        univ_eq_pair_of_ne hQ hne ▸ hM.sum_eq_one u
      have hv : ∑ y ∈ ({j₀, j₁} : Finset Q), M v y = 1 :=
        univ_eq_pair_of_ne hQ hne ▸ hM.sum_eq_one v
      rw [hu, hv, mul_one]
      linarith [Real.one_le_exp hε]
  · intro hDP u v hadj j
    obtain ⟨j', hj'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j
    refine ⟨?_, upper_dp_of_isApproxDP hQ hM hDP hadj j⟩
    rw [dpLowerFn_eq_one_sub_dpUpperFn, ← isProbDist_eq_one_sub_of_ne hQ (hM u) hj']
    have hup := upper_dp_of_isApproxDP hQ hM hDP hadj j'
    linarith [isProbDist_add_eq_one_of_ne hQ (hM v) hj']

private lemma mem_Icc_iterate_of_isLUPrivate_walk {G : SimpleGraph V} {L U : ℝ → ℝ}
    (hLU : IsSuitablePair L U) {M : V → Q → ℝ} (hM : ∀ v j, M v j ∈ Set.Icc 0 1)
    (hpriv : IsLUPrivate G L U M) (j : Q) :
    ∀ {d : ℕ} {u v : V} (p : G.Walk u v), p.length = d → G.dist u v = d →
      M v j ∈ Set.Icc (L^[d] (M u j)) (U^[d] (M u j))
  | 0, u, v, p, hlen, _ => by
      cases p with
      | nil => simp
      | cons _ _ => simp at hlen
  | d + 1, u, v, p, hlen, hdist => by
      cases p with
      | nil => simp at hlen
      | @cons _ w _ hadj q =>
          rw [Walk.length_cons] at hlen
          have hq_len : q.length = d := by omega
          have hdist_wv : G.dist w v = d := by
            have h1 : G.dist w v ≤ q.length := dist_le q
            have h2 : G.dist u v ≤ G.dist w v + 1 := dist_adj_le_succ hadj v
            omega
          have ih := mem_Icc_iterate_of_isLUPrivate_walk hLU hM hpriv j q hq_len hdist_wv
          have hstep := hpriv hadj j
          have hu_mem := hM u j
          have hw_mem := hM w j
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          refine ⟨le_trans ?_ ih.1, le_trans ih.2 ?_⟩
          · exact hLU.monoOn_iterate_left d (hLU.mapsTo_left hu_mem) hw_mem hstep.1
          · exact hLU.monoOn_iterate_right d hw_mem (hLU.mapsTo_right hu_mem) hstep.2

/-- On a connected graph `G`, a discrete Markov mechanism `M` is `(L, U)`-private for a suitable
pair `(L, U)` if and only if for all vertices `u, v : V` and every color `j : Q`,
`M v j ∈ [L^[G.dist u v] (M u j), U^[G.dist u v] (M u j)]`. -/
theorem isLUPrivate_iff_forall_mem_Icc [Fintype Q]
    {G : SimpleGraph V} (hconn : G.Connected) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {M : V → Q → ℝ} (hM : IsDiscreteMarkovKernel M) :
    IsLUPrivate G L U M ↔
      ∀ u v : V, ∀ j : Q, M v j ∈ Set.Icc (L^[G.dist u v] (M u j)) (U^[G.dist u v] (M u j)) := by
  constructor
  · intro hpriv u v j
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    exact mem_Icc_iterate_of_isLUPrivate_walk hLU
      (fun x c ↦ isProbDist_mem_Icc (hM x) c) hpriv j p hp rfl
  · intro hdist u v hadj j
    have h := hdist u v j
    rwa [dist_eq_one_iff_adj.mpr hadj, Function.iterate_one, Function.iterate_one] at h

/-- Single-color upper-bound characterization of `(L, U)`-privacy on a connected graph `G` with
a two-element color set `Q`: `M` is `(L, U)`-private if and only if
`M v j₀ ≤ U^[G.dist u v] (M u j₀)` for all `u, v : V` and a single fixed color `j₀ : Q`. -/
theorem isLUPrivate_iff_forall_le_iterate [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {M : V → Q → ℝ} (hM : IsDiscreteMarkovKernel M) (j₀ : Q) :
    IsLUPrivate G L U M ↔ ∀ u v : V, M v j₀ ≤ U^[G.dist u v] (M u j₀) := by
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
  constructor
  · intro hpriv u v
    exact ((isLUPrivate_iff_forall_mem_Icc hconn hLU hM).mp hpriv u v j₀).2
  · intro hupper u v hadj j
    have huv : M v j₀ ≤ U^[1] (M u j₀) := by
      simpa [dist_eq_one_iff_adj.mpr hadj] using hupper u v
    have hvu : M u j₀ ≤ U^[1] (M v j₀) := by
      simpa [dist_eq_one_iff_adj.mpr hadj.symm] using hupper v u
    have hsuff := hLU.sufficient_of_upper
      (isProbDist_mem_Icc (hM v) j₀)
      (isProbDist_mem_Icc (hM u) j₀) 1 huv hvu
    rcases eq_or_eq_of_card_eq_two hQ hne j with rfl | rfl
    · exact ⟨by simpa using hsuff.2.2.2.2.1, by simpa using huv⟩
    · rw [isProbDist_eq_one_sub_of_ne hQ (hM u) hne,
        isProbDist_eq_one_sub_of_ne hQ (hM v) hne]
      exact ⟨by simpa using hsuff.2.2.1, by simpa using hsuff.2.1⟩

end PathCharacterization

/-! ### Optimal Private Extensions from Boundary-Hitting Sets -/

section OptimalExtensions

variable {V Q : Type*}

/-- Canonical optimal `(L, U)`-private extension of a partial mechanism `M' : H → Q → ℝ`: it
agrees with `M'` on `H`, and at each `w ∉ H` sets the probability of `T w` to
`sInf {y | ∃ u : H, U^[G.dist w u.1] (M' u (T w)) = y}` (and `1 - p` on the complementary
color). -/
@[expose] noncomputable def optimalLUExtension (G : SimpleGraph V) (T : V → Q) (U : ℝ → ℝ)
    (H : Set V) (M' : H → Q → ℝ) (w : V) (j : Q) : ℝ := by
  classical
  exact if hw : w ∈ H then M' ⟨w, hw⟩ j
  else
    let p : ℝ := sInf {y : ℝ | ∃ u : H, U^[G.dist w u.val] (M' u (T w)) = y}
    if j = T w then p else 1 - p

/-- Definitional expansion of `InformationTheory.optimalLUExtension`. -/
theorem optimalLUExtension_def (G : SimpleGraph V) (T : V → Q) (U : ℝ → ℝ)
    (H : Set V) (M' : H → Q → ℝ) :
    optimalLUExtension G T U H M' = fun w j ↦ by
      classical
      exact if hw : w ∈ H then M' ⟨w, hw⟩ j
      else
        let p : ℝ := sInf {y : ℝ | ∃ u : H, U^[G.dist w u.val] (M' u (T w)) = y}
        if j = T w then p else 1 - p := rfl

/-- On vertices `w ∈ H`, `optimalLUExtension` reproduces `M'`. -/
@[simp, grind =]
theorem optimalLUExtension_of_mem (G : SimpleGraph V) (T : V → Q) (U : ℝ → ℝ)
    {H : Set V} (M' : H → Q → ℝ) {w : V} (hw : w ∈ H) (j : Q) :
    optimalLUExtension G T U H M' w j = M' ⟨w, hw⟩ j := by
  classical
  simp [optimalLUExtension, hw]

/-- Restriction of `optimalLUExtension` to `H` equals `M'`. -/
@[simp, grind =]
theorem restrictKernel_optimalLUExtension (G : SimpleGraph V) (T : V → Q) (U : ℝ → ℝ)
    (H : Set V) (M' : H → Q → ℝ) :
    restrictKernel (optimalLUExtension G T U H M') H = M' := by
  ext u j
  exact optimalLUExtension_of_mem G T U M' u.property j

/-- On vertices `w ∉ H`, `optimalLUExtension` assigns to the true color `T w` the infimum
`sInf {y | ∃ u : H, U^[G.dist w u.1] (M' u (T w)) = y}`. -/
theorem optimalLUExtension_self_of_notMem (G : SimpleGraph V) (T : V → Q) (U : ℝ → ℝ)
    {H : Set V} (M' : H → Q → ℝ) {w : V} (hw : w ∉ H) :
    optimalLUExtension G T U H M' w (T w) =
      sInf {y : ℝ | ∃ u : H, U^[G.dist w u.val] (M' u (T w)) = y} := by
  classical
  simp [optimalLUExtension, hw]

/-- On vertices `w ∉ H` and color `j ≠ T w`, `optimalLUExtension` equals
`1 - optimalLUExtension G T U H M' w (T w)`. -/
theorem optimalLUExtension_of_ne_of_notMem (G : SimpleGraph V) (T : V → Q) (U : ℝ → ℝ)
    {H : Set V} (M' : H → Q → ℝ) {w : V} (hw : w ∉ H) {j : Q} (hj : j ≠ T w) :
    optimalLUExtension G T U H M' w j = 1 - optimalLUExtension G T U H M' w (T w) := by
  classical
  simp [optimalLUExtension, hw, hj]

/-- Canonical optimal `(ε, δ)`-differentially private extension of `M' : H → Q → ℝ`, obtained by
instantiating `InformationTheory.optimalLUExtension` with `dpUpperFn ε δ`. -/
@[expose] noncomputable def optimalDPExtension (G : SimpleGraph V) (T : V → Q) (ε δ : ℝ)
    (H : Set V) (M' : H → Q → ℝ) : V → Q → ℝ :=
  optimalLUExtension G T (dpUpperFn ε δ) H M'

/-- Definitional expansion of `InformationTheory.optimalDPExtension`. -/
theorem optimalDPExtension_def (G : SimpleGraph V) (T : V → Q) (ε δ : ℝ)
    (H : Set V) (M' : H → Q → ℝ) :
    optimalDPExtension G T ε δ H M' = optimalLUExtension G T (dpUpperFn ε δ) H M' := rfl

/-- Pointwise evaluation of `InformationTheory.optimalDPExtension` in terms of `dpUpperBound`
for valid privacy parameters `ε ≥ 0`, `0 ≤ δ < 1`, and a Markov partial mechanism `M'`. -/
theorem optimalDPExtension_apply_of_notMem [Fintype Q]
    (G : SimpleGraph V) (T : V → Q) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {H : Set V} {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') {w : V} (hw : w ∉ H) :
    optimalDPExtension G T ε δ H M' w (T w) =
      sInf {y : ℝ | ∃ u : H, dpUpperBound ε δ (G.dist w u.val) (M' u (T w)) = y} := by
  rw [optimalDPExtension_def, optimalLUExtension_self_of_notMem G T (dpUpperFn ε δ) M' hw]
  congr 1
  ext y
  refine exists_congr fun u ↦ ?_
  rw [dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1
    (isProbDist_mem_Icc (hM' u) (T w)) (G.dist w u.val)]

private lemma sInf_targetSet_mem_Icc [Fintype Q]
    (G : SimpleGraph V) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hHne : H.Nonempty) {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M')
    (w : V) :
    sInf {y : ℝ | ∃ u : H, U^[G.dist w u.val] (M' u (T w)) = y} ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hHne with ⟨u₀, hu₀⟩
  let S : Set ℝ := {y : ℝ | ∃ u : H, U^[G.dist w u.val] (M' u (T w)) = y}
  have hSne : S.Nonempty := ⟨U^[G.dist w u₀] (M' ⟨u₀, hu₀⟩ (T w)), ⟨u₀, hu₀⟩, rfl⟩
  have hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1 := by
    rintro y ⟨u, rfl⟩
    exact hLU.iterate_mem_Icc_right (G.dist w u.val)
      (isProbDist_mem_Icc (hM' u) (T w))
  have hbdd : BddBelow S := ⟨0, fun y hy ↦ (hS y hy).1⟩
  have ⟨y₀, hy₀⟩ := hSne
  exact ⟨le_csInf hSne fun y hy ↦ (hS y hy).1, le_trans (csInf_le hbdd hy₀) (hS y₀ hy₀).2⟩

private lemma isDiscreteMarkovKernel_optimalLUExtension [Fintype Q] (hQ : Fintype.card Q = 2)
    (G : SimpleGraph V) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hHne : H.Nonempty) {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') :
    IsDiscreteMarkovKernel (optimalLUExtension G T U H M') := by
  classical
  intro w
  by_cases hw : w ∈ H
  · rw [isProbDist_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [optimalLUExtension_of_mem G T U M' hw j]
      exact hM'.nonneg ⟨w, hw⟩ j
    · simp_rw [optimalLUExtension_of_mem G T U M' hw]
      exact hM'.sum_eq_one ⟨w, hw⟩
  · have hp_mem := sInf_targetSet_mem_Icc G T hLU hHne hM' w
    have hbin := isProbDist_binary hQ (T w) hp_mem
    convert hbin using 1
    funext j
    by_cases hj : j = T w
    · simp [optimalLUExtension_self_of_notMem G T U M' hw, hj]
    · simp [optimalLUExtension_of_ne_of_notMem G T U M' hw hj,
        optimalLUExtension_self_of_notMem G T U M' hw, hj]

private lemma forall_color_le_iterate_on_H [Fintype Q] (hQ : Fintype.card Q = 2)
    (G : SimpleGraph V) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') {j₀ : Q}
    (hcond : ∀ u v : H, M' u j₀ ≤ U^[G.dist u.val v.val] (M' v j₀)) :
    ∀ u v : H, ∀ j : Q, M' u j ≤ U^[G.dist u.val v.val] (M' v j) := by
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
  intro u v j
  rcases eq_or_eq_of_card_eq_two hQ hne j with rfl | rfl
  · exact hcond u v
  · rw [isProbDist_eq_one_sub_of_ne hQ (hM' u) hne,
      isProbDist_eq_one_sub_of_ne hQ (hM' v) hne]
    have huv := hcond u v
    have hvu : M' v j₀ ≤ U^[G.dist u.val v.val] (M' u j₀) := by
      rw [G.dist_comm]
      exact hcond v u
    exact (hLU.sufficient_of_upper
      (isProbDist_mem_Icc (hM' u) j₀)
      (isProbDist_mem_Icc (hM' v) j₀)
      (G.dist u.val v.val) huv hvu).2.1

private lemma sInf_targetSet_le_U_sInf [Fintype Q]
    {G : SimpleGraph V} {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hHne : H.Nonempty) {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M')
    {a b : V} (hadj : G.Adj a b) (j : Q) :
    sInf {y : ℝ | ∃ u : H, U^[G.dist a u.val] (M' u j) = y} ≤
      U (sInf {y : ℝ | ∃ u : H, U^[G.dist b u.val] (M' u j) = y}) := by
  let S_a : Set ℝ := {y : ℝ | ∃ u : H, U^[G.dist a u.val] (M' u j) = y}
  let S_b : Set ℝ := {y : ℝ | ∃ u : H, U^[G.dist b u.val] (M' u j) = y}
  rcases hHne with ⟨u₀, hu₀⟩
  have hSa_ne : S_a.Nonempty := ⟨U^[G.dist a u₀] (M' ⟨u₀, hu₀⟩ j), ⟨u₀, hu₀⟩, rfl⟩
  have hSb_ne : S_b.Nonempty := ⟨U^[G.dist b u₀] (M' ⟨u₀, hu₀⟩ j), ⟨u₀, hu₀⟩, rfl⟩
  have hSa_Icc : ∀ y ∈ S_a, y ∈ Set.Icc (0 : ℝ) 1 := by
    rintro y ⟨u, rfl⟩
    exact hLU.iterate_mem_Icc_right (G.dist a u.val) (isProbDist_mem_Icc (hM' u) j)
  have hSb_Icc : ∀ y ∈ S_b, y ∈ Set.Icc (0 : ℝ) 1 := by
    rintro y ⟨u, rfl⟩
    exact hLU.iterate_mem_Icc_right (G.dist b u.val) (isProbDist_mem_Icc (hM' u) j)
  have hSa_bdd : BddBelow S_a := ⟨0, fun y hy ↦ (hSa_Icc y hy).1⟩
  have hSa_mem : sInf S_a ∈ Set.Icc (0 : ℝ) 1 := by
    have ⟨y₀, hy₀⟩ := hSa_ne
    exact ⟨le_csInf hSa_ne fun y hy ↦ (hSa_Icc y hy).1,
      le_trans (csInf_le hSa_bdd hy₀) (hSa_Icc y₀ hy₀).2⟩
  refine hLU.le_U_sInf_of_forall hSb_ne hSb_Icc hSa_mem ?_
  rintro y ⟨u, rfl⟩
  have h1 : sInf S_a ≤ U^[G.dist a u.val] (M' u j) := csInf_le hSa_bdd ⟨u, rfl⟩
  have h2 : U^[G.dist a u.val] (M' u j) ≤ U^[G.dist b u.val + 1] (M' u j) :=
    hLU.iterate_mono_steps_right (isProbDist_mem_Icc (hM' u) j) (dist_adj_le_succ hadj u.val)
  rw [Function.iterate_succ_apply'] at h2
  exact le_trans h1 h2

private lemma optimalLUExtension_adj_le_of_notMem_right [Fintype Q]
    {G : SimpleGraph V} (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M')
    (hcond_all : ∀ u v : H, ∀ j : Q, M' u j ≤ U^[G.dist u.val v.val] (M' v j))
    {v w : V} (hadj : G.Adj v w) (hw : w ∉ H) :
    optimalLUExtension G T U H M' w (T w) ≤ U (optimalLUExtension G T U H M' v (T w)) ∧
      optimalLUExtension G T U H M' v (T w) ≤ U (optimalLUExtension G T U H M' w (T w)) := by
  set j : Q := T w
  let S_w : Set ℝ := {y : ℝ | ∃ u : H, U^[G.dist w u.val] (M' u j) = y}
  have ⟨u₀, hu₀⟩ := hHne
  have hSw_ne : S_w.Nonempty := ⟨U^[G.dist w u₀] (M' ⟨u₀, hu₀⟩ j), ⟨u₀, hu₀⟩, rfl⟩
  have hSw_Icc : ∀ y ∈ S_w, y ∈ Set.Icc (0 : ℝ) 1 := by
    rintro y ⟨u, rfl⟩
    exact hLU.iterate_mem_Icc_right (G.dist w u.val) (isProbDist_mem_Icc (hM' u) j)
  have hSw_bdd : BddBelow S_w := ⟨0, fun y hy ↦ (hSw_Icc y hy).1⟩
  have hMw_eq : optimalLUExtension G T U H M' w j = sInf S_w :=
    optimalLUExtension_self_of_notMem G T U M' hw
  by_cases hv : v ∈ H
  · refine ⟨?_, ?_⟩
    · have hmem : U (optimalLUExtension G T U H M' v j) ∈ S_w := by
        refine ⟨⟨v, hv⟩, ?_⟩
        rw [G.dist_comm, dist_eq_one_iff_adj.mpr hadj, Function.iterate_one,
          optimalLUExtension_of_mem G T U M' hv j]
      rw [hMw_eq]
      exact csInf_le hSw_bdd hmem
    · have hMv_mem : optimalLUExtension G T U H M' v j ∈ Set.Icc (0 : ℝ) 1 := by
        rw [optimalLUExtension_of_mem G T U M' hv j]
        exact isProbDist_mem_Icc (hM' ⟨v, hv⟩) j
      rw [hMw_eq]
      refine hLU.le_U_sInf_of_forall hSw_ne hSw_Icc hMv_mem ?_
      rintro y ⟨u, rfl⟩
      rw [optimalLUExtension_of_mem G T U M' hv j]
      have h1 : M' ⟨v, hv⟩ j ≤ U^[G.dist v u.val] (M' u j) := hcond_all ⟨v, hv⟩ u j
      have h2 : U^[G.dist v u.val] (M' u j) ≤ U^[G.dist w u.val + 1] (M' u j) :=
        hLU.iterate_mono_steps_right (isProbDist_mem_Icc (hM' u) j) (dist_adj_le_succ hadj u.val)
      rw [Function.iterate_succ_apply'] at h2
      exact le_trans h1 h2
  · have hTvw : T v = T w := by
      by_contra hne_T
      rcases hH hadj hne_T with hv' | hw'
      · exact hv hv'
      · exact hw hw'
    have hMv_eq : optimalLUExtension G T U H M' v j =
        sInf {y : ℝ | ∃ u : H, U^[G.dist v u.val] (M' u j) = y} := by
      simpa only [j, ← hTvw] using optimalLUExtension_self_of_notMem G T U M' hv
    rw [hMw_eq, hMv_eq]
    exact ⟨sInf_targetSet_le_U_sInf hLU hHne hM' hadj.symm j,
      sInf_targetSet_le_U_sInf hLU hHne hM' hadj j⟩

private lemma upper_of_twoColor_symm [Fintype Q] (hQ : Fintype.card Q = 2)
    {L U : ℝ → ℝ} (hLU : IsSuitablePair L U) {P₁ P₂ : Q → ℝ}
    (h₁ : IsProbDist P₁) (h₂ : IsProbDist P₂) {c : Q}
    (h12 : P₁ c ≤ U (P₂ c)) (h21 : P₂ c ≤ U (P₁ c)) (j₀ : Q) :
    P₁ j₀ ≤ U (P₂ j₀) := by
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) c
  have hsuff := hLU.sufficient_of_upper (isProbDist_mem_Icc h₁ c) (isProbDist_mem_Icc h₂ c) 1
    (by simpa using h12) (by simpa using h21)
  rcases eq_or_eq_of_card_eq_two hQ hne j₀ with rfl | rfl
  · exact h12
  · rw [isProbDist_eq_one_sub_of_ne hQ h₁ hne, isProbDist_eq_one_sub_of_ne hQ h₂ hne]
    simpa using hsuff.2.1

private lemma isLUPrivate_optimalLUExtension [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') {j₀ : Q}
    (hcond : ∀ u v : H, M' u j₀ ≤ U^[G.dist u.val v.val] (M' v j₀)) :
    IsLUPrivate G L U (optimalLUExtension G T U H M') := by
  have hcond_all := forall_color_le_iterate_on_H hQ G hLU hM' hcond
  have hM := isDiscreteMarkovKernel_optimalLUExtension hQ G T hLU hHne hM'
  rw [isLUPrivate_iff_forall_le_iterate hQ hconn hLU hM j₀]
  intro u v
  induction d : G.dist u v generalizing u v with
  | zero =>
      have huv : u = v := hconn.dist_eq_zero_iff.mp d
      subst huv
      simp
  | succ k ih =>
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      rw [d] at hp
      cases p with
      | nil => simp at hp
      | @cons _ w _ hadj q =>
          rw [Walk.length_cons] at hp
          have hq_len : q.length = k := by omega
          have hdist_wv : G.dist w v = k := by
            have h1 : G.dist w v ≤ q.length := dist_le q
            have h2 : G.dist u v ≤ G.dist w v + 1 := dist_adj_le_succ hadj v
            omega
          have hwv : optimalLUExtension G T U H M' v j₀ ≤
              U^[k] (optimalLUExtension G T U H M' w j₀) := ih w v hdist_wv
          have huw : optimalLUExtension G T U H M' w j₀ ≤
              U (optimalLUExtension G T U H M' u j₀) := by
            by_cases hw : w ∈ H
            · by_cases hu : u ∈ H
              · rw [optimalLUExtension_of_mem G T U M' hw j₀,
                  optimalLUExtension_of_mem G T U M' hu j₀]
                simpa [G.dist_comm, dist_eq_one_iff_adj.mpr hadj] using
                  hcond_all ⟨w, hw⟩ ⟨u, hu⟩ j₀
              · have hpair := optimalLUExtension_adj_le_of_notMem_right T hLU hH hHne
                  hM' hcond_all hadj.symm hu
                exact upper_of_twoColor_symm hQ hLU (hM w) (hM u) hpair.2 hpair.1 j₀
            · have hpair := optimalLUExtension_adj_le_of_notMem_right T hLU hH hHne
                hM' hcond_all hadj hw
              exact upper_of_twoColor_symm hQ hLU (hM w) (hM u) hpair.1 hpair.2 j₀
          rw [Function.iterate_succ_apply]
          exact le_trans hwv (hLU.monoOn_iterate_right k
            (isProbDist_mem_Icc (hM w) j₀)
            (hLU.mapsTo_right (isProbDist_mem_Icc (hM u) j₀)) huw)

/-- Under the pairwise $U^d$-consistency condition on a nonempty boundary-hitting set `H`,
`InformationTheory.optimalLUExtension` is an optimal `(L, U)`-private extension of `M'`. -/
theorem isOptimalLUExtension_optimalLUExtension [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q)
    (hcond : ∀ u v : H, M' u j₀ ≤ U^[G.dist u.val v.val] (M' v j₀)) :
    IsOptimalLUExtension G T L U H M' (optimalLUExtension G T U H M') := by
  refine ⟨?_, ?_, restrictKernel_optimalLUExtension G T U H M', ?_⟩
  · exact isDiscreteMarkovKernel_optimalLUExtension hQ G T hLU hHne hM'
  · exact isLUPrivate_optimalLUExtension hQ hconn T hLU hH hHne hM' hcond
  · intro M₂ hM₂ hpriv₂ hres₂ w
    by_cases hw : w ∈ H
    · have h1 := congr_fun (congr_fun hres₂ ⟨w, hw⟩) (T w)
      rw [restrictKernel_apply] at h1
      rw [optimalLUExtension_of_mem G T U M' hw (T w), h1]
    · rw [optimalLUExtension_self_of_notMem G T U M' hw]
      obtain ⟨u₀, hu₀⟩ := hHne
      refine le_csInf ⟨U^[G.dist w u₀] (M' ⟨u₀, hu₀⟩ (T w)), ⟨u₀, hu₀⟩, rfl⟩ ?_
      rintro y ⟨u, rfl⟩
      have hup := (isLUPrivate_iff_forall_le_iterate hQ hconn hLU hM₂ (T w)).mp hpriv₂ u.val w
      have h1 := congr_fun (congr_fun hres₂ u) (T w)
      rw [restrictKernel_apply] at h1
      rwa [h1, G.dist_comm] at hup

/-- Necessary and sufficient condition for a partial binary mechanism `M' : H → Q → ℝ` on a
nonempty boundary-hitting set `H` of a connected graph `G` to admit an `(L, U)`-private
extension, together with existence and uniqueness of the optimal `(L, U)`-private extension
`InformationTheory.optimalLUExtension`. -/
theorem existsUnique_isOptimalLUExtension_iff [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q) :
    (∃! M : V → Q → ℝ, IsOptimalLUExtension G T L U H M' M) ↔
      ∀ u v : H, M' u j₀ ≤ U^[G.dist u.val v.val] (M' v j₀) := by
  constructor
  · rintro ⟨M, ⟨hM, hpriv, rfl, _⟩, _⟩ u v
    have h := (isLUPrivate_iff_forall_le_iterate hQ hconn hLU hM j₀).mp hpriv v.val u.val
    rw [restrictKernel_apply, restrictKernel_apply, G.dist_comm]
    exact h
  · intro hcond
    have hopt := isOptimalLUExtension_optimalLUExtension hQ hconn T hLU hH hHne hM' j₀ hcond
    refine ⟨optimalLUExtension G T U H M', hopt, fun M₂ hopt₂ ↦ ?_⟩
    have hdom₁ : UtilityDominates T (optimalLUExtension G T U H M') M₂ :=
      hopt.2.2.2 hopt₂.1 hopt₂.2.1 hopt₂.2.2.1
    have hdom₂ : UtilityDominates T M₂ (optimalLUExtension G T U H M') :=
      hopt₂.2.2.2 hopt.1 hopt.2.1 hopt.2.2.1
    funext w
    exact eq_of_isProbDist_eq_at hQ (hopt₂.1 w) (hopt.1 w) (le_antisymm (hdom₁ w) (hdom₂ w))

/-- Under the pairwise `dpUpperBound` consistency condition on a nonempty boundary-hitting set `H`,
`InformationTheory.optimalDPExtension` is an optimal `(ε, δ)`-DP extension of `M'`. -/
theorem isOptimalDPExtension_optimalDPExtension [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q)
    (hcond : ∀ u v : H, M' u j₀ ≤ dpUpperBound ε δ (G.dist u.val v.val) (M' v j₀)) :
    IsOptimalDPExtension G T ε δ H M' (optimalDPExtension G T ε δ H M') := by
  have hLU := isSuitablePair_dp hε hδ0 hδ1
  have hcond' : ∀ u v : H, M' u j₀ ≤ (dpUpperFn ε δ)^[G.dist u.val v.val] (M' v j₀) := fun u v ↦ by
    rw [dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1
      (isProbDist_mem_Icc (hM' v) j₀) (G.dist u.val v.val)]
    exact hcond u v
  have hopt := isOptimalLUExtension_optimalLUExtension hQ hconn T hLU hH hHne hM' j₀ hcond'
  refine ⟨hopt.1, (isLUPrivate_dp_iff_isApproxDP hQ G _ hopt.1 hε hδ0).mp hopt.2.1, hopt.2.2.1,
    fun M₂ hM₂ hDP₂ hres₂ ↦ hopt.2.2.2 hM₂
      ((isLUPrivate_dp_iff_isApproxDP hQ G M₂ hM₂ hε hδ0).mpr hDP₂) hres₂⟩

/-- Necessary and sufficient condition for a partial binary mechanism `M' : H → Q → ℝ` on a
nonempty boundary-hitting set `H` of a connected graph `G` to admit an `(ε, δ)`-differentially
private extension, together with existence and uniqueness of the optimal `(ε, δ)`-DP extension
`InformationTheory.optimalDPExtension`. -/
theorem existsUnique_isOptimalDPExtension_iff [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q) :
    (∃! M : V → Q → ℝ, IsOptimalDPExtension G T ε δ H M' M) ↔
      ∀ u v : H, M' u j₀ ≤ dpUpperBound ε δ (G.dist u.val v.val) (M' v j₀) := by
  have hLU := isSuitablePair_dp hε hδ0 hδ1
  have heq_opt : ∀ M : V → Q → ℝ,
      IsOptimalDPExtension G T ε δ H M' M ↔
        IsOptimalLUExtension G T (dpLowerFn ε δ) (dpUpperFn ε δ) H M' M := by
    intro M
    simp only [isOptimalDPExtension_iff, isOptimalLUExtension_iff]
    refine ⟨fun ⟨hM, hDP, hres, hdom⟩ ↦ ⟨hM, ?_, hres, fun M₂ hM₂ hLU₂ hres₂ ↦ hdom hM₂ ?_ hres₂⟩,
      fun ⟨hM, hpriv, hres, hdom⟩ ↦ ⟨hM, ?_, hres, fun M₂ hM₂ hDP₂ hres₂ ↦ hdom hM₂ ?_ hres₂⟩⟩
    · exact (isLUPrivate_dp_iff_isApproxDP hQ G M hM hε hδ0).mpr hDP
    · exact (isLUPrivate_dp_iff_isApproxDP hQ G M₂ hM₂ hε hδ0).mp hLU₂
    · exact (isLUPrivate_dp_iff_isApproxDP hQ G M hM hε hδ0).mp hpriv
    · exact (isLUPrivate_dp_iff_isApproxDP hQ G M₂ hM₂ hε hδ0).mpr hDP₂
  simp_rw [heq_opt]
  rw [existsUnique_isOptimalLUExtension_iff hQ hconn T hLU hH hHne hM' j₀]
  refine forall₂_congr fun u v ↦ ?_
  rw [dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1
    (isProbDist_mem_Icc (hM' v) j₀) (G.dist u.val v.val)]

end OptimalExtensions

/-! ### Concrete Finite-Graph Witnesses -/

section GraphPrivacyWitnesses

/-- Positive witness on `P₃`: for the two-coloring `T₃(0) = T₃(1) = true`, `T₃(2) = false` and
the boundary-hitting set `H = {1}`, the partial mechanism assigning probability `1 / 2` to `true`
at vertex `1` admits a unique optimal `(ln 2, 0)`-DP extension with `M 0 true = 3 / 4` and
`M 2 false = 3 / 4`. -/
theorem exists_isOptimalDPExtension_pathGraph_three :
    let T₃ : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
    let H : Set (Fin 3) := {1}
    let M' : H → Bool → ℝ := fun _ b ↦ if b then 1 / 2 else 1 / 2
    ∃! M : Fin 3 → Bool → ℝ, IsOptimalDPExtension (pathGraph 3) T₃ (Real.log 2) 0 H M' M ∧
      M 0 true = 3 / 4 ∧ M 2 false = 3 / 4 := by
  intro T₃ H M'
  have hQ : Fintype.card Bool = 2 := Fintype.card_bool
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hε : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hH : (pathGraph 3).IsBoundaryHittingSet T₃ H :=
    isBoundaryHittingSet_pathGraph_three_singleton
  have hHne : H.Nonempty := ⟨1, rfl⟩
  have hM' : IsDiscreteMarkovKernel M' := fun _ ↦ by
    rw [isProbDist_iff]
    refine ⟨fun b ↦ by cases b <;> simp [M'], ?_⟩
    simp [M']
  have hcond : ∀ u v : H, M' u true ≤ dpUpperBound (Real.log 2) 0 ((pathGraph 3).dist u.val v.val)
      (M' v true) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    have hval : M' ⟨1, rfl⟩ true = 1 / 2 := by simp [M']
    rw [hval, (pathGraph 3).dist_self, dpUpperBound_zero _ _ (by norm_num)]
  obtain ⟨M, hopt, huniq⟩ := (existsUnique_isOptimalDPExtension_iff hQ hconn T₃ hε le_rfl
    zero_lt_one hH hHne hM' true).mpr hcond
  have hM_eq : M = optimalDPExtension (pathGraph 3) T₃ (Real.log 2) 0 H M' :=
    (huniq _ (isOptimalDPExtension_optimalDPExtension hQ hconn T₃ hε le_rfl zero_lt_one
      hH hHne hM' true hcond)).symm
  have heval : ∀ (w : Fin 3), w ∉ H → (pathGraph 3).Adj w 1 → M w (T₃ w) = 3 / 4 := by
    intro w hw hadj
    rw [hM_eq, optimalDPExtension_def, optimalLUExtension_self_of_notMem _ _ _ M' hw]
    have hS : {y : ℝ | ∃ u : H,
        (dpUpperFn (Real.log 2) 0)^[(pathGraph 3).dist w u.val] (M' u (T₃ w)) = y} =
        {dpUpperFn (Real.log 2) 0 (1 / 2)} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.exists]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Set.mem_singleton_iff] at hu
        subst hu
        have hval : M' ⟨1, rfl⟩ (T₃ w) = 1 / 2 := by simp [M']
        rw [dist_eq_one_iff_adj.mpr hadj, Function.iterate_one, hval]
      · rintro rfl
        refine ⟨1, rfl, ?_⟩
        have hval : M' ⟨1, rfl⟩ (T₃ w) = 1 / 2 := by simp [M']
        rw [dist_eq_one_iff_adj.mpr hadj, Function.iterate_one, hval]
    rw [hS, csInf_singleton, dpUpperFn_apply, Real.exp_log (by norm_num)]
    norm_num
  have hM0 : M 0 true = 3 / 4 := by
    simpa [T₃] using heval 0 (by simp [H]) (by simp [pathGraph_adj])
  have hM2 : M 2 false = 3 / 4 := by
    simpa [T₃] using heval 2 (by simp [H]) (by simp [pathGraph_adj])
  exact ⟨M, ⟨hopt, hM0, hM2⟩, fun N ⟨hN, _⟩ ↦ huniq N hN⟩

private lemma natAbs_val_sub_le_walk_length {n : ℕ} :
    ∀ {u v : Fin n} (p : (pathGraph n).Walk u v),
      Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ p.length
  | u, _, .nil => by simp
  | u, v, @Walk.cons _ _ _ w _ hadj q => by
      rw [pathGraph_adj] at hadj
      rw [Walk.length_cons]
      have ih := natAbs_val_sub_le_walk_length q
      omega

/-- Negative witness on `P₄`: for `H = {0, 3}` and `M' 0 true = 1 / 2`, `M' 3 true = 1 / 32`,
the extensibility condition fails at distance `3` under `(ln 2, 0)`-differential privacy, so no
`(ln 2, 0)`-DP extension of `M'` exists. -/
theorem not_exists_isApproxDP_extension_pathGraph_four :
    let H : Set (Fin 4) := {0, 3}
    let M' : H → Bool → ℝ := fun u b ↦
      if u.val = 0 then (if b then 1 / 2 else 1 / 2) else (if b then 1 / 32 else 31 / 32)
    ¬ ∃ M : Fin 4 → Bool → ℝ, IsDiscreteMarkovKernel M ∧
      IsApproxDP (pathGraph 4).Adj M (Real.log 2) 0 ∧ restrictKernel M H = M' := by
  intro H M' ⟨M, hM, hDP, hres⟩
  have hQ : Fintype.card Bool = 2 := Fintype.card_bool
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hε : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpriv := (isLUPrivate_dp_iff_isApproxDP hQ (pathGraph 4) M hM hε le_rfl).mpr hDP
  have hup := (isLUPrivate_iff_forall_le_iterate hQ hconn
    (isSuitablePair_dp hε le_rfl zero_lt_one) hM true).mp hpriv 3 0
  have h0_mem : (0 : Fin 4) ∈ H := by simp [H]
  have h3_mem : (3 : Fin 4) ∈ H := by simp [H]
  have hM0 : M 0 true = 1 / 2 := by
    have h1 := congr_fun (congr_fun hres ⟨0, h0_mem⟩) true
    simpa [M'] using h1
  have hM3 : M 3 true = 1 / 32 := by
    have h1 := congr_fun (congr_fun hres ⟨3, h3_mem⟩) true
    simpa [M'] using h1
  have hdist : (pathGraph 4).dist 3 0 = 3 := by
    have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
    have hle : (pathGraph 4).dist 3 0 ≤ 3 := by
      simpa using dist_le (Walk.cons h23.symm (Walk.cons h12.symm (Walk.cons h01.symm Walk.nil)))
    have hge : 3 ≤ (pathGraph 4).dist 3 0 := by
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 3 0
      have hnat := natAbs_val_sub_le_walk_length p
      rw [hp] at hnat
      simpa using hnat
    omega
  rw [hM0, hM3, hdist] at hup
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hU1 : dpUpperFn (Real.log 2) 0 (1 / 32) = 1 / 16 := by
    rw [dpUpperFn_apply, hexp]
    norm_num
  have hU2 : dpUpperFn (Real.log 2) 0 (1 / 16) = 1 / 8 := by
    rw [dpUpperFn_apply, hexp]
    norm_num
  have hU3 : dpUpperFn (Real.log 2) 0 (1 / 8) = 1 / 4 := by
    rw [dpUpperFn_apply, hexp]
    norm_num
  have hiter3 : (dpUpperFn (Real.log 2) 0)^[3] (1 / 32) = 1 / 4 := by
    change dpUpperFn (Real.log 2) 0
      (dpUpperFn (Real.log 2) 0 (dpUpperFn (Real.log 2) 0 (1 / 32))) = 1 / 4
    rw [hU1, hU2, hU3]
  linarith

end GraphPrivacyWitnesses

end InformationTheory
