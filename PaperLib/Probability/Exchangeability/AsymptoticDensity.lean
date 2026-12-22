module

public import Mathlib.Data.Nat.Count
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Natural Density, Sub-Probability Weight Spaces, and Decreasing Rearrangements

This module develops `natInitialCount` and `natInitialDensity` for subsets of `ℕ`, the asymptotic
natural density relation `HasAsymptoticDensity` and totalized density `setAsymptoticDensity`, the
sub-probability weight sequence predicates `IsSubProbWeightSeq`, `IsProbWeightSeq`,
`IsPosSubProbWeightSeq`, and `IsDecreasingWeightSeq` with `deficitWeight`, and the positive-support
rank bijection, series conservation, idempotence, and permutation characterization for
`TauCeti.decreasingRearrangement`.

## Main declarations

* `ProbabilityTheory.natInitialCount`, `ProbabilityTheory.natInitialDensity`,
  `ProbabilityTheory.HasAsymptoticDensity`, `ProbabilityTheory.setAsymptoticDensity`,
  `ProbabilityTheory.hasAsymptoticDensity_mod`,
  `ProbabilityTheory.exists_not_exists_hasAsymptoticDensity`: initial counts, empirical and
  asymptotic natural densities, arithmetic-progression density, and lacunary dyadic non-existence.
* `ProbabilityTheory.IsSubProbWeightSeq`, `ProbabilityTheory.deficitWeight`,
  `ProbabilityTheory.IsProbWeightSeq`, `ProbabilityTheory.IsPosSubProbWeightSeq`,
  `ProbabilityTheory.IsDecreasingWeightSeq`: sub-probability weight spaces and deficit weight.
* `ProbabilityTheory.strictPredSet`, `ProbabilityTheory.posRank`,
  `ProbabilityTheory.posSupportEquiv`,
  `ProbabilityTheory.IsSubProbWeightSeq.isDecreasingWeightSeq_decreasingRearrangement`,
  `ProbabilityTheory.IsDecreasingWeightSeq.decreasingRearrangement_eq_self`,
  `ProbabilityTheory.decreasingRearrangement_eq_iff`: rank bijection, conservation laws,
  idempotence, and positive-support permutation characterization for
  `TauCeti.decreasingRearrangement`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Initial counts, empirical density, and asymptotic natural density -/

/-- Initial count $N_B(n) = \sum_{k=0}^{n-1} \mathbf{1}_B(k)$ of $B \subseteq \mathbb{N}$. -/
noncomputable def natInitialCount (B : Set ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, B.indicator 1 k

/-- Unfolding formula for `ProbabilityTheory.natInitialCount`. -/
lemma natInitialCount_def (B : Set ℕ) (n : ℕ) :
    natInitialCount B n = ∑ k ∈ Finset.range n, B.indicator 1 k := rfl

/-- The initial count of any subset $B \subseteq \mathbb{N}$ on the empty range ($n = 0$) is
$0$. -/
@[simp, grind =]
lemma natInitialCount_zero (B : Set ℕ) : natInitialCount B 0 = 0 := by simp [natInitialCount]

/-- The initial count of the empty set $\emptyset \subseteq \mathbb{N}$ is $0$ for every
$n \in \mathbb{N}$. -/
@[simp, grind =]
lemma natInitialCount_empty (n : ℕ) : natInitialCount ∅ n = 0 := by simp [natInitialCount]

/-- The initial count of `Set.univ` up to $n \in \mathbb{N}$ equals $n$. -/
@[simp, grind =]
lemma natInitialCount_univ (n : ℕ) : natInitialCount Set.univ n = n := by simp [natInitialCount]

/-- Filter-cardinality representation of `ProbabilityTheory.natInitialCount`. -/
lemma natInitialCount_eq_card_filter (B : Set ℕ) [DecidablePred (· ∈ B)] (n : ℕ) :
    natInitialCount B n = ((Finset.range n).filter (· ∈ B)).card := by
  rw [natInitialCount, Finset.card_filter]; simp [Set.indicator_apply]

/-- `ProbabilityTheory.natInitialCount` coincides with `Nat.count`. -/
theorem natInitialCount_eq_count (B : Set ℕ) [DecidablePred (· ∈ B)] (n : ℕ) :
    natInitialCount B n = Nat.count (· ∈ B) n := by
  rw [natInitialCount_eq_card_filter, Nat.count_eq_card_filter_range]

/-- The initial count of $B \subseteq \mathbb{N}$ up to $n$ satisfies $N_B(n) \le n$. -/
lemma natInitialCount_le (B : Set ℕ) (n : ℕ) : natInitialCount B n ≤ n := by
  classical exact natInitialCount_eq_card_filter B n ▸
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- Monotonicity of `ProbabilityTheory.natInitialCount` with respect to set inclusion. -/
lemma natInitialCount_mono_set {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) (n : ℕ) :
    natInitialCount B₁ n ≤ natInitialCount B₂ n :=
  Finset.sum_le_sum fun k _ ↦ by by_cases hk : k ∈ B₁ <;> simp [hk, show k ∈ B₁ → k ∈ B₂ from @h k]

/-- Complement partition identity for initial counts: $N_B(n) + N_{B^c}(n) = n$. -/
lemma natInitialCount_add_compl (B : Set ℕ) (n : ℕ) :
    natInitialCount B n + natInitialCount Bᶜ n = n := by
  simp only [natInitialCount, ← Finset.sum_add_distrib]
  have h1 : ∀ k ∈ Finset.range n, B.indicator (1 : ℕ → ℕ) k + Bᶜ.indicator 1 k = 1 :=
    fun k _ ↦ by by_cases hk : k ∈ B <;> simp [hk]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Additivity of `ProbabilityTheory.natInitialCount` for disjoint subsets of $\mathbb{N}$. -/
lemma natInitialCount_union_disjoint {B₁ B₂ : Set ℕ} (h : Disjoint B₁ B₂) (n : ℕ) :
    natInitialCount (B₁ ∪ B₂) n = natInitialCount B₁ n + natInitialCount B₂ n := by
  simp only [natInitialCount, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ congrFun (Set.indicator_union_of_disjoint h 1) k

/-- Finite pairwise-disjoint additivity of `ProbabilityTheory.natInitialCount`. -/
lemma natInitialCount_biUnion_disjoint {ι : Type*} (s : Finset ι) {B : ι → Set ℕ}
    (h : (s : Set ι).PairwiseDisjoint B) (n : ℕ) :
    natInitialCount (⋃ i ∈ s, B i) n = ∑ i ∈ s, natInitialCount (B i) n := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hcons : (⋃ i ∈ Finset.cons a s has, B i) = B a ∪ ⋃ i ∈ s, B i := by ext; simp
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ h (Finset.mem_cons_self a s)
        (Finset.mem_cons_of_mem hi) (ne_of_mem_of_not_mem hi has).symm
    rw [hcons, Finset.sum_cons, natInitialCount_union_disjoint hdisj,
      ih (h.subset (Finset.subset_cons _))]

/-- Initial empirical density $D_B(n) = N_B(n) / n$ of $B \subseteq \mathbb{N}$ ($0$ at $n = 0$). -/
noncomputable def natInitialDensity (B : Set ℕ) (n : ℕ) : ℝ := (natInitialCount B n : ℝ) / (n : ℝ)

/-- Unfolding formula for `ProbabilityTheory.natInitialDensity`. -/
lemma natInitialDensity_def (B : Set ℕ) (n : ℕ) :
    natInitialDensity B n = (natInitialCount B n : ℝ) / (n : ℝ) := rfl

/-- The initial empirical density of any subset $B \subseteq \mathbb{N}$ at $n = 0$ is $0$. -/
@[simp, grind =]
lemma natInitialDensity_zero (B : Set ℕ) : natInitialDensity B 0 = 0 := by simp [natInitialDensity]

/-- The initial empirical density of the empty set $\emptyset \subseteq \mathbb{N}$ is $0$ for
every $n \in \mathbb{N}$. -/
@[simp, grind =]
lemma natInitialDensity_empty (n : ℕ) : natInitialDensity ∅ n = 0 := by simp [natInitialDensity]

/-- For every subset $B \subseteq \mathbb{N}$ and $n \in \mathbb{N}$, $0 \le D_B(n)$. -/
lemma natInitialDensity_nonneg (B : Set ℕ) (n : ℕ) : 0 ≤ natInitialDensity B n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For every subset $B \subseteq \mathbb{N}$ and $n \in \mathbb{N}$, $D_B(n) \le 1$. -/
lemma natInitialDensity_le_one (B : Set ℕ) (n : ℕ) : natInitialDensity B n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
    (Nat.cast_le.mpr (natInitialCount_le B n))

/-- For $n \ne 0$, the empirical density of $\mathbb{N}$ in $\{0, \dots, n - 1\}$ equals $1$. -/
theorem natInitialDensity_univ {n : ℕ} (hn : n ≠ 0) : natInitialDensity Set.univ n = 1 := by
  simp [natInitialDensity, Nat.cast_ne_zero.mpr hn]

/-- Complement identity $D_{B^c}(n) = 1 - D_B(n)$ for $n \ne 0$. -/
theorem natInitialDensity_compl {B : Set ℕ} {n : ℕ} (hn : n ≠ 0) :
    natInitialDensity Bᶜ n = 1 - natInitialDensity B n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := congrArg (Nat.cast (R := ℝ)) (natInitialCount_add_compl B n)
  push_cast at h
  rw [natInitialDensity, natInitialDensity, eq_sub_iff_add_eq, ← add_div, add_comm, h,
    div_self hn']

/-- Additivity of `ProbabilityTheory.natInitialDensity` for disjoint subsets of `ℕ`. -/
theorem natInitialDensity_union_disjoint {B₁ B₂ : Set ℕ} (h : Disjoint B₁ B₂) (n : ℕ) :
    natInitialDensity (B₁ ∪ B₂) n = natInitialDensity B₁ n + natInitialDensity B₂ n := by
  simp only [natInitialDensity, natInitialCount_union_disjoint h, Nat.cast_add, add_div]

/-- Finite pairwise-disjoint additivity of `ProbabilityTheory.natInitialDensity`. -/
theorem natInitialDensity_biUnion_disjoint {ι : Type*} (s : Finset ι) {B : ι → Set ℕ}
    (h : (s : Set ι).PairwiseDisjoint B) (n : ℕ) :
    natInitialDensity (⋃ i ∈ s, B i) n = ∑ i ∈ s, natInitialDensity (B i) n := by
  simp only [natInitialDensity, natInitialCount_biUnion_disjoint s h, Nat.cast_sum, div_eq_mul_inv,
    Finset.sum_mul]

/-- Monotonicity of `ProbabilityTheory.natInitialDensity` with respect to set inclusion. -/
theorem natInitialDensity_mono_set {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) (n : ℕ) :
    natInitialDensity B₁ n ≤ natInitialDensity B₂ n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (natInitialCount_mono_set h n)) (Nat.cast_nonneg _)

/-- Asymptotic natural density of $B \subseteq \mathbb{N}$:
$\lim_{n \to \infty} \lvert B \cap \{0, \dots, n - 1\} \rvert / n = d$ in $\mathbb{R}$. -/
def HasAsymptoticDensity (B : Set ℕ) (d : ℝ) : Prop := Tendsto (natInitialDensity B) atTop (𝓝 d)

/-- Unfolding characterization of `ProbabilityTheory.HasAsymptoticDensity`. -/
@[simp, grind =]
lemma hasAsymptoticDensity_iff {B : Set ℕ} {d : ℝ} :
    HasAsymptoticDensity B d ↔ Tendsto (natInitialDensity B) atTop (𝓝 d) := Iff.rfl

/-- Uniqueness of the asymptotic natural density of a subset $B \subseteq \mathbb{N}$. -/
theorem HasAsymptoticDensity.unique {B : Set ℕ} {d₁ d₂ : ℝ} (h₁ : HasAsymptoticDensity B d₁)
    (h₂ : HasAsymptoticDensity B d₂) : d₁ = d₂ := tendsto_nhds_unique h₁ h₂

/-- Any asymptotic natural density $d$ of $B \subseteq \mathbb{N}$ satisfies $0 \le d$. -/
theorem HasAsymptoticDensity.nonneg {B : Set ℕ} {d : ℝ} (h : HasAsymptoticDensity B d) : 0 ≤ d :=
  ge_of_tendsto' h (natInitialDensity_nonneg B)

/-- Any asymptotic natural density $d$ of $B \subseteq \mathbb{N}$ satisfies $d \le 1$. -/
theorem HasAsymptoticDensity.le_one {B : Set ℕ} {d : ℝ} (h : HasAsymptoticDensity B d) : d ≤ 1 :=
  le_of_tendsto' h (natInitialDensity_le_one B)

/-- The empty set $\emptyset \subseteq \mathbb{N}$ has asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_empty : HasAsymptoticDensity ∅ 0 := by
  rw [HasAsymptoticDensity, funext natInitialDensity_empty]; exact tendsto_const_nhds

/-- The full set $\mathbb{N}$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_univ : HasAsymptoticDensity Set.univ 1 := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ne_atTop 0] with n hn using (natInitialDensity_univ hn).symm

/-- Every finite subset $B \subseteq \mathbb{N}$ has asymptotic natural density $0$. -/
theorem _root_.Set.Finite.hasAsymptoticDensity_zero {B : Set ℕ} (hB : B.Finite) :
    HasAsymptoticDensity B 0 := by
  classical
  refine squeeze_zero (natInitialDensity_nonneg B) (fun n ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (hB.toFinset.card : ℝ))
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  rw [natInitialCount_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦ hB.mem_toFinset.mpr (Finset.mem_filter.mp hk).2

/-- Every singleton $\{k\} \subseteq \mathbb{N}$ has asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_singleton (k : ℕ) : HasAsymptoticDensity {k} 0 :=
  (Set.finite_singleton k).hasAsymptoticDensity_zero

private lemma finset_range_add_eq_union_Ico (a b : ℕ) :
    Finset.range (a + b) = Finset.range a ∪ Finset.Ico a (a + b) := by
  ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega

private lemma disjoint_finset_range_Ico (a b : ℕ) :
    Disjoint (Finset.range a) (Finset.Ico a (a + b)) := by
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  simp only [Finset.mem_range, Finset.mem_Ico] at hk₁ hk₂; omega

/-- For every nonzero modulus $m \in \mathbb{N}$ and residue $r \in \mathbb{N}$, the arithmetic
progression $\{k \in \mathbb{N} \mid k \bmod m = r \bmod m\}$ has asymptotic natural density
$1 / m$. -/
theorem hasAsymptoticDensity_mod {m : ℕ} (hm : m ≠ 0) (r : ℕ) :
    HasAsymptoticDensity {k : ℕ | k % m = r % m} (1 / (m : ℝ)) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hcount_mul : ∀ q : ℕ, natInitialCount {k : ℕ | k % m = r % m} (q * m) = q := fun q ↦ by
    induction q with
    | zero => simp [natInitialCount]
    | succ q ih =>
      rw [Nat.succ_mul, natInitialCount, finset_range_add_eq_union_Ico,
        Finset.sum_union (disjoint_finset_range_Ico (q * m) m), ← natInitialCount_def, ih]
      have hblock : ∑ k ∈ Finset.Ico (q * m) (q * m + m),
          {k : ℕ | k % m = r % m}.indicator (1 : ℕ → ℕ) k = 1 := by
        have hit : q * m + r % m ∈ Finset.Ico (q * m) (q * m + m) :=
          Finset.mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (Nat.mod_lt r hm_pos) _⟩
        rw [Finset.sum_eq_single (q * m + r % m)]
        · have hmem : q * m + r % m ∈ {k : ℕ | k % m = r % m} := by simp [Nat.add_mod]
          simp [hmem]
        · intro k hk hkne
          have hnot : k ∉ {k : ℕ | k % m = r % m} := by
            rw [Set.mem_ofPred_eq]; rw [Finset.mem_Ico] at hk; intro hmod
            have hkmod : k % m = k - q * m := by
              calc k % m = (k - q * m + q * m) % m := by congr 1; omega
                _ = (k - q * m) % m := Nat.add_mul_mod_self_right _ _ _
                _ = k - q * m := Nat.mod_eq_of_lt (by omega)
            omega
          simp [hnot]
        · exact fun hnot ↦ (hnot hit).elim
      omega
  have hlo_count : ∀ n : ℕ, n / m ≤ natInitialCount {k : ℕ | k % m = r % m} n := fun n ↦ by
    rw [← hcount_mul (n / m)]; refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.div_mul_le_self n m))
  have hhi_count : ∀ n : ℕ, natInitialCount {k : ℕ | k % m = r % m} n ≤ n / m + 1 := fun n ↦ by
    rw [← hcount_mul (n / m + 1)]; refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
    have hdm := Nat.div_add_mod n m; have hrem := Nat.mod_lt n hm_pos
    exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hk) (by nlinarith))
  have hlo : Tendsto (fun n : ℕ ↦ 1 / (m : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hhi : Tendsto (fun n : ℕ ↦ 1 / (m : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hsub : 1 / (m : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - m) / ((m : ℝ) * n) := by field_simp
    rw [natInitialDensity, hsub, div_le_div_iff₀ (by positivity) hn']
    have h1 : (n : ℝ) - m ≤ ((n / m : ℕ) : ℝ) * m := by
      have hdm := Nat.div_add_mod n m; have hrem := Nat.mod_lt n hm_pos
      have hcast : (n : ℝ) ≤ ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast (by nlinarith)
      linarith
    have h3 : (n : ℝ) - m ≤ (natInitialCount {k : ℕ | k % m = r % m} n : ℝ) * m :=
      h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlo_count n)) hm'.le)
    exact (mul_le_mul_of_nonneg_right h3 hn'.le).trans_eq (by ring)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hadd : 1 / (m : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + m) / ((m : ℝ) * n) := by field_simp
    rw [natInitialDensity, hadd, div_le_div_iff₀ hn' (by positivity)]
    have h1 : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have h2 : (natInitialCount {k : ℕ | k % m = r % m} n : ℝ) ≤ ((n / m : ℕ) : ℝ) + 1 := by
      exact_mod_cast hhi_count n
    have h3 : (natInitialCount {k : ℕ | k % m = r % m} n : ℝ) * m ≤ (n : ℝ) + m :=
      (mul_le_mul_of_nonneg_right h2 hm'.le).trans
        ((by ring : (((n / m : ℕ) : ℝ) + 1) * m = ((n / m : ℕ) : ℝ) * m + m).le.trans
          (add_le_add_left h1 m))
    exact (by ring : (natInitialCount {k : ℕ | k % m = r % m} n : ℝ) * (m * n) =
      ((natInitialCount {k : ℕ | k % m = r % m} n : ℝ) * m) * n).le.trans
        (mul_le_mul_of_nonneg_right h3 hn'.le)

/-- The set of even natural numbers has asymptotic natural density $1 / 2$. -/
theorem hasAsymptoticDensity_even : HasAsymptoticDensity {n : ℕ | Even n} (1 / 2) := by
  have hset : {n : ℕ | Even n} = {k : ℕ | k % 2 = 0 % 2} := by ext; simp [Nat.even_iff]
  rw [hset]; simpa using hasAsymptoticDensity_mod (by decide : 2 ≠ 0) 0

/-- If $B$ has asymptotic natural density $d$, then $B^c$ has asymptotic natural density $1 - d$. -/
theorem HasAsymptoticDensity.compl {B : Set ℕ} {d : ℝ} (h : HasAsymptoticDensity B d) :
    HasAsymptoticDensity Bᶜ (1 - d) := by
  refine Tendsto.congr' ?_ (tendsto_const_nhds.sub h)
  filter_upwards [eventually_ne_atTop 0] with n hn using (natInitialDensity_compl hn).symm

/-- Disjoint union rule for asymptotic natural density: if $B_1, B_2$ are disjoint with asymptotic
densities $d_1, d_2$, then $B_1 \cup B_2$ has asymptotic density $d_1 + d_2$. -/
theorem HasAsymptoticDensity.union_disjoint {B₁ B₂ : Set ℕ} {d₁ d₂ : ℝ}
    (hd : Disjoint B₁ B₂) (h₁ : HasAsymptoticDensity B₁ d₁) (h₂ : HasAsymptoticDensity B₂ d₂) :
    HasAsymptoticDensity (B₁ ∪ B₂) (d₁ + d₂) := by
  rw [HasAsymptoticDensity, funext (natInitialDensity_union_disjoint hd)]; exact h₁.add h₂

/-- Finite pairwise-disjoint union rule for asymptotic natural density. -/
theorem hasAsymptoticDensity_biUnion_disjoint {ι : Type*} (s : Finset ι) {B : ι → Set ℕ}
    {d : ι → ℝ} (hd : (s : Set ι).PairwiseDisjoint B)
    (h : ∀ i ∈ s, HasAsymptoticDensity (B i) (d i)) :
    HasAsymptoticDensity (⋃ i ∈ s, B i) (∑ i ∈ s, d i) := by
  rw [HasAsymptoticDensity, funext (natInitialDensity_biUnion_disjoint s hd)]
  exact tendsto_finsetSum s h

/-- Monotonicity of asymptotic natural density: if $B_1 \subseteq B_2$ have asymptotic densities
$d_1, d_2$, then $d_1 \le d_2$. -/
theorem HasAsymptoticDensity.le_of_subset {B₁ B₂ : Set ℕ} {d₁ d₂ : ℝ} (hsub : B₁ ⊆ B₂)
    (h₁ : HasAsymptoticDensity B₁ d₁) (h₂ : HasAsymptoticDensity B₂ d₂) : d₁ ≤ d₂ :=
  le_of_tendsto_of_tendsto' h₁ h₂ (natInitialDensity_mono_set hsub)

/-- A subset $B \subseteq \mathbb{N}$ of positive asymptotic natural density $d > 0$ is infinite. -/
theorem HasAsymptoticDensity.infinite_of_pos {B : Set ℕ} {d : ℝ} (h : HasAsymptoticDensity B d)
    (hd : 0 < d) : B.Infinite := fun hfin ↦ (h.unique hfin.hasAsymptoticDensity_zero ▸ hd).false

/-- If $B \subseteq \mathbb{N}$ has positive asymptotic natural density $d > 0$, then its initial
count $N_B(n)$ tends to $+\infty$ as $n \to \infty$. -/
theorem HasAsymptoticDensity.tendsto_natInitialCount_atTop_of_pos {B : Set ℕ} {d : ℝ}
    (h : HasAsymptoticDensity B d) (hd : 0 < d) :
    Tendsto (natInitialCount B) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]; intro m
  obtain ⟨s, hsB, hscard⟩ := (h.infinite_of_pos hd).exists_subset_card_eq m
  refine ⟨s.sup id + 1, fun n hn ↦ ?_⟩
  rw [← hscard, natInitialCount_eq_card_filter]
  refine Finset.card_le_card fun k hk ↦ ?_
  have hkle : k ≤ s.sup id := Finset.le_sup (f := id) hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsB hk⟩

/-- The totalized asymptotic density $\delta(B) \in [0, 1]$ of $B \subseteq \mathbb{N}$, returning
the unique asymptotic natural density when it exists and $0$ otherwise. -/
noncomputable def setAsymptoticDensity (B : Set ℕ) : ℝ := by
  classical exact if h : ∃ d : ℝ, HasAsymptoticDensity B d then h.choose else 0

/-- Unfolding formula for `ProbabilityTheory.setAsymptoticDensity`. -/
lemma setAsymptoticDensity_def (B : Set ℕ) :
    setAsymptoticDensity B =
      by classical exact if h : ∃ d : ℝ, HasAsymptoticDensity B d then h.choose else 0 := rfl

/-- If $B \subseteq \mathbb{N}$ has asymptotic density $d$, then `setAsymptoticDensity B = d`. -/
theorem HasAsymptoticDensity.setAsymptoticDensity_eq {B : Set ℕ} {d : ℝ}
    (h : HasAsymptoticDensity B d) : setAsymptoticDensity B = d := by
  classical
  have hex : ∃ d' : ℝ, HasAsymptoticDensity B d' := ⟨d, h⟩
  rw [setAsymptoticDensity, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

/-- If $B \subseteq \mathbb{N}$ admits no asymptotic density, then `setAsymptoticDensity B = 0`. -/
theorem setAsymptoticDensity_of_not_exists {B : Set ℕ}
    (h : ¬ ∃ d : ℝ, HasAsymptoticDensity B d) : setAsymptoticDensity B = 0 := by
  classical rw [setAsymptoticDensity, dite_eq_right_of_eq_false (eq_false h)]

/-- For every subset $B \subseteq \mathbb{N}$, $0 \le \delta(B)$. -/
theorem setAsymptoticDensity_nonneg (B : Set ℕ) : 0 ≤ setAsymptoticDensity B := by
  by_cases h : ∃ d : ℝ, HasAsymptoticDensity B d
  · rcases h with ⟨d, hd⟩; exact hd.setAsymptoticDensity_eq ▸ hd.nonneg
  · rw [setAsymptoticDensity_of_not_exists h]

/-- For every subset $B \subseteq \mathbb{N}$, $\delta(B) \le 1$. -/
theorem setAsymptoticDensity_le_one (B : Set ℕ) : setAsymptoticDensity B ≤ 1 := by
  by_cases h : ∃ d : ℝ, HasAsymptoticDensity B d
  · rcases h with ⟨d, hd⟩; exact hd.setAsymptoticDensity_eq ▸ hd.le_one
  · rw [setAsymptoticDensity_of_not_exists h]; exact zero_le_one

/-- The totalized asymptotic density of $\emptyset \subseteq \mathbb{N}$ is $0$. -/
@[simp, grind =]
lemma setAsymptoticDensity_empty : setAsymptoticDensity ∅ = 0 :=
  hasAsymptoticDensity_empty.setAsymptoticDensity_eq

/-- The totalized asymptotic density of `Set.univ` is $1$. -/
@[simp, grind =]
lemma setAsymptoticDensity_univ : setAsymptoticDensity Set.univ = 1 :=
  hasAsymptoticDensity_univ.setAsymptoticDensity_eq

/-- The totalized asymptotic density of any singleton $\{k\} \subseteq \mathbb{N}$ is $0$. -/
@[simp, grind =]
lemma setAsymptoticDensity_singleton (k : ℕ) : setAsymptoticDensity {k} = 0 :=
  (hasAsymptoticDensity_singleton k).setAsymptoticDensity_eq

/-- Non-vacuity witness for `ProbabilityTheory.HasAsymptoticDensity`: the even integers have
asymptotic natural density $1 / 2$. -/
lemma exists_hasAsymptoticDensity : ∃ B : Set ℕ, HasAsymptoticDensity B (1 / 2) :=
  ⟨{n : ℕ | Even n}, hasAsymptoticDensity_even⟩

/-- Non-tautology witness for `ProbabilityTheory.HasAsymptoticDensity`: the singleton $\{0\}$ does
not have asymptotic natural density $1 / 2$. -/
lemma exists_not_hasAsymptoticDensity : ∃ B : Set ℕ, ¬ HasAsymptoticDensity B (1 / 2) :=
  ⟨{0}, fun h ↦ by have h0 := h.unique (hasAsymptoticDensity_singleton 0); norm_num at h0⟩

private def dyadicOddSet : Set ℕ :=
  {k : ℕ | ∃ m : ℕ, 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 1)}

private lemma natInitialCount_dyadicOddSet_odd (m : ℕ) :
    natInitialCount dyadicOddSet (2 ^ (2 * m + 1)) =
      natInitialCount dyadicOddSet (2 ^ (2 * m)) + 2 ^ (2 * m) := by
  let a := 2 ^ (2 * m)
  have hpow1 : 2 ^ (2 * m + 1) = a + a := by dsimp only [a]; rw [pow_succ]; ring
  have hcongr : ∀ k ∈ Finset.Ico a (a + a), dyadicOddSet.indicator (1 : ℕ → ℕ) k = 1 :=
    fun k hk ↦ by
      have hmem : k ∈ dyadicOddSet :=
        ⟨m, (Finset.mem_Ico.mp hk).1, hpow1.symm ▸ (Finset.mem_Ico.mp hk).2⟩
      simp [hmem]
  rw [hpow1, natInitialCount_def, finset_range_add_eq_union_Ico a a,
    Finset.sum_union (disjoint_finset_range_Ico a a), ← natInitialCount_def,
    Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
    Nat.add_sub_cancel_left]

private lemma three_mul_natInitialCount_dyadicOddSet_even (m : ℕ) :
    3 * natInitialCount dyadicOddSet (2 ^ (2 * m)) + 1 = 2 ^ (2 * m) := by
  induction m with
  | zero =>
    have hnot : (0 : ℕ) ∉ dyadicOddSet :=
      fun ⟨_, hj, _⟩ ↦ absurd hj (not_le_of_gt (Nat.two_pow_pos _))
    rw [Nat.mul_zero, pow_zero, natInitialCount_def, Finset.range_one, Finset.sum_singleton]
    simp [hnot]
  | succ m ih =>
    let b := 2 ^ (2 * m + 1)
    have hpow2 : 2 ^ (2 * (m + 1)) = b + b := by
      dsimp only [b]; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; ring
    have htop : ∑ k ∈ Finset.Ico b (b + b), dyadicOddSet.indicator (1 : ℕ → ℕ) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        have hnot : k ∉ dyadicOddSet := by
          rintro ⟨j, hj1, hj2⟩
          rcases lt_trichotomy j m with hlt | rfl | hgt
          · have hle : 2 ^ (2 * j + 1) ≤ b := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · omega
          · have hge : b + b ≤ 2 ^ (2 * j) := hpow2 ▸ Nat.pow_le_pow_right (by omega) (by omega)
            omega
        simp [hnot]
    have htot : natInitialCount dyadicOddSet (2 ^ (2 * (m + 1))) =
        natInitialCount dyadicOddSet (2 ^ (2 * m)) + 2 ^ (2 * m) := by
      rw [hpow2, natInitialCount_def, finset_range_add_eq_union_Ico b b,
        Finset.sum_union (disjoint_finset_range_Ico b b), ← natInitialCount_def, htop, add_zero]
      exact natInitialCount_dyadicOddSet_odd m
    have hb : b = 2 * 2 ^ (2 * m) := by dsimp only [b]; rw [pow_succ]; ring
    rw [htot, hpow2, hb]; omega

private lemma not_exists_hasAsymptoticDensity_dyadicOddSet :
    ¬ ∃ d : ℝ, HasAsymptoticDensity dyadicOddSet d := by
  rintro ⟨d, hd⟩
  have hmono_even : StrictMono (fun m : ℕ ↦ 2 ^ (2 * m)) :=
    fun _ _ hab ↦ Nat.pow_lt_pow_right (by omega) (by omega)
  have hmono_odd : StrictMono (fun m : ℕ ↦ 2 ^ (2 * m + 1)) :=
    fun _ _ hab ↦ Nat.pow_lt_pow_right (by omega) (by omega)
  have hd_le : d ≤ 1 / 3 := by
    refine le_of_tendsto (hd.comp hmono_even.tendsto_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    have hpos : (0 : ℝ) < ((2 ^ (2 * m) : ℕ) : ℝ) := by positivity
    rw [Function.comp_apply, natInitialDensity, div_le_iff₀ hpos]
    have hcast : 3 * (natInitialCount dyadicOddSet (2 ^ (2 * m)) : ℝ) + 1 =
        ((2 ^ (2 * m) : ℕ) : ℝ) := by exact_mod_cast three_mul_natInitialCount_dyadicOddSet_even m
    linarith
  have hd_ge : 1 / 2 ≤ d := by
    refine ge_of_tendsto (hd.comp hmono_odd.tendsto_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hpos : (0 : ℝ) < ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by positivity
    rw [Function.comp_apply, natInitialDensity, le_div_iff₀ hpos]
    have hodd : 3 * natInitialCount dyadicOddSet (2 ^ (2 * m + 1)) + 1 = 4 * 2 ^ (2 * m) := by
      have hev := three_mul_natInitialCount_dyadicOddSet_even m
      rw [natInitialCount_dyadicOddSet_odd]; omega
    have h4m : (4 : ℝ) ≤ ((2 ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hcast : 3 * (natInitialCount dyadicOddSet (2 ^ (2 * m + 1)) : ℝ) + 1 =
        4 * ((2 ^ (2 * m) : ℕ) : ℝ) := by exact_mod_cast hodd
    have hcast2 : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = 2 * ((2 ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ]; ring : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m))
    linarith
  linarith

/-- There exists a subset $B \subseteq \mathbb{N}$ (witnessed by the lacunary dyadic union
$\bigcup_{m=0}^\infty [2^{2m}, 2^{2m+1}) \cap \mathbb{N}$) admitting no asymptotic natural density,
on which $\delta(B) = 0$. -/
theorem exists_not_exists_hasAsymptoticDensity :
    ∃ B : Set ℕ, (¬ ∃ d : ℝ, HasAsymptoticDensity B d) ∧ setAsymptoticDensity B = 0 :=
  ⟨dyadicOddSet, not_exists_hasAsymptoticDensity_dyadicOddSet,
    setAsymptoticDensity_of_not_exists not_exists_hasAsymptoticDensity_dyadicOddSet⟩

/-! ### Sub-probability weight sequence spaces -/

/-- A sequence $\alpha : \mathbb{N} \to \mathbb{R}$ is a sub-probability weight sequence
($\alpha \in \mathcal{A}$) if every entry is nonnegative, $\alpha$ is summable, and
$\sum_{i=0}^\infty \alpha_i \le 1$. -/
def IsSubProbWeightSeq (α : ℕ → ℝ) : Prop := (∀ i, 0 ≤ α i) ∧ Summable α ∧ ∑' i, α i ≤ 1

/-- Unfolding characterization of `ProbabilityTheory.IsSubProbWeightSeq`. -/
@[simp, grind =]
lemma isSubProbWeightSeq_iff {α : ℕ → ℝ} :
    IsSubProbWeightSeq α ↔ (∀ i, 0 ≤ α i) ∧ Summable α ∧ ∑' i, α i ≤ 1 := Iff.rfl

/-- Every entry of a sub-probability weight sequence $\alpha \in \mathcal{A}$ is nonnegative. -/
lemma IsSubProbWeightSeq.nonneg {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) (i : ℕ) : 0 ≤ α i := h.1 i

/-- Every sub-probability weight sequence $\alpha \in \mathcal{A}$ is summable. -/
lemma IsSubProbWeightSeq.summable {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) : Summable α := h.2.1

/-- The series sum of a sub-probability weight sequence $\alpha \in \mathcal{A}$ is at most $1$. -/
lemma IsSubProbWeightSeq.tsum_le_one {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) : ∑' i, α i ≤ 1 :=
  h.2.2

/-- The series sum of a sub-probability weight sequence $\alpha \in \mathcal{A}$ is nonnegative. -/
lemma IsSubProbWeightSeq.tsum_nonneg {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) : 0 ≤ ∑' i, α i :=
  _root_.tsum_nonneg h.nonneg

/-- Every entry $\alpha_i$ of $\alpha \in \mathcal{A}$ is bounded above by $\sum_j \alpha_j$. -/
lemma IsSubProbWeightSeq.le_tsum {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) (i : ℕ) : α i ≤ ∑' j, α j :=
  h.summable.le_tsum i fun j _ ↦ h.nonneg j

/-- Every entry $\alpha_i$ of a sub-probability weight sequence $\alpha \in \mathcal{A}$ satisfies
$\alpha_i \le 1$. -/
lemma IsSubProbWeightSeq.le_one {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) (i : ℕ) : α i ≤ 1 :=
  (h.le_tsum i).trans h.tsum_le_one

/-- The range of a sub-probability weight sequence $\alpha \in \mathcal{A}$ is bounded above. -/
lemma IsSubProbWeightSeq.bddAbove_range {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) :
    BddAbove (Set.range α) := ⟨1, by rintro _ ⟨i, rfl⟩; exact h.le_one i⟩

/-- Any sub-probability weight sequence $\alpha \in \mathcal{A}$ tends to $0$ at infinity. -/
lemma IsSubProbWeightSeq.tendsto_atTop_nhds_zero {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) :
    Tendsto α atTop (𝓝 0) := h.summable.tendsto_atTop_zero

/-- For $\alpha \in \mathcal{A}$ and $\varepsilon > 0$, only finitely many indices satisfy
$\varepsilon \le \alpha_i$. -/
lemma IsSubProbWeightSeq.finite_ge_of_pos {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) {ε : ℝ}
    (hε : 0 < ε) : {i : ℕ | ε ≤ α i}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.tendsto_atTop_nhds_zero.eventually (gt_mem_nhds hε))
  refine (Set.finite_Iio N).subset fun i hi ↦ ?_
  rw [Set.mem_Iio]; by_contra! hge; exact not_lt_of_ge hi (hN i hge)

/-- A single-point weight sequence `Pi.single i₀ c` with $0 \le c \le 1$ belongs to
$\mathcal{A}$. -/
lemma isSubProbWeightSeq_single (i₀ : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsSubProbWeightSeq (Pi.single i₀ c) := by
  refine ⟨fun i ↦ ?_, summable_of_ne_finset_zero (s := {i₀}) fun i hi ↦ ?_, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hne <;> simp [*]
  · simp [Finset.mem_singleton.not.mp hi]
  · simp [hc1]

/-- Non-vacuity witness for `ProbabilityTheory.IsSubProbWeightSeq`. -/
lemma exists_isSubProbWeightSeq : ∃ α : ℕ → ℝ, IsSubProbWeightSeq α :=
  ⟨Pi.single 0 (1 / 2), isSubProbWeightSeq_single 0 (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `ProbabilityTheory.IsSubProbWeightSeq`: the constant sequence $1$ is
not summable. -/
lemma exists_not_isSubProbWeightSeq : ∃ α : ℕ → ℝ, ¬ IsSubProbWeightSeq α :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    h.tendsto_atTop_nhds_zero)⟩

/-- Deficit weight $\Delta(\alpha) = 1 - \sum_{i=0}^\infty \alpha_i$ of a real sequence $\alpha$. -/
noncomputable def deficitWeight (α : ℕ → ℝ) : ℝ := 1 - ∑' i, α i

/-- Unfolding formula for `ProbabilityTheory.deficitWeight`. -/
@[simp, grind =]
lemma deficitWeight_def (α : ℕ → ℝ) : deficitWeight α = 1 - ∑' i, α i := rfl

/-- For $\alpha \in \mathcal{A}$, the deficit weight $\Delta(\alpha)$ is nonnegative. -/
lemma IsSubProbWeightSeq.deficitWeight_nonneg {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) :
    0 ≤ deficitWeight α := sub_nonneg.mpr h.tsum_le_one

/-- For $\alpha \in \mathcal{A}$, the deficit weight $\Delta(\alpha)$ is at most $1$. -/
lemma IsSubProbWeightSeq.deficitWeight_le_one {α : ℕ → ℝ} (h : IsSubProbWeightSeq α) :
    deficitWeight α ≤ 1 := sub_le_self 1 h.tsum_nonneg

/-- A sequence $\alpha : \mathbb{N} \to \mathbb{R}$ is a probability weight sequence
($\alpha \in \mathcal{A}_1$) if $\alpha \in \mathcal{A}$ and $\sum_{i=0}^\infty \alpha_i = 1$. -/
def IsProbWeightSeq (α : ℕ → ℝ) : Prop := IsSubProbWeightSeq α ∧ ∑' i, α i = 1

/-- Unfolding characterization of `ProbabilityTheory.IsProbWeightSeq`. -/
@[simp, grind =]
lemma isProbWeightSeq_iff {α : ℕ → ℝ} :
    IsProbWeightSeq α ↔ IsSubProbWeightSeq α ∧ ∑' i, α i = 1 := Iff.rfl

/-- Every probability weight sequence $\alpha \in \mathcal{A}_1$ is a sub-probability weight
sequence. -/
lemma IsProbWeightSeq.isSubProbWeightSeq {α : ℕ → ℝ} (h : IsProbWeightSeq α) :
    IsSubProbWeightSeq α := h.1

/-- The series sum of a probability weight sequence $\alpha \in \mathcal{A}_1$ equals $1$. -/
lemma IsProbWeightSeq.tsum_eq_one {α : ℕ → ℝ} (h : IsProbWeightSeq α) : ∑' i, α i = 1 := h.2

/-- Every probability weight sequence $\alpha \in \mathcal{A}_1$ has deficit weight $0$. -/
lemma IsProbWeightSeq.deficitWeight_eq_zero {α : ℕ → ℝ} (h : IsProbWeightSeq α) :
    deficitWeight α = 0 := by simp [h.tsum_eq_one]

/-- The geometric sequence $n \mapsto 2^{-(n+1)}$ is a probability weight sequence. -/
lemma isProbWeightSeq_half_pow : IsProbWeightSeq (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have hsum : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 :=
    (hasSum_geometric_two' (1 : ℝ)).congr_fun fun n ↦ by
      rw [one_div, pow_succ, div_eq_mul_inv, inv_pow, mul_comm]
  exact ⟨⟨fun _ ↦ by positivity, hsum.summable, hsum.tsum_eq.le⟩, hsum.tsum_eq⟩

/-- Non-vacuity witness for `ProbabilityTheory.IsProbWeightSeq`. -/
lemma exists_isProbWeightSeq : ∃ α : ℕ → ℝ, IsProbWeightSeq α :=
  ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1), isProbWeightSeq_half_pow⟩

/-- Non-tautology witness for `ProbabilityTheory.IsProbWeightSeq`: the zero sequence does not sum
to $1$. -/
lemma exists_not_isProbWeightSeq : ∃ α : ℕ → ℝ, ¬ IsProbWeightSeq α :=
  ⟨fun _ ↦ 0, fun h ↦ by have h1 := h.tsum_eq_one; simp at h1⟩

/-- For $M \in \mathbb{N}_\infty$, a sequence $\alpha : \mathbb{N} \to \mathbb{R}$ is an
$M$-positive sub-probability weight sequence ($\alpha \in \mathcal{A}_{+, M}$) if
$\alpha \in \mathcal{A}$ and $(i : \mathbb{N}_\infty) < M \iff 0 < \alpha_i$ for all
$i \in \mathbb{N}$. -/
def IsPosSubProbWeightSeq (M : ℕ∞) (α : ℕ → ℝ) : Prop :=
  IsSubProbWeightSeq α ∧ ∀ i : ℕ, (i : ℕ∞) < M ↔ 0 < α i

/-- Unfolding characterization of `ProbabilityTheory.IsPosSubProbWeightSeq`. -/
@[simp, grind =]
lemma isPosSubProbWeightSeq_iff {M : ℕ∞} {α : ℕ → ℝ} :
    IsPosSubProbWeightSeq M α ↔ IsSubProbWeightSeq α ∧ ∀ i : ℕ, (i : ℕ∞) < M ↔ 0 < α i := Iff.rfl

/-- Every $M$-positive sub-probability weight sequence belongs to $\mathcal{A}$. -/
lemma IsPosSubProbWeightSeq.isSubProbWeightSeq {M : ℕ∞} {α : ℕ → ℝ}
    (h : IsPosSubProbWeightSeq M α) : IsSubProbWeightSeq α := h.1

/-- For $\alpha \in \mathcal{A}_{+, M}$ and $i \in \mathbb{N}$, $(i : \mathbb{N}_\infty) < M$ holds
if and only if $0 < \alpha_i$. -/
lemma IsPosSubProbWeightSeq.lt_iff_pos {M : ℕ∞} {α : ℕ → ℝ} (h : IsPosSubProbWeightSeq M α)
    (i : ℕ) : (i : ℕ∞) < M ↔ 0 < α i := h.2 i

/-- Non-vacuity witness for `ProbabilityTheory.IsPosSubProbWeightSeq` at $M = \top$. -/
lemma exists_isPosSubProbWeightSeq : ∃ α : ℕ → ℝ, IsPosSubProbWeightSeq ⊤ α :=
  ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1), isProbWeightSeq_half_pow.isSubProbWeightSeq,
    fun _ ↦ ⟨fun _ ↦ by positivity, fun _ ↦ ENat.natCast_lt_top _⟩⟩

/-- Non-tautology witness for `ProbabilityTheory.IsPosSubProbWeightSeq`: `Pi.single 0 (1 / 2)` lies
in $\mathcal{A}$ but is not everywhere positive. -/
lemma exists_not_isPosSubProbWeightSeq :
    ∃ α : ℕ → ℝ, IsSubProbWeightSeq α ∧ ¬ IsPosSubProbWeightSeq ⊤ α :=
  ⟨Pi.single 0 (1 / 2), isSubProbWeightSeq_single 0 (by norm_num) (by norm_num),
    fun h ↦ by have h1 := (h.lt_iff_pos 1).mp (ENat.natCast_lt_top 1); simp at h1⟩

/-- A sequence $p : \mathbb{N} \to \mathbb{R}$ is a decreasing weight sequence
($p \in \mathcal{A}^\downarrow$) if $p \in \mathcal{A}$ and $p$ is antitone
($p_0 \ge p_1 \ge \cdots$). -/
def IsDecreasingWeightSeq (p : ℕ → ℝ) : Prop := IsSubProbWeightSeq p ∧ Antitone p

/-- Unfolding characterization of `ProbabilityTheory.IsDecreasingWeightSeq`. -/
@[simp, grind =]
lemma isDecreasingWeightSeq_iff {p : ℕ → ℝ} :
    IsDecreasingWeightSeq p ↔ IsSubProbWeightSeq p ∧ Antitone p := Iff.rfl

/-- Every decreasing weight sequence $p \in \mathcal{A}^\downarrow$ belongs to $\mathcal{A}$. -/
lemma IsDecreasingWeightSeq.isSubProbWeightSeq {p : ℕ → ℝ} (h : IsDecreasingWeightSeq p) :
    IsSubProbWeightSeq p := h.1

/-- Every decreasing weight sequence $p \in \mathcal{A}^\downarrow$ is antitone. -/
lemma IsDecreasingWeightSeq.antitone {p : ℕ → ℝ} (h : IsDecreasingWeightSeq p) : Antitone p := h.2

/-- Non-vacuity witness for `ProbabilityTheory.IsDecreasingWeightSeq`. -/
lemma exists_isDecreasingWeightSeq : ∃ p : ℕ → ℝ, IsDecreasingWeightSeq p :=
  ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1), isProbWeightSeq_half_pow.isSubProbWeightSeq,
    fun _ _ hij ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hij 1)⟩

/-- Non-tautology witness for `ProbabilityTheory.IsDecreasingWeightSeq`: `Pi.single 1 1` fails to
be antitone. -/
lemma exists_not_isDecreasingWeightSeq : ∃ p : ℕ → ℝ, ¬ IsDecreasingWeightSeq p := by
  refine ⟨Pi.single 1 1, fun h ↦ ?_⟩
  have hle := h.antitone (Nat.zero_le 1); norm_num at hle

/-! ### Positive-support rank and `TauCeti.decreasingRearrangement` -/

/-- The strict-predecessor set $P_\alpha(j)$ of index $j \in \mathbb{N}$ for a sequence
$\alpha : \mathbb{N} \to \mathbb{R}$:
$\{i \in \mathbb{N} \mid \alpha_j < \alpha_i \lor (\alpha_i = \alpha_j \land i < j)\}$. -/
def strictPredSet (α : ℕ → ℝ) (j : ℕ) : Set ℕ := {i : ℕ | α j < α i ∨ (α i = α j ∧ i < j)}

/-- Unfolding formula for `ProbabilityTheory.strictPredSet`. -/
lemma strictPredSet_def (α : ℕ → ℝ) (j : ℕ) :
    strictPredSet α j = {i : ℕ | α j < α i ∨ (α i = α j ∧ i < j)} := rfl

/-- Membership characterization for `ProbabilityTheory.strictPredSet`. -/
@[simp, grind =]
lemma mem_strictPredSet_iff {α : ℕ → ℝ} {j i : ℕ} :
    i ∈ strictPredSet α j ↔ α j < α i ∨ (α i = α j ∧ i < j) := Iff.rfl

private lemma le_of_mem_strictPredSet {α : ℕ → ℝ} {j i : ℕ} (hi : i ∈ strictPredSet α j) :
    α j ≤ α i := hi.elim le_of_lt fun h ↦ le_of_eq h.1.symm

private lemma strictPredSet_ssubset_of_mem {α : ℕ → ℝ} {i j : ℕ} (hij : i ∈ strictPredSet α j) :
    strictPredSet α i ⊂ strictPredSet α j := by
  refine ssubset_iff_subset_not_subset.mpr ⟨fun k hm ↦ ?_, fun hsub ↦ ?_⟩
  · rcases hm with h1 | ⟨h1eq, h1lt⟩ <;> rcases hij with h2 | ⟨h2eq, h2lt⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2eq ▸ h1)
    · exact Or.inl (h1eq.symm ▸ h2)
    · exact Or.inr ⟨h1eq.trans h2eq, lt_trans h1lt h2lt⟩
  · have hself : i ∈ strictPredSet α i := hsub hij; simp at hself

private lemma mem_strictPredSet_or_of_ne (α : ℕ → ℝ) {i j : ℕ} (hne : i ≠ j) :
    i ∈ strictPredSet α j ∨ j ∈ strictPredSet α i := by
  rcases lt_trichotomy (α j) (α i) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact (lt_or_gt_of_ne hne).imp (fun hij ↦ Or.inr ⟨heq.symm, hij⟩) (fun hji ↦ Or.inr ⟨heq, hji⟩)
  · exact Or.inr (Or.inl hgt)

/-- For $\alpha \in \mathcal{A}$ and $j \in \mathbb{N}$ with $\alpha_j > 0$, the strict-predecessor
set $P_\alpha(j)$ is finite. -/
lemma IsSubProbWeightSeq.finite_strictPredSet {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α) {j : ℕ}
    (hj : 0 < α j) : (strictPredSet α j).Finite :=
  (hα.finite_ge_of_pos hj).subset fun _ ↦ le_of_mem_strictPredSet

/-- The $0$-indexed positive-support rank $r_\alpha(j) = \lvert P_\alpha(j) \rvert \in \mathbb{N}$
of index $j \in \mathbb{N}$ (taking value $0$ if $P_\alpha(j)$ is infinite). -/
noncomputable def posRank (α : ℕ → ℝ) (j : ℕ) : ℕ := (strictPredSet α j).ncard

/-- Unfolding formula for `ProbabilityTheory.posRank`. -/
lemma posRank_def (α : ℕ → ℝ) (j : ℕ) : posRank α j = (strictPredSet α j).ncard := rfl

private lemma IsSubProbWeightSeq.posRank_lt_of_mem_strictPredSet {α : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) {i j : ℕ} (hj : 0 < α j) (hij : i ∈ strictPredSet α j) :
    posRank α i < posRank α j :=
  ncard_lt_ncard (strictPredSet_ssubset_of_mem hij) (hα.finite_strictPredSet hj)

/-- For $\alpha \in \mathcal{A}$, `ProbabilityTheory.posRank` is injective on the positive support
$\{i \in \mathbb{N} \mid 0 < \alpha_i\}$. -/
lemma IsSubProbWeightSeq.injOn_posRank {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α) :
    InjOn (posRank α) {i : ℕ | 0 < α i} := fun i hi j hj heq ↦ by
  by_contra hne
  rcases mem_strictPredSet_or_of_ne α hne with hij | hji
  · exact (hα.posRank_lt_of_mem_strictPredSet hj hij).ne heq
  · exact (hα.posRank_lt_of_mem_strictPredSet hi hji).ne heq.symm

/-- For $\alpha \in \mathcal{A}$ and $j \in \mathbb{N}$ with $\alpha_j > 0$, every rank
$k < r_\alpha(j)$ is attained by some index $i \in \mathbb{N}$ with $\alpha_i > 0$. -/
lemma IsSubProbWeightSeq.exists_posRank_eq_of_lt {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α) {j k : ℕ}
    (hj : 0 < α j) (hk : k < posRank α j) :
    ∃ i : ℕ, 0 < α i ∧ posRank α i = k := by
  classical
  have hfin := hα.finite_strictPredSet hj
  let F : Finset ℕ := hfin.toFinset
  have hcard : F.card = posRank α j := (ncard_eq_toFinset_card (strictPredSet α j) hfin).symm
  have hsub : F.image (posRank α) ⊆ Finset.range (posRank α j) := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, hiF, rfl⟩
    exact Finset.mem_range.mpr (hα.posRank_lt_of_mem_strictPredSet hj (hfin.mem_toFinset.mp hiF))
  have hinj : InjOn (posRank α) (F : Set ℕ) :=
    hα.injOn_posRank.mono fun i hiF ↦
      lt_of_lt_of_le hj (le_of_mem_strictPredSet (hfin.mem_toFinset.mp hiF))
  have heq : F.image (posRank α) = Finset.range (posRank α j) :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range])
  rcases Finset.mem_image.mp (heq.symm ▸ Finset.mem_range.mpr hk) with ⟨i, hiF, hik⟩
  exact ⟨i, lt_of_lt_of_le hj (le_of_mem_strictPredSet (hfin.mem_toFinset.mp hiF)), hik⟩

/-- For $\alpha \in \mathcal{A}$ and $i \in \mathbb{N}$ with $\alpha_i > 0$, the decreasing
rearrangement evaluates at rank $r_\alpha(i)$ to $\alpha^\downarrow_{r_\alpha(i)} = \alpha_i$. -/
theorem IsSubProbWeightSeq.decreasingRearrangement_posRank {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α)
    {i : ℕ} (hi : 0 < α i) :
    TauCeti.decreasingRearrangement α (posRank α i) = α i := by
  classical
  have hfin := hα.finite_strictPredSet hi
  let s : Finset ℕ := hfin.toFinset
  have hscard : s.card = posRank α i := (ncard_eq_toFinset_card (strictPredSet α i) hfin).symm
  refine le_antisymm ?_ ?_
  · refine TauCeti.decreasingRearrangement_le_of_card_le hi.le (s := s) hscard.le fun j hjs ↦ ?_
    have hjnot : j ∉ strictPredSet α i := fun hj ↦ hjs (hfin.mem_toFinset.mpr hj)
    rw [mem_strictPredSet_iff] at hjnot; push Not at hjnot; exact hjnot.1
  · have his : i ∉ s := by rw [hfin.mem_toFinset, mem_strictPredSet_iff]; simp
    refine TauCeti.le_decreasingRearrangement hα.bddAbove_range (s := insert i s)
      (by rw [Finset.card_insert_of_notMem his, hscard]) fun j hj ↦ ?_
    exact (Finset.mem_insert.mp hj).elim (fun hji ↦ (congrArg α hji.symm).le)
      (fun hjs ↦ le_of_mem_strictPredSet (hfin.mem_toFinset.mp hjs))

/-- For $\alpha \in \mathcal{A}$, $0 < \alpha^\downarrow_k$ holds if and only if $k = r_\alpha(i)$
for some index $i \in \mathbb{N}$ with $\alpha_i > 0$. -/
theorem IsSubProbWeightSeq.pos_decreasingRearrangement_iff {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α)
    (k : ℕ) : 0 < TauCeti.decreasingRearrangement α k ↔ ∃ i : ℕ, 0 < α i ∧ posRank α i = k := by
  classical
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hi, hk⟩ ↦ hk ▸ (hα.decreasingRearrangement_posRank hi).symm ▸ hi⟩
  obtain ⟨s, hscard, hspos⟩ :=
    (TauCeti.lt_decreasingRearrangement_iff hα.bddAbove_range le_rfl k).mp hpos
  have hinj : InjOn (posRank α) (s : Set ℕ) := hα.injOn_posRank.mono fun i hi ↦ hspos i hi
  have hnot_sub : ¬ s.image (posRank α) ⊆ Finset.range k := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hscard, Finset.card_range] at hle; omega
  obtain ⟨m, hm_img, hm_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨j, hjs, rfl⟩ := Finset.mem_image.mp hm_img
  have hge : k ≤ posRank α j := by rw [Finset.mem_range] at hm_not; omega
  exact (eq_or_lt_of_le hge).elim (fun hkeq ↦ ⟨j, hspos j hjs, hkeq.symm⟩)
    (hα.exists_posRank_eq_of_lt (hspos j hjs))

/-- The canonical value-preserving rank bijection between $\{i \in \mathbb{N} \mid 0 < \alpha_i\}$
and $\{k \in \mathbb{N} \mid 0 < \alpha^\downarrow_k\}$ for $\alpha \in \mathcal{A}$. -/
noncomputable def posSupportEquiv {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α) :
    {i : ℕ | 0 < α i} ≃ {k : ℕ | 0 < TauCeti.decreasingRearrangement α k} where
  toFun i := ⟨posRank α i.val, (hα.pos_decreasingRearrangement_iff _).mpr ⟨i.val, i.property, rfl⟩⟩
  invFun k :=
    let hex := (hα.pos_decreasingRearrangement_iff k.val).mp k.property
    ⟨hex.choose, hex.choose_spec.1⟩
  left_inv i := by
    ext; dsimp only
    have hex : ∃ j : ℕ, 0 < α j ∧ posRank α j = posRank α i.val := ⟨i.val, i.property, rfl⟩
    exact hα.injOn_posRank hex.choose_spec.1 i.property hex.choose_spec.2
  right_inv k :=
    by ext; exact ((hα.pos_decreasingRearrangement_iff k.val).mp k.property).choose_spec.2

/-- Underlying natural-number value of `ProbabilityTheory.posSupportEquiv`: the rank
$r_\alpha(i)$. -/
@[simp, grind =]
lemma coe_posSupportEquiv_apply {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α) (i : {i : ℕ | 0 < α i}) :
    ((posSupportEquiv hα i : {k : ℕ | 0 < TauCeti.decreasingRearrangement α k}) : ℕ) =
      posRank α i.val := rfl

/-- Applying `ProbabilityTheory.posRank` to `(posSupportEquiv hα).symm k` recovers $k$. -/
@[simp, grind =]
lemma posRank_posSupportEquiv_symm {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α)
    (k : {k : ℕ | 0 < TauCeti.decreasingRearrangement α k}) :
    posRank α ((posSupportEquiv hα).symm k : ℕ) = k.val :=
  congrArg Subtype.val ((posSupportEquiv hα).apply_symm_apply k)

/-- `TauCeti.decreasingRearrangement` at `ProbabilityTheory.posSupportEquiv` recovers $\alpha_i$. -/
lemma decreasingRearrangement_posSupportEquiv {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α)
    (i : {i : ℕ | 0 < α i}) :
    TauCeti.decreasingRearrangement α (posSupportEquiv hα i) = α i.val :=
  hα.decreasingRearrangement_posRank i.property

private lemma support_subset_pos_of_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Function.support f ⊆ {i : ℕ | 0 < f i} := fun i hne ↦ lt_of_le_of_ne (hf i) (Ne.symm hne)

/-- For $\alpha \in \mathcal{A}$, $\alpha^\downarrow$ has sum $\sum_{i=0}^\infty \alpha_i$. -/
theorem IsSubProbWeightSeq.hasSum_decreasingRearrangement {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α) :
    HasSum (TauCeti.decreasingRearrangement α) (∑' i, α i) := by
  have hnonneg : ∀ k, 0 ≤ TauCeti.decreasingRearrangement α k :=
    TauCeti.decreasingRearrangement_nonneg
  rw [← hasSum_subtype_iff_of_support_subset (support_subset_pos_of_nonneg hnonneg),
    ← (posSupportEquiv hα).hasSum_iff,
    show ((TauCeti.decreasingRearrangement α ∘ Subtype.val) ∘ posSupportEquiv hα) = α ∘ Subtype.val
      from funext (decreasingRearrangement_posSupportEquiv hα),
    hasSum_subtype_iff_of_support_subset (support_subset_pos_of_nonneg hα.nonneg)]
  exact hα.summable.hasSum

/-- Series conservation under decreasing rearrangement: for $\alpha \in \mathcal{A}$,
$\sum_{k=0}^\infty \alpha^\downarrow_k = \sum_{i=0}^\infty \alpha_i$. -/
theorem IsSubProbWeightSeq.tsum_decreasingRearrangement {α : ℕ → ℝ} (hα : IsSubProbWeightSeq α) :
    ∑' k, TauCeti.decreasingRearrangement α k = ∑' i, α i :=
  hα.hasSum_decreasingRearrangement.tsum_eq

/-- Deficit-weight conservation under decreasing rearrangement: for $\alpha \in \mathcal{A}$,
$\Delta(\alpha^\downarrow) = \Delta(\alpha)$. -/
theorem IsSubProbWeightSeq.deficitWeight_decreasingRearrangement {α : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) :
    deficitWeight (TauCeti.decreasingRearrangement α) = deficitWeight α := by
  simp [deficitWeight, hα.tsum_decreasingRearrangement]

/-- For $\alpha \in \mathcal{A}$, the decreasing rearrangement $\alpha^\downarrow$ is again a
sub-probability weight sequence. -/
lemma IsSubProbWeightSeq.isSubProbWeightSeq_decreasingRearrangement {α : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) : IsSubProbWeightSeq (TauCeti.decreasingRearrangement α) :=
  ⟨TauCeti.decreasingRearrangement_nonneg,
    hα.hasSum_decreasingRearrangement.summable,
    hα.tsum_decreasingRearrangement.le.trans hα.tsum_le_one⟩

/-- For $\alpha \in \mathcal{A}$, $\alpha^\downarrow$ belongs to $\mathcal{A}^\downarrow$. -/
theorem IsSubProbWeightSeq.isDecreasingWeightSeq_decreasingRearrangement {α : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) : IsDecreasingWeightSeq (TauCeti.decreasingRearrangement α) :=
  ⟨hα.isSubProbWeightSeq_decreasingRearrangement,
    TauCeti.antitone_decreasingRearrangement⟩

/-- For $\alpha \in \mathcal{A}$, $\alpha^\downarrow_0 = \sup_{i \in \mathbb{N}} \alpha_i$. -/
theorem IsSubProbWeightSeq.decreasingRearrangement_zero_eq_sSup {α : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) :
    TauCeti.decreasingRearrangement α 0 = sSup (Set.range α) := by
  have hnonneg : ∀ k, 0 ≤ TauCeti.decreasingRearrangement α k :=
    TauCeti.decreasingRearrangement_nonneg
  refine le_antisymm ?_ (csSup_le (range_nonempty α) ?_)
  · rcases eq_or_lt_of_le (hnonneg 0) with hzero | hpos
    · exact hzero ▸ le_csSup_of_le hα.bddAbove_range ⟨0, rfl⟩ (hα.nonneg 0)
    · obtain ⟨i, hi, hrank⟩ := (hα.pos_decreasingRearrangement_iff 0).mp hpos
      rw [← hrank, hα.decreasingRearrangement_posRank hi]
      exact le_csSup hα.bddAbove_range ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact TauCeti.le_decreasingRearrangement hα.bddAbove_range (s := {i}) (by simp)
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj])

/-- For $\alpha \in \mathcal{A}$, $\sup_{k \in \mathbb{N}} \alpha^\downarrow_k =
\sup_{i \in \mathbb{N}} \alpha_i$. -/
theorem IsSubProbWeightSeq.sSup_range_decreasingRearrangement {α : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) :
    sSup (Set.range (TauCeti.decreasingRearrangement α)) = sSup (Set.range α) := by
  rw [← hα.decreasingRearrangement_zero_eq_sSup]
  refine le_antisymm (csSup_le (range_nonempty _) ?_)
    (le_csSup hα.isSubProbWeightSeq_decreasingRearrangement.bddAbove_range ⟨0, rfl⟩)
  rintro _ ⟨k, rfl⟩
  exact TauCeti.antitone_decreasingRearrangement (Nat.zero_le k)

private noncomputable def superlevelEquivOfPosSupportEquiv {α β : ℕ → ℝ}
    (e : {i : ℕ | 0 < α i} ≃ {j : ℕ | 0 < β j})
    (he : ∀ i : {i : ℕ | 0 < α i}, β (e i) = α i) {x : ℝ} (hx : 0 < x) :
    {i : ℕ | x ≤ α i} ≃ {j : ℕ | x ≤ β j} where
  toFun i := ⟨(e ⟨i.val, lt_of_lt_of_le hx i.property⟩).val, by
    rw [Set.mem_ofPred_eq, he]; exact i.property⟩
  invFun j := ⟨(e.symm ⟨j.val, lt_of_lt_of_le hx j.property⟩).val, by
    have h1 := he (e.symm ⟨j.val, lt_of_lt_of_le hx j.property⟩)
    simp only [Equiv.apply_symm_apply] at h1; rw [Set.mem_ofPred_eq, ← h1]; exact j.property⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

private lemma ncard_ge_eq_of_posSupportEquiv {α β : ℕ → ℝ}
    (e : {i : ℕ | 0 < α i} ≃ {j : ℕ | 0 < β j})
    (he : ∀ i : {i : ℕ | 0 < α i}, β (e i) = α i) {x : ℝ} (hx : 0 < x) :
    {i : ℕ | x ≤ α i}.ncard = {j : ℕ | x ≤ β j}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (superlevelEquivOfPosSupportEquiv e he hx)

private lemma IsDecreasingWeightSeq.lt_ncard_ge_self {p : ℕ → ℝ} (hp : IsDecreasingWeightSeq p)
    {k : ℕ} (hk : 0 < p k) : k < {m : ℕ | p k ≤ p m}.ncard := by
  have hsub : (Finset.range (k + 1) : Set ℕ) ⊆ {m : ℕ | p k ≤ p m} :=
    fun m hm ↦ hp.antitone (Nat.lt_succ_iff.mp (Finset.mem_coe.mp hm |> Finset.mem_range.mp))
  have hle := ncard_le_ncard hsub (hp.isSubProbWeightSeq.finite_ge_of_pos hk)
  rw [ncard_coe_finset, Finset.card_range] at hle; omega

private lemma IsDecreasingWeightSeq.le_of_lt_ncard_ge {q : ℕ → ℝ} (hq : IsDecreasingWeightSeq q)
    {x : ℝ} {k : ℕ} (hk : k < {m : ℕ | x ≤ q m}.ncard) : x ≤ q k := by
  by_contra! hlt
  have hsub : {m : ℕ | x ≤ q m} ⊆ (Finset.range k : Set ℕ) := fun m hm ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
    exact not_lt_of_ge hm (lt_of_le_of_lt (hq.antitone hge) hlt)
  have hle := ncard_le_ncard hsub (Finset.finite_toSet (Finset.range k))
  rw [ncard_coe_finset, Finset.card_range] at hle; omega

private lemma eq_of_isDecreasingWeightSeq_of_ncard_ge_eq {p q : ℕ → ℝ}
    (hp : IsDecreasingWeightSeq p) (hq : IsDecreasingWeightSeq q)
    (hcard : ∀ x : ℝ, 0 < x → {m : ℕ | x ≤ p m}.ncard = {m : ℕ | x ≤ q m}.ncard) :
    p = q := by
  ext k; refine le_antisymm ?_ ?_
  · exact (eq_or_lt_of_le (hp.isSubProbWeightSeq.nonneg k)).elim
      (fun hzero ↦ hzero ▸ hq.isSubProbWeightSeq.nonneg k)
      (fun hpos ↦ hq.le_of_lt_ncard_ge (hcard (p k) hpos ▸ hp.lt_ncard_ge_self hpos))
  · exact (eq_or_lt_of_le (hq.isSubProbWeightSeq.nonneg k)).elim
      (fun hzero ↦ hzero ▸ hp.isSubProbWeightSeq.nonneg k)
      (fun hpos ↦ hp.le_of_lt_ncard_ge (hcard (q k) hpos ▸ hq.lt_ncard_ge_self hpos))

private lemma IsSubProbWeightSeq.ncard_ge_decreasingRearrangement {α : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) {x : ℝ} (hx : 0 < x) :
    {k : ℕ | x ≤ TauCeti.decreasingRearrangement α k}.ncard = {i : ℕ | x ≤ α i}.ncard :=
  (ncard_ge_eq_of_posSupportEquiv (posSupportEquiv hα)
    (decreasingRearrangement_posSupportEquiv hα) hx).symm

/-- If $p \in \mathcal{A}^\downarrow$, then $p^\downarrow = p$. -/
theorem IsDecreasingWeightSeq.decreasingRearrangement_eq_self {p : ℕ → ℝ}
    (hp : IsDecreasingWeightSeq p) : TauCeti.decreasingRearrangement p = p :=
  eq_of_isDecreasingWeightSeq_of_ncard_ge_eq
    hp.isSubProbWeightSeq.isDecreasingWeightSeq_decreasingRearrangement hp
    fun _ hx ↦ hp.isSubProbWeightSeq.ncard_ge_decreasingRearrangement hx

/-- Positive-support permutation criterion for decreasing rearrangement: for
$\alpha, \beta \in \mathcal{A}$, $\alpha^\downarrow = \beta^\downarrow$ holds if and only if there
exists a bijection $e : \{i \in \mathbb{N} \mid 0 < \alpha_i\} \simeq \{j \in \mathbb{N} \mid 0 <
\beta_j\}$ satisfying $\beta_{e(i)} = \alpha_i$ for every $i$ in the positive support of
$\alpha$. -/
theorem decreasingRearrangement_eq_iff {α β : ℕ → ℝ}
    (hα : IsSubProbWeightSeq α) (hβ : IsSubProbWeightSeq β) :
    TauCeti.decreasingRearrangement α = TauCeti.decreasingRearrangement β ↔
      ∃ e : {i : ℕ | 0 < α i} ≃ {j : ℕ | 0 < β j},
        ∀ i : {i : ℕ | 0 < α i}, β (e i) = α i := by
  refine ⟨fun heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hiff : ∀ k : ℕ, 0 < TauCeti.decreasingRearrangement α k ↔
        0 < TauCeti.decreasingRearrangement β k := fun k ↦ by rw [heq]
    let e := (posSupportEquiv hα).trans
      ((Equiv.subtypeEquivRight hiff).trans (posSupportEquiv hβ).symm)
    refine ⟨e, fun i ↦ ?_⟩
    have h2 : posSupportEquiv hβ (e i) = Equiv.subtypeEquivRight hiff (posSupportEquiv hα i) :=
      (posSupportEquiv hβ).apply_symm_apply _
    rw [← decreasingRearrangement_posSupportEquiv hβ (e i), h2]
    exact (congrFun heq.symm (posSupportEquiv hα i).val).trans
      (decreasingRearrangement_posSupportEquiv hα i)
  · refine eq_of_isDecreasingWeightSeq_of_ncard_ge_eq
      hα.isDecreasingWeightSeq_decreasingRearrangement
      hβ.isDecreasingWeightSeq_decreasingRearrangement fun x hx ↦ ?_
    rw [hα.ncard_ge_decreasingRearrangement hx, hβ.ncard_ge_decreasingRearrangement hx]
    exact ncard_ge_eq_of_posSupportEquiv e he hx

end ProbabilityTheory
