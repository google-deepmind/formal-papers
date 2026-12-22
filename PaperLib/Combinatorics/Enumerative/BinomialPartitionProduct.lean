module

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Binomial-Weighted Partition Sums and Infinite Products

Multiplicity-tuple representations of integer partitions, binomial-weighted partition sums
$\sum_{t_1 + 2 t_2 + \dots + n t_n = n} \prod_{k=1}^n \binom{v(k)}{t_k}$, formal infinite products
$\prod_{k=0}^{\infty} (1 + X^{k+1})^{v(k+1)}$ in $R\llbracket X \rrbracket$, and analytic unit-disc
convergence $\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)} = \sum_{n=0}^{\infty} c(n) q^n$ over
complete normed fields under polynomial weight growth `Combinatorics.HasPolyWeightGrowth`.

## Main declarations

- **Multiplicity tuples (`Nat.Partition`)**: `Nat.Partition.multiplicityTuples`,
  `Nat.Partition.boundedMultiplicityTuples`, `Nat.Partition.partitionMultiplicityEquiv`,
  `Nat.Partition.count_partitionMultiplicityEquiv_symm`,
  `Nat.Partition.sum_partitionMultiplicityEquiv`.
- **Binomial partition sums and formal products (`Combinatorics`)**:
  `Combinatorics.binomialPartitionSum`,
  `Combinatorics.binomialPartitionSum_eq_sum_multiplicityTuples`,
  `Combinatorics.binomialPartitionSum_eq_sum_partitions`,
  `Combinatorics.binomialPartitionSum_eq_sum_filter_partitions`,
  `Combinatorics.hasProd_one_add_X_pow_binomial`.
- **Analytic convergence and coefficient transfer (`Combinatorics`)**:
  `Combinatorics.multipliable_one_add_pow_weight`,
  `Combinatorics.multipliable_pnat_one_add_pow_weight`,
  `Combinatorics.summable_norm_binomialPartitionSum_mul_pow`,
  `Combinatorics.summable_binomialPartitionSum_mul_pow`,
  `Combinatorics.hasProd_binomialPartitionSum`,
  `Combinatorics.hasSum_binomialPartitionSum_eq_tprod`,
  `Combinatorics.tsum_binomialPartitionSum_eq_tprod`,
  `Combinatorics.tsum_binomialPartitionSum_eq_tprod_pnat`,
  `Combinatorics.tprod_pnat_one_add_pow_eq_tprod_sum_choose`,
  `Combinatorics.tsum_binomialPartitionSum_eq_tsum_multiplicityTuples`,
  `Combinatorics.eq_binomialPartitionSum_of_hasProd_int`,
  `Combinatorics.summable_norm_of_hasProd_int`,
  `Combinatorics.summable_of_hasProd_int`, `Combinatorics.hasSum_pnat_of_hasProd_int`,
  `Combinatorics.tsum_eq_tprod_pnat_of_hasProd_int`, `Combinatorics.tsum_eq_tprod_of_hasProd_int`,
  `Combinatorics.binomialPartitionSum_const_zero`, `Combinatorics.binomialPartitionSum_const_one`,
  `Combinatorics.exists_mem_boundedMultiplicityTuples_and_not`.

## References

* Sabi Biswas, Nipen Saikia, *Some restricted partition functions in terms of 2-adic valuation*,
  arXiv:2410.20064 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology

namespace Nat.Partition

/-- The finite set of multiplicity tuples $t : \mathrm{Fin}\, n \to \mathbb{N}$ satisfying
$\sum_{k=0}^{n-1} (k + 1) t_k = n$, where $t_k$ is the multiplicity of part $k + 1$. -/
@[expose]
def multiplicityTuples (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic n).filter fun t ↦ ∑ k : Fin n, (k.val + 1) * t k = n

/-- Definitional unfolding of `Nat.Partition.multiplicityTuples`. -/
theorem multiplicityTuples_def (n : ℕ) :
    multiplicityTuples n = (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic n).filter
      fun t ↦ ∑ k : Fin n, (k.val + 1) * t k = n := rfl

/-- Membership in `multiplicityTuples n` is equivalent to $\sum_{k=0}^{n-1} (k + 1) t_k = n$. -/
@[simp, grind =]
theorem mem_multiplicityTuples {n : ℕ} {t : Fin n → ℕ} :
    t ∈ multiplicityTuples n ↔ ∑ k : Fin n, (k.val + 1) * t k = n := by
  rw [multiplicityTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h ↦ ⟨fun k ↦ Finset.mem_Iic.mpr ?_, h⟩⟩
  calc t k ≤ (k.val + 1) * t k := Nat.le_mul_of_pos_left (t k) (Nat.succ_pos k.val)
    _ ≤ ∑ j : Fin n, (j.val + 1) * t j :=
        Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * t j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    _ = n := h

/-- The finite set of bounded multiplicity tuples $t : \mathrm{Fin}\, n \to \mathbb{N}$ satisfying
$\sum_{k=0}^{n-1} (k + 1) t_k = n$ and $t_k \le v(k + 1)$ for every $k$. -/
@[expose]
def boundedMultiplicityTuples (v : ℕ → ℕ) (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun k : Fin n ↦ Finset.Iic (v (k.val + 1))).filter
    fun t ↦ ∑ k : Fin n, (k.val + 1) * t k = n

/-- Definitional unfolding of `Nat.Partition.boundedMultiplicityTuples`. -/
theorem boundedMultiplicityTuples_def (v : ℕ → ℕ) (n : ℕ) :
    boundedMultiplicityTuples v n =
      (Fintype.piFinset fun k : Fin n ↦ Finset.Iic (v (k.val + 1))).filter
        fun t ↦ ∑ k : Fin n, (k.val + 1) * t k = n := rfl

/-- Membership in `boundedMultiplicityTuples v n` is equivalent to
$\sum_{k=0}^{n-1} (k + 1) t_k = n$ together with $t_k \le v(k + 1)$ for all $k$. -/
@[simp, grind =]
theorem mem_boundedMultiplicityTuples {v : ℕ → ℕ} {n : ℕ} {t : Fin n → ℕ} :
    t ∈ boundedMultiplicityTuples v n ↔
      (∑ k : Fin n, (k.val + 1) * t k = n) ∧ ∀ k : Fin n, t k ≤ v (k.val + 1) := by
  simp only [boundedMultiplicityTuples_def, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Iic, and_comm]

/-- Every bounded multiplicity tuple for $v$ belongs to `multiplicityTuples n`. -/
theorem boundedMultiplicityTuples_subset_multiplicityTuples (v : ℕ → ℕ) (n : ℕ) :
    boundedMultiplicityTuples v n ⊆ multiplicityTuples n := fun _ ht ↦
  mem_multiplicityTuples.mpr (mem_boundedMultiplicityTuples.mp ht).1

private theorem count_finset_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Multiset β) (b : β) : (∑ a ∈ s, f a).count b = ∑ a ∈ s, (f a).count b :=
  map_sum (Multiset.countAddMonoidHom b) f s

private theorem sum_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ a ∈ s, f a).sum = ∑ a ∈ s, (f a).sum := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.sum_add, ih]

private theorem card_finset_sum {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    (∑ a ∈ s, f a).card = ∑ a ∈ s, (f a).card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.card_add, ih]

private theorem parts_eq_sum_replicate_count {n : ℕ} (p : Nat.Partition n) :
    p.parts = ∑ k : Fin n, Multiset.replicate (p.parts.count (k.val + 1)) (k.val + 1) := by
  refine Multiset.ext.mpr fun m ↦ ?_; rw [count_finset_sum]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.Partition.count_parts_zero]; symm
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Multiset.count_replicate]
  · by_cases hmn : m ≤ n
    · let k₀ : Fin n := ⟨m - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · rw [show k₀.val + 1 = m from Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0),
          Multiset.count_replicate_self]
      · intro k _ hne; rw [Multiset.count_replicate, ite_eq_right]
        intro heq; exact hne (Fin.ext (by dsimp [k₀]; omega))
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    · have hnotMem : m ∉ p.parts := fun hm ↦
        hmn ((Multiset.le_sum_of_mem hm).trans p.parts_sum.le)
      rw [Multiset.count_eq_zero_of_notMem hnotMem]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by rw [Multiset.count_replicate, ite_eq_right (by omega)]

/-- Canonical bijection between partitions of $n$ and `multiplicityTuples n`, sending $p$ to
$k \mapsto \mathrm{count}_{k+1}(p)$ and reconstructing $\sum_{k=0}^{n-1} (k + 1)^{t_k}$. -/
def partitionMultiplicityEquiv (n : ℕ) :
    Nat.Partition n ≃ {t : Fin n → ℕ // t ∈ multiplicityTuples n} where
  toFun p := ⟨fun k ↦ p.parts.count (k.val + 1), mem_multiplicityTuples.mpr <| by
    have h := congrArg Multiset.sum (parts_eq_sum_replicate_count p)
    rw [p.parts_sum, sum_finset_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h.symm
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]⟩
  invFun t := ⟨∑ k : Fin n, Multiset.replicate (t.val k) (k.val + 1),
    fun {a} ha ↦ by
      rcases eq_or_ne a 0 with rfl | ha0
      · exfalso
        have hcnt : 0 < (∑ k : Fin n, Multiset.replicate (t.val k) (k.val + 1)).count 0 :=
          Multiset.count_pos.mpr ha
        rw [count_finset_sum, Finset.sum_eq_zero fun k _ ↦ by
          simp [Multiset.count_replicate]] at hcnt
        exact lt_irrefl 0 hcnt
      · exact Nat.pos_of_ne_zero ha0,
    by
      rw [sum_finset_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (mem_multiplicityTuples.mp t.property)
      rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]⟩
  left_inv p := by exact Nat.Partition.ext (parts_eq_sum_replicate_count p).symm
  right_inv t := by
    refine Subtype.ext (funext fun k₀ ↦ ?_); dsimp only
    rw [count_finset_sum, Finset.sum_eq_single k₀]
    · exact Multiset.count_replicate_self _ _
    · intro k _ hne; rw [Multiset.count_replicate, ite_eq_right]
      intro heq; exact hne (Fin.ext (Nat.succ.inj heq))
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot

/-- Evaluating `partitionMultiplicityEquiv` at index $k$ yields the multiplicity of $k + 1$. -/
@[simp, grind =]
theorem partitionMultiplicityEquiv_apply (n : ℕ) (p : Nat.Partition n) (k : Fin n) :
    (partitionMultiplicityEquiv n p).val k = p.parts.count (k.val + 1) := by
  unfold partitionMultiplicityEquiv; rfl

/-- Parts of `(partitionMultiplicityEquiv n).symm t` as a sum of replicated parts. -/
@[simp]
theorem partitionMultiplicityEquiv_symm_apply_parts (n : ℕ)
    (t : {t : Fin n → ℕ // t ∈ multiplicityTuples n}) :
    ((partitionMultiplicityEquiv n).symm t).parts =
      ∑ k : Fin n, Multiset.replicate (t.val k) (k.val + 1) := by
  unfold partitionMultiplicityEquiv; rfl

/-- Count of $k + 1$ in `(partitionMultiplicityEquiv n).symm t`. -/
theorem count_partitionMultiplicityEquiv_symm (n : ℕ)
    (t : {t : Fin n → ℕ // t ∈ multiplicityTuples n}) (k : Fin n) :
    ((partitionMultiplicityEquiv n).symm t).parts.count (k.val + 1) = t.val k :=
  congrFun (congrArg Subtype.val ((partitionMultiplicityEquiv n).right_inv t)) k

/-- Part-count identity $\sum_{k=1}^n t_k = |\lambda|$ for a partition $\lambda$ of $n$. -/
theorem sum_partitionMultiplicityEquiv {n : ℕ} (p : Nat.Partition n) :
    ∑ k : Fin n, (partitionMultiplicityEquiv n p).val k = p.parts.card := by
  have h := congrArg Multiset.card (parts_eq_sum_replicate_count p)
  rw [card_finset_sum] at h
  exact Eq.trans (Finset.sum_congr rfl fun k _ ↦ (Multiset.card_replicate _ _).symm) h.symm

end Nat.Partition

namespace Combinatorics

/-- The binomial-weighted partition sum
$\sum_{t_1 + 2 t_2 + \dots + n t_n = n,\, t_k \le v(k)} \prod_{k=1}^n \binom{v(k)}{t_k}$. -/
@[expose]
def binomialPartitionSum (v : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ t ∈ Nat.Partition.boundedMultiplicityTuples v n, ∏ k : Fin n, (v (k.val + 1)).choose (t k)

/-- Definitional unfolding of `Combinatorics.binomialPartitionSum`. -/
theorem binomialPartitionSum_def (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ t ∈ Nat.Partition.boundedMultiplicityTuples v n,
        ∏ k : Fin n, (v (k.val + 1)).choose (t k) := rfl

/-- Base case: `binomialPartitionSum v 0 = 1` for every weight sequence $v$. -/
@[simp]
theorem binomialPartitionSum_zero (v : ℕ → ℕ) : binomialPartitionSum v 0 = 1 := by
  rw [binomialPartitionSum_def, show Nat.Partition.boundedMultiplicityTuples v 0 = {default} by
    ext t; simp [Subsingleton.elim t default], Finset.sum_singleton, Finset.univ_eq_empty,
    Finset.prod_empty]

/-- Unbounded multiplicity-tuple form of `binomialPartitionSum`, since $\binom{v(k)}{t_k} = 0$
whenever $t_k > v(k)$. -/
theorem binomialPartitionSum_eq_sum_multiplicityTuples (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ t ∈ Nat.Partition.multiplicityTuples n, ∏ k : Fin n, (v (k.val + 1)).choose (t k) := by
  rw [binomialPartitionSum_def]
  refine Finset.sum_subset (Nat.Partition.boundedMultiplicityTuples_subset_multiplicityTuples v n)
    fun t ht hnot ↦ ?_
  rw [Nat.Partition.mem_multiplicityTuples] at ht
  simp only [Nat.Partition.mem_boundedMultiplicityTuples, ht, true_and] at hnot
  push Not at hnot; obtain ⟨k, hk⟩ := hnot
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Nat.choose_eq_zero_of_lt hk)

private theorem prod_fin_eq_prod_Icc {M : Type*} [CommMonoid M] (n : ℕ) (g : ℕ → M) :
    (∏ k : Fin n, g (k.val + 1)) = ∏ k ∈ Finset.Icc 1 n, g k := by
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ g (k + 1)) n]
  refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢; omega
  · intro b hb; simp only [Finset.mem_range, Finset.mem_Icc] at hb ⊢; omega
  · intro _ _; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; omega
  · intro _ _; rfl

/-- Partition-indexed form of `binomialPartitionSum` summing over all partitions of $n$. -/
theorem binomialPartitionSum_eq_sum_partitions (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ p : Nat.Partition n, ∏ k ∈ Finset.Icc 1 n, (v k).choose (p.parts.count k) := by
  rw [binomialPartitionSum_eq_sum_multiplicityTuples,
    ← Finset.sum_coe_sort (Nat.Partition.multiplicityTuples n),
    ← (Nat.Partition.partitionMultiplicityEquiv n).sum_comp]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  simp only [Nat.Partition.partitionMultiplicityEquiv_apply]
  exact prod_fin_eq_prod_Icc n fun k ↦ (v k).choose (p.parts.count k)

/-- Filtered partition-indexed form of `binomialPartitionSum`, summing over partitions of $n$ in
which each part $k \in \{1, \dots, n\}$ has multiplicity at most $v(k)$. -/
theorem binomialPartitionSum_eq_sum_filter_partitions (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ ∀ k ∈ Finset.Icc 1 n, p.parts.count k ≤ v k),
        ∏ k ∈ Finset.Icc 1 n, (v k).choose (p.parts.count k) := by
  rw [binomialPartitionSum_eq_sum_partitions]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  push Not at hnot; obtain ⟨k, hk_mem, hk_lt⟩ := hnot
  exact Finset.prod_eq_zero hk_mem (Nat.choose_eq_zero_of_lt hk_lt)

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) : HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, tendsto_pure] at hd

private theorem one_add_pow_eq_sum_choose {S : Type*} [CommSemiring S] (a : S) (m : ℕ) :
    (1 + a) ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : S) * a ^ j := by
  rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]

/-- Formal infinite product identity
$\prod_{k=0}^{\infty} (1 + X^{k+1})^{v(k+1)} =
\sum_{n=0}^{\infty} \mathrm{binomialPartitionSum}(v, n) X^n$ in `R⟦X⟧` equipped with
`PowerSeries.WithPiTopology` over any commutative semiring $R$. -/
theorem hasProd_one_add_X_pow_binomial (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (v : ℕ → ℕ) :
    HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (binomialPartitionSum v n : R)) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i c ↦ ((v i).choose c : R)
  have hgf := Nat.Partition.hasProd_genFun w
  have hfac : (fun i : ℕ ↦ 1 + ∑' j : ℕ, w (i + 1) (j + 1) •
      (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
      fun k : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ v (k + 1) := by
    funext k
    rw [tsum_eq_sum (s := Finset.range (v (k + 1))) fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp [w, Nat.choose_eq_zero_of_lt (by omega : v (k + 1) < j + 1)]]
    rw [one_add_pow_eq_sum_choose ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) (v (k + 1)),
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_comm (1 : R⟦X⟧)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, PowerSeries.smul_eq_C_mul, map_natCast]
  have hser : Nat.Partition.genFun w =
      PowerSeries.mk fun n ↦ (binomialPartitionSum v n : R) := by
    ext n; rw [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk,
      binomialPartitionSum_eq_sum_partitions, Nat.cast_sum]
    refine Fintype.sum_congr _ _ fun p ↦ ?_
    rw [Finsupp.prod, Multiset.toFinsupp_support, Nat.cast_prod]
    refine Finset.prod_subset (fun i hi ↦ ?_) (fun i _ hnot ↦ ?_)
    · rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, (Multiset.le_sum_of_mem hi).trans p.parts_sum.le⟩
    · rw [Multiset.mem_toFinset] at hnot; simp [w, Multiset.count_eq_zero_of_notMem hnot]
  rw [hfac, hser] at hgf; exact eventually_coeff_of_hasProd_discrete hgf d

private def truncWeight (v : ℕ → ℕ) (N k : ℕ) : ℕ := if k ≤ N then v k else 0

private def truncMaxDeg (v : ℕ → ℕ) (N : ℕ) : ℕ := ∑ m ∈ Finset.range N, (m + 1) * v (m + 1)

private theorem binomialPartitionSum_truncWeight_eq_of_le (v : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    binomialPartitionSum (truncWeight v N) n = binomialPartitionSum v n := by
  rw [binomialPartitionSum_eq_sum_partitions, binomialPartitionSum_eq_sum_partitions]
  refine Fintype.sum_congr _ _ fun p ↦ Finset.prod_congr rfl fun k hk ↦ ?_
  simp [truncWeight, (Finset.mem_Icc.mp hk).2.trans hn]

private theorem binomialPartitionSum_truncWeight_le (v : ℕ → ℕ) (N n : ℕ) :
    binomialPartitionSum (truncWeight v N) n ≤ binomialPartitionSum v n := by
  rw [binomialPartitionSum_eq_sum_partitions, binomialPartitionSum_eq_sum_partitions]
  refine Finset.sum_le_sum fun p _ ↦ Finset.prod_le_prod fun k _ ↦ Nat.choose_le_choose _ ?_
  dsimp only [truncWeight]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

private theorem binomialPartitionSum_truncWeight_eq_zero_of_gt (v : ℕ → ℕ) {N n : ℕ}
    (hn : truncMaxDeg v N < n) : binomialPartitionSum (truncWeight v N) n = 0 := by
  rw [binomialPartitionSum_def]; refine Finset.sum_eq_zero fun t ht ↦ ?_; exfalso
  obtain ⟨_, hbound⟩ := Nat.Partition.mem_boundedMultiplicityTuples.mp ht
  have hle : ∑ k : Fin n, (k.val + 1) * t k ≤ truncMaxDeg v N := by
    have hsplit : ∀ k : ℕ, (if h : k < n then (k + 1) * t ⟨k, h⟩ else 0) ≤
        if k < N then (k + 1) * v (k + 1) else 0 := fun k ↦ by
      split_ifs with hkn hkN hkN
      · have htk := hbound ⟨k, hkn⟩; dsimp only [truncWeight] at htk
        rw [ite_eq_left (by omega : k + 1 ≤ N)] at htk; exact Nat.mul_le_mul_left (k + 1) htk
      · have htk := hbound ⟨k, hkn⟩; dsimp only [truncWeight] at htk
        rw [ite_eq_right (by omega : ¬ k + 1 ≤ N)] at htk; simp [Nat.le_zero.mp htk]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    calc ∑ k : Fin n, (k.val + 1) * t k
        = ∑ k ∈ Finset.range n, if h : k < n then (k + 1) * t ⟨k, h⟩ else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
      _ ≤ ∑ k ∈ Finset.range (max n N), if h : k < n then (k + 1) * t ⟨k, h⟩ else 0 :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left n N))
      _ ≤ ∑ k ∈ Finset.range (max n N), if k < N then (k + 1) * v (k + 1) else 0 :=
            Finset.sum_le_sum fun k _ ↦ hsplit k
      _ = ∑ k ∈ Finset.range N, if k < N then (k + 1) * v (k + 1) else 0 :=
            (Finset.sum_subset (Finset.range_mono (le_max_right n N)) fun k _ hkN ↦
              ite_eq_right (Finset.mem_range.not.mp hkN)).symm
      _ = truncMaxDeg v N := Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
  omega

private theorem coe_poly_pow {S : Type*} [CommSemiring S] (f : Polynomial S) (m : ℕ) :
    ((f ^ m : Polynomial S) : S⟦X⟧) = (f : S⟦X⟧) ^ m := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, Polynomial.coe_mul, ih, pow_succ]

private theorem coe_poly_prod_range {S : Type*} [CommSemiring S] (f : ℕ → Polynomial S) (N : ℕ) :
    ((∏ k ∈ Finset.range N, f k : Polynomial S) : S⟦X⟧) = ∏ k ∈ Finset.range N, (f k : S⟦X⟧) := by
  induction N with | zero => simp | succ N ih => simp [Finset.prod_range_succ, ih]

private theorem coe_poly_sum_range {S : Type*} [CommSemiring S] (f : ℕ → Polynomial S) (M : ℕ) :
    ((∑ m ∈ Finset.range M, f m : Polynomial S) : S⟦X⟧) = ∑ m ∈ Finset.range M, (f m : S⟦X⟧) := by
  induction M with | zero => simp | succ M ih => simp [Finset.sum_range_succ, ih]

private theorem prod_range_one_add_pow_eq_sum_truncWeight {S : Type*} [CommSemiring S]
    (v : ℕ → ℕ) (N : ℕ) (q : S) :
    (∏ k ∈ Finset.range N, (1 + q ^ (k + 1)) ^ v (k + 1)) =
      ∑ n ∈ Finset.range (truncMaxDeg v N + 1),
        (binomialPartitionSum (truncWeight v N) n : S) * q ^ n := by
  let P : Polynomial S :=
    ∏ k ∈ Finset.range N, (1 + (Polynomial.X : Polynomial S) ^ (k + 1)) ^ v (k + 1)
  let Q : Polynomial S := ∑ n ∈ Finset.range (truncMaxDeg v N + 1),
    Polynomial.C (binomialPartitionSum (truncWeight v N) n : S) * Polynomial.X ^ n
  suffices hPQ : P = Q by
    have hev := congrArg (Polynomial.evalRingHom q) hPQ; dsimp only [P, Q] at hev
    simpa only [map_prod, map_pow, map_add, map_one, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C] using hev
  refine Polynomial.coe_injective S ?_
  let _ : TopologicalSpace S := ⊥; have _ : DiscreteTopology S := ⟨rfl⟩
  have hhp := hasProd_one_add_X_pow_binomial S (truncWeight v N)
  have hfin : HasProd
      (fun k : ℕ ↦ (1 + (PowerSeries.X : S⟦X⟧) ^ (k + 1)) ^ truncWeight v N (k + 1))
      (∏ k ∈ Finset.range N, (1 + (PowerSeries.X : S⟦X⟧) ^ (k + 1)) ^ v (k + 1)) := by
    have hpeq : (∏ k ∈ Finset.range N,
        (1 + (PowerSeries.X : S⟦X⟧) ^ (k + 1)) ^ truncWeight v N (k + 1)) =
        ∏ k ∈ Finset.range N, (1 + (PowerSeries.X : S⟦X⟧) ^ (k + 1)) ^ v (k + 1) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hklt : k < N := Finset.mem_range.mp hk; simp [truncWeight, show k + 1 ≤ N by omega]
    rw [← hpeq]; exact hasProd_prod_of_ne_finset_one (s := Finset.range N) fun k hk ↦ by
      have hkle : ¬ k < N :=
        Finset.mem_range.not.mp hk; simp [truncWeight, show ¬ k + 1 ≤ N by omega]
  have hP_ps : (P : S⟦X⟧) =
      PowerSeries.mk fun n ↦ (binomialPartitionSum (truncWeight v N) n : S) := by
    have hcast : (P : S⟦X⟧) =
        ∏ k ∈ Finset.range N, (1 + (PowerSeries.X : S⟦X⟧) ^ (k + 1)) ^ v (k + 1) := by
      dsimp only [P]; rw [coe_poly_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [coe_poly_pow, Polynomial.coe_add, Polynomial.coe_one, coe_poly_pow, Polynomial.coe_X]
    rw [hcast]; exact hfin.unique hhp
  have hQ_ps : (Q : S⟦X⟧) = ∑ m ∈ Finset.range (truncMaxDeg v N + 1),
      PowerSeries.C (binomialPartitionSum (truncWeight v N) m : S) * PowerSeries.X ^ m := by
    dsimp only [Q]; rw [coe_poly_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Polynomial.coe_mul, Polynomial.coe_C, coe_poly_pow, Polynomial.coe_X]
  rw [hP_ps, hQ_ps]; ext n; rw [PowerSeries.coeff_mk, map_sum]
  have hterm : ∀ m : ℕ,
      PowerSeries.coeff n (PowerSeries.C (binomialPartitionSum (truncWeight v N) m : S) *
        (PowerSeries.X : S⟦X⟧) ^ m) =
      if m = n then (binomialPartitionSum (truncWeight v N) m : S) else 0 := fun m ↦ by
    rw [PowerSeries.coeff_C_mul_X_pow]; simp [eq_comm]
  simp_rw [hterm]
  by_cases hn : n < truncMaxDeg v N + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right (by rw [Finset.mem_range] at hm; omega),
      binomialPartitionSum_truncWeight_eq_zero_of_gt v (by omega), Nat.cast_zero]

private theorem hasSum_truncWeight {S : Type*} [CommSemiring S] [TopologicalSpace S]
    (v : ℕ → ℕ) (N : ℕ) (q : S) :
    HasSum (fun n : ℕ ↦ (binomialPartitionSum (truncWeight v N) n : S) * q ^ n)
      (∏ k ∈ Finset.range N, (1 + q ^ (k + 1)) ^ v (k + 1)) := by
  rw [prod_range_one_add_pow_eq_sum_truncWeight v N q]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_; rw [Finset.mem_range] at hn
  rw [binomialPartitionSum_truncWeight_eq_zero_of_gt v (by omega), Nat.cast_zero, zero_mul]

private theorem norm_natCast_le_self {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

private theorem exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have hb := Real.exp_bound_div_one_sub_of_interval ht0 (by linarith : t < 1)
  have h2 : 1 / (1 - t) - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, one_div, inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - t)]; nlinarith
  linarith

private theorem summable_real_binomialPartitionSum_mul_pow {v : ℕ → ℕ}
    (hv : HasPolyWeightGrowth v) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (binomialPartitionSum v n : ℝ) * r ^ n) := by
  have hv_sum : Summable (fun k : ℕ ↦ (v (k + 1) : ℝ) * r ^ (k + 1)) :=
    hv.summable_succ_mul_pow (by rwa [abs_of_nonneg hr0])
  refine summable_of_sum_le (c := Real.exp (∑' k : ℕ, (v (k + 1) : ℝ) * r ^ (k + 1)))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) fun s ↦ ?_
  let N := s.sup id; have htrunc := hasSum_truncWeight v N r
  calc ∑ n ∈ s, (binomialPartitionSum v n : ℝ) * r ^ n
      = ∑ n ∈ s, (binomialPartitionSum (truncWeight v N) n : ℝ) * r ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hle : n ≤ N := Finset.le_sup (f := id) hn
          rw [binomialPartitionSum_truncWeight_eq_of_le v hle]
    _ ≤ ∏ k ∈ Finset.range N, (1 + r ^ (k + 1)) ^ v (k + 1) := by
        rw [← htrunc.tsum_eq]
        exact htrunc.summable.sum_le_tsum s fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg hr0 n)
    _ ≤ ∏ k ∈ Finset.range N, Real.exp ((v (k + 1) : ℝ) * r ^ (k + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by positivity) _) fun k _ ↦
          (pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _).trans
            (Real.exp_natCast_mul _ _).symm.le
    _ = Real.exp (∑ k ∈ Finset.range N, (v (k + 1) : ℝ) * r ^ (k + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' k : ℕ, (v (k + 1) : ℝ) * r ^ (k + 1)) :=
        Real.exp_le_exp.mpr (hv_sum.sum_le_tsum (Finset.range N) fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))

section AnalyticEngine
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Unconditional convergence (`Multipliable`) of $\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ on
$\lVert q \rVert < 1$ under `HasPolyWeightGrowth v`. -/
theorem multipliable_one_add_pow_weight {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) : Multipliable fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ v (k + 1) := by
  have ht_sum : Summable (fun k : ℕ ↦ (v (k + 1) : ℝ) * ‖q‖ ^ (k + 1)) :=
    hv.summable_succ_mul_pow (by rwa [abs_of_nonneg (norm_nonneg q)])
  have ht_ev : ∀ᶠ k : ℕ in atTop, (v (k + 1) : ℝ) * ‖q‖ ^ (k + 1) ≤ 1 / 2 :=
    ((tendsto_order.mp ht_sum.tendsto_atTop_zero).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have hnorm_sum : Summable fun k : ℕ ↦ ‖(1 + q ^ (k + 1)) ^ v (k + 1) - 1‖ := by
    refine Summable.of_norm_bounded_eventually_nat (ht_sum.mul_left 2) ?_
    filter_upwards [ht_ev] with k hk
    rw [Real.norm_of_nonneg (norm_nonneg _), show (1 + q ^ (k + 1)) ^ v (k + 1) =
      ∏ _ : Fin (v (k + 1)), (1 + q ^ (k + 1)) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    have hle := Finset.norm_prod_one_add_sub_one_le (Finset.univ : Finset (Fin (v (k + 1))))
      (fun _ ↦ q ^ (k + 1))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_pow] at hle
    exact hle.trans (exp_sub_one_le_two_mul
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _)) hk)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hnorm_sum

/-- Unconditional convergence of $\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$ on
$\lVert q \rVert < 1$. -/
theorem multipliable_pnat_one_add_pow_weight {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) : Multipliable fun n : ℕ+ ↦ (1 + q ^ (n : ℕ)) ^ v n :=
  (multipliable_pnat_iff_multipliable_succ (f := fun n : ℕ ↦ (1 + q ^ n) ^ v n)).mpr
    (multipliable_one_add_pow_weight hv hq)

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem summable_norm_binomialPartitionSum_mul_pow {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ ‖(binomialPartitionSum v n : 𝕜) * q ^ n‖ :=
  (summable_real_binomialPartitionSum_mul_pow hv (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_natCast_le_self _) (pow_nonneg (norm_nonneg q) n)

/-- Summability of $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem summable_binomialPartitionSum_mul_pow {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ (binomialPartitionSum v n : 𝕜) * q ^ n :=
  (summable_norm_binomialPartitionSum_mul_pow hv hq).of_norm

/-- Unconditional `HasProd` identity equating $\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ to
$\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n$ on $\lVert q \rVert < 1$. -/
theorem hasProd_binomialPartitionSum {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ v (k + 1))
      (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n) := by
  rw [(multipliable_one_add_pow_weight hv hq).hasProd_iff_tendsto_nat]
  have hbound := summable_real_binomialPartitionSum_mul_pow hv (norm_nonneg q) hq
  have htend : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, (binomialPartitionSum (truncWeight v N) n : 𝕜) * q ^ n)
      atTop (𝓝 (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop n] with N hN
      rw [binomialPartitionSum_truncWeight_eq_of_le v hN]
    · intro N n; rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((norm_natCast_le_self _).trans
        (Nat.cast_le.mpr (binomialPartitionSum_truncWeight_le v N n)))
          (pow_nonneg (norm_nonneg q) n)
  exact htend.congr fun N ↦ (hasSum_truncWeight v N q).tsum_eq

/-- `HasSum` identity $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n =
\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ on $\lVert q \rVert < 1$. -/
theorem hasSum_binomialPartitionSum_eq_tprod {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (binomialPartitionSum v n : 𝕜) * q ^ n)
      (∏' k : ℕ, (1 + q ^ (k + 1)) ^ v (k + 1)) := by
  rw [(hasProd_binomialPartitionSum hv hq).tprod_eq]
  exact (summable_binomialPartitionSum_mul_pow hv hq).hasSum

/-- Analytic equality $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n =
\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ on $\lVert q \rVert < 1$. -/
theorem tsum_binomialPartitionSum_eq_tprod {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n) =
      ∏' k, (1 + q ^ (k + 1)) ^ v (k + 1) := (hasSum_binomialPartitionSum_eq_tprod hv hq).tsum_eq

/-- Analytic equality $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n =
\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$ on $\lVert q \rVert < 1$. -/
theorem tsum_binomialPartitionSum_eq_tprod_pnat {v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n) = ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n := by
  rw [tsum_binomialPartitionSum_eq_tprod hv hq,
    tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ (1 + q ^ n) ^ v n)]

/-- Binomial expansion inside the $\mathbb{N}_+$ infinite product:
$\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)} =
\prod_{n \in \mathbb{N}_+} (\sum_{j=0}^{v(n)} \binom{v(n)}{j} q^{j n})$. -/
theorem tprod_pnat_one_add_pow_eq_tprod_sum_choose {S : Type*} [CommSemiring S]
    [TopologicalSpace S] (v : ℕ → ℕ) (q : S) :
    (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n) =
      ∏' n : ℕ+, (∑ j ∈ Finset.range (v n + 1), ((v n).choose j : S) * q ^ (j * (n : ℕ))) :=
  tprod_congr fun n ↦ by
    rw [one_add_pow_eq_sum_choose]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul']

/-- Cauchy-multiplied multiplicity-tuple series expansion of `binomialPartitionSum`. -/
theorem tsum_binomialPartitionSum_eq_tsum_multiplicityTuples {S : Type*} [CommSemiring S]
    [TopologicalSpace S] (v : ℕ → ℕ) (q : S) :
    (∑' n : ℕ, (binomialPartitionSum v n : S) * q ^ n) =
      ∑' n : ℕ, q ^ n *
        ∑ t ∈ Nat.Partition.multiplicityTuples n, ∏ j : Fin n, ((v (j.val + 1)).choose (t j) : S) :=
  tsum_congr fun n ↦ by
    rw [binomialPartitionSum_eq_sum_multiplicityTuples, Nat.cast_sum, mul_comm]
    exact congrArg (q ^ n * ·) (Finset.sum_congr rfl fun t _ ↦ Nat.cast_prod _ _)

/-- Coefficient extraction from $\mathbb{Z}\llbracket X \rrbracket$: if
$\prod_{k=0}^\infty (1 + X^{k+1})^{v(k+1)} = \sum_{n=0}^\infty c(n) X^n$, then
$c(n) = \mathrm{binomialPartitionSum}(v, n)$. -/
theorem eq_binomialPartitionSum_of_hasProd_int {c v : ℕ → ℕ}
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) (n : ℕ) : c n = binomialPartitionSum v n := by
  have hc := congrArg (PowerSeries.coeff n) (h.unique (hasProd_one_add_X_pow_binomial ℤ v))
  simpa only [PowerSeries.coeff_mk, Nat.cast_inj] using hc

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty c(n) q^n$ transferred from `ℤ⟦X⟧`. -/
theorem summable_norm_of_hasProd_int {c v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(c n : 𝕜) * q ^ n‖ :=
  (summable_norm_binomialPartitionSum_mul_pow (𝕜 := 𝕜) hv hq).congr fun n ↦ by
    rw [eq_binomialPartitionSum_of_hasProd_int h n]

/-- Summability of $\sum_{n=0}^\infty c(n) q^n$ transferred from `ℤ⟦X⟧`. -/
theorem summable_of_hasProd_int {c v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (c n : 𝕜) * q ^ n := (summable_norm_of_hasProd_int hv h hq).of_norm

/-- `HasSum` identity $\sum_{n=0}^\infty c(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$
transferred from $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem hasSum_pnat_of_hasProd_int {c v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (c n : 𝕜) * q ^ n) (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n) := by
  rw [tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ (1 + q ^ n) ^ v n)]
  exact (hasSum_binomialPartitionSum_eq_tprod hv hq).congr_fun fun n ↦ by
    rw [eq_binomialPartitionSum_of_hasProd_int h n]

/-- Analytic equality $\sum_{n=0}^\infty c(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$
transferred from $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem tsum_eq_tprod_pnat_of_hasProd_int {c v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (c n : 𝕜) * q ^ n) = ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n :=
  (hasSum_pnat_of_hasProd_int hv h hq).tsum_eq

/-- Analytic equality $\sum_{n=0}^\infty c(n) q^n = \prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$
transferred from $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem tsum_eq_tprod_of_hasProd_int {c v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (c n : 𝕜) * q ^ n) = ∏' k : ℕ, (1 + q ^ (k + 1)) ^ v (k + 1) := by
  rw [tsum_eq_tprod_pnat_of_hasProd_int hv h hq,
    tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ (1 + q ^ n) ^ v n)]

end AnalyticEngine

/-! ### Concrete Evaluations and Non-Degeneracy Witnesses -/

/-- For the zero weight sequence $v \equiv 0$, `binomialPartitionSum (fun _ ↦ 0) n` equals `1` at
`n = 0` and `0` for `n > 0`. -/
theorem binomialPartitionSum_const_zero (n : ℕ) :
    binomialPartitionSum (fun _ ↦ 0) n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, binomialPartitionSum_def]
    refine Finset.sum_eq_zero fun t ht ↦ ?_; exfalso
    obtain ⟨_, hbound⟩ := Nat.Partition.mem_boundedMultiplicityTuples.mp ht
    have hz : ∑ k : Fin n, (k.val + 1) * t k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Nat.le_zero.mp (hbound k)]
    omega

/-- For the constant-one weight sequence $v \equiv 1$, `binomialPartitionSum (fun _ ↦ 1) n` counts
partitions of $n$ into distinct parts (`p.parts.Nodup`). -/
theorem binomialPartitionSum_const_one (n : ℕ) :
    binomialPartitionSum (fun _ ↦ 1) n =
      ((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦ p.parts.Nodup).card := by
  rw [binomialPartitionSum_eq_sum_filter_partitions, Finset.card_eq_sum_ones]
  refine Finset.sum_bij (fun p _ ↦ p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ h) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.nodup_iff_count_le_one] at hp ⊢
    intro k
    by_cases hk1 : 1 ≤ k
    · by_cases hkn : k ≤ n
      · exact hp k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
      · have hnot : k ∉ p.parts := fun hmem ↦
          hkn ((Multiset.le_sum_of_mem hmem).trans p.parts_sum.le)
        simp [Multiset.count_eq_zero_of_notMem hnot]
    · have hk0 : k = 0 := by omega
      subst hk0; simp [Nat.Partition.count_parts_zero]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.nodup_iff_count_le_one] at hp ⊢
    exact ⟨p, fun k _ ↦ hp k, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.prod_eq_one fun k hk ↦ by
      have hle := hp k hk; interval_cases (p.parts.count k) <;> simp

/-- Non-degeneracy and strict-filtering witness: for $v(k) = k - 1$ and $n = 2$, $(0, 1)$ belongs to
`boundedMultiplicityTuples v 2`, whereas $(2, 0)$ belongs to `multiplicityTuples 2` but not to
`boundedMultiplicityTuples v 2`. -/
theorem exists_mem_boundedMultiplicityTuples_and_not :
    ∃ (v : ℕ → ℕ) (n : ℕ) (t₁ t₂ : Fin n → ℕ),
      t₁ ∈ Nat.Partition.boundedMultiplicityTuples v n ∧
      t₂ ∈ Nat.Partition.multiplicityTuples n ∧
      t₂ ∉ Nat.Partition.boundedMultiplicityTuples v n := by
  refine ⟨fun k ↦ k - 1, 2, fun i : Fin 2 ↦ if i.val = 0 then 0 else 1,
    fun i : Fin 2 ↦ if i.val = 0 then 2 else 0, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

end Combinatorics
