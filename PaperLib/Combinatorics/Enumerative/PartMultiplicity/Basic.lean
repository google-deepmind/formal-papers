module

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

/-!
# Part-Multiplicity Products and Sums on Integer Partitions

This module develops the combinatorial foundation of part-multiplicity products and
distinct-part-size weighted partition sums on `Nat.Partition n`:

- **Part-multiplicity product (`PaperLib.Nat.Partition.partMultProd`)**:
  Defines the product $\prod_{s \in \mathrm{supp}(p)} m_p(s)$ of the multiplicities of the distinct
  part sizes occurring in an integer partition `p`, proves positivity, congruence under equality of
  part multisets, characterization of unit multiplicity product via `Nat.Partition.distincts`, and
  evaluations on `Nat.Partition.indiscrete` and `TauCeti.Nat.Partition.ones`.
- **Subset-restricted, unfiltered, and odd part-multiplicity sums**:
  Defines `PaperLib.Nat.Partition.partMultSumOn`, `PaperLib.Nat.Partition.partMultSum`, and
  `PaperLib.Nat.Partition.oddPartMultSum` summing `partMultProd` over partitions of `n` with `k`
  distinct part sizes, proves monotonicity and boundary evaluations at `k = 0`, `n = 0`, and
  `S = ∅`.
- **Strict-chain bijection, polynomial bounds, and dynamic-programming evaluation**:
  Establishes the canonical equivalence `PaperLib.Nat.Partition.strictChainDecompEquiv` between
  subset-restricted partitions with `k` distinct part sizes and pairs `(s, m)` of a strictly
  increasing part-size tuple `s : Fin k → ℕ` and positive multiplicity tuple `m : Fin k → ℕ` with
  `∑ i, m i * s i = n`, derives finite strict-chain summation formulas, proves the uniform
  polynomial growth bound `(n + 1) ^ (3 * k)`, and constructs fast pure-`Nat` dynamic-programming
  evaluators `PaperLib.Nat.Partition.partMultSumCompute` and
  `PaperLib.Nat.Partition.oddPartMultSumCompute`.
- **Triangular and square thresholds, divisor sums, and separation witnesses**:
  Proves vanishing below $k(k+1)/2$ (respectively $k^2$ for odd parts), diagonal evaluation `= 1`,
  positivity above the threshold, exact `k = 1` divisor-sum formulas via
  `ArithmeticFunction.sigma 1`, and concrete separation witnesses.

## Main declarations

- `PaperLib.Nat.Partition.partMultProd`, `PaperLib.Nat.Partition.partMultProd_def`,
  `PaperLib.Nat.Partition.partMultProd_eq_prod_count`, `PaperLib.Nat.Partition.partMultProd_congr`,
  `PaperLib.Nat.Partition.partMultProd_zero`, `PaperLib.Nat.Partition.partMultProd_pos`,
  `PaperLib.Nat.Partition.one_le_partMultProd`,
  `PaperLib.Nat.Partition.partMultProd_eq_one_iff_mem_distincts`,
  `PaperLib.Nat.Partition.partMultProd_indiscrete`, `PaperLib.Nat.Partition.partMultProd_ones`:
  product of part multiplicities of a partition and its characterization.
- `PaperLib.Nat.Partition.partMultSumOn`, `PaperLib.Nat.Partition.partMultSumOn_def`,
  `PaperLib.Nat.Partition.partMultSumOn_congr`, `PaperLib.Nat.Partition.partMultSumOn_mono`,
  `PaperLib.Nat.Partition.partMultSumOn_empty`, `PaperLib.Nat.Partition.partMultSum`,
  `PaperLib.Nat.Partition.partMultSum_def`,
  `PaperLib.Nat.Partition.partMultSum_eq_partMultSumOn_univ`,
  `PaperLib.Nat.Partition.oddPartMultSum`, `PaperLib.Nat.Partition.oddPartMultSum_def`,
  `PaperLib.Nat.Partition.oddPartMultSum_eq_partMultSumOn_odd`,
  `PaperLib.Nat.Partition.oddPartMultSum_le_partMultSum`: subset-restricted, unfiltered, and odd
  part-multiplicity sums.
- `PaperLib.Nat.Partition.strictChainDecompEquiv`,
  `PaperLib.Nat.Partition.strictChainDecompEquiv_snd_prod`,
  `PaperLib.Nat.Partition.strictChains`, `PaperLib.Nat.Partition.mem_strictChains`,
  `PaperLib.Nat.Partition.partMultSum_eq_sum_strictChains`,
  `PaperLib.Nat.Partition.oddPartMultSum_eq_sum_strictChains`,
  `PaperLib.Nat.Partition.partMultSumOn_le_pow`, `PaperLib.Nat.Partition.partMultSum_le_pow`,
  `PaperLib.Nat.Partition.oddPartMultSum_le_pow`, `PaperLib.Nat.Partition.partMultSumCompute`,
  `PaperLib.Nat.Partition.partMultSumCompute_def`, `PaperLib.Nat.Partition.partMultSumCompute_eq`,
  `PaperLib.Nat.Partition.oddPartMultSumCompute`,
  `PaperLib.Nat.Partition.oddPartMultSumCompute_def`,
  `PaperLib.Nat.Partition.oddPartMultSumCompute_eq`: strict-chain decomposition, polynomial growth
  bounds, and dynamic-programming evaluators.
- `PaperLib.Nat.Partition.partMultSum_eq_zero_of_lt_tri`, `PaperLib.Nat.Partition.partMultSum_tri`,
  `PaperLib.Nat.Partition.one_le_partMultSum_of_tri_le`,
  `PaperLib.Nat.Partition.oddPartMultSum_eq_zero_of_lt_sq`,
  `PaperLib.Nat.Partition.oddPartMultSum_sq`,
  `PaperLib.Nat.Partition.one_le_oddPartMultSum_sq_add_two_mul`,
  `PaperLib.Nat.Partition.partMultSum_one`, `PaperLib.Nat.Partition.oddPartMultSum_one`,
  `PaperLib.Nat.Partition.exists_partMultProd_eq_one_and_gt_one`,
  `PaperLib.Nat.Partition.partMultSum_two_four_ne_oddPartMultSum_two_four`: vanishing thresholds,
  diagonal and positivity properties, `k = 1` divisor sums, and concrete witnesses.

## References

* Ken Ono, Ajit Singh, *Remarks on MacMahon's q-series*, arXiv:2402.08783 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Nat (Partition)
open Nat.Partition
open scoped Finset

namespace PaperLib.Nat.Partition

/-! ### Section 1: Part-Multiplicity Product -/

/-- The product of the multiplicities of the distinct part sizes occurring in an integer
partition `p`, equal to `1` on the empty partition of `0`. -/
def partMultProd {n : ℕ} (p : n.Partition) : ℕ :=
  ∏ s ∈ p.parts.toFinset, TauCeti.partMultiplicity p s

/-- Definitional unfolding of `PaperLib.Nat.Partition.partMultProd`. -/
theorem partMultProd_def {n : ℕ} (p : n.Partition) :
    partMultProd p = ∏ s ∈ p.parts.toFinset, TauCeti.partMultiplicity p s := by
  rfl

/-- `PaperLib.Nat.Partition.partMultProd` expressed directly via `Multiset.count` on `p.parts`. -/
theorem partMultProd_eq_prod_count {n : ℕ} (p : n.Partition) :
    partMultProd p = ∏ s ∈ p.parts.toFinset, p.parts.count s := by
  simp [partMultProd_def]

/-- Part-multiplicity products agree whenever the underlying multisets of parts agree. -/
theorem partMultProd_congr {m n : ℕ} {p : m.Partition} {q : n.Partition}
    (h : p.parts = q.parts) : partMultProd p = partMultProd q := by
  simp only [partMultProd_eq_prod_count, h]

@[simp, grind =]
theorem partMultProd_zero (p : (0 : ℕ).Partition) : partMultProd p = 1 := by
  simp [partMultProd_eq_prod_count]

/-- Every integer partition has strictly positive part-multiplicity product. -/
theorem partMultProd_pos {n : ℕ} (p : n.Partition) : 0 < partMultProd p := by
  rw [partMultProd_eq_prod_count]
  exact Finset.prod_pos fun s hs ↦ Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hs)

/-- Every integer partition has part-multiplicity product at least `1`. -/
theorem one_le_partMultProd {n : ℕ} (p : n.Partition) : 1 ≤ partMultProd p :=
  partMultProd_pos p

/-- A partition has part-multiplicity product equal to `1` if and only if all of its parts are
pairwise distinct. -/
@[simp, grind =]
theorem partMultProd_eq_one_iff_mem_distincts {n : ℕ} {p : n.Partition} :
    partMultProd p = 1 ↔ p ∈ distincts n := by
  rw [partMultProd_eq_prod_count, Finset.prod_eq_one_iff, distincts, Finset.mem_filter,
    Multiset.nodup_iff_count_le_one]
  simp only [Finset.mem_univ, true_and, Multiset.mem_toFinset]
  refine ⟨fun h s ↦ ?_, fun h s hs ↦ ?_⟩
  · by_cases hs : s ∈ p.parts
    · exact (h s hs).le
    · simp [Multiset.count_eq_zero_of_notMem hs]
  · have hpos := Multiset.count_pos.mpr hs
    have hle := h s
    omega

@[simp, grind =]
theorem partMultProd_indiscrete (n : ℕ) : partMultProd (indiscrete n) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact partMultProd_zero _
  · rw [partMultProd_eq_prod_count, indiscrete_parts hn.ne']
    simp

/-- The partition of a positive integer `n` into `n` parts equal to `1` has part-multiplicity
product `n`. -/
theorem partMultProd_ones {n : ℕ} (hn : 0 < n) :
    partMultProd (TauCeti.Nat.Partition.ones n) = n := by
  rw [partMultProd_eq_prod_count, TauCeti.Nat.Partition.ones_parts]
  have hfin : (Multiset.replicate n 1).toFinset = {1} := by ext s; simp [hn.ne']
  rw [hfin, Finset.prod_singleton, Multiset.count_replicate_self]

/-! ### Section 2: Subset-Restricted, Unfiltered, and Odd Part-Multiplicity Sums -/

/-- Sum of `PaperLib.Nat.Partition.partMultProd` over all partitions of `n` having `k` distinct
part sizes all belonging to `S`. -/
noncomputable def partMultSumOn (S : Set ℕ) (k n : ℕ) : ℕ := by
  classical
  exact ∑ p ∈ (distinctPartSizes n k).filter (fun p ↦ ∀ s ∈ p.parts, s ∈ S), partMultProd p

/-- Definitional unfolding of `PaperLib.Nat.Partition.partMultSumOn`. -/
theorem partMultSumOn_def (S : Set ℕ) (k n : ℕ) :
    partMultSumOn S k n = by
      classical
      exact ∑ p ∈ (distinctPartSizes n k).filter (fun p ↦ ∀ s ∈ p.parts, s ∈ S),
        partMultProd p := by
  rfl

private theorem partMultSumOn_eq_sum_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (k n : ℕ) :
    partMultSumOn S k n =
      ∑ p ∈ (distinctPartSizes n k).filter (fun p ↦ ∀ s ∈ p.parts, s ∈ S), partMultProd p := by
  rw [partMultSumOn_def]
  congr 1
  exact congrArg
    (fun h ↦ @Finset.filter _ (fun p : n.Partition ↦ ∀ s ∈ p.parts, s ∈ S) h
      (distinctPartSizes n k))
    (Subsingleton.elim _ _)

/-- Since all parts of a partition are positive, `PaperLib.Nat.Partition.partMultSumOn` depends
only on the intersection `S ∩ {s | 1 ≤ s}`. -/
theorem partMultSumOn_congr {S T : Set ℕ}
    (h : S ∩ {s | 1 ≤ s} = T ∩ {s | 1 ≤ s}) (k n : ℕ) :
    partMultSumOn S k n = partMultSumOn T k n := by
  classical
  rw [partMultSumOn_eq_sum_filter, partMultSumOn_eq_sum_filter]
  congr 1
  refine Finset.filter_congr fun p _ ↦ forall₂_congr fun s hs ↦ ?_
  have hs1 : 1 ≤ s := p.parts_pos hs
  have hmem := Set.ext_iff.mp h s
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hs1, and_true] at hmem
  exact hmem

/-- Monotonicity of `PaperLib.Nat.Partition.partMultSumOn` with respect to the allowed part-size
set. -/
theorem partMultSumOn_mono {S T : Set ℕ} (h : S ⊆ T) (k n : ℕ) :
    partMultSumOn S k n ≤ partMultSumOn T k n := by
  classical
  rw [partMultSumOn_eq_sum_filter, partMultSumOn_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, fun s hs ↦ h (hp.2 s hs)⟩

@[simp, grind =]
theorem partMultSumOn_zero_zero (S : Set ℕ) : partMultSumOn S 0 0 = 1 := by
  classical
  rw [partMultSumOn_eq_sum_filter]
  have hf : (distinctPartSizes 0 0).filter (fun p ↦ ∀ s ∈ p.parts, s ∈ S) = {default} := by
    ext p
    rw [Finset.mem_filter, mem_distinctPartSizes, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim p default,
      fun hp ↦ hp ▸ ⟨numDistinctParts_zero _, fun s hs ↦ by simp at hs⟩⟩
  rw [hf, Finset.sum_singleton, partMultProd_zero]

@[simp, grind =]
theorem partMultSumOn_zero_succ (S : Set ℕ) (n : ℕ) : partMultSumOn S 0 (n + 1) = 0 := by
  classical
  rw [partMultSumOn_eq_sum_filter]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter, mem_distinctPartSizes] at hp
  exact absurd hp.1 (numDistinctParts_pos (Nat.succ_pos n) p).ne'

@[simp, grind =]
theorem partMultSumOn_succ_zero (S : Set ℕ) (k : ℕ) : partMultSumOn S (k + 1) 0 = 0 := by
  classical
  rw [partMultSumOn_eq_sum_filter]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter, mem_distinctPartSizes, numDistinctParts_zero] at hp
  exact absurd hp.1 (Nat.succ_ne_zero k).symm

/-- When no part sizes are allowed, `PaperLib.Nat.Partition.partMultSumOn ∅ k n` equals `1` at
`(0, 0)` and vanishes everywhere else. -/
theorem partMultSumOn_empty (k n : ℕ) :
    partMultSumOn ∅ k n = if k = 0 ∧ n = 0 then 1 else 0 := by
  rcases k with _ | k
  · rcases n with _ | n <;> simp
  · rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
      rw [partMultSumOn_eq_sum_filter]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      exact absurd (hp.2 _ (smallestPart_mem_parts (Nat.succ_pos n) p)) (Set.notMem_empty _)

/-- Sum of `PaperLib.Nat.Partition.partMultProd` over all partitions of `n` having `k` distinct
part sizes. -/
def partMultSum (k n : ℕ) : ℕ :=
  ∑ p ∈ distinctPartSizes n k, partMultProd p

/-- Definitional unfolding of `PaperLib.Nat.Partition.partMultSum`. -/
theorem partMultSum_def (k n : ℕ) :
    partMultSum k n = ∑ p ∈ distinctPartSizes n k, partMultProd p := by
  rfl

/-- `PaperLib.Nat.Partition.partMultSum` agrees with
`PaperLib.Nat.Partition.partMultSumOn Set.univ`. -/
theorem partMultSum_eq_partMultSumOn_univ (k n : ℕ) :
    partMultSum k n = partMultSumOn Set.univ k n := by
  rw [partMultSum_def, partMultSumOn_eq_sum_filter, Finset.filter_true_of_mem]
  intro _ _ s _
  exact Set.mem_univ s

@[simp, grind =]
theorem partMultSum_zero_zero : partMultSum 0 0 = 1 := by
  rw [partMultSum_eq_partMultSumOn_univ, partMultSumOn_zero_zero]

@[simp, grind =]
theorem partMultSum_zero_succ (n : ℕ) : partMultSum 0 (n + 1) = 0 := by
  rw [partMultSum_eq_partMultSumOn_univ, partMultSumOn_zero_succ]

@[simp, grind =]
theorem partMultSum_succ_zero (k : ℕ) : partMultSum (k + 1) 0 = 0 := by
  rw [partMultSum_eq_partMultSumOn_univ, partMultSumOn_succ_zero]

/-- Evaluation of `PaperLib.Nat.Partition.partMultSum` at `k = 0`. -/
theorem partMultSum_zero_left (n : ℕ) : partMultSum 0 n = if n = 0 then 1 else 0 := by
  rcases n with _ | n <;> simp

/-- Evaluation of `PaperLib.Nat.Partition.partMultSum` at `n = 0`. -/
theorem partMultSum_zero_right (k : ℕ) : partMultSum k 0 = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp

/-- Sum of `PaperLib.Nat.Partition.partMultProd` over all partitions of `n` into odd parts having
`k` distinct part sizes. -/
def oddPartMultSum (k n : ℕ) : ℕ :=
  ∑ p ∈ odds n ∩ distinctPartSizes n k, partMultProd p

/-- Definitional unfolding of `PaperLib.Nat.Partition.oddPartMultSum`. -/
theorem oddPartMultSum_def (k n : ℕ) :
    oddPartMultSum k n = ∑ p ∈ odds n ∩ distinctPartSizes n k, partMultProd p := by
  rfl

/-- `PaperLib.Nat.Partition.oddPartMultSum` agrees with
`PaperLib.Nat.Partition.partMultSumOn {s | Odd s}`. -/
theorem oddPartMultSum_eq_partMultSumOn_odd (k n : ℕ) :
    oddPartMultSum k n = partMultSumOn {s | Odd s} k n := by
  classical
  rw [oddPartMultSum_def, partMultSumOn_eq_sum_filter]
  congr 1
  ext p
  simp [odds, restricted, Nat.not_even_iff_odd, and_comm]

@[simp, grind =]
theorem oddPartMultSum_zero_zero : oddPartMultSum 0 0 = 1 := by
  rw [oddPartMultSum_eq_partMultSumOn_odd, partMultSumOn_zero_zero]

@[simp, grind =]
theorem oddPartMultSum_zero_succ (n : ℕ) : oddPartMultSum 0 (n + 1) = 0 := by
  rw [oddPartMultSum_eq_partMultSumOn_odd, partMultSumOn_zero_succ]

@[simp, grind =]
theorem oddPartMultSum_succ_zero (k : ℕ) : oddPartMultSum (k + 1) 0 = 0 := by
  rw [oddPartMultSum_eq_partMultSumOn_odd, partMultSumOn_succ_zero]

/-- Evaluation of `PaperLib.Nat.Partition.oddPartMultSum` at `k = 0`. -/
theorem oddPartMultSum_zero_left (n : ℕ) : oddPartMultSum 0 n = if n = 0 then 1 else 0 := by
  rcases n with _ | n <;> simp

/-- Evaluation of `PaperLib.Nat.Partition.oddPartMultSum` at `n = 0`. -/
theorem oddPartMultSum_zero_right (k : ℕ) : oddPartMultSum k 0 = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp

/-- The odd-parts multiplicity sum is bounded above by the unrestricted multiplicity sum. -/
theorem oddPartMultSum_le_partMultSum (k n : ℕ) : oddPartMultSum k n ≤ partMultSum k n := by
  rw [oddPartMultSum_eq_partMultSumOn_odd, partMultSum_eq_partMultSumOn_univ]
  exact partMultSumOn_mono (Set.subset_univ _) k n

/-! ### Section 3: Strict-Chain Bijection, Polynomial Growth, and Dynamic Programming -/

/-- Canonical equivalence between partitions of `n` having `k` distinct part sizes in `S` and pairs
`(s, m)` consisting of a strictly increasing part-size tuple `s : Fin k → ℕ` in `S ∩ {s | 0 < s}`
and a positive multiplicity tuple `m : Fin k → ℕ` satisfying `∑ i, m i * s i = n`. -/
def strictChainDecompEquiv (S : Set ℕ) (k n : ℕ) :
    { p : n.Partition // p ∈ distinctPartSizes n k ∧ ∀ s ∈ p.parts, s ∈ S } ≃
    { sm : (Fin k → ℕ) × (Fin k → ℕ) //
      StrictMono sm.1 ∧ (∀ i, 0 < sm.1 i ∧ sm.1 i ∈ S) ∧
        (∀ i, 0 < sm.2 i) ∧ ∑ i, sm.2 i * sm.1 i = n } where
  toFun p :=
    have hc : p.val.parts.toFinset.card = k := by
      rw [← numDistinctParts_def, ← mem_distinctPartSizes]; exact p.property.1
    ⟨(p.val.parts.toFinset.orderEmbOfFin hc,
        fun i ↦ TauCeti.partMultiplicity p.val (p.val.parts.toFinset.orderEmbOfFin hc i)),
      (p.val.parts.toFinset.orderEmbOfFin hc).strictMono,
      fun i ↦ by
        have hmem := Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hc i)
        exact ⟨p.val.parts_pos hmem, p.property.2 _ hmem⟩,
      fun i ↦ by
        dsimp only
        rw [TauCeti.partMultiplicity_eq_count, Multiset.count_pos]
        exact Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hc i),
      by
        dsimp only
        simp only [TauCeti.partMultiplicity_eq_count, ← smul_eq_mul]
        let e := p.val.parts.toFinset.orderEmbOfFin hc
        calc ∑ i : Fin k, p.val.parts.count (e i) • e i
            = ∑ s ∈ Finset.map e.toEmbedding Finset.univ, p.val.parts.count s • s :=
              (Finset.sum_map Finset.univ e.toEmbedding (fun s ↦ p.val.parts.count s • s)).symm
          _ = ∑ s ∈ p.val.parts.toFinset, p.val.parts.count s • s := by
              rw [Finset.map_orderEmbOfFin_univ]
          _ = p.val.parts.sum := (Finset.sum_multiset_count p.val.parts).symm
          _ = n := p.val.parts_sum⟩
  invFun sm :=
    ⟨{ parts := ∑ i : Fin k, Multiset.replicate (sm.val.2 i) (sm.val.1 i)
       parts_pos := fun {x} hx ↦ by
         have hcnt : ∀ t : Finset (Fin k),
             (∑ i ∈ t, Multiset.replicate (sm.val.2 i) (sm.val.1 i)).count x =
               ∑ i ∈ t, if sm.val.1 i = x then sm.val.2 i else 0 := fun t ↦
           Finset.induction_on t (by simp) fun a t ha ih ↦ by
             rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate,
               Finset.sum_insert ha]
         have hpos : 0 < ∑ i : Fin k, if sm.val.1 i = x then sm.val.2 i else 0 := by
           rwa [← hcnt Finset.univ, Multiset.count_pos]
         obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
         split_ifs at hi with hix
         · exact hix ▸ (sm.property.2.1 i).1
         · exact absurd rfl hi
       parts_sum := by
         have hsum : ∀ t : Finset (Fin k),
             (∑ i ∈ t, Multiset.replicate (sm.val.2 i) (sm.val.1 i)).sum =
               ∑ i ∈ t, sm.val.2 i * sm.val.1 i := fun t ↦
           Finset.induction_on t (by simp) fun a t ha ih ↦ by
             rw [Finset.sum_insert ha, Multiset.sum_add, ih, Multiset.sum_replicate,
               smul_eq_mul, Finset.sum_insert ha]
         exact (hsum Finset.univ).trans sm.property.2.2.2 },
      by
        have hcnt : ∀ (t : Finset (Fin k)) (x : ℕ),
            (∑ i ∈ t, Multiset.replicate (sm.val.2 i) (sm.val.1 i)).count x =
              ∑ i ∈ t, if sm.val.1 i = x then sm.val.2 i else 0 := fun t x ↦
          Finset.induction_on t (by simp) fun a t ha ih ↦ by
            rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate,
              Finset.sum_insert ha]
        have hmem : ∀ x,
            x ∈ (∑ i : Fin k, Multiset.replicate (sm.val.2 i) (sm.val.1 i)) ↔
              ∃ i : Fin k, sm.val.1 i = x := fun x ↦ by
          rw [← Multiset.count_pos, hcnt Finset.univ x]
          refine ⟨fun hpos ↦ ?_, fun ⟨i, hix⟩ ↦ ?_⟩
          · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
            split_ifs at hi with hix
            · exact ⟨i, hix⟩
            · exact absurd rfl hi
          · subst hix
            refine lt_of_lt_of_le (sm.property.2.2.1 i) ?_
            have hle := Finset.single_le_sum
              (f := fun j : Fin k ↦ if sm.val.1 j = sm.val.1 i then sm.val.2 j else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            simpa using hle
        refine ⟨?_, fun x hx ↦ ?_⟩
        · rw [mem_distinctPartSizes, numDistinctParts_def]
          have hfin : (∑ i : Fin k, Multiset.replicate (sm.val.2 i) (sm.val.1 i)).toFinset =
              Finset.univ.image sm.val.1 := by
            ext x; simp [hmem]
          rw [hfin, Finset.card_image_of_injective _ sm.property.1.injective, Finset.card_fin]
        · obtain ⟨i, rfl⟩ := (hmem x).mp hx
          exact (sm.property.2.1 i).2⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro x
    have hc : p.val.parts.toFinset.card = k := by
      rw [← numDistinctParts_def, ← mem_distinctPartSizes]; exact p.property.1
    let e := p.val.parts.toFinset.orderEmbOfFin hc
    have hcnt : ∀ t : Finset (Fin k),
        (∑ i ∈ t, Multiset.replicate (TauCeti.partMultiplicity p.val (e i)) (e i)).count x =
          ∑ i ∈ t, if e i = x then p.val.parts.count (e i) else 0 := fun t ↦
      Finset.induction_on t (by simp) fun a t ha ih ↦ by
        rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate,
          TauCeti.partMultiplicity_eq_count, Finset.sum_insert ha]
    change (∑ i : Fin k,
      Multiset.replicate (TauCeti.partMultiplicity p.val (e i)) (e i)).count x = p.val.parts.count x
    rw [hcnt Finset.univ]
    calc ∑ i : Fin k, (if e i = x then p.val.parts.count (e i) else 0)
        = ∑ s ∈ Finset.map e.toEmbedding Finset.univ,
            (if s = x then p.val.parts.count s else 0) :=
          (Finset.sum_map Finset.univ e.toEmbedding
            (fun s ↦ if s = x then p.val.parts.count s else 0)).symm
      _ = ∑ s ∈ p.val.parts.toFinset, (if s = x then p.val.parts.count s else 0) := by
          rw [Finset.map_orderEmbOfFin_univ]
      _ = p.val.parts.count x := by
          by_cases hx : x ∈ p.val.parts.toFinset
          · simp [hx]
          · rw [Finset.sum_eq_zero fun s hs ↦ by
                have hne : s ≠ x := fun h ↦ hx (h ▸ hs)
                simp [hne],
              Multiset.count_eq_zero_of_notMem (by simpa using hx)]
  right_inv sm := by
    apply Subtype.ext
    let parts : Multiset ℕ := ∑ j : Fin k, Multiset.replicate (sm.val.2 j) (sm.val.1 j)
    have hcnt : ∀ (t : Finset (Fin k)) (x : ℕ),
        (∑ j ∈ t, Multiset.replicate (sm.val.2 j) (sm.val.1 j)).count x =
          ∑ j ∈ t, if sm.val.1 j = x then sm.val.2 j else 0 := fun t x ↦
      Finset.induction_on t (by simp) fun a t ha ih ↦ by
        rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate,
          Finset.sum_insert ha]
    have hmem_fin : ∀ i : Fin k, sm.val.1 i ∈ parts.toFinset := fun i ↦ by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcnt Finset.univ]
      refine lt_of_lt_of_le (sm.property.2.2.1 i) ?_
      have hle := Finset.single_le_sum
        (f := fun j : Fin k ↦ if sm.val.1 j = sm.val.1 i then sm.val.2 j else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simpa using hle
    have hfin : parts.toFinset = Finset.univ.image sm.val.1 := by
      ext x
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcnt Finset.univ, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      refine ⟨fun hpos ↦ ?_, fun ⟨i, hix⟩ ↦ ?_⟩
      · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        split_ifs at hi with hix
        · exact ⟨i, hix⟩
        · exact absurd rfl hi
      · subst hix
        exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hmem_fin i)) |> fun h ↦ by
          rwa [hcnt Finset.univ] at h
    have hc : parts.toFinset.card = k := by
      rw [hfin, Finset.card_image_of_injective _ sm.property.1.injective, Finset.card_fin]
    have hfst : (parts.toFinset.orderEmbOfFin hc : Fin k → ℕ) = sm.val.1 :=
      (Finset.orderEmbOfFin_unique hc hmem_fin sm.property.1).symm
    refine Prod.ext hfst (funext fun i ↦ ?_)
    change TauCeti.partMultiplicity _ (parts.toFinset.orderEmbOfFin hc i) = sm.val.2 i
    rw [congrFun hfst i, TauCeti.partMultiplicity_eq_count]
    change parts.count (sm.val.1 i) = sm.val.2 i
    rw [hcnt Finset.univ]
    have hinj : ∀ j : Fin k, (if sm.val.1 j = sm.val.1 i then sm.val.2 j else 0) =
        if j = i then sm.val.2 i else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, sm.property.1.injective.ne hji]
    simp [hinj]

@[simp]
theorem strictChainDecompEquiv_apply_fst (S : Set ℕ) (k n : ℕ)
    (p : { p : n.Partition // p ∈ distinctPartSizes n k ∧ ∀ s ∈ p.parts, s ∈ S }) (i : Fin k) :
    (strictChainDecompEquiv S k n p).val.1 i =
      p.val.parts.toFinset.orderEmbOfFin
        (by rw [← numDistinctParts_def, ← mem_distinctPartSizes]; exact p.property.1) i := by
  rfl

-- Not `@[simp]`: `strictChainDecompEquiv_snd_prod` simplifies the product over `i : Fin k`, and
-- rewriting under the product binder would break `simpNF`.
/-- Explicit formula for the multiplicity tuple component of `strictChainDecompEquiv`. -/
theorem strictChainDecompEquiv_apply_snd (S : Set ℕ) (k n : ℕ)
    (p : { p : n.Partition // p ∈ distinctPartSizes n k ∧ ∀ s ∈ p.parts, s ∈ S }) (i : Fin k) :
    (strictChainDecompEquiv S k n p).val.2 i =
      TauCeti.partMultiplicity p.val
        (p.val.parts.toFinset.orderEmbOfFin
          (by rw [← numDistinctParts_def, ← mem_distinctPartSizes]; exact p.property.1) i) := by
  rfl

@[simp]
theorem strictChainDecompEquiv_symm_apply_parts (S : Set ℕ) (k n : ℕ)
    (sm : { sm : (Fin k → ℕ) × (Fin k → ℕ) //
      StrictMono sm.1 ∧ (∀ i, 0 < sm.1 i ∧ sm.1 i ∈ S) ∧
        (∀ i, 0 < sm.2 i) ∧ ∑ i, sm.2 i * sm.1 i = n }) :
    ((strictChainDecompEquiv S k n).symm sm).val.parts =
      ∑ i : Fin k, Multiset.replicate (sm.val.2 i) (sm.val.1 i) := by
  rfl

/-- The product of the multiplicity tuple of `strictChainDecompEquiv S k n p` equals
`partMultProd p.1`. -/
@[simp]
theorem strictChainDecompEquiv_snd_prod (S : Set ℕ) (k n : ℕ)
    (p : { p : n.Partition // p ∈ distinctPartSizes n k ∧ ∀ s ∈ p.parts, s ∈ S }) :
    ∏ i, (strictChainDecompEquiv S k n p).val.2 i = partMultProd p.val := by
  have hc : p.val.parts.toFinset.card = k := by
    rw [← numDistinctParts_def, ← mem_distinctPartSizes]; exact p.property.1
  let e := p.val.parts.toFinset.orderEmbOfFin hc
  calc ∏ i : Fin k, (strictChainDecompEquiv S k n p).val.2 i
      = ∏ i : Fin k, p.val.parts.count (e i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [strictChainDecompEquiv_apply_snd, TauCeti.partMultiplicity_eq_count]
    _ = ∏ s ∈ Finset.map e.toEmbedding Finset.univ, p.val.parts.count s :=
        (Finset.prod_map Finset.univ e.toEmbedding (fun s ↦ p.val.parts.count s)).symm
    _ = ∏ s ∈ p.val.parts.toFinset, p.val.parts.count s := by
        rw [Finset.map_orderEmbOfFin_univ]
    _ = partMultProd p.val := (partMultProd_eq_prod_count p.val).symm

@[simp]
theorem strictChainDecompEquiv_symm_partMultProd (S : Set ℕ) (k n : ℕ)
    (sm : { sm : (Fin k → ℕ) × (Fin k → ℕ) //
      StrictMono sm.1 ∧ (∀ i, 0 < sm.1 i ∧ sm.1 i ∈ S) ∧
        (∀ i, 0 < sm.2 i) ∧ ∑ i, sm.2 i * sm.1 i = n }) :
    partMultProd ((strictChainDecompEquiv S k n).symm sm).val = ∏ i, sm.val.2 i := by
  rw [← strictChainDecompEquiv_snd_prod S k n ((strictChainDecompEquiv S k n).symm sm),
    Equiv.apply_symm_apply]

/-- Computable finset of strictly increasing `k`-tuples of part sizes in `Finset.Icc 1 N`. -/
def strictChains (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter StrictMono

/-- Definitional unfolding of `PaperLib.Nat.Partition.strictChains`. -/
theorem strictChains_def (k N : ℕ) :
    strictChains k N = (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter StrictMono := by
  rfl

@[simp, grind =]
theorem mem_strictChains {k N : ℕ} {s : Fin k → ℕ} :
    s ∈ strictChains k N ↔ StrictMono s ∧ ∀ i, 1 ≤ s i ∧ s i ≤ N := by
  simp [strictChains_def, Fintype.mem_piFinset, and_comm]

/-- Finite strict-chain and multiplicity-tuple expansion of
`PaperLib.Nat.Partition.partMultSum k n` inside any upper bound `N` with `n ≤ N`. -/
theorem partMultSum_eq_sum_strictChains {k n N : ℕ} (hn : n ≤ N) :
    partMultSum k n =
      ∑ s ∈ strictChains k N,
        ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter
            (fun m ↦ ∑ i, m i * s i = n),
          ∏ i, m i := by
  rw [partMultSum_def]
  let box := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N
  let valid := (strictChains k N ×ˢ box).filter fun sm : (Fin k → ℕ) × (Fin k → ℕ) ↦
    ∑ i, sm.2 i * sm.1 i = n
  suffices h : (∑ p ∈ distinctPartSizes n k, partMultProd p) = ∑ sm ∈ valid, ∏ i, sm.2 i by
    rw [h, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_filter]
  refine Finset.sum_bij
    (fun p hp ↦ (strictChainDecompEquiv Set.univ k n ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩).val)
    ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmono, hspos, hmpos, hsum⟩ :=
      (strictChainDecompEquiv Set.univ k n ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩).property
    simp only [valid, box, Finset.mem_filter, Finset.mem_product, mem_strictChains,
      Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨⟨⟨hmono, fun i ↦ ⟨(hspos i).1, ?_⟩⟩, fun i ↦ ⟨hmpos i, ?_⟩⟩, hsum⟩
    · have hle := hsum ▸ Finset.single_le_sum
        (f := fun j : Fin k ↦
          (strictChainDecompEquiv Set.univ k n ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩).val.2 j *
            (strictChainDecompEquiv Set.univ k n ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩).val.1 j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact ((Nat.le_mul_of_pos_left _ (hmpos i)).trans hle).trans hn
    · have hle := hsum ▸ Finset.single_le_sum
        (f := fun j : Fin k ↦
          (strictChainDecompEquiv Set.univ k n ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩).val.2 j *
            (strictChainDecompEquiv Set.univ k n ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩).val.1 j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact ((Nat.le_mul_of_pos_right _ (hspos i).1).trans hle).trans hn
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsub := (strictChainDecompEquiv Set.univ k n).injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub
  · intro sm hsm
    simp only [valid, box, Finset.mem_filter, Finset.mem_product, mem_strictChains,
      Fintype.mem_piFinset, Finset.mem_Icc] at hsm
    obtain ⟨⟨⟨hmono, hs⟩, hm⟩, hsum⟩ := hsm
    let p := (strictChainDecompEquiv Set.univ k n).symm
      ⟨sm, hmono, fun i ↦ ⟨(hs i).1, Set.mem_univ _⟩, fun i ↦ (hm i).1, hsum⟩
    refine ⟨p.val, p.property.1, ?_⟩
    have hp_eq : (⟨p.val, p.property.1, fun _ _ ↦ Set.mem_univ _⟩ :
        { q : n.Partition // q ∈ distinctPartSizes n k ∧ ∀ s ∈ q.parts, s ∈ Set.univ }) = p :=
      Subtype.ext rfl
    rw [hp_eq, Equiv.apply_symm_apply]
  · intro p hp
    exact (strictChainDecompEquiv_snd_prod Set.univ k n
      ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩).symm

/-- Finite strict-chain and multiplicity-tuple expansion of
`PaperLib.Nat.Partition.oddPartMultSum k n` for `n ≤ 2 * N`, parametrizing odd part sizes as
`2 * s i - 1` for `s ∈ strictChains k N`. -/
theorem oddPartMultSum_eq_sum_strictChains {k n N : ℕ} (hn : n ≤ 2 * N) :
    oddPartMultSum k n =
      ∑ s ∈ strictChains k N,
        ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 (2 * N)).filter
            (fun m ↦ ∑ i, m i * (2 * s i - 1) = n),
          ∏ i, m i := by
  rw [oddPartMultSum_def]
  let box := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 (2 * N)
  let valid := (strictChains k N ×ˢ box).filter fun sm : (Fin k → ℕ) × (Fin k → ℕ) ↦
    ∑ i, sm.2 i * (2 * sm.1 i - 1) = n
  suffices h :
      (∑ p ∈ odds n ∩ distinctPartSizes n k, partMultProd p) = ∑ sm ∈ valid, ∏ i, sm.2 i by
    rw [h, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_filter]
  have hodd_mem : ∀ {p : n.Partition},
      p ∈ odds n ∩ distinctPartSizes n k → p ∈ distinctPartSizes n k ∧ ∀ s ∈ p.parts, Odd s := by
    intro p hp
    rw [Finset.mem_inter, odds, restricted, Finset.mem_filter] at hp
    exact ⟨hp.2, fun s hs ↦ Nat.not_even_iff_odd.mp (hp.1.2 s hs)⟩
  let fwd : ∀ p ∈ odds n ∩ distinctPartSizes n k, (Fin k → ℕ) × (Fin k → ℕ) := fun p hp ↦
    let sm := (strictChainDecompEquiv {s | Odd s} k n ⟨p, hodd_mem hp⟩).val
    (fun i ↦ (sm.1 i + 1) / 2, sm.2)
  refine Finset.sum_bij fwd ?_ ?_ ?_ ?_
  · intro p hp
    let sm_sub := strictChainDecompEquiv {s | Odd s} k n ⟨p, hodd_mem hp⟩
    obtain ⟨hmono, hsodd, hmpos, hsum⟩ := sm_sub.property
    have hrec : ∀ i, 2 * ((sm_sub.val.1 i + 1) / 2) - 1 = sm_sub.val.1 i := fun i ↦ by
      obtain ⟨r, hr⟩ := (hsodd i).2; omega
    change ((fun i ↦ (sm_sub.val.1 i + 1) / 2, sm_sub.val.2) : (Fin k → ℕ) × (Fin k → ℕ)) ∈ valid
    simp only [valid, box, Finset.mem_filter, Finset.mem_product, mem_strictChains,
      Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨⟨⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ⟨hmpos i, ?_⟩⟩, ?_⟩
    · dsimp only
      have hlt : sm_sub.val.1 a < sm_sub.val.1 b := hmono hab
      obtain ⟨ra, hra⟩ := (hsodd a).2
      obtain ⟨rb, hrb⟩ := (hsodd b).2
      omega
    · have hle := hsum ▸ Finset.single_le_sum
        (f := fun j : Fin k ↦ sm_sub.val.2 j * sm_sub.val.1 j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsi : sm_sub.val.1 i ≤ 2 * N :=
        ((Nat.le_mul_of_pos_left _ (hmpos i)).trans hle).trans hn
      obtain ⟨r, hr⟩ := (hsodd i).2
      omega
    · have hle := hsum ▸ Finset.single_le_sum
        (f := fun j : Fin k ↦ sm_sub.val.2 j * sm_sub.val.1 j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact ((Nat.le_mul_of_pos_right _ (hsodd i).1).trans hle).trans hn
    · simpa only [hrec] using hsum
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only [fwd] at heq
    let u₁ := strictChainDecompEquiv {s | Odd s} k n ⟨p₁, hodd_mem hp₁⟩
    let u₂ := strictChainDecompEquiv {s | Odd s} k n ⟨p₂, hodd_mem hp₂⟩
    have heq' : ((fun i ↦ (u₁.val.1 i + 1) / 2, u₁.val.2) : (Fin k → ℕ) × (Fin k → ℕ)) =
        (fun i ↦ (u₂.val.1 i + 1) / 2, u₂.val.2) := heq
    have hf1 : (fun i ↦ (u₁.val.1 i + 1) / 2) = fun i ↦ (u₂.val.1 i + 1) / 2 :=
      (Prod.ext_iff.mp heq').1
    have hf2 : u₁.val.2 = u₂.val.2 := (Prod.ext_iff.mp heq').2
    have hu1 : u₁.val.1 = u₂.val.1 := funext fun i ↦ by
      have hi := congrFun hf1 i
      obtain ⟨r₁, hr₁⟩ := (u₁.property.2.1 i).2
      obtain ⟨r₂, hr₂⟩ := (u₂.property.2.1 i).2
      omega
    have hsub := (strictChainDecompEquiv {s | Odd s} k n).injective
      (Subtype.ext (Prod.ext hu1 hf2))
    exact congrArg Subtype.val hsub
  · intro sm hsm
    simp only [valid, box, Finset.mem_filter, Finset.mem_product, mem_strictChains,
      Fintype.mem_piFinset, Finset.mem_Icc] at hsm
    obtain ⟨⟨⟨hmono, hs⟩, hm⟩, hsum⟩ := hsm
    let s' : Fin k → ℕ := fun i ↦ 2 * sm.1 i - 1
    have hmono' : StrictMono s' := fun a b hab ↦ by
      have := hmono hab; have := (hs a).1; have := (hs b).1; dsimp [s']; omega
    have hsodd' : ∀ i, 0 < s' i ∧ s' i ∈ {x | Odd x} := fun i ↦ by
      have := (hs i).1; refine ⟨by dsimp [s']; omega, ⟨sm.1 i - 1, by dsimp [s']; omega⟩⟩
    let p := (strictChainDecompEquiv {x | Odd x} k n).symm ⟨(s', sm.2), hmono', hsodd',
      fun i ↦ (hm i).1, hsum⟩
    have hp_mem : p.val ∈ odds n ∩ distinctPartSizes n k := by
      rw [Finset.mem_inter]
      refine ⟨?_, p.property.1⟩
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.not_even_iff_odd]
      exact p.property.2
    refine ⟨p.val, hp_mem, ?_⟩
    have hp_sub : (⟨p.val, hodd_mem hp_mem⟩ :
        { q : n.Partition // q ∈ distinctPartSizes n k ∧ ∀ s ∈ q.parts, s ∈ {x | Odd x} }) = p :=
      Subtype.ext rfl
    dsimp only [fwd]
    rw [hp_sub, Equiv.apply_symm_apply]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    dsimp [s']
    have := (hs i).1
    omega
  · intro p hp
    exact (strictChainDecompEquiv_snd_prod {s | Odd s} k n ⟨p, hodd_mem hp⟩).symm

/-- Uniform polynomial upper bound `partMultSum k n ≤ (n + 1) ^ (3 * k)`, yielding analytic
summability of the generating series on the open unit disc. -/
theorem partMultSum_le_pow (k n : ℕ) : partMultSum k n ≤ (n + 1) ^ (3 * k) := by
  rw [partMultSum_eq_sum_strictChains (le_rfl : n ≤ n)]
  let box := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n
  have hbox_card : box.card ≤ (n + 1) ^ k := by
    rw [Fintype.card_piFinset]
    simp only [Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_const, Finset.card_fin]
    exact Nat.pow_le_pow_left (Nat.le_succ n) k
  have hchain_card : (strictChains k n).card ≤ (n + 1) ^ k :=
    (Finset.card_le_card (Finset.filter_subset _ box)).trans hbox_card
  have hinner : ∀ s ∈ strictChains k n,
      (∑ m ∈ box.filter (fun m ↦ ∑ i, m i * s i = n), ∏ i, m i) ≤
        (n + 1) ^ k * (n + 1) ^ k := fun s _ ↦ by
    have hf_card : (box.filter (fun m ↦ ∑ i, m i * s i = n)).card ≤ (n + 1) ^ k :=
      (Finset.card_le_card (Finset.filter_subset _ box)).trans hbox_card
    refine (Finset.sum_le_card_nsmul _ _ ((n + 1) ^ k) fun m hm ↦ ?_).trans ?_
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
      calc ∏ i : Fin k, m i
          ≤ ∏ _i : Fin k, (n + 1) := Finset.prod_le_prod fun i _ ↦
            (Finset.mem_Icc.mp (hm.1 i)).2.trans (Nat.le_succ n)
        _ = (n + 1) ^ k := by simp
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hf_card
  calc ∑ s ∈ strictChains k n,
        ∑ m ∈ box.filter (fun m ↦ ∑ i, m i * s i = n), ∏ i, m i
      ≤ (strictChains k n).card • ((n + 1) ^ k * (n + 1) ^ k) :=
        Finset.sum_le_card_nsmul _ _ _ hinner
    _ ≤ (n + 1) ^ k * ((n + 1) ^ k * (n + 1) ^ k) := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ hchain_card
    _ = (n + 1) ^ (3 * k) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega

/-- Subset-restricted uniform polynomial upper bound `partMultSumOn S k n ≤ (n + 1) ^ (3 * k)`. -/
theorem partMultSumOn_le_pow (S : Set ℕ) (k n : ℕ) :
    partMultSumOn S k n ≤ (n + 1) ^ (3 * k) :=
  (partMultSumOn_mono (Set.subset_univ S) k n).trans
    ((partMultSum_eq_partMultSumOn_univ k n).symm.trans_le (partMultSum_le_pow k n))

/-- Odd-parts uniform polynomial upper bound `oddPartMultSum k n ≤ (n + 1) ^ (3 * k)`. -/
theorem oddPartMultSum_le_pow (k n : ℕ) : oddPartMultSum k n ≤ (n + 1) ^ (3 * k) :=
  (oddPartMultSum_le_partMultSum k n).trans (partMultSum_le_pow k n)

/-- Fast pure-`Nat` dynamic-programming evaluator for `PaperLib.Nat.Partition.partMultSum k n`
over a `(k + 1) × (n + 1)` table updated across part sizes `1, ..., n`. -/
@[expose] def partMultSumCompute (k n : ℕ) : ℕ :=
  let init : List (List ℕ) :=
    (1 :: List.replicate n 0) :: List.replicate k (List.replicate (n + 1) 0)
  let step (tbl : List (List ℕ)) (s₀ : ℕ) : List (List ℕ) :=
    let s := s₀ + 1
    match tbl with
    | [] => []
    | r₀ :: rest =>
      r₀ :: List.zipWith
        (fun prev cur ↦ (List.range (n + 1)).map fun w ↦
          cur.getD w 0 + ((List.range (w / s)).map fun j ↦
            (j + 1) * prev.getD (w - (j + 1) * s) 0).sum)
        tbl rest
  (((List.range n).foldl step init).getD k []).getD n 0

/-- Definitional unfolding of `PaperLib.Nat.Partition.partMultSumCompute`. -/
theorem partMultSumCompute_def (k n : ℕ) :
    partMultSumCompute k n =
      let init : List (List ℕ) :=
        (1 :: List.replicate n 0) :: List.replicate k (List.replicate (n + 1) 0)
      let step (tbl : List (List ℕ)) (s₀ : ℕ) : List (List ℕ) :=
        let s := s₀ + 1
        match tbl with
        | [] => []
        | r₀ :: rest =>
          r₀ :: List.zipWith
            (fun prev cur ↦ (List.range (n + 1)).map fun w ↦
              cur.getD w 0 + ((List.range (w / s)).map fun j ↦
                (j + 1) * prev.getD (w - (j + 1) * s) 0).sum)
            tbl rest
      (((List.range n).foldl step init).getD k []).getD n 0 := rfl

/-- Fast pure-`Nat` dynamic-programming evaluator for `PaperLib.Nat.Partition.oddPartMultSum k n`
over a `(k + 1) × (n + 1)` table updated across odd part sizes in `1, ..., n`. -/
@[expose] def oddPartMultSumCompute (k n : ℕ) : ℕ :=
  let init : List (List ℕ) :=
    (1 :: List.replicate n 0) :: List.replicate k (List.replicate (n + 1) 0)
  let step (tbl : List (List ℕ)) (s₀ : ℕ) : List (List ℕ) :=
    let s := s₀ + 1
    if s % 2 == 1 then
      match tbl with
      | [] => []
      | r₀ :: rest =>
        r₀ :: List.zipWith
          (fun prev cur ↦ (List.range (n + 1)).map fun w ↦
            cur.getD w 0 + ((List.range (w / s)).map fun j ↦
              (j + 1) * prev.getD (w - (j + 1) * s) 0).sum)
          tbl rest
    else tbl
  (((List.range n).foldl step init).getD k []).getD n 0

/-- Definitional unfolding of `PaperLib.Nat.Partition.oddPartMultSumCompute`. -/
theorem oddPartMultSumCompute_def (k n : ℕ) :
    oddPartMultSumCompute k n =
      let init : List (List ℕ) :=
        (1 :: List.replicate n 0) :: List.replicate k (List.replicate (n + 1) 0)
      let step (tbl : List (List ℕ)) (s₀ : ℕ) : List (List ℕ) :=
        let s := s₀ + 1
        if s % 2 == 1 then
          match tbl with
          | [] => []
          | r₀ :: rest =>
            r₀ :: List.zipWith
              (fun prev cur ↦ (List.range (n + 1)).map fun w ↦
                cur.getD w 0 + ((List.range (w / s)).map fun j ↦
                  (j + 1) * prev.getD (w - (j + 1) * s) 0).sum)
              tbl rest
        else tbl
      (((List.range n).foldl step init).getD k []).getD n 0 := rfl

private theorem list_sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem partMultSumOn_insert_succ {S : Set ℕ} {s : ℕ} (hs : 1 ≤ s) (hsS : s ∉ S)
    (c w : ℕ) :
    partMultSumOn (insert s S) (c + 1) w =
      partMultSumOn S (c + 1) w +
        ∑ j ∈ Finset.range (w / s), (j + 1) * partMultSumOn S c (w - (j + 1) * s) := by
  classical
  rw [partMultSumOn_eq_sum_filter, partMultSumOn_eq_sum_filter]
  set A := (distinctPartSizes w (c + 1)).filter (fun p ↦ ∀ x ∈ p.parts, x ∈ insert s S)
  rw [← Finset.sum_filter_add_sum_filter_not A (fun p ↦ s ∉ p.parts)]
  congr 1
  · congr 1
    ext p
    simp only [A, Finset.mem_filter, Set.mem_insert_iff]
    refine ⟨fun ⟨⟨hd, hins⟩, hns⟩ ↦ ⟨hd, fun x hx ↦ ?_⟩,
      fun ⟨hd, hS⟩ ↦ ⟨⟨hd, fun x hx ↦ Or.inr (hS x hx)⟩, fun hsp ↦ hsS (hS s hsp)⟩⟩
    rcases hins x hx with rfl | hxS
    · exact absurd hx hns
    · exact hxS
  · have hmaps : ∀ p ∈ A.filter (fun p ↦ ¬ s ∉ p.parts),
        p.parts.count s - 1 ∈ Finset.range (w / s) := fun p hp ↦ by
      rw [Finset.mem_filter, not_not] at hp
      have hcnt_pos : 1 ≤ p.parts.count s := Multiset.count_pos.mpr hp.2
      have hmul_le : p.parts.count s * s ≤ w := by
        calc p.parts.count s * s
            ≤ ∑ x ∈ p.parts.toFinset, p.parts.count x • x := by
              rw [← smul_eq_mul]
              exact Finset.single_le_sum (f := fun x ↦ p.parts.count x • x)
                (fun _ _ ↦ Nat.zero_le _) (Multiset.mem_toFinset.mpr hp.2)
          _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
          _ = w := p.parts_sum
      have hle_div : p.parts.count s ≤ w / s := (Nat.le_div_iff_mul_le hs).mpr hmul_le
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjw : (j + 1) * s ≤ w := (Nat.le_div_iff_mul_le hs).mp (by omega)
    rw [partMultSumOn_eq_sum_filter, Finset.mul_sum]
    let mkPart : (w - (j + 1) * s).Partition → w.Partition := fun q ↦
      { parts := Multiset.replicate (j + 1) s + q.parts
        parts_pos := fun {x} hx ↦ by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rw [(Multiset.mem_replicate.mp h1).2]; omega
          · exact q.parts_pos h2
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum]; omega }
    have hmk_toFin : ∀ q : (w - (j + 1) * s).Partition,
        (mkPart q).parts.toFinset = insert s q.parts.toFinset := fun q ↦ by
      ext x
      simp only [mkPart, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate,
        Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and, Finset.mem_insert]
    symm
    refine Finset.sum_nbij mkPart ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter, mem_distinctPartSizes] at hq
      have hqs : s ∉ q.parts := fun hsq ↦ hsS (hq.2 s hsq)
      rw [Finset.mem_filter, Finset.mem_filter, not_not]
      refine ⟨⟨?_, Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))⟩, ?_⟩
      · simp only [A, Finset.mem_filter, mem_distinctPartSizes, numDistinctParts_def, hmk_toFin q]
        rw [Finset.card_insert_of_notMem (by simpa using hqs), ← numDistinctParts_def, hq.1]
        refine ⟨rfl, fun x hx ↦ ?_⟩
        rw [Set.mem_insert_iff]
        rcases Multiset.mem_add.mp hx with h1 | h2
        · exact Or.inl (Multiset.mem_replicate.mp h1).2
        · exact Or.inr (hq.2 x h2)
      · change (Multiset.replicate (j + 1) s + q.parts).count s - 1 = j
        rw [Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_eq_zero_of_notMem hqs]; omega
    · intro q₁ _ q₂ _ heq
      exact Nat.Partition.ext (add_left_cancel (congrArg Partition.parts heq))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, not_not] at hp
      obtain ⟨⟨hpA, hsp⟩, hcntj⟩ := hp
      rw [Finset.mem_filter, mem_distinctPartSizes] at hpA
      have hcnt : p.parts.count s = j + 1 := by have := Multiset.count_pos.mpr hsp; omega
      have hsplit : p.parts = Multiset.replicate (j + 1) s + p.parts.filter (· ≠ s) := by
        conv_lhs => rw [← Multiset.filter_add_not (· = s) p.parts]
        rw [Multiset.filter_eq', hcnt]
      let q : (w - (j + 1) * s).Partition :=
        { parts := p.parts.filter (· ≠ s)
          parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx)
          parts_sum := by
            have hs_eq := congrArg Multiset.sum hsplit
            rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs_eq
            omega }
      have hqS : ∀ x ∈ q.parts, x ∈ S := fun x hx ↦ by
        obtain ⟨hxp, hxs⟩ := Multiset.mem_filter.mp hx
        exact (Set.mem_insert_iff.mp (hpA.2 x hxp)).resolve_left hxs
      have htoFin : p.parts.toFinset = insert s q.parts.toFinset := by
        ext x
        simp only [q, Multiset.mem_toFinset, Finset.mem_insert, Multiset.mem_filter, ne_eq]
        exact ⟨fun hxp ↦ by by_cases hxs : x = s <;> simp [hxp, hxs],
          fun h ↦ h.elim (fun hxs ↦ hxs ▸ hsp) (fun hx ↦ hx.1)⟩
      have hqc : q.numDistinctParts = c := by
        have hc1 := hpA.1
        rw [numDistinctParts_def, htoFin, Finset.card_insert_of_notMem (by simp [q])] at hc1
        rw [numDistinctParts_def]; omega
      exact ⟨q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_distinctPartSizes.mpr hqc, hqS⟩),
        Nat.Partition.ext hsplit.symm⟩
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hqs : s ∉ q.parts := fun hsq ↦ hsS (hq.2 s hsq)
      rw [partMultProd_eq_prod_count, partMultProd_eq_prod_count, hmk_toFin q,
        Finset.prod_insert (by simpa using hqs)]
      have hcs : (mkPart q).parts.count s = j + 1 := by
        change (Multiset.replicate (j + 1) s + q.parts).count s = j + 1
        rw [Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_eq_zero_of_notMem hqs, add_zero]
      rw [hcs]
      refine congrArg ((j + 1) * ·) (Finset.prod_congr rfl fun y hy ↦ ?_)
      have hyq : y ∈ q.parts := Multiset.mem_toFinset.mp hy
      have hys : s ≠ y := fun h ↦ by rw [← h] at hyq; exact hqs hyq
      change q.parts.count y = (Multiset.replicate (j + 1) s + q.parts).count y
      rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h hys,
        zero_add]

private def dpFold (allow : ℕ → Bool) (k n M : ℕ) : List (List ℕ) :=
  let init : List (List ℕ) :=
    (1 :: List.replicate n 0) :: List.replicate k (List.replicate (n + 1) 0)
  let step (tbl : List (List ℕ)) (s₀ : ℕ) : List (List ℕ) :=
    let s := s₀ + 1
    if allow s then
      match tbl with
      | [] => []
      | r₀ :: rest =>
        r₀ :: List.zipWith
          (fun prev cur ↦ (List.range (n + 1)).map fun w ↦
            cur.getD w 0 + ((List.range (w / s)).map fun j ↦
              (j + 1) * prev.getD (w - (j + 1) * s) 0).sum)
          tbl rest
    else tbl
  (List.range M).foldl step init

private def allowedUpTo (allow : ℕ → Bool) (M : ℕ) : Set ℕ :=
  {s | 1 ≤ s ∧ s ≤ M ∧ allow s = true}

private theorem getD_zipWith {α β γ : Type*} (f : α → β → γ)
    (l₁ : List α) (l₂ : List β) (d₁ : α) (d₂ : β) (d₃ : γ) (i : ℕ)
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) :
    (List.zipWith f l₁ l₂).getD i d₃ = f (l₁.getD i d₁) (l₂.getD i d₂) := by
  induction l₁ generalizing l₂ i with
  | nil => simp at hi₁
  | cons a₁ t₁ ih =>
    cases l₂ with
    | nil => simp at hi₂
    | cons a₂ t₂ =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi₁ hi₂
        exact ih t₂ i hi₁ hi₂

private theorem dpFold_spec (allow : ℕ → Bool) (k n M : ℕ) :
    (dpFold allow k n M).length = k + 1 ∧
      ∀ c ≤ k, ∀ w ≤ n,
        ((dpFold allow k n M).getD c []).getD w 0 =
          partMultSumOn (allowedUpTo allow M) c w := by
  induction M with
  | zero =>
    have hempty : allowedUpTo allow 0 = ∅ := by
      ext s; simp only [allowedUpTo, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    refine ⟨by simp [dpFold], fun c hc w hw ↦ ?_⟩
    rw [hempty, partMultSumOn_empty]
    rcases c with _ | c
    · rcases w with _ | w
      · simp [dpFold]
      · have hlt : w < n := by omega
        simp [dpFold, List.getD_eq_getElem?_getD, hlt]
    · have hck : c < k := by omega
      have hwn : w < n + 1 := by omega
      simp [dpFold, List.getD_eq_getElem?_getD, hck, hwn]
  | succ M ih =>
    obtain ⟨hlen, hval⟩ := ih
    have hfold : dpFold allow k n (M + 1) =
        (if allow (M + 1) then
          match dpFold allow k n M with
          | [] => []
          | r₀ :: rest =>
            r₀ :: List.zipWith
              (fun prev cur ↦ (List.range (n + 1)).map fun w ↦
                cur.getD w 0 + ((List.range (w / (M + 1))).map fun j ↦
                  (j + 1) * prev.getD (w - (j + 1) * (M + 1)) 0).sum)
              (dpFold allow k n M) rest
        else dpFold allow k n M) := by
      simp [dpFold, List.range_succ]
    rw [hfold]
    cases hallow : allow (M + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hset : allowedUpTo allow (M + 1) = allowedUpTo allow M := by
        ext s
        simp only [allowedUpTo, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hs1, _hsM, hsa⟩ ↦ ⟨hs1, ?_, hsa⟩, fun ⟨hs1, _hsM, hsa⟩ ↦ ⟨hs1, by omega, hsa⟩⟩
        by_contra hgt
        have heq : s = M + 1 := by omega
        rw [heq, hallow] at hsa
        exact Bool.false_ne_true hsa
      rw [hset]
      exact ⟨hlen, hval⟩
    · simp only [↓reduceIte]
      have hset : allowedUpTo allow (M + 1) = insert (M + 1) (allowedUpTo allow M) := by
        ext s
        simp only [allowedUpTo, Set.mem_ofPred_eq, Set.mem_insert_iff]
        refine ⟨fun ⟨hs1, _hsM, hsa⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases heq : s = M + 1
          · exact Or.inl heq
          · exact Or.inr ⟨hs1, by omega, hsa⟩
        · rcases h with rfl | ⟨hs1, _hsM, hsa⟩
          · exact ⟨by omega, le_rfl, hallow⟩
          · exact ⟨hs1, by omega, hsa⟩
      have hnotMem : M + 1 ∉ allowedUpTo allow M := by simp [allowedUpTo]
      cases htbl : dpFold allow k n M with
      | nil => rw [htbl] at hlen; simp at hlen
      | cons r₀ rest =>
        rw [htbl] at hlen hval
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨by simp [hlen], fun c hc w hw ↦ ?_⟩
        rw [hset]
        rcases c with _ | c
        · rcases w with _ | w
          · simpa using hval 0 (Nat.zero_le k) 0 hw
          · simpa using hval 0 (Nat.zero_le k) (w + 1) hw
        · have h1 : c < (r₀ :: rest).length := by simp [hlen]; omega
          have h2 : c < rest.length := by omega
          simp only [List.getD_cons_succ]
          rw [getD_zipWith _ (r₀ :: rest) rest [] [] [] c h1 h2]
          have hrest_eq : rest.getD c [] = (r₀ :: rest).getD (c + 1) [] := rfl
          have hwn : w < n + 1 := by omega
          have hmap_getD :
              ((List.range (n + 1)).map fun u ↦
                ((r₀ :: rest).getD (c + 1) []).getD u 0 +
                  ((List.range (u / (M + 1))).map fun j ↦
                    (j + 1) * ((r₀ :: rest).getD c []).getD (u - (j + 1) * (M + 1)) 0).sum).getD w
                0 =
                ((r₀ :: rest).getD (c + 1) []).getD w 0 +
                  ((List.range (w / (M + 1))).map fun j ↦
                    (j + 1) * ((r₀ :: rest).getD c []).getD (w - (j + 1) * (M + 1)) 0).sum := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hwn,
              Option.map_some, Option.getD_some]
          rw [hrest_eq, hmap_getD, list_sum_map_range, hval (c + 1) hc w hw,
            partMultSumOn_insert_succ (by omega) hnotMem c w]
          refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [hval c (by omega) (w - (j + 1) * (M + 1)) (by omega)]

/-- `PaperLib.Nat.Partition.partMultSumCompute` computes `PaperLib.Nat.Partition.partMultSum`
for all `k` and `n`. -/
theorem partMultSumCompute_eq (k n : ℕ) : partMultSumCompute k n = partMultSum k n := by
  have heq : partMultSumCompute k n = ((dpFold (fun _ ↦ true) k n n).getD k []).getD n 0 := rfl
  rw [heq, (dpFold_spec (fun _ ↦ true) k n n).2 k le_rfl n le_rfl,
    partMultSum_eq_partMultSumOn_univ]
  classical
  rw [partMultSumOn_eq_sum_filter, partMultSumOn_eq_sum_filter]
  congr 1
  refine Finset.filter_congr fun p _ ↦ forall₂_congr fun s hs ↦ ?_
  simp only [allowedUpTo, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  exact iff_true_intro ⟨p.parts_pos hs, p.le_of_mem_parts hs⟩

/-- `PaperLib.Nat.Partition.oddPartMultSumCompute` computes
`PaperLib.Nat.Partition.oddPartMultSum` for all `k` and `n`. -/
theorem oddPartMultSumCompute_eq (k n : ℕ) : oddPartMultSumCompute k n = oddPartMultSum k n := by
  have heq : oddPartMultSumCompute k n =
      ((dpFold (fun s ↦ s % 2 == 1) k n n).getD k []).getD n 0 := rfl
  rw [heq, (dpFold_spec (fun s ↦ s % 2 == 1) k n n).2 k le_rfl n le_rfl,
    oddPartMultSum_eq_partMultSumOn_odd]
  classical
  rw [partMultSumOn_eq_sum_filter, partMultSumOn_eq_sum_filter]
  congr 1
  refine Finset.filter_congr fun p _ ↦ forall₂_congr fun s hs ↦ ?_
  simp only [allowedUpTo, Set.mem_ofPred_eq, beq_iff_eq, ← Nat.odd_iff]
  exact ⟨fun h ↦ h.2.2, fun hodd ↦ ⟨p.parts_pos hs, p.le_of_mem_parts hs, hodd⟩⟩

/-! ### Section 4: Thresholds, Diagonal Evaluations, Divisor Sums, and Witnesses -/

private theorem add_one_le_of_strictMono {k : ℕ} {s : Fin k → ℕ}
    (hmono : StrictMono s) (hpos : ∀ i, 1 ≤ s i) (i : Fin k) :
    i.val + 1 ≤ s i := by
  obtain ⟨j, hj⟩ := i
  induction j with
  | zero => exact hpos ⟨0, hj⟩
  | succ j ih =>
    have hj' : j < k := Nat.lt_of_succ_lt hj
    have hlt : s ⟨j, hj'⟩ < s ⟨j + 1, hj⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    have hle : j + 1 ≤ s ⟨j, hj'⟩ := ih hj'
    change j + 1 + 1 ≤ s ⟨j + 1, hj⟩
    omega

private theorem sum_fin_val_add_one (k : ℕ) :
    (∑ i : Fin k, (i.val + 1)) = k * (k + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1)]
  suffices h2 : 2 * (∑ j ∈ Finset.range k, (j + 1)) = k * (k + 1) by omega
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem sum_fin_two_mul_add_one (k : ℕ) :
    (∑ i : Fin k, (2 * i.val + 1)) = k ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 * j + 1)]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Any partition with `k` distinct part sizes has size at least $k(k+1)/2$, so
`partMultSum k n = 0` whenever `n < k * (k + 1) / 2`. -/
theorem partMultSum_eq_zero_of_lt_tri {k n : ℕ} (h : n < k * (k + 1) / 2) :
    partMultSum k n = 0 := by
  rw [partMultSum_eq_sum_strictChains (le_rfl : n ≤ n)]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  rw [mem_strictChains] at hs
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
  have htri : k * (k + 1) / 2 ≤ ∑ i : Fin k, m i * s i := by
    rw [← sum_fin_val_add_one k]
    refine Finset.sum_le_sum fun i _ ↦
      (add_one_le_of_strictMono hs.1 (fun j ↦ (hs.2 j).1) i).trans
        (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp (hm.1 i)).1)
  omega

/-- At the minimal triangular weight $n = k(k+1)/2$, the unique partition with `k` distinct part
sizes is $1 + 2 + \cdots + k$, so `partMultSum k (k * (k + 1) / 2) = 1`. -/
@[simp, grind =]
theorem partMultSum_tri (k : ℕ) : partMultSum k (k * (k + 1) / 2) = 1 := by
  let T := k * (k + 1) / 2
  rw [partMultSum_eq_sum_strictChains (le_rfl : T ≤ T)]
  let s₀ : Fin k → ℕ := fun i ↦ i.val + 1
  let m₀ : Fin k → ℕ := fun _ ↦ 1
  have hs₀_le : ∀ i : Fin k, s₀ i ≤ T := fun i ↦ by
    change i.val + 1 ≤ k * (k + 1) / 2
    rw [← sum_fin_val_add_one k]
    exact Finset.single_le_sum (f := fun j : Fin k ↦ j.val + 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hs₀_mem : s₀ ∈ strictChains k T :=
    mem_strictChains.mpr ⟨fun _ _ hab ↦ Nat.add_lt_add_right hab 1,
      fun i ↦ ⟨Nat.succ_pos _, hs₀_le i⟩⟩
  have heq_iff : ∀ {s m : Fin k → ℕ}, StrictMono s → (∀ i, 1 ≤ s i) → (∀ i, 1 ≤ m i) →
      (∑ i, m i * s i) = T → s = s₀ ∧ m = m₀ := by
    intro s m hmono hs1 hm1 hsum
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)), s₀ i ≤ m i * s i := fun i _ ↦
      (add_one_le_of_strictMono hmono hs1 i).trans (Nat.le_mul_of_pos_left _ (hm1 i))
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp ((sum_fin_val_add_one k).trans hsum.symm)
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := hall i (Finset.mem_univ i)
      have hsi := add_one_le_of_strictMono hmono hs1 i
      have hms := Nat.le_mul_of_pos_left (s i) (hm1 i)
      dsimp [s₀] at hi ⊢; omega
    · have hi := hall i (Finset.mem_univ i)
      have hsi := add_one_le_of_strictMono hmono hs1 i
      have hms := Nat.le_mul_of_pos_left (s i) (hm1 i)
      dsimp [s₀] at hi
      have hs_eq : s i = i.val + 1 := by omega
      rw [hs_eq] at hi
      simpa [m₀] using
        Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i.val) (hi.symm.trans (one_mul _).symm)
  rw [Finset.sum_eq_single s₀]
  · have hm₀_mem : m₀ ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 T).filter
        (fun m ↦ ∑ i, m i * s₀ i = T) := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i ↦ Finset.mem_Icc.mpr ⟨le_rfl, (Nat.succ_pos i.val).trans_le (hs₀_le i)⟩,
        by simpa [m₀, s₀, T] using sum_fin_val_add_one k⟩
    rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ ?_) (fun h ↦ absurd hm₀_mem h)]
    · simp [m₀]
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
      exact absurd (heq_iff (fun _ _ hab ↦ Nat.add_lt_add_right hab 1)
        (fun _ ↦ Nat.succ_pos _) (fun i ↦ (Finset.mem_Icc.mp (hm.1 i)).1) hm.2).2 hne
  · intro s hs hne
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [mem_strictChains] at hs
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
    exact absurd (heq_iff hs.1 (fun i ↦ (hs.2 i).1)
      (fun i ↦ (Finset.mem_Icc.mp (hm.1 i)).1) hm.2).1 hne
  · exact fun h ↦ absurd hs₀_mem h

/-- For every `k ≥ 1` and every `n ≥ k * (k + 1) / 2`, there is at least one partition of `n` with
`k` distinct part sizes, so `1 ≤ partMultSum k n`. -/
theorem one_le_partMultSum_of_tri_le {k n : ℕ} (hk : 1 ≤ k) (h : k * (k + 1) / 2 ≤ n) :
    1 ≤ partMultSum k n := by
  let r := n - k * (k + 1) / 2
  let s : Fin k → ℕ := fun i ↦ if i.val = k - 1 then i.val + 1 + r else i.val + 1
  let m : Fin k → ℕ := fun _ ↦ 1
  have hmono : StrictMono s := fun a b hab ↦ by
    change (if a.val = k - 1 then a.val + 1 + r else a.val + 1) <
      if b.val = k - 1 then b.val + 1 + r else b.val + 1
    have : a.val < b.val := hab; have := b.isLt
    split_ifs <;> omega
  have hsum : (∑ i : Fin k, m i * s i) = n := by
    let i_last : Fin k := ⟨k - 1, by omega⟩
    have hterm : ∀ i : Fin k, m i * s i = (i.val + 1) + if i = i_last then r else 0 := fun i ↦ by
      have hiff : i.val = k - 1 ↔ i = i_last := by simp [i_last, Fin.ext_iff]
      split_ifs with hi
      · simp [m, s, hiff.mpr hi]
      · simp [m, s, mt hiff.mp hi]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, sum_fin_val_add_one]
    have hite : (∑ i : Fin k, if i = i_last then r else 0) = r := by
      rw [Finset.sum_eq_single i_last (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hite]
    omega
  let p := (strictChainDecompEquiv Set.univ k n).symm
    ⟨(s, m), hmono, fun i ↦ ⟨by dsimp [s]; split_ifs <;> omega, Set.mem_univ _⟩,
      fun _ ↦ Nat.one_pos, hsum⟩
  rw [partMultSum_def]
  exact (one_le_partMultProd p.val).trans (Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) p.property.1)

/-- Any partition into odd parts with `k` distinct part sizes has size at least $k^2$, so
`oddPartMultSum k n = 0` whenever `n < k ^ 2`. -/
theorem oddPartMultSum_eq_zero_of_lt_sq {k n : ℕ} (h : n < k ^ 2) :
    oddPartMultSum k n = 0 := by
  rw [oddPartMultSum_eq_sum_strictChains (N := n) (by omega)]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  rw [mem_strictChains] at hs
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
  have hsq : k ^ 2 ≤ ∑ i : Fin k, m i * (2 * s i - 1) := by
    rw [← sum_fin_two_mul_add_one k]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs_i := add_one_le_of_strictMono hs.1 (fun j ↦ (hs.2 j).1) i
    exact (show 2 * i.val + 1 ≤ 2 * s i - 1 by omega).trans
      (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp (hm.1 i)).1)
  omega

/-- At the minimal square weight $n = k^2$, the unique odd-parts partition with `k` distinct part
sizes is $1 + 3 + \cdots + (2k - 1)$, so `oddPartMultSum k (k ^ 2) = 1`. -/
@[simp, grind =]
theorem oddPartMultSum_sq (k : ℕ) : oddPartMultSum k (k ^ 2) = 1 := by
  rw [oddPartMultSum_eq_sum_strictChains (N := k ^ 2) (Nat.le_mul_of_pos_left _ Nat.two_pos)]
  let s₀ : Fin k → ℕ := fun i ↦ i.val + 1
  let m₀ : Fin k → ℕ := fun _ ↦ 1
  have hs₀_le : ∀ i : Fin k, s₀ i ≤ k ^ 2 := fun i ↦
    (Nat.succ_le_of_lt i.isLt).trans (Nat.le_self_pow two_ne_zero k)
  have hs₀_mem : s₀ ∈ strictChains k (k ^ 2) :=
    mem_strictChains.mpr ⟨fun _ _ hab ↦ Nat.add_lt_add_right hab 1,
      fun i ↦ ⟨Nat.succ_pos _, hs₀_le i⟩⟩
  have heq_iff : ∀ {s m : Fin k → ℕ}, StrictMono s → (∀ i, 1 ≤ s i) → (∀ i, 1 ≤ m i) →
      (∑ i, m i * (2 * s i - 1)) = k ^ 2 → s = s₀ ∧ m = m₀ := by
    intro s m hmono hs1 hm1 hsum
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        2 * i.val + 1 ≤ m i * (2 * s i - 1) := fun i _ ↦ by
      have hsi := add_one_le_of_strictMono hmono hs1 i
      exact (show 2 * i.val + 1 ≤ 2 * s i - 1 by omega).trans
        (Nat.le_mul_of_pos_left _ (hm1 i))
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp
      ((sum_fin_two_mul_add_one k).trans hsum.symm)
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := hall i (Finset.mem_univ i)
      have hsi := add_one_le_of_strictMono hmono hs1 i
      have hms := Nat.le_mul_of_pos_left (2 * s i - 1) (hm1 i)
      dsimp [s₀]; omega
    · have hi := hall i (Finset.mem_univ i)
      have hsi := add_one_le_of_strictMono hmono hs1 i
      have hms := Nat.le_mul_of_pos_left (2 * s i - 1) (hm1 i)
      have hs_eq : 2 * s i - 1 = 2 * i.val + 1 := by omega
      rw [hs_eq] at hi
      simpa [m₀] using Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2 * i.val))
        (hi.symm.trans (one_mul _).symm)
  rw [Finset.sum_eq_single s₀]
  · have hm₀_mem : m₀ ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 (2 * k ^ 2)).filter
        (fun m ↦ ∑ i, m i * (2 * s₀ i - 1) = k ^ 2) := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
      · have hle_i : i.val + 1 ≤ k ^ 2 := hs₀_le i
        change 1 ≤ 2 * k ^ 2
        omega
      · have hsimp : ∀ i : Fin k, m₀ i * (2 * s₀ i - 1) = 2 * i.val + 1 := fun i ↦ by
          dsimp [m₀, s₀]; omega
        simp_rw [hsimp]; exact sum_fin_two_mul_add_one k
    rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ ?_) (fun h ↦ absurd hm₀_mem h)]
    · simp [m₀]
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
      exact absurd (heq_iff (fun _ _ hab ↦ Nat.add_lt_add_right hab 1)
        (fun _ ↦ Nat.succ_pos _) (fun i ↦ (Finset.mem_Icc.mp (hm.1 i)).1) hm.2).2 hne
  · intro s hs hne
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [mem_strictChains] at hs
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
    exact absurd (heq_iff hs.1 (fun i ↦ (hs.2 i).1)
      (fun i ↦ (Finset.mem_Icc.mp (hm.1 i)).1) hm.2).1 hne
  · exact fun h ↦ absurd hs₀_mem h

/-- For every `k ≥ 1` and `r : ℕ`, there is at least one odd-parts partition of `k ^ 2 + 2 * r`
with `k` distinct part sizes, so `1 ≤ oddPartMultSum k (k ^ 2 + 2 * r)`. -/
theorem one_le_oddPartMultSum_sq_add_two_mul (k r : ℕ) (hk : 1 ≤ k) :
    1 ≤ oddPartMultSum k (k ^ 2 + 2 * r) := by
  let s : Fin k → ℕ := fun i ↦ if i.val = k - 1 then 2 * i.val + 1 + 2 * r else 2 * i.val + 1
  let m : Fin k → ℕ := fun _ ↦ 1
  have hmono : StrictMono s := fun a b hab ↦ by
    change (if a.val = k - 1 then 2 * a.val + 1 + 2 * r else 2 * a.val + 1) <
      if b.val = k - 1 then 2 * b.val + 1 + 2 * r else 2 * b.val + 1
    have : a.val < b.val := hab; have := b.isLt
    split_ifs <;> omega
  have hsodd : ∀ i : Fin k, 0 < s i ∧ s i ∈ {x | Odd x} := fun i ↦ by
    dsimp [s]
    split_ifs
    · exact ⟨by omega, ⟨i.val + r, by ring⟩⟩
    · exact ⟨by omega, ⟨i.val, rfl⟩⟩
  have hsum : (∑ i : Fin k, m i * s i) = k ^ 2 + 2 * r := by
    let i_last : Fin k := ⟨k - 1, by omega⟩
    have hterm : ∀ i : Fin k, m i * s i = (2 * i.val + 1) + if i = i_last then 2 * r else 0 :=
      fun i ↦ by
        have hiff : i.val = k - 1 ↔ i = i_last := by simp [i_last, Fin.ext_iff]
        split_ifs with hi
        · simp [m, s, hiff.mpr hi]
        · simp [m, s, mt hiff.mp hi]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, sum_fin_two_mul_add_one]
    have hite : (∑ i : Fin k, if i = i_last then 2 * r else 0) = 2 * r := by
      rw [Finset.sum_eq_single i_last (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hite]
  let p := (strictChainDecompEquiv {x | Odd x} k (k ^ 2 + 2 * r)).symm
    ⟨(s, m), hmono, hsodd, fun _ ↦ Nat.one_pos, hsum⟩
  have hp_mem : p.val ∈ odds (k ^ 2 + 2 * r) ∩ distinctPartSizes (k ^ 2 + 2 * r) k := by
    rw [Finset.mem_inter]
    refine ⟨?_, p.property.1⟩
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.not_even_iff_odd]
    exact p.property.2
  rw [oddPartMultSum_def]
  exact (one_le_partMultProd p.val).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp_mem)

private def singleDivisorPartition {n d : ℕ} (hd : d ∈ n.divisors) : n.Partition :=
  let ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
  { parts := Multiset.replicate (n / d) d
    parts_pos := fun {x} hx ↦
      (Multiset.mem_replicate.mp hx).2 ▸
        Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
    parts_sum := by
      rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hd_dvd] }

private theorem singleDivisorPartition_partMultProd {n d : ℕ} (hd : d ∈ n.divisors) :
    partMultProd (singleDivisorPartition hd) = n / d := by
  obtain ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos
  rw [partMultProd_eq_prod_count]
  change (∏ s ∈ (Multiset.replicate (n / d) d).toFinset,
    (Multiset.replicate (n / d) d).count s) = n / d
  have hfin : (Multiset.replicate (n / d) d).toFinset = {d} := by ext x; simp [hq_pos.ne']
  rw [hfin, Finset.prod_singleton, Multiset.count_replicate_self]

private theorem singleDivisorPartition_inj {n d₁ d₂ : ℕ} (hd₁ : d₁ ∈ n.divisors)
    (hd₂ : d₂ ∈ n.divisors)
    (heq : singleDivisorPartition hd₁ = singleDivisorPartition hd₂) : d₁ = d₂ := by
  obtain ⟨hd₁_dvd, hn⟩ := Nat.mem_divisors.mp hd₁
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁_dvd (Nat.pos_of_ne_zero hn)
  have hq₁_pos : 0 < n / d₁ :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd₁_dvd) hd₁_pos
  have hmem : d₁ ∈ Multiset.replicate (n / d₂) d₂ := by
    have hparts : Multiset.replicate (n / d₁) d₁ = Multiset.replicate (n / d₂) d₂ :=
      congrArg Partition.parts heq
    rw [← hparts]
    exact Multiset.mem_replicate.mpr ⟨hq₁_pos.ne', rfl⟩
  exact (Multiset.mem_replicate.mp hmem).2

/-- At `k = 1`, `partMultSum 1 n` equals the sum-of-divisors arithmetic function
`ArithmeticFunction.sigma 1 n`. -/
theorem partMultSum_one (n : ℕ) : partMultSum 1 n = ArithmeticFunction.sigma 1 n := by
  rw [partMultSum_def, ArithmeticFunction.sigma_apply]
  have hsum_div :
      (∑ p ∈ distinctPartSizes n 1, partMultProd p) = ∑ d ∈ n.divisors, n / d := by
    symm
    refine Finset.sum_bij (fun d hd ↦ singleDivisorPartition hd)
      (fun d hd ↦ mem_distinctPartSizes_one_iff.mpr ⟨d, hd, rfl⟩)
      (fun _ hd₁ _ hd₂ heq ↦ singleDivisorPartition_inj hd₁ hd₂ heq)
      (fun p hp ↦ ?_)
      (fun _ hd ↦ (singleDivisorPartition_partMultProd hd).symm)
    obtain ⟨d, hd, hparts⟩ := mem_distinctPartSizes_one_iff.mp hp
    exact ⟨d, hd, Nat.Partition.ext hparts.symm⟩
  rw [hsum_div]
  simpa using Nat.sum_div_divisors n id

/-- At `k = 1`, `oddPartMultSum 1 n` equals `∑ d ∈ n.divisors.filter Odd, n / d`. -/
theorem oddPartMultSum_one (n : ℕ) :
    oddPartMultSum 1 n = ∑ d ∈ n.divisors.filter Odd, n / d := by
  rw [oddPartMultSum_def]
  symm
  refine Finset.sum_bij (fun d hd ↦ singleDivisorPartition (Finset.mem_filter.mp hd).1) ?_
    (fun _ hd₁ _ hd₂ heq ↦
      singleDivisorPartition_inj (Finset.mem_filter.mp hd₁).1 (Finset.mem_filter.mp hd₂).1 heq)
    ?_ (fun _ hd ↦ (singleDivisorPartition_partMultProd (Finset.mem_filter.mp hd).1).symm)
  · intro d hd
    obtain ⟨hd_div, hd_odd⟩ := Finset.mem_filter.mp hd
    rw [Finset.mem_inter]
    refine ⟨?_, mem_distinctPartSizes_one_iff.mpr ⟨d, hd_div, rfl⟩⟩
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.not_even_iff_odd]
    exact fun x hx ↦ (Multiset.mem_replicate.mp hx).2 ▸ hd_odd
  · intro p hp
    obtain ⟨hp_odd, hp_one⟩ := Finset.mem_inter.mp hp
    obtain ⟨d, hd, hparts⟩ := mem_distinctPartSizes_one_iff.mp hp_one
    obtain ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos
    have hd_mem : d ∈ p.parts := hparts ▸ Multiset.mem_replicate.mpr ⟨hq_pos.ne', rfl⟩
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.not_even_iff_odd] at hp_odd
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hp_odd d hd_mem⟩, Nat.Partition.ext hparts.symm⟩

/-- Non-vacuity and separation witnesses for `PaperLib.Nat.Partition.partMultProd` on
`(4 : ℕ).Partition`: `partMultProd (indiscrete 4) = 1` whereas
`partMultProd (TauCeti.Nat.Partition.ones 4) = 4 > 1`. -/
theorem exists_partMultProd_eq_one_and_gt_one :
    (∃ p : (4 : ℕ).Partition, partMultProd p = 1) ∧
      (∃ q : (4 : ℕ).Partition, 1 < partMultProd q) :=
  ⟨⟨indiscrete 4, partMultProd_indiscrete 4⟩,
    ⟨TauCeti.Nat.Partition.ones 4, by rw [partMultProd_ones (by omega)]; omega⟩⟩

/-- Concrete separation witness at `(k, n) = (2, 4)`: `partMultSum 2 4 = 3` (contributions `2`
from `2 + 1 + 1` and `1` from `3 + 1`), whereas `oddPartMultSum 2 4 = 1` (contribution `1` from
`3 + 1`). -/
theorem partMultSum_two_four_ne_oddPartMultSum_two_four :
    partMultSum 2 4 = 3 ∧ oddPartMultSum 2 4 = 1 ∧ partMultSum 2 4 ≠ oddPartMultSum 2 4 := by
  have h1 : partMultSum 2 4 = 3 := by
    rw [← partMultSumCompute_eq]
    decide
  have h2 : oddPartMultSum 2 4 = 1 := by
    rw [← oddPartMultSumCompute_eq]
    decide
  exact ⟨h1, h2, by omega⟩

end PaperLib.Nat.Partition
