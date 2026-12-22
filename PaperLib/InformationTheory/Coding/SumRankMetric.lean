module

public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sum-Rank-Metric Codes, Singleton Bound, and Maximum Sum-Rank Distance Codes

This module develops the general theory of sum-rank-metric codes over arbitrary fields $F$
(following Nóbrega--Uchoa-Filho, Martínez-Peñas, and Byrne--Gluesing-Luerssen--Ravagnani):

1. **Sum-rank weight, distance, and minimum distance (`SumRankMetric`)**:
   - `SumRankMetric.sumRankWeight x`: sum $\sum_{i \in \iota} \mathrm{rank}(x_i)$ of block matrix
     ranks for a tuple $x \in \prod_{i \in \iota} M_{\mu_i \times \nu_i}(R)$.
   - `SumRankMetric.sumRankDist x y`: sum-rank distance $\mathrm{wt}_{sr}(x - y)$.
   - `SumRankMetric.minSumRankDist C`: minimum sum-rank distance
     $\min_{x \neq y \in C} d_{sr}(x, y)$ of a code
     $C \subseteq \prod_{i \in \iota} M_{\mu_i \times \nu_i}(R)$.
2. **Sum-rank Singleton bound and MSRD codes**:
   - `SumRankMetric.sumRankSingletonDim n m j δ`: the Singleton dimension exponent
     $\sum_{i = j}^{t - 1} n_i m_i - m_j \delta$ for block sizes $(n_i, m_i)_{i < t}$ and
     minimum distance decomposition $d_{sr} = \sum_{i < j} n_i + \delta + 1$ ($0 \le \delta < n_j$).
   - `SumRankMetric.existsUnique_block_decomp`: existence and uniqueness of the block-index
     decomposition $d = \sum_{i < j} n_i + \delta + 1$ ($0 \le \delta < n_j$) for every
     $1 \le d \le \sum_{i < t} n_i$.
   - `SumRankMetric.finrank_le_sumRankSingletonDim`: the sum-rank Singleton bound
     $\dim_F C \le \sum_{i = j}^{t - 1} n_i m_i - m_j \delta$ for every nonzero $F$-linear
     sum-rank-metric code $C$.
   - `SumRankMetric.IsMSRD`: predicate asserting that a nonzero $F$-linear sum-rank-metric code
     attains equality in the sum-rank Singleton bound.

## Main declarations

* `SumRankMetric.sumRankWeight`, `SumRankMetric.sumRankWeight_def`,
  `SumRankMetric.sumRankWeight_zero`, `SumRankMetric.sumRankWeight_eq_zero_iff`,
  `SumRankMetric.sumRankWeight_neg`, `SumRankMetric.sumRankWeight_add_le`: sum-rank weight.
* `SumRankMetric.sumRankDist`, `SumRankMetric.sumRankDist_def`,
  `SumRankMetric.sumRankDist_self`, `SumRankMetric.sumRankDist_comm`,
  `SumRankMetric.sumRankDist_triangle`: sum-rank metric properties.
* `SumRankMetric.minSumRankDist`, `SumRankMetric.minSumRankDist_def`,
  `SumRankMetric.minSumRankDist_submodule_eq_sInf_weight`,
  `SumRankMetric.le_minSumRankDist_iff_forall_ne_zero`,
  `SumRankMetric.minSumRankDist_pos_of_ne_bot`: minimum sum-rank distance of general and linear
  codes.
* `SumRankMetric.sumRankSingletonDim`, `SumRankMetric.existsUnique_block_decomp`,
  `SumRankMetric.finrank_le_sumRankSingletonDim`, `SumRankMetric.IsMSRD`,
  `SumRankMetric.isMSRD_iff`, `SumRankMetric.IsMSRD.card_eq`: sum-rank Singleton bound and MSRD
  codes.

## References

* Hao Chen, *Linear MSRD codes with Various Matrix Sizes and Unrestricted Lengths*,
  arXiv:2206.02330 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

namespace SumRankMetric

section WeightAndDistance

variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*}

/-- The **sum-rank weight** $\mathrm{wt}_{sr}(x) = \sum_{i \in \iota} \mathrm{rank}(x_i)$ of a
block matrix tuple $x \in \prod_{i \in \iota} M_{\mu_i \times \nu_i}(R)$. -/
noncomputable def sumRankWeight {R : Type*} [CommSemiring R]
    (x : ∀ i : ι, Matrix (μ i) (ν i) R) : ℕ :=
  ∑ i : ι, (x i).rank

/-- Unfolding equation for `SumRankMetric.sumRankWeight`. -/
theorem sumRankWeight_def {R : Type*} [CommSemiring R] (x : ∀ i : ι, Matrix (μ i) (ν i) R) :
    sumRankWeight x = ∑ i : ι, (x i).rank := rfl

@[simp, grind =]
theorem sumRankWeight_zero {R : Type*} [CommSemiring R] [Nontrivial R] :
    sumRankWeight (0 : ∀ i : ι, Matrix (μ i) (ν i) R) = 0 := by
  simp [sumRankWeight_def]

@[simp, grind =]
theorem sumRankWeight_neg {R : Type*} [CommRing R] [∀ i, Finite (ν i)]
    (x : ∀ i : ι, Matrix (μ i) (ν i) R) :
    sumRankWeight (-x) = sumRankWeight x := by
  simp [sumRankWeight_def, Matrix.rank_neg]

/-- Triangle inequality for the sum-rank weight over a field. -/
theorem sumRankWeight_add_le {F : Type*} [Field F] [∀ i, Finite (ν i)]
    (x y : ∀ i : ι, Matrix (μ i) (ν i) F) :
    sumRankWeight (x + y) ≤ sumRankWeight x + sumRankWeight y := by
  simp only [sumRankWeight_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Matrix.rank_add_le (x i) (y i)

/-- Over a field, `sumRankWeight x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem sumRankWeight_eq_zero_iff {F : Type*} [Field F] [∀ i, Finite (ν i)]
    (x : ∀ i : ι, Matrix (μ i) (ν i) F) :
    sumRankWeight x = 0 ↔ x = 0 := by
  simp only [sumRankWeight_def, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Matrix.rank_eq_zero_iff, funext_iff, Pi.zero_apply]

/-- Upper bound on the sum-rank weight by the sum of block row/column dimensions. -/
theorem sumRankWeight_le_sum_min_card {F : Type*} [Field F] [∀ i, Fintype (μ i)]
    [∀ i, Fintype (ν i)] (x : ∀ i : ι, Matrix (μ i) (ν i) F) :
    sumRankWeight x ≤ ∑ i : ι, min (Fintype.card (μ i)) (Fintype.card (ν i)) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact le_min (x i).rank_le_card_height (x i).rank_le_card_width

/-- The **sum-rank distance** $d_{sr}(x, y) = \mathrm{wt}_{sr}(x - y)$ between two block matrix
tuples $x, y \in \prod_{i \in \iota} M_{\mu_i \times \nu_i}(R)$. -/
noncomputable def sumRankDist {R : Type*} [CommRing R]
    (x y : ∀ i : ι, Matrix (μ i) (ν i) R) : ℕ :=
  sumRankWeight (x - y)

/-- Unfolding equation for `SumRankMetric.sumRankDist`. -/
theorem sumRankDist_def {R : Type*} [CommRing R] (x y : ∀ i : ι, Matrix (μ i) (ν i) R) :
    sumRankDist x y = sumRankWeight (x - y) := rfl

@[simp, grind =]
theorem sumRankDist_self {R : Type*} [CommRing R] [Nontrivial R]
    (x : ∀ i : ι, Matrix (μ i) (ν i) R) :
    sumRankDist x x = 0 := by
  simp [sumRankDist_def]

@[simp]
theorem sumRankDist_zero_right {R : Type*} [CommRing R] (x : ∀ i : ι, Matrix (μ i) (ν i) R) :
    sumRankDist x 0 = sumRankWeight x := by
  simp [sumRankDist_def]

@[simp]
theorem sumRankDist_zero_left {R : Type*} [CommRing R] [∀ i, Finite (ν i)]
    (x : ∀ i : ι, Matrix (μ i) (ν i) R) :
    sumRankDist 0 x = sumRankWeight x := by
  simp [sumRankDist_def]

/-- Symmetry of the sum-rank distance. -/
theorem sumRankDist_comm {R : Type*} [CommRing R] [∀ i, Finite (ν i)]
    (x y : ∀ i : ι, Matrix (μ i) (ν i) R) :
    sumRankDist x y = sumRankDist y x := by
  rw [sumRankDist_def, sumRankDist_def, ← neg_sub, sumRankWeight_neg]

/-- Triangle inequality for the sum-rank distance over a field. -/
theorem sumRankDist_triangle {F : Type*} [Field F] [∀ i, Finite (ν i)]
    (x y z : ∀ i : ι, Matrix (μ i) (ν i) F) :
    sumRankDist x z ≤ sumRankDist x y + sumRankDist y z := by
  rw [sumRankDist_def, sumRankDist_def, sumRankDist_def, ← sub_add_sub_cancel x y z]
  exact sumRankWeight_add_le (x - y) (y - z)

/-- The **minimum sum-rank distance** $d_{sr}(C) = \min_{x \neq y \in C} d_{sr}(x, y)$ of a
sum-rank-metric code $C \subseteq \prod_{i \in \iota} M_{\mu_i \times \nu_i}(R)$ (with the
standard `sInf ∅ = 0` convention when $|C| \le 1$). -/
noncomputable def minSumRankDist {R : Type*} [CommRing R]
    (C : Set (∀ i : ι, Matrix (μ i) (ν i) R)) : ℕ :=
  sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ sumRankDist x y = d}

/-- Unfolding equation for `SumRankMetric.minSumRankDist`. -/
theorem minSumRankDist_def {R : Type*} [CommRing R]
    (C : Set (∀ i : ι, Matrix (μ i) (ν i) R)) :
    minSumRankDist C = sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ sumRankDist x y = d} := rfl

/-- For a linear sum-rank-metric code $C$, `minSumRankDist C` equals the infimum of
`sumRankWeight x` over all nonzero codewords $x \in C \setminus \{0\}$. -/
theorem minSumRankDist_submodule_eq_sInf_weight {F : Type*} [Field F]
    (C : Submodule F (∀ i : ι, Matrix (μ i) (ν i) F)) :
    minSumRankDist (C : Set (∀ i : ι, Matrix (μ i) (ν i) F)) =
      sInf {d : ℕ | ∃ x ∈ C, x ≠ 0 ∧ sumRankWeight x = d} := by
  rw [minSumRankDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, rfl⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨x, hx, 0, C.zero_mem, hx0, by simp⟩

@[simp]
theorem minSumRankDist_singleton {R : Type*} [CommRing R]
    (x : ∀ i : ι, Matrix (μ i) (ν i) R) :
    minSumRankDist ({x} : Set (∀ i : ι, Matrix (μ i) (ν i) R)) = 0 := by
  rw [minSumRankDist_def]
  have hemp : {d : ℕ | ∃ a ∈ ({x} : Set _), ∃ b ∈ ({x} : Set _), a ≠ b ∧ sumRankDist a b = d} =
      ∅ := by
    ext d
    simp
  rw [hemp, Nat.sInf_empty]

/-- The zero submodule has minimum sum-rank distance `0`. -/
theorem minSumRankDist_bot {F : Type*} [Field F] :
    minSumRankDist ((⊥ : Submodule F (∀ i : ι, Matrix (μ i) (ν i) F)) :
      Set (∀ i : ι, Matrix (μ i) (ν i) F)) = 0 := by
  simp

/-- Every nonzero codeword in a linear code has sum-rank weight at least `minSumRankDist C`. -/
theorem minSumRankDist_le_weight_of_mem {F : Type*} [Field F]
    {C : Submodule F (∀ i : ι, Matrix (μ i) (ν i) F)}
    {x : ∀ i : ι, Matrix (μ i) (ν i) F} (hx : x ∈ C) (hne : x ≠ 0) :
    minSumRankDist (C : Set (∀ i : ι, Matrix (μ i) (ν i) F)) ≤ sumRankWeight x := by
  rw [minSumRankDist_submodule_eq_sInf_weight]
  exact Nat.sInf_le (Set.mem_ofPred_eq.mpr ⟨x, hx, hne, rfl⟩)

/-- A nonzero linear sum-rank-metric code contains a nonzero codeword achieving
`minSumRankDist C`. -/
theorem exists_mem_ne_zero_weight_eq_minSumRankDist {F : Type*} [Field F]
    {C : Submodule F (∀ i : ι, Matrix (μ i) (ν i) F)} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧
      sumRankWeight x = minSumRankDist (C : Set (∀ i : ι, Matrix (μ i) (ν i) F)) := by
  rw [minSumRankDist_submodule_eq_sInf_weight]
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hmem : sumRankWeight x ∈ {d : ℕ | ∃ y ∈ C, y ≠ 0 ∧ sumRankWeight y = d} :=
    Set.mem_ofPred_eq.mpr ⟨x, hx, hne, rfl⟩
  exact Nat.sInf_mem ⟨sumRankWeight x, hmem⟩

/-- Characterization of `d ≤ minSumRankDist C` for a nonzero linear sum-rank-metric code. -/
theorem le_minSumRankDist_iff_forall_ne_zero {F : Type*} [Field F]
    {C : Submodule F (∀ i : ι, Matrix (μ i) (ν i) F)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minSumRankDist (C : Set (∀ i : ι, Matrix (μ i) (ν i) F)) ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ sumRankWeight x := by
  constructor
  · intro hd x hx hne
    exact hd.trans (minSumRankDist_le_weight_of_mem hx hne)
  · intro hall
    obtain ⟨x, hx, hne, hwt⟩ := exists_mem_ne_zero_weight_eq_minSumRankDist hC
    rw [← hwt]
    exact hall x hx hne

/-- A nonzero linear sum-rank-metric code has positive minimum sum-rank distance. -/
theorem minSumRankDist_pos_of_ne_bot {F : Type*} [Field F] [∀ i, Finite (ν i)]
    {C : Submodule F (∀ i : ι, Matrix (μ i) (ν i) F)} (hC : C ≠ ⊥) :
    1 ≤ minSumRankDist (C : Set (∀ i : ι, Matrix (μ i) (ν i) F)) := by
  obtain ⟨x, hx, hne, hwt⟩ := exists_mem_ne_zero_weight_eq_minSumRankDist hC
  rw [← hwt]
  have h0 : sumRankWeight x ≠ 0 := by rwa [ne_eq, sumRankWeight_eq_zero_iff]
  omega

/-- Upper bound on the minimum sum-rank distance by the sum of block dimensions. -/
theorem minSumRankDist_le_sum_min_card {F : Type*} [Field F] [∀ i, Fintype (μ i)]
    [∀ i, Fintype (ν i)] {C : Submodule F (∀ i : ι, Matrix (μ i) (ν i) F)} (hC : C ≠ ⊥) :
    minSumRankDist (C : Set (∀ i : ι, Matrix (μ i) (ν i) F)) ≤
      ∑ i : ι, min (Fintype.card (μ i)) (Fintype.card (ν i)) := by
  obtain ⟨x, hx, hne, hwt⟩ := exists_mem_ne_zero_weight_eq_minSumRankDist hC
  rw [← hwt]
  exact sumRankWeight_le_sum_min_card x

end WeightAndDistance

section SingletonAndMSRD

/-- The **sum-rank Singleton dimension bound** $\sum_{i = j}^{t - 1} n_i m_i - m_j \delta$ for
block matrix dimensions $(n_i, m_i)_{i < t}$ and distance decomposition
$d_{sr} = \sum_{i < j} n_i + \delta + 1$ ($0 \le \delta < n_j$). -/
def sumRankSingletonDim {t : ℕ} (n m : Fin t → ℕ) (j : Fin t) (δ : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ici j, n i * m i - m j * δ

/-- Unfolding equation for `SumRankMetric.sumRankSingletonDim`. -/
theorem sumRankSingletonDim_def {t : ℕ} (n m : Fin t → ℕ) (j : Fin t) (δ : ℕ) :
    sumRankSingletonDim n m j δ = ∑ i ∈ Finset.Ici j, n i * m i - m j * δ := rfl

/-- Splitting `sumRankSingletonDim` at block `j` into `(n j - δ) * m j + ∑ i > j, n i * m i`
when `δ ≤ n j`. -/
theorem sumRankSingletonDim_eq_add {t : ℕ} (n m : Fin t → ℕ) (j : Fin t) {δ : ℕ} (hδ : δ ≤ n j) :
    sumRankSingletonDim n m j δ = (n j - δ) * m j + ∑ i ∈ Finset.Ioi j, n i * m i := by
  have hIci : Finset.Ici j = insert j (Finset.Ioi j) := by
    ext x
    simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]
    omega
  rw [sumRankSingletonDim_def, hIci, Finset.sum_insert Finset.notMem_Ioi_self, Nat.sub_mul,
    Nat.mul_comm (m j) δ]
  have hle : δ * m j ≤ n j * m j := Nat.mul_le_mul_right (m j) hδ
  omega

/-- Auxiliary existence of the block index decomposition `d = ∑ i < j, n i + δ + 1` with `δ < n j`
by induction on `t`. -/
private theorem exists_block_decomp_aux :
    ∀ (t : ℕ) (n : Fin t → ℕ) (d : ℕ), 1 ≤ d → d ≤ ∑ i : Fin t, n i →
      ∃ (j : Fin t) (δ : ℕ), δ < n j ∧ d = ∑ i ∈ Finset.Iio j, n i + δ + 1
  | 0, _, d, hd1, hd2 => by simp at hd2; omega
  | t + 1, n, d, hd1, hd2 => by
      by_cases h0 : d ≤ n 0
      · refine ⟨0, d - 1, by omega, ?_⟩
        have hIio0 : (Finset.Iio (0 : Fin (t + 1))) = ∅ := by
          ext x
          simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]
          exact Fin.not_lt_zero x
        rw [hIio0, Finset.sum_empty, zero_add]
        omega
      · push Not at h0
        rw [Fin.sum_univ_succ] at hd2
        obtain ⟨j', δ, hδ, heq⟩ :=
          exists_block_decomp_aux t (fun k ↦ n k.succ) (d - n 0) (by omega) (by omega)
        refine ⟨j'.succ, δ, hδ, ?_⟩
        have hIio : ∑ i ∈ Finset.Iio j'.succ, n i = n 0 + ∑ k ∈ Finset.Iio j', n k.succ := by
          let emb : Fin t ↪ Fin (t + 1) := ⟨Fin.succ, Fin.succ_injective t⟩
          have hset : Finset.Iio j'.succ = insert 0 ((Finset.Iio j').map emb) := by
            ext x
            refine Fin.cases ?_ ?_ x
            · simp [emb]
            · intro k
              simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map, emb,
                Function.Embedding.coeFn_mk, Fin.succ_ne_zero, false_or, Fin.succ_inj,
                Fin.succ_lt_succ_iff]
              constructor
              · intro hk
                exact ⟨k, hk, rfl⟩
              · rintro ⟨a, ha, rfl⟩
                exact ha
          rw [hset, Finset.sum_insert (by simp [emb]), Finset.sum_map]
          rfl
        rw [hIio]
        omega

/-- **Unique block decomposition of minimum sum-rank distance**: for any positive integer
$1 \le d \le \sum_{i < t} n_i$, there exists a unique pair $(j, \delta)$ with $j : \mathrm{Fin}\,t$
and $\delta < n_j$ such that $d = \sum_{i < j} n_i + \delta + 1$. -/
theorem existsUnique_block_decomp {t : ℕ} (n : Fin t → ℕ) {d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ ∑ i : Fin t, n i) :
    ∃! p : Fin t × ℕ, p.2 < n p.1 ∧ d = ∑ i ∈ Finset.Iio p.1, n i + p.2 + 1 := by
  obtain ⟨j, δ, hδ, heq⟩ := exists_block_decomp_aux t n d hd1 hd2
  refine ⟨(j, δ), ⟨hδ, heq⟩, ?_⟩
  rintro ⟨j', δ'⟩ ⟨hδ', heq'⟩
  have hlt : ∀ {a b : Fin t} {da db : ℕ}, da < n a → a < b →
      ∑ i ∈ Finset.Iio a, n i + da + 1 < ∑ i ∈ Finset.Iio b, n i + db + 1 := by
    intro a b da db hda hab
    have hsub : insert a (Finset.Iio a) ⊆ Finset.Iio b := by
      intro x hx
      rw [Finset.mem_Iio]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hab
      · exact lt_trans (Finset.mem_Iio.mp hx') hab
    have hsum := Finset.sum_le_sum_of_subset (f := n) hsub
    rw [Finset.sum_insert Finset.notMem_Iio_self] at hsum
    omega
  have hj : j' = j := by
    rcases lt_trichotomy j' j with h1 | rfl | h2
    · exact absurd (heq'.symm.trans heq) (hlt hδ' h1).ne
    · rfl
    · exact absurd (heq.symm.trans heq') (hlt hδ h2).ne
  subst hj
  have hδ_eq : δ' = δ := by
    dsimp only at heq'
    omega
  subst hδ_eq
  rfl

/-- Auxiliary rank bound: a matrix whose rows at index `≥ δ` all vanish has rank at most `δ`. -/
private theorem rank_le_of_row_eq_zero {F : Type*} [Field F] {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) F) {δ : ℕ} (hδ : δ ≤ r)
    (hzero : ∀ i : Fin r, δ ≤ i.val → A i = 0) :
    A.rank ≤ δ := by
  let B : Matrix (Fin δ) (Fin c) F := Matrix.of fun i k ↦ A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hδ⟩ k
  let P : Matrix (Fin r) (Fin δ) F := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  have hPB : P * B = A := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [P, B, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases hi : i.val < δ
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp
      · intro b _ hb
        have hne : i.val ≠ b.val := fun h ↦ hb (Fin.ext h.symm)
        exact ite_eq_right hne
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · have h0 : ∑ b : Fin δ, (if i.val =
        b.val then A ⟨b.val, Nat.lt_of_lt_of_le b.isLt hδ⟩ k else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by omega)
      simp [h0, congr_fun (hzero i (by omega)) k]
  rw [← hPB]
  exact (Matrix.rank_mul_le_right P B).trans (by simpa using B.rank_le_card_height)

/-- **Sum-rank Singleton bound** (Martínez-Peñas 2018; Byrne--Gluesing-Luerssen--Ravagnani 2021,
Theorem III.2): if $C \le \prod_{i < t} M_{n_i \times m_i}(F)$ is an $F$-linear
sum-rank-metric code whose minimum sum-rank distance satisfies
$d_{sr}(C) \ge \sum_{i < j} n_i + \delta + 1$ with $0 \le \delta < n_j$, then
$$\dim_F C \le \sum_{i = j}^{t - 1} n_i m_i - m_j \delta.$$ -/
theorem finrank_le_sumRankSingletonDim {F : Type*} [Field F] {t : ℕ} {n m : Fin t → ℕ}
    (C : Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F))
    {j : Fin t} {δ : ℕ} (hδ : δ < n j)
    (hd : ∑ i ∈ Finset.Iio j, n i + δ + 1 ≤
      minSumRankDist (C : Set (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F))) :
    Module.finrank F C ≤ sumRankSingletonDim n m j δ := by
  let Tail := Matrix (Fin (n j - δ)) (Fin (m j)) F ×
    ∀ i : {i : Fin t // j < i}, Matrix (Fin (n i.val)) (Fin (m i.val)) F
  let π : (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F) →ₗ[F] Tail :=
    { toFun := fun x ↦
        (Matrix.of fun r c ↦ x j ⟨δ + r.val, by omega⟩ c, fun i ↦ x i.val)
      map_add' := fun x y ↦ by
        ext <;> rfl
      map_smul' := fun a x ↦ by
        ext <;> rfl }
  have hinj : Function.Injective (π.domRestrict C) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
    by_contra hx0
    have hx_ne : (x : ∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F) ≠ 0 :=
      Submodule.coe_eq_zero.not.mpr hx0
    have hwt_ge : ∑ i ∈ Finset.Iio j, n i + δ + 1 ≤
        sumRankWeight (x : ∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F) :=
      hd.trans (minSumRankDist_le_weight_of_mem x.property hx_ne)
    have hsplit : sumRankWeight (x : ∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F) =
        ∑ i ∈ Finset.Iio j, (x.val i).rank + (x.val j).rank +
          ∑ i ∈ Finset.Ioi j, (x.val i).rank := by
      rw [sumRankWeight_def]
      have huniv : (Finset.univ : Finset (Fin t)) =
          Finset.Iio j ∪ insert j (Finset.Ioi j) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
          Finset.mem_Ioi, true_iff]
        omega
      rw [huniv, Finset.sum_union, Finset.sum_insert Finset.notMem_Ioi_self]
      · omega
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Iio] at hi1
        simp only [Finset.mem_insert, Finset.mem_Ioi] at hi2
        omega
    have hlt_j : ∑ i ∈ Finset.Iio j, (x.val i).rank ≤ ∑ i ∈ Finset.Iio j, n i :=
      Finset.sum_le_sum fun i _ ↦ by simpa using (x.val i).rank_le_card_height
    have heq_j : (x.val j).rank ≤ δ := by
      refine rank_le_of_row_eq_zero (x.val j) hδ.le fun r hr ↦ ?_
      ext c
      have hrc := congr_fun (congr_fun (congr_arg Prod.fst hx) ⟨r.val - δ, by omega⟩) c
      dsimp [π] at hrc
      have hidx : (⟨δ + (r.val - δ), by omega⟩ : Fin (n j)) = r :=
        Fin.ext (Nat.add_sub_of_le hr)
      rw [hidx] at hrc
      exact hrc
    have hgt_j : ∑ i ∈ Finset.Ioi j, (x.val i).rank = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_eq := congr_fun (congr_arg Prod.snd hx) ⟨i, Finset.mem_Ioi.mp hi⟩
      dsimp [π] at hi_eq
      rw [hi_eq, Matrix.rank_zero]
    omega
  have hle_tail : Module.finrank F C ≤ Module.finrank F Tail :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hfin_tail : Module.finrank F Tail = sumRankSingletonDim n m j δ := by
    rw [sumRankSingletonDim_eq_add n m j hδ.le]
    dsimp [Tail]
    rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self, mul_one, Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have hsum : ∑ i : {i : Fin t // j < i}, n i.val * m i.val =
        ∑ i ∈ Finset.Ioi j, n i * m i := by
      rw [← Finset.sum_coe_sort (Finset.Ioi j) (fun i ↦ n i * m i)]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun i ↦ Finset.mem_Ioi.symm)
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hsum]
  exact hle_tail.trans_eq hfin_tail

/-- A nonzero $F$-linear sum-rank-metric code $C \le \prod_{i < t} M_{n_i \times m_i}(F)$ is a
**maximum sum-rank distance (MSRD)** code if its $F$-dimension attains the sum-rank Singleton
bound $\sum_{i = j}^{t - 1} n_i m_i - m_j \delta$ for every block decomposition
$d_{sr}(C) = \sum_{i < j} n_i + \delta + 1$ ($0 \le \delta < n_j$). -/
def IsMSRD {F : Type*} [Field F] {t : ℕ} (n m : Fin t → ℕ)
    (C : Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)) : Prop :=
  C ≠ ⊥ ∧ ∀ (j : Fin t) (δ : ℕ), δ < n j →
    minSumRankDist (C : Set (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)) =
      ∑ i ∈ Finset.Iio j, n i + δ + 1 →
    Module.finrank F C = sumRankSingletonDim n m j δ

/-- Unfolding characterization of `SumRankMetric.IsMSRD`. -/
theorem isMSRD_iff {F : Type*} [Field F] {t : ℕ} {n m : Fin t → ℕ}
    {C : Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)} :
    IsMSRD n m C ↔ C ≠ ⊥ ∧ ∀ (j : Fin t) (δ : ℕ), δ < n j →
      minSumRankDist (C : Set (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)) =
        ∑ i ∈ Finset.Iio j, n i + δ + 1 →
      Module.finrank F C = sumRankSingletonDim n m j δ := Iff.rfl

/-- Constructor for `IsMSRD` from a single block decomposition
$d_{sr}(C) = \sum_{i < j} n_i + \delta + 1$ ($0 \le \delta < n_j$) attaining
$\dim_F C = \mathrm{sumRankSingletonDim}\,n\,m\,j\,\delta$. -/
theorem isMSRD_of_decomp {F : Type*} [Field F] {t : ℕ} {n m : Fin t → ℕ}
    {C : Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)} (hC : C ≠ ⊥)
    {j : Fin t} {δ : ℕ} (hδ : δ < n j)
    (hd : minSumRankDist (C : Set (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)) =
      ∑ i ∈ Finset.Iio j, n i + δ + 1)
    (hdim : Module.finrank F C = sumRankSingletonDim n m j δ) :
    IsMSRD n m C := by
  refine ⟨hC, fun j' δ' hδ' hd' ↦ ?_⟩
  have h1 : 1 ≤ minSumRankDist (C : Set (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)) := by
    omega
  have h2 : minSumRankDist (C : Set (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)) ≤
      ∑ i : Fin t, n i := by
    refine (minSumRankDist_le_sum_min_card hC).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simp
  obtain ⟨_, _, huniq⟩ := existsUnique_block_decomp n h1 h2
  have hp1 : (j, δ) = (j', δ') :=
    (huniq (j, δ) ⟨hδ, hd⟩).trans (huniq (j', δ') ⟨hδ', hd'⟩).symm
  cases hp1
  exact hdim

/-- Over a finite field $F$, an MSRD code with $d_{sr}(C) = \sum_{i < j} n_i + \delta + 1$
($0 \le \delta < n_j$) has cardinality $|C| = |F|^{\sum_{i = j}^{t - 1} n_i m_i - m_j \delta}$. -/
theorem IsMSRD.card_eq {F : Type*} [Field F] [Fintype F] {t : ℕ} {n m : Fin t → ℕ}
    {C : Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)}
    (hC : IsMSRD n m C) {j : Fin t} {δ : ℕ} (hδ : δ < n j)
    (hd : minSumRankDist (C : Set (∀ i : Fin t, Matrix (Fin (n i)) (Fin (m i)) F)) =
      ∑ i ∈ Finset.Iio j, n i + δ + 1) :
    Nat.card C = Fintype.card F ^ sumRankSingletonDim n m j δ := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card, hC.2 j δ hδ hd]

end SingletonAndMSRD

end SumRankMetric

end
