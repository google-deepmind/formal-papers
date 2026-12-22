module

public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Basic

/-!
# Smolyak Sparse Grids: Nested Point Schedules, Simplex Combinatorics, and Degree Spaces

This module develops the combinatorial and algebraic foundations of multidimensional Smolyak sparse
grids built from nested univariate node families, specialized to the Clenshaw–Curtis
(Chebyshev–Lobatto) point schedule: nested point counts and hierarchical increments, constructive
$0$-indexed and $1$-indexed Smolyak simplices and their binomial cardinality, the general
Smolyak nested-to-disjoint Cartesian block union theorem, closed-form low-level point counts,
Zenger's polynomial bound, strict sub-exponentiality relative to full tensor-product grids, and the
downward-closed Smolyak degree multi-index space.

## Main declarations

* `PaperLib.SparseGrid.clenshawCurtisCount`, `PaperLib.SparseGrid.clenshawCurtisDelta`,
  `PaperLib.SparseGrid.oneDimLevelCount`, `PaperLib.SparseGrid.strictMono_clenshawCurtisCount`,
  `PaperLib.SparseGrid.sum_Icc_clenshawCurtisDelta`.
* `PaperLib.SparseGrid.smolyakSimplex`, `PaperLib.SparseGrid.smolyakOneIdxSet`,
  `PaperLib.SparseGrid.smolyakSimplexEquivOneIdxSet`,
  `PaperLib.SparseGrid.isLowerFinset_smolyakSimplex`, `PaperLib.SparseGrid.card_smolyakSimplex`,
  `PaperLib.SparseGrid.card_smolyakOneIdxSet`, `PaperLib.SparseGrid.smolyakOneIdxSet_two_two`.
* `PaperLib.SparseGrid.hierarchicalDelta`, `PaperLib.SparseGrid.disjoint_hierarchicalDelta`,
  `PaperLib.SparseGrid.biUnion_Icc_hierarchicalDelta`,
  `PaperLib.SparseGrid.disjoint_piFinset_hierarchicalDelta`,
  `PaperLib.SparseGrid.biUnion_smolyakOneIdxSet_piFinset_eq_hierarchicalDelta`,
  `PaperLib.SparseGrid.card_biUnion_smolyakOneIdxSet_piFinset`.
* `PaperLib.SparseGrid.smolyakPointCount`, `PaperLib.SparseGrid.smolyakPointCount_zero_right`,
  `PaperLib.SparseGrid.smolyakPointCount_one_right`,
  `PaperLib.SparseGrid.smolyakPointCount_two_right`,
  `PaperLib.SparseGrid.smolyakPointCount_three_right`,
  `PaperLib.SparseGrid.smolyakPointCount_le_two_pow_mul_choose`,
  `PaperLib.SparseGrid.smolyakPointCount_lt_oneDimLevelCount_pow`.
* `PaperLib.SparseGrid.degBlock`, `PaperLib.SparseGrid.smolyakPolyIdxSet`,
  `PaperLib.SparseGrid.mem_smolyakPolyIdxSet`,
  `PaperLib.SparseGrid.isLowerFinset_smolyakPolyIdxSet`,
  `PaperLib.SparseGrid.card_smolyakPolyIdxSet`,
  `PaperLib.SparseGrid.zero_mem_smolyakPolyIdxSet`,
  `PaperLib.SparseGrid.single_one_mem_smolyakPolyIdxSet`,
  `PaperLib.SparseGrid.vec_one_one_notMem_smolyakPolyIdxSet`.

## References

* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984.
  DOI: `10.1016/c2013-0-10566-1`.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003. ISBN: `978-0-8493-0355-5`, DOI: `10.1201/9781420036114`.
* E. Novak and K. Ritter, *High dimensional integration of smooth functions over cubes*,
  Numerische Mathematik 75 (1996), 79–97. DOI: `10.1007/s002110050231`.
* V. Barthelmann, E. Novak, and K. Ritter, *High dimensional polynomial interpolation on sparse
  grids*, Advances in Computational Mathematics 12 (2000), 273–288.
  DOI: `10.1023/a:1018977404843`.
* H.-J. Bungartz and M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269.
  DOI: `10.1017/s0962492904000182`.
* F. Nobile, R. F. Tempone, and C. Webster, *A Sparse Grid Stochastic Collocation Method for
  Partial Differential Equations with Random Input Data*, SIAM Journal on Numerical Analysis 46
  (2008), 2309–2345. DOI: `10.1137/060663660`.
* Bian Li, Yue Yu, Xiu Yang, *The Sparse-Grid-Based Adaptive Spectral Koopman Method*,
  arXiv:2206.09955 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SparseGrid

/-! ### 1. Clenshaw–Curtis nested point schedule and telescoping increments -/

/-- The Clenshaw–Curtis nested univariate point count $m : \mathbb{N} \to \mathbb{N}$, given by
$m(0) = 0$, $m(1) = 1$, and $m(i) = 2^{i - 1} + 1$ for $i \ge 2$. -/
@[expose] def clenshawCurtisCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 ^ (k + 1) + 1

/-- Definitional unfolding of `PaperLib.SparseGrid.clenshawCurtisCount`. -/
theorem clenshawCurtisCount_def (i : ℕ) :
    clenshawCurtisCount i =
      match i with
      | 0 => 0
      | 1 => 1
      | k + 2 => 2 ^ (k + 1) + 1 := by
  rfl

@[simp, grind =] theorem clenshawCurtisCount_zero : clenshawCurtisCount 0 = 0 := rfl

@[simp, grind =] theorem clenshawCurtisCount_one : clenshawCurtisCount 1 = 1 := rfl

@[simp, grind =] theorem clenshawCurtisCount_two : clenshawCurtisCount 2 = 3 := rfl

@[simp, grind =] theorem clenshawCurtisCount_three : clenshawCurtisCount 3 = 5 := rfl

@[simp, grind =] theorem clenshawCurtisCount_four : clenshawCurtisCount 4 = 9 := rfl

/-- Pattern unfolding of `PaperLib.SparseGrid.clenshawCurtisCount` at $k + 2$. -/
theorem clenshawCurtisCount_add_two (k : ℕ) :
    clenshawCurtisCount (k + 2) = 2 ^ (k + 1) + 1 := rfl

/-- Closed formula $m(i) = 2^{i - 1} + 1$ for every $i \ge 2$. -/
theorem clenshawCurtisCount_eq_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    clenshawCurtisCount i = 2 ^ (i - 1) + 1 := by
  match i, hi with
  | k + 2, _ => rfl

/-- `PaperLib.SparseGrid.clenshawCurtisCount` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_clenshawCurtisCount : StrictMono clenshawCurtisCount := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  match k with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) (Nat.lt_add_one (k + 1))) 1

/-- Monotonicity of `PaperLib.SparseGrid.clenshawCurtisCount`. -/
theorem monotone_clenshawCurtisCount : Monotone clenshawCurtisCount :=
  strictMono_clenshawCurtisCount.monotone

/-- Order-reflection equivalence $m(i) \le m(j) \iff i \le j$. -/
@[simp, grind =]
theorem clenshawCurtisCount_le_clenshawCurtisCount_iff {i j : ℕ} :
    clenshawCurtisCount i ≤ clenshawCurtisCount j ↔ i ≤ j :=
  strictMono_clenshawCurtisCount.le_iff_le

/-- Strict order-reflection equivalence $m(i) < m(j) \iff i < j$. -/
@[simp, grind =]
theorem clenshawCurtisCount_lt_clenshawCurtisCount_iff {i j : ℕ} :
    clenshawCurtisCount i < clenshawCurtisCount j ↔ i < j :=
  strictMono_clenshawCurtisCount.lt_iff_lt

@[simp, grind =]
theorem clenshawCurtisCount_pos_iff {i : ℕ} :
    0 < clenshawCurtisCount i ↔ 1 ≤ i := by
  rw [← clenshawCurtisCount_zero, clenshawCurtisCount_lt_clenshawCurtisCount_iff]
  omega

/-- The Clenshaw–Curtis hierarchical point increment $\bar{m} : \mathbb{N} \to \mathbb{N}$, given by
$\bar{m}(0) = 0$ and $\bar{m}(i) = m(i) - m(i - 1)$ for $i \ge 1$. -/
@[expose] def clenshawCurtisDelta : ℕ → ℕ
  | 0 => 0
  | k + 1 => clenshawCurtisCount (k + 1) - clenshawCurtisCount k

/-- Definitional unfolding of `PaperLib.SparseGrid.clenshawCurtisDelta`. -/
theorem clenshawCurtisDelta_def (i : ℕ) :
    clenshawCurtisDelta i =
      match i with
      | 0 => 0
      | k + 1 => clenshawCurtisCount (k + 1) - clenshawCurtisCount k := by
  rfl

@[simp, grind =] theorem clenshawCurtisDelta_zero : clenshawCurtisDelta 0 = 0 := rfl

@[simp, grind =] theorem clenshawCurtisDelta_one : clenshawCurtisDelta 1 = 1 := rfl

@[simp, grind =] theorem clenshawCurtisDelta_two : clenshawCurtisDelta 2 = 2 := rfl

@[simp, grind =] theorem clenshawCurtisDelta_three : clenshawCurtisDelta 3 = 2 := rfl

@[simp, grind =] theorem clenshawCurtisDelta_four : clenshawCurtisDelta 4 = 4 := rfl

/-- Successor formula $\bar{m}(k + 1) = m(k + 1) - m(k)$. -/
theorem clenshawCurtisDelta_succ (k : ℕ) :
    clenshawCurtisDelta (k + 1) = clenshawCurtisCount (k + 1) - clenshawCurtisCount k := rfl

/-- Difference formula $\bar{m}(i) = m(i) - m(i - 1)$ for $i \ge 1$. -/
theorem clenshawCurtisDelta_eq_sub {i : ℕ} (hi : 1 ≤ i) :
    clenshawCurtisDelta i = clenshawCurtisCount i - clenshawCurtisCount (i - 1) := by
  match i, hi with
  | k + 1, _ => rfl

/-- Closed dyadic formula $\bar{m}(i) = 2^{i - 2}$ for every $i \ge 3$. -/
theorem clenshawCurtisDelta_eq_of_three_le {i : ℕ} (hi : 3 ≤ i) :
    clenshawCurtisDelta i = 2 ^ (i - 2) := by
  match i, hi with
  | k + 3, _ =>
    change (2 ^ (k + 2) + 1) - (2 ^ (k + 1) + 1) = 2 ^ (k + 1)
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- Upper bound $\bar{m}(i) \le 2^{i - 1}$ for every $i \ge 1$. -/
theorem clenshawCurtisDelta_le_two_pow {i : ℕ} (hi : 1 ≤ i) :
    clenshawCurtisDelta i ≤ 2 ^ (i - 1) := by
  match i, hi with
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, _ =>
    rw [clenshawCurtisDelta_eq_of_three_le (by omega)]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Characterization of positive hierarchical increments: $\bar{m}(i) > 0 \iff i \ge 1$. -/
@[simp, grind =]
theorem clenshawCurtisDelta_pos_iff {i : ℕ} :
    0 < clenshawCurtisDelta i ↔ 1 ≤ i := by
  match i with
  | 0 => simp
  | k + 1 =>
    simp only [clenshawCurtisDelta_succ, Nat.le_add_left, iff_true]
    have hlt := strictMono_clenshawCurtisCount (Nat.lt_add_one k)
    omega

/-- Telescoping identity $\sum_{k = 1}^i \bar{m}(k) = m(i)$ for all $i \in \mathbb{N}$. -/
theorem sum_Icc_clenshawCurtisDelta (i : ℕ) :
    ∑ k ∈ Finset.Icc 1 i, clenshawCurtisDelta k = clenshawCurtisCount i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotMem, ih, clenshawCurtisDelta_succ]
    have hle : clenshawCurtisCount k ≤ clenshawCurtisCount (k + 1) :=
      monotone_clenshawCurtisCount (Nat.le_add_right k 1)
    omega

/-- The one-dimensional Clenshaw–Curtis node count $n(\kappa) = m(\kappa + 1)$ at approximation
level $\kappa \in \mathbb{N}$. -/
@[expose] def oneDimLevelCount (κ : ℕ) : ℕ :=
  clenshawCurtisCount (κ + 1)

/-- Definitional unfolding of `PaperLib.SparseGrid.oneDimLevelCount`. -/
theorem oneDimLevelCount_def (κ : ℕ) :
    oneDimLevelCount κ = clenshawCurtisCount (κ + 1) := rfl

@[simp, grind =] theorem oneDimLevelCount_zero : oneDimLevelCount 0 = 1 := rfl

@[simp, grind =] theorem oneDimLevelCount_one : oneDimLevelCount 1 = 3 := rfl

@[simp, grind =] theorem oneDimLevelCount_two : oneDimLevelCount 2 = 5 := rfl

@[simp, grind =] theorem oneDimLevelCount_three : oneDimLevelCount 3 = 9 := rfl

/-- Closed formula $n(\kappa) = 2^\kappa + 1$ for every level $\kappa \ge 1$. -/
theorem oneDimLevelCount_eq_of_one_le {κ : ℕ} (hκ : 1 ≤ κ) :
    oneDimLevelCount κ = 2 ^ κ + 1 := by
  rw [oneDimLevelCount_def, clenshawCurtisCount_eq_of_two_le (by omega)]
  rfl

/-- `PaperLib.SparseGrid.oneDimLevelCount` is strictly positive at every level
$\kappa \in \mathbb{N}$. -/
theorem oneDimLevelCount_pos (κ : ℕ) : 0 < oneDimLevelCount κ := by
  rw [oneDimLevelCount_def, clenshawCurtisCount_pos_iff]
  omega

/-! ### 2. Smolyak simplices, coordinate-shift bijection, and binomial cardinality -/

/-- The $0$-indexed Smolyak simplex $\Sigma_{d, \kappa} = \{\nu \in \mathbb{N}^d :
\sum_{j=1}^d \nu_j \le \kappa\}$, constructed computably as a filtered coordinate box. -/
@[expose] def smolyakSimplex (d κ : ℕ) : Finset (Fin d → ℕ) :=
  (LowerGrid.boxFinset fun _ : Fin d ↦ κ + 1).filter fun ν ↦ ∑ j, ν j ≤ κ

/-- Definitional unfolding of `PaperLib.SparseGrid.smolyakSimplex`. -/
theorem smolyakSimplex_def (d κ : ℕ) :
    smolyakSimplex d κ =
      (LowerGrid.boxFinset fun _ : Fin d ↦ κ + 1).filter fun ν ↦ ∑ j, ν j ≤ κ := rfl

/-- Membership characterization $\nu \in \Sigma_{d, \kappa} \iff \sum_j \nu_j \le \kappa$. -/
@[simp, grind =]
theorem mem_smolyakSimplex {d κ : ℕ} {ν : Fin d → ℕ} :
    ν ∈ smolyakSimplex d κ ↔ ∑ j : Fin d, ν j ≤ κ := by
  rw [smolyakSimplex_def, Finset.mem_filter, LowerGrid.mem_boxFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have hj : ν j ≤ ∑ l : Fin d, ν l :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Every $0$-indexed Smolyak simplex $\Sigma_{d, \kappa}$ is a downward-closed finite lower set. -/
theorem isLowerFinset_smolyakSimplex (d κ : ℕ) :
    LowerGrid.IsLowerFinset (smolyakSimplex d κ) :=
  (LowerGrid.isLowerFinset_iff _).mpr fun _ hν _ hμ ↦
    mem_smolyakSimplex.mpr ((Finset.sum_le_sum fun j _ ↦ hμ j).trans (mem_smolyakSimplex.mp hν))

/-- The zero multi-index belongs to $\Sigma_{d, \kappa}$ for all $d, \kappa \in \mathbb{N}$. -/
theorem zero_mem_smolyakSimplex (d κ : ℕ) : (0 : Fin d → ℕ) ∈ smolyakSimplex d κ := by
  simp

/-- Every Smolyak simplex $\Sigma_{d, \kappa}$ is nonempty. -/
theorem smolyakSimplex_nonempty (d κ : ℕ) : (smolyakSimplex d κ).Nonempty :=
  ⟨0, zero_mem_smolyakSimplex d κ⟩

/-- Monotonicity of `PaperLib.SparseGrid.smolyakSimplex` in the level parameter $\kappa$. -/
theorem smolyakSimplex_mono {d κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    smolyakSimplex d κ₁ ⊆ smolyakSimplex d κ₂ := fun _ hν ↦
  mem_smolyakSimplex.mpr ((mem_smolyakSimplex.mp hν).trans hκ)

/-- At level $\kappa = 0$, the $0$-indexed Smolyak simplex reduces to $\{0\}$. -/
@[simp, grind =]
theorem smolyakSimplex_zero_right (d : ℕ) : smolyakSimplex d 0 = {0} := by
  ext ν
  simp only [mem_smolyakSimplex, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
    forall_true_left, Finset.mem_singleton]
  exact ⟨fun h ↦ funext h, fun h j ↦ by subst h; rfl⟩

/-- The $1$-indexed Smolyak multi-index set
$\mathcal{I}_{d, \kappa} = \{i \in \mathbb{N}^d : (\forall j,\, 1 \le i_j) \land
\sum_{j=1}^d i_j \le d + \kappa\}$, constructed computably without `classical`. -/
@[expose] def smolyakOneIdxSet (d κ : ℕ) : Finset (Fin d → ℕ) :=
  (LowerGrid.boxFinset fun _ : Fin d ↦ d + κ + 1).filter
    fun i ↦ (∀ j, 1 ≤ i j) ∧ ∑ j, i j ≤ d + κ

/-- Definitional unfolding of `PaperLib.SparseGrid.smolyakOneIdxSet`. -/
theorem smolyakOneIdxSet_def (d κ : ℕ) :
    smolyakOneIdxSet d κ =
      (LowerGrid.boxFinset fun _ : Fin d ↦ d + κ + 1).filter
        fun i ↦ (∀ j, 1 ≤ i j) ∧ ∑ j, i j ≤ d + κ := rfl

/-- Membership characterization for `PaperLib.SparseGrid.smolyakOneIdxSet`. -/
@[simp, grind =]
theorem mem_smolyakOneIdxSet {d κ : ℕ} {i : Fin d → ℕ} :
    i ∈ smolyakOneIdxSet d κ ↔ (∀ j, 1 ≤ i j) ∧ ∑ j : Fin d, i j ≤ d + κ := by
  rw [smolyakOneIdxSet_def, Finset.mem_filter, LowerGrid.mem_boxFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have hj : i j ≤ ∑ l : Fin d, i l :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Lower sum bound $d \le \sum_{j=1}^d i_j$ for every $i \in \mathcal{I}_{d, \kappa}$. -/
theorem le_sum_of_mem_smolyakOneIdxSet {d κ : ℕ} {i : Fin d → ℕ}
    (hi : i ∈ smolyakOneIdxSet d κ) : d ≤ ∑ j : Fin d, i j := by
  have h1 := (mem_smolyakOneIdxSet.mp hi).1
  calc d = ∑ _ : Fin d, 1 := by simp
    _ ≤ ∑ j : Fin d, i j := Finset.sum_le_sum fun j _ ↦ h1 j

/-- The all-ones multi-index $(1, \dots, 1)$ belongs to $\mathcal{I}_{d, \kappa}$ for all
$d, \kappa \in \mathbb{N}$. -/
theorem ones_mem_smolyakOneIdxSet (d κ : ℕ) :
    (fun _ : Fin d ↦ 1) ∈ smolyakOneIdxSet d κ := by
  simp

/-- At level $\kappa = 0$, $\mathcal{I}_{d, 0}$ is the singleton $\{(1, \dots, 1)\}$. -/
@[simp, grind =]
theorem smolyakOneIdxSet_zero_right (d : ℕ) :
    smolyakOneIdxSet d 0 = {fun _ : Fin d ↦ 1} := by
  ext i
  simp only [mem_smolyakOneIdxSet, add_zero, Finset.mem_singleton]
  refine ⟨fun ⟨h1, hsum⟩ ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  have hlt : ∑ _ : Fin d, 1 < ∑ l : Fin d, i l :=
    Finset.sum_lt_sum (fun l _ ↦ h1 l) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h1 j) (Ne.symm hne)⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
  omega

/-- Explicit coordinate-shift equivalence $\Sigma_{d, \kappa} \simeq \mathcal{I}_{d, \kappa}$ given
by $\nu \mapsto (j \mapsto \nu_j + 1)$ and inverse $i \mapsto (j \mapsto i_j - 1)$. -/
@[expose] def smolyakSimplexEquivOneIdxSet (d κ : ℕ) :
    smolyakSimplex d κ ≃ smolyakOneIdxSet d κ where
  toFun ν := ⟨fun j ↦ ν.val j + 1, mem_smolyakOneIdxSet.mpr
    ⟨fun _ ↦ Nat.le_add_left 1 _, by
      have h := mem_smolyakSimplex.mp ν.property
      have hsum : ∑ j : Fin d, (ν.val j + 1) = (∑ j : Fin d, ν.val j) + d := by
        rw [Finset.sum_add_distrib]; simp
      omega⟩⟩
  invFun i := ⟨fun j ↦ i.val j - 1, mem_smolyakSimplex.mpr <| by
    obtain ⟨h1, hsum⟩ := mem_smolyakOneIdxSet.mp i.property
    have hadd : (∑ j : Fin d, (i.val j - 1)) + d = ∑ j : Fin d, i.val j := by
      calc (∑ j : Fin d, (i.val j - 1)) + d
          = ∑ j : Fin d, ((i.val j - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
        _ = ∑ j : Fin d, i.val j := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (h1 j)
    omega⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ Nat.add_sub_cancel _ 1
  right_inv i := Subtype.ext <| funext fun j ↦
    Nat.sub_add_cancel ((mem_smolyakOneIdxSet.mp i.property).1 j)

@[simp, grind =]
theorem smolyakSimplexEquivOneIdxSet_apply {d κ : ℕ} (ν : smolyakSimplex d κ) :
    (smolyakSimplexEquivOneIdxSet d κ ν : Fin d → ℕ) = fun j ↦ (ν : Fin d → ℕ) j + 1 := rfl

@[simp, grind =]
theorem smolyakSimplexEquivOneIdxSet_symm_apply {d κ : ℕ} (i : smolyakOneIdxSet d κ) :
    ((smolyakSimplexEquivOneIdxSet d κ).symm i : Fin d → ℕ) =
      fun j ↦ (i : Fin d → ℕ) j - 1 := rfl

private lemma sum_smolyakSimplex_succ {M : Type*} [AddCommMonoid M] (d κ : ℕ)
    (f : (Fin (d + 1) → ℕ) → M) :
    ∑ ν ∈ smolyakSimplex (d + 1) κ, f ν =
      ∑ r ∈ Finset.range (κ + 1), ∑ ν' ∈ smolyakSimplex d (κ - r), f (Fin.cons r ν') := by
  rw [← Finset.sum_sigma (Finset.range (κ + 1)) (fun r ↦ smolyakSimplex d (κ - r))
    (fun p ↦ f (Fin.cons p.1 p.2))]
  refine Finset.sum_nbij' (fun ν ↦ ⟨ν 0, Fin.tail ν⟩) (fun p ↦ Fin.cons p.1 p.2)
    (fun ν hν ↦ ?_) (fun p hp ↦ ?_) (fun ν _ ↦ Fin.cons_self_tail ν)
    (fun ⟨r, ν'⟩ _ ↦ by dsimp only; rw [Fin.cons_zero, Fin.tail_cons])
    (fun ν _ ↦ congr_arg f (Fin.cons_self_tail ν).symm)
  · have hsum : ν 0 + ∑ j : Fin d, Fin.tail ν j ≤ κ := by
      simpa [Fin.sum_univ_succ, Fin.tail] using mem_smolyakSimplex.mp hν
    rw [Finset.mem_sigma]; dsimp only
    exact ⟨Finset.mem_range.mpr (by omega), mem_smolyakSimplex.mpr (by omega)⟩
  · obtain ⟨hr, hν'⟩ := Finset.mem_sigma.mp hp
    have hr_lt := Finset.mem_range.mp hr
    have hsum' := mem_smolyakSimplex.mp hν'
    rw [mem_smolyakSimplex, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

private lemma sum_range_choose_add (d κ : ℕ) :
    ∑ s ∈ Finset.range (κ + 1), Nat.choose (d + s) s = Nat.choose (d + 1 + κ) κ := by
  induction κ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show d + 1 + (k + 1) = (d + 1 + k) + 1 by omega,
      show d + (k + 1) = d + 1 + k by omega, Nat.choose_succ_succ]

/-- Exact binomial cardinality $|\Sigma_{d, \kappa}| = \binom{d + \kappa}{\kappa}$. -/
theorem card_smolyakSimplex (d κ : ℕ) :
    (smolyakSimplex d κ).card = Nat.choose (d + κ) κ := by
  induction d generalizing κ with
  | zero => simp [smolyakSimplex_def, LowerGrid.boxFinset_def]
  | succ d ih =>
    have hcard : (smolyakSimplex (d + 1) κ).card =
        ∑ r ∈ Finset.range (κ + 1), (smolyakSimplex d (κ - r)).card := by
      simpa using sum_smolyakSimplex_succ d κ (fun _ ↦ (1 : ℕ))
    rw [hcard]
    simp_rw [ih]
    rw [← sum_range_choose_add d κ, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt := Finset.mem_range.mp hr
    simp [show κ - (κ - r) = r by omega]

/-- Exact binomial cardinality $|\mathcal{I}_{d, \kappa}| = \binom{d + \kappa}{\kappa}$. -/
theorem card_smolyakOneIdxSet (d κ : ℕ) :
    (smolyakOneIdxSet d κ).card = Nat.choose (d + κ) κ := by
  rw [← Fintype.card_coe, Fintype.card_congr (smolyakSimplexEquivOneIdxSet d κ).symm,
    Fintype.card_coe, card_smolyakSimplex]

/-- Explicit $6$-element enumeration of $\mathcal{I}_{2, 2}$:
$\{(1, 1), (2, 1), (3, 1), (1, 2), (1, 3), (2, 2)\}$. -/
theorem smolyakOneIdxSet_two_two :
    smolyakOneIdxSet 2 2 = {![1, 1], ![2, 1], ![3, 1], ![1, 2], ![1, 3], ![2, 2]} := by
  ext i
  have hi_eq : i = ![i 0, i 1] := funext fun j ↦ by fin_cases j <;> rfl
  rw [mem_smolyakOneIdxSet, Fin.sum_univ_two]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, hsum⟩
    have h10 := h1 0
    have h11 := h1 1
    rw [hi_eq]
    have hcases : (i 0 = 1 ∧ i 1 = 1) ∨ (i 0 = 2 ∧ i 1 = 1) ∨ (i 0 = 3 ∧ i 1 = 1) ∨
        (i 0 = 1 ∧ i 1 = 2) ∨ (i 0 = 1 ∧ i 1 = 3) ∨ (i 0 = 2 ∧ i 1 = 2) := by omega
    rcases hcases with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ <;>
      simp [h0, h2]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨fun j ↦ by fin_cases j <;> decide, by decide⟩

/-! ### 3. Hierarchical set increments and the Smolyak disjoint union theorem -/

private lemma subset_of_nested {α : Type*} {N : ℕ → Finset α} (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : N i ⊆ N j := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | @step m hm ih => exact ih.trans (hN m (hi.trans hm))

section HierarchicalDelta

variable {α : Type*} [DecidableEq α]

/-- Univariate hierarchical set increments $\mathcal{A}_0 = \emptyset$,
$\mathcal{A}_1 = \mathcal{N}_1$, and $\mathcal{A}_i = \mathcal{N}_i \setminus \mathcal{N}_{i - 1}$
for $i \ge 2$. -/
@[expose] def hierarchicalDelta (N : ℕ → Finset α) : ℕ → Finset α
  | 0 => ∅
  | 1 => N 1
  | k + 2 => N (k + 2) \ N (k + 1)

/-- Definitional unfolding of `PaperLib.SparseGrid.hierarchicalDelta`. -/
theorem hierarchicalDelta_def (N : ℕ → Finset α) (i : ℕ) :
    hierarchicalDelta N i =
      match i with
      | 0 => ∅
      | 1 => N 1
      | k + 2 => N (k + 2) \ N (k + 1) := by
  rfl

@[simp, grind =] theorem hierarchicalDelta_zero (N : ℕ → Finset α) : hierarchicalDelta N 0 = ∅ :=
  rfl

@[simp, grind =] theorem hierarchicalDelta_one (N : ℕ → Finset α) : hierarchicalDelta N 1 = N 1 :=
  rfl

@[simp, grind =] theorem hierarchicalDelta_add_two (N : ℕ → Finset α) (k : ℕ) :
    hierarchicalDelta N (k + 2) = N (k + 2) \ N (k + 1) := rfl

/-- Set-difference formula $\mathcal{A}_i = \mathcal{N}_i \setminus \mathcal{N}_{i - 1}$ for
$i \ge 2$. -/
theorem hierarchicalDelta_eq_sdiff (N : ℕ → Finset α) {i : ℕ} (hi : 2 ≤ i) :
    hierarchicalDelta N i = N i \ N (i - 1) := by
  match i, hi with
  | k + 2, _ => rfl

private lemma hierarchicalDelta_subset (N : ℕ → Finset α) {i : ℕ} (hi : 1 ≤ i) :
    hierarchicalDelta N i ⊆ N i := by
  match i, hi with
  | 1, _ => exact Finset.Subset.rfl
  | k + 2, _ => exact Finset.sdiff_subset

/-- Pairwise disjointness of `PaperLib.SparseGrid.hierarchicalDelta` for a nested sequence of
univariate finsets. -/
theorem disjoint_hierarchicalDelta {N : ℕ → Finset α} (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1))
    {i j : ℕ} (hne : i ≠ j) : Disjoint (hierarchicalDelta N i) (hierarchicalDelta N j) := by
  have hlt : ∀ {a b : ℕ}, a < b → Disjoint (hierarchicalDelta N a) (hierarchicalDelta N b) := by
    intro a b hab
    match a, b, hab with
    | 0, _, _ => simp
    | a' + 1, b' + 2, hab =>
      rw [hierarchicalDelta_add_two]
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
      have hxN : x ∈ N (b' + 1) :=
        subset_of_nested hN (Nat.le_add_left 1 a') (by omega)
          (hierarchicalDelta_subset N (Nat.le_add_left 1 a') hxa)
      exact (Finset.mem_sdiff.mp hxb).2 hxN
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Disjoint partition $\bigsqcup_{k = 1}^i \mathcal{A}_k = \mathcal{N}_i$ for $i \ge 1$ under
univariate nesting. -/
theorem biUnion_Icc_hierarchicalDelta {N : ℕ → Finset α} (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1))
    {i : ℕ} (hi : 1 ≤ i) :
    (Finset.Icc 1 i).biUnion (hierarchicalDelta N) = N i := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.biUnion_insert, ih hk1]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [show m + 1 + 1 = m + 2 by ring, hierarchicalDelta_add_two]
      exact Finset.sdiff_union_of_subset (hN (m + 1) (by omega))

/-- Cardinality of `PaperLib.SparseGrid.hierarchicalDelta` for a nested sequence of univariate
finsets. -/
theorem card_hierarchicalDelta {N : ℕ → Finset α} (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1)) (i : ℕ) :
    (hierarchicalDelta N i).card =
      match i with
      | 0 => 0
      | 1 => (N 1).card
      | k + 2 => (N (k + 2)).card - (N (k + 1)).card := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    rw [hierarchicalDelta_add_two, Finset.card_sdiff_of_subset (hN (k + 1) (by omega))]

/-- When $|\mathcal{N}_k| = m(k)$ for all $k \ge 1$, the hierarchical increments satisfy
$|\mathcal{A}_i| = \bar{m}(i)$ for all $i \in \mathbb{N}$. -/
theorem card_hierarchicalDelta_eq_clenshawCurtisDelta {N : ℕ → Finset α}
    (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1))
    (hcard : ∀ k, 1 ≤ k → (N k).card = clenshawCurtisCount k) (i : ℕ) :
    (hierarchicalDelta N i).card = clenshawCurtisDelta i := by
  match i with
  | 0 => rfl
  | 1 => simp [hcard 1 le_rfl]
  | k + 2 =>
    rw [hierarchicalDelta_add_two, Finset.card_sdiff_of_subset (hN (k + 1) (by omega)),
      hcard (k + 2) (by omega), hcard (k + 1) (by omega), clenshawCurtisDelta_succ]

/-- Pairwise disjointness of Cartesian increment boxes
$\prod_{j=1}^d \mathcal{A}_{i_j}$ for distinct multi-indices $i_1 \ne i_2$. -/
theorem disjoint_piFinset_hierarchicalDelta {N : ℕ → Finset α}
    (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1)) {d : ℕ} {i₁ i₂ : Fin d → ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (Fintype.piFinset fun j ↦ hierarchicalDelta N (i₁ j))
      (Fintype.piFinset fun j ↦ hierarchicalDelta N (i₂ j)) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, i₁ j ≠ i₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  exact Finset.disjoint_left.mp (disjoint_hierarchicalDelta hN hj)
    ((Fintype.mem_piFinset.mp hx₁) j) ((Fintype.mem_piFinset.mp hx₂) j)

/-- **Smolyak nested-to-disjoint union theorem**: for any nested sequence of univariate finsets
$\mathcal{N}_1 \subseteq \mathcal{N}_2 \subseteq \dots$, the Smolyak union of full Cartesian boxes
equals the disjoint union of hierarchical Cartesian increment boxes. -/
theorem biUnion_smolyakOneIdxSet_piFinset_eq_hierarchicalDelta {N : ℕ → Finset α}
    (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1)) (d κ : ℕ) :
    (smolyakOneIdxSet d κ).biUnion (fun i ↦ Fintype.piFinset fun j ↦ N (i j)) =
      (smolyakOneIdxSet d κ).biUnion
        (fun i ↦ Fintype.piFinset fun j ↦ hierarchicalDelta N (i j)) := by
  ext x
  simp only [Finset.mem_biUnion, Fintype.mem_piFinset]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨hi1, hisum⟩ := mem_smolyakOneIdxSet.mp hi
    have hex : ∀ j : Fin d, ∃ r, (1 ≤ r ∧ r ≤ i j) ∧ x j ∈ hierarchicalDelta N r := fun j ↦ by
      have hmem : x j ∈ (Finset.Icc 1 (i j)).biUnion (hierarchicalDelta N) := by
        rw [biUnion_Icc_hierarchicalDelta hN (hi1 j)]; exact hx j
      obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨r, Finset.mem_Icc.mp hr, hxr⟩
    choose r hr hxr using hex
    refine ⟨r, mem_smolyakOneIdxSet.mpr ⟨fun j ↦ (hr j).1, ?_⟩, hxr⟩
    exact (Finset.sum_le_sum fun j _ ↦ (hr j).2).trans hisum
  · rintro ⟨i, hi, hx⟩
    have hi1 := (mem_smolyakOneIdxSet.mp hi).1
    exact ⟨i, hi, fun j ↦ hierarchicalDelta_subset N (hi1 j) (hx j)⟩

/-- **Exact disjoint cardinality of a nested Smolyak sparse grid**:
$|\bigcup_{i \in \mathcal{I}_{d, \kappa}} \prod_{j=1}^d \mathcal{N}_{i_j}| =
\sum_{i \in \mathcal{I}_{d, \kappa}} \prod_{j=1}^d |\mathcal{A}_{i_j}|$. -/
theorem card_biUnion_smolyakOneIdxSet_piFinset {N : ℕ → Finset α}
    (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1)) (d κ : ℕ) :
    ((smolyakOneIdxSet d κ).biUnion (fun i ↦ Fintype.piFinset fun j ↦ N (i j))).card =
      ∑ i ∈ smolyakOneIdxSet d κ, ∏ j : Fin d, (hierarchicalDelta N (i j)).card := by
  rw [biUnion_smolyakOneIdxSet_piFinset_eq_hierarchicalDelta hN d κ,
    Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_piFinset_hierarchicalDelta hN hne]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_piFinset _

end HierarchicalDelta

/-! ### 4. Clenshaw–Curtis Smolyak point counts, Zenger bound, and sub-exponentiality -/

/-- The Clenshaw–Curtis Smolyak sparse grid point count
$N(d, \kappa) = \sum_{i \in \mathcal{I}_{d, \kappa}} \prod_{j=1}^d \bar{m}(i_j)$. -/
@[expose] def smolyakPointCount (d κ : ℕ) : ℕ :=
  ∑ i ∈ smolyakOneIdxSet d κ, ∏ j : Fin d, clenshawCurtisDelta (i j)

/-- Definitional unfolding of `PaperLib.SparseGrid.smolyakPointCount`. -/
theorem smolyakPointCount_def (d κ : ℕ) :
    smolyakPointCount d κ =
      ∑ i ∈ smolyakOneIdxSet d κ, ∏ j : Fin d, clenshawCurtisDelta (i j) := rfl

/-- Specialization of `PaperLib.SparseGrid.card_biUnion_smolyakOneIdxSet_piFinset` to any nested
univariate family matching the Clenshaw–Curtis point schedule $|\mathcal{N}_k| = m(k)$
($k \ge 1$). -/
theorem card_biUnion_smolyakOneIdxSet_piFinset_eq_smolyakPointCount {α : Type*} [DecidableEq α]
    {N : ℕ → Finset α} (hN : ∀ k, 1 ≤ k → N k ⊆ N (k + 1))
    (hcard : ∀ k, 1 ≤ k → (N k).card = clenshawCurtisCount k) (d κ : ℕ) :
    ((smolyakOneIdxSet d κ).biUnion (fun i ↦ Fintype.piFinset fun j ↦ N (i j))).card =
      smolyakPointCount d κ := by
  rw [card_biUnion_smolyakOneIdxSet_piFinset hN d κ, smolyakPointCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  exact card_hierarchicalDelta_eq_clenshawCurtisDelta hN hcard (i j)

/-- Equivalent $0$-indexed simplex sum representation of
`PaperLib.SparseGrid.smolyakPointCount`. -/
theorem smolyakPointCount_eq_sum_smolyakSimplex (d κ : ℕ) :
    smolyakPointCount d κ =
      ∑ ν ∈ smolyakSimplex d κ, ∏ j : Fin d, clenshawCurtisDelta (ν j + 1) := by
  rw [smolyakPointCount_def, ← Finset.sum_attach (smolyakOneIdxSet d κ),
    ← Finset.sum_attach (smolyakSimplex d κ)]
  refine Fintype.sum_equiv (smolyakSimplexEquivOneIdxSet d κ).symm _ _ fun i ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [smolyakSimplexEquivOneIdxSet_symm_apply]
  rw [Nat.sub_add_cancel ((mem_smolyakOneIdxSet.mp i.property).1 j)]

@[simp, grind =]
theorem smolyakPointCount_zero_left (κ : ℕ) : smolyakPointCount 0 κ = 1 := by
  simp [smolyakPointCount_eq_sum_smolyakSimplex, smolyakSimplex_def, LowerGrid.boxFinset_def]

/-- Dimensional recursion
$N(d + 1, \kappa) = \sum_{r=0}^\kappa \bar{m}(r + 1)\, N(d, \kappa - r)$. -/
theorem smolyakPointCount_succ_left (d κ : ℕ) :
    smolyakPointCount (d + 1) κ =
      ∑ r ∈ Finset.range (κ + 1), clenshawCurtisDelta (r + 1) * smolyakPointCount d (κ - r) := by
  rw [smolyakPointCount_eq_sum_smolyakSimplex, sum_smolyakSimplex_succ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum,
    ← smolyakPointCount_eq_sum_smolyakSimplex]

/-- In dimension $d = 1$, $N(1, \kappa) = n(\kappa)$. -/
@[simp, grind =]
theorem smolyakPointCount_one_left (κ : ℕ) :
    smolyakPointCount 1 κ = oneDimLevelCount κ := by
  rw [smolyakPointCount_succ_left 0 κ, oneDimLevelCount_def,
    ← sum_Icc_clenshawCurtisDelta (κ + 1)]
  simp only [smolyakPointCount_zero_left, mul_one]
  exact Finset.sum_nbij' (fun r ↦ r + 1) (fun k ↦ k - 1)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ _ ↦ Nat.add_sub_cancel _ 1)
    (fun k hk ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1)
    (fun _ _ ↦ rfl)

/-- At level $\kappa = 0$, the sparse grid contains a single point: $N(d, 0) = 1$. -/
@[simp, grind =]
theorem smolyakPointCount_zero_right (d : ℕ) : smolyakPointCount d 0 = 1 := by
  simp [smolyakPointCount_def]

/-- Exact level-$1$ point count $N(d, 1) = 2d + 1$ for every $d \in \mathbb{N}$. -/
theorem smolyakPointCount_one_right (d : ℕ) :
    smolyakPointCount d 1 = 2 * d + 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [smolyakPointCount_succ_left, Finset.sum_range_succ, Finset.sum_range_one, ih,
      smolyakPointCount_zero_right]
    change 1 * (2 * d + 1) + 2 * 1 = 2 * (d + 1) + 1
    ring

/-- Exact level-$2$ point count $N(d, 2) = 2d^2 + 2d + 1$ for every $d \in \mathbb{N}$. -/
theorem smolyakPointCount_two_right (d : ℕ) :
    smolyakPointCount d 2 = 2 * d ^ 2 + 2 * d + 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [smolyakPointCount_succ_left, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    change 1 * smolyakPointCount d 2 + 2 * smolyakPointCount d 1 + 2 * smolyakPointCount d 0 =
      2 * (d + 1) ^ 2 + 2 * (d + 1) + 1
    rw [ih, smolyakPointCount_one_right, smolyakPointCount_zero_right]
    ring

private lemma two_mul_choose_two_add (d : ℕ) : 2 * Nat.choose d 2 + d = d ^ 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

/-- Exact level-$3$ point count $N(d, 3) = 8\binom{d}{3} + 6d^2 + 2d + 1$ for every
$d \in \mathbb{N}$. -/
theorem smolyakPointCount_three_right (d : ℕ) :
    smolyakPointCount d 3 = 8 * Nat.choose d 3 + 6 * d ^ 2 + 2 * d + 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [smolyakPointCount_succ_left, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_succ_succ d 2]
    change 1 * smolyakPointCount d 3 + 2 * smolyakPointCount d 2 + 2 * smolyakPointCount d 1 +
      4 * smolyakPointCount d 0 =
      8 * (Nat.choose d 2 + Nat.choose d 3) + 6 * (d + 1) ^ 2 + 2 * (d + 1) + 1
    rw [ih, smolyakPointCount_two_right, smolyakPointCount_one_right, smolyakPointCount_zero_right]
    have hchoose := two_mul_choose_two_add d
    linarith

/-- `PaperLib.SparseGrid.smolyakPointCount` is strictly positive for all
$d, \kappa \in \mathbb{N}$. -/
theorem smolyakPointCount_pos (d κ : ℕ) : 0 < smolyakPointCount d κ := by
  rw [smolyakPointCount_eq_sum_smolyakSimplex]
  exact Finset.sum_pos (fun ν _ ↦ Finset.prod_pos fun _ _ ↦
    clenshawCurtisDelta_pos_iff.mpr (Nat.le_add_left 1 _)) (smolyakSimplex_nonempty d κ)

/-- **Zenger polynomial growth bound**: $N(d, \kappa) \le 2^\kappa \binom{d + \kappa}{\kappa}$ for
all $d, \kappa \in \mathbb{N}$. -/
theorem smolyakPointCount_le_two_pow_mul_choose (d κ : ℕ) :
    smolyakPointCount d κ ≤ 2 ^ κ * Nat.choose (d + κ) κ := by
  rw [smolyakPointCount_eq_sum_smolyakSimplex, ← card_smolyakSimplex d κ, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ν hν ↦ ?_
  calc ∏ j : Fin d, clenshawCurtisDelta (ν j + 1)
      ≤ ∏ j : Fin d, 2 ^ ν j := Finset.prod_le_prod fun j _ ↦ by
        simpa using clenshawCurtisDelta_le_two_pow (Nat.le_add_left 1 (ν j))
    _ = 2 ^ (∑ j : Fin d, ν j) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by omega) (mem_smolyakSimplex.mp hν)

/-! #### Concrete Table 1 point counts ($d \in \{2, 3, 4, 5\}$, $\kappa \in \{1, 2, 3\}$) -/

@[simp, grind =] theorem smolyakPointCount_two_one : smolyakPointCount 2 1 = 5 := by
  rw [smolyakPointCount_one_right]

@[simp, grind =] theorem smolyakPointCount_three_one : smolyakPointCount 3 1 = 7 := by
  rw [smolyakPointCount_one_right]

@[simp, grind =] theorem smolyakPointCount_four_one : smolyakPointCount 4 1 = 9 := by
  rw [smolyakPointCount_one_right]

@[simp, grind =] theorem smolyakPointCount_five_one : smolyakPointCount 5 1 = 11 := by
  rw [smolyakPointCount_one_right]

@[simp, grind =] theorem smolyakPointCount_two_two : smolyakPointCount 2 2 = 13 := by
  rw [smolyakPointCount_two_right]; decide

@[simp, grind =] theorem smolyakPointCount_three_two : smolyakPointCount 3 2 = 25 := by
  rw [smolyakPointCount_two_right]; decide

@[simp, grind =] theorem smolyakPointCount_four_two : smolyakPointCount 4 2 = 41 := by
  rw [smolyakPointCount_two_right]; decide

@[simp, grind =] theorem smolyakPointCount_five_two : smolyakPointCount 5 2 = 61 := by
  rw [smolyakPointCount_two_right]; decide

@[simp, grind =] theorem smolyakPointCount_two_three : smolyakPointCount 2 3 = 29 := by
  rw [smolyakPointCount_three_right]; decide

@[simp, grind =] theorem smolyakPointCount_three_three : smolyakPointCount 3 3 = 69 := by
  rw [smolyakPointCount_three_right]; decide

@[simp, grind =] theorem smolyakPointCount_four_three : smolyakPointCount 4 3 = 137 := by
  rw [smolyakPointCount_three_right]; decide

@[simp, grind =] theorem smolyakPointCount_five_three : smolyakPointCount 5 3 = 241 := by
  rw [smolyakPointCount_three_right]; decide

private lemma sum_boxFinset_prod_clenshawCurtisDelta (d κ : ℕ) :
    (∑ ν ∈ LowerGrid.boxFinset (fun _ : Fin d ↦ κ + 1),
      ∏ j : Fin d, clenshawCurtisDelta (ν j + 1)) = oneDimLevelCount κ ^ d := by
  rw [LowerGrid.boxFinset_def,
    ← Finset.prod_univ_sum (t := fun _ : Fin d ↦ Finset.range (κ + 1))
      (f := fun _ r ↦ clenshawCurtisDelta (r + 1))]
  have h1D : ∑ r ∈ Finset.range (κ + 1), clenshawCurtisDelta (r + 1) = oneDimLevelCount κ := by
    rw [oneDimLevelCount_def, ← sum_Icc_clenshawCurtisDelta (κ + 1)]
    exact Finset.sum_nbij' (fun r ↦ r + 1) (fun k ↦ k - 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun _ _ ↦ Nat.add_sub_cancel _ 1)
      (fun k hk ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1)
      (fun _ _ ↦ rfl)
  simp [h1D]

/-- Non-strict comparison $N(d, \kappa) \le n(\kappa)^d$ against the full tensor-product grid count
for all $d, \kappa \in \mathbb{N}$. -/
theorem smolyakPointCount_le_oneDimLevelCount_pow (d κ : ℕ) :
    smolyakPointCount d κ ≤ oneDimLevelCount κ ^ d := by
  rw [smolyakPointCount_eq_sum_smolyakSimplex, ← sum_boxFinset_prod_clenshawCurtisDelta d κ]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **Strict sub-exponentiality**: for every dimension $d \ge 2$ and level $\kappa \ge 1$, the
Smolyak sparse grid has strictly fewer points than the full tensor-product grid:
$N(d, \kappa) < n(\kappa)^d$. -/
theorem smolyakPointCount_lt_oneDimLevelCount_pow {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    smolyakPointCount d κ < oneDimLevelCount κ ^ d := by
  rw [smolyakPointCount_eq_sum_smolyakSimplex, ← sum_boxFinset_prod_clenshawCurtisDelta d κ]
  refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _)
    (i := fun _ : Fin d ↦ κ) (LowerGrid.mem_boxFinset.mpr fun _ ↦ Nat.lt_succ_self κ) ?_ ?_
    (fun _ _ _ ↦ Nat.zero_le _)
  · rw [mem_smolyakSimplex]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : 2 * κ ≤ d * κ := Nat.mul_le_mul_right κ hd
    omega
  · exact Finset.prod_pos fun _ _ ↦ clenshawCurtisDelta_pos_iff.mpr (Nat.le_add_left 1 κ)

/-! ### 5. Smolyak degree blocks and multivariate polynomial index space -/

/-- The $i$-th univariate Clenshaw–Curtis degree block $\mathcal{B}_i$: empty for $i = 0$ and
$\{m(i - 1), \dots, m(i) - 1\}$ for $i \ge 1$. -/
@[expose] def degBlock (i : ℕ) : Finset ℕ :=
  if i = 0 then ∅ else Finset.Ico (clenshawCurtisCount (i - 1)) (clenshawCurtisCount i)

/-- Definitional unfolding of `PaperLib.SparseGrid.degBlock`. -/
theorem degBlock_def (i : ℕ) :
    degBlock i =
      if i = 0 then ∅ else Finset.Ico (clenshawCurtisCount (i - 1)) (clenshawCurtisCount i) := rfl

@[simp, grind =] theorem degBlock_zero : degBlock 0 = ∅ := rfl

@[simp, grind =] theorem degBlock_one : degBlock 1 = {0} := by decide

@[simp, grind =] theorem degBlock_two : degBlock 2 = {1, 2} := by decide

@[simp, grind =] theorem degBlock_three : degBlock 3 = {3, 4} := by decide

/-- Interval formula `degBlock i = Finset.Ico (m (i - 1)) (m i)` for $i \ge 1$. -/
theorem degBlock_of_pos {i : ℕ} (hi : 1 ≤ i) :
    degBlock i = Finset.Ico (clenshawCurtisCount (i - 1)) (clenshawCurtisCount i) := by
  rw [degBlock_def]
  split_ifs with h0
  · omega
  · rfl

@[simp, grind =]
theorem mem_degBlock {i m : ℕ} :
    m ∈ degBlock i ↔ 1 ≤ i ∧ clenshawCurtisCount (i - 1) ≤ m ∧ m < clenshawCurtisCount i := by
  rw [degBlock_def]
  split_ifs with hi
  · subst hi; simp
  · simp only [Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩

private lemma range_clenshawCurtisCount_nested (k : ℕ) :
    Finset.range (clenshawCurtisCount k) ⊆ Finset.range (clenshawCurtisCount (k + 1)) :=
  Finset.range_mono (monotone_clenshawCurtisCount (Nat.le_add_right k 1))

private lemma degBlock_eq_hierarchicalDelta (i : ℕ) :
    degBlock i = hierarchicalDelta (fun k ↦ Finset.range (clenshawCurtisCount k)) i := by
  match i with
  | 0 => rfl
  | 1 => decide
  | k + 2 =>
    ext m
    simp only [mem_degBlock, show k + 2 - 1 = k + 1 by omega, hierarchicalDelta_add_two,
      Finset.mem_sdiff, Finset.mem_range]
    omega

/-- Pairwise disjointness of univariate degree blocks `PaperLib.SparseGrid.degBlock`. -/
theorem disjoint_degBlock {i j : ℕ} (hne : i ≠ j) : Disjoint (degBlock i) (degBlock j) := by
  rw [degBlock_eq_hierarchicalDelta i, degBlock_eq_hierarchicalDelta j]
  exact disjoint_hierarchicalDelta (fun k _ ↦ range_clenshawCurtisCount_nested k) hne

/-- Exact cardinality $|\mathcal{B}_i| = \bar{m}(i)$ for every $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem card_degBlock (i : ℕ) : (degBlock i).card = clenshawCurtisDelta i := by
  rw [degBlock_eq_hierarchicalDelta]
  exact card_hierarchicalDelta_eq_clenshawCurtisDelta
    (fun k _ ↦ range_clenshawCurtisCount_nested k) (fun k _ ↦ Finset.card_range _) i

/-- Disjoint partition $\bigsqcup_{k=1}^i \mathcal{B}_k = \{0, 1, \dots, m(i) - 1\}$ for all
$i \in \mathbb{N}$. -/
theorem biUnion_Icc_degBlock (i : ℕ) :
    (Finset.Icc 1 i).biUnion degBlock = Finset.range (clenshawCurtisCount i) := by
  by_cases hi : i = 0
  · subst hi; decide
  · rw [show degBlock = hierarchicalDelta (fun k ↦ Finset.range (clenshawCurtisCount k)) from
      funext degBlock_eq_hierarchicalDelta]
    exact biUnion_Icc_hierarchicalDelta (fun k _ ↦ range_clenshawCurtisCount_nested k) (by omega)

/-- The Smolyak multivariate polynomial degree index set
$\mathcal{P}_{d, \kappa} =
\bigsqcup_{i \in \mathcal{I}_{d, \kappa}} \prod_{j=1}^d \mathcal{B}_{i_j}$. -/
@[expose] def smolyakPolyIdxSet (d κ : ℕ) : Finset (Fin d → ℕ) :=
  (smolyakOneIdxSet d κ).biUnion (fun i ↦ Fintype.piFinset fun j ↦ degBlock (i j))

/-- Definitional unfolding of `PaperLib.SparseGrid.smolyakPolyIdxSet`. -/
theorem smolyakPolyIdxSet_def (d κ : ℕ) :
    smolyakPolyIdxSet d κ =
      (smolyakOneIdxSet d κ).biUnion (fun i ↦ Fintype.piFinset fun j ↦ degBlock (i j)) := rfl

/-- Union-of-boxes representation
$\mathcal{P}_{d, \kappa} = \bigcup_{i \in \mathcal{I}_{d, \kappa}} B(m(i_1), \dots, m(i_d))$. -/
theorem smolyakPolyIdxSet_eq_biUnion_boxFinset (d κ : ℕ) :
    smolyakPolyIdxSet d κ =
      (smolyakOneIdxSet d κ).biUnion
        (fun i ↦ LowerGrid.boxFinset fun j ↦ clenshawCurtisCount (i j)) := by
  rw [smolyakPolyIdxSet_def]
  simp_rw [degBlock_eq_hierarchicalDelta, LowerGrid.boxFinset_def]
  exact (biUnion_smolyakOneIdxSet_piFinset_eq_hierarchicalDelta
    (fun k _ ↦ range_clenshawCurtisCount_nested k) d κ).symm

/-- Membership characterization for `PaperLib.SparseGrid.smolyakPolyIdxSet`:
$\alpha \in \mathcal{P}_{d, \kappa} \iff \exists i \in \mathcal{I}_{d, \kappa},\, \forall j,\,
\alpha_j < m(i_j)$. -/
@[simp, grind =]
theorem mem_smolyakPolyIdxSet {d κ : ℕ} {α : Fin d → ℕ} :
    α ∈ smolyakPolyIdxSet d κ ↔
      ∃ i ∈ smolyakOneIdxSet d κ, ∀ j, α j < clenshawCurtisCount (i j) := by
  simp [smolyakPolyIdxSet_eq_biUnion_boxFinset]

/-- `PaperLib.SparseGrid.smolyakPolyIdxSet` is a finite lower set for all
$d, \kappa \in \mathbb{N}$. -/
theorem isLowerFinset_smolyakPolyIdxSet (d κ : ℕ) :
    LowerGrid.IsLowerFinset (smolyakPolyIdxSet d κ) :=
  (LowerGrid.isLowerFinset_iff _).mpr fun _ hα _ hβ ↦
    let ⟨i, hi, hlt⟩ := mem_smolyakPolyIdxSet.mp hα
    mem_smolyakPolyIdxSet.mpr ⟨i, hi, fun j ↦ lt_of_le_of_lt (hβ j) (hlt j)⟩

/-- Exact cardinality $|\mathcal{P}_{d, \kappa}| = N(d, \kappa)$. -/
@[simp, grind =]
theorem card_smolyakPolyIdxSet (d κ : ℕ) :
    (smolyakPolyIdxSet d κ).card = smolyakPointCount d κ := by
  rw [smolyakPolyIdxSet_eq_biUnion_boxFinset]
  simp_rw [LowerGrid.boxFinset_def]
  exact card_biUnion_smolyakOneIdxSet_piFinset_eq_smolyakPointCount
    (fun k _ ↦ range_clenshawCurtisCount_nested k) (fun _ _ ↦ Finset.card_range _) d κ

/-- The constant-degree multi-index $(0, \dots, 0)$ belongs to $\mathcal{P}_{d, \kappa}$ for all
$d, \kappa \in \mathbb{N}$. -/
theorem zero_mem_smolyakPolyIdxSet (d κ : ℕ) :
    (0 : Fin d → ℕ) ∈ smolyakPolyIdxSet d κ :=
  mem_smolyakPolyIdxSet.mpr ⟨fun _ ↦ 1, ones_mem_smolyakOneIdxSet d κ, fun _ ↦ by simp⟩

/-- Every coordinate-linear multi-index `Pi.single j 1` belongs to $\mathcal{P}_{d, \kappa}$
whenever $\kappa \ge 1$. -/
theorem single_one_mem_smolyakPolyIdxSet {d κ : ℕ} (hκ : 1 ≤ κ) (j : Fin d) :
    Pi.single j 1 ∈ smolyakPolyIdxSet d κ := by
  let e : Fin d → ℕ := Pi.single j 1
  refine mem_smolyakPolyIdxSet.mpr ⟨fun l ↦ 1 + e l, ?_, fun l ↦ ?_⟩
  · refine mem_smolyakOneIdxSet.mpr ⟨fun _ ↦ Nat.le_add_right 1 _, ?_⟩
    rw [Finset.sum_add_distrib]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Fintype.sum_pi_single']
    omega
  · by_cases hlj : l = j
    · subst hlj; simp [e]
    · simp [e, Pi.single_eq_of_ne hlj]

/-- Inclusion of $\mathcal{P}_{d, \kappa}$ inside the full tensor-product degree box
$B(n(\kappa), \dots, n(\kappa))$. -/
theorem smolyakPolyIdxSet_subset_boxFinset (d κ : ℕ) :
    smolyakPolyIdxSet d κ ⊆ LowerGrid.boxFinset (fun _ : Fin d ↦ oneDimLevelCount κ) := by
  intro α hα
  obtain ⟨i, hi, hlt⟩ := mem_smolyakPolyIdxSet.mp hα
  obtain ⟨hi1, hisum⟩ := mem_smolyakOneIdxSet.mp hi
  refine LowerGrid.mem_boxFinset.mpr fun j ↦ (hlt j).trans_le ?_
  rw [oneDimLevelCount_def, clenshawCurtisCount_le_clenshawCurtisCount_iff]
  have hj : i j + ∑ l ∈ Finset.univ.erase j, 1 ≤ i j + ∑ l ∈ Finset.univ.erase j, i l :=
    Nat.add_le_add_left (Finset.sum_le_sum fun l _ ↦ hi1 l) _
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hj
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hj
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)
  omega

/-- Strict inclusion $\mathcal{P}_{d, \kappa} \subsetneq B(n(\kappa), \dots, n(\kappa))$ whenever
$d \ge 2$ and $\kappa \ge 1$. -/
theorem smolyakPolyIdxSet_ssubset_boxFinset {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    smolyakPolyIdxSet d κ ⊂ LowerGrid.boxFinset (fun _ : Fin d ↦ oneDimLevelCount κ) := by
  refine ssubset_of_subset_of_ne (smolyakPolyIdxSet_subset_boxFinset d κ) fun hEq ↦ ?_
  have hcard := congr_arg Finset.card hEq
  rw [card_smolyakPolyIdxSet, LowerGrid.card_boxFinset] at hcard
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  exact (smolyakPointCount_lt_oneDimLevelCount_pow hd hκ).ne hcard

/-- Concrete separation witness (negative part): the bilinear multi-index `![1, 1]` does not belong
to the level-$1$ planar Smolyak degree space $\mathcal{P}_{2, 1}$. -/
theorem vec_one_one_notMem_smolyakPolyIdxSet :
    ![1, 1] ∉ smolyakPolyIdxSet 2 1 := by
  rw [mem_smolyakPolyIdxSet]
  rintro ⟨i, hi, hlt⟩
  obtain ⟨_, hisum⟩ := mem_smolyakOneIdxSet.mp hi
  rw [Fin.sum_univ_two] at hisum
  have h0 : 1 < i 0 :=
    clenshawCurtisCount_lt_clenshawCurtisCount_iff.mp (show clenshawCurtisCount 1 < _ from hlt 0)
  have h1 : 1 < i 1 :=
    clenshawCurtisCount_lt_clenshawCurtisCount_iff.mp (show clenshawCurtisCount 1 < _ from hlt 1)
  omega

/-- Concrete separation witness (positive full-grid part): `![1, 1]` belongs to the full
tensor-product degree box $B(n(1), n(1)) = \{0, 1, 2\}^2$. -/
theorem vec_one_one_mem_boxFinset_oneDimLevelCount :
    ![1, 1] ∈ LowerGrid.boxFinset (fun _ : Fin 2 ↦ oneDimLevelCount 1) := by
  rw [LowerGrid.mem_boxFinset]
  intro j
  fin_cases j <;> simp

end PaperLib.SparseGrid
