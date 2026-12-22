module

public import PaperLib.NumericalAnalysis.Approximation.SparseGridCombination
public import PaperLib.NumericalAnalysis.Interpolation.SparseGrid.Basic

/-!
# Anisotropic Sparse Grids: Weighted Index Sets, Surface Combination Formula, and Nested Grids

This module develops the combinatorial and algebraic theory of anisotropic Smolyak sparse grids
parametrized by a positive coordinate weight vector $\omega \in \mathbb{R}_{>0}^d$ and total
anisotropic level threshold $\ell \in \mathbb{R}$, under standard Lean axioms. It includes the
minimum directional weight, per-coordinate level bounds, explicit $1$-based and $0$-based
anisotropic multi-index sets, downward closure of the $0$-based index set, the coordinate-shift
bijection, reduction to the isotropic Smolyak simplex when $\omega = (1, \dots, 1)$, the
anisotropic surface index set and equivalence of surface versus full-set combination-technique
sums, and nested univariate site family membership and disjoint hierarchical decomposition.

## Main declarations

* **Minimum weight and directional level bounds**: `PaperLib.SparseGrid.anisotropicMinWeight`,
  `PaperLib.SparseGrid.anisotropicMinWeight_le`, `PaperLib.SparseGrid.le_anisotropicMinWeight_iff`,
  `PaperLib.SparseGrid.anisotropicMinWeight_pos`, `PaperLib.SparseGrid.anisotropicMinWeight_ones`,
  `PaperLib.SparseGrid.anisotropicMaxLevel`, `PaperLib.SparseGrid.one_le_anisotropicMaxLevel`,
  `PaperLib.SparseGrid.anisotropicMaxLevel_mono`, `PaperLib.SparseGrid.anisotropicMaxLevel_ones`.
* **Anisotropic $1$-based and $0$-based index sets**:
  `PaperLib.SparseGrid.anisotropicOneIdxSet`, `PaperLib.SparseGrid.mem_anisotropicOneIdxSet_iff`,
  `PaperLib.SparseGrid.le_anisotropicMaxLevel_of_mem`,
  `PaperLib.SparseGrid.anisotropicOneIdxSet_mono`,
  `PaperLib.SparseGrid.anisotropicOneIdxSet_ones_eq_smolyakOneIdxSet`,
  `PaperLib.SparseGrid.anisotropicIdxSet`, `PaperLib.SparseGrid.mem_anisotropicIdxSet_iff`,
  `PaperLib.SparseGrid.isLowerFinset_anisotropicIdxSet`,
  `PaperLib.SparseGrid.anisotropicIdxSetEquivOneIdxSet`,
  `PaperLib.SparseGrid.anisotropicIdxSet_ones_eq_smolyakSimplex`.
* **Anisotropic surface and combination-technique equivalence**:
  `PaperLib.SparseGrid.anisotropicSurface`, `PaperLib.SparseGrid.mem_anisotropicSurface_iff`,
  `PaperLib.SparseGrid.combCoeff_anisotropicIdxSet_eq_zero_of_not_mem_surface`,
  `PaperLib.SparseGrid.sum_anisotropicSurface_comb_eq_sum_anisotropicOneIdxSet_comb`,
  `PaperLib.SparseGrid.sum_anisotropicOneIdxSet_comb_eq_combTechniqueSum`,
  `PaperLib.SparseGrid.sum_anisotropicSurface_comb_eq_combTechniqueSum`,
  `PaperLib.SparseGrid.sum_anisotropicSurface_comb_eq_sparseGridSum`.
* **Anisotropic sparse grids on nested site families**:
  `PaperLib.SparseGrid.anisotropicSparseGrid`, `PaperLib.SparseGrid.mem_anisotropicSparseGrid_iff`,
  `PaperLib.SparseGrid.anisotropicSparseGrid_mono`,
  `PaperLib.SparseGrid.anisotropicSparseGrid_ones_eq_smolyak`,
  `PaperLib.SparseGrid.mem_anisotropicSparseGrid_iff_of_minimalLevel`,
  `PaperLib.SparseGrid.biUnion_anisotropicOneIdxSet_piFinset_eq_hierarchicalDelta`,
  `PaperLib.SparseGrid.card_anisotropicSparseGrid_eq_sum_hierarchicalDelta`.

## References

* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984.
  DOI: `10.1016/c2013-0-10566-1`.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, Society for Industrial
  and Applied Mathematics, Philadelphia, PA, 1992. DOI: `10.1137/1.9781611970081`.
* T. Gerstner and M. Griebel, *Numerical integration using sparse grids*, Numerical Algorithms 18
  (1998), 209–232. DOI: `10.1023/a:1019129717644`.
* H.-J. Bungartz and M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269.
  DOI: `10.1017/s0962492904000182`.
* F. Nobile, R. F. Tempone, and C. Webster, *An Anisotropic Sparse Grid Stochastic Collocation
  Method for Partial Differential Equations with Random Input Data*, SIAM Journal on Numerical
  Analysis 46 (2008), 2411–2442. DOI: `10.1137/070680540`.
* Markus Büttner, Rüdiger Kempf, Holger Wendland, *Numerical Aspects of the Tensor Product
  Multilevel Method for High-dimensional, Kernel-based Reconstruction on Sparse Grids*,
  arXiv:2502.03881 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SparseGrid

open _root_.SparseGrid

/-! ### 1. Minimum directional weight and per-coordinate maximum levels -/

/-- Minimum coordinate weight $\omega_{\min} = \min_{1 \le j \le d} \omega_j$ for a nonempty
finite coordinate family ($d \ge 1$). -/
@[expose]
def anisotropicMinWeight {d : ℕ} [NeZero d] (ω : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ω

/-- Definitional unfolding of `PaperLib.SparseGrid.anisotropicMinWeight`. -/
theorem anisotropicMinWeight_def {d : ℕ} [NeZero d] (ω : Fin d → ℝ) :
    anisotropicMinWeight ω = Finset.univ.inf' Finset.univ_nonempty ω := rfl

/-- The minimum weight is bounded above by every coordinate weight $\omega_j$. -/
theorem anisotropicMinWeight_le {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (j : Fin d) :
    anisotropicMinWeight ω ≤ ω j :=
  Finset.inf'_le ω (Finset.mem_univ j)

/-- A real number $c$ bounds `PaperLib.SparseGrid.anisotropicMinWeight ω` from below if and only if
$c \le \omega_j$ for every coordinate $j$. -/
theorem le_anisotropicMinWeight_iff {d : ℕ} [NeZero d] {ω : Fin d → ℝ} {c : ℝ} :
    c ≤ anisotropicMinWeight ω ↔ ∀ j : Fin d, c ≤ ω j := by
  rw [anisotropicMinWeight_def, Finset.le_inf'_iff]
  simp

/-- Positivity of `PaperLib.SparseGrid.anisotropicMinWeight` when all coordinate weights are
positive. -/
theorem anisotropicMinWeight_pos {d : ℕ} [NeZero d] {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) :
    0 < anisotropicMinWeight ω := by
  rw [anisotropicMinWeight_def, Finset.lt_inf'_iff]
  exact fun j _ ↦ hω j

/-- Nonnegativity of `PaperLib.SparseGrid.anisotropicMinWeight` when all coordinate weights are
nonnegative. -/
theorem anisotropicMinWeight_nonneg {d : ℕ} [NeZero d] {ω : Fin d → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    0 ≤ anisotropicMinWeight ω :=
  le_anisotropicMinWeight_iff.mpr hω

/-- For nonnegative weights, the minimum weight is at most the total weight $\sum_j \omega_j$. -/
theorem anisotropicMinWeight_le_sum {d : ℕ} [NeZero d] {ω : Fin d → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    anisotropicMinWeight ω ≤ ∑ j : Fin d, ω j := by
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩
  calc anisotropicMinWeight ω ≤ ω j₀ := anisotropicMinWeight_le ω j₀
    _ ≤ ∑ j : Fin d, ω j := Finset.single_le_sum (fun j _ ↦ hω j) (Finset.mem_univ j₀)

/-- For the isotropic unit weight vector $\omega = (1, \dots, 1)$,
`PaperLib.SparseGrid.anisotropicMinWeight` equals $1$. -/
@[simp, grind =]
theorem anisotropicMinWeight_ones (d : ℕ) [NeZero d] :
    anisotropicMinWeight (fun _ : Fin d ↦ (1 : ℝ)) = 1 :=
  le_antisymm (anisotropicMinWeight_le _ ⟨0, NeZero.pos d⟩)
    (le_anisotropicMinWeight_iff.mpr fun _ ↦ le_rfl)

/-- Maximum $1$-based directional level
$m_j(\omega, \ell) = \lfloor \ell \, \omega_{\min} / \omega_j \rfloor + 1$ along coordinate
$j$. -/
@[expose]
noncomputable def anisotropicMaxLevel {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) (j : Fin d) : ℕ :=
  ⌊ℓ * anisotropicMinWeight ω / ω j⌋₊ + 1

/-- Definitional unfolding of `PaperLib.SparseGrid.anisotropicMaxLevel`. -/
theorem anisotropicMaxLevel_def {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) (j : Fin d) :
    anisotropicMaxLevel ω ℓ j = ⌊ℓ * anisotropicMinWeight ω / ω j⌋₊ + 1 := rfl

/-- Every per-coordinate maximum level `PaperLib.SparseGrid.anisotropicMaxLevel` is at least $1$. -/
theorem one_le_anisotropicMaxLevel {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) (j : Fin d) :
    1 ≤ anisotropicMaxLevel ω ℓ j :=
  Nat.le_add_left 1 _

/-- Monotonicity of `PaperLib.SparseGrid.anisotropicMaxLevel` in the level threshold $\ell$ when all
weights are positive. -/
theorem anisotropicMaxLevel_mono {d : ℕ} [NeZero d] {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j)
    {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) (j : Fin d) :
    anisotropicMaxLevel ω ℓ₁ j ≤ anisotropicMaxLevel ω ℓ₂ j := by
  rw [anisotropicMaxLevel_def, anisotropicMaxLevel_def]
  refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hℓ (anisotropicMinWeight_pos hω).le) (hω j).le

/-- For isotropic unit weights $\omega = (1, \dots, 1)$, `PaperLib.SparseGrid.anisotropicMaxLevel`
simplifies to $\lfloor \ell \rfloor + 1$. -/
@[simp, grind =]
theorem anisotropicMaxLevel_ones {d : ℕ} [NeZero d] (ℓ : ℝ) (j : Fin d) :
    anisotropicMaxLevel (fun _ : Fin d ↦ (1 : ℝ)) ℓ j = ⌊ℓ⌋₊ + 1 := by
  simp [anisotropicMaxLevel_def]

/-! ### 2. Anisotropic $1$-based and $0$-based multi-index sets -/

/-- The $1$-based anisotropic Smolyak multi-index set
$\mathcal{I}_{\omega, \ell} = \{\lambda \in \mathbb{N}^d : (\forall j,\, 1 \le \lambda_j) \land
\sum_{j=1}^d (\lambda_j - 1)\omega_j \le \ell \, \omega_{\min}\}$, constructed explicitly as a
filtered coordinate box bounded by `PaperLib.SparseGrid.anisotropicMaxLevel`. -/
@[expose]
noncomputable def anisotropicOneIdxSet {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    Finset (Fin d → ℕ) :=
  (LowerGrid.boxFinset fun j : Fin d ↦ anisotropicMaxLevel ω ℓ j + 1).filter
    fun lam ↦ (∀ j, 1 ≤ lam j) ∧
      ∑ j : Fin d, ((lam j : ℝ) - 1) * ω j ≤ ℓ * anisotropicMinWeight ω

/-- Definitional unfolding of `PaperLib.SparseGrid.anisotropicOneIdxSet`. -/
theorem anisotropicOneIdxSet_def {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    anisotropicOneIdxSet ω ℓ =
      (LowerGrid.boxFinset fun j : Fin d ↦ anisotropicMaxLevel ω ℓ j + 1).filter
        fun lam ↦ (∀ j, 1 ≤ lam j) ∧
          ∑ j : Fin d, ((lam j : ℝ) - 1) * ω j ≤ ℓ * anisotropicMinWeight ω := rfl

/-- Every coordinate of $\lambda \in \mathcal{I}_{\omega, \ell}$ is bounded by
`PaperLib.SparseGrid.anisotropicMaxLevel ω ℓ j`. -/
theorem le_anisotropicMaxLevel_of_mem {d : ℕ} [NeZero d] {ω : Fin d → ℝ} {ℓ : ℝ}
    {lam : Fin d → ℕ} (hlam : lam ∈ anisotropicOneIdxSet ω ℓ) (j : Fin d) :
    lam j ≤ anisotropicMaxLevel ω ℓ j :=
  Nat.lt_succ_iff.mp (LowerGrid.mem_boxFinset.mp (Finset.mem_filter.mp hlam).1 j)

/-- Every coordinate of $\lambda \in \mathcal{I}_{\omega, \ell}$ satisfies $1 \le \lambda_j$. -/
theorem one_le_of_mem_anisotropicOneIdxSet {d : ℕ} [NeZero d] {ω : Fin d → ℝ} {ℓ : ℝ}
    {lam : Fin d → ℕ} (hlam : lam ∈ anisotropicOneIdxSet ω ℓ) (j : Fin d) :
    1 ≤ lam j :=
  (Finset.mem_filter.mp hlam).2.1 j

private lemma le_anisotropicMaxLevel_of_sum_le {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} {lam : Fin d → ℕ} (h1 : ∀ j, 1 ≤ lam j)
    (hsum : ∑ j : Fin d, ((lam j : ℝ) - 1) * ω j ≤ ℓ * anisotropicMinWeight ω) (j : Fin d) :
    lam j ≤ anisotropicMaxLevel ω ℓ j := by
  have hterm_nonneg : ∀ i : Fin d, 0 ≤ ((lam i : ℝ) - 1) * ω i := fun i ↦ by
    have hi : (1 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast h1 i
    exact mul_nonneg (sub_nonneg.mpr hi) (hω i).le
  have hj_le : ((lam j : ℝ) - 1) * ω j ≤ ℓ * anisotropicMinWeight ω :=
    (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ j)).trans hsum
  have hdiv : ((lam j - 1 : ℕ) : ℝ) ≤ ℓ * anisotropicMinWeight ω / ω j := by
    rw [Nat.cast_sub (h1 j), Nat.cast_one]
    exact (le_div_iff₀ (hω j)).mpr hj_le
  have hfloor : lam j - 1 ≤ ⌊ℓ * anisotropicMinWeight ω / ω j⌋₊ := Nat.le_floor hdiv
  have hlj1 := h1 j
  rw [anisotropicMaxLevel_def]
  omega

/-- When all weights are positive and $\ell \ge 0$, the box bound is redundant:
$\lambda \in \mathcal{I}_{\omega, \ell}$ if and only if $\lambda_j \ge 1$ for all $j$ and
$\sum_{j=1}^d (\lambda_j - 1)\omega_j \le \ell \, \omega_{\min}$. -/
@[grind =]
theorem mem_anisotropicOneIdxSet_iff {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {lam : Fin d → ℕ} :
    lam ∈ anisotropicOneIdxSet ω ℓ ↔
      (∀ j, 1 ≤ lam j) ∧ ∑ j : Fin d, ((lam j : ℝ) - 1) * ω j ≤ ℓ * anisotropicMinWeight ω := by
  have _ := hℓ
  rw [anisotropicOneIdxSet_def, Finset.mem_filter, LowerGrid.mem_boxFinset]
  refine ⟨fun h ↦ h.2, fun ⟨h1, hsum⟩ ↦ ⟨fun j ↦ ?_, ⟨h1, hsum⟩⟩⟩
  exact Nat.lt_succ_of_le (le_anisotropicMaxLevel_of_sum_le hω h1 hsum j)

/-- For positive weights and $\ell < 0$, the $1$-based anisotropic index set is empty. -/
theorem anisotropicOneIdxSet_eq_empty_of_lt_zero {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : ℓ < 0) :
    anisotropicOneIdxSet ω ℓ = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ ?_
  obtain ⟨h1, hsum⟩ := (Finset.mem_filter.mp hlam).2
  have hnonneg : 0 ≤ ∑ j : Fin d, ((lam j : ℝ) - 1) * ω j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h1 j)) (hω j).le
  have hneg : ℓ * anisotropicMinWeight ω < 0 :=
    mul_neg_of_neg_of_pos hℓ (anisotropicMinWeight_pos hω)
  linarith

/-- For positive weights and $\ell \ge 0$, the all-ones multi-index $(1, \dots, 1)$ belongs to
$\mathcal{I}_{\omega, \ell}$. -/
theorem ones_mem_anisotropicOneIdxSet {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (fun _ : Fin d ↦ 1) ∈ anisotropicOneIdxSet ω ℓ := by
  rw [mem_anisotropicOneIdxSet_iff hω hℓ]
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  simp only [Nat.cast_one, sub_self, zero_mul, Finset.sum_const_zero]
  exact mul_nonneg hℓ (anisotropicMinWeight_pos hω).le

/-- Monotonicity of `PaperLib.SparseGrid.anisotropicOneIdxSet` in the level threshold $\ell$ for
positive weights. -/
theorem anisotropicOneIdxSet_mono {d : ℕ} [NeZero d] {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j)
    {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) :
    anisotropicOneIdxSet ω ℓ₁ ⊆ anisotropicOneIdxSet ω ℓ₂ := by
  rcases lt_or_ge ℓ₁ 0 with hneg | hnonneg
  · rw [anisotropicOneIdxSet_eq_empty_of_lt_zero hω hneg]
    exact Finset.empty_subset _
  · intro lam hlam
    obtain ⟨h1, hsum⟩ := (mem_anisotropicOneIdxSet_iff hω hnonneg).mp hlam
    rw [mem_anisotropicOneIdxSet_iff hω (hnonneg.trans hℓ)]
    exact ⟨h1, hsum.trans (mul_le_mul_of_nonneg_right hℓ (anisotropicMinWeight_pos hω).le)⟩

/-- At threshold $\ell = 0$ with positive weights, $\mathcal{I}_{\omega, 0} = \{(1, \dots, 1)\}$. -/
theorem anisotropicOneIdxSet_zero_right {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) :
    anisotropicOneIdxSet ω 0 = {fun _ : Fin d ↦ 1} := by
  ext lam
  rw [mem_anisotropicOneIdxSet_iff hω le_rfl, Finset.mem_singleton]
  simp only [zero_mul]
  refine ⟨fun ⟨h1, hsum⟩ ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ((lam i : ℝ) - 1) * ω i :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h1 i)) (hω i).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (le_antisymm hsum
    (Finset.sum_nonneg hnonneg)) j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hzero with hsub | hω0
  · have hcast : (lam j : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_injective hcast
  · exact absurd hω0 (hω j).ne'

/-- When $\omega = (1, \dots, 1)$ and $\ell \ge 0$, `PaperLib.SparseGrid.anisotropicOneIdxSet`
recovers the isotropic $1$-based Smolyak index set `PaperLib.SparseGrid.smolyakOneIdxSet d ⌊ℓ⌋₊`. -/
theorem anisotropicOneIdxSet_ones_eq_smolyakOneIdxSet (d : ℕ) [NeZero d] {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    anisotropicOneIdxSet (fun _ : Fin d ↦ (1 : ℝ)) ℓ = smolyakOneIdxSet d ⌊ℓ⌋₊ := by
  ext lam
  have hω : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [mem_anisotropicOneIdxSet_iff hω hℓ, mem_smolyakOneIdxSet, anisotropicMinWeight_ones]
  refine and_congr_right fun h1 ↦ ?_
  have hd_le : d ≤ ∑ j : Fin d, lam j := by
    calc d = ∑ _ : Fin d, 1 := by simp
      _ ≤ ∑ j : Fin d, lam j := Finset.sum_le_sum fun j _ ↦ h1 j
  have hsum_cast : (∑ j : Fin d, ((lam j : ℝ) - 1) * 1) =
      (((∑ j : Fin d, lam j) - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd_le, Nat.cast_sum]
    simp [Finset.sum_sub_distrib]
  rw [hsum_cast, mul_one, ← Nat.le_floor_iff hℓ]
  omega

/-- The $0$-based anisotropic Smolyak multi-index set
$\Sigma_{\omega, \ell} = \{\nu \in \mathbb{N}^d : \sum_{j=1}^d \nu_j \omega_j \le
\ell \, \omega_{\min}\}$, constructed explicitly as a filtered coordinate box. -/
@[expose]
noncomputable def anisotropicIdxSet {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    Finset (Fin d → ℕ) :=
  (LowerGrid.boxFinset fun j : Fin d ↦ anisotropicMaxLevel ω ℓ j).filter
    fun ν ↦ ∑ j : Fin d, (ν j : ℝ) * ω j ≤ ℓ * anisotropicMinWeight ω

/-- Definitional unfolding of `PaperLib.SparseGrid.anisotropicIdxSet`. -/
theorem anisotropicIdxSet_def {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    anisotropicIdxSet ω ℓ =
      (LowerGrid.boxFinset fun j : Fin d ↦ anisotropicMaxLevel ω ℓ j).filter
        fun ν ↦ ∑ j : Fin d, (ν j : ℝ) * ω j ≤ ℓ * anisotropicMinWeight ω := rfl

/-- Coordinate shift correspondence: $(j \mapsto \nu_j + 1) \in \mathcal{I}_{\omega, \ell}$ if and
only if $\nu \in \Sigma_{\omega, \ell}$. -/
theorem add_one_mem_anisotropicOneIdxSet_iff {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ)
    (ν : Fin d → ℕ) :
    (fun j ↦ ν j + 1) ∈ anisotropicOneIdxSet ω ℓ ↔ ν ∈ anisotropicIdxSet ω ℓ := by
  rw [anisotropicOneIdxSet_def, anisotropicIdxSet_def, Finset.mem_filter, Finset.mem_filter,
    LowerGrid.mem_boxFinset, LowerGrid.mem_boxFinset]
  simp only [Nat.add_lt_add_iff_right, Nat.le_add_left, implies_true, true_and,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Membership characterization for `PaperLib.SparseGrid.anisotropicIdxSet` when all weights are
positive and $\ell \ge 0$. -/
@[simp, grind =]
theorem mem_anisotropicIdxSet_iff {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {ν : Fin d → ℕ} :
    ν ∈ anisotropicIdxSet ω ℓ ↔
      ∑ j : Fin d, (ν j : ℝ) * ω j ≤ ℓ * anisotropicMinWeight ω := by
  rw [← add_one_mem_anisotropicOneIdxSet_iff, mem_anisotropicOneIdxSet_iff hω hℓ]
  simp

/-- For positive weights and $\ell \ge 0$, the zero multi-index belongs to
`PaperLib.SparseGrid.anisotropicIdxSet ω ℓ`. -/
theorem zero_mem_anisotropicIdxSet {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (0 : Fin d → ℕ) ∈ anisotropicIdxSet ω ℓ := by
  rw [mem_anisotropicIdxSet_iff hω hℓ]
  simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
  exact mul_nonneg hℓ (anisotropicMinWeight_pos hω).le

/-- Monotonicity of `PaperLib.SparseGrid.anisotropicIdxSet` in the level threshold $\ell$ for
positive weights. -/
theorem anisotropicIdxSet_mono {d : ℕ} [NeZero d] {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j)
    {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) :
    anisotropicIdxSet ω ℓ₁ ⊆ anisotropicIdxSet ω ℓ₂ := fun ν hν ↦
  (add_one_mem_anisotropicOneIdxSet_iff ω ℓ₂ ν).mp
    (anisotropicOneIdxSet_mono hω hℓ ((add_one_mem_anisotropicOneIdxSet_iff ω ℓ₁ ν).mpr hν))

/-- Every $0$-based anisotropic index set $\Sigma_{\omega, \ell}$ ($\omega > 0$, $\ell \ge 0$) is a
downward-closed finite lower set in $\mathbb{N}^d$. -/
theorem isLowerFinset_anisotropicIdxSet {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    LowerGrid.IsLowerFinset (anisotropicIdxSet ω ℓ) := by
  rw [LowerGrid.isLowerFinset_iff]
  intro ν hν μ hμ
  rw [mem_anisotropicIdxSet_iff hω hℓ] at hν ⊢
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hν
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ j) (hω j).le

/-- Explicit coordinate-shift equivalence $\Sigma_{\omega, \ell} \simeq \mathcal{I}_{\omega, \ell}$
given by $\nu \mapsto (j \mapsto \nu_j + 1)$ and inverse
$\lambda \mapsto (j \mapsto \lambda_j - 1)$. -/
@[expose]
noncomputable def anisotropicIdxSetEquivOneIdxSet {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    anisotropicIdxSet ω ℓ ≃ anisotropicOneIdxSet ω ℓ where
  toFun ν :=
    ⟨fun j ↦ ν.val j + 1, (add_one_mem_anisotropicOneIdxSet_iff ω ℓ ν.val).mpr ν.property⟩
  invFun lam := ⟨fun j ↦ lam.val j - 1, by
    rw [← add_one_mem_anisotropicOneIdxSet_iff]
    have heq : (fun j ↦ (lam.val j - 1) + 1) = lam.val :=
      funext fun j ↦ Nat.sub_add_cancel (one_le_of_mem_anisotropicOneIdxSet lam.property j)
    rw [heq]
    exact lam.property⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ Nat.add_sub_cancel _ 1
  right_inv lam := Subtype.ext <| funext fun j ↦
    Nat.sub_add_cancel (one_le_of_mem_anisotropicOneIdxSet lam.property j)

@[simp, grind =]
theorem anisotropicIdxSetEquivOneIdxSet_apply {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ)
    (ν : anisotropicIdxSet ω ℓ) :
    (anisotropicIdxSetEquivOneIdxSet ω ℓ ν : Fin d → ℕ) = fun j ↦ (ν : Fin d → ℕ) j + 1 := rfl

@[simp, grind =]
theorem anisotropicIdxSetEquivOneIdxSet_symm_apply {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ)
    (lam : anisotropicOneIdxSet ω ℓ) :
    ((anisotropicIdxSetEquivOneIdxSet ω ℓ).symm lam : Fin d → ℕ) =
      fun j ↦ (lam : Fin d → ℕ) j - 1 := rfl

/-- The $0$-based and $1$-based anisotropic index sets have equal cardinality. -/
theorem card_anisotropicIdxSet_eq_card_anisotropicOneIdxSet {d : ℕ} [NeZero d]
    (ω : Fin d → ℝ) (ℓ : ℝ) :
    (anisotropicIdxSet ω ℓ).card = (anisotropicOneIdxSet ω ℓ).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (anisotropicIdxSetEquivOneIdxSet ω ℓ),
    Fintype.card_coe]

/-- When $\omega = (1, \dots, 1)$ and $\ell \ge 0$, `PaperLib.SparseGrid.anisotropicIdxSet`
recovers the isotropic $0$-based Smolyak simplex `PaperLib.SparseGrid.smolyakSimplex d ⌊ℓ⌋₊`. -/
theorem anisotropicIdxSet_ones_eq_smolyakSimplex (d : ℕ) [NeZero d] {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    anisotropicIdxSet (fun _ : Fin d ↦ (1 : ℝ)) ℓ = smolyakSimplex d ⌊ℓ⌋₊ := by
  ext ν
  rw [← add_one_mem_anisotropicOneIdxSet_iff,
    anisotropicOneIdxSet_ones_eq_smolyakOneIdxSet d hℓ, mem_smolyakOneIdxSet, mem_smolyakSimplex]
  simp only [Nat.le_add_left, implies_true, true_and]
  have hsum : ∑ j : Fin d, (ν j + 1) = (∑ j : Fin d, ν j) + d := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hsum]
  omega

/-! ### 3. Anisotropic surface index set and combination-technique equivalence -/

/-- The anisotropic surface index set
$\partial \mathcal{I}_{\omega, \ell} = \mathcal{I}_{\omega, \ell} \setminus
\mathcal{I}_{\omega, \ell - (\sum_j \omega_j)/\omega_{\min}}$, consisting of multi-indices whose
diagonal successor $\lambda + \mathbf{1}$ leaves $\mathcal{I}_{\omega, \ell}$. -/
@[expose]
noncomputable def anisotropicSurface {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    Finset (Fin d → ℕ) :=
  anisotropicOneIdxSet ω ℓ \
    anisotropicOneIdxSet ω (ℓ - (∑ j : Fin d, ω j) / anisotropicMinWeight ω)

/-- Definitional unfolding of `PaperLib.SparseGrid.anisotropicSurface`. -/
theorem anisotropicSurface_def {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    anisotropicSurface ω ℓ =
      anisotropicOneIdxSet ω ℓ \
        anisotropicOneIdxSet ω (ℓ - (∑ j : Fin d, ω j) / anisotropicMinWeight ω) := rfl

/-- The anisotropic surface $\partial \mathcal{I}_{\omega, \ell}$ is a subset of
$\mathcal{I}_{\omega, \ell}$. -/
theorem anisotropicSurface_subset {d : ℕ} [NeZero d] (ω : Fin d → ℝ) (ℓ : ℝ) :
    anisotropicSurface ω ℓ ⊆ anisotropicOneIdxSet ω ℓ :=
  Finset.sdiff_subset

/-- Diagonal-shift characterization of `PaperLib.SparseGrid.anisotropicSurface`: for positive
weights and $\ell \ge 0$, $\lambda \in \partial \mathcal{I}_{\omega, \ell}$ if and only if
$\lambda \in \mathcal{I}_{\omega, \ell}$ and $\lambda + \mathbf{1} \notin
\mathcal{I}_{\omega, \ell}$. -/
theorem mem_anisotropicSurface_iff {d : ℕ} [NeZero d] {ω : Fin d → ℝ}
    (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {lam : Fin d → ℕ} :
    lam ∈ anisotropicSurface ω ℓ ↔
      lam ∈ anisotropicOneIdxSet ω ℓ ∧ (fun j ↦ lam j + 1) ∉ anisotropicOneIdxSet ω ℓ := by
  rw [anisotropicSurface_def, Finset.mem_sdiff]
  refine and_congr_right fun hlam ↦ ?_
  have hω_min : 0 < anisotropicMinWeight ω := anisotropicMinWeight_pos hω
  let W : ℝ := ∑ j : Fin d, ω j
  let ℓ' : ℝ := ℓ - W / anisotropicMinWeight ω
  have hsum_succ : ∑ j : Fin d, (((lam j + 1 : ℕ) : ℝ) - 1) * ω j =
      (∑ j : Fin d, ((lam j : ℝ) - 1) * ω j) + W := by
    have hterm : ∀ j : Fin d, (((lam j + 1 : ℕ) : ℝ) - 1) * ω j =
        ((lam j : ℝ) - 1) * ω j + ω j := fun j ↦ by
      push_cast
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rfl
  rw [not_iff_not]
  rcases lt_or_ge ℓ' 0 with hneg | hnonneg
  · rw [anisotropicOneIdxSet_eq_empty_of_lt_zero hω hneg]
    simp only [Finset.notMem_empty, false_iff]
    intro hsucc
    obtain ⟨_, hsum⟩ := (mem_anisotropicOneIdxSet_iff hω hℓ).mp hsucc
    rw [hsum_succ] at hsum
    have hlam_nonneg : 0 ≤ ∑ j : Fin d, ((lam j : ℝ) - 1) * ω j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (by exact_mod_cast one_le_of_mem_anisotropicOneIdxSet hlam j)) (hω j).le
    have hW_le : W / anisotropicMinWeight ω ≤ ℓ := (div_le_iff₀ hω_min).mpr (by linarith)
    linarith [show ℓ' = ℓ - W / anisotropicMinWeight ω from rfl]
  · rw [mem_anisotropicOneIdxSet_iff hω hnonneg, mem_anisotropicOneIdxSet_iff hω hℓ, hsum_succ]
    have hmul : ℓ' * anisotropicMinWeight ω = ℓ * anisotropicMinWeight ω - W := by
      dsimp only [ℓ']
      rw [sub_mul, div_mul_cancel₀ _ hω_min.ne']
    rw [hmul]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨fun _ ↦ Nat.le_add_left 1 _, by linarith⟩,
      fun ⟨_, h⟩ ↦ ⟨one_le_of_mem_anisotropicOneIdxSet hlam, by linarith⟩⟩

/-- Every interior multi-index $\lambda \in \mathcal{I}_{\omega, \ell} \setminus
\partial \mathcal{I}_{\omega, \ell}$ has vanishing combination coefficient
$\sum_{\beta \in \{0, 1\}^d} (-1)^{|\beta|_1} \chi_{\mathcal{I}_{\omega, \ell}}(\lambda + \beta) =
0$. -/
theorem combCoeff_anisotropicIdxSet_eq_zero_of_not_mem_surface {d : ℕ} [NeZero d]
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {lam : Fin d → ℕ}
    (hlam : lam ∈ anisotropicOneIdxSet ω ℓ) (hnotSurf : lam ∉ anisotropicSurface ω ℓ) :
    (∑ β : Fin d → Fin 2, if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
      (-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ)) else 0) = 0 := by
  have hsucc : (fun j ↦ lam j + 1) ∈ anisotropicOneIdxSet ω ℓ := by
    by_contra hnot
    exact hnotSurf ((mem_anisotropicSurface_iff hω hℓ).mpr ⟨hlam, hnot⟩)
  obtain ⟨_, hsucc_sum⟩ := (mem_anisotropicOneIdxSet_iff hω hℓ).mp hsucc
  have hall_mem : ∀ β : Fin d → Fin 2,
      (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ := fun β ↦ by
    rw [mem_anisotropicOneIdxSet_iff hω hℓ]
    refine ⟨fun j ↦ le_trans (one_le_of_mem_anisotropicOneIdxSet hlam j) (Nat.le_add_right _ _), ?_⟩
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hsucc_sum
    have hβ : (β j : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (β j).isLt
    have hcast : ((lam j + (β j : ℕ) : ℕ) : ℝ) - 1 ≤ (((lam j + 1 : ℕ) : ℝ) - 1) := by
      have : (lam j + (β j : ℕ) : ℕ) ≤ lam j + 1 := Nat.add_le_add_left hβ _
      linarith [show ((lam j + (β j : ℕ) : ℕ) : ℝ) ≤ ((lam j + 1 : ℕ) : ℝ) by exact_mod_cast this]
    exact mul_le_mul_of_nonneg_right hcast (hω j).le
  simp_rw [hall_mem, ite_true]
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine Finset.sum_involution (fun β _ ↦ Function.update β j₀ (1 - β j₀))
    (fun β _ ↦ ?_) (fun β _ _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun β _ ↦ ?_)
  · have hsum_split := Finset.add_sum_erase Finset.univ (fun j ↦ (β j : ℕ)) (Finset.mem_univ j₀)
    have hsum_upd := Finset.add_sum_erase Finset.univ
      (fun j ↦ (Function.update β j₀ (1 - β j₀) j : ℕ)) (Finset.mem_univ j₀)
    have herase : (∑ j ∈ Finset.univ.erase j₀, (Function.update β j₀ (1 - β j₀) j : ℕ)) =
        ∑ j ∈ Finset.univ.erase j₀, (β j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, herase] at hsum_upd
    have hbit : ∀ b : Fin 2, ((1 - b : Fin 2) : ℕ) + (b : ℕ) = 1 := fun b ↦ by
      fin_cases b <;> rfl
    have hpair : (∑ j : Fin d, (Function.update β j₀ (1 - β j₀) j : ℕ)) +
        (∑ j : Fin d, (β j : ℕ)) = 1 + 2 * ∑ j ∈ Finset.univ.erase j₀, (β j : ℕ) := by
      have h0 := hbit (β j₀)
      omega
    have hparity : (∑ j : Fin d, (Function.update β j₀ (1 - β j₀) j : ℕ)) =
        (∑ j : Fin d, (β j : ℕ)) + 1 ∨
        (∑ j : Fin d, (β j : ℕ)) =
          (∑ j : Fin d, (Function.update β j₀ (1 - β j₀) j : ℕ)) + 1 := by
      omega
    rcases hparity with h1 | h2
    · rw [h1, pow_succ]
      ring
    · rw [h2, pow_succ]
      ring
  · intro heq
    have hc := congr_fun heq j₀
    rw [Function.update_self] at hc
    generalize β j₀ = b at hc
    fin_cases b <;> cases hc
  · ext j
    rcases eq_or_ne j j₀ with rfl | hj
    · simp only [Function.update_self]
      generalize β j₀ = b
      fin_cases b <;> rfl
    · simp [Function.update_of_ne hj]

/-- **Anisotropic surface combination reduction**: restricting the combination-technique sum from
$\mathcal{I}_{\omega, \ell}$ to its surface $\partial \mathcal{I}_{\omega, \ell}$ leaves the sum
unchanged for any family $P : (\mathrm{Fin}\, d \to \mathbb{N}) \to E$ in an additive commutative
group $E$. -/
theorem sum_anisotropicSurface_comb_eq_sum_anisotropicOneIdxSet_comb {d : ℕ} [NeZero d]
    {E : Type*} [AddCommGroup E] (P : (Fin d → ℕ) → E)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (∑ lam ∈ anisotropicSurface ω ℓ, ∑ β : Fin d → Fin 2,
      if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
        ((-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ))) • P lam else 0) =
      ∑ lam ∈ anisotropicOneIdxSet ω ℓ, ∑ β : Fin d → Fin 2,
        if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
          ((-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ))) • P lam else 0 := by
  refine Finset.sum_subset (anisotropicSurface_subset ω ℓ) fun lam hlam hnotSurf ↦ ?_
  have hfactor : (∑ β : Fin d → Fin 2,
      if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
        ((-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ))) • P lam else 0) =
      (∑ β : Fin d → Fin 2, if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
        (-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ)) else 0) • P lam := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hfactor, combCoeff_anisotropicIdxSet_eq_zero_of_not_mem_surface hω hℓ hlam hnotSurf,
    zero_smul]

/-- Reindexing the $1$-based combination sum over $\mathcal{I}_{\omega, \ell}$ along the shift
equivalence `PaperLib.SparseGrid.anisotropicIdxSetEquivOneIdxSet` yields
`SparseGrid.combTechniqueSum` on the $0$-based index set $\Sigma_{\omega, \ell}$. -/
theorem sum_anisotropicOneIdxSet_comb_eq_combTechniqueSum {d : ℕ} [NeZero d]
    {E : Type*} [AddCommGroup E] (P : (Fin d → ℕ) → E) (ω : Fin d → ℝ) (ℓ : ℝ) :
    (∑ lam ∈ anisotropicOneIdxSet ω ℓ, ∑ β : Fin d → Fin 2,
      if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
        ((-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ))) • P lam else 0) =
      combTechniqueSum (fun ν ↦ P (fun j ↦ ν j + 1)) (anisotropicIdxSet ω ℓ) := by
  rw [combTechniqueSum_def, ← Finset.sum_attach (anisotropicOneIdxSet ω ℓ),
    ← Finset.sum_attach (anisotropicIdxSet ω ℓ)]
  refine (Fintype.sum_equiv (anisotropicIdxSetEquivOneIdxSet ω ℓ) _ _ fun ν ↦ ?_).symm
  rw [LowerGrid.combCoeff_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hmem_iff : (fun j ↦ ν.val j + (β j : ℕ)) ∈ anisotropicIdxSet ω ℓ ↔
      (fun j ↦ (anisotropicIdxSetEquivOneIdxSet ω ℓ ν : Fin d → ℕ) j + (β j : ℕ)) ∈
        anisotropicOneIdxSet ω ℓ := by
    rw [← add_one_mem_anisotropicOneIdxSet_iff]
    have hfun : (fun j ↦ (ν.val j + (β j : ℕ)) + 1) =
        fun j ↦ (anisotropicIdxSetEquivOneIdxSet ω ℓ ν : Fin d → ℕ) j + (β j : ℕ) :=
      funext fun j ↦ by simp [Nat.add_right_comm]
    rw [hfun]
  rw [if_congr hmem_iff rfl rfl]
  split_ifs <;> simp

/-- Connecting the anisotropic surface combination sum directly to
`SparseGrid.combTechniqueSum` on $\Sigma_{\omega, \ell}$. -/
theorem sum_anisotropicSurface_comb_eq_combTechniqueSum {d : ℕ} [NeZero d]
    {E : Type*} [AddCommGroup E] (P : (Fin d → ℕ) → E)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (∑ lam ∈ anisotropicSurface ω ℓ, ∑ β : Fin d → Fin 2,
      if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
        ((-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ))) • P lam else 0) =
      combTechniqueSum (fun ν ↦ P (fun j ↦ ν j + 1)) (anisotropicIdxSet ω ℓ) := by
  rw [sum_anisotropicSurface_comb_eq_sum_anisotropicOneIdxSet_comb P hω hℓ,
    sum_anisotropicOneIdxSet_comb_eq_combTechniqueSum]

/-- Connecting the anisotropic surface combination sum directly to the hierarchical
`SparseGrid.sparseGridSum` on $\Sigma_{\omega, \ell}$. -/
theorem sum_anisotropicSurface_comb_eq_sparseGridSum {d : ℕ} [NeZero d]
    {E : Type*} [AddCommGroup E] (P : (Fin d → ℕ) → E)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (∑ lam ∈ anisotropicSurface ω ℓ, ∑ β : Fin d → Fin 2,
      if (fun j ↦ lam j + (β j : ℕ)) ∈ anisotropicOneIdxSet ω ℓ then
        ((-1 : ℤ) ^ (∑ j : Fin d, (β j : ℕ))) • P lam else 0) =
      sparseGridSum (fun ν ↦ P (fun j ↦ ν j + 1)) (anisotropicIdxSet ω ℓ) := by
  rw [sum_anisotropicSurface_comb_eq_combTechniqueSum P hω hℓ,
    sparseGridSum_eq_combTechniqueSum _ (isLowerFinset_anisotropicIdxSet hω hℓ)]

/-! ### 4. Anisotropic sparse grids on general nested site families -/

/-- The anisotropic sparse grid $\mathcal{H}_{\omega, \ell}(X) =
\bigcup_{\lambda \in \mathcal{I}_{\omega, \ell}} \prod_{j=1}^d X_j(\lambda_j)$ associated to a
family of univariate finite site sets $X_j : \mathbb{N} \to \mathrm{Finset}(\alpha_j)$. -/
@[expose]
noncomputable def anisotropicSparseGrid {d : ℕ} [NeZero d] {α : Fin d → Type*}
    [∀ j, DecidableEq (α j)] (X : (j : Fin d) → ℕ → Finset (α j))
    (ω : Fin d → ℝ) (ℓ : ℝ) : Finset ((j : Fin d) → α j) :=
  (anisotropicOneIdxSet ω ℓ).biUnion fun lam ↦ Fintype.piFinset fun j ↦ X j (lam j)

/-- Definitional unfolding of `PaperLib.SparseGrid.anisotropicSparseGrid`. -/
theorem anisotropicSparseGrid_def {d : ℕ} [NeZero d] {α : Fin d → Type*}
    [∀ j, DecidableEq (α j)] (X : (j : Fin d) → ℕ → Finset (α j))
    (ω : Fin d → ℝ) (ℓ : ℝ) :
    anisotropicSparseGrid X ω ℓ =
      (anisotropicOneIdxSet ω ℓ).biUnion fun lam ↦ Fintype.piFinset fun j ↦ X j (lam j) := rfl

/-- Membership characterization for `PaperLib.SparseGrid.anisotropicSparseGrid`. -/
@[grind =]
theorem mem_anisotropicSparseGrid_iff {d : ℕ} [NeZero d] {α : Fin d → Type*}
    [∀ j, DecidableEq (α j)] {X : (j : Fin d) → ℕ → Finset (α j)}
    {ω : Fin d → ℝ} {ℓ : ℝ} {x : (j : Fin d) → α j} :
    x ∈ anisotropicSparseGrid X ω ℓ ↔
      ∃ lam ∈ anisotropicOneIdxSet ω ℓ, ∀ j, x j ∈ X j (lam j) := by
  rw [anisotropicSparseGrid_def, Finset.mem_biUnion]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Fintype.mem_piFinset

/-- Monotonicity of `PaperLib.SparseGrid.anisotropicSparseGrid` in the level threshold $\ell$ for
positive weights. -/
theorem anisotropicSparseGrid_mono {d : ℕ} [NeZero d] {α : Fin d → Type*}
    [∀ j, DecidableEq (α j)] (X : (j : Fin d) → ℕ → Finset (α j))
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) :
    anisotropicSparseGrid X ω ℓ₁ ⊆ anisotropicSparseGrid X ω ℓ₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (anisotropicOneIdxSet_mono hω hℓ)

/-- For isotropic unit weights $\omega = (1, \dots, 1)$ and $\ell \ge 0$,
`PaperLib.SparseGrid.anisotropicSparseGrid` coincides with the standard Smolyak sparse grid union
over `PaperLib.SparseGrid.smolyakOneIdxSet d ⌊ℓ⌋₊`. -/
theorem anisotropicSparseGrid_ones_eq_smolyak {d : ℕ} [NeZero d] {α : Fin d → Type*}
    [∀ j, DecidableEq (α j)] (X : (j : Fin d) → ℕ → Finset (α j))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    anisotropicSparseGrid X (fun _ : Fin d ↦ (1 : ℝ)) ℓ =
      (smolyakOneIdxSet d ⌊ℓ⌋₊).biUnion fun lam ↦ Fintype.piFinset fun j ↦ X j (lam j) := by
  rw [anisotropicSparseGrid_def, anisotropicOneIdxSet_ones_eq_smolyakOneIdxSet d hℓ]

/-- Intermediate level-domination characterization for nested univariate site families up to
`PaperLib.SparseGrid.anisotropicMaxLevel`: $x \in \mathcal{H}_{\omega, \ell}(X)$ if and only if
there exists $\lambda \in \mathcal{I}_{\omega, \ell}$ dominating the minimal level vector
$u(x) = (u_j(x_j))_{j=1}^d$ coordinatewise. -/
theorem mem_anisotropicSparseGrid_iff_exists_le {d : ℕ} [NeZero d] {α : Fin d → Type*}
    [∀ j, DecidableEq (α j)] {X : (j : Fin d) → ℕ → Finset (α j)}
    {ω : Fin d → ℝ} {ℓ : ℝ} {u : (j : Fin d) → α j → ℕ} {x : (j : Fin d) → α j}
    (hmono : ∀ j a b, 1 ≤ a → a ≤ b → b ≤ anisotropicMaxLevel ω ℓ j → X j a ⊆ X j b)
    (hu_one : ∀ j, 1 ≤ u j (x j)) (hu_mem : ∀ j, x j ∈ X j (u j (x j)))
    (hu_min : ∀ j k, 1 ≤ k → k ≤ anisotropicMaxLevel ω ℓ j → x j ∈ X j k → u j (x j) ≤ k) :
    x ∈ anisotropicSparseGrid X ω ℓ ↔
      ∃ lam ∈ anisotropicOneIdxSet ω ℓ, ∀ j, u j (x j) ≤ lam j := by
  rw [mem_anisotropicSparseGrid_iff]
  refine ⟨fun ⟨lam, hlam, hxj⟩ ↦ ⟨lam, hlam, fun j ↦ ?_⟩,
    fun ⟨lam, hlam, hule⟩ ↦ ⟨lam, hlam, fun j ↦ ?_⟩⟩
  · exact hu_min j (lam j) (one_le_of_mem_anisotropicOneIdxSet hlam j)
      (le_anisotropicMaxLevel_of_mem hlam j) (hxj j)
  · exact hmono j (u j (x j)) (lam j) (hu_one j) (hule j)
      (le_anisotropicMaxLevel_of_mem hlam j) (hu_mem j)

/-- **Nested-site minimal-level membership characterization**: for univariate site families nested
up to `PaperLib.SparseGrid.anisotropicMaxLevel` and minimal-level map
$u_j : \alpha_j \to \mathbb{N}$, a point $x$ lies in $\mathcal{H}_{\omega, \ell}(X)$ if and only
if its minimal level vector $(u_j(x_j))_{j=1}^d$ belongs to $\mathcal{I}_{\omega, \ell}$. -/
theorem mem_anisotropicSparseGrid_iff_of_minimalLevel {d : ℕ} [NeZero d] {α : Fin d → Type*}
    [∀ j, DecidableEq (α j)] {X : (j : Fin d) → ℕ → Finset (α j)}
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {u : (j : Fin d) → α j → ℕ} {x : (j : Fin d) → α j}
    (hmono : ∀ j a b, 1 ≤ a → a ≤ b → b ≤ anisotropicMaxLevel ω ℓ j → X j a ⊆ X j b)
    (hu_one : ∀ j, 1 ≤ u j (x j)) (hu_mem : ∀ j, x j ∈ X j (u j (x j)))
    (hu_min : ∀ j k, 1 ≤ k → k ≤ anisotropicMaxLevel ω ℓ j → x j ∈ X j k → u j (x j) ≤ k) :
    x ∈ anisotropicSparseGrid X ω ℓ ↔ (fun j ↦ u j (x j)) ∈ anisotropicOneIdxSet ω ℓ := by
  rw [mem_anisotropicSparseGrid_iff_exists_le hmono hu_one hu_mem hu_min]
  refine ⟨fun ⟨lam, hlam, hule⟩ ↦ ?_, fun hu_in ↦ ⟨fun j ↦ u j (x j), hu_in, fun _ ↦ le_rfl⟩⟩
  obtain ⟨_, hsum⟩ := (mem_anisotropicOneIdxSet_iff hω hℓ).mp hlam
  rw [mem_anisotropicOneIdxSet_iff hω hℓ]
  refine ⟨hu_one, (Finset.sum_le_sum fun j _ ↦ ?_).trans hsum⟩
  have hcast : ((u j (x j) : ℝ) - 1) ≤ ((lam j : ℝ) - 1) := by
    have : (u j (x j) : ℝ) ≤ (lam j : ℝ) := by exact_mod_cast hule j
    linarith
  exact mul_le_mul_of_nonneg_right hcast (hω j).le

/-- **Anisotropic nested-to-disjoint union decomposition**: for nested univariate site families
$X_j(1) \subseteq X_j(2) \subseteq \dots$, the anisotropic sparse grid equals the pairwise
disjoint union of hierarchical Cartesian increment boxes
$\prod_{j=1}^d \mathcal{A}_{X_j, \lambda_j}$. -/
theorem biUnion_anisotropicOneIdxSet_piFinset_eq_hierarchicalDelta {d : ℕ} [NeZero d]
    {α : Fin d → Type*} [∀ j, DecidableEq (α j)] {X : (j : Fin d) → ℕ → Finset (α j)}
    (hX : ∀ j k, 1 ≤ k → X j k ⊆ X j (k + 1)) {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    anisotropicSparseGrid X ω ℓ =
      (anisotropicOneIdxSet ω ℓ).biUnion
        fun lam ↦ Fintype.piFinset fun j ↦ hierarchicalDelta (X j) (lam j) := by
  ext x
  rw [mem_anisotropicSparseGrid_iff, Finset.mem_biUnion]
  simp only [Fintype.mem_piFinset]
  constructor
  · rintro ⟨lam, hlam, hx⟩
    obtain ⟨hlam1, hlamsum⟩ := (mem_anisotropicOneIdxSet_iff hω hℓ).mp hlam
    have hex : ∀ j : Fin d, ∃ r, (1 ≤ r ∧ r ≤ lam j) ∧ x j ∈ hierarchicalDelta (X j) r :=
      fun j ↦ by
        have hmem : x j ∈ (Finset.Icc 1 (lam j)).biUnion (hierarchicalDelta (X j)) := by
          rw [biUnion_Icc_hierarchicalDelta (hX j) (hlam1 j)]
          exact hx j
        obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hmem
        exact ⟨r, Finset.mem_Icc.mp hr, hxr⟩
    choose r hr hxr using hex
    refine ⟨r, (mem_anisotropicOneIdxSet_iff hω hℓ).mpr ⟨fun j ↦ (hr j).1, ?_⟩, hxr⟩
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hlamsum
    have hcast : ((r j : ℝ) - 1) ≤ ((lam j : ℝ) - 1) := by
      have : (r j : ℝ) ≤ (lam j : ℝ) := by exact_mod_cast (hr j).2
      linarith
    exact mul_le_mul_of_nonneg_right hcast (hω j).le
  · rintro ⟨lam, hlam, hx⟩
    refine ⟨lam, hlam, fun j ↦ ?_⟩
    have h1 := one_le_of_mem_anisotropicOneIdxSet hlam j
    have hxj := hx j
    match hlj : lam j, h1 with
    | 1, _ => simpa [hlj] using hxj
    | k + 2, _ =>
      rw [hlj, hierarchicalDelta_add_two] at hxj
      exact Finset.sdiff_subset hxj

/-- **Exact disjoint cardinality of an anisotropic sparse grid** for nested univariate site
families. -/
theorem card_anisotropicSparseGrid_eq_sum_hierarchicalDelta {d : ℕ} [NeZero d]
    {α : Fin d → Type*} [∀ j, DecidableEq (α j)] {X : (j : Fin d) → ℕ → Finset (α j)}
    (hX : ∀ j k, 1 ≤ k → X j k ⊆ X j (k + 1)) {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (anisotropicSparseGrid X ω ℓ).card =
      ∑ lam ∈ anisotropicOneIdxSet ω ℓ,
        ∏ j : Fin d, (hierarchicalDelta (X j) (lam j)).card := by
  rw [biUnion_anisotropicOneIdxSet_piFinset_eq_hierarchicalDelta hX hω hℓ,
    Finset.card_biUnion fun _ _ _ _ hne ↦ ?_]
  · exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_piFinset _
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, _ ≠ _ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact Finset.disjoint_left.mp (disjoint_hierarchicalDelta (hX j) hj)
      ((Fintype.mem_piFinset.mp hx₁) j) ((Fintype.mem_piFinset.mp hx₂) j)

end PaperLib.SparseGrid
