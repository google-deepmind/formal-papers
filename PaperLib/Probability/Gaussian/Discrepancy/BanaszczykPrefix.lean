module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.Probability.Gaussian.Discrepancy.BanaszczykStep
public import PaperLib.Probability.GaussianDiscrepancy.GaussianScaling

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Banaszczyk's Vector Balancing, Hypercube $\ell_\infty$ Discrepancy, and Prefix Balancing

This module proves Banaszczyk's (1998) sharp convex-body vector balancing theorem
(`5 K` under Gaussian measure $\ge 1/2$), its specialization to the symmetric
hypercube $[-t, t]^d$ with $t = \sqrt{2 \ln(4d)}$ yielding the universal $\ell_\infty$
matrix discrepancy bound $\mathrm{disc}_\infty(A) \le 5\sqrt{2 \ln(4d)}$, and
Banaszczyk's (2012) prefix vector balancing theorem unconditionally under standard
Lean axioms, building on `PaperLib.ProbabilityTheory.stdGaussian_real_banaszczykOp_ge_of_one_half`.

## Main definitions

- `PaperLib.ProbabilityTheory.matrixDiscrepancy`: the $\ell_\infty$ discrepancy
  $\mathrm{disc}_\infty(A) = \min_{\varepsilon \in \{-1, 1\}^n} \|A\varepsilon\|_\infty$
  of a real $d \times n$ matrix $A$.
- `PaperLib.ProbabilityTheory.banaszczykHypercube`: the origin-symmetric hypercube
  $[-t, t]^d \subseteq \mathbb{R}^d$.

## Main results

- `PaperLib.ProbabilityTheory.exists_signVector_sum_mem_of_norm_le_one_fifth`: unscaled
  sharp balancing (`1 / 2 ≤ (stdGaussian E).real K`, `‖u j‖ ≤ 1 / 5`).
- `PaperLib.ProbabilityTheory.exists_signVector_sum_mem_banaszczyk_five`: Banaszczyk's
  (1998) sharp convex-body vector balancing theorem (`1 / 2 ≤ (stdGaussian E).real K`,
  `‖v j‖ ≤ 1`, signed sum in `(5 : ℝ) • K`), together with its Euclidean specialization
  `PaperLib.ProbabilityTheory.exists_signVector_sum_mem_banaszczyk_euclidean`.
- `PaperLib.ProbabilityTheory.exists_signVector_sum_mem_of_norm_le`,
  `PaperLib.ProbabilityTheory.exists_signVector_sum_mem_banaszczyk`: $3/4$ / $20000$
  corollaries.
- `PaperLib.ProbabilityTheory.three_fourths_le_stdGaussian_real_banaszczykHypercube`,
  `PaperLib.ProbabilityTheory.matrixDiscrepancy_le_five_mul_sqrt_two_log_four_mul`:
  Gaussian measure $\ge 3/4 \ge 1/2$ for $[-\sqrt{2\ln(4d)}, \sqrt{2\ln(4d)}]^d$ and
  universal $\ell_\infty$ discrepancy bound $\mathrm{disc}_\infty(A) \le 5\sqrt{2\ln(4d)}$.
- `PaperLib.ProbabilityTheory.exists_signVector_prefix_sum_mem_of_norm_le`,
  `PaperLib.ProbabilityTheory.exists_signVector_prefix_sum_mem_banaszczyk`: Banaszczyk's
  (2012) prefix vector balancing theorem.

## References

- W. Banaszczyk, *Balancing vectors and Gaussian measures of $n$-dimensional
  convex bodies*, Random Structures & Algorithms 12 (1998), 351–360.
- W. Banaszczyk, *On series of signed vectors and their rearrangements*,
  Random Structures & Algorithms 40 (2012), 301–316.
* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

open MeasureTheory Set ProbabilityTheory
open scoped Pointwise RealInnerProductSpace Matrix Discrepancy

public section

namespace PaperLib.ProbabilityTheory

/-! ### Private helper lemmas -/

private lemma zero_mem_of_measureReal_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {μ : Measure E} {K : Set E}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_pos : 0 < μ.real K) :
    (0 : E) ∈ K := by
  have hne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hK_pos
    exact lt_irrefl 0 hK_pos
  rcases hne with ⟨x, hx⟩
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [← hcomb]
  exact hK_conv hx (hK_sym x hx) (by norm_num) (by norm_num) (by norm_num)

private lemma one_sub_measureReal_inter_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {S T : Set E}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    1 - μ.real (S ∩ T) ≤ (1 - μ.real S) + (1 - μ.real T) := by
  have hST : 1 - μ.real (S ∩ T) = μ.real (S ∩ T)ᶜ := by
    rw [measureReal_compl (hS.inter hT), probReal_univ]
  have hSc : 1 - μ.real S = μ.real Sᶜ := by
    rw [measureReal_compl hS, probReal_univ]
  have hTc : 1 - μ.real T = μ.real Tᶜ := by
    rw [measureReal_compl hT, probReal_univ]
  rw [hST, hSc, hTc, Set.compl_inter]
  exact measureReal_union_le Sᶜ Tᶜ

private lemma isSignVector_finCons {n : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    {ε' : Fin n → ℝ} (hε' : Discrepancy.IsSignVector ε') :
    Discrepancy.IsSignVector (Fin.cons s ε') := by
  intro j
  refine Fin.cases ?_ ?_ j
  · simpa using hs
  · intro i
    simpa using hε' i

private lemma prefix_sum_finCons {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (s₀ : ℝ) (ε' : Fin n → ℝ) (u : Fin (n + 1) → E) (k : ℕ) :
    (∑ j : Fin (n + 1) with j.val < k + 1, (Fin.cons s₀ ε' : Fin (n + 1) → ℝ) j • u j) =
      s₀ • u 0 + ∑ j : Fin n with j.val < k, ε' j • u j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero,
    Fin.val_succ, Nat.succ_lt_succ_iff, Fin.cons_succ]

/-! ### Banaszczyk's sharp vector balancing theorem (1998) -/

/-- Unscaled sharp form of Banaszczyk's vector balancing theorem: if `K ⊆ E` is a
closed, convex, origin-symmetric set in a finite-dimensional real inner product
space with `(stdGaussian E).real K ≥ 1 / 2`, then any finite family of vectors
`u : Fin n → E` with `‖u j‖ ≤ 1 / 5` admits a sign vector `ε : Fin n → ℝ`
whose signed sum `∑ j, ε j • u j` lies in `K`. -/
theorem exists_signVector_sum_mem_of_norm_le_one_fifth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_meas : (1 / 2 : ℝ) ≤ (stdGaussian E).real K)
    {u : Fin n → E} (hu : ∀ j, ‖u j‖ ≤ 1 / 5) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • u j) ∈ K := by
  induction n generalizing K with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_mem_of_measureReal_pos hK_conv hK_sym (by linarith)
  | succ n ih =>
    let K' : Set E := banaszczykOp K (u 0)
    have hK'_closed : IsClosed K' := isClosed_banaszczykOp hK_closed (u 0)
    have hK'_conv : Convex ℝ K' := convex_banaszczykOp hK_conv (u 0)
    have hK'_sym : ∀ x ∈ K', -x ∈ K' := fun x hx ↦ neg_mem_banaszczykOp hK_sym (u 0) hx
    have hK'_meas : (1 / 2 : ℝ) ≤ (stdGaussian E).real K' :=
      le_trans hK_meas (stdGaussian_real_banaszczykOp_ge_of_one_half hK_closed hK_conv hK_meas
        (hu 0))
    obtain ⟨ε', hε', hs⟩ := ih hK'_closed hK'_conv hK'_sym hK'_meas (fun j ↦ hu j.succ)
    rcases banaszczykOp_subset_union hK_conv (u 0) hs with hpos | hneg
    · refine ⟨Fin.cons 1 ε', isSignVector_finCons (Or.inl rfl) hε', ?_⟩
      rw [Fin.sum_univ_succ]
      simpa [add_comm] using hpos
    · refine ⟨Fin.cons (-1) ε', isSignVector_finCons (Or.inr rfl) hε', ?_⟩
      rw [Fin.sum_univ_succ]
      simpa [sub_eq_add_neg, add_comm] using hneg

/-- **Banaszczyk's Sharp Convex-Body Vector Balancing Theorem**: on any
finite-dimensional real inner product space `E`, if `K ⊆ E` is closed, convex,
origin-symmetric, and satisfies `(stdGaussian E).real K ≥ 1 / 2`, then for any
vectors `v : Fin n → E` with `‖v j‖ ≤ 1`, there exists a sign vector
`ε : Fin n → ℝ` such that `∑ j, ε j • v j ∈ (5 : ℝ) • K`. -/
theorem exists_signVector_sum_mem_banaszczyk_five {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_meas : (1 / 2 : ℝ) ≤ (stdGaussian E).real K)
    {v : Fin n → E} (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • v j) ∈ (5 : ℝ) • K := by
  let u : Fin n → E := fun j ↦ (1 / 5 : ℝ) • v j
  have hu : ∀ j, ‖u j‖ ≤ 1 / 5 := fun j ↦ by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [hv j]
  obtain ⟨ε, hε, hmem⟩ := exists_signVector_sum_mem_of_norm_le_one_fifth
    hK_closed hK_conv hK_sym hK_meas hu
  refine ⟨ε, hε, ?_⟩
  have hsum : (∑ j : Fin n, ε j • v j) = (5 : ℝ) • (∑ j : Fin n, ε j • u j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hsum]
  exact Set.smul_mem_smul_set hmem

/-- **Banaszczyk's Convex-Body Vector Balancing Theorem in $\mathbb{R}^d$**:
for $d, n \ge 1$, any closed, convex, origin-symmetric $K \subseteq \mathbb{R}^d$
with `(stdGaussian (EuclideanSpace ℝ (Fin d))).real K ≥ 1 / 2`, and any
$v_1, \dots, v_n \in \mathbb{R}^d$ with `‖v j‖ ≤ 1`, there exists a sign vector
`ε : Fin n → ℝ` such that `∑ j, ε j • v j ∈ (5 : ℝ) • K`. -/
theorem exists_signVector_sum_mem_banaszczyk_euclidean {d n : ℕ}
    (_hd : 1 ≤ d) (_hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_meas : (1 / 2 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real K)
    {v : Fin n → EuclideanSpace ℝ (Fin d)} (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • v j) ∈ (5 : ℝ) • K :=
  exists_signVector_sum_mem_banaszczyk_five hK_closed hK_conv hK_sym hK_meas hv

/-- Unscaled form of Banaszczyk's vector balancing theorem: if `K ⊆ E` is a
closed, convex, origin-symmetric set in a finite-dimensional real inner product
space with `(stdGaussian E).real K ≥ 3 / 4`, then any finite family of vectors
`u : Fin n → E` with `‖u j‖ ≤ 1 / 20000` admits a sign vector `ε : Fin n → ℝ`
whose signed sum `∑ j, ε j • u j` lies in `K`. -/
theorem exists_signVector_sum_mem_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real K)
    {u : Fin n → E} (hu : ∀ j, ‖u j‖ ≤ 1 / 20000) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • u j) ∈ K :=
  exists_signVector_sum_mem_of_norm_le_one_fifth hK_closed hK_conv hK_sym
    (by linarith) fun j ↦ by linarith [hu j]

/-- **Banaszczyk's Vector Balancing Theorem ($3/4$ threshold)**: on any
finite-dimensional real inner product space `E`, if `K ⊆ E` is closed, convex,
origin-symmetric, and satisfies `(stdGaussian E).real K ≥ 3 / 4`, then for any
vectors `v : Fin n → E` with `‖v j‖ ≤ 1`, there exists a sign vector
`ε : Fin n → ℝ` such that `∑ j, ε j • v j ∈ (20000 : ℝ) • K`. -/
theorem exists_signVector_sum_mem_banaszczyk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real K)
    {v : Fin n → E} (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • v j) ∈ (20000 : ℝ) • K := by
  obtain ⟨ε, hε, y, hy, hsum⟩ := exists_signVector_sum_mem_banaszczyk_five
    hK_closed hK_conv hK_sym (by linarith) hv
  have h0 : (0 : E) ∈ K := zero_mem_of_measureReal_pos hK_conv hK_sym (by linarith)
  have hy_scaled : (1 / 4000 : ℝ) • y ∈ K := by
    have hcomb : (1 / 4000 : ℝ) • y + (1 - 1 / 4000 : ℝ) • (0 : E) = (1 / 4000 : ℝ) • y := by
      simp
    rw [← hcomb]
    exact hK_conv hy h0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ε, hε, (1 / 4000 : ℝ) • y, hy_scaled, ?_⟩
  rw [← hsum]
  dsimp only
  rw [smul_smul]
  norm_num

/-! ### Matrix $\ell_\infty$ discrepancy and the Banaszczyk hypercube -/

/-- The $\ell_\infty$ discrepancy of a real $d \times n$ matrix `A`:
`disc_∞(A) = min_{ε ∈ {-1, 1}^n} ‖A *ᵥ ε‖`. -/
noncomputable def matrixDiscrepancy {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  sInf (Set.range fun ε : Discrepancy.SignVec (Fin n) ↦ ‖A *ᵥ (ε : Fin n → ℝ)‖)

/-- Definitional unfolding of `matrixDiscrepancy`. -/
theorem matrixDiscrepancy_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    matrixDiscrepancy A =
      sInf (Set.range fun ε : Discrepancy.SignVec (Fin n) ↦ ‖A *ᵥ (ε : Fin n → ℝ)‖) := by rfl

/-- The $\ell_\infty$ discrepancy of any matrix is nonnegative. -/
theorem matrixDiscrepancy_nonneg {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ matrixDiscrepancy A := by
  have : Nonempty (Discrepancy.SignVec (Fin n)) :=
    ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n)⟩⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨ε, rfl⟩
  exact norm_nonneg _

/-- Any sign vector witness `‖A *ᵥ ε‖ ≤ C` bounds `matrixDiscrepancy A ≤ C`. -/
theorem matrixDiscrepancy_le_of_signVector {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    {ε : Fin n → ℝ} (hε : Discrepancy.IsSignVector ε) {C : ℝ} (hnorm : ‖A *ᵥ ε‖ ≤ C) :
    matrixDiscrepancy A ≤ C := by
  have hmem : ‖A *ᵥ ε‖ ∈
      Set.range fun δ : Discrepancy.SignVec (Fin n) ↦ ‖A *ᵥ (δ : Fin n → ℝ)‖ :=
    ⟨⟨ε, hε⟩, rfl⟩
  exact le_trans (csInf_le (Set.finite_range _).bddBelow hmem) hnorm

/-- The minimum in `matrixDiscrepancy A` is attained by some sign vector. -/
theorem exists_signVector_norm_mulVec_eq_matrixDiscrepancy {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧ ‖A *ᵥ ε‖ = matrixDiscrepancy A := by
  have : Nonempty (Discrepancy.SignVec (Fin n)) :=
    ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n)⟩⟩
  obtain ⟨⟨ε, hε⟩, hmin⟩ := (Set.range_nonempty
    (fun δ : Discrepancy.SignVec (Fin n) ↦ ‖A *ᵥ (δ : Fin n → ℝ)‖)).csInf_mem
    (Set.toFinite _)
  exact ⟨ε, hε, hmin⟩

/-- Equivalence between `matrixDiscrepancy A ≤ C` (for `0 ≤ C`) and
`Discrepancy.HasDiscrepancyAtMost (fun j i ↦ A i j) C`. -/
theorem matrixDiscrepancy_le_iff_hasDiscrepancyAtMost {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    matrixDiscrepancy A ≤ C ↔ Discrepancy.HasDiscrepancyAtMost (fun j i ↦ A i j) C := by
  constructor
  · intro hle
    obtain ⟨ε, hε, heq⟩ := exists_signVector_norm_mulVec_eq_matrixDiscrepancy A
    refine ⟨ε, hε, fun i ↦ ?_⟩
    have hnorm : ‖A *ᵥ ε‖ ≤ C := heq.symm ▸ hle
    have hi := (norm_le_pi_norm (A *ᵥ ε) i).trans hnorm
    simpa [Matrix.mulVec, dotProduct, mul_comm, Real.norm_eq_abs] using hi
  · rintro ⟨ε, hε, hbound⟩
    refine matrixDiscrepancy_le_of_signVector A hε ((pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_)
    simpa [Matrix.mulVec, dotProduct, mul_comm, Real.norm_eq_abs] using hbound i

/-- Origin-symmetric hypercube `[-t, t]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def banaszczykHypercube (d : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| ≤ t}

/-- Definitional unfolding of `banaszczykHypercube`. -/
theorem banaszczykHypercube_def (d : ℕ) (t : ℝ) :
    banaszczykHypercube d t = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ t} := by rfl

/-- Coordinate membership characterization of `banaszczykHypercube`. -/
theorem mem_banaszczykHypercube_iff {d : ℕ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ banaszczykHypercube d t ↔ ∀ i : Fin d, |x i| ≤ t := by rfl

/-- `banaszczykHypercube d t` as the finite intersection of unit-coordinate
symmetric Gaussian strips `gaussianStrip (EuclideanSpace.single i 1) t`. -/
theorem banaszczykHypercube_eq_iInter_gaussianStrip (d : ℕ) (t : ℝ) :
    banaszczykHypercube d t = ⋂ i : Fin d, gaussianStrip (EuclideanSpace.single i (1 : ℝ)) t := by
  ext x
  simp [mem_banaszczykHypercube_iff, mem_gaussianStrip_iff, EuclideanSpace.inner_single_left]

/-- `banaszczykHypercube d t` is closed. -/
theorem isClosed_banaszczykHypercube (d : ℕ) (t : ℝ) : IsClosed (banaszczykHypercube d t) := by
  rw [banaszczykHypercube_eq_iInter_gaussianStrip]
  exact isClosed_iInter fun i ↦ isClosed_gaussianStrip _ _

/-- `banaszczykHypercube d t` is convex. -/
theorem convex_banaszczykHypercube (d : ℕ) (t : ℝ) : Convex ℝ (banaszczykHypercube d t) := by
  rw [banaszczykHypercube_eq_iInter_gaussianStrip]
  exact convex_iInter fun i ↦ convex_gaussianStrip _ _

/-- `banaszczykHypercube d t` is origin-symmetric. -/
theorem neg_mem_banaszczykHypercube {d : ℕ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ banaszczykHypercube d t) : -x ∈ banaszczykHypercube d t := fun i ↦ by
  simpa using hx i

/-- Sub-Gaussian union bound for the symmetric hypercube: for any `t ≥ 0`,
`1 - d * exp(-t^2 / 2) ≤ (stdGaussian _).real (banaszczykHypercube d t)`
on `EuclideanSpace ℝ (Fin d)`. -/
theorem one_sub_card_mul_exp_le_stdGaussian_real_banaszczykHypercube (d : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    1 - (d : ℝ) * Real.exp (-t ^ 2 / 2) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (banaszczykHypercube d t) := by
  rw [banaszczykHypercube_eq_iInter_gaussianStrip]
  set E := EuclideanSpace ℝ (Fin d)
  let S : Fin d → Set E := fun i ↦ gaussianStrip (EuclideanSpace.single i (1 : ℝ)) t
  have hS_meas : ∀ i : Fin d, MeasurableSet (S i) := fun i ↦ measurableSet_gaussianStrip _ _
  have hI_meas : MeasurableSet (⋂ i : Fin d, S i) := MeasurableSet.iInter hS_meas
  have hcompl_eq : (⋂ i : Fin d, S i)ᶜ = ⋃ i : Fin d, (S i)ᶜ := Set.compl_iInter S
  have hunion : (stdGaussian E).real (⋃ i : Fin d, (S i)ᶜ) ≤
      ∑ i : Fin d, (stdGaussian E).real (S i)ᶜ := by
    refine measureReal_iUnion_fintype_le (fun i ↦ (S i)ᶜ)
  have hterm : ∀ i : Fin d, (stdGaussian E).real (S i)ᶜ ≤ Real.exp (-t ^ 2 / 2) := fun i ↦ by
    have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
    have hstrip : (stdGaussian E).real (S i) = gaussianSymStripMass t :=
      stdGaussian_real_gaussianStrip_of_norm_eq_one hnorm t
    rw [measureReal_compl (hS_meas i), probReal_univ, hstrip]
    linarith [gaussianSymStripMass_ge_one_sub_exp ht]
  have hsum_le : ∑ i : Fin d, (stdGaussian E).real (S i)ᶜ ≤ (d : ℝ) * Real.exp (-t ^ 2 / 2) := by
    calc ∑ i : Fin d, (stdGaussian E).real (S i)ᶜ
        ≤ ∑ _ : Fin d, Real.exp (-t ^ 2 / 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) * Real.exp (-t ^ 2 / 2) := by simp
  rw [← hcompl_eq, measureReal_compl hI_meas, probReal_univ] at hunion
  linarith

/-- For `d ≥ 1` and `t = √(2 * Real.log (4 * d))`, the symmetric hypercube
`banaszczykHypercube d t` has standard Gaussian measure at least `3 / 4` (and hence `≥ 1 / 2`). -/
theorem three_fourths_le_stdGaussian_real_banaszczykHypercube {d : ℕ} (hd : 1 ≤ d) :
    (3 / 4 : ℝ) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        (banaszczykHypercube d √(2 * Real.log (4 * (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have h4d_gt : (1 : ℝ) < 4 * (d : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (4 * (d : ℝ)) := Real.log_pos h4d_gt
  have ht_nonneg : 0 ≤ √(2 * Real.log (4 * (d : ℝ))) := Real.sqrt_nonneg _
  have hge := one_sub_card_mul_exp_le_stdGaussian_real_banaszczykHypercube d ht_nonneg
  have hsq : (√(2 * Real.log (4 * (d : ℝ)))) ^ 2 = 2 * Real.log (4 * (d : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(√(2 * Real.log (4 * (d : ℝ)))) ^ 2 / 2) = (4 * (d : ℝ))⁻¹ := by
    rw [hsq, show -(2 * Real.log (4 * (d : ℝ))) / 2 = -Real.log (4 * (d : ℝ)) by ring,
      Real.exp_neg, Real.exp_log (by linarith)]
  have hprod : (d : ℝ) * (4 * (d : ℝ))⁻¹ = 1 / 4 := by
    field_simp [hd_pos.ne']
  rw [hexp, hprod] at hge
  linarith

/-- **Banaszczyk's Hypercube Balancing Corollary**: for `d ≥ 1` and any matrix
`A : Matrix (Fin d) (Fin n) ℝ` whose columns have Euclidean norm at most `1`,
there exists a sign vector `ε : Fin n → ℝ` with
`∑ j, ε j • WithLp.toLp 2 (fun i ↦ A i j) ∈ (5 : ℝ) • K` for `K = [-t, t]^d`
and `t = √(2 * Real.log (4 * d))`. -/
theorem exists_signVector_sum_mem_five_mul_banaszczykHypercube {d n : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∀ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin d ↦ A i j)‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • WithLp.toLp 2 (fun i : Fin d ↦ A i j)) ∈
        (5 : ℝ) • banaszczykHypercube d √(2 * Real.log (4 * (d : ℝ))) :=
  exists_signVector_sum_mem_banaszczyk_five
    (isClosed_banaszczykHypercube d _) (convex_banaszczykHypercube d _)
    (fun _ hx ↦ neg_mem_banaszczykHypercube hx)
    (le_trans (by norm_num) (three_fourths_le_stdGaussian_real_banaszczykHypercube hd))
    hA

/-- **Banaszczyk's Universal $\ell_\infty$ Discrepancy Bound**: for `d ≥ 1` and every
matrix `A : Matrix (Fin d) (Fin n) ℝ` whose columns have Euclidean norm at most `1`,
`matrixDiscrepancy A ≤ 5 * √(2 * Real.log (4 * d))`. -/
theorem matrixDiscrepancy_le_five_mul_sqrt_two_log_four_mul {d n : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∀ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin d ↦ A i j)‖ ≤ 1) :
    matrixDiscrepancy A ≤ 5 * √(2 * Real.log (4 * (d : ℝ))) := by
  obtain ⟨ε, hε, x, hx, hx_eq⟩ := exists_signVector_sum_mem_five_mul_banaszczykHypercube hd A hA
  refine matrixDiscrepancy_le_of_signVector A hε ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro i
  have hcoord : (A *ᵥ ε) i = 5 * x i := by
    have heq := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hx_eq
    simpa [Matrix.mulVec, dotProduct, mul_comm] using heq.symm
  rw [hcoord, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
  exact mul_le_mul_of_nonneg_left (hx i) (by norm_num)

/-! ### Banaszczyk's prefix vector balancing theorem (2012) -/

private lemma exists_prefix_start_set {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) :
    ∀ (n : ℕ) (u : Fin n → E), (∀ j, ‖u j‖ ≤ 1 / 20000) →
      ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ≤ 1 / 4 →
      ∃ A₀ : Set E,
        IsClosed A₀ ∧ Convex ℝ A₀ ∧ (∀ x ∈ A₀, -x ∈ A₀) ∧ A₀ ⊆ K ∧
        1 - (stdGaussian E).real A₀ ≤ ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ∧
        ∀ x ∈ A₀, ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            x + (∑ j : Fin n with j.val < k, ε j • u j) ∈ K := by
  intro n
  induction n with
  | zero =>
    intro u _ _
    refine ⟨K, hK_closed, hK_conv, hK_sym, Subset.rfl, by simp, fun x _ ↦ ?_⟩
    exact ⟨Fin.elim0, fun j ↦ j.elim0, fun k hk1 hk0 ↦ absurd (le_trans hk1 hk0) (by decide)⟩
  | succ n ih =>
    intro u hu hbound
    have hK_le_one : (stdGaussian E).real K ≤ 1 := measureReal_le_one
    have hK_compl_nonneg : 0 ≤ 1 - (stdGaussian E).real K := sub_nonneg.mpr hK_le_one
    have hbound_n : ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ≤ 1 / 4 := by
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast] at hbound
      nlinarith
    obtain ⟨A₁, hA₁_closed, hA₁_conv, hA₁_sym, hA₁_sub, hA₁_meas_ub, hA₁_prop⟩ :=
      ih (fun j ↦ u j.succ) (fun j ↦ hu j.succ) hbound_n
    have hA₁_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real A₁ := by linarith
    let A₀ : Set E := banaszczykOp A₁ (u 0) ∩ K
    have hOp_closed : IsClosed (banaszczykOp A₁ (u 0)) := isClosed_banaszczykOp hA₁_closed (u 0)
    have hOp_ge : (stdGaussian E).real A₁ ≤ (stdGaussian E).real (banaszczykOp A₁ (u 0)) :=
      stdGaussian_real_banaszczykOp_ge hA₁_closed hA₁_conv hA₁_meas (hu 0)
    have hA₀_meas_ub :
        1 - (stdGaussian E).real A₀ ≤ (((n + 1 : ℕ) : ℝ) + 1) * (1 - (stdGaussian E).real K) := by
      have hinter := one_sub_measureReal_inter_le (stdGaussian E)
        hOp_closed.measurableSet hK_closed.measurableSet
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) * (1 - (stdGaussian E).real K) =
          ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) + (1 - (stdGaussian E).real K) := by
        push_cast; ring
      linarith
    refine ⟨A₀, hOp_closed.inter hK_closed, (convex_banaszczykOp hA₁_conv (u 0)).inter hK_conv,
      fun x hx ↦ ⟨neg_mem_banaszczykOp hA₁_sym (u 0) hx.1, hK_sym x hx.2⟩,
      inter_subset_right, hA₀_meas_ub, fun x hx ↦ ?_⟩
    have hstep : ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ x + s₀ • u 0 ∈ A₁ := by
      rcases banaszczykOp_subset_union hA₁_conv (u 0) hx.1 with hpos | hneg
      · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_eq_add_neg] using hneg⟩
    rcases hstep with ⟨s₀, hs₀, hy⟩
    obtain ⟨ε', hε', hε'_prop⟩ := hA₁_prop (x + s₀ • u 0) hy
    refine ⟨Fin.cons s₀ ε', isSignVector_finCons hs₀ hε', fun k hk1 hkn ↦ ?_⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
    rw [prefix_sum_finCons, ← add_assoc]
    rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
    · simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
      exact hA₁_sub hy
    · exact hε'_prop k' hk'_pos (Nat.succ_le_succ_iff.mp hkn)

/-- Unscaled form of Banaszczyk's prefix vector balancing theorem: if `K ⊆ E`
is closed, convex, and origin-symmetric with
`1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K`, then any vectors
`u : Fin n → E` with `‖u j‖ ≤ 1 / 20000` admit a sign vector `ε : Fin n → ℝ`
whose signed prefix sums all lie in `K`. -/
theorem exists_signVector_prefix_sum_mem_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_meas : 1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K)
    {u : Fin n → E} (hu : ∀ j, ‖u j‖ ≤ 1 / 20000) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : ℕ, k ≤ n → (∑ j : Fin n with j.val < k, ε j • u j) ∈ K := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbound : ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ≤ 1 / 4 := by
    have h1 : 1 - (stdGaussian E).real K ≤ 1 / (4 * ((n : ℝ) + 1)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn1.le
    have h3 : ((n : ℝ) + 1) * (1 / (4 * ((n : ℝ) + 1))) = 1 / 4 := by
      field_simp [hn1.ne']
    linarith
  obtain ⟨A₀, _, hA₀_conv, hA₀_sym, hA₀_sub, hA₀_ub, hA₀_prop⟩ :=
    exists_prefix_start_set hK_closed hK_conv hK_sym n u hu hbound
  have h0_mem : (0 : E) ∈ A₀ :=
    zero_mem_of_measureReal_pos hA₀_conv hA₀_sym (by linarith)
  obtain ⟨ε, hε, hε_prop⟩ := hA₀_prop 0 h0_mem
  refine ⟨ε, hε, fun k hkn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
    exact hA₀_sub h0_mem
  · simpa using hε_prop k hk_pos hkn

/-- **Banaszczyk's Prefix Vector Balancing Theorem**: on any finite-dimensional
real inner product space `E`, if `K ⊆ E` is closed, convex, origin-symmetric,
and satisfies `1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K`, then for
any vectors `v : Fin n → E` with `‖v j‖ ≤ 1`, there exists a sign vector
`ε : Fin n → ℝ` such that every signed prefix sum
`∑ j : Fin n with j.1 < k, ε j • v j` (`k ≤ n`) lies in `(20000 : ℝ) • K`. -/
theorem exists_signVector_prefix_sum_mem_banaszczyk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_meas : 1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K)
    {v : Fin n → E} (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : ℕ, k ≤ n →
        (∑ j : Fin n with j.val < k, ε j • v j) ∈ (20000 : ℝ) • K := by
  let u : Fin n → E := fun j ↦ (1 / 20000 : ℝ) • v j
  have hu : ∀ j, ‖u j‖ ≤ 1 / 20000 := fun j ↦ by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [hv j]
  obtain ⟨ε, hε, hmem⟩ := exists_signVector_prefix_sum_mem_of_norm_le
    hK_closed hK_conv hK_sym hK_meas hu
  refine ⟨ε, hε, fun k hkn ↦ ?_⟩
  have hsum :
      (∑ j : Fin n with j.val < k, ε j • v j) =
        (20000 : ℝ) • (∑ j : Fin n with j.val < k, ε j • u j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hsum]
  exact Set.smul_mem_smul_set (hmem k hkn)

/-! ### Non-degenerate witness -/

/-- Non-degenerate witness on `ℝ` confirming joint satisfiability of all
hypotheses of `exists_signVector_prefix_sum_mem_banaszczyk` for `n = 2`,
`K = Icc (-3) 3`, and the nonzero unit-norm family `v = fun _ ↦ 1`. -/
private theorem banaszczyk_prefix_witness_real :
    IsClosed (Icc (-3 : ℝ) 3) ∧
    Convex ℝ (Icc (-3 : ℝ) 3) ∧
    (∀ x ∈ Icc (-3 : ℝ) 3, -x ∈ Icc (-3 : ℝ) 3) ∧
    1 - 1 / (4 * ((2 : ℕ) + 1 : ℝ)) ≤ (stdGaussian ℝ).real (Icc (-3 : ℝ) 3) ∧
    (∀ j : Fin 2, ‖(fun _ : Fin 2 ↦ (1 : ℝ)) j‖ ≤ 1) ∧
    (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 ∧
    (∃ ε : Fin 2 → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : ℕ, k ≤ 2 →
        (∑ j : Fin 2 with j.val < k, ε j • (fun _ : Fin 2 ↦ (1 : ℝ)) j) ∈
          (20000 : ℝ) • Icc (-3 : ℝ) 3) := by
  have hclosed : IsClosed (Icc (-3 : ℝ) 3) := isClosed_Icc
  have hconv : Convex ℝ (Icc (-3 : ℝ) 3) := convex_Icc (-3) 3
  have hsym : ∀ x ∈ Icc (-3 : ℝ) 3, -x ∈ Icc (-3 : ℝ) 3 := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmeas : 1 - 1 / (4 * ((2 : ℕ) + 1 : ℝ)) ≤ (stdGaussian ℝ).real (Icc (-3 : ℝ) 3) := by
    have hstrip : Icc (-3 : ℝ) 3 = gaussianStrip (1 : ℝ) 3 := by
      ext x
      simp [mem_gaussianStrip_iff, abs_le]
    rw [hstrip, stdGaussian_real_gaussianStrip_of_norm_eq_one (u := (1 : ℝ)) (by simp) 3]
    have hge := gaussianSymStripMass_ge_one_sub_exp (r := 3) (by norm_num)
    have hexp4 : (12 : ℝ) < Real.exp 4 := by
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      nlinarith
    have hexp92 : (12 : ℝ) < Real.exp (9 / 2) :=
      lt_of_lt_of_le hexp4 (Real.exp_le_exp.mpr (by norm_num))
    rw [show -(3 : ℝ) ^ 2 / 2 = -(9 / 2 : ℝ) by norm_num, Real.exp_neg] at hge
    have hinv : (Real.exp (9 / 2))⁻¹ < (12 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp92
    norm_num at hinv ⊢
    linarith
  have hv : ∀ j : Fin 2, ‖(fun _ : Fin 2 ↦ (1 : ℝ)) j‖ ≤ 1 := fun _ ↦ by norm_num
  have hne : (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  exact ⟨hclosed, hconv, hsym, hmeas, hv, hne,
    exists_signVector_prefix_sum_mem_banaszczyk hclosed hconv hsym hmeas hv⟩

/-- Non-degenerate witness confirming joint satisfiability of the hypotheses of
`matrixDiscrepancy_le_five_mul_sqrt_two_log_four_mul` on the `2 × 2` identity matrix. -/
private theorem banaszczyk_matrix_disc_witness :
    (1 : ℕ) ≤ 2 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 ∧
    (∀ j : Fin 2, ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)‖ ≤ 1) ∧
    matrixDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 5 * √(2 * Real.log (4 * (2 : ℝ))) := by
  have hcol : ∀ j : Fin 2,
      ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)‖ ≤ 1 := by
    intro j
    rw [PiLp.norm_eq_of_L2]
    fin_cases j <;> simp [Matrix.one_apply]
  exact ⟨by decide, one_ne_zero, hcol,
    matrixDiscrepancy_le_five_mul_sqrt_two_log_four_mul (by decide) 1 hcol⟩

end PaperLib.ProbabilityTheory
