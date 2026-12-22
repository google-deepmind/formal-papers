module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Entrywise Matrix Supremum Norm, Orthonormal Rank Decomposition, and Approximate Matrix Rank

This module develops the entrywise $\ell_\infty$ supremum norm and $\gamma$-approximate rank of
real finite matrices, establishes the orthonormal column-space rank decomposition and the Frobenius
Cauchy–Schwarz rank inequality, and connects curried matrix $\ell_\infty$ error to entrywise matrix
$\varepsilon$-approximation on product domains:
1. Entrywise $\ell_\infty$ matrix norm `Matrix.linfNorm`, order characterizations, algebraic
   symmetries, subadditivity, scalar homogeneity, and invariance under transposition and row/column
   equivalences.
2. Orthonormal column-space rank decomposition `Matrix.exists_orthonormal_rank_decomposition` and
   the Frobenius Cauchy–Schwarz rank bound `Matrix.frobenius_inner_sq_le_of_rank`.
3. $\gamma$-approximate matrix rank `Matrix.approxRank`, attainment of the minimum rank witness for
   $\gamma \ge 0$, threshold characterizations, monotonicity, invariance under transposition and
   row/column equivalences, and a strict separation witness on $2 \times 2$ real matrices.
4. Entrywise $\varepsilon$-approximation `CommunicationComplexity.IsEpsApproxMatrix` on product
   input spaces $X \times Y$, its equivalence with curried `Matrix.linfNorm` bounds on finite
   domains, and nontrivial positive and negative separation witnesses on
   $(\mathrm{Fin}\,2 \to \mathrm{Bool}) \times (\mathrm{Fin}\,2 \to \mathrm{Bool})$.

## Main declarations

- `Matrix.linfNorm`, `Matrix.linfNorm_le_iff`, `Matrix.linfNorm_transpose`,
  `Matrix.linfNorm_submatrix_equiv`: entrywise $\ell_\infty$ norm $\|A\|_\infty$ on finite real
  matrices, pointwise bound equivalence, and transposition and reindexing invariance.
- `Matrix.exists_orthonormal_rank_decomposition`, `Matrix.frobenius_inner_sq_le_of_rank`:
  orthonormal column-space decomposition of rank $r = \mathrm{rank}(A)$ with Frobenius norm
  identity, and the Frobenius Cauchy–Schwarz rank inequality.
- `Matrix.approxRank`, `Matrix.isLeast_approxRank`, `Matrix.exists_linfNorm_sub_le_and_rank_eq`,
  `Matrix.approxRank_le_iff`, `Matrix.le_approxRank_iff`, `Matrix.approxRank_zero`,
  `Matrix.approxRank_anti`, `Matrix.approxRank_transpose`, `Matrix.approxRank_submatrix_equiv`,
  `Matrix.exists_pos_approxRank_lt_rank`: $\gamma$-approximate matrix rank $\mathrm{rk}_\gamma(M)$,
  attainment of the minimum, order characterizations, invariance laws, and nontrivial witness.
- `CommunicationComplexity.IsEpsApproxMatrix`,
  `CommunicationComplexity.isEpsApproxMatrix_iff_linfNorm_sub_le`,
  `CommunicationComplexity.exists_isEpsApproxMatrix`,
  `CommunicationComplexity.exists_not_isEpsApproxMatrix`: entrywise matrix
  $\varepsilon$-approximation on $X \times Y$, curried `Matrix.linfNorm` characterization, and
  nontrivial witnesses.
-/

@[expose] public section

section MatrixLinfNormAndApproxRank

open scoped Matrix

namespace Matrix

section FiniteMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The entrywise $\ell_\infty$ supremum norm $\|A\|_\infty := \sup_{(i, j) \in \iota \times \kappa}
|A_{i, j}|$ of a finite real matrix $A \in \mathbb{R}^{\iota \times \kappa}$ (equal to $0$ when
$\iota \times \kappa$ is empty), defined as the fold of `max` with $0$ over `Finset.univ`. -/
noncomputable def linfNorm (A : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun p : ι × κ ↦ |A p.1 p.2|)

/-- Function-level definitional equality for `Matrix.linfNorm`. -/
lemma linfNorm_def :
    (linfNorm : Matrix ι κ ℝ → ℝ) =
      fun A ↦ Finset.univ.fold max 0 (fun p : ι × κ ↦ |A p.1 p.2|) :=
  rfl

/-- Explicit fold representation of `Matrix.linfNorm` at a matrix $A$. -/
lemma linfNorm_eq_fold (A : Matrix ι κ ℝ) :
    A.linfNorm = Finset.univ.fold max 0 (fun p : ι × κ ↦ |A p.1 p.2|) :=
  rfl

/-- Non-negativity of the entrywise $\ell_\infty$ matrix norm: $0 \le \|A\|_\infty$. -/
theorem linfNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ A.linfNorm := by
  rw [linfNorm_eq_fold, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every entry magnitude $|A_{i, j}|$ is bounded above by $\|A\|_\infty$. -/
theorem abs_apply_le_linfNorm (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A i j| ≤ A.linfNorm := by
  rw [linfNorm_eq_fold, Finset.le_fold_max]
  exact Or.inr ⟨(i, j), Finset.mem_univ (i, j), le_rfl⟩

/-- For $\gamma \ge 0$, $\|A\|_\infty \le \gamma$ holds if and only if $|A_{i, j}| \le \gamma$ for
all $i \in \iota$ and $j \in \kappa$. -/
theorem linfNorm_le_iff {γ : ℝ} (hγ : 0 ≤ γ) (A : Matrix ι κ ℝ) :
    A.linfNorm ≤ γ ↔ ∀ i j, |A i j| ≤ γ := by
  rw [linfNorm_eq_fold, Finset.fold_max_le]
  exact ⟨fun h i j ↦ h.2 (i, j) (Finset.mem_univ (i, j)), fun h ↦ ⟨hγ, fun ⟨i, j⟩ _ ↦ h i j⟩⟩

/-- Any upper bound $\gamma$ on $\|A\|_\infty$ is non-negative. -/
theorem nonneg_of_linfNorm_le {γ : ℝ} {A : Matrix ι κ ℝ} (h : A.linfNorm ≤ γ) : 0 ≤ γ :=
  (linfNorm_nonneg A).trans h

/-- The entrywise $\ell_\infty$ norm of the zero matrix is $0$. -/
@[simp, grind =]
theorem linfNorm_zero : (0 : Matrix ι κ ℝ).linfNorm = 0 := by
  apply le_antisymm
  · rw [linfNorm_le_iff le_rfl]
    intro i j
    simp
  · exact linfNorm_nonneg 0

/-- The entrywise $\ell_\infty$ norm of $A$ vanishes if and only if $A = 0$. -/
@[simp]
theorem linfNorm_eq_zero_iff (A : Matrix ι κ ℝ) : A.linfNorm = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, linfNorm_zero]⟩
  ext i j
  exact abs_eq_zero.mp (le_antisymm ((abs_apply_le_linfNorm A i j).trans h.le) (abs_nonneg _))

/-- Negating a matrix preserves its entrywise $\ell_\infty$ norm. -/
@[simp, grind =]
theorem linfNorm_neg (A : Matrix ι κ ℝ) : (-A).linfNorm = A.linfNorm := by
  apply le_antisymm
  · rw [linfNorm_le_iff (linfNorm_nonneg A)]
    intro i j
    simpa using abs_apply_le_linfNorm A i j
  · rw [linfNorm_le_iff (linfNorm_nonneg (-A))]
    intro i j
    simpa using abs_apply_le_linfNorm (-A) i j

/-- Symmetry of entrywise $\ell_\infty$ distance: $\|A - B\|_\infty = \|B - A\|_\infty$. -/
theorem linfNorm_sub_comm (A B : Matrix ι κ ℝ) : (A - B).linfNorm = (B - A).linfNorm := by
  rw [← neg_sub B A, linfNorm_neg]

/-- Positive homogeneity of `Matrix.linfNorm` under real scalar multiplication:
$\|c \cdot A\|_\infty = |c| \cdot \|A\|_\infty$. -/
theorem linfNorm_smul (c : ℝ) (A : Matrix ι κ ℝ) :
    (c • A).linfNorm = |c| * A.linfNorm := by
  apply le_antisymm
  · rw [linfNorm_le_iff (mul_nonneg (abs_nonneg c) (linfNorm_nonneg A))]
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm A i j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, linfNorm_le_iff (div_nonneg (linfNorm_nonneg (c • A)) hpos.le)]
      intro i j
      rw [le_div_iff₀' hpos, ← abs_mul, ← smul_eq_mul, ← Matrix.smul_apply]
      exact abs_apply_le_linfNorm (c • A) i j

/-- Triangle inequality for `Matrix.linfNorm`:
$\|A + B\|_\infty \le \|A\|_\infty + \|B\|_\infty$. -/
theorem linfNorm_add_le (A B : Matrix ι κ ℝ) :
    (A + B).linfNorm ≤ A.linfNorm + B.linfNorm := by
  rw [linfNorm_le_iff (add_nonneg (linfNorm_nonneg A) (linfNorm_nonneg B))]
  intro i j
  exact (abs_add_le (A i j) (B i j)).trans
    (add_le_add (abs_apply_le_linfNorm A i j) (abs_apply_le_linfNorm B i j))

/-- Transposing a matrix preserves its entrywise $\ell_\infty$ norm. -/
@[simp, grind =]
theorem linfNorm_transpose (A : Matrix ι κ ℝ) : Aᵀ.linfNorm = A.linfNorm := by
  apply le_antisymm
  · rw [linfNorm_le_iff (linfNorm_nonneg A)]
    intro j i
    exact abs_apply_le_linfNorm A i j
  · rw [linfNorm_le_iff (linfNorm_nonneg Aᵀ)]
    intro i j
    exact abs_apply_le_linfNorm Aᵀ j i

/-- Reindexing rows and columns along equivalences preserves `Matrix.linfNorm`. -/
@[simp, grind =]
theorem linfNorm_submatrix_equiv {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (A : Matrix ι κ ℝ) :
    (A.submatrix e₁ e₂).linfNorm = A.linfNorm := by
  apply le_antisymm
  · rw [linfNorm_le_iff (linfNorm_nonneg A)]
    intro i' j'
    exact abs_apply_le_linfNorm A (e₁ i') (e₂ j')
  · rw [linfNorm_le_iff (linfNorm_nonneg (A.submatrix e₁ e₂))]
    intro i j
    simpa using abs_apply_le_linfNorm (A.submatrix e₁ e₂) (e₁.symm i) (e₂.symm j)

/-- Orthonormal column-space rank decomposition: every finite real matrix
$A \in \mathbb{R}^{\iota \times \kappa}$ of rank $r = \mathrm{rank}(A)$ decomposes as
$A_{i, j} = \sum_{l \in \mathrm{Fin}\,r} u_l(i)\,v_l(j)$ where the vectors $u_l$ have unit
$\ell_2$ norm $\sum_{i \in \iota} u_l(i)^2 = 1$ and the coefficient vectors $v_l$ satisfy the
Frobenius Parseval identity $\sum_{l \in \mathrm{Fin}\,r} \sum_{j \in \kappa} v_l(j)^2 =
\sum_{i \in \iota} \sum_{j \in \kappa} A_{i, j}^2$. -/
theorem exists_orthonormal_rank_decomposition (A : Matrix ι κ ℝ) :
    ∃ (u : Fin A.rank → ι → ℝ) (v : Fin A.rank → κ → ℝ),
      (∀ i j, A i j = ∑ l : Fin A.rank, u l i * v l j) ∧
      (∀ l : Fin A.rank, ∑ i : ι, (u l i) ^ 2 = 1) ∧
      (∑ l : Fin A.rank, ∑ j : κ, (v l j) ^ 2 = ∑ i : ι, ∑ j : κ, (A i j) ^ 2) := by
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := (LinearMap.range A.mulVecLin).map e.toLinearMap
  have hfin : Module.finrank ℝ W = A.rank :=
    (LinearEquiv.finrank_map_eq e (LinearMap.range A.mulVecLin)).trans A.finrank_range_mulVecLin
  let b : OrthonormalBasis (Fin A.rank) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hfin)
  have hcol : ∀ j : κ, e (A.col j) ∈ W := fun j ↦ by
    classical
    exact ⟨A.col j, ⟨Pi.single j 1, A.mulVec_single_one j⟩, rfl⟩
  let w : κ → W := fun j ↦ ⟨e (A.col j), hcol j⟩
  refine ⟨fun l i ↦ e.symm (b l : EuclideanSpace ℝ ι) i, fun l j ↦ b.repr (w j) l, ?_, ?_, ?_⟩
  · intro i j
    have hsum :=
      congr_fun (congr_arg (fun z : W ↦ e.symm (z : EuclideanSpace ℝ ι)) (b.sum_repr (w j))) i
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, LinearEquiv.symm_apply_apply,
      col_apply] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  · intro l
    have hnorm := EuclideanSpace.real_norm_sq_eq (b l : EuclideanSpace ℝ ι)
    rw [Submodule.norm_coe, b.orthonormal.1 l, one_pow] at hnorm
    exact hnorm.symm
  · rw [Finset.sum_comm]
    have hcol_norm : ∀ j : κ, ∑ l : Fin A.rank, (b.repr (w j) l) ^ 2 = ∑ i : ι, (A i j) ^ 2 := by
      intro j
      rw [← EuclideanSpace.real_norm_sq_eq (b.repr (w j)), b.repr.norm_map, ← Submodule.norm_coe]
      exact EuclideanSpace.real_norm_sq_eq (e (A.col j))
    simp_rw [hcol_norm]
    exact Finset.sum_comm

/-- Frobenius Cauchy–Schwarz rank inequality: for finite real matrices
$A, \Phi \in \mathbb{R}^{\iota \times \kappa}$, if $\sum_{j \in \kappa} \bigl(\sum_{i \in \iota}
\Phi_{i, j}\,u(i)\bigr)^2 \le C$ for every unit vector $u : \iota \to \mathbb{R}$ satisfying
$\sum_{i \in \iota} u(i)^2 = 1$, then the squared Frobenius inner product satisfies
$\bigl(\sum_{i, j} A_{i, j}\,\Phi_{i, j}\bigr)^2 \le \bigl(\sum_{i, j} A_{i, j}^2\bigr) \cdot
\mathrm{rank}(A) \cdot C$. -/
theorem frobenius_inner_sq_le_of_rank (A Φ : Matrix ι κ ℝ) {C : ℝ}
    (hΦ : ∀ u : ι → ℝ, (∑ i : ι, (u i) ^ 2 = 1) →
      (∑ j : κ, (∑ i : ι, Φ i j * u i) ^ 2) ≤ C) :
    (∑ i : ι, ∑ j : κ, A i j * Φ i j) ^ 2 ≤
      (∑ i : ι, ∑ j : κ, (A i j) ^ 2) * ((A.rank : ℝ) * C) := by
  obtain ⟨u, v, hA, hu_norm, hv_sum⟩ := A.exists_orthonormal_rank_decomposition
  have hinner : (∑ i : ι, ∑ j : κ, A i j * Φ i j) =
      ∑ p : Fin A.rank × κ, v p.1 p.2 * (∑ i : ι, Φ i p.2 * u p.1 i) := by
    simp_rw [hA, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hinner, ← hv_sum]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin A.rank × κ ↦ v p.1 p.2)
    (fun p : Fin A.rank × κ ↦ ∑ i : ι, Φ i p.2 * u p.1 i)).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  calc
    (∑ l : Fin A.rank, ∑ j : κ, (∑ i : ι, Φ i j * u l i) ^ 2) ≤
        ∑ _ : Fin A.rank, C := Finset.sum_le_sum fun l _ ↦ hΦ (u l) (hu_norm l)
    _ = (A.rank : ℝ) * C := by simp

/-- The $\gamma$-approximate rank $\mathrm{rk}_\gamma(M)$ of a finite real matrix
$M \in \mathbb{R}^{\iota \times \kappa}$, defined as the minimum rank of a matrix
$A \in \mathbb{R}^{\iota \times \kappa}$ satisfying $\|A - M\|_\infty \le \gamma$ (with
$\inf \emptyset = 0$ in $\mathbb{N}$ when $\gamma < 0$). -/
noncomputable def approxRank (γ : ℝ) (M : Matrix ι κ ℝ) : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank = r}

/-- Function-level definitional equality for `Matrix.approxRank`. -/
lemma approxRank_def (γ : ℝ) :
    (approxRank γ : Matrix ι κ ℝ → ℕ) =
      fun M ↦ sInf {r : ℕ | ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank = r} :=
  rfl

/-- Explicit `sInf` characterization of `Matrix.approxRank` at $(M, \gamma)$. -/
lemma approxRank_eq_sInf (γ : ℝ) (M : Matrix ι κ ℝ) :
    M.approxRank γ = sInf {r : ℕ | ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank = r} :=
  rfl

/-- For $\gamma < 0$, no matrix satisfies $\|A - M\|_\infty \le \gamma$ and
$\mathrm{rk}_\gamma(M) = 0$ by the convention $\inf \emptyset = 0$ in $\mathbb{N}$. -/
theorem approxRank_eq_zero_of_lt_zero {γ : ℝ} (hγ : γ < 0) (M : Matrix ι κ ℝ) :
    M.approxRank γ = 0 := by
  have hempty : {r : ℕ | ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank = r} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA _
    exact (not_le_of_gt hγ (nonneg_of_linfNorm_le hA)).elim
  rw [approxRank_eq_sInf, hempty, Nat.sInf_empty]

/-- Any matrix $A$ satisfying $\|A - M\|_\infty \le \gamma$ upper-bounds $\mathrm{rk}_\gamma(M)$ by
$\mathrm{rank}(A)$. -/
theorem approxRank_le_of_linfNorm_sub_le {γ : ℝ} {A M : Matrix ι κ ℝ}
    (h : (A - M).linfNorm ≤ γ) : M.approxRank γ ≤ A.rank :=
  Nat.sInf_le ⟨A, h, rfl⟩

/-- For $\gamma \ge 0$, $\mathrm{rk}_\gamma(M)$ is the least element of the set of ranks of
matrices within entrywise $\ell_\infty$ distance $\gamma$ of $M$. -/
theorem isLeast_approxRank {γ : ℝ} (hγ : 0 ≤ γ) (M : Matrix ι κ ℝ) :
    IsLeast {r : ℕ | ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank = r} (M.approxRank γ) := by
  have hne : {r : ℕ | ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank = r}.Nonempty :=
    ⟨M.rank, M, by simp [hγ], rfl⟩
  exact ⟨Nat.sInf_mem hne, fun _ hr ↦ Nat.sInf_le hr⟩

/-- For $\gamma \ge 0$, there exists an approximating matrix $A$ with $\|A - M\|_\infty \le \gamma$
attaining $\mathrm{rank}(A) = \mathrm{rk}_\gamma(M)$. -/
theorem exists_linfNorm_sub_le_and_rank_eq {γ : ℝ} (hγ : 0 ≤ γ) (M : Matrix ι κ ℝ) :
    ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank = M.approxRank γ :=
  (isLeast_approxRank hγ M).1

/-- For $\gamma \ge 0$, $\mathrm{rk}_\gamma(M) \le r$ holds if and only if there exists a matrix
$A$ with $\|A - M\|_\infty \le \gamma$ and $\mathrm{rank}(A) \le r$. -/
theorem approxRank_le_iff {γ : ℝ} (hγ : 0 ≤ γ) {M : Matrix ι κ ℝ} {r : ℕ} :
    M.approxRank γ ≤ r ↔ ∃ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ ∧ A.rank ≤ r := by
  refine ⟨fun hr ↦ ?_, fun ⟨A, hAM, hrank⟩ ↦ (approxRank_le_of_linfNorm_sub_le hAM).trans hrank⟩
  obtain ⟨A, hAM, hrank⟩ := exists_linfNorm_sub_le_and_rank_eq hγ M
  exact ⟨A, hAM, hrank.le.trans hr⟩

/-- For $\gamma \ge 0$, $r \le \mathrm{rk}_\gamma(M)$ holds if and only if every matrix $A$ with
$\|A - M\|_\infty \le \gamma$ has rank at least $r$. -/
theorem le_approxRank_iff {γ : ℝ} (hγ : 0 ≤ γ) {M : Matrix ι κ ℝ} {r : ℕ} :
    r ≤ M.approxRank γ ↔ ∀ A : Matrix ι κ ℝ, (A - M).linfNorm ≤ γ → r ≤ A.rank := by
  refine ⟨fun hr A hAM ↦ hr.trans (approxRank_le_of_linfNorm_sub_le hAM), fun h ↦ ?_⟩
  obtain ⟨A, hAM, hrank⟩ := exists_linfNorm_sub_le_and_rank_eq hγ M
  exact hrank ▸ h A hAM

/-- The $\gamma$-approximate rank of the zero matrix is $0$ for every $\gamma \in \mathbb{R}$. -/
@[simp, grind =]
theorem approxRank_zero_matrix (γ : ℝ) : (0 : Matrix ι κ ℝ).approxRank γ = 0 := by
  rcases lt_or_ge γ 0 with hγ | hγ
  · exact approxRank_eq_zero_of_lt_zero hγ 0
  · exact Nat.eq_zero_of_le_zero
      ((approxRank_le_of_linfNorm_sub_le (A := 0) (by simp [hγ])).trans (by simp))

/-- For $\gamma \ge 0$, the $\gamma$-approximate rank of $M$ is at most its exact rank. -/
theorem approxRank_le_rank {γ : ℝ} (hγ : 0 ≤ γ) (M : Matrix ι κ ℝ) :
    M.approxRank γ ≤ M.rank :=
  approxRank_le_of_linfNorm_sub_le (by simp [hγ])

/-- At error tolerance $\gamma = 0$, the approximate rank coincides with the exact rank. -/
@[simp, grind =]
theorem approxRank_zero (M : Matrix ι κ ℝ) : M.approxRank 0 = M.rank := by
  apply le_antisymm (approxRank_le_rank le_rfl M)
  rw [le_approxRank_iff le_rfl]
  intro A hA
  have hzero : (A - M).linfNorm = 0 := le_antisymm hA (linfNorm_nonneg _)
  rw [sub_eq_zero.mp ((linfNorm_eq_zero_iff (A - M)).mp hzero)]

/-- Antitonicity of `Matrix.approxRank` in the tolerance parameter for
$0 \le \gamma_1 \le \gamma_2$:
larger error tolerances yield smaller or equal approximate rank. -/
theorem approxRank_anti {γ₁ γ₂ : ℝ} (h0 : 0 ≤ γ₁) (h12 : γ₁ ≤ γ₂) (M : Matrix ι κ ℝ) :
    M.approxRank γ₂ ≤ M.approxRank γ₁ := by
  obtain ⟨A, hAM, hrank⟩ := exists_linfNorm_sub_le_and_rank_eq h0 M
  exact hrank ▸ approxRank_le_of_linfNorm_sub_le (hAM.trans h12)

/-- Negating a matrix preserves its $\gamma$-approximate rank for all $\gamma \in \mathbb{R}$. -/
@[simp, grind =]
theorem approxRank_neg (γ : ℝ) (M : Matrix ι κ ℝ) : (-M).approxRank γ = M.approxRank γ := by
  have hrank : ∀ B : Matrix ι κ ℝ, (-B).rank = B.rank := fun B ↦ by
    rw [← neg_one_smul ℝ B]
    exact rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero (by norm_num))
  simp only [approxRank_eq_sInf]
  congr 1
  ext r
  refine ⟨fun ⟨A, hA, hr⟩ ↦ ⟨-A, ?_, (hrank A).trans hr⟩,
    fun ⟨A, hA, hr⟩ ↦ ⟨-A, ?_, (hrank A).trans hr⟩⟩
  · have hsub : -A - M = -(A - -M) := by abel
    rwa [hsub, linfNorm_neg]
  · have hsub : -A - -M = -(A - M) := by abel
    rwa [hsub, linfNorm_neg]

/-- Transposing a matrix preserves its $\gamma$-approximate rank for all $\gamma \in \mathbb{R}$. -/
@[simp, grind =]
theorem approxRank_transpose (γ : ℝ) (M : Matrix ι κ ℝ) :
    Mᵀ.approxRank γ = M.approxRank γ := by
  simp only [approxRank_eq_sInf]
  congr 1
  ext r
  refine ⟨fun ⟨A, hA, hr⟩ ↦ ⟨Aᵀ, ?_, by simpa using hr⟩,
    fun ⟨A, hA, hr⟩ ↦ ⟨Aᵀ, ?_, by simpa using hr⟩⟩
  · have hsub : Aᵀ - M = (A - Mᵀ)ᵀ := by
      ext i j
      simp
    rwa [hsub, linfNorm_transpose]
  · rwa [← transpose_sub, linfNorm_transpose]

/-- Reindexing rows and columns along equivalences preserves `Matrix.approxRank`. -/
@[simp, grind =]
theorem approxRank_submatrix_equiv {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (γ : ℝ) (M : Matrix ι κ ℝ) :
    (M.submatrix e₁ e₂).approxRank γ = M.approxRank γ := by
  simp only [approxRank_eq_sInf]
  congr 1
  ext r
  refine ⟨fun ⟨A, hA, hr⟩ ↦ ⟨A.submatrix e₁.symm e₂.symm, ?_, by simpa using hr⟩,
    fun ⟨A, hA, hr⟩ ↦ ⟨A.submatrix e₁ e₂, ?_, by simpa using hr⟩⟩
  · have hsub : A.submatrix e₁.symm e₂.symm - M =
        (A - M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
      ext i j
      simp
    rwa [hsub, linfNorm_submatrix_equiv]
  · have hsub : A.submatrix e₁ e₂ - M.submatrix e₁ e₂ = (A - M).submatrix e₁ e₂ := by
      ext i' j'
      simp
    rwa [hsub, linfNorm_submatrix_equiv]

end FiniteMatrix

/-- Nontrivial separation witness on $2 \times 2$ real matrices: the diagonal matrix
$\mathrm{diag}(1, 1/4)$ has exact rank $2$ while its $(1/4)$-approximate rank is strictly positive
and strictly smaller ($\mathrm{rk}_{1/4}(M) = 1$). -/
theorem exists_pos_approxRank_lt_rank :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.approxRank (1 / 4) = 1 ∧ M.rank = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 0 then 1 else 1 / 4
  refine ⟨M, le_antisymm ?_ ?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ :=
      vecMulVec (fun i ↦ if i = 0 then (1 : ℝ) else 0) (fun j ↦ if j = 0 then (1 : ℝ) else 0)
    have hAM : (A - M).linfNorm ≤ 1 / 4 := by
      rw [linfNorm_le_iff (by norm_num)]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [A, M, vecMulVec_apply]
    exact (approxRank_le_of_linfNorm_sub_le hAM).trans (rank_vecMulVec_le _ _)
  · rw [le_approxRank_iff (by norm_num)]
    intro B hB
    by_contra hlt
    have hB0 : B.rank = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
    have hcol0 : B 0 0 = 0 := by
      have hmul : B.mulVecLin (Pi.single 0 1) = 0 := by
        have hmem : B.mulVecLin (Pi.single 0 1) ∈ LinearMap.range B.mulVecLin :=
          ⟨Pi.single 0 1, rfl⟩
        have hbot : LinearMap.range B.mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp (B.finrank_range_mulVecLin.trans hB0)
        rwa [hbot, Submodule.mem_bot] at hmem
      simpa [mulVec_single_one] using congr_fun hmul 0
    have hentry := (linfNorm_le_iff (by norm_num) (B - M)).mp hB 0 0
    norm_num [M, hcol0] at hentry
  · apply rank_of_det_ne_zero
    rw [det_diagonal, Fin.prod_univ_two]
    norm_num

end Matrix

end MatrixLinfNormAndApproxRank

section EntrywiseApproxMatrix

namespace CommunicationComplexity

/-- Entrywise $\varepsilon$-approximation between real matrices $M, M' : X \times Y \to \mathbb{R}$
on a product input domain $X \times Y$: $|M(p) - M'(p)| \le \varepsilon$ for every
$p \in X \times Y$. -/
def IsEpsApproxMatrix {X Y : Type*} (M M' : X × Y → ℝ) (ε : ℝ) : Prop :=
  ∀ p : X × Y, |M p - M' p| ≤ ε

/-- Definitional equality for `CommunicationComplexity.IsEpsApproxMatrix`. -/
lemma isEpsApproxMatrix_def {X Y : Type*} (M M' : X × Y → ℝ) (ε : ℝ) :
    IsEpsApproxMatrix M M' ε = (∀ p : X × Y, |M p - M' p| ≤ ε) :=
  rfl

/-- Pointwise unfolding characterization of `CommunicationComplexity.IsEpsApproxMatrix`. -/
@[simp, grind =]
lemma isEpsApproxMatrix_iff {X Y : Type*} (M M' : X × Y → ℝ) (ε : ℝ) :
    IsEpsApproxMatrix M M' ε ↔ ∀ p : X × Y, |M p - M' p| ≤ ε :=
  Iff.rfl

/-- Reflexivity of `CommunicationComplexity.IsEpsApproxMatrix` for any tolerance
$\varepsilon \ge 0$. -/
theorem isEpsApproxMatrix_self {X Y : Type*} (M : X × Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsApproxMatrix M M ε :=
  fun p ↦ by simpa using hε

/-- Symmetry of `CommunicationComplexity.IsEpsApproxMatrix`. -/
theorem IsEpsApproxMatrix.symm {X Y : Type*} {M M' : X × Y → ℝ} {ε : ℝ}
    (h : IsEpsApproxMatrix M M' ε) : IsEpsApproxMatrix M' M ε :=
  fun p ↦ by simpa [abs_sub_comm] using h p

/-- Symmetry equivalence for `CommunicationComplexity.IsEpsApproxMatrix`. -/
theorem isEpsApproxMatrix_comm {X Y : Type*} (M M' : X × Y → ℝ) (ε : ℝ) :
    IsEpsApproxMatrix M M' ε ↔ IsEpsApproxMatrix M' M ε :=
  ⟨IsEpsApproxMatrix.symm, IsEpsApproxMatrix.symm⟩

/-- Monotonicity of `CommunicationComplexity.IsEpsApproxMatrix` in the error tolerance
$\varepsilon$. -/
theorem IsEpsApproxMatrix.mono {X Y : Type*} {M M' : X × Y → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsEpsApproxMatrix M M' ε₁) (hε : ε₁ ≤ ε₂) : IsEpsApproxMatrix M M' ε₂ :=
  fun p ↦ (h p).trans hε

/-- Triangle inequality for `CommunicationComplexity.IsEpsApproxMatrix` across an intermediate
matrix. -/
theorem IsEpsApproxMatrix.trans {X Y : Type*} {M₁ M₂ M₃ : X × Y → ℝ} {ε₁ ε₂ : ℝ}
    (h₁₂ : IsEpsApproxMatrix M₁ M₂ ε₁) (h₂₃ : IsEpsApproxMatrix M₂ M₃ ε₂) :
    IsEpsApproxMatrix M₁ M₃ (ε₁ + ε₂) :=
  fun p ↦ (abs_sub_le (M₁ p) (M₂ p) (M₃ p)).trans (add_le_add (h₁₂ p) (h₂₃ p))

/-- On a nonempty product domain $X \times Y$, any valid entrywise approximation tolerance
$\varepsilon$ is non-negative. -/
theorem IsEpsApproxMatrix.nonneg {X Y : Type*} [Nonempty X] [Nonempty Y] {M M' : X × Y → ℝ}
    {ε : ℝ} (h : IsEpsApproxMatrix M M' ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (h (Classical.arbitrary X, Classical.arbitrary Y))

/-- On finite domains $X$ and $Y$ with $\varepsilon \ge 0$, entrywise $\varepsilon$-approximation
`CommunicationComplexity.IsEpsApproxMatrix` is equivalent to bounding the `Matrix.linfNorm` of the
difference of the curried matrices by $\varepsilon$. -/
theorem isEpsApproxMatrix_iff_linfNorm_sub_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M M' : X × Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsApproxMatrix M M' ε ↔
      (Matrix.of (Function.curry M') - Matrix.of (Function.curry M)).linfNorm ≤ ε := by
  rw [isEpsApproxMatrix_iff, Matrix.linfNorm_le_iff hε]
  refine ⟨fun h x y ↦ ?_, fun h ⟨x, y⟩ ↦ ?_⟩
  · simpa [abs_sub_comm] using h (x, y)
  · simpa [abs_sub_comm] using h x y

/-- Non-vacuity witness: distinct non-constant matrices on
$(\mathrm{Fin}\,2 \to \mathrm{Bool}) \times (\mathrm{Fin}\,2 \to \mathrm{Bool})$ satisfying
entrywise $(1/4)$-approximation. -/
theorem exists_isEpsApproxMatrix :
    ∃ M M' : (Fin 2 → Bool) × (Fin 2 → Bool) → ℝ,
      M ≠ M' ∧ (∃ p q, M p ≠ M q) ∧ (∃ p q, M' p ≠ M' q) ∧
        IsEpsApproxMatrix M M' (1 / 4) := by
  refine ⟨fun p ↦ if p.1 0 then -1 else 1,
    fun p ↦ if p.1 0 then -(3 / 4) else 3 / 4, ?_, ?_, ?_, fun p ↦ ?_⟩
  · intro h
    have h0 := congr_fun h (fun _ ↦ false, fun _ ↦ false)
    norm_num at h0
  · refine ⟨(fun _ ↦ false, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ false), ?_⟩
    norm_num
  · refine ⟨(fun _ ↦ false, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ false), ?_⟩
    norm_num
  · by_cases hb : p.1 0 <;> norm_num [hb]

/-- Non-tautology witness: matrices on
$(\mathrm{Fin}\,2 \to \mathrm{Bool}) \times (\mathrm{Fin}\,2 \to \mathrm{Bool})$ failing entrywise
$(1/2)$-approximation. -/
theorem exists_not_isEpsApproxMatrix :
    ∃ M M' : (Fin 2 → Bool) × (Fin 2 → Bool) → ℝ,
      ¬ IsEpsApproxMatrix M M' (1 / 2) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ ?_⟩
  have hp := h (fun _ ↦ false, fun _ ↦ false)
  norm_num at hp

end CommunicationComplexity

end EntrywiseApproxMatrix
