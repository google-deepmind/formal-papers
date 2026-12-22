module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Geometric Mean Spectral Balancing for Subspace-Embedded Matrices

This module develops the deterministic spectral balancing operator in the sketch space over `ℝ`:

1. **Geometric mean (`Matrix.geomMean`)**: defines `(∏ i, σ i) ^ (r⁻¹)` on `Fin r → ℝ`, with
   positivity, scalar homogeneity, monotonicity, and extreme-value / condition-number sandwiches.
2. **Rank-`r` prefix SVD extraction (`Matrix.CompactSVD.prefixCols`)**: extracts the leading `r`
   columns of a compact SVD and builds a canonical strictly positive rank-`A.rank` compact SVD
   from `Matrix.canonicalThinSVD`.
3. **Geometric balancing operator (`Matrix.CompactSVD.balancingLeftMatrix`,
   `Matrix.balancingMatrix`)**: defines
   $W = \tilde{U}\,\mathrm{diag}(\tilde{g}/\tilde{\sigma}_i)\,\tilde{U}^T
   + (I_s - \tilde{U}\tilde{U}^T)$
   and proves that $W B$ collapses all `r` nonzero singular values of $B$ to $\tilde{g}$, enforces
   `(W * B).rankCondNumber = 1`, and satisfies $\|W\|_{2 \to 2} \le \kappa_r(B)$.
4. **Constructive balancing theorem & structured perturbation stability**: proves that whenever
   $\Phi$ is an $\varepsilon$-norm subspace embedding for $\mathrm{range}(A)$, the balanced sketch
   $S = W \Phi$ (for any ordered rank-`r` thin SVD of $B = \Phi A$, and canonically for
   `B.balancingMatrix * Φ`) achieves constant-factor singular-value bounds
   `((1 - ε) / κ₀) * σ_i(A) ≤ σ_i(S A) ≤ (1 + ε) * κ₀ * σ_i(A)`, perfect conditioning
   `(S A).rankCondNumber = 1`, Weyl stability under `E = U Δ Vᵀ`, and probabilistic transfer for
   any `(r, ε, δ)`-oblivious subspace embedding `μ`.

## Main declarations

- `Matrix.geomMean`, `Matrix.geomMean_def`, `Matrix.geomMean_zero_dim`, `Matrix.geomMean_const`,
  `Matrix.geomMean_nonneg`, `Matrix.geomMean_pos`, `Matrix.geomMean_mul_const`,
  `Matrix.geomMean_mono`, `Matrix.le_geomMean`, `Matrix.geomMean_le`.
- `Matrix.CompactSVD.prefixCols`, `Matrix.CompactSVD.IsOrderedThinSVD.isCompactSVD_prefixCols_rank`,
  `Matrix.exists_compactSVD_rank`.
- `Matrix.CompactSVD.balancingLeftMatrix`, `Matrix.CompactSVD.balancingLeftMatrix_def`,
  `Matrix.CompactSVD.balancingLeftMatrix_zero_rank`, `Matrix.balancingMatrix`,
  `Matrix.balancingMatrix_def`, `Matrix.balancingMatrix_zero`,
  `Matrix.CompactSVD.IsCompactSVD.balancingLeftMatrix_mul_eq`,
  `Matrix.CompactSVD.IsCompactSVD.singularValues_balancingLeftMatrix_mul`,
  `Matrix.CompactSVD.IsCompactSVD.rankCondNumber_balancingLeftMatrix_mul_eq_one`,
  `Matrix.CompactSVD.IsCompactSVD.l2_opNorm_balancingLeftMatrix_le`.
- `Matrix.IsNormSubspaceEmbedding.singularValues_mul_le`,
  `Matrix.IsNormSubspaceEmbedding.rank_mul_eq`,
  `Matrix.IsNormSubspaceEmbedding.rankCondNumber_mul_le`,
  `Matrix.CompactSVD.IsCompactSVD.balancing_spectral_and_perturbation`,
  `Matrix.IsNormSubspaceEmbedding.balancing_spectral_and_perturbation`,
  `Matrix.IsObliviousSubspaceEmbedding.prob_balancing_spectral_and_perturbation`,
  `Matrix.exists_balancing_spectral_and_perturbation_fin_three_two`.

## References

* John M. Mango, Ronald Katende, *Preserving Extreme Singular Values with One Oblivious Sketch*,
  arXiv:2511.12802 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Geometric mean of finite positive/nonnegative tuples -/

section GeomMean

/-- The geometric mean `(∏ i, σ i) ^ (r⁻¹)` of an `r`-tuple `σ : Fin r → ℝ` (evaluating to `1`
when `r = 0`). -/
noncomputable def geomMean {r : ℕ} (σ : Fin r → ℝ) : ℝ :=
  (∏ i : Fin r, σ i) ^ ((r : ℝ)⁻¹)

/-- Definitional expansion of `Matrix.geomMean`. -/
theorem geomMean_def {r : ℕ} (σ : Fin r → ℝ) :
    geomMean σ = (∏ i : Fin r, σ i) ^ ((r : ℝ)⁻¹) :=
  rfl

/-- On `Fin 0`, `Matrix.geomMean` evaluates to `1`. -/
@[simp, grind =]
theorem geomMean_zero_dim (σ : Fin 0 → ℝ) : geomMean σ = 1 := by
  simp [geomMean_def]

/-- `Matrix.geomMean` is nonnegative whenever all entries are nonnegative. -/
theorem geomMean_nonneg {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 ≤ σ i) : 0 ≤ geomMean σ :=
  Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hσ i) _

/-- `Matrix.geomMean` is strictly positive whenever all entries are strictly positive. -/
theorem geomMean_pos {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) : 0 < geomMean σ :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hσ i) _

/-- For `1 ≤ r` and `0 ≤ c`, the geometric mean of the constant tuple `fun _ ↦ c` is `c`. -/
@[simp]
theorem geomMean_const {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 ≤ c) :
    geomMean (fun _ : Fin r ↦ c) = c := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [geomMean_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast c r, ← Real.rpow_mul hc, mul_inv_cancel₀ hr_ne, Real.rpow_one]

/-- Positive homogeneity of `Matrix.geomMean`: scaling all entries by `0 ≤ c` scales the
geometric mean by `c` when `1 ≤ r`. -/
theorem geomMean_mul_const {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 ≤ c) {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) :
    geomMean (fun i ↦ c * σ i) = c * geomMean σ := by
  have hprod_nn : 0 ≤ ∏ i : Fin r, σ i := Finset.prod_nonneg fun i _ ↦ hσ i
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [geomMean_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.mul_rpow (pow_nonneg hc r) hprod_nn, ← Real.rpow_natCast c r, ← Real.rpow_mul hc,
    mul_inv_cancel₀ hr_ne, Real.rpow_one]
  rfl

/-- Entrywise monotonicity of `Matrix.geomMean` on nonnegative tuples. -/
theorem geomMean_mono {r : ℕ} {σ τ : Fin r → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hle : ∀ i, σ i ≤ τ i) :
    geomMean σ ≤ geomMean τ := by
  refine Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ hσ i) ?_ (by positivity)
  have hprod : ∀ s : Finset (Fin r), ∏ i ∈ s, σ i ≤ ∏ i ∈ s, τ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun i _ ↦ hσ i) ((hσ a).trans (hle a))
  exact hprod Finset.univ

/-- If `1 ≤ r` and `0 ≤ a ≤ σ i` for every `i`, then `a ≤ geomMean σ`. -/
theorem le_geomMean {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) {σ : Fin r → ℝ}
    (hle : ∀ i, a ≤ σ i) : a ≤ geomMean σ := by
  calc a = geomMean (fun _ : Fin r ↦ a) := (geomMean_const hr ha).symm
    _ ≤ geomMean σ := geomMean_mono (fun _ ↦ ha) hle

/-- If `1 ≤ r` and `0 ≤ σ i ≤ b` for every `i`, then `geomMean σ ≤ b`. -/
theorem geomMean_le {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (hb : 0 ≤ b) {σ : Fin r → ℝ}
    (hnn : ∀ i, 0 ≤ σ i) (hle : ∀ i, σ i ≤ b) : geomMean σ ≤ b := by
  calc geomMean σ ≤ geomMean (fun _ : Fin r ↦ b) := geomMean_mono hnn hle
    _ = b := geomMean_const hr hb

end GeomMean

/-! ### 2. Rank-`r` prefix SVD extraction -/

section PrefixSVD

/-- Restrict a `CompactSVD m n k` to its leading `r` components along `hr : r ≤ k`. -/
def CompactSVD.prefixCols {m n k : ℕ} (D : CompactSVD m n k) {r : ℕ} (hr : r ≤ k) :
    CompactSVD m n r :=
  ⟨D.U.submatrix id (Fin.castLE hr), D.s ∘ Fin.castLE hr, D.V.submatrix id (Fin.castLE hr)⟩

/-- Definitional expansion of `CompactSVD.prefixCols`. -/
theorem CompactSVD.prefixCols_def {m n k : ℕ} (D : CompactSVD m n k) {r : ℕ} (hr : r ≤ k) :
    D.prefixCols hr =
      ⟨D.U.submatrix id (Fin.castLE hr), D.s ∘ Fin.castLE hr,
        D.V.submatrix id (Fin.castLE hr)⟩ :=
  rfl

@[simp, grind =]
theorem CompactSVD.prefixCols_U {m n k : ℕ} (D : CompactSVD m n k) {r : ℕ} (hr : r ≤ k) :
    (D.prefixCols hr).U = D.U.submatrix id (Fin.castLE hr) :=
  rfl

@[simp, grind =]
theorem CompactSVD.prefixCols_s {m n k : ℕ} (D : CompactSVD m n k) {r : ℕ} (hr : r ≤ k) :
    (D.prefixCols hr).s = D.s ∘ Fin.castLE hr :=
  rfl

@[simp, grind =]
theorem CompactSVD.prefixCols_V {m n k : ℕ} (D : CompactSVD m n k) {r : ℕ} (hr : r ≤ k) :
    (D.prefixCols hr).V = D.V.submatrix id (Fin.castLE hr) :=
  rfl

private lemma isOrthonormalCols_submatrix_castLE {m k r : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Q.IsOrthonormalCols) (hr : r ≤ k) :
    (Q.submatrix id (Fin.castLE hr)).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff] at hQ ⊢
  ext a b
  have hab := congrFun (congrFun hQ (Fin.castLE hr a)) (Fin.castLE hr b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hab

/-- Any ordered thin SVD of `B` restricts to a strictly positive rank-`B.rank` compact SVD of `B`.
-/
theorem CompactSVD.IsOrderedThinSVD.isCompactSVD_prefixCols_rank {s n : ℕ}
    {D : CompactSVD s n (min s n)} {B : Matrix (Fin s) (Fin n) ℝ} (hD : D.IsOrderedThinSVD B)
    (hr : B.rank ≤ min s n :=
      le_min (by simpa using B.rank_le_card_height) (by simpa using B.rank_le_card_width)) :
    (D.prefixCols hr).IsCompactSVD B ∧ ∀ i : Fin B.rank, 0 < (D.prefixCols hr).s i := by
  have hU : (D.prefixCols hr).U.IsOrthonormalCols :=
    isOrthonormalCols_submatrix_castLE hD.1.1 hr
  have hV : (D.prefixCols hr).V.IsOrthonormalCols :=
    isOrthonormalCols_submatrix_castLE hD.1.2.1 hr
  have hpos : ∀ i : Fin B.rank, 0 < (D.prefixCols hr).s i := fun i ↦
    (hD.singularValues_pos_iff_lt_rank (Fin.castLE hr i)).mpr i.isLt
  have hs0 : ∀ j : Fin (min s n), B.rank ≤ (j : ℕ) → D.s j = 0 := by
    intro j hj
    have hnot : ¬ 0 < D.s j := by
      rw [hD.singularValues_pos_iff_lt_rank j]
      omega
    exact le_antisymm (not_lt.mp hnot) (hD.1.2.2.1 j)
  have heval : (D.prefixCols hr).eval = D.eval := by
    ext i l
    simp only [CompactSVD.eval_apply, CompactSVD.prefixCols_U, CompactSVD.prefixCols_s,
      CompactSVD.prefixCols_V, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    symm
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.filter fun j : Fin (min s n) ↦ (j : ℕ) < B.rank)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin B.rank))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin B.rank → ℕ) h))
        (fun a _ ↦ ⟨Fin.castLE hr a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
        (fun j _ ↦ rfl)
    · intro j _ hj
      have hge : B.rank ≤ (j : ℕ) := by simpa using hj
      simp [hs0 j hge]
  exact ⟨⟨hU, hV, fun i ↦ (hpos i).le, hD.1.2.2.2.trans heval.symm⟩, hpos⟩

/-- Every real matrix `A` admits a compact SVD of inner dimension `A.rank` with strictly positive
singular values. -/
theorem exists_compactSVD_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : CompactSVD m n A.rank, D.IsCompactSVD A ∧ ∀ i : Fin A.rank, 0 < D.s i := by
  have hr : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  let D := canonicalThinSVD A
  have hD := isOrderedThinSVD_canonicalThinSVD A
  exact ⟨D.prefixCols hr, hD.isCompactSVD_prefixCols_rank hr⟩

end PrefixSVD

/-! ### 3. Geometric balancing operator in the sketch space -/

section BalancingOperator

/-- The deterministic geometric balancing operator associated to a rank-`r` compact SVD `D`:
$W = U\,\mathrm{diag}(g / s_i)\,U^T + (I_s - U U^T)$ where $g = \mathrm{geomMean}(D.s)$. -/
noncomputable def CompactSVD.balancingLeftMatrix {s n r : ℕ} (D : CompactSVD s n r) :
    Matrix (Fin s) (Fin s) ℝ :=
  let g := geomMean D.s
  D.U * Matrix.diagonal (fun i ↦ g / D.s i) * D.Uᵀ + (1 - D.U * D.Uᵀ)

/-- Definitional expansion of `CompactSVD.balancingLeftMatrix`. -/
theorem CompactSVD.balancingLeftMatrix_def {s n r : ℕ} (D : CompactSVD s n r) :
    D.balancingLeftMatrix =
      D.U * Matrix.diagonal (fun i ↦ geomMean D.s / D.s i) * D.Uᵀ + (1 - D.U * D.Uᵀ) :=
  rfl

/-- At inner rank `0`, `CompactSVD.balancingLeftMatrix` reduces to the identity matrix `1`. -/
@[simp, grind =]
theorem CompactSVD.balancingLeftMatrix_zero_rank {s n : ℕ} (D : CompactSVD s n 0) :
    D.balancingLeftMatrix = 1 := by
  have hU : D.U = 0 := Subsingleton.elim _ _
  simp [CompactSVD.balancingLeftMatrix_def, hU]

/-- `CompactSVD.balancingLeftMatrix` is invariant under `CompactSVD.castRank`. -/
@[simp, grind =]
theorem CompactSVD.balancingLeftMatrix_castRank {s n r r' : ℕ} (hr : r = r')
    (D : CompactSVD s n r) :
    (D.castRank hr).balancingLeftMatrix = D.balancingLeftMatrix := by
  subst hr
  ext i j
  simp [CompactSVD.balancingLeftMatrix_def, CompactSVD.castRank_def]

/-- `CompactSVD.balancingLeftMatrix` is symmetric. -/
theorem CompactSVD.balancingLeftMatrix_transpose {s n r : ℕ} (D : CompactSVD s n r) :
    D.balancingLeftMatrixᵀ = D.balancingLeftMatrix := by
  simp only [CompactSVD.balancingLeftMatrix_def, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The canonical geometric balancing matrix `B.balancingMatrix` of a sketched matrix
`B : Matrix (Fin s) (Fin n) ℝ`, constructed from the leading `B.rank` factors of
`Matrix.canonicalThinSVD B`. -/
noncomputable def balancingMatrix {s n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  let hr : B.rank ≤ min s n :=
    le_min (by simpa using B.rank_le_card_height) (by simpa using B.rank_le_card_width)
  ((canonicalThinSVD B).prefixCols hr).balancingLeftMatrix

/-- Definitional expansion of `Matrix.balancingMatrix`. -/
theorem balancingMatrix_def {s n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ)
    (hr : B.rank ≤ min s n :=
      le_min (by simpa using B.rank_le_card_height) (by simpa using B.rank_le_card_width)) :
    B.balancingMatrix = ((canonicalThinSVD B).prefixCols hr).balancingLeftMatrix :=
  rfl

/-- The balancing matrix of the zero matrix is the identity matrix `1`. -/
@[simp, grind =]
theorem balancingMatrix_zero (s n : ℕ) :
    (0 : Matrix (Fin s) (Fin n) ℝ).balancingMatrix = 1 := by
  have h0 : (0 : Matrix (Fin s) (Fin n) ℝ).rank = 0 := Matrix.rank_zero
  have hr0 : (0 : Matrix (Fin s) (Fin n) ℝ).rank ≤ min s n := by
    rw [h0]
    exact Nat.zero_le _
  rw [balancingMatrix_def (0 : Matrix (Fin s) (Fin n) ℝ) hr0]
  have hU :
      ((canonicalThinSVD (0 : Matrix (Fin s) (Fin n) ℝ)).prefixCols hr0).U = 0 := by
    ext i j
    have hlt : (j : ℕ) < 0 := h0 ▸ j.isLt
    exact absurd hlt (Nat.not_lt_zero _)
  rw [CompactSVD.balancingLeftMatrix_def, hU]
  simp

private lemma singularValues_toEuclideanLin_id_fin (r : ℕ) (i : ℕ) :
    (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).singularValues i =
      if i < r then 1 else 0 := by
  split_ifs with hi
  · refine le_antisymm ?_ ?_
    · exact LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ by simp) i
    · let I : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) := LinearMap.id
      have hle : i < Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
        simpa [finrank_euclideanSpace_fin] using hi
      have hmem : I.rightSingularBasis ⟨i, hle⟩ ∈
          I.rightSingularBasis.spanIndices {k | i ≤ (k : ℕ)} :=
        OrthonormalBasis.mem_spanIndices_of_mem _ (show i ≤ (⟨i, hle⟩ : Fin _).val from le_rfl)
      have hge := I.norm_apply_le_singularValues_mul_norm hmem
      rw [OrthonormalBasis.norm_eq_one, mul_one, LinearMap.id_apply,
        OrthonormalBasis.norm_eq_one] at hge
      exact hge
  · refine LinearMap.singularValues_of_finrank_le _ ?_
    rw [finrank_euclideanSpace_fin]
    omega

/-- Algebraic factorization of the balanced matrix `D.balancingLeftMatrix * B`: all nonzero
singular values collapse to the common scale `g = geomMean D.s`. -/
theorem CompactSVD.IsCompactSVD.balancingLeftMatrix_mul_eq {s n r : ℕ} {D : CompactSVD s n r}
    {B : Matrix (Fin s) (Fin n) ℝ} (hD : D.IsCompactSVD B) (hpos : ∀ i : Fin r, 0 < D.s i) :
    D.balancingLeftMatrix * B =
      D.U * Matrix.diagonal (fun _ : Fin r ↦ geomMean D.s) * D.Vᵀ := by
  have hUU : D.Uᵀ * D.U = 1 := isOrthonormalCols_iff.mp hD.1
  have hlam : Matrix.diagonal (fun i : Fin r ↦ geomMean D.s / D.s i) * Matrix.diagonal D.s =
      Matrix.diagonal (fun _ : Fin r ↦ geomMean D.s) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact div_mul_cancel₀ _ (hpos i).ne'
  have hkill : (1 - D.U * D.Uᵀ) * D.U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one, sub_self]
  calc D.balancingLeftMatrix * B
      = (D.U * Matrix.diagonal (fun i ↦ geomMean D.s / D.s i) * D.Uᵀ + (1 - D.U * D.Uᵀ)) *
          (D.U * Matrix.diagonal D.s * D.Vᵀ) := by
          rw [CompactSVD.balancingLeftMatrix_def, ← CompactSVD.eval_def, ← hD.2.2.2]
    _ = D.U * Matrix.diagonal (fun i ↦ geomMean D.s / D.s i) * (D.Uᵀ * D.U) *
          Matrix.diagonal D.s * D.Vᵀ +
        ((1 - D.U * D.Uᵀ) * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          rw [Matrix.add_mul]
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal (fun i ↦ geomMean D.s / D.s i) * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hUU, hkill, Matrix.mul_one, Matrix.zero_mul, Matrix.zero_mul, add_zero]
          simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun _ : Fin r ↦ geomMean D.s) * D.Vᵀ := by rw [hlam]

/-- Exact singular values of the balanced matrix `D.balancingLeftMatrix * B`: for every `i : ℕ`,
`(D.balancingLeftMatrix * B).toEuclideanLin.singularValues i = if i < r then geomMean D.s else 0`.
-/
theorem CompactSVD.IsCompactSVD.singularValues_balancingLeftMatrix_mul {s n r : ℕ}
    {D : CompactSVD s n r} {B : Matrix (Fin s) (Fin n) ℝ} (hD : D.IsCompactSVD B)
    (hpos : ∀ i : Fin r, 0 < D.s i) (i : ℕ) :
    (D.balancingLeftMatrix * B).toEuclideanLin.singularValues i =
      if i < r then geomMean D.s else 0 := by
  have hU_lin : ∀ x : EuclideanSpace ℝ (Fin r), ‖D.U.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    have hq := D.U.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hD.1] at hq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  have hV_lin : ∀ x : EuclideanSpace ℝ (Fin r), ‖D.V.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    have hq := D.V.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hD.2.1] at hq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  let U_iso : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s) :=
    ⟨D.U.toEuclideanLin, hU_lin⟩
  let V_iso : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨D.V.toEuclideanLin, hV_lin⟩
  have hdiag : D.U * Matrix.diagonal (fun _ : Fin r ↦ geomMean D.s) * D.Vᵀ =
      geomMean D.s • (D.U * D.Vᵀ) := by
    have hds : Matrix.diagonal (fun _ : Fin r ↦ geomMean D.s) =
        geomMean D.s • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [hds, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hlin : (D.balancingLeftMatrix * B).toEuclideanLin =
      geomMean D.s • (U_iso.toLinearMap ∘ₗ
        (LinearMap.id ∘ₗ LinearMap.adjoint V_iso.toLinearMap)) := by
    rw [hD.balancingLeftMatrix_mul_eq hpos, hdiag, map_smul]
    congr 1
    have hVadj : LinearMap.adjoint V_iso.toLinearMap = D.Vᵀ.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hVadj, LinearMap.id_comp]
    simp [U_iso, toEuclideanLin, toLpLin_mul_same]
  have hg : 0 ≤ geomMean D.s := geomMean_nonneg fun k ↦ (hpos k).le
  rw [hlin, LinearMap.singularValues_smul, smul_apply, smul_eq_mul,
    Real.norm_of_nonneg hg, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry, singularValues_toEuclideanLin_id_fin]
  split_ifs <;> simp

/-- Under `1 ≤ r`, the balanced matrix `D.balancingLeftMatrix * B` has exact rank `r` and perfect
rank-relative condition number `(D.balancingLeftMatrix * B).rankCondNumber = 1`. -/
theorem CompactSVD.IsCompactSVD.rankCondNumber_balancingLeftMatrix_mul_eq_one {s n r : ℕ}
    (hr : 1 ≤ r) {D : CompactSVD s n r} {B : Matrix (Fin s) (Fin n) ℝ}
    (hD : D.IsCompactSVD B) (hpos : ∀ i : Fin r, 0 < D.s i) :
    (D.balancingLeftMatrix * B).rank = r ∧
      (D.balancingLeftMatrix * B).rankCondNumber = 1 := by
  have hg_pos : 0 < geomMean D.s := geomMean_pos hpos
  have hrank : (D.balancingLeftMatrix * B).rank = r := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have h0 : 0 < (D.balancingLeftMatrix * B).toEuclideanLin.singularValues (r - 1) := by
      rw [hD.singularValues_balancingLeftMatrix_mul hpos]
      simp [show r - 1 < r by omega, hg_pos]
    have hge :
        (D.balancingLeftMatrix * B).toEuclideanLin.singularValues r = 0 := by
      rw [hD.singularValues_balancingLeftMatrix_mul hpos]
      simp
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range] at h0
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range] at hge
    omega
  refine ⟨hrank, ?_⟩
  rw [rankCondNumber_eq_div_singularValues, hrank,
    hD.singularValues_balancingLeftMatrix_mul hpos 0,
    hD.singularValues_balancingLeftMatrix_mul hpos (r - 1)]
  simp [show 0 < r by omega, show r - 1 < r by omega, div_self hg_pos.ne']

/-- Euclidean spectral operator-norm bound for the geometric balancing matrix:
`‖D.balancingLeftMatrix‖ ≤ max (geomMean D.s / σ_min) 1` whenever `0 < σ_min ≤ D.s i`. -/
theorem CompactSVD.IsCompactSVD.l2_opNorm_balancingLeftMatrix_le {s n r : ℕ} {D : CompactSVD s n r}
    {B : Matrix (Fin s) (Fin n) ℝ} (hD : D.IsCompactSVD B) {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (hσ_le : ∀ i : Fin r, σ_min ≤ D.s i) :
    ‖D.balancingLeftMatrix‖ ≤ max (geomMean D.s / σ_min) 1 := by
  have hpos : ∀ i : Fin r, 0 < D.s i := fun i ↦ lt_of_lt_of_le hσ_pos (hσ_le i)
  have hg_nn : 0 ≤ geomMean D.s := geomMean_nonneg fun i ↦ (hpos i).le
  let M : ℝ := max (geomMean D.s / σ_min) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hU_ortho : D.Uᵀ * D.U = 1 := isOrthonormalCols_iff.mp hD.1
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_
  change ‖D.balancingLeftMatrix.toEuclideanLin x‖ ≤ M * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp ?_
  let P : Matrix (Fin s) (Fin s) ℝ := D.U * D.Uᵀ
  let lam : Fin r → ℝ := fun i ↦ geomMean D.s / D.s i
  let v₁ : EuclideanSpace ℝ (Fin s) :=
    (D.U * Matrix.diagonal lam * D.Uᵀ).toEuclideanLin x
  let v₂ : EuclideanSpace ℝ (Fin s) := (1 - P).toEuclideanLin x
  have hsplit : D.balancingLeftMatrix.toEuclideanLin x = v₁ + v₂ := by
    rw [CompactSVD.balancingLeftMatrix_def, map_add, LinearMap.add_apply]
  have horth : ⟪v₁, v₂⟫_ℝ = 0 := by
    have hkill : (D.U * Matrix.diagonal lam * D.Uᵀ)ᵀ * (1 - P) = 0 := by
      have hT : (D.U * Matrix.diagonal lam * D.Uᵀ)ᵀ = D.U * Matrix.diagonal lam * D.Uᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hT, Matrix.mul_sub, Matrix.mul_one]
      calc D.U * Matrix.diagonal lam * D.Uᵀ - D.U * Matrix.diagonal lam * D.Uᵀ * P
          = D.U * Matrix.diagonal lam * D.Uᵀ -
              D.U * Matrix.diagonal lam * (D.Uᵀ * D.U) * D.Uᵀ := by
              simp only [P, Matrix.mul_assoc]
        _ = 0 := by rw [hU_ortho, Matrix.mul_one, sub_self]
    have hinner_eq : ⟪v₁, v₂⟫_ℝ =
        ⟪x, ((D.U * Matrix.diagonal lam * D.Uᵀ)ᴴ * (1 - P)).toEuclideanLin x⟫_ℝ := by
      rw [show v₁ = (D.U * Matrix.diagonal lam * D.Uᵀ).toEuclideanLin x from rfl,
        show v₂ = (1 - P).toEuclideanLin x from rfl,
        ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    rw [hinner_eq, conjTranspose_eq_transpose_of_trivial, hkill, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have horth_P : ⟪P.toEuclideanLin x, v₂⟫_ℝ = 0 := by
    have hkill : Pᵀ * (1 - P) = 0 := by
      have hPT : Pᵀ = P := by simp [P, Matrix.transpose_mul]
      rw [hPT, Matrix.mul_sub, Matrix.mul_one]
      calc P - P * P = D.U * D.Uᵀ - D.U * (D.Uᵀ * D.U) * D.Uᵀ := by
            simp only [P, Matrix.mul_assoc]
        _ = 0 := by rw [hU_ortho, Matrix.mul_one, sub_self]
    have hinner_eq : ⟪P.toEuclideanLin x, v₂⟫_ℝ =
        ⟪x, (Pᴴ * (1 - P)).toEuclideanLin x⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
      simp [v₂, toEuclideanLin, toLpLin_mul_same]
    rw [hinner_eq, conjTranspose_eq_transpose_of_trivial, hkill, map_zero, LinearMap.zero_apply,
      inner_zero_right]
  let c : EuclideanSpace ℝ (Fin r) := D.Uᵀ.toEuclideanLin x
  have hnorm_U : ∀ y : EuclideanSpace ℝ (Fin r), ‖D.U.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := fun y ↦ by
    have hq := D.U.inner_toEuclideanLin_toEuclideanLin 1 y
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial, hU_ortho] at hq
    simpa only [real_inner_self_eq_norm_sq] using hq
  have hv₁_norm : ‖v₁‖ ^ 2 = ‖(Matrix.diagonal lam).toEuclideanLin c‖ ^ 2 := by
    have hv₁_eq : v₁ = D.U.toEuclideanLin ((Matrix.diagonal lam).toEuclideanLin c) := by
      simp [v₁, c, toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
    rw [hv₁_eq, hnorm_U]
  have hP_norm : ‖P.toEuclideanLin x‖ ^ 2 = ‖c‖ ^ 2 := by
    have hP_eq : P.toEuclideanLin x = D.U.toEuclideanLin c := by
      simp [P, c, toEuclideanLin, toLpLin_mul_same]
    rw [hP_eq, hnorm_U]
  have hv₁_le : ‖v₁‖ ^ 2 ≤ M ^ 2 * ‖P.toEuclideanLin x‖ ^ 2 := by
    rw [hv₁_norm, hP_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiag_i : ((Matrix.diagonal lam).toEuclideanLin c) i = lam i * c i := by
      simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_diagonal]
    have hlam_nn : 0 ≤ lam i := div_nonneg hg_nn (hpos i).le
    have hlam_le : lam i ≤ M :=
      (div_le_div_of_nonneg_left hg_nn hσ_pos (hσ_le i)).trans (le_max_left _ _)
    rw [hdiag_i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_nn hlam_le 2) (sq_nonneg _)
  have hv₂_le : ‖v₂‖ ^ 2 ≤ M ^ 2 * ‖v₂‖ ^ 2 := by
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖v₂‖]
  have hx_norm : ‖x‖ ^ 2 = ‖P.toEuclideanLin x‖ ^ 2 + ‖v₂‖ ^ 2 := by
    have hx_split : x = P.toEuclideanLin x + v₂ := by
      simp [v₂, P, map_sub, toEuclideanLin, toLpLin_one]
    conv_lhs => rw [hx_split]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_P, ← sq, ← sq]
  calc ‖D.balancingLeftMatrix.toEuclideanLin x‖ ^ 2
      = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
          rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
            ← sq, ← sq]
    _ ≤ M ^ 2 * ‖P.toEuclideanLin x‖ ^ 2 + M ^ 2 * ‖v₂‖ ^ 2 := add_le_add hv₁_le hv₂_le
    _ = (M * ‖x‖) ^ 2 := by rw [← mul_add, ← hx_norm, mul_pow]

end BalancingOperator

/-! ### 4. Subspace embedding singular-value preservation and constructive balancing -/

section BalancingTheorems

/-- A norm `ε`-subspace embedding for `LinearMap.range A.toEuclideanLin` preserves every singular
value of `A` within a multiplicative factor `1 ± ε`. -/
theorem IsNormSubspaceEmbedding.singularValues_mul_le {s m n : ℕ}
    {Φ : Matrix (Fin s) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε) (i : ℕ) :
    (1 - ε) * A.toEuclideanLin.singularValues i ≤ (Φ * A).toEuclideanLin.singularValues i ∧
      (Φ * A).toEuclideanLin.singularValues i ≤ (1 + ε) * A.toEuclideanLin.singularValues i := by
  have hcomp (x : EuclideanSpace ℝ (Fin n)) :
      (Φ * A).toEuclideanLin x = Φ.toEuclideanLin (A.toEuclideanLin x) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hup : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(Φ * A).toEuclideanLin x‖ ≤ (1 + ε) * ‖A.toEuclideanLin x‖ := fun x ↦ by
    rw [hcomp]
    exact hΦ.norm_le ⟨x, rfl⟩
  have hlo : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖A.toEuclideanLin x‖ ≤ (1 - ε)⁻¹ * ‖(Φ * A).toEuclideanLin x‖ := fun x ↦ by
    rw [hcomp]
    exact (le_inv_mul_iff₀ hΦ.one_sub_pos).mpr (hΦ.le_norm ⟨x, rfl⟩)
  have hσ_lo := LinearMap.singularValues_le_mul_of_norm_apply_le hlo i
  rw [le_inv_mul_iff₀ hΦ.one_sub_pos] at hσ_lo
  exact ⟨hσ_lo, LinearMap.singularValues_le_mul_of_norm_apply_le hup i⟩

/-- A norm `ε`-subspace embedding for `LinearMap.range A.toEuclideanLin` preserves matrix rank:
`(Φ * A).rank = A.rank`. -/
theorem IsNormSubspaceEmbedding.rank_mul_eq {s m n : ℕ}
    {Φ : Matrix (Fin s) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε) :
    (Φ * A).rank = A.rank := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hcomp : (Φ * A).toEuclideanLin = Φ.toEuclideanLin ∘ₗ A.toEuclideanLin := by
    simp only [toEuclideanLin, toLpLin_mul_same]
  rw [hcomp, LinearMap.range_comp]
  have hinj : Set.InjOn Φ.toEuclideanLin (LinearMap.range A.toEuclideanLin) := hΦ.injOn
  let f := Φ.toEuclideanLin.domRestrict (LinearMap.range A.toEuclideanLin)
  have hf_inj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦
    Subtype.ext (hinj hx hy hxy)
  have hrange : LinearMap.range f =
      Submodule.map Φ.toEuclideanLin (LinearMap.range A.toEuclideanLin) := by
    ext z
    simp [f, Submodule.mem_map]
  rw [← hrange]
  exact (LinearEquiv.ofInjective f hf_inj).finrank_eq.symm

/-- Under an `ε`-norm subspace embedding for `range(A)`, the rank-relative condition number
satisfies `(Φ * A).rankCondNumber ≤ ((1 + ε) / (1 - ε)) * A.rankCondNumber`. -/
theorem IsNormSubspaceEmbedding.rankCondNumber_mul_le {s m n : ℕ}
    {Φ : Matrix (Fin s) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε) :
    (Φ * A).rankCondNumber ≤ ((1 + ε) / (1 - ε)) * A.rankCondNumber := by
  by_cases hA0 : A = 0
  · subst hA0
    simp [Matrix.mul_zero, rankCondNumber_zero]
  · have hAne : A ≠ 0 := hA0
    have hr_pos : 0 < A.rank := by
      rw [Nat.pos_iff_ne_zero, ne_eq, A.rank_eq_finrank_range_toEuclideanLin,
        Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
      exact hAne
    have hbot_pos : 0 < A.toEuclideanLin.singularValues (A.rank - 1) := by
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← A.rank_eq_finrank_range_toEuclideanLin]
      omega
    have htop := (hΦ.singularValues_mul_le 0).2
    have hbot := (hΦ.singularValues_mul_le (A.rank - 1)).1
    have hΦ_bot_pos : 0 < (Φ * A).toEuclideanLin.singularValues (A.rank - 1) :=
      lt_of_lt_of_le (mul_pos hΦ.one_sub_pos hbot_pos) hbot
    rw [rankCondNumber_eq_div_singularValues, rankCondNumber_eq_div_singularValues,
      hΦ.rank_mul_eq]
    calc (Φ * A).toEuclideanLin.singularValues 0 /
          (Φ * A).toEuclideanLin.singularValues (A.rank - 1)
        ≤ ((1 + ε) * A.toEuclideanLin.singularValues 0) /
            ((1 - ε) * A.toEuclideanLin.singularValues (A.rank - 1)) :=
          div_le_div₀ (mul_nonneg (by linarith [hΦ.nonneg]) (LinearMap.singularValues_nonneg _ 0))
            htop (mul_pos hΦ.one_sub_pos hbot_pos) hbot
      _ = ((1 + ε) / (1 - ε)) *
            (A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (A.rank - 1)) := by
          rw [div_mul_div_comm]

private lemma range_eq_range_of_isCompactSVD {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hr : A.rank = r) :
    LinearMap.range D.U.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  have hU_inj : Function.Injective D.U.toEuclideanLin := fun x y hxy ↦ by
    have hq := D.U.inner_toEuclideanLin_toEuclideanLin 1 (x - y)
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hD.1] at hq
    have hsub : D.U.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [hsub, inner_zero_left, real_inner_self_eq_norm_sq] at hq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq.symm))
  have hle : LinearMap.range A.toEuclideanLin ≤ LinearMap.range D.U.toEuclideanLin := by
    rintro _ ⟨x, rfl⟩
    rw [hD.2.2.2, CompactSVD.eval_def]
    refine ⟨(Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin x, ?_⟩
    simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
  have hrank_eq : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range D.U.toEuclideanLin) := by
    rw [← A.rank_eq_finrank_range_toEuclideanLin, hr,
      LinearMap.finrank_range_of_inj hU_inj, finrank_euclideanSpace_fin]
  exact (Submodule.eq_of_le_of_finrank_eq hle hrank_eq).symm

private lemma l2_opNorm_isOrthonormalCols_le_one {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) : ‖Q‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hq := Q.inner_toEuclideanLin_toEuclideanLin 1 x
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hQ] at hq
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
  change ‖Q.toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq).le

private lemma CompactSVD.IsCompactSVD.singularValues_eq_of_antitone {s n r : ℕ}
    {D : CompactSVD s n r} {B : Matrix (Fin s) (Fin n) ℝ} (hD : D.IsCompactSVD B)
    (hanti : Antitone D.s) (i : Fin r) :
    D.s i = B.toEuclideanLin.singularValues i := by
  have hU_lin : ∀ x : EuclideanSpace ℝ (Fin r), ‖D.U.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    have hq := D.U.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hD.1] at hq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  have hV_lin : ∀ x : EuclideanSpace ℝ (Fin r), ‖D.V.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    have hq := D.V.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hD.2.1] at hq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  let U_iso : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s) :=
    ⟨D.U.toEuclideanLin, hU_lin⟩
  let V_iso : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨D.V.toEuclideanLin, hV_lin⟩
  have hlin : B.toEuclideanLin =
      U_iso.toLinearMap ∘ₗ
        ((Matrix.diagonal D.s).toEuclideanLin ∘ₗ LinearMap.adjoint V_iso.toLinearMap) := by
    rw [hD.2.2.2, CompactSVD.eval_def]
    have hVadj : LinearMap.adjoint V_iso.toLinearMap = D.Vᵀ.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hVadj]
    simp [U_iso, toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
  have hsv_diag : B.toEuclideanLin.singularValues i =
      (Matrix.diagonal D.s).toEuclideanLin.singularValues i := by
    rw [hlin, LinearMap.singularValues_linearIsometry_comp,
      LinearMap.singularValues_comp_adjoint_linearIsometry]
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  have hanti_sq : Antitone (fun k : Fin r ↦ D.s k ^ 2) :=
    fun a b hab ↦ pow_le_pow_left₀ (hD.2.2.1 b) (hanti hab) 2
  have heig : ∀ k : Fin r,
      (LinearMap.adjoint (Matrix.diagonal D.s).toEuclideanLin ∘ₗ
        (Matrix.diagonal D.s).toEuclideanLin) (b k) = ((D.s k ^ 2 : ℝ) : ℝ) • b k := fun k ↦ by
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
    ext j
    simp [b, toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply]
    by_cases hjk : j = k
    · subst hjk
      simp [sq]
    · simp [hjk]
  have hsq : (Matrix.diagonal D.s).toEuclideanLin.singularValues i ^ 2 = D.s i ^ 2 := by
    have h0 :=
      (Matrix.diagonal D.s).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        b hanti_sq heig i
    simpa [Fintype.card_fin] using h0
  rw [hsv_diag]
  exact ((sq_eq_sq₀ (hD.2.2.1 i) ((Matrix.diagonal D.s).toEuclideanLin.singularValues_nonneg _)).mp
    hsq.symm)

/-- **Constructive Geometric Balancing Theorem (for any ordered rank-`r` thin SVD of `Φ * A`)**:
if `A : Matrix (Fin m) (Fin n) ℝ` has rank `r ≥ 1` and `A.rankCondNumber ≤ κ₀` (`1 ≤ κ₀`),
`Φ : Matrix (Fin s) (Fin m) ℝ` is an `ε`-norm subspace embedding for
`LinearMap.range A.toEuclideanLin`, and `D_B : CompactSVD s n r` is any ordered compact SVD of
`B := Φ * A`, then the balanced sketch `S := D_B.balancingLeftMatrix * Φ` achieves:
1. Constant-factor spectral sandwich and perfect conditioning:
   `((1 - ε) / κ₀) * σ_i(A) ≤ σ_i(S * A) ≤ (1 + ε) * κ₀ * σ_i(A)` for all `i < r`,
   `(S * A).rank = r`, and `(S * A).rankCondNumber = 1`.
2. Structured perturbation stability: for any rank-`r` compact SVD `D_A` of `A` and any
   perturbation `E = D_A.U * Δ * D_A.Vᵀ` with `‖Δ‖ ≤ η * A.minPosSingularValue` (`0 ≤ η`),
   `|σ_i(S * (A + E)) - σ_i(S * A)| ≤ ((1 + ε) ^ 2 / (1 - ε)) * κ₀ * η * A.minPosSingularValue`
   for all `i : ℕ`. -/
theorem CompactSVD.IsCompactSVD.balancing_spectral_and_perturbation {s m n r : ℕ}
    (hr : 1 ≤ r) {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {Φ : Matrix (Fin s) (Fin m) ℝ} {ε : ℝ}
    (hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε)
    {D_B : CompactSVD s n r} (hDB : D_B.IsCompactSVD (Φ * A)) (hDB_anti : Antitone D_B.s) :
    let S := D_B.balancingLeftMatrix * Φ
    (S * A).rank = r ∧
      (S * A).rankCondNumber = 1 ∧
      (∀ i : Fin r,
        ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
            (S * A).toEuclideanLin.singularValues i ∧
          (S * A).toEuclideanLin.singularValues i ≤
            (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
      (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
        ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
          ‖Δ‖ ≤ η * A.minPosSingularValue →
          let E := D_A.U * Δ * D_A.Vᵀ
          ∀ i : ℕ,
            |(S * (A + E)).toEuclideanLin.singularValues i -
              (S * A).toEuclideanLin.singularValues i| ≤
              ((1 + ε) ^ 2 / (1 - ε)) * κ₀ * η * A.minPosSingularValue) := by
  intro S
  let B : Matrix (Fin s) (Fin n) ℝ := Φ * A
  have hBr : B.rank = r := hΦ.rank_mul_eq.trans hAr
  have hDB_s_eq : ∀ i : Fin r, D_B.s i = B.toEuclideanLin.singularValues i :=
    fun i ↦ hDB.singularValues_eq_of_antitone hDB_anti i
  have hDB_pos' : ∀ i : Fin r, 0 < D_B.s i := fun i ↦ by
    rw [hDB_s_eq i, LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← B.rank_eq_finrank_range_toEuclideanLin, hBr]
    exact i.isLt
  have hSA_eq : S * A = D_B.balancingLeftMatrix * B := by
    simp only [S, B, Matrix.mul_assoc]
  have ⟨hSA_rank, hSA_cond⟩ := hDB.rankCondNumber_balancingLeftMatrix_mul_eq_one hr hDB_pos'
  rw [← hSA_eq] at hSA_rank hSA_cond
  have hσA_pos : ∀ i : Fin r, 0 < A.toEuclideanLin.singularValues i := fun i ↦ by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin, hAr]
    exact i.isLt
  have hσB_bounds : ∀ i : Fin r,
      (1 - ε) * A.toEuclideanLin.singularValues i ≤ D_B.s i ∧
        D_B.s i ≤ (1 + ε) * A.toEuclideanLin.singularValues i := fun i ↦ by
    rw [hDB_s_eq i]
    exact hΦ.singularValues_mul_le i
  have hg_bounds :
      (1 - ε) * geomMean (fun i : Fin r ↦ A.toEuclideanLin.singularValues i) ≤ geomMean D_B.s ∧
        geomMean D_B.s ≤
          (1 + ε) * geomMean (fun i : Fin r ↦ A.toEuclideanLin.singularValues i) := by
    have h1m : 0 ≤ 1 - ε := hΦ.one_sub_pos.le
    have h1p : 0 ≤ 1 + ε := by linarith [hΦ.nonneg]
    have hAnn : ∀ i : Fin r, 0 ≤ A.toEuclideanLin.singularValues i :=
      fun i ↦ LinearMap.singularValues_nonneg _ _
    refine ⟨?_, ?_⟩
    · rw [← geomMean_mul_const hr h1m hAnn]
      exact geomMean_mono (fun i ↦ mul_nonneg h1m (hAnn i)) fun i ↦ (hσB_bounds i).1
    · rw [← geomMean_mul_const hr h1p hAnn]
      exact geomMean_mono (fun i ↦ (hDB_pos' i).le) fun i ↦ (hσB_bounds i).2
  have hA_min_eq : A.minPosSingularValue = A.toEuclideanLin.singularValues (r - 1) := by
    rw [minPosSingularValue_def, hAr]
  have hA_anti : ∀ i : Fin r,
      A.minPosSingularValue ≤ A.toEuclideanLin.singularValues i ∧
        A.toEuclideanLin.singularValues i ≤ A.toEuclideanLin.singularValues 0 := fun i ↦ by
    rw [hA_min_eq]
    exact ⟨A.toEuclideanLin.singularValues_antitone (by omega),
      A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)⟩
  have hgA_sandwich :
      A.minPosSingularValue ≤ geomMean (fun i : Fin r ↦ A.toEuclideanLin.singularValues i) ∧
        geomMean (fun i : Fin r ↦ A.toEuclideanLin.singularValues i) ≤
          A.toEuclideanLin.singularValues 0 := by
    refine ⟨le_geomMean hr A.minPosSingularValue_nonneg fun i ↦ (hA_anti i).1,
      geomMean_le hr (LinearMap.singularValues_nonneg _ 0)
        (fun i ↦ LinearMap.singularValues_nonneg _ _) fun i ↦ (hA_anti i).2⟩
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hAr
    omega
  have hmin_pos : 0 < A.minPosSingularValue := minPosSingularValue_pos_iff.mpr hAne
  have hcond_ratio :
      A.toEuclideanLin.singularValues 0 / A.minPosSingularValue ≤ κ₀ := by
    rwa [← l2_opNorm_eq_singularValues_zero, ← rankCondNumber_def]
  have hSV_bounds : ∀ i : Fin r,
      ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
          (S * A).toEuclideanLin.singularValues i ∧
        (S * A).toEuclideanLin.singularValues i ≤
          (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i := fun i ↦ by
    rw [hSA_eq, hDB.singularValues_balancingLeftMatrix_mul hDB_pos' i]
    simp only [i.isLt, ↓reduceIte]
    have h1 : A.toEuclideanLin.singularValues i ≤ κ₀ * A.minPosSingularValue := by
      calc A.toEuclideanLin.singularValues i
          ≤ A.toEuclideanLin.singularValues 0 := (hA_anti i).2
        _ ≤ κ₀ * A.minPosSingularValue := (div_le_iff₀ hmin_pos).mp hcond_ratio
    have h2 : A.toEuclideanLin.singularValues 0 ≤ κ₀ * A.toEuclideanLin.singularValues i := by
      calc A.toEuclideanLin.singularValues 0
          ≤ κ₀ * A.minPosSingularValue := (div_le_iff₀ hmin_pos).mp hcond_ratio
        _ ≤ κ₀ * A.toEuclideanLin.singularValues i :=
            mul_le_mul_of_nonneg_left (hA_anti i).1 (by linarith)
    refine ⟨?_, ?_⟩
    · calc ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i
          ≤ ((1 - ε) / κ₀) * (κ₀ * A.minPosSingularValue) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hΦ.one_sub_pos.le (by linarith))
        _ = (1 - ε) * A.minPosSingularValue := by field_simp [show κ₀ ≠ 0 by linarith]
        _ ≤ (1 - ε) * geomMean (fun k : Fin r ↦ A.toEuclideanLin.singularValues k) :=
              mul_le_mul_of_nonneg_left hgA_sandwich.1 hΦ.one_sub_pos.le
        _ ≤ geomMean D_B.s := hg_bounds.1
    · calc geomMean D_B.s
          ≤ (1 + ε) * geomMean (fun k : Fin r ↦ A.toEuclideanLin.singularValues k) :=
              hg_bounds.2
        _ ≤ (1 + ε) * A.toEuclideanLin.singularValues 0 :=
              mul_le_mul_of_nonneg_left hgA_sandwich.2 (by linarith [hΦ.nonneg])
        _ ≤ (1 + ε) * (κ₀ * A.toEuclideanLin.singularValues i) :=
              mul_le_mul_of_nonneg_left h2 (by linarith [hΦ.nonneg])
        _ = (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i := by ring
  refine ⟨hSA_rank, hSA_cond, hSV_bounds, ?_⟩
  intro D_A hDA η hη Δ hΔ E i
  have hrange_U : LinearMap.range D_A.U.toEuclideanLin = LinearMap.range A.toEuclideanLin :=
    range_eq_range_of_isCompactSVD hDA hAr
  have hΦU_norm : ‖Φ * D_A.U‖ ≤ 1 + ε := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hΦ.nonneg]) fun x ↦ ?_
    change ‖(Φ * D_A.U).toEuclideanLin x‖ ≤ (1 + ε) * ‖x‖
    have hcomp : (Φ * D_A.U).toEuclideanLin x = Φ.toEuclideanLin (D_A.U.toEuclideanLin x) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have hUx_mem : D_A.U.toEuclideanLin x ∈ LinearMap.range A.toEuclideanLin := by
      rw [← hrange_U]
      exact ⟨x, rfl⟩
    have hUx_norm : ‖D_A.U.toEuclideanLin x‖ = ‖x‖ := by
      have hq := D_A.U.inner_toEuclideanLin_toEuclideanLin 1 x
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        conjTranspose_eq_transpose_of_trivial, isOrthonormalCols_iff.mp hDA.1] at hq
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
    rw [hcomp]
    simpa [hUx_norm] using hΦ.norm_le hUx_mem
  let σ_min_B : ℝ := (1 - ε) * A.minPosSingularValue
  have hσ_min_B_pos : 0 < σ_min_B := mul_pos hΦ.one_sub_pos hmin_pos
  have hσ_min_B_le : ∀ j : Fin r, σ_min_B ≤ D_B.s j := fun j ↦
    (mul_le_mul_of_nonneg_left (hA_anti j).1 hΦ.one_sub_pos.le).trans (hσB_bounds j).1
  have hW_norm_le : ‖D_B.balancingLeftMatrix‖ ≤ ((1 + ε) / (1 - ε)) * κ₀ := by
    refine (hDB.l2_opNorm_balancingLeftMatrix_le hσ_min_B_pos hσ_min_B_le).trans ?_
    have hfrac_le : geomMean D_B.s / σ_min_B ≤ ((1 + ε) / (1 - ε)) * κ₀ := by
      have hg_top : geomMean D_B.s ≤ (1 + ε) * A.toEuclideanLin.singularValues 0 :=
        hg_bounds.2.trans (mul_le_mul_of_nonneg_left hgA_sandwich.2 (by linarith [hΦ.nonneg]))
      calc geomMean D_B.s / σ_min_B
          ≤ ((1 + ε) * A.toEuclideanLin.singularValues 0) /
              ((1 - ε) * A.minPosSingularValue) :=
            div_le_div₀ (mul_nonneg (by linarith [hΦ.nonneg]) (LinearMap.singularValues_nonneg _ 0))
              hg_top hσ_min_B_pos le_rfl
        _ = ((1 + ε) / (1 - ε)) * (A.toEuclideanLin.singularValues 0 / A.minPosSingularValue) := by
            rw [div_mul_div_comm]
        _ ≤ ((1 + ε) / (1 - ε)) * κ₀ :=
            mul_le_mul_of_nonneg_left hcond_ratio
              (div_nonneg (by linarith [hΦ.nonneg]) hΦ.one_sub_pos.le)
    have hone_le : 1 ≤ ((1 + ε) / (1 - ε)) * κ₀ := by
      have h1_ratio : 1 ≤ (1 + ε) / (1 - ε) :=
        (one_le_div hΦ.one_sub_pos).mpr (by linarith [hΦ.nonneg])
      exact one_le_mul_of_one_le_of_one_le h1_ratio hκ₀
    exact max_le hfrac_le hone_le
  have hVT_norm : ‖D_A.Vᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact l2_opNorm_isOrthonormalCols_le_one hDA.2.1
  have hSE_norm : ‖S * (D_A.U * Δ * D_A.Vᵀ)‖ ≤
      ((1 + ε) ^ 2 / (1 - ε)) * κ₀ * η * A.minPosSingularValue := by
    have hfac : S * (D_A.U * Δ * D_A.Vᵀ) =
        D_B.balancingLeftMatrix * ((Φ * D_A.U) * (Δ * D_A.Vᵀ)) := by
      simp only [S, Matrix.mul_assoc]
    rw [hfac]
    have h1p0 : 0 ≤ 1 + ε := by linarith [hΦ.nonneg]
    have hΔ_rhs_nn : 0 ≤ η * A.minPosSingularValue := mul_nonneg hη A.minPosSingularValue_nonneg
    have hW_rhs_nn : 0 ≤ ((1 + ε) / (1 - ε)) * κ₀ :=
      mul_nonneg (div_nonneg h1p0 hΦ.one_sub_pos.le) (zero_le_one.trans hκ₀)
    calc ‖D_B.balancingLeftMatrix * ((Φ * D_A.U) * (Δ * D_A.Vᵀ))‖
        ≤ ‖D_B.balancingLeftMatrix‖ * ‖(Φ * D_A.U) * (Δ * D_A.Vᵀ)‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ ‖D_B.balancingLeftMatrix‖ * (‖Φ * D_A.U‖ * ‖Δ * D_A.Vᵀ‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖D_B.balancingLeftMatrix‖ * (‖Φ * D_A.U‖ * (‖Δ‖ * ‖D_A.Vᵀ‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (((1 + ε) / (1 - ε)) * κ₀) * ((1 + ε) * ((η * A.minPosSingularValue) * 1)) :=
            mul_le_mul hW_norm_le
              (mul_le_mul hΦU_norm
                (mul_le_mul hΔ hVT_norm (norm_nonneg _) hΔ_rhs_nn)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1p0)
              (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hW_rhs_nn
      _ = ((1 + ε) ^ 2 / (1 - ε)) * κ₀ * η * A.minPosSingularValue := by ring
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (S * (A + D_A.U * Δ * D_A.Vᵀ)).toEuclideanLin (S * A).toEuclideanLin i
  rw [← map_sub, show S * (A + D_A.U * Δ * D_A.Vᵀ) - S * A = S * (D_A.U * Δ * D_A.Vᵀ) by
      rw [Matrix.mul_add, add_sub_cancel_left]] at hweyl
  have hnorm_eq :
      ‖(S * (D_A.U * Δ * D_A.Vᵀ)).toEuclideanLin.toContinuousLinearMap‖ =
        ‖S * (D_A.U * Δ * D_A.Vᵀ)‖ :=
    (l2_opNorm_def _).symm
  rw [hnorm_eq] at hweyl
  exact hweyl.trans hSE_norm

/-- **Constructive Geometric Balancing Theorem (canonical thin SVD)**: specialization of
`CompactSVD.IsCompactSVD.balancing_spectral_and_perturbation` to `S := (Φ * A).balancingMatrix * Φ`.
-/
theorem IsNormSubspaceEmbedding.balancing_spectral_and_perturbation {s m n r : ℕ}
    (hr : 1 ≤ r) {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {Φ : Matrix (Fin s) (Fin m) ℝ} {ε : ℝ}
    (hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε) :
    let B := Φ * A
    let S := B.balancingMatrix * Φ
    (S * A).rank = r ∧
      (S * A).rankCondNumber = 1 ∧
      (∀ i : Fin r,
        ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
            (S * A).toEuclideanLin.singularValues i ∧
          (S * A).toEuclideanLin.singularValues i ≤
            (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
      (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
        ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
          ‖Δ‖ ≤ η * A.minPosSingularValue →
          let E := D_A.U * Δ * D_A.Vᵀ
          ∀ i : ℕ,
            |(S * (A + E)).toEuclideanLin.singularValues i -
              (S * A).toEuclideanLin.singularValues i| ≤
              ((1 + ε) ^ 2 / (1 - ε)) * κ₀ * η * A.minPosSingularValue) := by
  intro B S
  have hBr : B.rank = r := hΦ.rank_mul_eq.trans hAr
  have hB_le : B.rank ≤ min s n :=
    le_min (by simpa using B.rank_le_card_height) (by simpa using B.rank_le_card_width)
  let D_B_raw := (canonicalThinSVD B).prefixCols hB_le
  have hDB_raw := (isOrderedThinSVD_canonicalThinSVD B).isCompactSVD_prefixCols_rank hB_le |>.1
  let D_B : CompactSVD s n r := D_B_raw.castRank hBr
  have hDB : D_B.IsCompactSVD B := hDB_raw.castRank hBr
  have hDB_anti : Antitone D_B.s := fun i j hij ↦ by
    exact (isOrderedThinSVD_canonicalThinSVD B).2
      (show Fin.castLE hB_le (Fin.cast hBr.symm i) ≤ Fin.castLE hB_le (Fin.cast hBr.symm j)
        from hij)
  have hW_eq : B.balancingMatrix = D_B.balancingLeftMatrix := by
    rw [balancingMatrix_def B hB_le]
    exact (CompactSVD.balancingLeftMatrix_castRank hBr D_B_raw).symm
  simpa only [S, hW_eq] using
    hDB.balancing_spectral_and_perturbation hr hAr hκ₀ hcond hΦ hDB_anti

/-- **Probabilistic Geometric Balancing Theorem**: for any `(r, ε, δ)`-oblivious subspace
embedding `μ` on `Matrix (Fin s) (Fin m) ℝ`, `1 ≤ r`, `A.rank = r`, and `A.rankCondNumber ≤ κ₀`,
with `μ`-probability at least `1 - δ` the balanced sketch `S := (Φ * A).balancingMatrix * Φ`
satisfies constant-factor singular-value bounds, `(S * A).rankCondNumber = 1`, and structured
perturbation stability simultaneously for all compact SVDs `D_A` of `A` and bounded perturbations
`Δ`. -/
theorem IsObliviousSubspaceEmbedding.prob_balancing_spectral_and_perturbation {s m n r : ℕ}
    {μ : MeasureTheory.Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) :
    1 - δ ≤ μ.real {Φ : Matrix (Fin s) (Fin m) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      (S * A).rank = r ∧
        (S * A).rankCondNumber = 1 ∧
        (∀ i : Fin r,
          ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
        (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
          ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
            ‖Δ‖ ≤ η * A.minPosSingularValue →
            let E := D_A.U * Δ * D_A.Vᵀ
            ∀ i : ℕ,
              |(S * (A + E)).toEuclideanLin.singularValues i -
                (S * A).toEuclideanLin.singularValues i| ≤
                ((1 + ε) ^ 2 / (1 - ε)) * κ₀ * η * A.minPosSingularValue)} := by
  have := hμ.isProbabilityMeasure
  have hrankW : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = r := by
    rw [← A.rank_eq_finrank_range_toEuclideanLin, hAr]
  refine (hμ.prob_subspace_ge hrankW).trans (MeasureTheory.measureReal_mono fun Φ hΦ ↦ ?_)
  exact hΦ.balancing_spectral_and_perturbation hr hAr hκ₀ hcond

/-- Concrete non-vacuity witness for `IsNormSubspaceEmbedding.balancing_spectral_and_perturbation`
on `A : Matrix (Fin 3) (Fin 2) ℝ` with rank `2`, `rankCondNumber = 3`, `ε = 1 / 8`, and
`Φ : Matrix (Fin 2) (Fin 3) ℝ` dropping the zero third row. -/
theorem exists_balancing_spectral_and_perturbation_fin_three_two :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (Φ : Matrix (Fin 2) (Fin 3) ℝ),
      A.rank = 2 ∧
      A.rankCondNumber = 3 ∧
      Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) (1 / 8) ∧
      let S := (Φ * A).balancingMatrix * Φ
      (S * A).rank = 2 ∧
      (S * A).rankCondNumber = 1 := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 1], ![0, 0]]
  let Φ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
  have hB : Φ * A = Matrix.diagonal ![3, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Φ, Matrix.mul_apply, Fin.sum_univ_three]
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖A.toEuclideanLin x‖ = ‖(Φ * A).toEuclideanLin x‖ := fun x ↦ by
    have hx1 : ‖A.toEuclideanLin x‖ ^ 2 = (3 * x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [A, toEuclideanLin, toLpLin_apply, dotProduct, Real.norm_eq_abs, sq_abs, mul_pow]
    have hx2 : ‖(Φ * A).toEuclideanLin x‖ ^ 2 = (3 * x 0) ^ 2 + (x 1) ^ 2 := by
      rw [hB, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
        mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hx1.trans hx2.symm)
  have hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) (1 / 8) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hcomp : Φ.toEuclideanLin (A.toEuclideanLin x) = (Φ * A).toEuclideanLin x := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, ← hnorm_eq x]
    exact ⟨by nlinarith [norm_nonneg (A.toEuclideanLin x)],
      by nlinarith [norm_nonneg (A.toEuclideanLin x)]⟩
  have hrank_diag : (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
    have hdet : (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
      simp [Matrix.det_diagonal, Fin.prod_univ_two]
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hinj : Function.Injective
        (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin := by
      intro x y hxy
      apply WithLp.ofLp_injective 2
      have hm := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ z.ofLp) hxy
      simpa [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet.isUnit] using hm
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hrankA : A.rank = 2 := by
    have heq := hΦ.rank_mul_eq
    rw [hB, hrank_diag] at heq
    exact heq.symm
  have hcondA : A.rankCondNumber = 3 := by
    have hSV : A.toEuclideanLin.singularValues =
        (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.singularValues := by
      rw [← hB]
      exact (LinearMap.singularValues_eq_of_norm_apply_eq
        fun x ↦ (hnorm_eq x).symm).symm
    have hdiag_cond : (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ).rankCondNumber = 3 :=
      rankCondNumber_diagonal_three_one_fin_two.2.1
    rw [rankCondNumber_eq_div_singularValues, hrankA, hSV]
    rw [rankCondNumber_eq_div_singularValues, hrank_diag] at hdiag_cond
    exact hdiag_cond
  have hbal := hΦ.balancing_spectral_and_perturbation (by omega) hrankA (by norm_num : (1 : ℝ) ≤ 3)
    hcondA.le
  exact ⟨A, Φ, hrankA, hcondA, hΦ, hbal.1, hbal.2.1⟩

end BalancingTheorems

end Matrix
