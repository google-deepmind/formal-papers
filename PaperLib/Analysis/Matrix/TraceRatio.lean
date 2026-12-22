module

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Trace Ratio Optimization on the Real Stiefel Manifold

Global optimization theory for the matrix trace ratio problem
$$\max_{V \in \mathcal{S}_{n, k}} \frac{\mathrm{tr}(V^\top B V)}{\mathrm{tr}(V^\top W V)}$$
over the real Stiefel manifold $\mathcal{S}_{n, k} = \{V \in \mathbb{R}^{n \times k} \mid
V^\top V = I_k\}$ inside `namespace Matrix`.

## Main declarations

* **Core definitions & invariance**: `Matrix.traceRatio`, `Matrix.IsTraceRatioMax`,
  `Matrix.traceRatioOpt`, `Matrix.dinkelbachVal`, orthogonal right-invariance
  `Matrix.traceRatio_mul_orth` and `Matrix.IsTraceRatioMax.mul_orth`, and attainment identities
  `Matrix.IsTraceRatioMax.traceRatio_eq_traceRatioOpt` and
  `Matrix.IsRayleighStiefelMax.trace_eq_dinkelbachVal`.
* **Ky Fan spectral bounds & denominator positivity**:
  `Matrix.trace_transpose_mul_le_sum_eigenvalues₀_top`,
  `Matrix.exists_stiefel_trace_eq_sum_eigenvalues₀_top`,
  `Matrix.IsRayleighStiefelMax.trace_eq_sum_eigenvalues₀_top`,
  `Matrix.sum_eigenvalues₀_bottom_le_trace_transpose_mul`,
  `Matrix.dinkelbachVal_eq_sum_top_eigenvalues₀`,
  `Matrix.sum_bottom_eigenvalues₀_pos_of_rank_ge`,
  `Matrix.trace_transpose_mul_pos_of_rank_ge`, and
  `Matrix.trace_transpose_mul_pos_of_posDef`.
* **Existence of trace-ratio maximizers**:
  `Matrix.exists_isTraceRatioMax_of_forall_pos`, `Matrix.exists_isTraceRatioMax_of_rank_ge`,
  and `Matrix.exists_isTraceRatioMax_of_posDef`
  (via compactness `Matrix.isCompact_stiefelMatrixSet`).
* **Dinkelbach equivalence, regularity, and spectral-gap uniqueness**:
  `Matrix.isTraceRatioMax_iff_isRayleighStiefelMax`,
  `Matrix.isTraceRatioMax_iff_dinkelbachVal_eq_zero`, `Matrix.dinkelbachVal_strictAnti`,
  `Matrix.lipschitzWith_dinkelbachVal`, `Matrix.continuous_dinkelbachVal`,
  `Matrix.dinkelbachVal_eq_zero_iff`, `Matrix.isRayleighStiefelMax_eq_topEigenspace_of_gap`,
  `Matrix.orthonormalProjMat_eq_of_isRayleighStiefelMax_of_gap`,
  `Matrix.exists_orth_mul_of_isRayleighStiefelMax_of_gap`,
  `Matrix.orthonormalProjMat_eq_of_isTraceRatioMax_of_gap`, and
  `Matrix.exists_orth_mul_of_isTraceRatioMax_of_gap`.
* **Trace-ratio iterative algorithm**: `Matrix.IsTraceRatioIter`,
  `Matrix.IsTraceRatioIter.mem_stiefelMatrixSet`, `Matrix.IsTraceRatioIter.dinkelbachVal_eq`,
  `Matrix.IsTraceRatioIter.monotone_traceRatio`, and
  `Matrix.IsTraceRatioIter.tendsto_traceRatioOpt`.
* **Subspace uniqueness & open conjecture**: `Matrix.HasUniqueTraceRatioSubspace`,
  `Matrix.hasUniqueTraceRatioSubspace_of_gap`, `Matrix.hasUniqueTraceRatioSubspace_self`,
  `Matrix.trace_eq_of_hasUniqueTraceRatioSubspace`, and
  `Matrix.TraceRatioNumeratorMonotoneConjecture`.
* **Concrete `Fin 2` witnesses**: `Matrix.exists_isTraceRatioMax_and_not_fin_two`,
  `Matrix.exists_singular_posSemidef_isTraceRatioMax_fin_two`, and
  `Matrix.exists_isTraceRatioIter_strict_increase_fin_two`.

## References

* T. T. Ngo, M. Bellalij, and Y. Saad, *The trace ratio optimization problem*,
  SIAM Rev. 54(3) (2012), 545–569.
* L.-H. Zhang, L.-Z. Liao, and M. K. Ng, *Fast algorithms for the generalized Foley–Sammon
  discriminant analysis*, SIAM J. Matrix Anal. Appl. 31(4) (2010), 1584–1605.
* G. Ferrandi, I. V. Kravchenko, M. E. Hochstenbach, and M. R. Oliveira, *On the trace ratio
  method and Fisher's discriminant analysis for robust multigroup classification* (2022),
  Conjecture 1.
* Giulia Ferrandi, Igor V. Kravchenko, Michiel E. Hochstenbach, M. Rosário Oliveira, *On the
  trace ratio method and Fisher's discriminant analysis for robust multigroup classification*,
  arXiv:2211.08120 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma trace_sub_smul_eq {n m : Type*} [Fintype n] [Fintype m]
    (B W : Matrix n n ℝ) (ρ : ℝ) (V : Matrix n m ℝ) :
    (Vᵀ * (B - ρ • W) * V).trace = (Vᵀ * B * V).trace - ρ * (Vᵀ * W * V).trace := by
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul]

private lemma abs_trace_transpose_mul_le_card_mul_spectralNorm {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] (M : Matrix n n ℝ) {V : Matrix n m ℝ}
    (hV : V ∈ stiefelMatrixSet n m) :
    |(Vᵀ * M * V).trace| ≤ (Fintype.card m : ℝ) * spectralNorm M := by
  have hinner : ⟪V, M * V⟫_ℝ = (Vᵀ * M * V).trace := by
    rw [Matrix.mul_assoc]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      frobenius_inner_eq_trace_conjTranspose_mul V (M * V)
  have hnorm_sq : ‖V‖ ^ 2 = (Fintype.card m : ℝ) :=
    frobenius_norm_sq_of_mem_unitColNormSet (stiefelMatrixSet_subset_unitColNormSet n m hV)
  rw [← hinner]
  calc |⟪V, M * V⟫_ℝ|
      ≤ ‖V‖ * ‖M * V‖ := abs_real_inner_le_norm V (M * V)
    _ ≤ ‖V‖ * (spectralNorm M * ‖V‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_spectralNorm_mul M V) (norm_nonneg V)
    _ = ‖V‖ ^ 2 * spectralNorm M := by ring
    _ = (Fintype.card m : ℝ) * spectralNorm M := by rw [hnorm_sq]

private lemma orthonormal_cols_of_mem_stiefel {n m : Type*} [Fintype n] [DecidableEq m]
    {V : Matrix n m ℝ} (hV : V ∈ stiefelMatrixSet n m) :
    Orthonormal ℝ (fun j : m ↦ (WithLp.toLp 2 (V.col j) : EuclideanSpace ℝ n)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hij := congr_fun (congr_fun (isOrthonormalCols_iff.mp hV) i) j
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.col_apply, mul_comm] using hij

private lemma trace_transpose_mul_eq_sum_inner_cols {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (H : Matrix n n ℝ) (V : Matrix n m ℝ) :
    (Vᵀ * H * V).trace =
      ∑ j : m, ⟪H.toEuclideanLin (WithLp.toLp 2 (V.col j)), WithLp.toLp 2 (V.col j)⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    toEuclideanLin, toLpLin_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma filter_val_lt_eq_map_castLE {N k : ℕ} (hk : k ≤ N) :
    Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k) = Finset.univ.map (Fin.castLEEmb hk) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩

private noncomputable def topEigMat {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) :
    Matrix n (Fin k) ℝ :=
  Matrix.of fun a i ↦
    ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace
      (Fin.castLE hk i)).ofLp a

private lemma topEigMat_mem_stiefel {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) :
    topEigMat hH hk ∈ stiefelMatrixSet n (Fin k) := by
  let b := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j
  have hinner : ⟪b (Fin.castLE hk i), b (Fin.castLE hk j)⟫_ℝ =
      ((topEigMat hH hk)ᵀ * topEigMat hH hk) i j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, topEigMat, Matrix.of_apply, mul_comm, b]
  rw [← hinner]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  · have hne : Fin.castLE hk i ≠ Fin.castLE hk j := fun h ↦ hij (Fin.castLE_injective hk h)
    rw [Matrix.one_apply_ne hij, b.orthonormal.2 hne]

end PrivateHelpers

/-! ### 1. Core Definitions and Orthogonal Invariance -/

section CoreDefs

variable {n m : Type*}

/-- The matrix trace ratio $\mathrm{tr}(V^\top B V) / \mathrm{tr}(V^\top W V)$ for
$B, W \in \mathbb{R}^{n \times n}$ and $V \in \mathbb{R}^{n \times m}$. -/
noncomputable def traceRatio [Fintype n] [Fintype m]
    (B W : Matrix n n ℝ) (V : Matrix n m ℝ) : ℝ :=
  (Vᵀ * B * V).trace / (Vᵀ * W * V).trace

/-- Definitional expansion of `Matrix.traceRatio`. -/
theorem traceRatio_def [Fintype n] [Fintype m] (B W : Matrix n n ℝ) (V : Matrix n m ℝ) :
    traceRatio B W V = (Vᵀ * B * V).trace / (Vᵀ * W * V).trace := by rfl

/-- The trace ratio vanishes when the numerator matrix is zero. -/
@[simp, grind =]
theorem traceRatio_zero_left [Fintype n] [Fintype m] (W : Matrix n n ℝ) (V : Matrix n m ℝ) :
    traceRatio (0 : Matrix n n ℝ) W V = 0 := by
  simp [traceRatio_def]

/-- Right multiplication by a square orthogonal matrix preserves the compressed trace
$\mathrm{tr}(V^\top A V)$. -/
theorem trace_transpose_mul_mul_orth [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (V : Matrix n m ℝ) {Q : Matrix m m ℝ}
    (hQ : Q ∈ stiefelMatrixSet m m) :
    ((V * Q)ᵀ * A * (V * Q)).trace = (Vᵀ * A * V).trace := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp (isOrthonormalCols_iff.mp hQ)
  calc ((V * Q)ᵀ * A * (V * Q)).trace
      = (Qᵀ * (Vᵀ * A * V) * Q).trace := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = (Q * (Qᵀ * (Vᵀ * A * V))).trace := trace_mul_comm (Qᵀ * (Vᵀ * A * V)) Q
    _ = ((Q * Qᵀ) * (Vᵀ * A * V)).trace := by rw [← Matrix.mul_assoc]
    _ = (Vᵀ * A * V).trace := by rw [hQQt, Matrix.one_mul]

/-- Right multiplication of a Stiefel matrix by a square orthogonal matrix stays on the
Stiefel manifold. -/
theorem mul_mem_stiefelMatrixSet [Fintype n] [Fintype m] [DecidableEq m]
    {V : Matrix n m ℝ} {Q : Matrix m m ℝ}
    (hV : V ∈ stiefelMatrixSet n m) (hQ : Q ∈ stiefelMatrixSet m m) :
    V * Q ∈ stiefelMatrixSet n m := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ V Q, isOrthonormalCols_iff.mp hV, Matrix.one_mul,
    isOrthonormalCols_iff.mp hQ]

/-- Right orthogonal invariance of `Matrix.traceRatio`: for $Q \in \mathcal{S}_{m, m}$,
$\rho(V Q) = \rho(V)$. -/
theorem traceRatio_mul_orth [Fintype n] [Fintype m] [DecidableEq m]
    (B W : Matrix n n ℝ) (V : Matrix n m ℝ) {Q : Matrix m m ℝ}
    (hQ : Q ∈ stiefelMatrixSet m m) :
    traceRatio B W (V * Q) = traceRatio B W V := by
  rw [traceRatio_def, traceRatio_def, trace_transpose_mul_mul_orth B V hQ,
    trace_transpose_mul_mul_orth W V hQ]

/-- A matrix $V \in \mathcal{S}_{n, m}$ is a *trace-ratio maximizer* for $(B, W)$ if it globally
maximizes `Matrix.traceRatio B W` over `Matrix.stiefelMatrixSet n m`. -/
def IsTraceRatioMax [Fintype n] [Fintype m] [DecidableEq m]
    (B W : Matrix n n ℝ) (V : Matrix n m ℝ) : Prop :=
  V ∈ stiefelMatrixSet n m ∧ IsMaxOn (traceRatio B W) (stiefelMatrixSet n m) V

/-- Definitional expansion of `Matrix.IsTraceRatioMax`. -/
theorem isTraceRatioMax_def [Fintype n] [Fintype m] [DecidableEq m]
    (B W : Matrix n n ℝ) (V : Matrix n m ℝ) :
    IsTraceRatioMax B W V ↔
      V ∈ stiefelMatrixSet n m ∧ IsMaxOn (traceRatio B W) (stiefelMatrixSet n m) V := by rfl

/-- Characterization of `Matrix.IsTraceRatioMax`. -/
@[simp, grind =]
theorem isTraceRatioMax_iff [Fintype n] [Fintype m] [DecidableEq m]
    (B W : Matrix n n ℝ) (V : Matrix n m ℝ) :
    IsTraceRatioMax B W V ↔
      V ∈ stiefelMatrixSet n m ∧ IsMaxOn (traceRatio B W) (stiefelMatrixSet n m) V := by rfl

/-- Every trace-ratio maximizer lies on `Matrix.stiefelMatrixSet`. -/
theorem IsTraceRatioMax.mem_stiefelMatrixSet [Fintype n] [Fintype m] [DecidableEq m]
    {B W : Matrix n n ℝ} {V : Matrix n m ℝ} (h : IsTraceRatioMax B W V) :
    V ∈ stiefelMatrixSet n m := h.1

/-- Optimality inequality for a trace-ratio maximizer on `Matrix.stiefelMatrixSet`. -/
theorem IsTraceRatioMax.traceRatio_le [Fintype n] [Fintype m] [DecidableEq m]
    {B W : Matrix n n ℝ} {V U : Matrix n m ℝ} (h : IsTraceRatioMax B W V)
    (hU : U ∈ stiefelMatrixSet n m) :
    traceRatio B W U ≤ traceRatio B W V := h.2 hU

/-- Right multiplication by a square orthogonal matrix preserves `Matrix.IsTraceRatioMax`. -/
theorem IsTraceRatioMax.mul_orth [Fintype n] [Fintype m] [DecidableEq m]
    {B W : Matrix n n ℝ} {V : Matrix n m ℝ} (h : IsTraceRatioMax B W V)
    {Q : Matrix m m ℝ} (hQ : Q ∈ stiefelMatrixSet m m) :
    IsTraceRatioMax B W (V * Q) :=
  ⟨mul_mem_stiefelMatrixSet h.1 hQ, fun U hU ↦ by
    rw [Set.mem_ofPred_eq, traceRatio_mul_orth B W V hQ]; exact h.2 hU⟩

/-- The optimal trace ratio value
$\rho^*(B, W, k) = \sup_{V \in \mathcal{S}_{n, k}} \mathrm{tr}(V^\top B V) /
\mathrm{tr}(V^\top W V)$. -/
noncomputable def traceRatioOpt [Fintype n] (B W : Matrix n n ℝ) (k : ℕ) : ℝ :=
  sSup (traceRatio B W '' stiefelMatrixSet n (Fin k))

/-- Definitional expansion of `Matrix.traceRatioOpt`. -/
theorem traceRatioOpt_def [Fintype n] (B W : Matrix n n ℝ) (k : ℕ) :
    traceRatioOpt B W k = sSup (traceRatio B W '' stiefelMatrixSet n (Fin k)) := by rfl

/-- At rank $k = 0$, `Matrix.traceRatioOpt` vanishes. -/
@[simp, grind =]
theorem traceRatioOpt_zero [Fintype n] (B W : Matrix n n ℝ) : traceRatioOpt B W 0 = 0 := by
  rw [traceRatioOpt_def]
  have hne : (stiefelMatrixSet n (Fin 0)).Nonempty :=
    (stiefelMatrixSet_nonempty_iff n (Fin 0)).mpr (by simp)
  have himg : traceRatio B W '' stiefelMatrixSet n (Fin 0) = {0} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨V, _, hV⟩ ↦ by rw [← hV, traceRatio_def]; simp, fun hx ↦ ?_⟩
    obtain ⟨V, hV⟩ := hne
    exact ⟨V, hV, by rw [hx, traceRatio_def]; simp⟩
  rw [himg, csSup_singleton]

/-- Any trace-ratio maximizer attains `Matrix.traceRatioOpt`. -/
theorem IsTraceRatioMax.traceRatio_eq_traceRatioOpt [Fintype n] {B W : Matrix n n ℝ} {k : ℕ}
    {V : Matrix n (Fin k) ℝ} (h : IsTraceRatioMax B W V) :
    traceRatio B W V = traceRatioOpt B W k := by
  have hgr : IsGreatest (traceRatio B W '' stiefelMatrixSet n (Fin k)) (traceRatio B W V) :=
    ⟨⟨V, h.1, rfl⟩, by rintro _ ⟨U, hU, rfl⟩; exact h.2 hU⟩
  exact hgr.csSup_eq.symm

/-- Whenever a trace-ratio maximizer exists, every Stiefel matrix has trace ratio at most
`Matrix.traceRatioOpt`. -/
theorem traceRatio_le_traceRatioOpt_of_exists [Fintype n] {B W : Matrix n n ℝ} {k : ℕ}
    (hex : ∃ V : Matrix n (Fin k) ℝ, IsTraceRatioMax B W V)
    {U : Matrix n (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet n (Fin k)) :
    traceRatio B W U ≤ traceRatioOpt B W k := by
  obtain ⟨V, hV⟩ := hex
  rw [← hV.traceRatio_eq_traceRatioOpt]
  exact hV.traceRatio_le hU

/-- The Dinkelbach auxiliary value function
$f(\rho) = \sup_{V \in \mathcal{S}_{n, k}} \mathrm{tr}(V^\top (B - \rho W) V)$. -/
noncomputable def dinkelbachVal [Fintype n] (B W : Matrix n n ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  sSup ((fun V : Matrix n (Fin k) ℝ ↦ (Vᵀ * (B - ρ • W) * V).trace) ''
    stiefelMatrixSet n (Fin k))

/-- Definitional expansion of `Matrix.dinkelbachVal`. -/
theorem dinkelbachVal_def [Fintype n] (B W : Matrix n n ℝ) (k : ℕ) (ρ : ℝ) :
    dinkelbachVal B W k ρ =
      sSup ((fun V : Matrix n (Fin k) ℝ ↦ (Vᵀ * (B - ρ • W) * V).trace) ''
        stiefelMatrixSet n (Fin k)) := by rfl

/-- At rank $k = 0$, `Matrix.dinkelbachVal` vanishes identically. -/
@[simp, grind =]
theorem dinkelbachVal_zero [Fintype n] (B W : Matrix n n ℝ) (ρ : ℝ) :
    dinkelbachVal B W 0 ρ = 0 := by
  rw [dinkelbachVal_def]
  have hne : (stiefelMatrixSet n (Fin 0)).Nonempty :=
    (stiefelMatrixSet_nonempty_iff n (Fin 0)).mpr (by simp)
  have himg : (fun V : Matrix n (Fin 0) ℝ ↦ (Vᵀ * (B - ρ • W) * V).trace) ''
      stiefelMatrixSet n (Fin 0) = {0} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨V, _, hV⟩ ↦ by rw [← hV]; simp, fun hx ↦ ?_⟩
    obtain ⟨V, hV⟩ := hne
    exact ⟨V, hV, by rw [hx]; simp⟩
  rw [himg, csSup_singleton]

/-- Any Rayleigh–Stiefel maximizer of $B - \rho W$ attains `Matrix.dinkelbachVal B W k ρ`. -/
theorem IsRayleighStiefelMax.trace_eq_dinkelbachVal [Fintype n] {B W : Matrix n n ℝ} {k : ℕ}
    {ρ : ℝ} {V : Matrix n (Fin k) ℝ} (h : IsRayleighStiefelMax (B - ρ • W) V) :
    (Vᵀ * (B - ρ • W) * V).trace = dinkelbachVal B W k ρ := by
  have hgr : IsGreatest ((fun U : Matrix n (Fin k) ℝ ↦ (Uᵀ * (B - ρ • W) * U).trace) ''
      stiefelMatrixSet n (Fin k)) ((Vᵀ * (B - ρ • W) * V).trace) :=
    ⟨⟨V, h.1, rfl⟩, by rintro _ ⟨U, hU, rfl⟩; exact h.2 hU⟩
  exact hgr.csSup_eq.symm

/-- Every Stiefel matrix $V \in \mathcal{S}_{n, k}$ satisfies
$\mathrm{tr}(V^\top (B - \rho W) V) \le f(\rho)$. -/
theorem trace_sub_smul_le_dinkelbachVal [Fintype n] (B W : Matrix n n ℝ) {k : ℕ} (ρ : ℝ)
    {V : Matrix n (Fin k) ℝ} (hV : V ∈ stiefelMatrixSet n (Fin k)) :
    (Vᵀ * (B - ρ • W) * V).trace ≤ dinkelbachVal B W k ρ := by
  obtain ⟨X, hX⟩ := exists_isRayleighStiefelMax_of_card_le (p := Fin k) hV.card_le (B - ρ • W)
  rw [← hX.trace_eq_dinkelbachVal]
  exact hX.trace_le hV

end CoreDefs

/-! ### 2. Ky Fan Spectral Bounds, `dinkelbachVal` Formula, and Denominator Positivity -/

section KyFanAndDenominator

variable {n : Type*} [Fintype n]

/-- **Ky Fan upper trace inequality on the Stiefel manifold**: for a real symmetric matrix $H$
and any $V \in \mathcal{S}_{n, k}$ with $k \le |n|$,
$\mathrm{tr}(V^\top H V) \le \sum_{i = 0}^{k - 1} \lambda_i(H)$. -/
theorem trace_transpose_mul_le_sum_eigenvalues₀_top [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) {V : Matrix n (Fin k) ℝ}
    (hV : V ∈ stiefelMatrixSet n (Fin k)) :
    (Vᵀ * H * V).trace ≤ ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk i) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  have hkf := hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace
    (orthonormal_cols_of_mem_stiefel hV)
  rw [trace_transpose_mul_eq_sum_inner_cols]
  simp only [Fintype.card_fin] at hkf
  rw [filter_val_lt_eq_map_castLE hk, Finset.sum_map] at hkf
  simpa only [RCLike.re_to_real, Fin.castLEEmb_apply, IsHermitian.eigenvalues₀] using hkf

/-- Attainment of the Ky Fan upper bound by the matrix of $k$ leading orthonormal eigenvectors. -/
theorem exists_stiefel_trace_eq_sum_eigenvalues₀_top [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) :
    ∃ V : Matrix n (Fin k) ℝ, V ∈ stiefelMatrixSet n (Fin k) ∧
      (Vᵀ * H * V).trace = ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk i) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  refine ⟨topEigMat hH hk, topEigMat_mem_stiefel hH hk, ?_⟩
  rw [trace_transpose_mul_eq_sum_inner_cols]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : WithLp.toLp 2 ((topEigMat hH hk).col i) = b (Fin.castLE hk i) := by
    ext a; simp [topEigMat, b]
  rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hk i),
    inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one]
  simp [IsHermitian.eigenvalues₀]

/-- Every Rayleigh–Stiefel maximizer of a real symmetric matrix $H$ attains the Ky Fan sum of the
$k$ largest eigenvalues of $H$. -/
theorem IsRayleighStiefelMax.trace_eq_sum_eigenvalues₀_top [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) {V : Matrix n (Fin k) ℝ}
    (hV : IsRayleighStiefelMax H V) :
    (Vᵀ * H * V).trace = ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk i) := by
  obtain ⟨V₀, hV₀, htr₀⟩ := exists_stiefel_trace_eq_sum_eigenvalues₀_top hH hk
  exact le_antisymm (trace_transpose_mul_le_sum_eigenvalues₀_top hH hk hV.1)
    (htr₀ ▸ hV.trace_le hV₀)

/-- **Ky Fan lower trace inequality on the Stiefel manifold**: for a real symmetric matrix $W$
and any $V \in \mathcal{S}_{n, k}$ with $k \le |n|$,
$\sum_{i = 0}^{k - 1} \lambda_{|n| - k + i}(W) \le \mathrm{tr}(V^\top W V)$. -/
theorem sum_eigenvalues₀_bottom_le_trace_transpose_mul [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) {V : Matrix n (Fin k) ℝ}
    (hV : V ∈ stiefelMatrixSet n (Fin k)) :
    ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ ≤
      (Vᵀ * W * V).trace := by
  have htop := trace_transpose_mul_le_sum_eigenvalues₀_top hW.neg hk hV
  have hlhs : (Vᵀ * (-W) * V).trace = -(Vᵀ * W * V).trace := by
    rw [Matrix.mul_neg, Matrix.neg_mul, trace_neg]
  have hrhs : ∑ i : Fin k, hW.neg.eigenvalues₀ (Fin.castLE hk i) =
      -∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ := by
    rw [← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Fin.revPerm_apply, hW.eigenvalues₀_neg]
    congr 2
    ext
    simp only [Fin.val_rev, Fin.val_castLE]
    omega
  linarith

/-- Spectral characterization of `Matrix.dinkelbachVal`: for symmetric $B, W$ and $k \le |n|$,
$f(\rho) = \sum_{i = 0}^{k - 1} \lambda_i(B - \rho W)$. -/
theorem dinkelbachVal_eq_sum_top_eigenvalues₀ [DecidableEq n] {B W : Matrix n n ℝ}
    (hB : B.IsHermitian) (hW : W.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) (ρ : ℝ) :
    dinkelbachVal B W k ρ =
      ∑ i : Fin k, (hB.sub (hW.smul (IsSelfAdjoint.all ρ))).eigenvalues₀ (Fin.castLE hk i) := by
  obtain ⟨V, hV⟩ :=
    exists_isRayleighStiefelMax_of_card_le (p := Fin k) (by simpa using hk) (B - ρ • W)
  rw [← hV.trace_eq_dinkelbachVal,
    hV.trace_eq_sum_eigenvalues₀_top (hB.sub (hW.smul (IsSelfAdjoint.all ρ))) hk]

/-- If $W \succeq 0$ satisfies $1 \le k \le |n|$ and $\mathrm{rank}(W) \ge |n| - k + 1$, then
the sum of the $k$ smallest eigenvalues of $W$ is strictly positive. -/
theorem sum_bottom_eigenvalues₀_pos_of_rank_ge [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosSemidef) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card n)
    (hrank : Fintype.card n - k + 1 ≤ W.rank) :
    0 < ∑ i : Fin k, hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ := by
  let i₀ : Fin k := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk1⟩
  let j₀ : Fin (Fintype.card n) := ⟨Fintype.card n - k + i₀.val, by omega⟩
  have hj₀_pos : 0 < hW.isHermitian.eigenvalues₀ j₀ := by
    by_contra hle
    have hzero : hW.isHermitian.eigenvalues₀ j₀ = 0 :=
      le_antisymm (not_lt.mp hle) (hW.eigenvalues₀_nonneg j₀)
    have htail : ∀ j : Fin (Fintype.card n), Fintype.card n - k ≤ (j : ℕ) →
        hW.isHermitian.eigenvalues₀ j = 0 := fun j hj ↦
      le_antisymm
        ((hW.isHermitian.eigenvalues₀_antitone
            (Fin.mk_le_mk.mpr (by simpa [j₀, i₀] using hj))).trans hzero.le)
        (hW.eigenvalues₀_nonneg j)
    have hrank_le : W.rank ≤ Fintype.card n - k :=
      (hW.rank_le_iff_eigenvalues₀_eq_zero (Fintype.card n - k)).mpr htail
    omega
  exact lt_of_lt_of_le hj₀_pos
    (Finset.single_le_sum
      (f := fun i : Fin k ↦ hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩)
      (fun i _ ↦ hW.eigenvalues₀_nonneg _) (Finset.mem_univ i₀))

/-- If $W \succeq 0$ satisfies $1 \le k \le |n|$ and $\mathrm{rank}(W) \ge |n| - k + 1$, then
$\mathrm{tr}(V^\top W V) > 0$ for every $V \in \mathcal{S}_{n, k}$. -/
theorem trace_transpose_mul_pos_of_rank_ge {W : Matrix n n ℝ} (hW : W.PosSemidef)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card n) (hrank : Fintype.card n - k + 1 ≤ W.rank)
    {V : Matrix n (Fin k) ℝ} (hV : V ∈ stiefelMatrixSet n (Fin k)) :
    0 < (Vᵀ * W * V).trace := by
  classical
  exact lt_of_lt_of_le (sum_bottom_eigenvalues₀_pos_of_rank_ge hW hk1 hk hrank)
    (sum_eigenvalues₀_bottom_le_trace_transpose_mul hW.isHermitian hk hV)

/-- If $W \succ 0$ and $1 \le k$, then $\mathrm{tr}(V^\top W V) > 0$ for every
$V \in \mathcal{S}_{n, k}$. -/
theorem trace_transpose_mul_pos_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef)
    {k : ℕ} (hk1 : 1 ≤ k) {V : Matrix n (Fin k) ℝ} (hV : V ∈ stiefelMatrixSet n (Fin k)) :
    0 < (Vᵀ * W * V).trace := by
  have htr : (Vᵀ * W * V).trace = ∑ j : Fin k, star (V.col j) ⬝ᵥ (W *ᵥ V.col j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.col_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htr]
  have : Nonempty (Fin k) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk1⟩⟩
  refine Finset.sum_pos (fun j _ ↦ hW.dotProduct_mulVec_pos fun hzero ↦ ?_) Finset.univ_nonempty
  have hunit := congr_fun (congr_fun (isOrthonormalCols_iff.mp hV) j) j
  have hcol0 : ∀ a : n, V a j = 0 := fun a ↦ congr_fun hzero a
  simp [Matrix.mul_apply, hcol0] at hunit

end KyFanAndDenominator

/-! ### 3. Compactness and Existence of Trace-Ratio Maximizers -/

section Existence

variable {n : Type*} [Fintype n]

/-- **Existence of trace-ratio maximizers under positive denominator**: whenever $k \le |n|$ and
$\mathrm{tr}(V^\top W V) > 0$ for all $V \in \mathcal{S}_{n, k}$, `Matrix.traceRatio B W` attains
its global maximum on `Matrix.stiefelMatrixSet n (Fin k)`. -/
theorem exists_isTraceRatioMax_of_forall_pos {B W : Matrix n n ℝ} {k : ℕ}
    (hk : k ≤ Fintype.card n)
    (hWpos : ∀ V ∈ stiefelMatrixSet n (Fin k), 0 < (Vᵀ * W * V).trace) :
    ∃ V : Matrix n (Fin k) ℝ, IsTraceRatioMax B W V := by
  have hnum : Continuous (fun V : Matrix n (Fin k) ℝ ↦ (Vᵀ * B * V).trace) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_trace
  have hden : Continuous (fun V : Matrix n (Fin k) ℝ ↦ (Vᵀ * W * V).trace) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_trace
  have hcont : ContinuousOn (traceRatio B W) (stiefelMatrixSet n (Fin k)) :=
    hnum.continuousOn.div hden.continuousOn fun V hV ↦ (hWpos V hV).ne'
  have hne : (stiefelMatrixSet n (Fin k)).Nonempty :=
    (stiefelMatrixSet_nonempty_iff n (Fin k)).mpr (by simpa using hk)
  obtain ⟨V, hV, hmax⟩ := (isCompact_stiefelMatrixSet n (Fin k)).exists_isMaxOn hne hcont
  exact ⟨V, hV, hmax⟩

/-- **Existence of trace-ratio maximizers under the rank condition**: if $W \succeq 0$,
$1 \le k \le |n|$, and $\mathrm{rank}(W) \ge |n| - k + 1$, then a trace-ratio maximizer exists. -/
theorem exists_isTraceRatioMax_of_rank_ge (B : Matrix n n ℝ) {W : Matrix n n ℝ}
    (hW : W.PosSemidef) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card n)
    (hrank : Fintype.card n - k + 1 ≤ W.rank) :
    ∃ V : Matrix n (Fin k) ℝ, IsTraceRatioMax B W V :=
  exists_isTraceRatioMax_of_forall_pos hk fun _ hV ↦
    trace_transpose_mul_pos_of_rank_ge hW hk1 hk hrank hV

/-- **Existence of trace-ratio maximizers for positive-definite denominator**: if $W \succ 0$ and
$1 \le k \le |n|$, then a trace-ratio maximizer exists. -/
theorem exists_isTraceRatioMax_of_posDef (B : Matrix n n ℝ) {W : Matrix n n ℝ}
    (hW : W.PosDef) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card n) :
    ∃ V : Matrix n (Fin k) ℝ, IsTraceRatioMax B W V :=
  exists_isTraceRatioMax_of_forall_pos hk fun _ hV ↦
    trace_transpose_mul_pos_of_posDef hW hk1 hV

end Existence

/-! ### 4. Dinkelbach Characterization, Regularity, and Spectral-Gap Uniqueness -/

section DinkelbachAndUniqueness

variable {n m : Type*} [Fintype n]

/-- **Dinkelbach reduction**: when $\mathrm{tr}(U^\top W U) > 0$ on $\mathcal{S}_{n, m}$,
$V$ maximizes the trace ratio $(B, W)$ if and only if $V$ is a Rayleigh–Stiefel maximizer of
$B - \rho(V) W$. -/
theorem isTraceRatioMax_iff_isRayleighStiefelMax [Fintype m] [DecidableEq m]
    {B W : Matrix n n ℝ} {V : Matrix n m ℝ}
    (hWpos : ∀ U ∈ stiefelMatrixSet n m, 0 < (Uᵀ * W * U).trace) :
    IsTraceRatioMax B W V ↔ IsRayleighStiefelMax (B - traceRatio B W V • W) V := by
  have hzero : ∀ (hV : V ∈ stiefelMatrixSet n m),
      (Vᵀ * (B - traceRatio B W V • W) * V).trace = 0 := fun hV ↦ by
    rw [trace_sub_smul_eq, traceRatio_def, div_mul_cancel₀ _ (hWpos V hV).ne', sub_self]
  have hstep : ∀ (hV : V ∈ stiefelMatrixSet n m) (U : Matrix n m ℝ)
      (hU : U ∈ stiefelMatrixSet n m),
      traceRatio B W U ≤ traceRatio B W V ↔
        (Uᵀ * (B - traceRatio B W V • W) * U).trace ≤
          (Vᵀ * (B - traceRatio B W V • W) * V).trace := fun hV U hU ↦ by
    rw [hzero hV, trace_sub_smul_eq, sub_nonpos, traceRatio_def, div_le_iff₀ (hWpos U hU)]
  exact ⟨fun h ↦ ⟨h.1, fun U hU ↦ (hstep h.1 U hU).mp (h.2 hU)⟩,
    fun h ↦ ⟨h.1, fun U hU ↦ (hstep h.1 U hU).mpr (h.2 hU)⟩⟩

/-- **Dinkelbach root characterization**: for $V \in \mathcal{S}_{n, k}$ under positive
denominator, $V$ is a trace-ratio maximizer if and only if $f(\rho(V)) = 0$. -/
theorem isTraceRatioMax_iff_dinkelbachVal_eq_zero {B W : Matrix n n ℝ} {k : ℕ}
    {V : Matrix n (Fin k) ℝ} (hV : V ∈ stiefelMatrixSet n (Fin k))
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace) :
    IsTraceRatioMax B W V ↔ dinkelbachVal B W k (traceRatio B W V) = 0 := by
  have hzero : (Vᵀ * (B - traceRatio B W V • W) * V).trace = 0 := by
    rw [trace_sub_smul_eq, traceRatio_def, div_mul_cancel₀ _ (hWpos V hV).ne', sub_self]
  rw [isTraceRatioMax_iff_isRayleighStiefelMax hWpos]
  refine ⟨fun hR ↦ by rw [← hR.trace_eq_dinkelbachVal, hzero], fun hd ↦ ⟨hV, fun U hU ↦ ?_⟩⟩
  change (Uᵀ * (B - traceRatio B W V • W) * U).trace ≤
    (Vᵀ * (B - traceRatio B W V • W) * V).trace
  rw [hzero, ← hd]
  exact trace_sub_smul_le_dinkelbachVal B W (traceRatio B W V) hU

/-- **Strict monotonicity of `Matrix.dinkelbachVal`**: when $k \le |n|$ and
$\mathrm{tr}(U^\top W U) > 0$ on $\mathcal{S}_{n, k}$, $\rho \mapsto f(\rho)$ is strictly
decreasing. -/
theorem dinkelbachVal_strictAnti {B W : Matrix n n ℝ} {k : ℕ} (hk : k ≤ Fintype.card n)
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace) :
    StrictAnti (dinkelbachVal B W k) := by
  intro ρ₁ ρ₂ hlt
  obtain ⟨V₂, hV₂⟩ :=
    exists_isRayleighStiefelMax_of_card_le (p := Fin k) (by simpa using hk) (B - ρ₂ • W)
  have hpos : 0 < (V₂ᵀ * W * V₂).trace := hWpos V₂ hV₂.1
  calc dinkelbachVal B W k ρ₂
      = (V₂ᵀ * (B - ρ₂ • W) * V₂).trace := hV₂.trace_eq_dinkelbachVal.symm
    _ = (V₂ᵀ * B * V₂).trace - ρ₂ * (V₂ᵀ * W * V₂).trace := trace_sub_smul_eq B W ρ₂ V₂
    _ < (V₂ᵀ * B * V₂).trace - ρ₁ * (V₂ᵀ * W * V₂).trace := by nlinarith
    _ = (V₂ᵀ * (B - ρ₁ • W) * V₂).trace := (trace_sub_smul_eq B W ρ₁ V₂).symm
    _ ≤ dinkelbachVal B W k ρ₁ := trace_sub_smul_le_dinkelbachVal B W ρ₁ hV₂.1

/-- **Global Lipschitz continuity of `Matrix.dinkelbachVal`**: $f$ is Lipschitz with constant
$k \|W\|_{2 \to 2}$ for arbitrary matrices $B, W \in \mathbb{R}^{n \times n}$. -/
theorem lipschitzWith_dinkelbachVal [DecidableEq n] (B W : Matrix n n ℝ) (k : ℕ) :
    LipschitzWith ⟨(k : ℝ) * spectralNorm W, mul_nonneg (Nat.cast_nonneg k) (spectralNorm_nonneg W)⟩
      (dinkelbachVal B W k) := by
  refine LipschitzWith.of_dist_le_mul fun ρ₁ ρ₂ ↦ ?_
  by_cases hk : k ≤ Fintype.card n
  · have hstep : ∀ a b : ℝ,
        dinkelbachVal B W k a - dinkelbachVal B W k b ≤
          (k : ℝ) * spectralNorm W * |a - b| := fun a b ↦ by
      obtain ⟨V, hV⟩ :=
        exists_isRayleighStiefelMax_of_card_le (p := Fin k) (by simpa using hk) (B - a • W)
      have hle : dinkelbachVal B W k a - dinkelbachVal B W k b ≤
          (b - a) * (Vᵀ * W * V).trace := by
        have h1 := hV.trace_eq_dinkelbachVal
        have h2 := trace_sub_smul_le_dinkelbachVal B W b hV.1
        rw [trace_sub_smul_eq] at h1 h2
        linarith
      have htr : |(Vᵀ * W * V).trace| ≤ (k : ℝ) * spectralNorm W := by
        simpa only [Fintype.card_fin] using abs_trace_transpose_mul_le_card_mul_spectralNorm W hV.1
      have hprod : (b - a) * (Vᵀ * W * V).trace ≤ (k : ℝ) * spectralNorm W * |a - b| := by
        calc (b - a) * (Vᵀ * W * V).trace
            ≤ |(b - a) * (Vᵀ * W * V).trace| := le_abs_self _
          _ = |a - b| * |(Vᵀ * W * V).trace| := by rw [abs_mul, abs_sub_comm]
          _ ≤ |a - b| * ((k : ℝ) * spectralNorm W) :=
              mul_le_mul_of_nonneg_left htr (abs_nonneg _)
          _ = (k : ℝ) * spectralNorm W * |a - b| := mul_comm _ _
      exact hle.trans hprod
    rw [Real.dist_eq, Real.dist_eq]
    change |dinkelbachVal B W k ρ₁ - dinkelbachVal B W k ρ₂| ≤
      (k : ℝ) * spectralNorm W * |ρ₁ - ρ₂|
    rw [abs_le]
    have h21 := hstep ρ₂ ρ₁
    rw [abs_sub_comm] at h21
    exact ⟨by linarith, hstep ρ₁ ρ₂⟩
  · have hempty : stiefelMatrixSet n (Fin k) = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      hk (by simpa using (stiefelMatrixSet_nonempty_iff n (Fin k)).mp hne)
    simp only [dinkelbachVal_def, hempty, Set.image_empty, Real.sSup_empty, dist_self]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (spectralNorm_nonneg W)) dist_nonneg

/-- `Matrix.dinkelbachVal B W k` is continuous on $\mathbb{R}$. -/
theorem continuous_dinkelbachVal (B W : Matrix n n ℝ) (k : ℕ) :
    Continuous (dinkelbachVal B W k) := by
  classical
  exact (lipschitzWith_dinkelbachVal B W k).continuous

/-- **Unique root characterization of `Matrix.traceRatioOpt`**: under $k \le |n|$ and positive
denominator, $f(\rho) = 0$ if and only if $\rho = \rho^*(B, W, k)$. -/
theorem dinkelbachVal_eq_zero_iff {B W : Matrix n n ℝ} {k : ℕ} (hk : k ≤ Fintype.card n)
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace) (ρ : ℝ) :
    dinkelbachVal B W k ρ = 0 ↔ ρ = traceRatioOpt B W k := by
  obtain ⟨V, hV⟩ := exists_isTraceRatioMax_of_forall_pos hk hWpos
  have hroot : dinkelbachVal B W k (traceRatioOpt B W k) = 0 := by
    rw [← hV.traceRatio_eq_traceRatioOpt]
    exact (isTraceRatioMax_iff_dinkelbachVal_eq_zero hV.1 hWpos).mp hV
  rw [← hroot]
  exact (dinkelbachVal_strictAnti hk hWpos).injective.eq_iff

private lemma exists_orth_mul_topEig_of_gap [DecidableEq n] {H : Matrix n n ℝ} (hH : H.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hgap : hH.eigenvalues₀ ⟨k, hk⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩)
    {V : Matrix n (Fin k) ℝ} (hV : IsRayleighStiefelMax H V) :
    ∃ Q ∈ stiefelMatrixSet (Fin k) (Fin k), V = topEigMat hH hk.le * Q := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let V₀ : Matrix n (Fin k) ℝ := topEigMat hH hk.le
  let w : Fin k → EuclideanSpace ℝ n := fun i ↦ WithLp.toLp 2 (V.col i)
  have hw : Orthonormal ℝ w := orthonormal_cols_of_mem_stiefel hV.1
  let c : Fin (Fintype.card n) → ℝ := fun j ↦ ∑ i : Fin k, ‖⟪b j, w i⟫_ℝ‖ ^ 2
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_le_one : ∀ j, c j ≤ 1 := fun j ↦ by
    have hb := hw.sum_inner_products_le (s := Finset.univ) (b j)
    simpa only [c, b.norm_eq_one, one_pow, norm_inner_symm] using hb
  have hc_sum : ∑ j : Fin (Fintype.card n), c j = (k : ℝ) := by
    simp only [c]
    rw [Finset.sum_comm]
    have hparse : ∀ i : Fin k, ∑ j : Fin (Fintype.card n), ‖⟪b j, w i⟫_ℝ‖ ^ 2 = 1 := fun i ↦ by
      simpa only [hw.1 i, one_pow] using b.sum_sq_norm_inner_right (w i)
    simp_rw [hparse]
    simp
  have htr_c : (Vᵀ * H * V).trace = ∑ j : Fin (Fintype.card n), hH.eigenvalues₀ j * c j := by
    rw [trace_transpose_mul_eq_sum_inner_cols]
    change ∑ i : Fin k, ⟪H.toEuclideanLin (w i), w i⟫_ℝ = _
    have hdiag : ∀ i : Fin k,
        ⟪H.toEuclideanLin (w i), w i⟫_ℝ =
          ∑ j : Fin (Fintype.card n), hH.eigenvalues₀ j * ‖⟪b j, w i⟫_ℝ‖ ^ 2 := fun i ↦ by
      simpa only [RCLike.re_to_real, OrthonormalBasis.repr_apply_apply, IsHermitian.eigenvalues₀, b]
        using hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace (w i)
    simp_rw [hdiag, c, Finset.mul_sum]
    exact Finset.sum_comm
  let S : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun j ↦ (j : ℕ) < k
  let T : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun j ↦ ¬ ((j : ℕ) < k)
  have htop_sum : ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk.le i) =
      ∑ j ∈ S, hH.eigenvalues₀ j := by
    rw [show S = Finset.univ.map (Fin.castLEEmb hk.le) from filter_val_lt_eq_map_castLE hk.le,
      Finset.sum_map]
    rfl
  have htr_eq : ∑ j : Fin (Fintype.card n), hH.eigenvalues₀ j * c j =
      ∑ j ∈ S, hH.eigenvalues₀ j := by
    rw [← htr_c, ← htop_sum, hV.trace_eq_sum_eigenvalues₀_top hH hk.le]
  have hS_card : S.card = k := by
    rw [show S = Finset.univ.map (Fin.castLEEmb hk.le) from filter_val_lt_eq_map_castLE hk.le,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsplit_c : ∑ j ∈ S, c j + ∑ j ∈ T, c j = (k : ℝ) := by
    rw [← hc_sum]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < k) c
  have hmass_bal : ∑ j ∈ S, (1 - c j) = ∑ j ∈ T, c j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
    linarith
  have hsplit_tr : ∑ j ∈ S, hH.eigenvalues₀ j * c j + ∑ j ∈ T, hH.eigenvalues₀ j * c j =
      ∑ j ∈ S, hH.eigenvalues₀ j := by
    rw [← htr_eq]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < k) (fun j ↦ hH.eigenvalues₀ j * c j)
  let μ : ℝ := hH.eigenvalues₀ ⟨k - 1, by omega⟩
  have hgap_sum :
      ∑ j ∈ S, (hH.eigenvalues₀ j - μ) * (1 - c j) +
        ∑ j ∈ T, (μ - hH.eigenvalues₀ j) * c j = 0 := by
    have h1 : ∑ j ∈ S, (hH.eigenvalues₀ j - μ) * (1 - c j) =
        ∑ j ∈ S, hH.eigenvalues₀ j - ∑ j ∈ S, hH.eigenvalues₀ j * c j -
          μ * ∑ j ∈ S, (1 - c j) := by
      calc ∑ j ∈ S, (hH.eigenvalues₀ j - μ) * (1 - c j)
          = ∑ j ∈ S, (hH.eigenvalues₀ j - hH.eigenvalues₀ j * c j - μ * (1 - c j)) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j ∈ S, hH.eigenvalues₀ j - ∑ j ∈ S, hH.eigenvalues₀ j * c j -
              μ * ∑ j ∈ S, (1 - c j) := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ j ∈ T, (μ - hH.eigenvalues₀ j) * c j =
        μ * ∑ j ∈ T, c j - ∑ j ∈ T, hH.eigenvalues₀ j * c j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, hmass_bal]
    linarith [hsplit_tr]
  have hS_nonneg : 0 ≤ ∑ j ∈ S, (hH.eigenvalues₀ j - μ) * (1 - c j) :=
    Finset.sum_nonneg fun j hj ↦ by
      have hjlt : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
      have hlam : μ ≤ hH.eigenvalues₀ j :=
        hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      exact mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr (hc_le_one j))
  have hT_term_nonneg : ∀ j ∈ T, 0 ≤ (μ - hH.eigenvalues₀ j) * c j := fun j hj ↦ by
    have hjge : k ≤ (j : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
    have hlam : hH.eigenvalues₀ j < μ :=
      lt_of_le_of_lt (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hjge)) hgap
    exact mul_nonneg (sub_nonneg.mpr hlam.le) (hc_nonneg j)
  have hT_zero : ∑ j ∈ T, (μ - hH.eigenvalues₀ j) * c j = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hT_term_nonneg)
  have hinner_zero : ∀ j : Fin (Fintype.card n), k ≤ (j : ℕ) → ∀ i : Fin k, ⟪b j, w i⟫_ℝ = 0 := by
    intro j hj i
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.not_lt.mpr hj⟩
    have hterm0 : (μ - hH.eigenvalues₀ j) * c j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hT_term_nonneg).mp hT_zero j hjT
    have hlam_pos : 0 < μ - hH.eigenvalues₀ j :=
      sub_pos.mpr (lt_of_le_of_lt (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj)) hgap)
    have hcj : c j = 0 := (mul_eq_zero.mp hterm0).resolve_left hlam_pos.ne'
    have hsq0 : ‖⟪b j, w i⟫_ℝ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hcj i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let Q : Matrix (Fin k) (Fin k) ℝ := V₀ᵀ * V
  have hV_eq : V = V₀ * Q := by
    ext a i
    have hrepr := b.sum_repr' (w i)
    have hsum_top :
        ∑ r : Fin k, ⟪b (Fin.castLE hk.le r), w i⟫_ℝ • b (Fin.castLE hk.le r) = w i := by
      conv_rhs => rw [← hrepr]
      calc ∑ r : Fin k, ⟪b (Fin.castLE hk.le r), w i⟫_ℝ • b (Fin.castLE hk.le r)
          = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk.le), ⟪b j, w i⟫_ℝ • b j := by
              rw [Finset.sum_map]; rfl
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < k),
              ⟪b j, w i⟫_ℝ • b j := by rw [← filter_val_lt_eq_map_castLE hk.le]
        _ = ∑ j : Fin (Fintype.card n), ⟪b j, w i⟫_ℝ • b j := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
              have hjge : k ≤ (j : ℕ) := Nat.le_of_not_lt (by simpa using hj)
              rw [hinner_zero j hjge i, zero_smul]
    have ha := congrArg (fun x : EuclideanSpace ℝ n ↦ x.ofLp a) hsum_top
    have hQ_apply : ∀ r : Fin k, Q r i = ⟪b (Fin.castLE hk.le r), w i⟫_ℝ := fun r ↦ by
      simp only [Q, V₀, topEigMat, w, b, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.col_apply, mul_comm]
    simpa only [w, V₀, topEigMat, b, Matrix.mul_apply, Matrix.of_apply, Matrix.col_apply, hQ_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using ha.symm
  have hQ_stiefel : Q ∈ stiefelMatrixSet (Fin k) (Fin k) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    calc Qᵀ * Q = Qᵀ * (V₀ᵀ * V₀) * Q := by
            rw [isOrthonormalCols_iff.mp (topEigMat_mem_stiefel hH hk.le), Matrix.mul_one]
      _ = (V₀ * Q)ᵀ * (V₀ * Q) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [← hV_eq]
      _ = 1 := isOrthonormalCols_iff.mp hV.1
  exact ⟨Q, hQ_stiefel, hV_eq⟩

/-- **Top-$k$ eigenspace identification under a spectral gap**: if $H$ is real symmetric with
$1 \le k < |n|$ and $\lambda_k(H) < \lambda_{k - 1}(H)$, then the column space of any
Rayleigh–Stiefel maximizer $V \in \mathcal{S}_{n, k}$ equals the top-$k$ spectral subspace
$\bigsqcup_{\mu \ge \lambda_{k - 1}(H)} \ker(H - \mu I)$. -/
theorem isRayleighStiefelMax_eq_topEigenspace_of_gap [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hgap : hH.eigenvalues₀ ⟨k, hk⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩)
    {V : Matrix n (Fin k) ℝ} (hV : IsRayleighStiefelMax H V) :
    LinearMap.range V.toEuclideanLin =
      ⨆ (μ : ℝ) (_ : hH.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ μ),
        Module.End.eigenspace H.toEuclideanLin μ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let V₀ : Matrix n (Fin k) ℝ := topEigMat hH hk.le
  obtain ⟨Q, hQ, hVQ⟩ := exists_orth_mul_topEig_of_gap hH hk1 hk hgap hV
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp (isOrthonormalCols_iff.mp hQ)
  have hV₀_eq : V₀ = V * Qᵀ := by rw [hVQ, Matrix.mul_assoc, hQQt, Matrix.mul_one]
  have hrange_eq : LinearMap.range V.toEuclideanLin = LinearMap.range V₀.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨Q.toEuclideanLin x, ?_⟩
      ext a
      simpa only [hVQ, toEuclideanLin, toLpLin_apply] using congrFun (mulVec_mulVec x.ofLp V₀ Q) a
    · rintro _ ⟨x, rfl⟩
      refine ⟨Qᵀ.toEuclideanLin x, ?_⟩
      ext a
      simpa only [hV₀_eq, toEuclideanLin, toLpLin_apply] using
        congrFun (mulVec_mulVec x.ofLp V Qᵀ) a
  have hV₀_apply : ∀ x : EuclideanSpace ℝ (Fin k),
      V₀.toEuclideanLin x = ∑ i : Fin k, x.ofLp i • b (Fin.castLE hk.le i) := fun x ↦ by
    ext a
    simp only [V₀, topEigMat, b, toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  rw [hrange_eq]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [hV₀_apply x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hμ : hH.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ hH.eigenvalues₀ (Fin.castLE hk.le i) :=
      hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by have := i.isLt; omega))
    refine Submodule.mem_iSup_of_mem (hH.eigenvalues₀ (Fin.castLE hk.le i))
      (Submodule.mem_iSup_of_mem hμ ?_)
    rw [Module.End.mem_eigenspace_iff]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hk.le i)
  · refine iSup₂_le fun μ hμ x hx ↦ ?_
    rw [Module.End.mem_eigenspace_iff] at hx
    have hrepr := b.sum_repr' x
    have hzero : ∀ j : Fin (Fintype.card n), k ≤ (j : ℕ) → ⟪b j, x⟫_ℝ = 0 := fun j hj ↦ by
      have hlam : hH.eigenvalues₀ j < μ :=
        lt_of_le_of_lt (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj)) (lt_of_lt_of_le hgap hμ)
      have heq : μ * ⟪b j, x⟫_ℝ = hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ := by
        calc μ * ⟪b j, x⟫_ℝ
            = ⟪b j, μ • x⟫_ℝ := (inner_smul_right (b j) x μ).symm
          _ = ⟪b j, H.toEuclideanLin x⟫_ℝ := by rw [hx]
          _ = ⟪H.toEuclideanLin (b j), x⟫_ℝ := (hT (b j) x).symm
          _ = ⟪hH.eigenvalues₀ j • b j, x⟫_ℝ := by
              rw [hT.apply_eigenvectorBasis finrank_euclideanSpace j]; rfl
          _ = hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ := inner_smul_left (b j) x _
      have hsub : (μ - hH.eigenvalues₀ j) * ⟪b j, x⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hlam).ne'
    let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ ⟪b (Fin.castLE hk.le i), x⟫_ℝ
    refine ⟨y, ?_⟩
    rw [hV₀_apply y]
    conv_rhs => rw [← hrepr]
    calc ∑ i : Fin k, y.ofLp i • b (Fin.castLE hk.le i)
        = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk.le), ⟪b j, x⟫_ℝ • b j := by
            rw [Finset.sum_map]; rfl
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < k),
            ⟪b j, x⟫_ℝ • b j := by rw [← filter_val_lt_eq_map_castLE hk.le]
      _ = ∑ j : Fin (Fintype.card n), ⟪b j, x⟫_ℝ • b j := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
            have hjge : k ≤ (j : ℕ) := Nat.le_of_not_lt (by simpa using hj)
            rw [hzero j hjge, zero_smul]

/-- **Projector uniqueness for Rayleigh–Stiefel maximizers under a spectral gap**: if $H$ is
real symmetric with $1 \le k < |n|$ and $\lambda_k(H) < \lambda_{k - 1}(H)$, then any two
Rayleigh–Stiefel maximizers $V_1, V_2 \in \mathcal{S}_{n, k}$ satisfy
$V_1 V_1^\top = V_2 V_2^\top$. -/
theorem orthonormalProjMat_eq_of_isRayleighStiefelMax_of_gap [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hgap : hH.eigenvalues₀ ⟨k, hk⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩)
    {V₁ V₂ : Matrix n (Fin k) ℝ} (hV₁ : IsRayleighStiefelMax H V₁)
    (hV₂ : IsRayleighStiefelMax H V₂) :
    orthonormalProjMat V₁ = orthonormalProjMat V₂ := by
  obtain ⟨Q₁, hQ₁, h1⟩ := exists_orth_mul_topEig_of_gap hH hk1 hk hgap hV₁
  obtain ⟨Q₂, hQ₂, h2⟩ := exists_orth_mul_topEig_of_gap hH hk1 hk hgap hV₂
  have hp1 := (orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul hV₁.1).mpr ⟨Q₁, hQ₁, h1⟩
  have hp2 := (orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul hV₂.1).mpr ⟨Q₂, hQ₂, h2⟩
  exact hp1.symm.trans hp2

/-- **Uniqueness up to right orthogonal multiplication for Rayleigh–Stiefel maximizers** under a
spectral gap $\lambda_k(H) < \lambda_{k - 1}(H)$. -/
theorem exists_orth_mul_of_isRayleighStiefelMax_of_gap [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hgap : hH.eigenvalues₀ ⟨k, hk⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩)
    {V₁ V₂ : Matrix n (Fin k) ℝ} (hV₁ : IsRayleighStiefelMax H V₁)
    (hV₂ : IsRayleighStiefelMax H V₂) :
    ∃ Q ∈ stiefelMatrixSet (Fin k) (Fin k), V₂ = V₁ * Q :=
  (orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul hV₂.1).mp
    (orthonormalProjMat_eq_of_isRayleighStiefelMax_of_gap hH hk1 hk hgap hV₁ hV₂)

/-- **Projector uniqueness for trace-ratio maximizers under a spectral gap**: if $B, W$ are real
symmetric with positive denominator on $\mathcal{S}_{n, k}$, $1 \le k < |n|$, and
$\lambda_k(B - \rho^* W) < \lambda_{k - 1}(B - \rho^* W)$, then any two trace-ratio maximizers
$V_1, V_2 \in \mathcal{S}_{n, k}$ share the same orthogonal projector
$V_1 V_1^\top = V_2 V_2^\top$. -/
theorem orthonormalProjMat_eq_of_isTraceRatioMax_of_gap [DecidableEq n] {B W : Matrix n n ℝ}
    (hB : B.IsHermitian) (hW : W.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace)
    (hgap : (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k, hk⟩ <
      (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k - 1, by omega⟩)
    {V₁ V₂ : Matrix n (Fin k) ℝ} (hV₁ : IsTraceRatioMax B W V₁) (hV₂ : IsTraceRatioMax B W V₂) :
    orthonormalProjMat V₁ = orthonormalProjMat V₂ := by
  have hR₁ : IsRayleighStiefelMax (B - traceRatioOpt B W k • W) V₁ := by
    rw [← hV₁.traceRatio_eq_traceRatioOpt]
    exact (isTraceRatioMax_iff_isRayleighStiefelMax hWpos).mp hV₁
  have hR₂ : IsRayleighStiefelMax (B - traceRatioOpt B W k • W) V₂ := by
    rw [← hV₂.traceRatio_eq_traceRatioOpt]
    exact (isTraceRatioMax_iff_isRayleighStiefelMax hWpos).mp hV₂
  exact orthonormalProjMat_eq_of_isRayleighStiefelMax_of_gap
    (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))) hk1 hk hgap hR₁ hR₂

/-- **Uniqueness up to right orthogonal multiplication for trace-ratio maximizers** under the
spectral gap $\lambda_k(B - \rho^* W) < \lambda_{k - 1}(B - \rho^* W)$. -/
theorem exists_orth_mul_of_isTraceRatioMax_of_gap [DecidableEq n] {B W : Matrix n n ℝ}
    (hB : B.IsHermitian) (hW : W.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace)
    (hgap : (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k, hk⟩ <
      (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k - 1, by omega⟩)
    {V₁ V₂ : Matrix n (Fin k) ℝ} (hV₁ : IsTraceRatioMax B W V₁) (hV₂ : IsTraceRatioMax B W V₂) :
    ∃ Q ∈ stiefelMatrixSet (Fin k) (Fin k), V₂ = V₁ * Q :=
  (orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul hV₂.1).mp
    (orthonormalProjMat_eq_of_isTraceRatioMax_of_gap hB hW hk1 hk hWpos hgap hV₁ hV₂)

end DinkelbachAndUniqueness

/-! ### 5. Global Convergence of the Trace-Ratio Iterative Algorithm -/

section TraceRatioIter

variable {n : Type*} [Fintype n]

/-- A sequence $V : \mathbb{N} \to \mathbb{R}^{n \times k}$ is a *trace-ratio (Dinkelbach)
iteration* for $(B, W)$ if $V_0 \in \mathcal{S}_{n, k}$ and each iterate $V_{t + 1}$ is a
Rayleigh–Stiefel maximizer of $B - \rho(V_t) W$. -/
def IsTraceRatioIter {k : ℕ} (B W : Matrix n n ℝ) (V : ℕ → Matrix n (Fin k) ℝ) : Prop :=
  V 0 ∈ stiefelMatrixSet n (Fin k) ∧
    ∀ t : ℕ, IsRayleighStiefelMax (B - traceRatio B W (V t) • W) (V (t + 1))

/-- Definitional expansion of `Matrix.IsTraceRatioIter`. -/
theorem isTraceRatioIter_def {k : ℕ} (B W : Matrix n n ℝ) (V : ℕ → Matrix n (Fin k) ℝ) :
    IsTraceRatioIter B W V ↔
      V 0 ∈ stiefelMatrixSet n (Fin k) ∧
        ∀ t : ℕ, IsRayleighStiefelMax (B - traceRatio B W (V t) • W) (V (t + 1)) := by rfl

/-- Characterization of `Matrix.IsTraceRatioIter`. -/
@[simp, grind =]
theorem isTraceRatioIter_iff {k : ℕ} (B W : Matrix n n ℝ) (V : ℕ → Matrix n (Fin k) ℝ) :
    IsTraceRatioIter B W V ↔
      V 0 ∈ stiefelMatrixSet n (Fin k) ∧
        ∀ t : ℕ, IsRayleighStiefelMax (B - traceRatio B W (V t) • W) (V (t + 1)) := by rfl

/-- Every iterate of a trace-ratio iteration lies on `Matrix.stiefelMatrixSet`. -/
theorem IsTraceRatioIter.mem_stiefelMatrixSet {k : ℕ} {B W : Matrix n n ℝ}
    {V : ℕ → Matrix n (Fin k) ℝ} (h : IsTraceRatioIter B W V) (t : ℕ) :
    V t ∈ stiefelMatrixSet n (Fin k) := by
  cases t with
  | zero => exact h.1
  | succ t => exact (h.2 t).1

/-- Exact step identity for the trace-ratio iteration:
$f(\rho(V_t)) = (\rho(V_{t + 1}) - \rho(V_t))\, \mathrm{tr}(V_{t + 1}^\top W V_{t + 1})$. -/
theorem IsTraceRatioIter.dinkelbachVal_eq {k : ℕ} {B W : Matrix n n ℝ}
    {V : ℕ → Matrix n (Fin k) ℝ} (h : IsTraceRatioIter B W V)
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace) (t : ℕ) :
    dinkelbachVal B W k (traceRatio B W (V t)) =
      (traceRatio B W (V (t + 1)) - traceRatio B W (V t)) *
        ((V (t + 1))ᵀ * W * V (t + 1)).trace := by
  have hden_ne : ((V (t + 1))ᵀ * W * V (t + 1)).trace ≠ 0 :=
    (hWpos (V (t + 1)) (h.mem_stiefelMatrixSet (t + 1))).ne'
  rw [← (h.2 t).trace_eq_dinkelbachVal, trace_sub_smul_eq, sub_mul, traceRatio_def B W (V (t + 1)),
    div_mul_cancel₀ _ hden_ne]

/-- **Monotonicity of the trace-ratio iteration**: under positive denominator on
$\mathcal{S}_{n, k}$, the objective values $\rho(V_t)$ are monotonically nondecreasing. -/
theorem IsTraceRatioIter.monotone_traceRatio {k : ℕ} {B W : Matrix n n ℝ}
    {V : ℕ → Matrix n (Fin k) ℝ} (h : IsTraceRatioIter B W V)
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace) :
    Monotone (fun t ↦ traceRatio B W (V t)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hVt := h.mem_stiefelMatrixSet t
  have hVt1 := h.mem_stiefelMatrixSet (t + 1)
  have hzero : ((V t)ᵀ * (B - traceRatio B W (V t) • W) * V t).trace = 0 := by
    rw [trace_sub_smul_eq, traceRatio_def, div_mul_cancel₀ _ (hWpos (V t) hVt).ne', sub_self]
  have hnonneg : 0 ≤ ((V (t + 1))ᵀ * (B - traceRatio B W (V t) • W) * V (t + 1)).trace :=
    hzero ▸ (h.2 t).trace_le hVt
  rw [trace_sub_smul_eq, sub_nonneg] at hnonneg
  rw [traceRatio_def B W (V (t + 1)), le_div_iff₀ (hWpos (V (t + 1)) hVt1)]
  exact hnonneg

/-- **Global convergence of the trace-ratio iterative algorithm**: whenever $k \le |n|$ and
$\mathrm{tr}(U^\top W U) > 0$ on $\mathcal{S}_{n, k}$, the objective values $\rho(V_t)$ of any
trace-ratio iteration converge to the global optimum $\rho^*(B, W, k)$. -/
theorem IsTraceRatioIter.tendsto_traceRatioOpt {k : ℕ} {B W : Matrix n n ℝ}
    {V : ℕ → Matrix n (Fin k) ℝ} (h : IsTraceRatioIter B W V)
    (hk : k ≤ Fintype.card n)
    (hWpos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace) :
    Filter.Tendsto (fun t ↦ traceRatio B W (V t)) Filter.atTop (nhds (traceRatioOpt B W k)) := by
  classical
  let ρ : ℕ → ℝ := fun t ↦ traceRatio B W (V t)
  have hmono : Monotone ρ := h.monotone_traceRatio hWpos
  have hex : ∃ U : Matrix n (Fin k) ℝ, IsTraceRatioMax B W U :=
    exists_isTraceRatioMax_of_forall_pos hk hWpos
  have hbdd : BddAbove (Set.range ρ) :=
    ⟨traceRatioOpt B W k, by
      rintro _ ⟨t, rfl⟩
      exact traceRatio_le_traceRatioOpt_of_exists hex (h.mem_stiefelMatrixSet t)⟩
  let L : ℝ := ⨆ t, ρ t
  have hlim : Filter.Tendsto ρ Filter.atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
  have hlim_succ : Filter.Tendsto (fun t ↦ ρ (t + 1)) Filter.atTop (nhds L) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff : Filter.Tendsto (fun t ↦ ρ (t + 1) - ρ t) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using hlim_succ.sub hlim
  have hupper : Filter.Tendsto (fun t ↦ (ρ (t + 1) - ρ t) * ((k : ℝ) * spectralNorm W))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hdiff.mul_const ((k : ℝ) * spectralNorm W)
  have hdf_zero : Filter.Tendsto (fun t ↦ dinkelbachVal B W k (ρ t)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun t ↦ ?_)
      (fun t ↦ ?_)
    · rw [h.dinkelbachVal_eq hWpos t]
      exact mul_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ t)))
        (hWpos (V (t + 1)) (h.mem_stiefelMatrixSet (t + 1))).le
    · rw [h.dinkelbachVal_eq hWpos t]
      have htr_le : ((V (t + 1))ᵀ * W * V (t + 1)).trace ≤ (k : ℝ) * spectralNorm W := by
        calc ((V (t + 1))ᵀ * W * V (t + 1)).trace
            ≤ |((V (t + 1))ᵀ * W * V (t + 1)).trace| := le_abs_self _
          _ ≤ (k : ℝ) * spectralNorm W := by
              simpa only [Fintype.card_fin] using
                abs_trace_transpose_mul_le_card_mul_spectralNorm W (h.mem_stiefelMatrixSet (t + 1))
      exact mul_le_mul_of_nonneg_left htr_le (sub_nonneg.mpr (hmono (Nat.le_succ t)))
  have hdf_L : Filter.Tendsto (fun t ↦ dinkelbachVal B W k (ρ t)) Filter.atTop
      (nhds (dinkelbachVal B W k L)) :=
    ((continuous_dinkelbachVal B W k).tendsto L).comp hlim
  have hL_root : dinkelbachVal B W k L = 0 := tendsto_nhds_unique hdf_L hdf_zero
  have hL_eq : L = traceRatioOpt B W k := (dinkelbachVal_eq_zero_iff hk hWpos L).mp hL_root
  simpa only [hL_eq] using hlim

end TraceRatioIter

/-! ### 6. Subspace Uniqueness and Numerator-Monotonicity Conjecture -/

section SubspaceUniquenessAndConjecture

/-- Predicate asserting that all $k$-dimensional trace-ratio maximizers of `(B, W)` span the same
subspace, i.e., share the same orthogonal projector $V V^\top$. -/
def HasUniqueTraceRatioSubspace {n : Type*} [Fintype n] (B W : Matrix n n ℝ) (k : ℕ) : Prop :=
  ∀ V₁ V₂ : Matrix n (Fin k) ℝ,
    IsTraceRatioMax B W V₁ → IsTraceRatioMax B W V₂ →
    orthonormalProjMat V₁ = orthonormalProjMat V₂

/-- Definitional unfolding of `Matrix.HasUniqueTraceRatioSubspace`. -/
theorem hasUniqueTraceRatioSubspace_def {n : Type*} [Fintype n] (B W : Matrix n n ℝ) (k : ℕ) :
    HasUniqueTraceRatioSubspace B W k ↔
      ∀ V₁ V₂ : Matrix n (Fin k) ℝ,
        IsTraceRatioMax B W V₁ → IsTraceRatioMax B W V₂ →
        orthonormalProjMat V₁ = orthonormalProjMat V₂ := by rfl

/-- Characterization of `Matrix.HasUniqueTraceRatioSubspace`. -/
@[simp, grind =]
theorem hasUniqueTraceRatioSubspace_iff {n : Type*} [Fintype n] (B W : Matrix n n ℝ) (k : ℕ) :
    HasUniqueTraceRatioSubspace B W k ↔
      ∀ V₁ V₂ : Matrix n (Fin k) ℝ,
        IsTraceRatioMax B W V₁ → IsTraceRatioMax B W V₂ →
        orthonormalProjMat V₁ = orthonormalProjMat V₂ := by rfl

/-- A strict spectral gap between the $k$-th and $(k + 1)$-st largest eigenvalues of
$B - \rho^*(B, W, k) W$ implies `Matrix.HasUniqueTraceRatioSubspace B W k`. -/
theorem hasUniqueTraceRatioSubspace_of_gap {n : Type*} [Fintype n] [DecidableEq n]
    {B W : Matrix n n ℝ} (hB : B.IsHermitian) (hW : W.PosDef) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hgap : (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k, hk⟩ <
      (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k - 1, by omega⟩) :
    HasUniqueTraceRatioSubspace B W k := fun _ _ hV₁ hV₂ ↦
  orthonormalProjMat_eq_of_isTraceRatioMax_of_gap hB hW.isHermitian hk1 hk
    (fun _ hU ↦ trace_transpose_mul_pos_of_posDef hW hk1 hU) hgap hV₁ hV₂

/-- At full dimension `k = Fintype.card n`, `Matrix.HasUniqueTraceRatioSubspace` holds
unconditionally because every orthonormal-column matrix `V : Matrix n (Fin (Fintype.card n)) ℝ`
satisfies `V * Vᵀ = 1`. -/
theorem hasUniqueTraceRatioSubspace_self {n : Type*} [Fintype n] (B W : Matrix n n ℝ) :
    HasUniqueTraceRatioSubspace B W (Fintype.card n) := fun V₁ V₂ hV₁ hV₂ ↦ by
  classical
  have hproj (V : Matrix n (Fin (Fintype.card n)) ℝ)
      (hV : V ∈ stiefelMatrixSet n (Fin (Fintype.card n))) : orthonormalProjMat V = 1 := by
    let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let U : Matrix n n ℝ := V.submatrix id e
    have hUtU : Uᵀ * U = 1 := by
      have hVtV := isOrthonormalCols_iff.mp hV
      ext a b
      have hab := congr_fun₂ hVtV (e a) (e b)
      simpa [U, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hab
    have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
    rw [orthonormalProjMat_def]
    ext a b
    have hab := congr_fun₂ hUUt a b
    simpa [U, Matrix.mul_apply, Fintype.sum_equiv e _ (fun j ↦ V a j * V b j) (fun _ ↦ rfl)]
      using hab
  rw [hproj V₁ hV₁.mem_stiefelMatrixSet, hproj V₂ hV₂.mem_stiefelMatrixSet]

/-- When `Matrix.HasUniqueTraceRatioSubspace B W k` holds, `tr(Vᵀ A V)` is independent of the
choice of trace-ratio maximizer `V` for any matrix `A`. -/
theorem trace_eq_of_hasUniqueTraceRatioSubspace {n : Type*} [Fintype n]
    {B W : Matrix n n ℝ} {k : ℕ} (hU : HasUniqueTraceRatioSubspace B W k)
    {V₁ V₂ : Matrix n (Fin k) ℝ} (hV₁ : IsTraceRatioMax B W V₁) (hV₂ : IsTraceRatioMax B W V₂)
    (A : Matrix n n ℝ) :
    (V₁ᵀ * A * V₁).trace = (V₂ᵀ * A * V₂).trace := by
  calc (V₁ᵀ * A * V₁).trace
      = (A * (V₁ * V₁ᵀ)).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm V₁ᵀ, Matrix.mul_assoc]
    _ = (A * orthonormalProjMat V₁).trace := rfl
    _ = (A * orthonormalProjMat V₂).trace := by rw [hU V₁ V₂ hV₁ hV₂]
    _ = (V₂ᵀ * A * V₂).trace := by
          rw [orthonormalProjMat_def, ← Matrix.mul_assoc, trace_mul_comm (A * V₂),
            ← Matrix.mul_assoc]

/-- **Trace-ratio numerator monotonicity conjecture** (Ferrandi, Kravchenko, Hochstenbach, and
Oliveira, 2022, Conjecture 1, with explicit subspace uniqueness): for every `1 ≤ k`, `k + 1 ≤ p`,
symmetric positive-semidefinite `B ∈ ℝ^{p × p}`, symmetric positive-definite `W ∈ ℝ^{p × p}`
having unique trace-ratio maximizer subspaces at dimensions `k` and `k + 1`, and trace-ratio
maximizers `V₁ ∈ ℝ^{p × k}` and `V₂ ∈ ℝ^{p × (k + 1)}`,
$$\mathrm{tr}(V_1^\top B V_1) \le \mathrm{tr}(V_2^\top B V_2).$$ -/
def TraceRatioNumeratorMonotoneConjecture : Prop :=
  ∀ (p k : ℕ), 1 ≤ k → k + 1 ≤ p →
    ∀ (B W : Matrix (Fin p) (Fin p) ℝ), B.PosSemidef → W.PosDef →
      HasUniqueTraceRatioSubspace B W k →
      HasUniqueTraceRatioSubspace B W (k + 1) →
      ∀ (V₁ : Matrix (Fin p) (Fin k) ℝ) (V₂ : Matrix (Fin p) (Fin (k + 1)) ℝ),
        IsTraceRatioMax B W V₁ → IsTraceRatioMax B W V₂ →
        (V₁ᵀ * B * V₁).trace ≤ (V₂ᵀ * B * V₂).trace

/-- Definitional unfolding of `Matrix.TraceRatioNumeratorMonotoneConjecture`. -/
theorem traceRatioNumeratorMonotoneConjecture_def :
    TraceRatioNumeratorMonotoneConjecture ↔
      ∀ (p k : ℕ), 1 ≤ k → k + 1 ≤ p →
        ∀ (B W : Matrix (Fin p) (Fin p) ℝ), B.PosSemidef → W.PosDef →
          HasUniqueTraceRatioSubspace B W k →
          HasUniqueTraceRatioSubspace B W (k + 1) →
          ∀ (V₁ : Matrix (Fin p) (Fin k) ℝ) (V₂ : Matrix (Fin p) (Fin (k + 1)) ℝ),
            IsTraceRatioMax B W V₁ → IsTraceRatioMax B W V₂ →
            (V₁ᵀ * B * V₁).trace ≤ (V₂ᵀ * B * V₂).trace := by rfl

end SubspaceUniquenessAndConjecture

/-! ### 7. Non-Degenerate Concrete Witnesses on `Fin 2` -/

section Witnesses

private def trBasisZero : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def trBasisOne : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

private lemma trBasisZero_mem_stiefel : trBasisZero ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j
  simp [trBasisZero, Matrix.mul_apply]

private lemma trBasisOne_mem_stiefel : trBasisOne ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j
  simp [trBasisOne, Matrix.mul_apply]

private lemma stiefel_fin2_fin1_sq_sum {U : Matrix (Fin 2) (Fin 1) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin 2) (Fin 1)) : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
  have h00 := congr_fun (congr_fun (isOrthonormalCols_iff.mp hU) 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00

private lemma trace_diag_fin2_fin1 (a b : ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ) :
    (Uᵀ * Matrix.diagonal ![a, b] * U).trace = a * U 0 0 ^ 2 + b * U 1 0 ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- Non-degenerate `Fin 2 × Fin 1` witness with non-scalar positive-definite denominator
$W = \mathrm{diag}(2, 1)$ and $B = \mathrm{diag}(4, 1)$: $e_0$ is a trace-ratio maximizer,
$e_1$ is not, $\rho^*(B, W, 1) = 2$, $f(2) = 0$, and every maximizer has the same projector
$P_U = P_{e_0}$. -/
theorem exists_isTraceRatioMax_and_not_fin_two :
    ∃ (B W : Matrix (Fin 2) (Fin 2) ℝ) (V₁ V₂ : Matrix (Fin 2) (Fin 1) ℝ),
      B.IsHermitian ∧ W.PosDef ∧ V₂ ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
        IsTraceRatioMax B W V₁ ∧ ¬ IsTraceRatioMax B W V₂ ∧
        traceRatioOpt B W 1 = 2 ∧ dinkelbachVal B W 1 2 = 0 ∧
        ∀ U : Matrix (Fin 2) (Fin 1) ℝ,
          IsTraceRatioMax B W U → orthonormalProjMat U = orthonormalProjMat V₁ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact diagonal_transpose _
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hWpos : ∀ U ∈ stiefelMatrixSet (Fin 2) (Fin 1), 0 < (Uᵀ * W * U).trace := fun _ hU ↦
    trace_transpose_mul_pos_of_posDef hW le_rfl hU
  have hρ₁ : traceRatio B W trBasisZero = 2 := by
    rw [traceRatio_def, trace_diag_fin2_fin1, trace_diag_fin2_fin1]
    simp [trBasisZero]; norm_num
  have hρ₂ : traceRatio B W trBasisOne = 1 := by
    rw [traceRatio_def, trace_diag_fin2_fin1, trace_diag_fin2_fin1]
    simp [trBasisOne]
  have hmax₁ : IsTraceRatioMax B W trBasisZero := by
    refine ⟨trBasisZero_mem_stiefel, fun U hU ↦ ?_⟩
    change traceRatio B W U ≤ traceRatio B W trBasisZero
    rw [hρ₁, traceRatio_def, div_le_iff₀ (hWpos U hU), trace_diag_fin2_fin1, trace_diag_fin2_fin1]
    nlinarith [sq_nonneg (U 1 0)]
  have hnot₂ : ¬ IsTraceRatioMax B W trBasisOne := fun h ↦ by
    linarith [h.traceRatio_le trBasisZero_mem_stiefel, hρ₁, hρ₂]
  have hopt : traceRatioOpt B W 1 = 2 := by rw [← hmax₁.traceRatio_eq_traceRatioOpt, hρ₁]
  have hdf : dinkelbachVal B W 1 2 = 0 := by
    rw [← hρ₁]
    exact (isTraceRatioMax_iff_dinkelbachVal_eq_zero trBasisZero_mem_stiefel hWpos).mp hmax₁
  have huniq : ∀ U : Matrix (Fin 2) (Fin 1) ℝ,
      IsTraceRatioMax B W U → orthonormalProjMat U = orthonormalProjMat trBasisZero := fun U hU ↦ by
    have hρU : traceRatio B W U = 2 := by rw [hU.traceRatio_eq_traceRatioOpt, hopt]
    have hden_pos : 0 < (Uᵀ * W * U).trace := hWpos U hU.1
    have heq : (Uᵀ * B * U).trace = 2 * (Uᵀ * W * U).trace := by
      rw [traceRatio_def] at hρU; exact (div_eq_iff hden_pos.ne').mp hρU
    rw [trace_diag_fin2_fin1, trace_diag_fin2_fin1] at heq
    have hu1 : U 1 0 = 0 := by nlinarith
    have hu0 : U 0 0 ^ 2 = 1 := by linarith [stiefel_fin2_fin1_sq_sum hU.1, sq_eq_zero_iff.mpr hu1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [orthonormalProjMat_def, trBasisZero, Matrix.mul_apply, hu1, ← sq, hu0]
  exact ⟨B, W, trBasisZero, trBasisOne, hB, hW, trBasisOne_mem_stiefel, hmax₁, hnot₂, hopt, hdf,
    huniq⟩

/-- Genuinely singular positive-semidefinite witness on `Fin 2 × Fin 2`: for
$B = \mathrm{diag}(3, 1)$ and rank-$1$ singular $W = \mathrm{diag}(1, 0)$, the rank threshold
$|n| - k + 1 = 1 \le \mathrm{rank}(W)$ holds while $W$ is not positive definite, with $I_2$ a
trace-ratio maximizer and $\rho^*(B, W, 2) = 4$. -/
theorem exists_singular_posSemidef_isTraceRatioMax_fin_two :
    ∃ (B W : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ),
      B.IsHermitian ∧ W.PosSemidef ∧ ¬ W.PosDef ∧ 1 ≤ W.rank ∧
        IsTraceRatioMax B W V ∧ traceRatioOpt B W 2 = 4 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact diagonal_transpose _
  have hW_psd : W.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hW_not_pd : ¬ W.PosDef := fun hpd ↦ by
    have h1 := (posDef_diagonal_iff.mp hpd) 1
    norm_num at h1
  have hW_rank : 1 ≤ W.rank := by
    classical
    rw [Matrix.rank_diagonal]
    have h0 : (0 : Fin 2) ∈ {i : Fin 2 | (![1, 0] : Fin 2 → ℝ) i ≠ 0} := by simp
    exact Fintype.card_pos_iff.mpr ⟨⟨0, h0⟩⟩
  have h1_stiefel : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stiefelMatrixSet (Fin 2) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, transpose_one, Matrix.one_mul]
  have hconst : ∀ U ∈ stiefelMatrixSet (Fin 2) (Fin 2), traceRatio B W U = 4 := fun U hU ↦ by
    have hBtr : (Uᵀ * B * U).trace = 4 := by
      have := trace_transpose_mul_mul_orth B (1 : Matrix (Fin 2) (Fin 2) ℝ) hU
      rw [Matrix.one_mul, transpose_one, Matrix.one_mul, Matrix.mul_one] at this
      rw [this, trace_diagonal, Fin.sum_univ_two]; norm_num
    have hWtr : (Uᵀ * W * U).trace = 1 := by
      have := trace_transpose_mul_mul_orth W (1 : Matrix (Fin 2) (Fin 2) ℝ) hU
      rw [Matrix.one_mul, transpose_one, Matrix.one_mul, Matrix.mul_one] at this
      rw [this, trace_diagonal, Fin.sum_univ_two]; norm_num
    rw [traceRatio_def, hBtr, hWtr, div_one]
  have hmax : IsTraceRatioMax B W (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨h1_stiefel, fun U hU ↦ by
      change traceRatio B W U ≤ traceRatio B W 1
      rw [hconst U hU, hconst 1 h1_stiefel]⟩
  have hopt : traceRatioOpt B W 2 = 4 := by
    rw [← hmax.traceRatio_eq_traceRatioOpt, hconst 1 h1_stiefel]
  exact ⟨B, W, 1, hB, hW_psd, hW_not_pd, hW_rank, hmax, hopt⟩

/-- Non-stationary trace-ratio iteration witness on `Fin 2 × Fin 1`: for $B = \mathrm{diag}(4, 1)$
and $W = \mathrm{diag}(2, 1)$, starting from $V_0 = e_1$ strictly increases the trace ratio from
$1$ to the optimum $2$ at step $1$ and converges to `Matrix.traceRatioOpt B W 1`. -/
theorem exists_isTraceRatioIter_strict_increase_fin_two :
    ∃ (B W : Matrix (Fin 2) (Fin 2) ℝ) (V : ℕ → Matrix (Fin 2) (Fin 1) ℝ),
      IsTraceRatioIter B W V ∧ traceRatio B W (V 0) < traceRatio B W (V 1) ∧
        Filter.Tendsto (fun t ↦ traceRatio B W (V t)) Filter.atTop
          (nhds (traceRatioOpt B W 1)) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let V : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ if t = 0 then trBasisOne else trBasisZero
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hWpos : ∀ U ∈ stiefelMatrixSet (Fin 2) (Fin 1), 0 < (Uᵀ * W * U).trace := fun _ hU ↦
    trace_transpose_mul_pos_of_posDef hW le_rfl hU
  have hρ0 : traceRatio B W trBasisOne = 1 := by
    rw [traceRatio_def, trace_diag_fin2_fin1, trace_diag_fin2_fin1]; simp [trBasisOne]
  have hρ1 : traceRatio B W trBasisZero = 2 := by
    rw [traceRatio_def, trace_diag_fin2_fin1, trace_diag_fin2_fin1]; simp [trBasisZero]; norm_num
  have hiter : IsTraceRatioIter B W V := by
    refine ⟨by simpa [V] using trBasisOne_mem_stiefel, fun t ↦ ?_⟩
    have hVt1 : V (t + 1) = trBasisZero := by simp [V]
    rw [hVt1]
    refine ⟨trBasisZero_mem_stiefel, fun U hU ↦ ?_⟩
    change (Uᵀ * (B - traceRatio B W (V t) • W) * U).trace ≤
      (trBasisZeroᵀ * (B - traceRatio B W (V t) • W) * trBasisZero).trace
    rw [trace_sub_smul_eq, trace_sub_smul_eq, trace_diag_fin2_fin1, trace_diag_fin2_fin1,
      trace_diag_fin2_fin1, trace_diag_fin2_fin1]
    have hunit := stiefel_fin2_fin1_sq_sum hU
    cases t with
    | zero =>
      have hv0 : traceRatio B W (V 0) = 1 := by simpa [V] using hρ0
      rw [hv0]; simp [trBasisZero]; nlinarith [sq_nonneg (U 1 0)]
    | succ t =>
      have hvs : traceRatio B W (V (t + 1)) = 2 := by simpa [V] using hρ1
      rw [hvs]; simp [trBasisZero]; nlinarith [sq_nonneg (U 1 0)]
  refine ⟨B, W, V, hiter, ?_, hiter.tendsto_traceRatioOpt (by decide) hWpos⟩
  simp [V, hρ0, hρ1]

end Witnesses

end Matrix
