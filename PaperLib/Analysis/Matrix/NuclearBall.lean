/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.MatrixShrinkage

/-!
# Nuclear Norm Ball: Linear Minimization Oracle and Frobenius Projection

Geometry, exact linear minimization oracle (LMO), and Euclidean (Frobenius) projection onto the
closed matrix nuclear norm ball
`PaperLib.Matrix.nuclearBall γ = {C : Matrix m n ℝ | nuclearNorm C ≤ γ}`, built directly on
`Matrix.nuclearNorm`, `Matrix.frobeniusBilin`, `Matrix.CompactSVD`, and
`Matrix.singularValueThreshold` and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.nuclearBall`: closed matrix nuclear-norm ball `{C | nuclearNorm C ≤ γ}`.

## Main results

- **Nuclear norm ball**: `PaperLib.Matrix.mem_nuclearBall_iff`,
  `PaperLib.Matrix.zero_mem_nuclearBall`, `PaperLib.Matrix.neg_mem_nuclearBall`,
  `PaperLib.Matrix.nonempty_nuclearBall`, `PaperLib.Matrix.convex_nuclearBall`,
  `PaperLib.Matrix.isClosed_nuclearBall`, `PaperLib.Matrix.isCompact_nuclearBall`,
  `PaperLib.Matrix.frobenius_norm_sub_le_two_mul_of_mem_nuclearBall`.
- **Exact Linear Minimization Oracle (LMO)**: `PaperLib.Matrix.smul_vecMulVec_mem_nuclearBall`,
  `PaperLib.Matrix.neg_smul_vecMulVec_mem_nuclearBall`,
  `PaperLib.Matrix.frobeniusBilin_vecMulVec_of_svd`, `PaperLib.Matrix.l2_opNorm_eq_of_svd_max`,
  `PaperLib.Matrix.frobeniusBilin_neg_smul_vecMulVec_le`,
  `PaperLib.Matrix.frobeniusBilin_le_smul_vecMulVec`,
  `PaperLib.Matrix.isMinOn_frobeniusBilin_nuclearBall`,
  `PaperLib.Matrix.isMaxOn_frobeniusBilin_nuclearBall`,
  `PaperLib.Matrix.not_isMinOn_frobeniusBilin_nuclearBall_pos_smul`,
  `PaperLib.Matrix.CompactSVD.IsCompactSVD.isMinOn_frobeniusBilin_nuclearBall`,
  `PaperLib.Matrix.exists_rankOne_isMinOn_frobeniusBilin_nuclearBall`.
- **Water-filling threshold and Frobenius projection**:
  `PaperLib.Matrix.existsUnique_threshold_nuclearNorm_singularValueThreshold_eq`,
  `PaperLib.Matrix.singularValueThreshold_mem_nuclearBall`,
  `PaperLib.Matrix.frobeniusBilin_sub_singularValueThreshold_le_zero`,
  `PaperLib.Matrix.frobenius_norm_sub_sq_add_le_of_mem_nuclearBall`,
  `PaperLib.Matrix.isMinOn_frobenius_norm_nuclearBall_singularValueThreshold`,
  `PaperLib.Matrix.eq_singularValueThreshold_of_isMinOn_frobenius_norm_nuclearBall`,
  `PaperLib.Matrix.existsUnique_frobenius_proj_nuclearBall`.

## References

- E. J. Candès and B. Recht, *Exact Matrix Completion via Convex Optimization*, Found. Comput.
  Math. **9** (2009), no. 6, 717–772, `doi:10.1007/s10208-009-9045-5`.
- J.-F. Cai, E. J. Candès, and Z. Shen, *A Singular Value Thresholding Algorithm for Matrix
  Completion*, SIAM J. Optim. **20** (2010), no. 4, 1956–1982, `doi:10.1137/080738970`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, `ISBN 9780521833783`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, 1998, `doi:10.1007/978-3-642-02431-3`, `ISBN 9783540627722`.
* Kamiar Asgari, Michael J. Neely, *Nonsmooth Projection-Free Optimization with Functional
  Constraints*, arXiv:2311.11180 (2023) (source licensed under CC BY 4.0).

## Tags

nuclear norm ball, linear minimization oracle, singular value thresholding, Frobenius projection
-/

public section

open _root_.Matrix
open scoped Matrix InnerProductSpace

namespace PaperLib.Matrix

/-! ### Private Helpers -/

section Helpers

private lemma norm_col_eq_one_of_transpose_mul_self
    {p r : Type*} [Fintype p] [DecidableEq r] {Q : _root_.Matrix p r ℝ} (hQ : Qᵀ * Q = 1)
    (k : r) : ‖WithLp.toLp 2 (fun i : p ↦ Q i k)‖ = 1 := by
  have hkk := congrFun (congrFun hQ k) k
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
    _root_.Matrix.one_apply_eq] at hkk
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, one_pow]
  exact (Finset.sum_congr rfl fun _ _ ↦ sq _).trans hkk

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_of_svd_max
    {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ} {Z : _root_.Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * diagonal σ * Vᵀ) {i₀ : r} (hmax : ∀ i, σ i ≤ σ i₀) :
    ‖Z‖ ≤ σ i₀ := by
  have hS0 : singularValueThreshold (σ i₀) Z = 0 := by
    rw [singularValueThreshold_eq_of_svd hU hV hσ hZ (hσ i₀)]
    have hzero : nonnegVecShrinkage (σ i₀) σ = 0 :=
      funext fun i ↦ nonnegVecShrinkage_of_le (hmax i)
    rw [hzero]; simp
  simpa only [hS0, sub_zero] using l2_opNorm_sub_singularValueThreshold_le (hσ i₀) Z

private lemma abs_frobeniusBilin_le_of_svd_max
    {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ}
    {Z C : _root_.Matrix m n ℝ} {γ : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * diagonal σ * Vᵀ) {i₀ : r} (hmax : ∀ i, σ i ≤ σ i₀)
    (hC : nuclearNorm C ≤ γ) :
    |frobeniusBilin m n C Z| ≤ γ * σ i₀ := by
  open scoped Matrix.Norms.L2Operator in
  have hZ_norm : ‖Z‖ ≤ σ i₀ := l2_opNorm_le_of_svd_max hU hV hσ hZ hmax
  rw [frobeniusBilin_symm, frobeniusBilin_eq_trace_transpose_mul]
  open scoped Matrix.Norms.L2Operator in
  calc |(Zᵀ * C).trace|
      ≤ ‖Z‖ * nuclearNorm C := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Z C
    _ ≤ σ i₀ * γ := mul_le_mul hZ_norm hC (nuclearNorm_nonneg C) (hσ i₀)
    _ = γ * σ i₀ := mul_comm _ _

end Helpers

/-! ### 1. Nuclear Norm Ball -/

section NuclearBall

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The closed **matrix nuclear norm ball** of radius `γ`:
`PaperLib.Matrix.nuclearBall γ = {C : Matrix m n ℝ | nuclearNorm C ≤ γ}`. -/
@[expose] noncomputable def nuclearBall (γ : ℝ) : Set (_root_.Matrix m n ℝ) :=
  {C | nuclearNorm C ≤ γ}

@[simp, grind =]
theorem mem_nuclearBall_iff {γ : ℝ} {C : _root_.Matrix m n ℝ} :
    C ∈ nuclearBall γ ↔ nuclearNorm C ≤ γ := Iff.rfl

/-- For `0 ≤ γ`, the zero matrix belongs to `nuclearBall γ`. -/
theorem zero_mem_nuclearBall {γ : ℝ} (hγ : 0 ≤ γ) :
    (0 : _root_.Matrix m n ℝ) ∈ nuclearBall γ := by
  rw [mem_nuclearBall_iff, nuclearNorm_zero]; exact hγ

/-- `nuclearBall γ` is symmetric under negation. -/
theorem neg_mem_nuclearBall {γ : ℝ} {C : _root_.Matrix m n ℝ} (hC : C ∈ nuclearBall γ) :
    -C ∈ nuclearBall γ := by simpa only [mem_nuclearBall_iff, nuclearNorm_neg] using hC

/-- For `0 ≤ γ`, `nuclearBall γ` is nonempty. -/
theorem nonempty_nuclearBall {γ : ℝ} (hγ : 0 ≤ γ) :
    (nuclearBall (m := m) (n := n) γ).Nonempty := ⟨0, zero_mem_nuclearBall hγ⟩

/-- For every `γ : ℝ`, `nuclearBall γ` is convex. -/
theorem convex_nuclearBall (γ : ℝ) : Convex ℝ (nuclearBall (m := m) (n := n) γ) := by
  simpa only [nuclearBall, Set.mem_univ, true_and] using
    (convexOn_nuclearNorm (m := m) (n := n)).convex_le γ

/-- For every `γ : ℝ`, `nuclearBall γ` is closed in `Matrix m n ℝ`. -/
theorem isClosed_nuclearBall (γ : ℝ) : IsClosed (nuclearBall (m := m) (n := n) γ) :=
  isClosed_le continuous_nuclearNorm continuous_const

/-- For every `γ : ℝ`, `nuclearBall γ` is compact in `Matrix m n ℝ`. -/
theorem isCompact_nuclearBall (γ : ℝ) : IsCompact (nuclearBall (m := m) (n := n) γ) := by
  open scoped Matrix.Norms.Frobenius in
  refine (isCompact_closedBall (0 : _root_.Matrix m n ℝ) (max γ 0)).of_isClosed_subset
    (isClosed_nuclearBall γ) fun C hC ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (frobenius_norm_le_nuclearNorm C).trans
    ((mem_nuclearBall_iff.mp hC).trans (le_max_left _ _))

open scoped Matrix.Norms.Frobenius in
/-- Frobenius diameter bound on `nuclearBall γ`: for all `C₁, C₂ ∈ nuclearBall γ`,
`‖C₁ - C₂‖_F ≤ 2 * γ`. -/
theorem frobenius_norm_sub_le_two_mul_of_mem_nuclearBall {γ : ℝ} {C₁ C₂ : _root_.Matrix m n ℝ}
    (h₁ : C₁ ∈ nuclearBall γ) (h₂ : C₂ ∈ nuclearBall γ) : ‖C₁ - C₂‖ ≤ 2 * γ := by
  linarith [norm_sub_le C₁ C₂, frobenius_norm_le_nuclearNorm C₁, frobenius_norm_le_nuclearNorm C₂,
    mem_nuclearBall_iff.mp h₁, mem_nuclearBall_iff.mp h₂]

end NuclearBall

/-! ### 2. Exact Linear Minimization Oracle (LMO) over `nuclearBall γ` -/

section LinearMinimizationOracle

/-- Pairing a matrix `Z = U * diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`) with the `i₀`-th
singular-vector outer product `vecMulVec (U · i₀) (V · i₀)` recovers `σ i₀`. -/
theorem frobeniusBilin_vecMulVec_of_svd {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ} {Z : _root_.Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hZ : Z = U * diagonal σ * Vᵀ) (i₀ : r) :
    frobeniusBilin m n (vecMulVec (fun a ↦ U a i₀) (fun b ↦ V b i₀)) Z = σ i₀ := by
  have hUcol (k : r) : ∑ a : m, U a i₀ * U a k = if i₀ = k then 1 else 0 := by
    simpa only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
      _root_.Matrix.one_apply] using congrFun (congrFun hU i₀) k
  have hVcol (k : r) : ∑ b : n, V b i₀ * V b k = if i₀ = k then 1 else 0 := by
    simpa only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
      _root_.Matrix.one_apply] using congrFun (congrFun hV i₀) k
  have hZ_entry (a : m) (b : n) : Z a b = ∑ k : r, U a k * σ k * V b k := by
    rw [hZ, _root_.Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [_root_.Matrix.mul_diagonal, _root_.Matrix.transpose_apply]
  rw [frobeniusBilin_apply]
  simp_rw [vecMulVec_apply, hZ_entry, Finset.mul_sum]
  calc ∑ a : m, ∑ b : n, ∑ k : r, U a i₀ * V b i₀ * (U a k * σ k * V b k)
      = ∑ a : m, ∑ k : r, ∑ b : n, U a i₀ * V b i₀ * (U a k * σ k * V b k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : r, ∑ a : m, ∑ b : n, U a i₀ * V b i₀ * (U a k * σ k * V b k) := Finset.sum_comm
    _ = ∑ k : r, σ k * (∑ a : m, U a i₀ * U a k) * (∑ b : n, V b i₀ * V b k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc ∑ a : m, ∑ b : n, U a i₀ * V b i₀ * (U a k * σ k * V b k)
              = ∑ a : m, (σ k * (U a i₀ * U a k)) * ∑ b : n, V b i₀ * V b k :=
                  Finset.sum_congr rfl fun a _ ↦ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (∑ a : m, σ k * (U a i₀ * U a k)) * ∑ b : n, V b i₀ * V b k :=
                  (Finset.sum_mul _ _ _).symm
            _ = σ k * (∑ a : m, U a i₀ * U a k) * ∑ b : n, V b i₀ * V b k := by
                  rw [← Finset.mul_sum]
    _ = ∑ k : r, σ k * (if i₀ = k then 1 else 0) * (if i₀ = k then 1 else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hUcol k, hVcol k]
    _ = σ i₀ := by simp

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- For `0 ≤ γ` and vectors `u, v` of Euclidean norm at most `1`, `γ • vecMulVec u v` lies in
`nuclearBall γ`. -/
theorem smul_vecMulVec_mem_nuclearBall {γ : ℝ} (hγ : 0 ≤ γ) {u : m → ℝ} {v : n → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ≤ 1) (hv : ‖WithLp.toLp 2 v‖ ≤ 1) :
    γ • vecMulVec u v ∈ nuclearBall γ := by
  rw [mem_nuclearBall_iff, nuclearNorm_smul, abs_of_nonneg hγ, nuclearNorm_vecMulVec]
  exact mul_le_of_le_one_right hγ <|
    (mul_le_mul hu hv (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- For `0 ≤ γ` and vectors `u, v` of Euclidean norm at most `1`, `-γ • vecMulVec u v` lies in
`nuclearBall γ`. -/
theorem neg_smul_vecMulVec_mem_nuclearBall {γ : ℝ} (hγ : 0 ≤ γ) {u : m → ℝ} {v : n → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ≤ 1) (hv : ‖WithLp.toLp 2 v‖ ≤ 1) :
    -γ • vecMulVec u v ∈ nuclearBall γ := by
  rw [neg_smul]; exact neg_mem_nuclearBall (smul_vecMulVec_mem_nuclearBall hγ hu hv)

open scoped Matrix.Norms.L2Operator in
/-- Spectral operator norm of a matrix with compact SVD `Z = U * diagonal σ * Vᵀ` whose singular
value `σ i₀` is maximal equals `σ i₀`. -/
theorem l2_opNorm_eq_of_svd_max {r : Type*} [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ} {Z : _root_.Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * diagonal σ * Vᵀ) {i₀ : r} (hmax : ∀ i, σ i ≤ σ i₀) :
    ‖Z‖ = σ i₀ := by
  have hle : ‖Z‖ ≤ σ i₀ := l2_opNorm_le_of_svd_max hU hV hσ hZ hmax
  have hge : σ i₀ ≤ ‖Z‖ := by
    let u : m → ℝ := fun a ↦ U a i₀
    let v : n → ℝ := fun b ↦ V b i₀
    have htr : (Zᵀ * vecMulVec u v).trace = σ i₀ := by
      rw [← frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_symm]
      exact frobeniusBilin_vecMulVec_of_svd hU hV hZ i₀
    have hnn : nuclearNorm (vecMulVec u v) = 1 := by
      rw [nuclearNorm_vecMulVec, norm_col_eq_one_of_transpose_mul_self hU i₀,
        norm_col_eq_one_of_transpose_mul_self hV i₀, mul_one]
    calc σ i₀ = (Zᵀ * vecMulVec u v).trace := htr.symm
      _ ≤ |(Zᵀ * vecMulVec u v).trace| := le_abs_self _
      _ ≤ ‖Z‖ * nuclearNorm (vecMulVec u v) :=
            abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Z _
      _ = ‖Z‖ := by rw [hnn, mul_one]
  exact le_antisymm hle hge

/-- **Exact LMO lower bound over `nuclearBall γ`**: for any SVD `Z = U * diagonal σ * Vᵀ` with
leading singular index `i₀` (`∀ i, σ i ≤ σ i₀`) and every `C ∈ nuclearBall γ`,
`frobeniusBilin m n (-γ • vecMulVec u v) Z ≤ frobeniusBilin m n C Z`. -/
theorem frobeniusBilin_neg_smul_vecMulVec_le {r : Type*} [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ}
    {Z C : _root_.Matrix m n ℝ} {γ : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * diagonal σ * Vᵀ) {i₀ : r} (hmax : ∀ i, σ i ≤ σ i₀)
    (hC : C ∈ nuclearBall γ) :
    frobeniusBilin m n (-γ • vecMulVec (fun a ↦ U a i₀) (fun b ↦ V b i₀)) Z ≤
      frobeniusBilin m n C Z := by
  have habs := abs_frobeniusBilin_le_of_svd_max hU hV hσ hZ hmax (mem_nuclearBall_iff.mp hC)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, frobeniusBilin_vecMulVec_of_svd hU hV hZ i₀,
    neg_mul]
  exact (abs_le.mp habs).1

/-- **Exact LMO upper bound over `nuclearBall γ`**: for any SVD `Z = U * diagonal σ * Vᵀ` with
leading singular index `i₀` (`∀ i, σ i ≤ σ i₀`) and every `C ∈ nuclearBall γ`,
`frobeniusBilin m n C Z ≤ frobeniusBilin m n (γ • vecMulVec u v) Z`. -/
theorem frobeniusBilin_le_smul_vecMulVec {r : Type*} [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ}
    {Z C : _root_.Matrix m n ℝ} {γ : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * diagonal σ * Vᵀ) {i₀ : r} (hmax : ∀ i, σ i ≤ σ i₀)
    (hC : C ∈ nuclearBall γ) :
    frobeniusBilin m n C Z ≤
      frobeniusBilin m n (γ • vecMulVec (fun a ↦ U a i₀) (fun b ↦ V b i₀)) Z := by
  have habs := abs_frobeniusBilin_le_of_svd_max hU hV hσ hZ hmax (mem_nuclearBall_iff.mp hC)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, frobeniusBilin_vecMulVec_of_svd hU hV hZ i₀]
  exact (abs_le.mp habs).2

/-- **Linear Minimization Oracle (`IsMinOn`)**: for any SVD `Z = U * diagonal σ * Vᵀ` with leading
singular index `i₀`, `-γ • vecMulVec (U · i₀) (V · i₀)` minimizes `C ↦ frobeniusBilin m n C Z`
over `nuclearBall γ`. -/
theorem isMinOn_frobeniusBilin_nuclearBall {r : Type*} [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ} {Z : _root_.Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * diagonal σ * Vᵀ) {i₀ : r} (hmax : ∀ i, σ i ≤ σ i₀) (γ : ℝ) :
    IsMinOn (fun C ↦ frobeniusBilin m n C Z) (nuclearBall γ)
      (-γ • vecMulVec (fun a ↦ U a i₀) (fun b ↦ V b i₀)) :=
  fun _ hC ↦ frobeniusBilin_neg_smul_vecMulVec_le hU hV hσ hZ hmax hC

/-- **Linear Maximization Oracle (`IsMaxOn`)**: for any SVD `Z = U * diagonal σ * Vᵀ` with leading
singular index `i₀`, `γ • vecMulVec (U · i₀) (V · i₀)` maximizes `C ↦ frobeniusBilin m n C Z`
over `nuclearBall γ`. -/
theorem isMaxOn_frobeniusBilin_nuclearBall {r : Type*} [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ} {Z : _root_.Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * diagonal σ * Vᵀ) {i₀ : r} (hmax : ∀ i, σ i ≤ σ i₀) (γ : ℝ) :
    IsMaxOn (fun C ↦ frobeniusBilin m n C Z) (nuclearBall γ)
      (γ • vecMulVec (fun a ↦ U a i₀) (fun b ↦ V b i₀)) :=
  fun _ hC ↦ frobeniusBilin_le_smul_vecMulVec hU hV hσ hZ hmax hC

/-- **Sign sharpness of the LMO**: when `0 < γ` and `0 < σ i₀`, the positively scaled leading
singular outer product `γ • vecMulVec (U · i₀) (V · i₀)` does not minimize
`C ↦ frobeniusBilin m n C Z` over `nuclearBall γ`. -/
theorem not_isMinOn_frobeniusBilin_nuclearBall_pos_smul {r : Type*} [Fintype r] [DecidableEq r]
    {U : _root_.Matrix m r ℝ} {V : _root_.Matrix n r ℝ} {σ : r → ℝ} {Z : _root_.Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hZ : Z = U * diagonal σ * Vᵀ)
    {i₀ : r} (hσ₀ : 0 < σ i₀) {γ : ℝ} (hγ : 0 < γ) :
    ¬ IsMinOn (fun C ↦ frobeniusBilin m n C Z) (nuclearBall γ)
      (γ • vecMulVec (fun a ↦ U a i₀) (fun b ↦ V b i₀)) := by
  intro hmin
  let u : m → ℝ := fun a ↦ U a i₀
  let v : n → ℝ := fun b ↦ V b i₀
  have hmem : -γ • vecMulVec u v ∈ nuclearBall γ :=
    neg_smul_vecMulVec_mem_nuclearBall hγ.le
      (norm_col_eq_one_of_transpose_mul_self hU i₀).le
      (norm_col_eq_one_of_transpose_mul_self hV i₀).le
  have hle : frobeniusBilin m n (γ • vecMulVec u v) Z ≤
      frobeniusBilin m n (-γ • vecMulVec u v) Z := hmin hmem
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    frobeniusBilin_vecMulVec_of_svd hU hV hZ i₀] at hle
  nlinarith

/-- `CompactSVD` specialization of `PaperLib.Matrix.isMinOn_frobeniusBilin_nuclearBall`. -/
theorem CompactSVD.IsCompactSVD.isMinOn_frobeniusBilin_nuclearBall {p q r : ℕ}
    {D : CompactSVD p q r} {Z : _root_.Matrix (Fin p) (Fin q) ℝ} (h : D.IsCompactSVD Z)
    {i₀ : Fin r} (hmax : ∀ i, D.s i ≤ D.s i₀) (γ : ℝ) :
    IsMinOn (fun C ↦ frobeniusBilin (Fin p) (Fin q) C Z) (nuclearBall γ)
      (-γ • vecMulVec (fun a ↦ D.U a i₀) (fun b ↦ D.V b i₀)) := by
  rcases (CompactSVD.isCompactSVD_iff D Z).mp h with ⟨hU, hV, hs, hZ⟩
  exact PaperLib.Matrix.isMinOn_frobeniusBilin_nuclearBall hU hV hs (hZ.trans D.eval_def) hmax γ

/-- **SVD-free existence of a rank-one LMO minimizer**: for every `γ ≥ 0` and every matrix
`Z : Matrix m n ℝ`, there exist vectors `u : m → ℝ` and `v : n → ℝ` with Euclidean norms at most
`1` such that `-γ • vecMulVec u v ∈ nuclearBall γ` minimizes `C ↦ frobeniusBilin m n C Z` over
`nuclearBall γ`. -/
theorem exists_rankOne_isMinOn_frobeniusBilin_nuclearBall {γ : ℝ} (hγ : 0 ≤ γ)
    (Z : _root_.Matrix m n ℝ) :
    ∃ (u : m → ℝ) (v : n → ℝ),
      ‖WithLp.toLp 2 u‖ ≤ 1 ∧ ‖WithLp.toLp 2 v‖ ≤ 1 ∧
      -γ • vecMulVec u v ∈ nuclearBall γ ∧
      IsMinOn (fun C ↦ frobeniusBilin m n C Z) (nuclearBall γ) (-γ • vecMulVec u v) := by
  by_cases hZ0 : Z = 0
  · refine ⟨0, 0, by simp, by simp, ?_, fun _ _ ↦ by simp [hZ0]⟩
    rw [show -γ • vecMulVec (0 : m → ℝ) (0 : n → ℝ) = 0 by ext i j; simp]
    exact zero_mem_nuclearBall hγ
  · obtain ⟨U, V, σ, hU, hV, hσ, hZ⟩ := exists_compactSVD_pos Z
    have hrank_pos : 0 < Z.rank := by
      by_contra h0
      apply hZ0; ext i j; rw [hZ, _root_.Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by have hlt := k.isLt; omega
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin Z.rank)) σ
      ⟨⟨0, hrank_pos⟩, Finset.mem_univ _⟩
    have hmax' : ∀ i : Fin Z.rank, σ i ≤ σ i₀ := fun i ↦ hmax i (Finset.mem_univ i)
    refine ⟨fun a ↦ U a i₀, fun b ↦ V b i₀,
      (norm_col_eq_one_of_transpose_mul_self hU i₀).le,
      (norm_col_eq_one_of_transpose_mul_self hV i₀).le,
      neg_smul_vecMulVec_mem_nuclearBall hγ
        (norm_col_eq_one_of_transpose_mul_self hU i₀).le
        (norm_col_eq_one_of_transpose_mul_self hV i₀).le,
      isMinOn_frobeniusBilin_nuclearBall hU hV (fun i ↦ (hσ i).le) hZ hmax' γ⟩

end LinearMinimizationOracle

/-! ### 3. Water-Filling Threshold and Frobenius Projection onto `nuclearBall γ` -/

section FrobeniusProjection

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Water-filling threshold existence and uniqueness**: for every matrix `Z : Matrix m n ℝ` and
every radius `γ` with `0 < γ` and `γ ≤ nuclearNorm Z`, there exists a unique nonnegative threshold
`ζ ≥ 0` such that `nuclearNorm (singularValueThreshold ζ Z) = γ`. -/
theorem existsUnique_threshold_nuclearNorm_singularValueThreshold_eq
    (Z : _root_.Matrix m n ℝ) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ nuclearNorm Z) :
    ∃! ζ : ℝ, 0 ≤ ζ ∧ nuclearNorm (singularValueThreshold ζ Z) = γ := by
  obtain ⟨U, V, σ, hU, hV, hσ, hZ⟩ := exists_compactSVD_pos Z
  let φ : ℝ → ℝ := fun t ↦ ∑ i : Fin Z.rank, max (σ i - t) 0
  have hφ_eq (t : ℝ) (ht : 0 ≤ t) : nuclearNorm (singularValueThreshold t Z) = φ t := by
    rw [nuclearNorm_singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hZ ht]; rfl
  have hnnZ : nuclearNorm Z = ∑ i : Fin Z.rank, σ i :=
    (congrArg nuclearNorm hZ).trans (nuclearNorm_of_svd hU hV (fun i ↦ (hσ i).le))
  have hφ0 : φ 0 = nuclearNorm Z := by
    rw [hnnZ]; exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_zero, max_eq_left (hσ i).le]
  have hφM : φ (nuclearNorm Z) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_right (sub_nonpos.mpr (hnnZ ▸
      Finset.single_le_sum (fun j _ ↦ (hσ j).le) (Finset.mem_univ i)))
  have hφ_cont : Continuous φ := by fun_prop
  obtain ⟨ζ, ⟨hζ_nn, _⟩, hφζ⟩ := intermediate_value_Icc' (nuclearNorm_nonneg Z)
    hφ_cont.continuousOn (show γ ∈ Set.Icc (φ (nuclearNorm Z)) (φ 0) by
      rw [hφM, hφ0]; exact ⟨hγ_pos.le, hγ_le⟩)
  refine ⟨ζ, ⟨hζ_nn, (hφ_eq ζ hζ_nn).trans hφζ⟩, fun ζ' ⟨hζ'_nn, hnn'⟩ ↦ ?_⟩
  have hφζ' : φ ζ' = γ := (hφ_eq ζ' hζ'_nn).symm.trans hnn'
  have hstrict : ∀ {a b : ℝ}, a < b → 0 < φ a → φ b < φ a := fun {a b} hab hpos ↦ by
    have hex : ∃ i₀ : Fin Z.rank, 0 < max (σ i₀ - a) 0 := by
      by_contra hall; push Not at hall
      have hle0 : φ a ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hlt_a : a < σ i₀ := by
      rcases lt_max_iff.mp hi₀ with h | h
      · linarith
      · exact absurd h (lt_irrefl 0)
    refine Finset.sum_lt_sum (fun i _ ↦ max_le_max_right 0 (sub_le_sub_left hab.le (σ i)))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [max_eq_left (sub_nonneg.mpr hlt_a.le)]
    exact max_lt (by linarith) (by linarith)
  rcases lt_trichotomy ζ' ζ with hlt | heq | hgt
  · exact absurd (hstrict hlt (hφζ'.symm ▸ hγ_pos)) (by rw [hφζ, hφζ']; exact lt_irrefl γ)
  · exact heq
  · exact absurd (hstrict hgt (hφζ.symm ▸ hγ_pos)) (by rw [hφζ, hφζ']; exact lt_irrefl γ)

/-- If `nuclearNorm (singularValueThreshold ζ Z) = γ`, then `singularValueThreshold ζ Z` lies in
`nuclearBall γ`. -/
theorem singularValueThreshold_mem_nuclearBall {γ ζ : ℝ} {Z : _root_.Matrix m n ℝ}
    (hnn : nuclearNorm (singularValueThreshold ζ Z) = γ) :
    singularValueThreshold ζ Z ∈ nuclearBall γ := mem_nuclearBall_iff.mpr hnn.le

/-- **Variational inequality for Frobenius projection onto `nuclearBall γ`**: for any `ζ ≥ 0` with
`nuclearNorm (singularValueThreshold ζ Z) = γ` and every `C ∈ nuclearBall γ`,
`frobeniusBilin m n (Z - singularValueThreshold ζ Z) (C - singularValueThreshold ζ Z) ≤ 0`. -/
theorem frobeniusBilin_sub_singularValueThreshold_le_zero {γ ζ : ℝ} {Z C : _root_.Matrix m n ℝ}
    (hζ : 0 ≤ ζ) (hnn : nuclearNorm (singularValueThreshold ζ Z) = γ)
    (hC : C ∈ nuclearBall γ) :
    frobeniusBilin m n (Z - singularValueThreshold ζ Z) (C - singularValueThreshold ζ Z) ≤ 0 := by
  set S := singularValueThreshold ζ Z
  have hsplit : frobeniusBilin m n (Z - S) (C - S) =
      frobeniusBilin m n (Z - S) C - frobeniusBilin m n (Z - S) S :=
    map_sub (frobeniusBilin m n (Z - S)) C S
  rw [hsplit, frobeniusBilin_sub_singularValueThreshold_self hζ Z, hnn]
  open scoped Matrix.Norms.L2Operator in
  have hbound : frobeniusBilin m n (Z - S) C ≤ ζ * γ := by
    rw [frobeniusBilin_eq_trace_transpose_mul]
    calc ((Z - S)ᵀ * C).trace ≤ |((Z - S)ᵀ * C).trace| := le_abs_self _
      _ ≤ ‖Z - S‖ * nuclearNorm C := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (Z - S) C
      _ ≤ ζ * γ := mul_le_mul (l2_opNorm_sub_singularValueThreshold_le hζ Z)
            (mem_nuclearBall_iff.mp hC) (nuclearNorm_nonneg C) hζ
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Obtuse-angle Pythagorean inequality for Frobenius projection onto `nuclearBall γ`**: for any
`ζ ≥ 0` with `nuclearNorm (singularValueThreshold ζ Z) = γ` and every `C ∈ nuclearBall γ`,
`‖Z - singularValueThreshold ζ Z‖_F ^ 2 + ‖C - singularValueThreshold ζ Z‖_F ^ 2 ≤ ‖Z - C‖_F ^ 2`.
-/
theorem frobenius_norm_sub_sq_add_le_of_mem_nuclearBall {γ ζ : ℝ} {Z C : _root_.Matrix m n ℝ}
    (hζ : 0 ≤ ζ) (hnn : nuclearNorm (singularValueThreshold ζ Z) = γ)
    (hC : C ∈ nuclearBall γ) :
    ‖Z - singularValueThreshold ζ Z‖ ^ 2 + ‖C - singularValueThreshold ζ Z‖ ^ 2 ≤ ‖Z - C‖ ^ 2 := by
  set S := singularValueThreshold ζ Z
  have hinner : ⟪Z - S, C - S⟫_ℝ = frobeniusBilin m n (Z - S) (C - S) := by
    rw [_root_.Matrix.frobenius_real_inner_eq_sum_mul, frobeniusBilin_apply]
  have hvi := frobeniusBilin_sub_singularValueThreshold_le_zero hζ hnn hC
  have hsq : ‖Z - C‖ ^ 2 = ‖Z - S‖ ^ 2 - 2 * ⟪Z - S, C - S⟫_ℝ + ‖C - S‖ ^ 2 := by
    rw [show Z - C = (Z - S) - (C - S) by abel, norm_sub_sq_real]
  rw [hsq, hinner]
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius projection optimality**: for any `ζ ≥ 0` with
`nuclearNorm (singularValueThreshold ζ Z) = γ`, `singularValueThreshold ζ Z` minimizes
`C ↦ ‖Z - C‖_F` over `nuclearBall γ`. -/
theorem isMinOn_frobenius_norm_nuclearBall_singularValueThreshold {γ ζ : ℝ}
    {Z : _root_.Matrix m n ℝ} (hζ : 0 ≤ ζ) (hnn : nuclearNorm (singularValueThreshold ζ Z) = γ) :
    IsMinOn (fun C ↦ ‖Z - C‖) (nuclearBall γ) (singularValueThreshold ζ Z) := fun C hC ↦
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hpyth := frobenius_norm_sub_sq_add_le_of_mem_nuclearBall hζ hnn hC
    linarith [sq_nonneg ‖C - singularValueThreshold ζ Z‖]

open scoped Matrix.Norms.Frobenius in
/-- **Uniqueness of the Frobenius projection onto `nuclearBall γ`**: any `C ∈ nuclearBall γ`
minimizing `X ↦ ‖Z - X‖_F` over `nuclearBall γ` coincides with `singularValueThreshold ζ Z`
whenever `0 ≤ ζ` and `nuclearNorm (singularValueThreshold ζ Z) = γ`. -/
theorem eq_singularValueThreshold_of_isMinOn_frobenius_norm_nuclearBall
    {γ ζ : ℝ} {Z C : _root_.Matrix m n ℝ} (hζ : 0 ≤ ζ)
    (hnn : nuclearNorm (singularValueThreshold ζ Z) = γ) (hC : C ∈ nuclearBall γ)
    (hmin : IsMinOn (fun X ↦ ‖Z - X‖) (nuclearBall γ) C) :
    C = singularValueThreshold ζ Z := by
  have hsq : ‖Z - C‖ ^ 2 ≤ ‖Z - singularValueThreshold ζ Z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin (singularValueThreshold_mem_nuclearBall hnn)) 2
  have hpyth := frobenius_norm_sub_sq_add_le_of_mem_nuclearBall hζ hnn hC
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

open scoped Matrix.Norms.Frobenius in
private lemma existsUnique_frobenius_proj_of_threshold {γ ζ : ℝ} {Z : _root_.Matrix m n ℝ}
    (hζ : 0 ≤ ζ) (hnn : nuclearNorm (singularValueThreshold ζ Z) = γ) :
    (∃! P : _root_.Matrix m n ℝ, P ∈ nuclearBall γ ∧
        IsMinOn (fun C ↦ ‖Z - C‖) (nuclearBall γ) P) ∧
      ∃ ζ' : ℝ, 0 ≤ ζ' ∧ singularValueThreshold ζ' Z ∈ nuclearBall γ ∧
        IsMinOn (fun C ↦ ‖Z - C‖) (nuclearBall γ) (singularValueThreshold ζ' Z) := by
  have hmem := singularValueThreshold_mem_nuclearBall hnn
  have hmin := isMinOn_frobenius_norm_nuclearBall_singularValueThreshold hζ hnn
  exact ⟨⟨singularValueThreshold ζ Z, ⟨hmem, hmin⟩, fun C ⟨hC, hCmin⟩ ↦
    eq_singularValueThreshold_of_isMinOn_frobenius_norm_nuclearBall hζ hnn hC hCmin⟩,
    ζ, hζ, hmem, hmin⟩

open scoped Matrix.Norms.Frobenius in
/-- **Global existence and uniqueness of the Frobenius projection onto `nuclearBall γ`**: for every
`γ ≥ 0` and every `Z : Matrix m n ℝ`, there is a unique minimizer `P ∈ nuclearBall γ` of
`C ↦ ‖Z - C‖_F` over `nuclearBall γ`, and it equals `singularValueThreshold ζ Z` for some `ζ ≥ 0`.
-/
theorem existsUnique_frobenius_proj_nuclearBall {γ : ℝ} (hγ : 0 ≤ γ) (Z : _root_.Matrix m n ℝ) :
    (∃! P : _root_.Matrix m n ℝ, P ∈ nuclearBall γ ∧
        IsMinOn (fun C ↦ ‖Z - C‖) (nuclearBall γ) P) ∧
      ∃ ζ : ℝ, 0 ≤ ζ ∧ singularValueThreshold ζ Z ∈ nuclearBall γ ∧
        IsMinOn (fun C ↦ ‖Z - C‖) (nuclearBall γ) (singularValueThreshold ζ Z) := by
  by_cases hZ : nuclearNorm Z ≤ γ
  · have hmem : Z ∈ nuclearBall γ := mem_nuclearBall_iff.mpr hZ
    have hmin : IsMinOn (fun C ↦ ‖Z - C‖) (nuclearBall γ) Z := fun C _ ↦ by simp [norm_nonneg]
    refine ⟨⟨Z, ⟨hmem, hmin⟩, fun C ⟨_, hCmin⟩ ↦ ?_⟩, 0, le_rfl,
      by simpa only [singularValueThreshold_zero_left] using hmem,
      by simpa only [singularValueThreshold_zero_left] using hmin⟩
    have hle : ‖Z - C‖ ≤ 0 := by simpa using hCmin hmem
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
  · have hlt : γ < nuclearNorm Z := lt_of_not_ge hZ
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · have hS0 : singularValueThreshold (nuclearNorm Z) Z = 0 := by
        open scoped Matrix.Norms.L2Operator in
        exact singularValueThreshold_of_l2_opNorm_le (nuclearNorm_nonneg Z)
          (l2_opNorm_le_nuclearNorm Z)
      have hnn0 : nuclearNorm (singularValueThreshold (nuclearNorm Z) Z) = 0 := by
        rw [hS0, nuclearNorm_zero]
      exact existsUnique_frobenius_proj_of_threshold (nuclearNorm_nonneg Z) hnn0
    · obtain ⟨ζ, ⟨hζ, hnn⟩, _⟩ :=
        existsUnique_threshold_nuclearNorm_singularValueThreshold_eq Z hγ_pos hlt.le
      exact existsUnique_frobenius_proj_of_threshold hζ hnn

end FrobeniusProjection

/-! ### 4. Concrete `Fin 2` Positive and Negative Witnesses -/

section Examples

open scoped Matrix.Norms.Frobenius

private lemma unit_vec_fin_two_eq_col_one :
    (![(1 : ℝ), 0] : Fin 2 → ℝ) = fun a : Fin 2 ↦ (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) a 0 := by
  funext a; fin_cases a <;> simp [_root_.Matrix.one_apply]

private lemma norm_unit_vec_fin_two : ‖WithLp.toLp 2 (![(1 : ℝ), 0] : Fin 2 → ℝ)‖ = 1 := by
  rw [unit_vec_fin_two_eq_col_one]
  exact norm_col_eq_one_of_transpose_mul_self
    (Q := (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)) (by simp) 0

private lemma diag_three_one_nonneg (i : Fin 2) :
    0 ≤ (![(3 : ℝ), 1] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

private theorem nuclearBall_witness_diag_three_one_fin_two :
    let Z : _root_.Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(3 : ℝ), 1]
    let S : _root_.Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 0]
    let u : Fin 2 → ℝ := ![(1 : ℝ), 0]
    singularValueThreshold 1 Z = S ∧
      nuclearNorm (singularValueThreshold 1 Z) = 2 ∧
      S ∈ nuclearBall 2 ∧
      IsMinOn (fun C ↦ ‖Z - C‖) (nuclearBall 2) S ∧
      (∀ C ∈ nuclearBall 2, IsMinOn (fun X ↦ ‖Z - X‖) (nuclearBall 2) C → C = S) ∧
      (-(2 : ℝ)) • vecMulVec u u ∈ nuclearBall 2 ∧
      IsMinOn (fun C ↦ frobeniusBilin (Fin 2) (Fin 2) C Z) (nuclearBall 2)
        ((-(2 : ℝ)) • vecMulVec u u) := by
  intro Z S u
  have hS : singularValueThreshold 1 Z = S := by
    rw [singularValueThreshold_diagonal_of_nonneg diag_three_one_nonneg zero_le_one]
    congr 1; funext i; fin_cases i <;> norm_num [nonnegVecShrinkage_apply]
  have hnn : nuclearNorm (singularValueThreshold 1 Z) = 2 := by
    rw [hS, nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num
  have hI : (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp
  have hZ_svd : Z = (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![(3 : ℝ), 1] *
      (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by simp [Z]
  have hmax : ∀ i : Fin 2, (![(3 : ℝ), 1] : Fin 2 → ℝ) i ≤ (![(3 : ℝ), 1] : Fin 2 → ℝ) 0 :=
    fun i ↦ by fin_cases i <;> norm_num
  have hmin_lmo : IsMinOn (fun C ↦ frobeniusBilin (Fin 2) (Fin 2) C Z) (nuclearBall 2)
      ((-(2 : ℝ)) • vecMulVec u u) := by
    have h := isMinOn_frobeniusBilin_nuclearBall (i₀ := (0 : Fin 2))
      hI hI diag_three_one_nonneg hZ_svd hmax 2
    rwa [← unit_vec_fin_two_eq_col_one] at h
  refine ⟨hS, hnn, ?_, ?_, ?_, neg_smul_vecMulVec_mem_nuclearBall (by norm_num)
    norm_unit_vec_fin_two.le norm_unit_vec_fin_two.le, hmin_lmo⟩
  · rw [← hS]; exact singularValueThreshold_mem_nuclearBall hnn
  · rw [← hS]; exact isMinOn_frobenius_norm_nuclearBall_singularValueThreshold zero_le_one hnn
  · intro C hC hCmin; rw [← hS]
    exact eq_singularValueThreshold_of_isMinOn_frobenius_norm_nuclearBall zero_le_one hnn hC hCmin

private theorem not_isMinOn_frobeniusBilin_nuclearBall_pos_smul_fin_two :
    let Z : _root_.Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(3 : ℝ), 1]
    let u : Fin 2 → ℝ := ![(1 : ℝ), 0]
    (2 : ℝ) • vecMulVec u u ∈ nuclearBall 2 ∧
      ¬ IsMinOn (fun C ↦ frobeniusBilin (Fin 2) (Fin 2) C Z) (nuclearBall 2)
        ((2 : ℝ) • vecMulVec u u) := by
  intro Z u
  have hI : (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp
  have hZ_svd : Z = (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![(3 : ℝ), 1] *
      (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by simp [Z]
  have hnot : ¬ IsMinOn (fun C ↦ frobeniusBilin (Fin 2) (Fin 2) C Z) (nuclearBall 2)
      ((2 : ℝ) • vecMulVec u u) := by
    have h := not_isMinOn_frobeniusBilin_nuclearBall_pos_smul (i₀ := (0 : Fin 2)) (γ := 2)
      hI hI hZ_svd (by norm_num) (by norm_num)
    rwa [← unit_vec_fin_two_eq_col_one] at h
  exact ⟨smul_vecMulVec_mem_nuclearBall (by norm_num)
    norm_unit_vec_fin_two.le norm_unit_vec_fin_two.le, hnot⟩

private theorem nuclearNorm_lt_trace_transpose_mul_self_fin_two :
    let C : _root_.Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 0]
    ‖C‖ = 2 ∧ nuclearNorm C = 2 ∧ (Cᵀ * C).trace = 4 ∧ nuclearNorm C < (Cᵀ * C).trace := by
  intro C
  have hnn : nuclearNorm C = 2 := by rw [nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num
  have htr : (Cᵀ * C).trace = 4 := by
    rw [← frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_apply]
    simp only [C, Fin.sum_univ_two, diagonal_apply]; norm_num
  have hnorm : ‖C‖ = 2 := (sq_eq_sq₀ (norm_nonneg C) (by norm_num)).mp <| by
    rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_eq_trace_transpose_mul, htr]; norm_num
  exact ⟨hnorm, hnn, htr, by linarith⟩

private theorem not_unique_threshold_nuclearNorm_zero_fin_two :
    let Z : _root_.Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(3 : ℝ), 1]
    ∃ ζ₁ ζ₂ : ℝ, 0 ≤ ζ₁ ∧ 0 ≤ ζ₂ ∧ ζ₁ ≠ ζ₂ ∧
      nuclearNorm (singularValueThreshold ζ₁ Z) = 0 ∧
      nuclearNorm (singularValueThreshold ζ₂ Z) = 0 := by
  intro Z
  refine ⟨3, 4, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [singularValueThreshold_diagonal_of_nonneg diag_three_one_nonneg (by norm_num),
      nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num [nonnegVecShrinkage_apply]
  · rw [singularValueThreshold_diagonal_of_nonneg diag_three_one_nonneg (by norm_num),
      nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num [nonnegVecShrinkage_apply]

end Examples

end PaperLib.Matrix
