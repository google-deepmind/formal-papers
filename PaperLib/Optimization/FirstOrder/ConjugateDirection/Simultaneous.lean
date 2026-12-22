module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Simultaneous Conjugate Directions and Congruence Diagonalization

Reusable finite-dimensional linear-algebraic and quadratic-optimization infrastructure for
simultaneous $(M, N)$-conjugate direction families on real coordinate spaces `ι → ℝ`, supporting
regularized and augmented-Lagrangian / penalty matrix pencils of the form
$(P + \sigma I) + a (A^\top \mathrm{diag}(\rho) A)$:

- **Simultaneous $(M, N)$-conjugacy**: `PaperLib.Matrix.IsSimultaneousConjugate M N d` requiring
  nonzero directions `∀ k, d k ≠ 0` together with pairwise $M$-conjugacy and pairwise
  $N$-conjugacy; symmetry in $(M, N)$, transpose invariance, injective reindexing, nonzero
  direction rescaling, invertible congruence transport, linear independence, cardinality bounds, and
  coordinate-space spanning under `M.PosDef`.
- **Pencil and scaling invariance**: stability of `PaperLib.Matrix.IsSimultaneousConjugate` under
  scalar multiples and linear combinations from the matrix pencil
  $\{a M + b N : a, b \in \mathbb{R}\}$, separable diagonal expansion of pencil quadratic forms
  along linear combinations of simultaneous conjugate directions, and positive-definiteness of the
  Tikhonov-regularized weighted Gram pencil `P + σ • 1 + Aᵀ * Matrix.diagonal ρ * A`.
- **Simultaneous congruence diagonalization**: spectral whitening of `M` (`hM : M.PosDef`) followed
  by orthogonal diagonalization of the whitened symmetric matrix `S * N * S` (`hN : N.IsSymm`),
  yielding an invertible congruence matrix `W` with `Wᵀ * M * W = 1` and
  `Wᵀ * N * W = Matrix.diagonal μ`, an $M$-orthonormal $(M, N)$-conjugate basis `d : ι → ι → ℝ`,
  and specialization to `(P + σ • 1, Aᵀ * Matrix.diagonal ρ * A)`.
- **Concrete `Fin 2` positive and negative witnesses**: an explicit noncommuting pair `(M, N)`
  (`M * N ≠ N * M`) with an $M$-orthonormal $(M, N)$-conjugate basis, together with two sharpness
  counterexamples showing that neither `hN : N.IsSymm` (for `M = 1` and skew-symmetric `N`) nor
  `hM : M.PosDef` (for symmetric invertible indefinite `M, N`) can be omitted.

## Main declarations

- **Simultaneous $(M, N)$-conjugacy**: `PaperLib.Matrix.IsSimultaneousConjugate`,
  `PaperLib.Matrix.isSimultaneousConjugate_def`, `PaperLib.Matrix.isSimultaneousConjugate_iff`,
  `PaperLib.Matrix.IsSimultaneousConjugate.ne_zero`,
  `PaperLib.Matrix.IsSimultaneousConjugate.pairwise_left`,
  `PaperLib.Matrix.IsSimultaneousConjugate.pairwise_right`,
  `PaperLib.Matrix.IsSimultaneousConjugate.dotProduct_left_eq_zero`,
  `PaperLib.Matrix.IsSimultaneousConjugate.dotProduct_right_eq_zero`,
  `PaperLib.Matrix.IsSimultaneousConjugate.symm`,
  `PaperLib.Matrix.isSimultaneousConjugate_comm`,
  `PaperLib.Matrix.IsSimultaneousConjugate.comp_injective`,
  `PaperLib.Matrix.isSimultaneousConjugate_comp_equiv`,
  `PaperLib.Matrix.IsSimultaneousConjugate.smul_dir`,
  `PaperLib.Matrix.IsSimultaneousConjugate.transpose_left`,
  `PaperLib.Matrix.IsSimultaneousConjugate.transpose_right`,
  `PaperLib.Matrix.isSimultaneousConjugate_transpose_left_iff`,
  `PaperLib.Matrix.isSimultaneousConjugate_transpose_right_iff`,
  `PaperLib.Matrix.IsSimultaneousConjugate.congruence`,
  `PaperLib.Matrix.IsSimultaneousConjugate.linearIndependent`,
  `PaperLib.Matrix.IsSimultaneousConjugate.card_le`,
  `PaperLib.Matrix.IsSimultaneousConjugate.span_eq_top`.
- **Pencil & scaling invariance and regularized Gram pencils**:
  `PaperLib.Matrix.IsSimultaneousConjugate.smul_right`,
  `PaperLib.Matrix.IsSimultaneousConjugate.smul_left`,
  `PaperLib.Matrix.IsSimultaneousConjugate.neg_right`,
  `PaperLib.Matrix.IsSimultaneousConjugate.neg_left`,
  `PaperLib.Matrix.IsSimultaneousConjugate.dotProduct_linear_combo_eq_zero`,
  `PaperLib.Matrix.IsSimultaneousConjugate.pairwise_linear_combo`,
  `PaperLib.Matrix.IsSimultaneousConjugate.pairwise_add_smul`,
  `PaperLib.Matrix.IsSimultaneousConjugate.linear_combo`,
  `PaperLib.Matrix.IsSimultaneousConjugate.add_smul_right`,
  `PaperLib.Matrix.IsSimultaneousConjugate.add_smul_left`,
  `PaperLib.Matrix.IsSimultaneousConjugate.dotProduct_linear_combo_sum_smul`,
  `PaperLib.Matrix.posDef_add_smul_one_add_transpose_mul_diagonal_mul`.
- **Simultaneous congruence diagonalization**:
  `PaperLib.Matrix.PosDef.exists_simultaneous_congruence_diagonal`,
  `PaperLib.Matrix.PosDef.exists_orthonormal_rayleigh_isSimultaneousConjugate`,
  `PaperLib.Matrix.PosDef.exists_orthonormal_isSimultaneousConjugate`,
  `PaperLib.Matrix.PosDef.exists_isSimultaneousConjugate`,
  `PaperLib.Matrix.PosSemidef.exists_isSimultaneousConjugate_add_smul_one_gram`.
- **Concrete `Fin 2` witnesses & hypothesis sharpness**:
  `PaperLib.Matrix.exists_noncommuting_isSimultaneousConjugate_fin2`,
  `PaperLib.Matrix.not_exists_isSimultaneousConjugate_one_skewSymm_fin2`,
  `PaperLib.Matrix.exists_not_isSimultaneousConjugate_of_not_isSymm_fin2`,
  `PaperLib.Matrix.exists_not_isSimultaneousConjugate_of_isSymm_indefinite_fin2`.

## References

* Avinash Kumar, *Choosing Augmentation Parameters in OSQP- A New Approach based on Conjugate
  Directions*, arXiv:2503.05941 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace PaperLib.Matrix

/-! ### Simultaneous $(M, N)$-Conjugate Direction Families -/

section Basic
variable {ι κ κ' : Type*} [Fintype ι]

/-- A family of vectors `d : κ → ι → ℝ` is simultaneously `(M, N)`-conjugate if every direction
`d k` is nonzero and distinct directions are pairwise conjugate with respect to both `M` and `N`,
meaning `d i ⬝ᵥ (M *ᵥ d j) = 0` and `d i ⬝ᵥ (N *ᵥ d j) = 0` whenever `i ≠ j`. -/
@[expose] def IsSimultaneousConjugate (M N : Matrix ι ι ℝ) (d : κ → ι → ℝ) : Prop :=
  (∀ k, d k ≠ 0) ∧
    (Pairwise fun i j ↦ d i ⬝ᵥ (M *ᵥ d j) = 0) ∧
    (Pairwise fun i j ↦ d i ⬝ᵥ (N *ᵥ d j) = 0)

/-- Definitional unfolding of `PaperLib.Matrix.IsSimultaneousConjugate`. -/
theorem isSimultaneousConjugate_def (M N : Matrix ι ι ℝ) (d : κ → ι → ℝ) :
    IsSimultaneousConjugate M N d =
      ((∀ k, d k ≠ 0) ∧
        (Pairwise fun i j ↦ d i ⬝ᵥ (M *ᵥ d j) = 0) ∧
        (Pairwise fun i j ↦ d i ⬝ᵥ (N *ᵥ d j) = 0)) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsSimultaneousConjugate`. -/
theorem isSimultaneousConjugate_iff {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ} :
    IsSimultaneousConjugate M N d ↔
      (∀ k, d k ≠ 0) ∧
        (Pairwise fun i j ↦ d i ⬝ᵥ (M *ᵥ d j) = 0) ∧
        (Pairwise fun i j ↦ d i ⬝ᵥ (N *ᵥ d j) = 0) :=
  Iff.rfl

/-- Every direction in a simultaneously `(M, N)`-conjugate family is nonzero. -/
theorem IsSimultaneousConjugate.ne_zero {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) (k : κ) : d k ≠ 0 :=
  h.1 k

/-- Pairwise `M`-conjugacy of a simultaneously `(M, N)`-conjugate family. -/
theorem IsSimultaneousConjugate.pairwise_left {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) :
    Pairwise fun i j ↦ d i ⬝ᵥ (M *ᵥ d j) = 0 :=
  h.2.1

/-- Pairwise `N`-conjugacy of a simultaneously `(M, N)`-conjugate family. -/
theorem IsSimultaneousConjugate.pairwise_right {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) :
    Pairwise fun i j ↦ d i ⬝ᵥ (N *ᵥ d j) = 0 :=
  h.2.2

/-- Off-diagonal `M`-bilinear products vanish for a simultaneously `(M, N)`-conjugate family. -/
theorem IsSimultaneousConjugate.dotProduct_left_eq_zero {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) {i j : κ} (hij : i ≠ j) :
    d i ⬝ᵥ (M *ᵥ d j) = 0 :=
  h.2.1 hij

/-- Off-diagonal `N`-bilinear products vanish for a simultaneously `(M, N)`-conjugate family. -/
theorem IsSimultaneousConjugate.dotProduct_right_eq_zero {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) {i j : κ} (hij : i ≠ j) :
    d i ⬝ᵥ (N *ᵥ d j) = 0 :=
  h.2.2 hij

/-- Simultaneous `(M, N)`-conjugacy is symmetric in the matrix pair `(M, N)`. -/
theorem IsSimultaneousConjugate.symm {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) :
    IsSimultaneousConjugate N M d :=
  ⟨h.1, h.2.2, h.2.1⟩

/-- Equivalence swapping the order of `(M, N)` in `PaperLib.Matrix.IsSimultaneousConjugate`. -/
theorem isSimultaneousConjugate_comm {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ} :
    IsSimultaneousConjugate M N d ↔ IsSimultaneousConjugate N M d :=
  ⟨IsSimultaneousConjugate.symm, IsSimultaneousConjugate.symm⟩

/-- Precomposing a simultaneously `(M, N)`-conjugate family with an injective index map preserves
simultaneous conjugacy. -/
theorem IsSimultaneousConjugate.comp_injective {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) {f : κ' → κ} (hf : Function.Injective f) :
    IsSimultaneousConjugate M N (d ∘ f) :=
  ⟨fun k ↦ h.ne_zero (f k),
    fun _ _ hij ↦ h.dotProduct_left_eq_zero (hf.ne hij),
    fun _ _ hij ↦ h.dotProduct_right_eq_zero (hf.ne hij)⟩

/-- Reindexing `d` along an equivalence `e : κ' ≃ κ` preserves simultaneous `(M, N)`-conjugacy. -/
theorem isSimultaneousConjugate_comp_equiv {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ} (e : κ' ≃ κ) :
    IsSimultaneousConjugate M N (d ∘ e) ↔ IsSimultaneousConjugate M N d :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Scaling each direction `d k` by a nonzero scalar `c k ≠ 0` preserves simultaneous
`(M, N)`-conjugacy. -/
theorem IsSimultaneousConjugate.smul_dir {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) {c : κ → ℝ} (hc : ∀ k, c k ≠ 0) :
    IsSimultaneousConjugate M N (fun k ↦ c k • d k) := by
  refine ⟨fun k ↦ smul_ne_zero (hc k) (h.ne_zero k), ?_, ?_⟩
  · intro i j hij
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      h.dotProduct_left_eq_zero hij, mul_zero, mul_zero]
  · intro i j hij
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      h.dotProduct_right_eq_zero hij, mul_zero, mul_zero]

/-- Replacing `M` by its transpose `Mᵀ` preserves simultaneous `(M, N)`-conjugacy because
`Pairwise` quantifies symmetrically over all ordered pairs `i ≠ j`. -/
theorem IsSimultaneousConjugate.transpose_left {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) :
    IsSimultaneousConjugate Mᵀ N d := by
  refine ⟨h.ne_zero, fun i j hij ↦ ?_, h.pairwise_right⟩
  dsimp only
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  exact h.dotProduct_left_eq_zero hij.symm

/-- Replacing `N` by its transpose `Nᵀ` preserves simultaneous `(M, N)`-conjugacy. -/
theorem IsSimultaneousConjugate.transpose_right {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) :
    IsSimultaneousConjugate M Nᵀ d :=
  (h.symm.transpose_left).symm

/-- Equivalence of simultaneous conjugacy under transposing the left matrix `M`. -/
theorem isSimultaneousConjugate_transpose_left_iff {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ} :
    IsSimultaneousConjugate Mᵀ N d ↔ IsSimultaneousConjugate M N d :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose_left,
    IsSimultaneousConjugate.transpose_left⟩

/-- Equivalence of simultaneous conjugacy under transposing the right matrix `N`. -/
theorem isSimultaneousConjugate_transpose_right_iff {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ} :
    IsSimultaneousConjugate M Nᵀ d ↔ IsSimultaneousConjugate M N d :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose_right,
    IsSimultaneousConjugate.transpose_right⟩

private lemma dotProduct_mulVec_congruence (W A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (W *ᵥ u) ⬝ᵥ (A *ᵥ (W *ᵥ v)) = u ⬝ᵥ ((Wᵀ * A * W) *ᵥ v) := by
  rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Transport of simultaneous conjugacy along a matrix `W` with injective `mulVec`: if `d` is
simultaneously `(Wᵀ * M * W, Wᵀ * N * W)`-conjugate, then `fun k ↦ W *ᵥ d k` is simultaneously
`(M, N)`-conjugate. -/
theorem IsSimultaneousConjugate.congruence {M N W : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (hW : Function.Injective W.mulVec)
    (h : IsSimultaneousConjugate (Wᵀ * M * W) (Wᵀ * N * W) d) :
    IsSimultaneousConjugate M N (fun k ↦ W *ᵥ d k) := by
  refine ⟨fun k hk ↦ h.ne_zero k (hW (by simpa only [mulVec_zero] using hk)), ?_, ?_⟩
  · intro i j hij
    rw [dotProduct_mulVec_congruence]
    exact h.dotProduct_left_eq_zero hij
  · intro i j hij
    rw [dotProduct_mulVec_congruence]
    exact h.dotProduct_right_eq_zero hij

/-- Any simultaneously `(M, N)`-conjugate family with `M` positive definite is linearly
independent over `ℝ`. -/
theorem IsSimultaneousConjugate.linearIndependent {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) (hM : M.PosDef) :
    LinearIndependent ℝ d := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hdot : d i ⬝ᵥ (M *ᵥ ∑ j ∈ s, c j • d j) = 0 := by rw [hc, mulVec_zero, dotProduct_zero]
  rw [mulVec_sum, dotProduct_sum] at hdot
  have hsingle : ∑ j ∈ s, d i ⬝ᵥ (M *ᵥ (c j • d j)) = c i * (d i ⬝ᵥ (M *ᵥ d i)) := by
    rw [Finset.sum_eq_single i]
    · rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    · intro j _ hji
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, h.dotProduct_left_eq_zero hji.symm, mul_zero]
    · intro hi'
      exact absurd hi hi'
  rw [hsingle] at hdot
  have hpos : 0 < d i ⬝ᵥ (M *ᵥ d i) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos (h.ne_zero i)
  exact (mul_eq_zero.mp hdot).resolve_right hpos.ne'

/-- When `M` is positive definite, the index cardinality of a finite simultaneously
`(M, N)`-conjugate family is at most `Fintype.card ι`. -/
theorem IsSimultaneousConjugate.card_le [Fintype κ] {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) (hM : M.PosDef) :
    Fintype.card κ ≤ Fintype.card ι := by
  simpa only [Module.finrank_fintype_fun_eq_card] using
    (h.linearIndependent hM).fintype_card_le_finrank

/-- An `ι`-indexed simultaneously `(M, N)`-conjugate family with `M` positive definite spans the
entire ambient coordinate space `ι → ℝ`. -/
theorem IsSimultaneousConjugate.span_eq_top {M N : Matrix ι ι ℝ} {d : ι → ι → ℝ}
    (h : IsSimultaneousConjugate M N d) (hM : M.PosDef) :
    Submodule.span ℝ (Set.range d) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (h.linearIndependent hM), Module.finrank_fintype_fun_eq_card]

end Basic

/-! ### Pencil & Scaling Invariance and Regularized Gram Pencils -/

section Pencil
variable {ι κ : Type*} [Fintype ι] {M N : Matrix ι ι ℝ} {d : κ → ι → ℝ}

/-- Scaling the second matrix `N` by any real scalar `a` preserves simultaneous
`(M, N)`-conjugacy. -/
theorem IsSimultaneousConjugate.smul_right (h : IsSimultaneousConjugate M N d) (a : ℝ) :
    IsSimultaneousConjugate M (a • N) d := by
  refine ⟨h.ne_zero, h.pairwise_left, fun i j hij ↦ ?_⟩
  dsimp only
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h.dotProduct_right_eq_zero hij, mul_zero]

/-- Scaling the first matrix `M` by any real scalar `a` preserves simultaneous
`(M, N)`-conjugacy. -/
theorem IsSimultaneousConjugate.smul_left (h : IsSimultaneousConjugate M N d) (a : ℝ) :
    IsSimultaneousConjugate (a • M) N d :=
  (h.symm.smul_right a).symm

/-- Negating the second matrix `N` preserves simultaneous `(M, N)`-conjugacy. -/
theorem IsSimultaneousConjugate.neg_right (h : IsSimultaneousConjugate M N d) :
    IsSimultaneousConjugate M (-N) d := by
  simpa only [neg_one_smul] using h.smul_right (-1)

/-- Negating the first matrix `M` preserves simultaneous `(M, N)`-conjugacy. -/
theorem IsSimultaneousConjugate.neg_left (h : IsSimultaneousConjugate M N d) :
    IsSimultaneousConjugate (-M) N d := by
  simpa only [neg_one_smul] using h.smul_left (-1)

/-- Off-diagonal bilinear products vanish for every linear combination `a • M + b • N` in the
pencil generated by `(M, N)`. -/
theorem IsSimultaneousConjugate.dotProduct_linear_combo_eq_zero
    (h : IsSimultaneousConjugate M N d) (a b : ℝ) {i j : κ} (hij : i ≠ j) :
    d i ⬝ᵥ ((a • M + b • N) *ᵥ d j) = 0 := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, h.dotProduct_left_eq_zero hij, h.dotProduct_right_eq_zero hij,
    mul_zero, mul_zero, add_zero]

/-- Any simultaneously `(M, N)`-conjugate family is pairwise conjugate with respect to every
matrix `a • M + b • N` in the linear pencil spanned by `M` and `N`. -/
theorem IsSimultaneousConjugate.pairwise_linear_combo
    (h : IsSimultaneousConjugate M N d) (a b : ℝ) :
    Pairwise fun i j ↦ d i ⬝ᵥ ((a • M + b • N) *ᵥ d j) = 0 :=
  fun _ _ hij ↦ h.dotProduct_linear_combo_eq_zero a b hij

/-- Any simultaneously `(M, N)`-conjugate family is pairwise conjugate with respect to every
shifted pencil matrix `M + a • N`. -/
theorem IsSimultaneousConjugate.pairwise_add_smul
    (h : IsSimultaneousConjugate M N d) (a : ℝ) :
    Pairwise fun i j ↦ d i ⬝ᵥ ((M + a • N) *ᵥ d j) = 0 := by
  simpa only [one_smul] using h.pairwise_linear_combo 1 a

/-- Simultaneous conjugacy transfers to any pair of matrices `(a₁ • M + b₁ • N, a₂ • M + b₂ • N)`
in the linear pencil generated by `(M, N)`. -/
theorem IsSimultaneousConjugate.linear_combo
    (h : IsSimultaneousConjugate M N d) (a₁ b₁ a₂ b₂ : ℝ) :
    IsSimultaneousConjugate (a₁ • M + b₁ • N) (a₂ • M + b₂ • N) d :=
  ⟨h.ne_zero, h.pairwise_linear_combo a₁ b₁, h.pairwise_linear_combo a₂ b₂⟩

/-- Adding a scalar multiple of `N` to the right factor preserves simultaneous conjugacy with
`M`. -/
theorem IsSimultaneousConjugate.add_smul_right
    (h : IsSimultaneousConjugate M N d) (a : ℝ) :
    IsSimultaneousConjugate M (M + a • N) d := by
  simpa only [one_smul, zero_smul, add_zero] using h.linear_combo 1 0 1 a

/-- Adding a scalar multiple of `N` to the left factor preserves simultaneous conjugacy with
`N`. -/
theorem IsSimultaneousConjugate.add_smul_left
    (h : IsSimultaneousConjugate M N d) (a : ℝ) :
    IsSimultaneousConjugate (M + a • N) N d := by
  simpa only [one_smul, zero_smul, zero_add] using h.linear_combo 1 a 0 1

/-- Along any finite linear combination `∑ k ∈ s, α k • d k` of simultaneously `(M, N)`-conjugate
directions, the quadratic form of every pencil member `a • M + b • N` decouples into a separable
sum of one-dimensional scalar terms. -/
theorem IsSimultaneousConjugate.dotProduct_linear_combo_sum_smul
    (h : IsSimultaneousConjugate M N d) (a b : ℝ) (s : Finset κ) (α : κ → ℝ) :
    (∑ i ∈ s, α i • d i) ⬝ᵥ ((a • M + b • N) *ᵥ ∑ j ∈ s, α j • d j) =
      ∑ k ∈ s, α k ^ 2 * (a * (d k ⬝ᵥ (M *ᵥ d k)) + b * (d k ⬝ᵥ (N *ᵥ d k))) := by
  classical
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mulVec_sum, dotProduct_sum, Finset.sum_eq_single i]
  · rw [smul_dotProduct, mulVec_smul, dotProduct_smul, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, sq, mul_assoc]
  · intro j _ hji
    rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      h.dotProduct_linear_combo_eq_zero a b hji.symm, mul_zero, mul_zero]
  · intro hi'
    exact absurd hi hi'

end Pencil

section RegularizedGramPencil

private lemma isSymm_transpose_mul_diagonal_mul {ι m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m ι ℝ) (ρ : m → ℝ) :
    (Aᵀ * Matrix.diagonal ρ * A).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

private lemma posDef_add_smul_one_aux {ι : Type*} [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) {σ : ℝ} (hσ : 0 < σ) :
    (P + σ • 1).PosDef :=
  PosDef.posSemidef_add hP (PosDef.one.smul hσ)

/-- For a positive semidefinite matrix `P`, strictly positive regularization parameter `σ > 0`,
constraint/feature matrix `A : Matrix m ι ℝ`, and nonnegative diagonal weights `ρ : m → ℝ`,
the regularized augmented Gram matrix `P + σ • 1 + Aᵀ * Matrix.diagonal ρ * A` is positive
definite. -/
theorem posDef_add_smul_one_add_transpose_mul_diagonal_mul
    {ι m : Type*} [DecidableEq ι] [Fintype m] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix m ι ℝ) {ρ : m → ℝ} (hρ : ∀ l, 0 ≤ ρ l) :
    (P + σ • 1 + Aᵀ * Matrix.diagonal ρ * A).PosDef := by
  have hGram : (Aᵀ * Matrix.diagonal ρ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hρ).conjTranspose_mul_mul_same A
  exact (posDef_add_smul_one_aux hP hσ).add_posSemidef hGram

end RegularizedGramPencil

/-! ### Simultaneous Congruence Diagonalization -/

section CongruenceDiagonalization

/-- **Simultaneous congruence diagonalization** of a real positive definite matrix `M` and a real
symmetric matrix `N`: there exist an invertible matrix `W : Matrix ι ι ℝ` and a real vector
`μ : ι → ℝ` such that `Wᵀ * M * W = 1` and `Wᵀ * N * W = Matrix.diagonal μ`. -/
theorem PosDef.exists_simultaneous_congruence_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.IsSymm) :
    ∃ (W : Matrix ι ι ℝ) (μ : ι → ℝ),
      IsUnit W ∧ Wᵀ * M * W = 1 ∧ Wᵀ * N * W = Matrix.diagonal μ := by
  let eig : ι → ℝ := hM.isHermitian.eigenvalues
  let U : Matrix ι ι ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hmul_UT : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hM_spec : M = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  let s : ι → ℝ := fun i ↦ (Real.sqrt (eig i))⁻¹
  let r : ι → ℝ := fun i ↦ Real.sqrt (eig i)
  let S : Matrix ι ι ℝ := U * Matrix.diagonal s * Uᵀ
  let Sinv : Matrix ι ι ℝ := U * Matrix.diagonal r * Uᵀ
  have hST : Sᵀ = S := by
    simp only [S, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hr_ne : ∀ i, r i ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)).ne'
  have hsr : Matrix.diagonal s * Matrix.diagonal r = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := ι) (α := ℝ) with i
    exact inv_mul_cancel₀ (hr_ne i)
  have hrs : Matrix.diagonal r * Matrix.diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := ι) (α := ℝ) with i
    exact mul_inv_cancel₀ (hr_ne i)
  have hS_mul_Sinv : S * Sinv = 1 := by
    calc S * Sinv
        = U * (Matrix.diagonal s * (Uᵀ * U * (Matrix.diagonal r * Uᵀ))) := by
            simp only [S, Sinv, Matrix.mul_assoc]
      _ = 1 := by
            rw [hUT_mul, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal s), hsr,
              Matrix.one_mul, hmul_UT]
  have hSinv_mul_S : Sinv * S = 1 := by
    calc Sinv * S
        = U * (Matrix.diagonal r * (Uᵀ * U * (Matrix.diagonal s * Uᵀ))) := by
            simp only [S, Sinv, Matrix.mul_assoc]
      _ = 1 := by
            rw [hUT_mul, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal r), hrs,
              Matrix.one_mul, hmul_UT]
  have hS_unit : IsUnit S := isUnit_iff_exists.mpr ⟨Sinv, hS_mul_Sinv, hSinv_mul_S⟩
  have hses : Matrix.diagonal s * Matrix.diagonal eig * Matrix.diagonal s = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    convert diagonal_one (n := ι) (α := ℝ) with i
    have hsq : r i * r i = eig i := Real.mul_self_sqrt (hM.eigenvalues_pos i).le
    have hsr_i : s i * r i = 1 := inv_mul_cancel₀ (hr_ne i)
    have hrs_i : r i * s i = 1 := mul_inv_cancel₀ (hr_ne i)
    calc s i * eig i * s i
        = (s i * r i) * (r i * s i) := by rw [← hsq]; ring
      _ = 1 := by rw [hsr_i, hrs_i, mul_one]
  have hSMS : S * M * S = 1 := by
    calc S * M * S
        = U * (Matrix.diagonal s * (Uᵀ * U *
            (Matrix.diagonal eig * (Uᵀ * U * (Matrix.diagonal s * Uᵀ))))) := by
              rw [hM_spec]; simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal eig * Matrix.diagonal s * Uᵀ) := by
              rw [hUT_mul, Matrix.one_mul, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hses, Matrix.one_mul, hmul_UT]
  let B : Matrix ι ι ℝ := S * N * S
  have hB_symm : B.IsSymm := by
    rw [IsSymm]
    simp only [B, transpose_mul, hST, hN.eq, Matrix.mul_assoc]
  have hB_herm : B.IsHermitian := isHermitian_iff_isSymm.mpr hB_symm
  let V : Matrix ι ι ℝ := (hB_herm.eigenvectorUnitary : Matrix ι ι ℝ)
  have hVT_mul : Vᵀ * V = 1 := by
    simpa [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB_herm.eigenvectorUnitary
  have hB_spec : Vᵀ * B * V = Matrix.diagonal hB_herm.eigenvalues := by
    simpa [V, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, Function.comp_def] using
      hB_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hV_unit : IsUnit V := Unitary.isUnit_coe
  refine ⟨S * V, hB_herm.eigenvalues, hS_unit.mul hV_unit, ?_, ?_⟩
  · calc (S * V)ᵀ * M * (S * V)
        = Vᵀ * (S * M * S) * V := by simp only [transpose_mul, hST, Matrix.mul_assoc]
      _ = 1 := by rw [hSMS, Matrix.mul_one, hVT_mul]
  · calc (S * V)ᵀ * N * (S * V)
        = Vᵀ * B * V := by simp only [B, transpose_mul, hST, Matrix.mul_assoc]
      _ = Matrix.diagonal hB_herm.eigenvalues := hB_spec

private lemma mulVec_single_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W A : Matrix ι ι ℝ) (i j : ι) :
    (W *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ (W *ᵥ Pi.single j (1 : ℝ))) = (Wᵀ * A * W) i j := by
  rw [dotProduct_mulVec_congruence, single_dotProduct, one_mul, mulVec_single_one, col_apply]

/-- For any positive definite `M` and symmetric `N`, there exist an `M`-orthonormal basis of
simultaneously `(M, N)`-conjugate directions `d : ι → ι → ℝ` and generalized Rayleigh values
`μ : ι → ℝ` such that `d i ⬝ᵥ (M *ᵥ d j) = δ_{ij}` and `d i ⬝ᵥ (N *ᵥ d j) = μ_i δ_{ij}`. -/
theorem PosDef.exists_orthonormal_rayleigh_isSimultaneousConjugate
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.IsSymm) :
    ∃ (d : ι → ι → ℝ) (μ : ι → ℝ),
      (∀ i j, d i ⬝ᵥ (M *ᵥ d j) = if i = j then 1 else 0) ∧
      (∀ i j, d i ⬝ᵥ (N *ᵥ d j) = if i = j then μ i else 0) ∧
      IsSimultaneousConjugate M N d := by
  obtain ⟨W, μ, _, hWM, hWN⟩ := PosDef.exists_simultaneous_congruence_diagonal hM hN
  let d : ι → ι → ℝ := fun k ↦ W *ᵥ Pi.single k 1
  have hdM : ∀ i j, d i ⬝ᵥ (M *ᵥ d j) = if i = j then 1 else 0 := fun i j ↦ by
    change (W *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ (W *ᵥ Pi.single j (1 : ℝ))) = _
    rw [mulVec_single_dotProduct_mulVec, hWM, Matrix.one_apply]
  have hdN : ∀ i j, d i ⬝ᵥ (N *ᵥ d j) = if i = j then μ i else 0 := fun i j ↦ by
    change (W *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (N *ᵥ (W *ᵥ Pi.single j (1 : ℝ))) = _
    rw [mulVec_single_dotProduct_mulVec, hWN, Matrix.diagonal_apply]
  refine ⟨d, μ, hdM, hdN, ?_, ?_, ?_⟩
  · intro k hk
    have h1 : d k ⬝ᵥ (M *ᵥ d k) = 1 := by simp only [hdM, ↓reduceIte]
    rw [hk, mulVec_zero, dotProduct_zero] at h1
    exact zero_ne_one h1
  · intro i j hij
    simp only [hdM, hij, ↓reduceIte]
  · intro i j hij
    simp only [hdN, hij, ↓reduceIte]

/-- **Simultaneous congruence diagonalization (conjugate-direction form)**: if `M` is positive
definite and `N` is symmetric, there exists an `ι`-indexed family `d : ι → ι → ℝ` that is
`M`-orthonormal (`d i ⬝ᵥ (M *ᵥ d j) = δ_{ij}`) and simultaneously `(M, N)`-conjugate. -/
theorem PosDef.exists_orthonormal_isSimultaneousConjugate
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.IsSymm) :
    ∃ d : ι → ι → ℝ,
      (∀ i j, d i ⬝ᵥ (M *ᵥ d j) = if i = j then 1 else 0) ∧
        IsSimultaneousConjugate M N d := by
  obtain ⟨d, _, hdM, _, hcd⟩ :=
    PosDef.exists_orthonormal_rayleigh_isSimultaneousConjugate hM hN
  exact ⟨d, hdM, hcd⟩

/-- Every real positive definite matrix `M` and symmetric matrix `N` admit a full `ι`-indexed
family of simultaneously `(M, N)`-conjugate directions. -/
theorem PosDef.exists_isSimultaneousConjugate
    {ι : Type*} [Fintype ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.IsSymm) :
    ∃ d : ι → ι → ℝ, IsSimultaneousConjugate M N d := by
  classical
  obtain ⟨d, _, hcd⟩ := PosDef.exists_orthonormal_isSimultaneousConjugate hM hN
  exact ⟨d, hcd⟩

/-- **Regularized Gram-pencil specialization**: for any positive semidefinite `P`, regularization
parameter `σ > 0`, matrix `A : Matrix m ι ℝ`, and diagonal weights `ρ : m → ℝ`, there exists a
`(P + σ • 1)`-orthonormal family `d : ι → ι → ℝ` that is simultaneously conjugate with respect to
`P + σ • 1` and `Aᵀ * Matrix.diagonal ρ * A`. -/
theorem PosSemidef.exists_isSimultaneousConjugate_add_smul_one_gram
    {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix m ι ℝ) (ρ : m → ℝ) :
    ∃ d : ι → ι → ℝ,
      (∀ i j, d i ⬝ᵥ ((P + σ • 1) *ᵥ d j) = if i = j then 1 else 0) ∧
        IsSimultaneousConjugate (P + σ • 1) (Aᵀ * Matrix.diagonal ρ * A) d :=
  PosDef.exists_orthonormal_isSimultaneousConjugate (posDef_add_smul_one_aux hP hσ)
    (isSymm_transpose_mul_diagonal_mul A ρ)

end CongruenceDiagonalization

/-! ### Nontrivial `Fin 2` Positive and Negative Witnesses -/

section Witnesses

private lemma sq_sum_pos_of_ne_zero_fin2 {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    0 < u 0 ^ 2 + u 1 ^ 2 := by
  by_contra! hle
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  apply hu
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- **Noncommuting positive witness on `Fin 2`**: the positive definite matrix
`M = [[1, 1], [1, 2]]` and symmetric matrix `N = [[0, 0], [0, 1]]` do not commute
(`M * N ≠ N * M`, so no orthogonal basis simultaneously diagonalizes them), yet the explicit
non-orthogonal directions `d 0 = (1, 0)` and `d 1 = (-1, 1)` satisfy
`IsSimultaneousConjugate M N d`. -/
theorem exists_noncommuting_isSimultaneousConjugate_fin2 :
    ∃ (M N : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → Fin 2 → ℝ),
      M.PosDef ∧ N.IsSymm ∧ M * N ≠ N * M ∧ IsSimultaneousConjugate M N d := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  let d : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 1]]
  have hM_herm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_pd : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := sq_sum_pos_of_ne_zero_fin2 hx
    have hquad : star x ⬝ᵥ (M *ᵥ x) = (x 0 + x 1) ^ 2 + x 1 ^ 2 := by
      simp [M, Fin.sum_univ_two, dotProduct, mulVec]
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : 0 < x 0 ^ 2 := by simpa [hx1] using hpos
      simpa [hx1] using hx0
    · have hx1_sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (x 0 + x 1)]
  have hN_symm : N.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N]
  have h_noncomm : M * N ≠ N * M := by
    intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [M, N, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hd_conj : IsSimultaneousConjugate M N d := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      fin_cases k
      · have h0 := congrFun hk 0
        simp [d] at h0
      · have h1 := congrFun hk 1
        simp [d] at h1
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [d, M, Fin.sum_univ_two, dotProduct, mulVec]
      · simp [d, M, Fin.sum_univ_two, dotProduct, mulVec]
      · exact absurd rfl hij
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [d, N, Fin.sum_univ_two, dotProduct, mulVec]
      · simp [d, N, Fin.sum_univ_two, dotProduct, mulVec]
      · exact absurd rfl hij
  exact ⟨M, N, d, hM_pd, hN_symm, h_noncomm, hd_conj⟩

/-- **Concrete skew-symmetric obstruction on `Fin 2`**: for `M = 1` (positive definite) and the
skew-symmetric rotation generator `N = [[0, 1], [-1, 0]]` (`¬ N.IsSymm`), no two-vector family
`d : Fin 2 → Fin 2 → ℝ` satisfies `IsSimultaneousConjugate 1 N d`. -/
theorem not_exists_isSimultaneousConjugate_one_skewSymm_fin2 :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      ¬ (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]).IsSymm ∧
      ¬ ∃ d : Fin 2 → Fin 2 → ℝ,
        IsSimultaneousConjugate (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]) d := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  refine ⟨PosDef.one, ?_, ?_⟩
  · intro hsymm
    have h01 := congrFun (congrFun hsymm.eq 0) 1
    norm_num [N] at h01
  · rintro ⟨d, hd⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hM01 : d 0 0 * d 1 0 + d 0 1 * d 1 1 = 0 := by
      simpa [Fin.sum_univ_two, dotProduct, one_mulVec] using hd.dotProduct_left_eq_zero h01
    have hN01 : d 0 0 * d 1 1 - d 0 1 * d 1 0 = 0 := by
      have hraw := hd.dotProduct_right_eq_zero h01
      simp only [Fin.sum_univ_two, dotProduct, mulVec, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, neg_mul, zero_add,
        add_zero] at hraw
      linarith
    have hprod_zero :
        (d 0 0 ^ 2 + d 0 1 ^ 2) * (d 1 0 ^ 2 + d 1 1 ^ 2) = 0 := by
      calc (d 0 0 ^ 2 + d 0 1 ^ 2) * (d 1 0 ^ 2 + d 1 1 ^ 2)
          = (d 0 0 * d 1 0 + d 0 1 * d 1 1) ^ 2 +
              (d 0 0 * d 1 1 - d 0 1 * d 1 0) ^ 2 := by ring
        _ = 0 := by rw [hM01, hN01]; norm_num
    have hpos :
        0 < (d 0 0 ^ 2 + d 0 1 ^ 2) * (d 1 0 ^ 2 + d 1 1 ^ 2) :=
      mul_pos (sq_sum_pos_of_ne_zero_fin2 (hd.ne_zero 0))
        (sq_sum_pos_of_ne_zero_fin2 (hd.ne_zero 1))
    exact hpos.ne' hprod_zero

/-- **Sharpness of `N.IsSymm` in `PosDef.exists_isSimultaneousConjugate`**: there exist a positive
definite `M : Matrix (Fin 2) (Fin 2) ℝ` and a non-symmetric `N : Matrix (Fin 2) (Fin 2) ℝ` admitting
no `Fin 2`-indexed simultaneously `(M, N)`-conjugate family. -/
theorem exists_not_isSimultaneousConjugate_of_not_isSymm_fin2 :
    ∃ M N : Matrix (Fin 2) (Fin 2) ℝ,
      M.PosDef ∧ ¬ N.IsSymm ∧
        ¬ ∃ d : Fin 2 → Fin 2 → ℝ, IsSimultaneousConjugate M N d :=
  ⟨1, Matrix.of ![![0, 1], ![-1, 0]], not_exists_isSimultaneousConjugate_one_skewSymm_fin2⟩

/-- **Sharpness of `M.PosDef` in `PosDef.exists_isSimultaneousConjugate`**: there exist two
symmetric, invertible, indefinite matrices `M, N : Matrix (Fin 2) (Fin 2) ℝ` admitting no
`Fin 2`-indexed simultaneously `(M, N)`-conjugate family over `ℝ`. -/
theorem exists_not_isSimultaneousConjugate_of_isSymm_indefinite_fin2 :
    ∃ M N : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsSymm ∧ N.IsSymm ∧ IsUnit M ∧ IsUnit N ∧ ¬ M.PosDef ∧
        ¬ ∃ d : Fin 2 → Fin 2 → ℝ, IsSimultaneousConjugate M N d := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hN_symm : N.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hM_sq : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hN_sq : N * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_unit : IsUnit M := isUnit_iff_exists.mpr ⟨M, hM_sq, hM_sq⟩
  have hN_unit : IsUnit N := isUnit_iff_exists.mpr ⟨N, hN_sq, hN_sq⟩
  have hM_not_pd : ¬ M.PosDef := by
    intro hpd
    have hdiag : (0 : ℝ) < M 1 1 := hpd.diag_pos
    norm_num [M] at hdiag
  refine ⟨M, N, hM_symm, hN_symm, hM_unit, hN_unit, hM_not_pd, ?_⟩
  rintro ⟨d, hd⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hM01 : d 0 0 * d 1 0 - d 0 1 * d 1 1 = 0 := by
    have hraw := hd.dotProduct_left_eq_zero h01
    dsimp only [M] at hraw
    simp only [Fin.sum_univ_two, dotProduct, mulVec, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, neg_mul, add_zero,
      zero_add] at hraw
    linarith
  have hN01 : d 0 0 * d 1 1 + d 0 1 * d 1 0 = 0 := by
    have hraw := hd.dotProduct_right_eq_zero h01
    dsimp only [N] at hraw
    simp only [Fin.sum_univ_two, dotProduct, mulVec, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add] at hraw
    linarith
  have hprod_zero :
      (d 0 0 ^ 2 + d 0 1 ^ 2) * (d 1 0 ^ 2 + d 1 1 ^ 2) = 0 := by
    calc (d 0 0 ^ 2 + d 0 1 ^ 2) * (d 1 0 ^ 2 + d 1 1 ^ 2)
        = (d 0 0 * d 1 0 - d 0 1 * d 1 1) ^ 2 +
            (d 0 0 * d 1 1 + d 0 1 * d 1 0) ^ 2 := by ring
      _ = 0 := by rw [hM01, hN01]; norm_num
  have hpos :
      0 < (d 0 0 ^ 2 + d 0 1 ^ 2) * (d 1 0 ^ 2 + d 1 1 ^ 2) :=
    mul_pos (sq_sum_pos_of_ne_zero_fin2 (hd.ne_zero 0))
      (sq_sum_pos_of_ne_zero_fin2 (hd.ne_zero 1))
  exact hpos.ne' hprod_zero

end Witnesses

end PaperLib.Matrix
