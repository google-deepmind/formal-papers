module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular-Value Perturbation Around Orthogonal Matrices

Singular-value and spectral-norm identities for real matrices with orthonormal columns and real
orthogonal matrices, Weyl singular-value bounds around an orthogonal matrix, the exact Gram-defect
rank identity and sharp `2 * M.rank` bound on singular values of `R + M` differing from `1`
(Horn & Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013, Chapter 7), and
concrete sharpness witnesses under standard Lean axioms.

## Main declarations

* `Matrix.singularValue_one_of_lt`, `Matrix.spectralNorm_one`,
  `Matrix.IsOrthonormalCols.singularValue_eq_one`, `Matrix.IsOrthonormalCols.spectralNorm_eq_one`:
  unit singular values and unit spectral norm for `1` and orthonormal-column matrices.
* `Matrix.isOrthonormalCols_of_mem_orthogonalGroup`,
  `Matrix.singularValue_of_mem_orthogonalGroup`, `Matrix.spectralNorm_of_mem_orthogonalGroup`,
  `Matrix.singularValue_mul_of_mem_orthogonalGroup_left`,
  `Matrix.singularValue_mul_of_mem_orthogonalGroup_right`,
  `Matrix.spectralNorm_mul_of_mem_orthogonalGroup_left`,
  `Matrix.spectralNorm_mul_of_mem_orthogonalGroup_right`: unit singular values, spectral norm, and
  two-sided orthogonal invariance for `Matrix.orthogonalGroup`.
* `Matrix.abs_singularValue_sub_one_le_of_mem_orthogonalGroup`,
  `Matrix.abs_singularValue_sub_one_le_frobenius_norm_of_mem_orthogonalGroup`: Weyl perturbation
  bounds for singular values of `R + M` around `R ∈ Matrix.orthogonalGroup n ℝ`.
* `Matrix.card_singularValue_ne_one_eq_rank_of_mem_orthogonalGroup`,
  `Matrix.card_singularValue_ne_one_le_two_mul_rank`,
  `Matrix.le_card_singularValue_eq_one_of_mem_orthogonalGroup`,
  `Matrix.card_singularValue_fin_ne_one_le_two_mul_rank`,
  `Matrix.le_card_singularValue_fin_eq_one_of_mem_orthogonalGroup`: exact Gram-defect rank
  identity and `2 * M.rank` perturbation bounds on finite index types and `Fin d`.
* `Matrix.exists_orthogonal_add_rank_one_two_singularValues_ne_one_fin_three`,
  `Matrix.exists_orthogonal_add_rank_one_zero_singularValues_ne_one_fin_three`,
  `Matrix.mem_orthogonalGroup_one_and_spectralNorm_eq_zero_fin_zero`: sharpness and non-vacuity
  witnesses under standard Lean axioms.

## References

* Alex Massucco, Davide Murari, Carola-Bibiane Schönlieb, *Deep Network Trainability via
  Persistent Subspace Orthogonality*, arXiv:2508.02882 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Private Euclidean and Counting Helpers -/

section PrivateHelpers

private theorem one_toEuclideanLin_eq_id {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ).toEuclideanLin = LinearMap.id := by
  ext x i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem mul_toEuclideanLin_eq_comp {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem transpose_toEuclideanLin_eq_adjoint {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private theorem eigenvalues_one_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n)
    (i : Fin (Fintype.card n)) :
    (1 : Matrix n n ℝ).toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues hn i = 1 := by
  let T := (1 : Matrix n n ℝ).toEuclideanLin
  let hS := T.isSymmetric_adjoint_comp_self
  let b := hS.eigenvectorBasis hn
  have hS_id : LinearMap.adjoint T ∘ₗ T = LinearMap.id := by
    dsimp only [T]; rw [one_toEuclideanLin_eq_id, LinearMap.adjoint_id, LinearMap.id_comp]
  have happ : (LinearMap.adjoint T ∘ₗ T) (b i) = hS.eigenvalues hn i • b i :=
    hS.apply_eigenvectorBasis hn i
  have hbi : (LinearMap.adjoint T ∘ₗ T) (b i) = b i := by rw [hS_id, LinearMap.id_apply]
  rw [hbi] at happ
  have hnorm : ⟪b i, b i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  simpa only [real_inner_smul_left, hnorm, mul_one] using (congrArg (⟪·, b i⟫_ℝ) happ).symm

private theorem card_filter_fin_eq_card_filter_fintypeCard {d : ℕ} (P : ℕ → Prop)
    [DecidablePred P] :
    (Finset.filter (fun i : Fin d ↦ P i) Finset.univ).card =
      (Finset.filter (fun i : Fin (Fintype.card (Fin d)) ↦ P i) Finset.univ).card := by
  refine Finset.card_bij (fun i _ ↦ (finCongr (Fintype.card_fin d)).symm i) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i₁ _ i₂ _ h; exact (finCongr (Fintype.card_fin d)).symm.injective h
  · intro j hj; exact ⟨finCongr (Fintype.card_fin d) j, by simpa using hj, by simp⟩

private theorem single_mulVec_apply_fin_three (i₀ j₀ : Fin 3) (c : ℝ) (x : Fin 3 → ℝ) :
    Matrix.single i₀ j₀ c *ᵥ x = (c * x j₀) • (Pi.single i₀ (1 : ℝ) : Fin 3 → ℝ) := by
  ext i; by_cases hi : i = i₀
  · subst hi; simp [Matrix.mulVec, dotProduct, Matrix.single]
  · simp [Matrix.mulVec, dotProduct, Matrix.single, Ne.symm hi]

private theorem rank_single_fin_three (i₀ j₀ : Fin 3) {c : ℝ} (hc : c ≠ 0) :
    (Matrix.single i₀ j₀ c).rank = 1 := by
  let e₀ : Fin 3 → ℝ := Pi.single i₀ 1
  let e₁ : Fin 3 → ℝ := Pi.single j₀ 1
  have hrange : LinearMap.range (Matrix.single i₀ j₀ c).mulVecLin = ℝ ∙ e₀ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩; rw [Matrix.mulVecLin_apply, single_mulVec_apply_fin_three]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨c⁻¹ • e₁, ?_⟩
      rw [Matrix.mulVecLin_apply, single_mulVec_apply_fin_three]; simp [e₀, e₁, hc]
  have hne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h i₀
  rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_singleton hne]

end PrivateHelpers

/-! ### 1. Singular Values and Spectral Norm of Orthonormal-Column and Orthogonal Matrices -/

section SingularValuesAndOrthogonalGroup

/-- Every singular value of `(1 : Matrix n n ℝ)` at index `k < Fintype.card n` equals `1`. -/
theorem singularValue_one_of_lt {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (hk : k < Fintype.card n) : (1 : Matrix n n ℝ).singularValue k = 1 := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  rw [singularValue_def, (1 : Matrix n n ℝ).toEuclideanLin.singularValues_of_lt hn hk,
    eigenvalues_one_toEuclideanLin hn ⟨k, hk⟩, Real.sqrt_one]

/-- On a nonempty finite index type `n`, the identity matrix has spectral norm `1`. -/
@[simp] theorem spectralNorm_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    spectralNorm (1 : Matrix n n ℝ) = 1 := by
  rw [← singularValue_zero_eq_spectralNorm]
  exact singularValue_one_of_lt Fintype.card_pos

/-- For `U : Matrix m n ℝ` with orthonormal columns, `U.singularValue k = 1` whenever
`k < Fintype.card n`. -/
theorem IsOrthonormalCols.singularValue_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) {k : ℕ}
    (hk : k < Fintype.card n) : U.singularValue k = 1 := by
  rw [← Matrix.mul_one U, hU.singularValue_mul_left, singularValue_one_of_lt hk]

/-- On a nonempty column index type `n`, any `U : Matrix m n ℝ` with orthonormal columns has
`spectralNorm U = 1`. -/
theorem IsOrthonormalCols.spectralNorm_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) :
    spectralNorm U = 1 := by
  rw [← singularValue_zero_eq_spectralNorm]
  exact hU.singularValue_eq_one Fintype.card_pos

/-- Every orthogonal matrix `R ∈ Matrix.orthogonalGroup n ℝ` has orthonormal columns. -/
theorem isOrthonormalCols_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) : R.IsOrthonormalCols :=
  isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n ℝ).mp hR)

/-- Every singular value of `R ∈ Matrix.orthogonalGroup n ℝ` at index `k < Fintype.card n`
equals `1`. -/
theorem singularValue_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) {k : ℕ}
    (hk : k < Fintype.card n) : R.singularValue k = 1 :=
  (isOrthonormalCols_of_mem_orthogonalGroup hR).singularValue_eq_one hk

/-- On a nonempty finite index type `n`, every `R ∈ Matrix.orthogonalGroup n ℝ` satisfies
`spectralNorm R = 1`. -/
theorem spectralNorm_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {R : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) : spectralNorm R = 1 :=
  (isOrthonormalCols_of_mem_orthogonalGroup hR).spectralNorm_eq_one

/-- Left multiplication by `R ∈ Matrix.orthogonalGroup m ℝ` preserves all singular values. -/
theorem singularValue_mul_of_mem_orthogonalGroup_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {R : Matrix m m ℝ} (hR : R ∈ Matrix.orthogonalGroup m ℝ)
    (A : Matrix m n ℝ) (k : ℕ) : (R * A).singularValue k = A.singularValue k :=
  (isOrthonormalCols_of_mem_orthogonalGroup hR).singularValue_mul_left A k

/-- Right multiplication by `R ∈ Matrix.orthogonalGroup n ℝ` preserves all singular values. -/
theorem singularValue_mul_of_mem_orthogonalGroup_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {R : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ)
    (A : Matrix m n ℝ) (k : ℕ) : (A * R).singularValue k = A.singularValue k := by
  have hRT : Rᵀ.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff n ℝ).mp hR
  simpa only [transpose_transpose] using hRT.singularValue_mul_transpose_right A k

/-- Left multiplication by `R ∈ Matrix.orthogonalGroup m ℝ` preserves `Matrix.spectralNorm`. -/
theorem spectralNorm_mul_of_mem_orthogonalGroup_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {R : Matrix m m ℝ} (hR : R ∈ Matrix.orthogonalGroup m ℝ)
    (A : Matrix m n ℝ) : spectralNorm (R * A) = spectralNorm A := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm,
    singularValue_mul_of_mem_orthogonalGroup_left hR]

/-- Right multiplication by `R ∈ Matrix.orthogonalGroup n ℝ` preserves `Matrix.spectralNorm`. -/
theorem spectralNorm_mul_of_mem_orthogonalGroup_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {R : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ)
    (A : Matrix m n ℝ) : spectralNorm (A * R) = spectralNorm A := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm,
    singularValue_mul_of_mem_orthogonalGroup_right hR]

end SingularValuesAndOrthogonalGroup

/-! ### 2. Weyl Perturbation Bounds Around an Orthogonal Matrix -/

section WeylOrthogonalPerturbation

/-- **Weyl's singular-value bound around an orthogonal matrix (spectral norm)**: for
`R ∈ Matrix.orthogonalGroup n ℝ` and `k < Fintype.card n`,
`|(R + M).singularValue k - 1| ≤ spectralNorm M`. -/
theorem abs_singularValue_sub_one_le_of_mem_orthogonalGroup {n : Type*} [Fintype n]
    [DecidableEq n] {R M : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) {k : ℕ}
    (hk : k < Fintype.card n) : |(R + M).singularValue k - 1| ≤ spectralNorm M := by
  have hweyl := abs_singularValue_sub_le (R + M) R k
  rwa [singularValue_of_mem_orthogonalGroup hR hk, add_sub_cancel_left] at hweyl

open scoped Matrix.Norms.Frobenius in
/-- **Weyl's singular-value bound around an orthogonal matrix (Frobenius norm)**: for
`R ∈ Matrix.orthogonalGroup n ℝ` and `k < Fintype.card n`,
`|(R + M).singularValue k - 1| ≤ ‖M‖`. -/
theorem abs_singularValue_sub_one_le_frobenius_norm_of_mem_orthogonalGroup {n : Type*}
    [Fintype n] [DecidableEq n] {R M : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ)
    {k : ℕ} (hk : k < Fintype.card n) : |(R + M).singularValue k - 1| ≤ ‖M‖ :=
  (abs_singularValue_sub_one_le_of_mem_orthogonalGroup hR hk).trans
    (spectralNorm_le_frobenius_norm M)

end WeylOrthogonalPerturbation

/-! ### 3. Gram-Defect Rank Identity and Rank-Limited Singular-Value Perturbation -/

section RankLimitedPerturbation

/-- **Exact Gram-defect rank identity around an orthogonal matrix**: for
`R ∈ Matrix.orthogonalGroup n ℝ` and `M : Matrix n n ℝ`, the number of indices
`i : Fin (Fintype.card n)` with `(R + M).singularValue i ≠ 1` equals the rank of the symmetric
Gram-defect matrix `Rᵀ * M + Mᵀ * (R + M) = (R + M)ᵀ * (R + M) - 1`. -/
theorem card_singularValue_ne_one_eq_rank_of_mem_orthogonalGroup {n : Type*} [Fintype n]
    [DecidableEq n] {R M : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) :
    ((Finset.univ : Finset (Fin (Fintype.card n))).filter
      (fun i : Fin (Fintype.card n) ↦ (R + M).singularValue i ≠ 1)).card =
      (Rᵀ * M + Mᵀ * (R + M)).rank := by
  let N : Matrix n n ℝ := R + M
  let Δ : Matrix n n ℝ := Rᵀ * M + Mᵀ * N
  let T := N.toEuclideanLin
  let S := LinearMap.adjoint T ∘ₗ T
  have hS : S.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  have hNTN : Nᵀ * N = 1 + Δ := by
    dsimp only [N, Δ]
    rw [transpose_add, add_mul, mul_add, (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hR, add_assoc]
  have hS_eq : S = LinearMap.id + Δ.toEuclideanLin := by
    dsimp only [S, T]
    rw [← transpose_toEuclideanLin_eq_adjoint, ← mul_toEuclideanLin_eq_comp, hNTN, map_add,
      one_toEuclideanLin_eq_id]
  have heig_ker : Module.End.eigenspace S (1 : ℝ) = LinearMap.ker Δ.toEuclideanLin := by
    ext w
    rw [Module.End.mem_eigenspace_iff, one_smul, hS_eq, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.mem_ker, add_eq_left]
  have hval_iff : ∀ i : Fin (Fintype.card n),
      N.singularValue i = 1 ↔ hS.eigenvalues hn i = 1 := fun i ↦ by
    rw [← T.sq_singularValues_fin hn i, ← singularValue_def]
    exact ⟨fun h ↦ by rw [h, one_pow],
      fun h ↦ (sq_eq_sq₀ (singularValue_nonneg N i) zero_le_one).mp (by rw [h, one_pow])⟩
  have hcard_eq :
      ((Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ N.singularValue i = 1)).card =
        Module.finrank ℝ (LinearMap.ker Δ.toEuclideanLin) := by
    have hfilt : (Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ N.singularValue i = 1) =
        (Finset.univ : Finset (Fin (Fintype.card n))).filter
          (fun i : Fin (Fintype.card n) ↦ hS.eigenvalues hn i = 1) :=
      Finset.filter_congr fun i _ ↦ hval_iff i
    rw [hfilt, ← heig_ker]
    exact hS.card_filter_eigenvalues_eq hn (1 : ℝ)
  have hpart :
      ((Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ N.singularValue i = 1)).card +
      ((Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ N.singularValue i ≠ 1)).card = Fintype.card n := by
    simpa only [ne_eq, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (Fintype.card n))))
        (fun i : Fin (Fintype.card n) ↦ N.singularValue i = 1)
  have hrn := LinearMap.finrank_range_add_finrank_ker Δ.toEuclideanLin
  rw [hn, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrn
  dsimp only [N, Δ] at hpart hcard_eq hrn
  omega

/-- **Rank-limited singular-value perturbation around an orthogonal matrix**: for
`R ∈ Matrix.orthogonalGroup n ℝ` and `M : Matrix n n ℝ`, at most `2 * M.rank` singular values
of `R + M` (indexed by `Fin (Fintype.card n)`) differ from `1`. -/
theorem card_singularValue_ne_one_le_two_mul_rank {n : Type*} [Fintype n] [DecidableEq n]
    {R M : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) :
    ((Finset.univ : Finset (Fin (Fintype.card n))).filter
      (fun i : Fin (Fintype.card n) ↦ (R + M).singularValue i ≠ 1)).card ≤ 2 * M.rank :=
  calc
    ((Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ (R + M).singularValue i ≠ 1)).card
      = (Rᵀ * M + Mᵀ * (R + M)).rank :=
        card_singularValue_ne_one_eq_rank_of_mem_orthogonalGroup hR
    _ ≤ (Rᵀ * M).rank + (Mᵀ * (R + M)).rank := Matrix.rank_add_le _ _
    _ ≤ M.rank + Mᵀ.rank :=
        Nat.add_le_add (Matrix.rank_mul_le_right _ _) (Matrix.rank_mul_le_left _ _)
    _ = 2 * M.rank := by rw [Matrix.rank_transpose, two_mul]

/-- Complementary lower bound: for `R ∈ Matrix.orthogonalGroup n ℝ` and `M : Matrix n n ℝ`, at
least `Fintype.card n - 2 * M.rank` singular values of `R + M` equal `1`. -/
theorem le_card_singularValue_eq_one_of_mem_orthogonalGroup {n : Type*} [Fintype n]
    [DecidableEq n] {R M : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) :
    Fintype.card n - 2 * M.rank ≤
      ((Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ (R + M).singularValue i = 1)).card := by
  have hpart :
      ((Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ (R + M).singularValue i = 1)).card +
      ((Finset.univ : Finset (Fin (Fintype.card n))).filter
        (fun i : Fin (Fintype.card n) ↦ (R + M).singularValue i ≠ 1)).card =
      Fintype.card n := by
    simpa only [ne_eq, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (Fintype.card n))))
        (fun i : Fin (Fintype.card n) ↦ (R + M).singularValue i = 1)
  have hle := card_singularValue_ne_one_le_two_mul_rank (M := M) hR
  omega

/-- `Fin d`-indexed rank-limited singular-value perturbation bound around
`R ∈ Matrix.orthogonalGroup (Fin d) ℝ`: at most `2 * M.rank` singular values of `R + M` differ
from `1`. -/
theorem card_singularValue_fin_ne_one_le_two_mul_rank {d : ℕ}
    {R M : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ((Finset.univ : Finset (Fin d)).filter
      (fun i : Fin d ↦ (R + M).singularValue i ≠ 1)).card ≤ 2 * M.rank := by
  rw [card_filter_fin_eq_card_filter_fintypeCard (fun k ↦ (R + M).singularValue k ≠ 1)]
  exact card_singularValue_ne_one_le_two_mul_rank hR

/-- `Fin d`-indexed complementary lower bound around `R ∈ Matrix.orthogonalGroup (Fin d) ℝ`: at
least `d - 2 * M.rank` singular values of `R + M` equal `1`. -/
theorem le_card_singularValue_fin_eq_one_of_mem_orthogonalGroup {d : ℕ}
    {R M : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    d - 2 * M.rank ≤
      ((Finset.univ : Finset (Fin d)).filter
        (fun i : Fin d ↦ (R + M).singularValue i = 1)).card := by
  rw [card_filter_fin_eq_card_filter_fintypeCard (fun k ↦ (R + M).singularValue k = 1)]
  simpa only [Fintype.card_fin] using le_card_singularValue_eq_one_of_mem_orthogonalGroup hR

end RankLimitedPerturbation

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section SharpnessWitnesses

/-- **Sharpness of the factor `2` in `2 * M.rank`**: on `Fin 3`, taking `R = 1` and the rank-one
nilpotent shear `M = Matrix.single 0 1 1` yields `R ∈ Matrix.orthogonalGroup (Fin 3) ℝ`,
`M.rank = 1`, and exactly `2` singular values of `R + M` different from `1`. -/
theorem exists_orthogonal_add_rank_one_two_singularValues_ne_one_fin_three :
    ∃ R M : Matrix (Fin 3) (Fin 3) ℝ,
      R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.rank = 1 ∧
        ((Finset.univ : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ (R + M).singularValue i ≠ 1)).card = 2 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := 1
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
  let e₀ : Fin 3 → ℝ := Pi.single 0 1
  let e₁ : Fin 3 → ℝ := Pi.single 1 1
  have hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := one_mem _
  refine ⟨R, M, hR, rank_single_fin_three 0 1 one_ne_zero, ?_⟩
  rw [card_filter_fin_eq_card_filter_fintypeCard (fun k ↦ (R + M).singularValue k ≠ 1),
    card_singularValue_ne_one_eq_rank_of_mem_orthogonalGroup hR]
  let Δ : Matrix (Fin 3) (Fin 3) ℝ := Rᵀ * M + Mᵀ * (R + M)
  change Δ.rank = 2
  have hΔ_apply : ∀ x : Fin 3 → ℝ, Δ *ᵥ x = x 1 • e₀ + (x 0 + x 1) • e₁ := fun x ↦ by
    ext k; fin_cases k <;>
      simp [Δ, R, M, e₀, e₁, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  have hrange : LinearMap.range Δ.mulVecLin = Submodule.span ℝ (Set.range ![e₀, e₁]) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, hΔ_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · refine ⟨e₁ - e₀, ?_⟩
        rw [Matrix.mulVecLin_apply, hΔ_apply]; ext k; fin_cases k <;> simp [e₀, e₁]
      · refine ⟨e₀, ?_⟩
        rw [Matrix.mulVecLin_apply, hΔ_apply]; ext k; fin_cases k <;> simp [e₀, e₁]
  have hli : LinearIndependent ℝ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j; rw [Fin.sum_univ_two] at hc
    fin_cases j <;> [simpa [e₀, e₁] using congrFun hc 0; simpa [e₀, e₁] using congrFun hc 1]
  rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Lower-range rank-one witness**: on `Fin 3`, taking `R = 1` and the rank-one reflection
perturbation `M = Matrix.single 0 0 (-2)` gives `R ∈ Matrix.orthogonalGroup (Fin 3) ℝ` and
`M.rank = 1`, while `R + M` remains orthogonal so `0` singular values differ from `1`. -/
theorem exists_orthogonal_add_rank_one_zero_singularValues_ne_one_fin_three :
    ∃ R M : Matrix (Fin 3) (Fin 3) ℝ,
      R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.rank = 1 ∧
        ((Finset.univ : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ (R + M).singularValue i ≠ 1)).card = 0 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := 1
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 (-2)
  have hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := one_mem _
  refine ⟨R, M, hR, rank_single_fin_three 0 0 (by norm_num), ?_⟩
  rw [card_filter_fin_eq_card_filter_fintypeCard (fun k ↦ (R + M).singularValue k ≠ 1),
    card_singularValue_ne_one_eq_rank_of_mem_orthogonalGroup hR]
  have hzero : Rᵀ * M + Mᵀ * (R + M) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, M, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  rw [hzero, Matrix.rank_zero]

/-- **Sharpness of `[Nonempty n]` for unit spectral norm**: on `Fin 0`, the identity matrix
belongs to `Matrix.orthogonalGroup (Fin 0) ℝ` yet has `spectralNorm = 0`. -/
theorem mem_orthogonalGroup_one_and_spectralNorm_eq_zero_fin_zero :
    (1 : Matrix (Fin 0) (Fin 0) ℝ) ∈ Matrix.orthogonalGroup (Fin 0) ℝ ∧
      spectralNorm (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 :=
  ⟨one_mem _, by rw [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℝ) 0, spectralNorm_zero]⟩

end SharpnessWitnesses

end Matrix
