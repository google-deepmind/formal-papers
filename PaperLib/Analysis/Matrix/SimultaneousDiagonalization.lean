module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.FieldTheory.Minpoly.Charpoly

/-!
# Simultaneous Diagonalization of Commuting Symmetric and Hermitian Operators and Matrices

This module develops simultaneous orthonormal, unitary, and orthogonal diagonalization for arbitrary
families of pairwise commuting symmetric linear operators and Hermitian or real symmetric matrices,
together with characteristic-polynomial root characterizations, necessity of commutativity, and
Kronecker block-pencil characteristic-polynomial factorizations.

## Main declarations

- `OrthonormalBasis.orthogonalSum`, `OrthonormalBasis.orthogonalSum_apply_inl`,
  `OrthonormalBasis.orthogonalSum_apply_inr`: orthonormal basis on a finite-dimensional inner
  product space obtained by gluing orthonormal bases of a subspace `W` and its orthogonal
  complement `Wᗮ`.
- `LinearMap.mapsTo_eigenspace_of_commute`, `LinearMap.commute_restrict`,
  `LinearMap.IsSymmetric.invariant_orthogonal`: invariance of eigenspaces and orthogonal complements
  under commuting and symmetric operators, and preservation of commutativity under restriction.
- `LinearMap.IsSymmetric.exists_common_eigenvectorBasis`,
  `LinearMap.IsSymmetric.exists_common_eigenvectorBasis_of_commute`: simultaneous orthonormal
  eigenbasis for an arbitrary family (and binary pair) of pairwise commuting symmetric operators on
  a finite-dimensional inner product space over `ℝ` or `ℂ`.
- `Matrix.commute_of_simultaneous_diag`, `Matrix.charpoly_eq_of_simultaneous_diag`,
  `Matrix.isRoot_charpoly_of_simultaneous_diag`,
  `Matrix.setOf_isRoot_charpoly_eq_range_of_simultaneous_diag`: commutativity and characteristic
  polynomial consequences of simultaneous diagonalizability over commutative rings and domains.
- `Matrix.IsHermitian.exists_common_eigenvectorBasis`,
  `Matrix.IsHermitian.exists_unitary_simultaneous_diag`,
  `Matrix.IsHermitian.commute_iff_exists_unitary_simultaneous_diag`: simultaneous unitary
  diagonalization and commutativity characterization for families of Hermitian matrices.
- `Matrix.IsSymm.exists_orthogonal_simultaneous_diag`,
  `Matrix.IsSymm.commute_iff_exists_orthogonal_simultaneous_diag`: simultaneous orthogonal
  diagonalization, characteristic-polynomial root identification, and commutativity characterization
  for families of real symmetric matrices.
- `Matrix.one_kronecker_add_sum_diagonal_kronecker_eq_reindex_blockDiagonal`,
  `Matrix.one_kronecker_add_sum_diagonal_kronecker_eq_sum_single`,
  `Matrix.kronecker_conj_one_kronecker_add_sum`,
  `Matrix.charpoly_one_kronecker_add_sum_diagonal_kronecker`,
  `Matrix.charpoly_one_kronecker_add_sum_of_simultaneous_diag`,
  `Matrix.charpoly_one_kronecker_add_sum_of_simultaneous_diag_gl`,
  `Matrix.charpoly_one_kronecker_add_finset_sum_of_commute_isSymm`,
  `Matrix.charpoly_one_kronecker_add_sum_of_commute_isSymm`,
  `Matrix.charpoly_one_kronecker_add_sum_of_commute_isHermitian`: similarity reduction and
  characteristic-polynomial factorization of Kronecker matrix pencils `1 ⊗ₖ A + ∑ i, W i ⊗ₖ M i`.
- `Matrix.exists_orthogonal_simultaneous_diag_fin_two`,
  `Matrix.not_exists_simultaneous_diag_pauli_fin_two`: concrete `2 × 2` non-diagonal example and
  non-commuting counterexample on `Fin 2`.

## Source correspondence

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, Section 1.3 and Section 4.1 (simultaneous unitary and orthogonal diagonalization of
  commuting Hermitian and real symmetric families); *Topics in Matrix Analysis*, Cambridge
  University Press, 1991, Section 4.2 (Kronecker products and block-diagonal similarity).

## References

* Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, *Modelling polarity-driven laminar
  patterns in bilayer tissues with mixed signalling mechanisms*, arXiv:2209.06753 (2022) (source
  licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2209.06753):
  https://github.com/joshwillmoore1/Mixed_Signal_mechanisms.
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace Kronecker

/-! ### Gluing Orthonormal Bases Across Orthogonal Complements -/

namespace OrthonormalBasis

section OrthogonalSum

variable {ι₁ ι₂ 𝕜 E : Type*} [Fintype ι₁] [Fintype ι₂] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma orthonormal_sumElim_orthogonal {W : Submodule 𝕜 E}
    (b₁ : OrthonormalBasis ι₁ 𝕜 W) (b₂ : OrthonormalBasis ι₂ 𝕜 Wᗮ) :
    Orthonormal 𝕜 (Sum.elim (fun i ↦ (b₁ i : E)) (fun j ↦ (b₂ j : E))) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i₁ | j₁) (i₂ | j₂)
  · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b₁.orthonormal i₁ i₂
  · have h0 : ⟪(b₂ j₂ : E), (b₁ i₁ : E)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' W (b₂ j₂ : E)).mp (b₂ j₂).property (b₁ i₁ : E) (b₁ i₁).property
    simpa using inner_eq_zero_symm.mp h0
  · have h0 : ⟪(b₂ j₁ : E), (b₁ i₂ : E)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' W (b₂ j₁ : E)).mp (b₂ j₁).property (b₁ i₂ : E) (b₁ i₂).property
    simpa using h0
  · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b₂.orthonormal j₁ j₂

section FiniteDimOrthogonalSum

variable [FiniteDimensional 𝕜 E]

private lemma span_sumElim_orthogonal_eq_top {W : Submodule 𝕜 E}
    (b₁ : OrthonormalBasis ι₁ 𝕜 W) (b₂ : OrthonormalBasis ι₂ 𝕜 Wᗮ) :
    ⊤ ≤ Submodule.span 𝕜 (Set.range (Sum.elim (fun i ↦ (b₁ i : E)) (fun j ↦ (b₂ j : E)))) := by
  have hli := (orthonormal_sumElim_orthogonal b₁ b₂).linearIndependent
  have hcard : Fintype.card (ι₁ ⊕ ι₂) = Module.finrank 𝕜 E := by
    rw [Fintype.card_sum, ← Module.finrank_eq_card_basis b₁.toBasis,
      ← Module.finrank_eq_card_basis b₂.toBasis, Submodule.finrank_add_finrank_orthogonal]
  have hfin :
      Module.finrank 𝕜
          (Submodule.span 𝕜 (Set.range (Sum.elim (fun i ↦ (b₁ i : E)) (fun j ↦ (b₂ j : E))))) =
        Module.finrank 𝕜 E := by
    rw [finrank_span_eq_card hli, hcard]
  exact (Submodule.eq_top_of_finrank_eq hfin).ge

/-- Orthonormal basis of a finite-dimensional inner product space `E` obtained by concatenating an
orthonormal basis `b₁` of a submodule `W` and an orthonormal basis `b₂` of its orthogonal
complement `Wᗮ`. -/
def orthogonalSum {W : Submodule 𝕜 E}
    (b₁ : OrthonormalBasis ι₁ 𝕜 W) (b₂ : OrthonormalBasis ι₂ 𝕜 Wᗮ) :
    OrthonormalBasis (ι₁ ⊕ ι₂) 𝕜 E :=
  (Module.Basis.mk
    (orthonormal_sumElim_orthogonal b₁ b₂).linearIndependent
    (span_sumElim_orthogonal_eq_top b₁ b₂)).toOrthonormalBasis
    (by
      rw [Module.Basis.coe_mk]
      exact orthonormal_sumElim_orthogonal b₁ b₂)

/-- Evaluating `OrthonormalBasis.orthogonalSum` on `Sum.inl i` returns `(b₁ i : E)`. -/
@[simp, grind =]
theorem orthogonalSum_apply_inl {W : Submodule 𝕜 E}
    (b₁ : OrthonormalBasis ι₁ 𝕜 W) (b₂ : OrthonormalBasis ι₂ 𝕜 Wᗮ) (i : ι₁) :
    b₁.orthogonalSum b₂ (Sum.inl i) = (b₁ i : E) := by
  simp [orthogonalSum]

/-- Evaluating `OrthonormalBasis.orthogonalSum` on `Sum.inr j` returns `(b₂ j : E)`. -/
@[simp, grind =]
theorem orthogonalSum_apply_inr {W : Submodule 𝕜 E}
    (b₁ : OrthonormalBasis ι₁ 𝕜 W) (b₂ : OrthonormalBasis ι₂ 𝕜 Wᗮ) (j : ι₂) :
    b₁.orthogonalSum b₂ (Sum.inr j) = (b₂ j : E) := by
  simp [orthogonalSum]

end FiniteDimOrthogonalSum

end OrthogonalSum

end OrthonormalBasis

/-! ### Invariant Subspaces and Simultaneous Diagonalization of Symmetric Operators -/

namespace LinearMap

section Invariance

/-- If two linear endomorphisms `T` and `S` commute, then every eigenspace of `T` is invariant
under `S`. -/
theorem mapsTo_eigenspace_of_commute {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T S : M →ₗ[R] M} (hcomm : Commute T S) (μ : R) :
    ∀ x ∈ Module.End.eigenspace T μ, S x ∈ Module.End.eigenspace T μ := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  calc
    T (S x) = (T * S) x := rfl
    _ = (S * T) x := by rw [hcomm.eq]
    _ = S (T x) := rfl
    _ = μ • S x := by rw [hx, map_smul]

/-- Restrictions of two commuting linear endomorphisms to a common invariant submodule commute. -/
theorem commute_restrict {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {T S : M →ₗ[R] M} (hcomm : Commute T S) {W : Submodule R M}
    (hTW : ∀ x ∈ W, T x ∈ W) (hSW : ∀ x ∈ W, S x ∈ W) :
    Commute (T.restrict hTW) (S.restrict hSW) := by
  ext ⟨x, hx⟩
  exact LinearMap.congr_fun hcomm.eq x

end Invariance

namespace IsSymmetric

section OrthogonalInvariance

/-- If a symmetric linear operator `T` on an inner product space leaves a submodule `W` invariant,
then `T` also leaves the orthogonal complement `Wᗮ` invariant. -/
theorem invariant_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {W : Submodule 𝕜 E} (hW : ∀ w ∈ W, T w ∈ W) :
    ∀ v ∈ Wᗮ, T v ∈ Wᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal'] at hv ⊢
  intro w hw
  rw [hT v w]
  exact hv (T w) (hW w hw)

end OrthogonalInvariance

section SimultaneousDiagonalization

/-- **Simultaneous orthonormal diagonalization of commuting symmetric operators**: for any index
type `ι` and any family `T : ι → E →ₗ[𝕜] E` of pairwise commuting symmetric linear operators on an
`n`-dimensional inner product space `E` over `𝕜` (`ℝ` or `ℂ`), there exist an orthonormal basis
`b : OrthonormalBasis (Fin n) 𝕜 E` and real eigenvalues `lam : ι → Fin n → ℝ` such that
`T i (b k) = (lam i k : 𝕜) • b k` for all `i : ι` and `k : Fin n`. -/
theorem exists_common_eigenvectorBasis {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) {T : ι → E →ₗ[𝕜] E}
    (hsym : ∀ i, (T i).IsSymmetric) (hcomm : ∀ i j, Commute (T i) (T j)) :
    ∃ (b : OrthonormalBasis (Fin n) 𝕜 E) (lam : ι → Fin n → ℝ),
      ∀ (i : ι) (k : Fin n), T i (b k) = (lam i k : 𝕜) • b k := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hscalar : ∀ i : ι, ∃ c : ℝ, ∀ x : E, T i x = (c : 𝕜) • x
    · refine ⟨(stdOrthonormalBasis 𝕜 E).reindex (finCongr hn),
        fun i _ ↦ Classical.choose (hscalar i), fun i k ↦ ?_⟩
      exact Classical.choose_spec (hscalar i) _
    · push Not at hscalar
      obtain ⟨i₀, hi₀⟩ := hscalar
      have hpos : 0 < n := by
        by_contra hn0
        have hzero : Module.finrank 𝕜 E = 0 := by omega
        have hsub : Subsingleton E := Module.finrank_zero_iff.mp hzero
        obtain ⟨x, hx⟩ := hi₀ 0
        exact hx (Subsingleton.elim _ _)
      let μ₀ : ℝ := (hsym i₀).eigenvalues hn ⟨0, hpos⟩
      let W : Submodule 𝕜 E := Module.End.eigenspace (T i₀) (μ₀ : 𝕜)
      have hμ₀ : Module.End.HasEigenvalue (T i₀) (μ₀ : 𝕜) :=
        (hsym i₀).hasEigenvalue_eigenvalues hn ⟨0, hpos⟩
      have hW_ne_bot : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμ₀
      have hW_pos : 0 < Module.finrank 𝕜 W :=
        Nat.pos_of_ne_zero fun h0 ↦ hW_ne_bot (Submodule.finrank_eq_zero.mp h0)
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        obtain ⟨x, hx⟩ := hi₀ μ₀
        have hxW : x ∈ W := htop ▸ Submodule.mem_top
        exact hx (Module.End.mem_eigenspace_iff.mp hxW)
      have hW_lt : Module.finrank 𝕜 W < n := hn ▸ Submodule.finrank_lt hW_ne_top
      have hdim_sum : Module.finrank 𝕜 W + Module.finrank 𝕜 Wᗮ = n := by
        rw [Submodule.finrank_add_finrank_orthogonal, hn]
      have hWperp_lt : Module.finrank 𝕜 Wᗮ < n := by omega
      have hW_inv : ∀ i, ∀ x ∈ W, T i x ∈ W := fun i ↦
        LinearMap.mapsTo_eigenspace_of_commute (hcomm i₀ i) (μ₀ : 𝕜)
      have hWperp_inv : ∀ i, ∀ x ∈ Wᗮ, T i x ∈ Wᗮ := fun i ↦
        (hsym i).invariant_orthogonal (hW_inv i)
      obtain ⟨b₁, lam₁, h₁⟩ := ih (Module.finrank 𝕜 W) hW_lt rfl
        (T := fun i ↦ (T i).restrict (hW_inv i))
        (fun i ↦ (hsym i).restrict_invariant (hW_inv i))
        (fun i j ↦ LinearMap.commute_restrict (hcomm i j) (hW_inv i) (hW_inv j))
      obtain ⟨b₂, lam₂, h₂⟩ := ih (Module.finrank 𝕜 Wᗮ) hWperp_lt rfl
        (T := fun i ↦ (T i).restrict (hWperp_inv i))
        (fun i ↦ (hsym i).restrict_invariant (hWperp_inv i))
        (fun i j ↦ LinearMap.commute_restrict (hcomm i j) (hWperp_inv i) (hWperp_inv j))
      let e : Fin (Module.finrank 𝕜 W) ⊕ Fin (Module.finrank 𝕜 Wᗮ) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr hdim_sum)
      refine ⟨(b₁.orthogonalSum b₂).reindex e,
        fun i k ↦ Sum.elim (lam₁ i) (lam₂ i) (e.symm k), fun i k ↦ ?_⟩
      dsimp only
      rw [OrthonormalBasis.reindex_apply]
      rcases hsum : e.symm k with k₁ | k₂
      · simpa using congrArg Subtype.val (h₁ i k₁)
      · simpa using congrArg Subtype.val (h₂ i k₂)

/-- Simultaneous orthonormal eigenbasis for two commuting symmetric operators `T` and `S` on an
`n`-dimensional inner product space over `𝕜` (`ℝ` or `ℂ`). -/
theorem exists_common_eigenvectorBasis_of_commute {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) {T S : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hcomm : Commute T S) :
    ∃ (b : OrthonormalBasis (Fin n) 𝕜 E) (μ ν : Fin n → ℝ),
      (∀ k, T (b k) = (μ k : 𝕜) • b k) ∧ (∀ k, S (b k) = (ν k : 𝕜) • b k) := by
  let F : Bool → E →ₗ[𝕜] E := fun b ↦ bif b then S else T
  have hF_sym : ∀ b, (F b).IsSymmetric := Bool.rec hT hS
  have hF_comm : ∀ b₁ b₂, Commute (F b₁) (F b₂) := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · exact Commute.refl T
    · exact hcomm
    · exact hcomm.symm
    · exact Commute.refl S
  obtain ⟨b, lam, hlam⟩ := exists_common_eigenvectorBasis hn hF_sym hF_comm
  exact ⟨b, lam false, lam true, hlam false, hlam true⟩

end SimultaneousDiagonalization

end IsSymmetric

end LinearMap

/-! ### Simultaneous Unitary and Orthogonal Diagonalization of Matrices -/

namespace Matrix

section GeneralConsequences

/-- Any two matrices over a commutative ring that are simultaneously diagonalizable by a common
invertible matrix `U` commute. -/
theorem commute_of_simultaneous_diag {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {U A B : Matrix m m R} {d₁ d₂ : m → R} (hU : IsUnit U)
    (hA : U⁻¹ * A * U = Matrix.diagonal d₁) (hB : U⁻¹ * B * U = Matrix.diagonal d₂) :
    Commute A B := by
  obtain ⟨u, rfl⟩ := hU
  let P : Matrix m m R := u
  let Q : Matrix m m R := ↑(u⁻¹)
  have hPQ : P * Q = 1 := u.val_inv
  have hQP : Q * P = 1 := u.inv_val
  have hinv : P⁻¹ = Q := (Matrix.coe_units_inv u).symm
  change P⁻¹ * A * P = Matrix.diagonal d₁ at hA
  change P⁻¹ * B * P = Matrix.diagonal d₂ at hB
  rw [hinv] at hA hB
  have hA' : A = P * Matrix.diagonal d₁ * Q := by
    calc
      A = (P * Q) * A * (P * Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Q * A * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal d₁ * Q := by rw [hA]
  have hB' : B = P * Matrix.diagonal d₂ * Q := by
    calc
      B = (P * Q) * B * (P * Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Q * B * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal d₂ * Q := by rw [hB]
  have hdiag : Matrix.diagonal d₁ * Matrix.diagonal d₂ =
      Matrix.diagonal d₂ * Matrix.diagonal d₁ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    exact mul_comm (d₁ k) (d₂ k)
  rw [commute_iff_eq, hA', hB']
  calc
    P * Matrix.diagonal d₁ * Q * (P * Matrix.diagonal d₂ * Q)
      = P * (Matrix.diagonal d₁ * (Q * P) * Matrix.diagonal d₂) * Q := by
        simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Q := by rw [hQP, Matrix.mul_one]
    _ = P * (Matrix.diagonal d₂ * Matrix.diagonal d₁) * Q := by rw [hdiag]
    _ = P * (Matrix.diagonal d₂ * (Q * P) * Matrix.diagonal d₁) * Q := by rw [hQP, Matrix.mul_one]
    _ = P * Matrix.diagonal d₂ * Q * (P * Matrix.diagonal d₁ * Q) := by
        simp only [Matrix.mul_assoc]

/-- If an invertible matrix `U` conjugates `A` to `Matrix.diagonal d`, then the characteristic
polynomial of `A` factors as `∏ k, (X - C (d k))`. -/
theorem charpoly_eq_of_simultaneous_diag {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {U A : Matrix m m R} {d : m → R} (hU : IsUnit U) (hA : U⁻¹ * A * U = Matrix.diagonal d) :
    A.charpoly = ∏ k : m, (X - C (d k)) := by
  obtain ⟨u, rfl⟩ := hU
  have hconj := Matrix.charpoly_units_conj' u A
  rw [hA, Matrix.charpoly_diagonal] at hconj
  exact hconj.symm

/-- Every diagonal entry produced by similarity diagonalization `U⁻¹ * A * U = Matrix.diagonal d`
over a commutative ring is a root of `A.charpoly`. -/
theorem isRoot_charpoly_of_simultaneous_diag {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {U A : Matrix m m R} {d : m → R} (hU : IsUnit U) (hA : U⁻¹ * A * U = Matrix.diagonal d)
    (k : m) : A.charpoly.IsRoot (d k) := by
  rw [Polynomial.IsRoot.def, charpoly_eq_of_simultaneous_diag hU hA, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Over an integral domain, if `U⁻¹ * A * U = Matrix.diagonal d` with `IsUnit U`, the set of roots
of `A.charpoly` is equal to `Set.range d`. -/
theorem setOf_isRoot_charpoly_eq_range_of_simultaneous_diag {m R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R] [IsDomain R]
    {U A : Matrix m m R} {d : m → R} (hU : IsUnit U) (hA : U⁻¹ * A * U = Matrix.diagonal d) :
    {μ : R | A.charpoly.IsRoot μ} = Set.range d := by
  ext μ
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, charpoly_eq_of_simultaneous_diag hU hA,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

end GeneralConsequences

namespace IsHermitian

/-- **Simultaneous orthonormal eigenbasis for commuting Hermitian matrices**: for any family
`W : ι → Matrix m m 𝕜` of pairwise commuting Hermitian matrices over `𝕜` (`ℝ` or `ℂ`), there exist
an orthonormal basis `b : OrthonormalBasis m 𝕜 (EuclideanSpace 𝕜 m)` and real eigenvalues
`lam : ι → m → ℝ` such that `W i *ᵥ ⇑(b k) = (lam i k : 𝕜) • ⇑(b k)` for all `i : ι` and `k : m`. -/
theorem exists_common_eigenvectorBasis {ι m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    {W : ι → Matrix m m 𝕜} (hH : ∀ i, (W i).IsHermitian)
    (hcomm : ∀ i j, Commute (W i) (W j)) :
    ∃ (b : OrthonormalBasis m 𝕜 (EuclideanSpace 𝕜 m)) (lam : ι → m → ℝ),
      ∀ (i : ι) (k : m), W i *ᵥ ⇑(b k) = (lam i k : 𝕜) • ⇑(b k) := by
  classical
  have hsym : ∀ i, (W i).toEuclideanLin.IsSymmetric :=
    fun i ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH i)
  have hcomm_lin : ∀ i j, Commute (W i).toEuclideanLin (W j).toEuclideanLin := by
    intro i j
    rw [commute_iff_eq]
    ext v k
    change ((W i) *ᵥ ((W j) *ᵥ v.ofLp)) k = ((W j) *ᵥ ((W i) *ᵥ v.ofLp)) k
    rw [Matrix.mulVec_mulVec, (hcomm i j).eq, Matrix.mulVec_mulVec]
  obtain ⟨b₀, lam₀, h₀⟩ := LinearMap.IsSymmetric.exists_common_eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := m)) hsym hcomm_lin
  let e : Fin (Fintype.card m) ≃ m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  refine ⟨b₀.reindex e, fun i k ↦ lam₀ i (e.symm k), fun i k ↦ ?_⟩
  have hk := congrArg WithLp.ofLp (h₀ i (e.symm k))
  simpa [OrthonormalBasis.reindex_apply, Matrix.toLpLin_apply] using hk

/-- **Simultaneous unitary diagonalization of commuting Hermitian matrices**: for any family
`W : ι → Matrix m m 𝕜` of pairwise commuting Hermitian matrices over `𝕜` (`ℝ` or `ℂ`), there exist
a unitary matrix `U ∈ Matrix.unitaryGroup m 𝕜` and real eigenvalues `lam : ι → m → ℝ` such that
`IsUnit U`, `star U * W i * U = Matrix.diagonal (fun k ↦ (lam i k : 𝕜))`, and
`U⁻¹ * W i * U = Matrix.diagonal (fun k ↦ (lam i k : 𝕜))` for every `i : ι`. -/
theorem exists_unitary_simultaneous_diag {ι m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]
    {W : ι → Matrix m m 𝕜} (hH : ∀ i, (W i).IsHermitian)
    (hcomm : ∀ i j, Commute (W i) (W j)) :
    ∃ (U : Matrix m m 𝕜) (lam : ι → m → ℝ),
      U ∈ Matrix.unitaryGroup m 𝕜 ∧
      IsUnit U ∧
      (∀ i, star U * W i * U = Matrix.diagonal (fun k ↦ (lam i k : 𝕜))) ∧
      (∀ i, U⁻¹ * W i * U = Matrix.diagonal (fun k ↦ (lam i k : 𝕜))) := by
  obtain ⟨b, lam, hb⟩ := exists_common_eigenvectorBasis hH hcomm
  let U : Matrix m m 𝕜 := (EuclideanSpace.basisFun m 𝕜).toBasis.toMatrix b.toBasis
  have hU : U ∈ Matrix.unitaryGroup m 𝕜 :=
    (EuclideanSpace.basisFun m 𝕜).toMatrix_orthonormalBasis_mem_unitary b
  have hU_mul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hstar_mul_U : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨star U, hU_mul_star, hstar_mul_U⟩
  have hU_col : ∀ k : m, U *ᵥ Pi.single k 1 = ⇑(b k) := by
    intro k
    rw [Matrix.mulVec_single_one]
    rfl
  have hstar_col : ∀ k : m, star U *ᵥ ⇑(b k) = Pi.single k 1 := by
    intro k
    rw [← hU_col k, Matrix.mulVec_mulVec, hstar_mul_U, Matrix.one_mulVec]
  have hdiag : ∀ i, star U * W i * U = Matrix.diagonal (fun k ↦ (lam i k : 𝕜)) := by
    intro i
    refine Matrix.ext_of_mulVec_single fun k ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_col k, hb i k, Matrix.mulVec_smul,
      hstar_col k, Matrix.diagonal_mulVec_single, mul_one]
    ext j
    simp [Pi.single_apply]
  have hinv_eq : U⁻¹ = star U := Matrix.inv_eq_left_inv hstar_mul_U
  refine ⟨U, lam, hU, hU_unit, hdiag, fun i ↦ ?_⟩
  rw [hinv_eq, hdiag i]

/-- A family of Hermitian matrices over `𝕜` (`ℝ` or `ℂ`) is pairwise commuting if and only if it is
simultaneously unitarily diagonalizable with real diagonal entries. -/
theorem commute_iff_exists_unitary_simultaneous_diag {ι m 𝕜 : Type*}
    [Fintype m] [DecidableEq m] [RCLike 𝕜]
    {W : ι → Matrix m m 𝕜} (hH : ∀ i, (W i).IsHermitian) :
    (∀ i j, Commute (W i) (W j)) ↔
      ∃ (U : Matrix m m 𝕜) (lam : ι → m → ℝ),
        U ∈ Matrix.unitaryGroup m 𝕜 ∧
        ∀ i, star U * W i * U = Matrix.diagonal (fun k ↦ (lam i k : 𝕜)) := by
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · obtain ⟨U, lam, hU, _, hdiag, _⟩ := exists_unitary_simultaneous_diag hH hcomm
    exact ⟨U, lam, hU, hdiag⟩
  · rintro ⟨U, lam, hU, hdiag⟩ i j
    have hU_mul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hstar_mul_U : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨star U, hU_mul_star, hstar_mul_U⟩
    have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hstar_mul_U
    exact Matrix.commute_of_simultaneous_diag hU_unit
      (hinv.symm ▸ hdiag i) (hinv.symm ▸ hdiag j)

end IsHermitian

namespace IsSymm

/-- **Simultaneous orthogonal diagonalization of commuting real symmetric matrices**: for any family
`W : ι → Matrix m m ℝ` of pairwise commuting real symmetric matrices, there exist an orthogonal
matrix `U ∈ Matrix.orthogonalGroup m ℝ` and real eigenvalues `lam : ι → m → ℝ` simultaneously
diagonalizing every `W i` via both `Uᵀ` and `U⁻¹`, and identifying the roots of `(W i).charpoly`
with `Set.range (lam i)`. -/
theorem exists_orthogonal_simultaneous_diag {ι m : Type*} [Fintype m] [DecidableEq m]
    {W : ι → Matrix m m ℝ} (hS : ∀ i, (W i).IsSymm)
    (hcomm : ∀ i j, Commute (W i) (W j)) :
    ∃ (U : Matrix m m ℝ) (lam : ι → m → ℝ),
      U ∈ Matrix.orthogonalGroup m ℝ ∧
      IsUnit U ∧
      (∀ i, Uᵀ * W i * U = Matrix.diagonal (lam i)) ∧
      (∀ i, U⁻¹ * W i * U = Matrix.diagonal (lam i)) ∧
      (∀ (i : ι) (k : m), (W i).charpoly.IsRoot (lam i k)) ∧
      (∀ i, {μ : ℝ | (W i).charpoly.IsRoot μ} = Set.range (lam i)) := by
  have hH : ∀ i, (W i).IsHermitian := by
    intro i
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS i
  obtain ⟨U, lam, hU, hU_unit, hdiag_star, hdiag_inv⟩ :=
    Matrix.IsHermitian.exists_unitary_simultaneous_diag hH hcomm
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdiagT : ∀ i, Uᵀ * W i * U = Matrix.diagonal (lam i) := by
    intro i
    simpa [hstar] using hdiag_star i
  have hdiagInv : ∀ i, U⁻¹ * W i * U = Matrix.diagonal (lam i) := by
    intro i
    simpa using hdiag_inv i
  refine ⟨U, lam, hU, hU_unit, hdiagT, hdiagInv, ?_, ?_⟩
  · exact fun i k ↦ Matrix.isRoot_charpoly_of_simultaneous_diag hU_unit (hdiagInv i) k
  · exact fun i ↦ Matrix.setOf_isRoot_charpoly_eq_range_of_simultaneous_diag hU_unit (hdiagInv i)

/-- A family of real symmetric matrices is pairwise commuting if and only if it is simultaneously
orthogonally diagonalizable. -/
theorem commute_iff_exists_orthogonal_simultaneous_diag {ι m : Type*}
    [Fintype m] [DecidableEq m] {W : ι → Matrix m m ℝ} (hS : ∀ i, (W i).IsSymm) :
    (∀ i j, Commute (W i) (W j)) ↔
      ∃ (U : Matrix m m ℝ) (lam : ι → m → ℝ),
        U ∈ Matrix.orthogonalGroup m ℝ ∧
        ∀ i, Uᵀ * W i * U = Matrix.diagonal (lam i) := by
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · obtain ⟨U, lam, hU, _, hdiagT, _, _, _⟩ := exists_orthogonal_simultaneous_diag hS hcomm
    exact ⟨U, lam, hU, hdiagT⟩
  · rintro ⟨U, lam, hU, hdiagT⟩ i j
    have hU_mul : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
    have hmul_U : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
    have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨Uᵀ, hU_mul, hmul_U⟩
    have hinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hmul_U
    exact Matrix.commute_of_simultaneous_diag hU_unit
      (hinv.symm ▸ hdiagT i) (hinv.symm ▸ hdiagT j)

end IsSymm

/-! ### Kronecker Block-Pencil Similarity and Characteristic Polynomial Factorization -/

section KroneckerPencil

/-- Reindexing decomposition of a diagonal Kronecker pencil
`1 ⊗ₖ A + ∑ i ∈ s, diagonal (lam i) ⊗ₖ M i` as the block-diagonal matrix with blocks
`A + ∑ i ∈ s, lam i k • M i`. -/
theorem one_kronecker_add_sum_diagonal_kronecker_eq_reindex_blockDiagonal
    {ι m n R : Type*} [DecidableEq m] [CommRing R]
    (s : Finset ι) (lam : ι → m → R) (A : Matrix n n R) (M : ι → Matrix n n R) :
    (1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, Matrix.diagonal (lam i) ⊗ₖ M i =
      Matrix.reindex (Equiv.prodComm n m) (Equiv.prodComm n m)
        (Matrix.blockDiagonal fun k : m ↦ A + ∑ i ∈ s, lam i k • M i) := by
  ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, Matrix.blockDiagonal_apply, hk]

/-- Coordinate-unit decomposition of `1 ⊗ₖ A + ∑ i ∈ s, diagonal (lam i) ⊗ₖ M i` into orthogonal
diagonal block summands `∑ k : m, single k k 1 ⊗ₖ (A + ∑ i ∈ s, lam i k • M i)`. -/
theorem one_kronecker_add_sum_diagonal_kronecker_eq_sum_single
    {ι m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (s : Finset ι) (lam : ι → m → R) (A : Matrix n n R) (M : ι → Matrix n n R) :
    (1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, Matrix.diagonal (lam i) ⊗ₖ M i =
      ∑ k : m, Matrix.single k k (1 : R) ⊗ₖ (A + ∑ i ∈ s, lam i k • M i) := by
  ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    simp [Matrix.sum_apply, Matrix.single_apply]
  · simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk, zero_mul,
      Matrix.sum_apply, Matrix.diagonal_apply_ne _ hk, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c = k₁
    · subst hc
      simp [Matrix.single, hk]
    · simp [Matrix.single, hc]

/-- Conjugating a Kronecker pencil `1 ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i` by `U ⊗ₖ 1` for an invertible
matrix `U` satisfying `U⁻¹ * W i * U = diagonal (lam i)` yields the diagonal Kronecker pencil
`1 ⊗ₖ A + ∑ i ∈ s, diagonal (lam i) ⊗ₖ M i`. -/
theorem kronecker_conj_one_kronecker_add_sum
    {ι m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix m m R} (hU : IsUnit U) {s : Finset ι}
    {W : ι → Matrix m m R} {lam : ι → m → R}
    (hdiag : ∀ i ∈ s, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix n n R) (M : ι → Matrix n n R) :
    (U⁻¹ ⊗ₖ (1 : Matrix n n R)) *
        ((1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i) *
        (U ⊗ₖ (1 : Matrix n n R)) =
      (1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, Matrix.diagonal (lam i) ⊗ₖ M i := by
  obtain ⟨u, rfl⟩ := hU
  have hinv_mul : (u : Matrix m m R)⁻¹ * (u : Matrix m m R) = 1 := by
    rw [← Matrix.coe_units_inv u]
    exact u.inv_val
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hinv_mul,
      Matrix.one_mul, Matrix.mul_one]
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hdiag i hi,
      Matrix.one_mul, Matrix.mul_one]

/-- The characteristic polynomial of a diagonal Kronecker pencil
`1 ⊗ₖ A + ∑ i ∈ s, diagonal (lam i) ⊗ₖ M i` factors as the product
`∏ k : m, (A + ∑ i ∈ s, lam i k • M i).charpoly`. -/
theorem charpoly_one_kronecker_add_sum_diagonal_kronecker
    {ι m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (s : Finset ι) (lam : ι → m → R) (A : Matrix n n R) (M : ι → Matrix n n R) :
    ((1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, Matrix.diagonal (lam i) ⊗ₖ M i).charpoly =
      ∏ k : m, (A + ∑ i ∈ s, lam i k • M i).charpoly := by
  rw [one_kronecker_add_sum_diagonal_kronecker_eq_reindex_blockDiagonal, Matrix.charpoly_reindex,
    Matrix.charpoly_blockDiagonal]

/-- **Kronecker block-pencil characteristic polynomial factorization under simultaneous
diagonalization**: if `U` is an invertible `m × m` matrix over a commutative ring `R` satisfying
`U⁻¹ * W i * U = Matrix.diagonal (lam i)` for all `i ∈ s`, then
`((1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i).charpoly =
∏ k : m, (A + ∑ i ∈ s, lam i k • M i).charpoly`. -/
theorem charpoly_one_kronecker_add_sum_of_simultaneous_diag
    {ι m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix m m R} (hU : IsUnit U) {s : Finset ι}
    {W : ι → Matrix m m R} {lam : ι → m → R}
    (hdiag : ∀ i ∈ s, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix n n R) (M : ι → Matrix n n R) :
    ((1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i).charpoly =
      ∏ k : m, (A + ∑ i ∈ s, lam i k • M i).charpoly := by
  obtain ⟨u, rfl⟩ := hU
  let P : Matrix m m R := u
  let Q : Matrix m m R := ↑(u⁻¹)
  have hPQ : P * Q = 1 := Units.mul_inv u
  have hQP : Q * P = 1 := Units.inv_mul u
  have hQ : P⁻¹ = Q := (Matrix.coe_units_inv u).symm
  let K : (Matrix (m × n) (m × n) R)ˣ :=
    { val := P ⊗ₖ (1 : Matrix n n R)
      inv := Q ⊗ₖ (1 : Matrix n n R)
      val_inv := by
        rw [← Matrix.mul_kronecker_mul, hPQ, mul_one, Matrix.one_kronecker_one]
      inv_val := by
        rw [← Matrix.mul_kronecker_mul, hQP, mul_one, Matrix.one_kronecker_one] }
  have hconj := Matrix.charpoly_units_conj' K ((1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i)
  rw [← Matrix.coe_units_inv K] at hconj
  change ((Q ⊗ₖ (1 : Matrix n n R)) *
      ((1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i) *
      (P ⊗ₖ (1 : Matrix n n R))).charpoly = _ at hconj
  rw [← hQ, kronecker_conj_one_kronecker_add_sum u.isUnit hdiag A M,
    charpoly_one_kronecker_add_sum_diagonal_kronecker] at hconj
  exact hconj.symm

/-- `GL`-bundled form of `Matrix.charpoly_one_kronecker_add_sum_of_simultaneous_diag`. -/
theorem charpoly_one_kronecker_add_sum_of_simultaneous_diag_gl
    {ι m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (U : GL m R) {s : Finset ι} {W : ι → Matrix m m R} {lam : ι → m → R}
    (hdiag : ∀ i ∈ s, (↑U⁻¹ : Matrix m m R) * W i * (U : Matrix m m R) = Matrix.diagonal (lam i))
    (A : Matrix n n R) (M : ι → Matrix n n R) :
    ((1 : Matrix m m R) ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i).charpoly =
      ∏ k : m, (A + ∑ i ∈ s, lam i k • M i).charpoly := by
  refine charpoly_one_kronecker_add_sum_of_simultaneous_diag U.isUnit ?_ A M
  intro i hi
  rw [← Matrix.coe_units_inv U]
  exact hdiag i hi

/-- For any family `W : ι → Matrix m m ℝ` of pairwise commuting real symmetric matrices and any
finite index subset `s : Finset ι`, there exist an orthogonal matrix `U` and real eigenvalues
`lam : ι → m → ℝ` simultaneously diagonalizing every `W i` and factoring the characteristic
polynomial of `1 ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i` into
`∏ k : m, (A + ∑ i ∈ s, lam i k • M i).charpoly`. -/
theorem charpoly_one_kronecker_add_finset_sum_of_commute_isSymm
    {ι m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : ι → Matrix m m ℝ} (hS : ∀ i, (W i).IsSymm) (hcomm : ∀ i j, Commute (W i) (W j))
    (s : Finset ι) (A : Matrix n n ℝ) (M : ι → Matrix n n ℝ) :
    ∃ (U : Matrix m m ℝ) (lam : ι → m → ℝ),
      U ∈ Matrix.orthogonalGroup m ℝ ∧
      (∀ i, Uᵀ * W i * U = Matrix.diagonal (lam i)) ∧
      (∀ (i : ι) (k : m), (W i).charpoly.IsRoot (lam i k)) ∧
      ((1 : Matrix m m ℝ) ⊗ₖ A + ∑ i ∈ s, W i ⊗ₖ M i).charpoly =
        ∏ k : m, (A + ∑ i ∈ s, lam i k • M i).charpoly := by
  obtain ⟨U, lam, hU_orth, hU_unit, hdiagT, hdiagInv, hroot, _⟩ :=
    Matrix.IsSymm.exists_orthogonal_simultaneous_diag hS hcomm
  refine ⟨U, lam, hU_orth, hdiagT, hroot, ?_⟩
  exact charpoly_one_kronecker_add_sum_of_simultaneous_diag hU_unit (fun i _ ↦ hdiagInv i) A M

/-- **Kronecker block-pencil characteristic polynomial theorem for commuting real symmetric
matrices**: for a finite family `W : ι → Matrix m m ℝ` of pairwise commuting real symmetric
matrices, there exist an orthogonal matrix `U ∈ Matrix.orthogonalGroup m ℝ` and real eigenvalues
`lam : ι → m → ℝ` simultaneously diagonalizing `W` such that
`((1 : Matrix m m ℝ) ⊗ₖ A + ∑ i : ι, W i ⊗ₖ M i).charpoly =
∏ k : m, (A + ∑ i : ι, lam i k • M i).charpoly`. -/
theorem charpoly_one_kronecker_add_sum_of_commute_isSymm
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : ι → Matrix m m ℝ} (hS : ∀ i, (W i).IsSymm) (hcomm : ∀ i j, Commute (W i) (W j))
    (A : Matrix n n ℝ) (M : ι → Matrix n n ℝ) :
    ∃ (U : Matrix m m ℝ) (lam : ι → m → ℝ),
      U ∈ Matrix.orthogonalGroup m ℝ ∧
      (∀ i, Uᵀ * W i * U = Matrix.diagonal (lam i)) ∧
      (∀ (i : ι) (k : m), (W i).charpoly.IsRoot (lam i k)) ∧
      ((1 : Matrix m m ℝ) ⊗ₖ A + ∑ i : ι, W i ⊗ₖ M i).charpoly =
        ∏ k : m, (A + ∑ i : ι, lam i k • M i).charpoly :=
  charpoly_one_kronecker_add_finset_sum_of_commute_isSymm hS hcomm Finset.univ A M

/-- **Kronecker block-pencil characteristic polynomial theorem for commuting Hermitian matrices**:
for a finite family `W : ι → Matrix m m 𝕜` of pairwise commuting Hermitian matrices over `𝕜`
(`ℝ` or `ℂ`), there exist a unitary matrix `U ∈ Matrix.unitaryGroup m 𝕜` and real eigenvalues
`lam : ι → m → ℝ` simultaneously diagonalizing `W` such that
`((1 : Matrix m m 𝕜) ⊗ₖ A + ∑ i : ι, W i ⊗ₖ M i).charpoly =
∏ k : m, (A + ∑ i : ι, (lam i k : 𝕜) • M i).charpoly`. -/
theorem charpoly_one_kronecker_add_sum_of_commute_isHermitian
    {ι m n 𝕜 : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {W : ι → Matrix m m 𝕜} (hH : ∀ i, (W i).IsHermitian)
    (hcomm : ∀ i j, Commute (W i) (W j)) (A : Matrix n n 𝕜) (M : ι → Matrix n n 𝕜) :
    ∃ (U : Matrix m m 𝕜) (lam : ι → m → ℝ),
      U ∈ Matrix.unitaryGroup m 𝕜 ∧
      (∀ i, star U * W i * U = Matrix.diagonal (fun k ↦ (lam i k : 𝕜))) ∧
      ((1 : Matrix m m 𝕜) ⊗ₖ A + ∑ i : ι, W i ⊗ₖ M i).charpoly =
        ∏ k : m, (A + ∑ i : ι, (lam i k : 𝕜) • M i).charpoly := by
  obtain ⟨U, lam, hU_unitary, hU_unit, hdiag_star, hdiag_inv⟩ :=
    Matrix.IsHermitian.exists_unitary_simultaneous_diag hH hcomm
  refine ⟨U, lam, hU_unitary, hdiag_star, ?_⟩
  exact charpoly_one_kronecker_add_sum_of_simultaneous_diag hU_unit
    (lam := fun i k ↦ (lam i k : 𝕜)) (fun i _ ↦ hdiag_inv i) A M

end KroneckerPencil

/-! ### Concrete `2 × 2` Example and Non-Commuting Counterexample on `Fin 2` -/

section Examples

/-- Concrete example on `Fin 2`: the two non-diagonal real symmetric matrices
`A = [[1, 2], [2, 1]]` and `B = [[3, -1], [-1, 3]]` commute and are simultaneously orthogonally
diagonalized by `U = (1 / √2) • [[1, 1], [1, -1]]` to `diagonal ![3, -1]` and `diagonal ![2, 4]`. -/
theorem exists_orthogonal_simultaneous_diag_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else -1
    A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ A.IsSymm ∧ B.IsSymm ∧ Commute A B ∧
      ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
        U ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        Uᵀ * A * U = Matrix.diagonal ![3, -1] ∧
        Uᵀ * B * U = Matrix.diagonal ![2, 4] := by
  intro A B
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hB01 : B 0 1 ≠ 0 := by simp [B]
  have hAsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hBsym : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hcomm : Commute A B := by
    rw [commute_iff_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hA01, hB01, hAsym, hBsym, hcomm, ?_⟩
  let s : ℝ := (Real.sqrt 2)⁻¹
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -s else s
  have hs2 : s * s = 2⁻¹ := by
    dsimp [s]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, A, Matrix.mul_apply, Fin.sum_univ_two, add_mul] <;>
      linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, B, Matrix.mul_apply, Fin.sum_univ_two, add_mul] <;>
      linarith

/-- Necessity of commutativity on `Fin 2`: the real symmetric Pauli matrices
`A = diagonal ![1, -1]` and `B = [[0, 1], [1, 0]]` are individually symmetric (hence orthogonally
diagonalizable), do not commute, and admit no common diagonalizing matrix `U ∈ GL (Fin 2) ℝ`. -/
theorem not_exists_simultaneous_diag_pauli_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    A.IsSymm ∧ B.IsSymm ∧ ¬ Commute A B ∧
      ¬ ∃ (U : GL (Fin 2) ℝ) (d₁ d₂ : Fin 2 → ℝ),
        (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * A * (U : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal d₁ ∧
        (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * B * (U : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal d₂ := by
  intro A B
  have hAsym : A.IsSymm := Matrix.isSymm_diagonal _
  have hBsym : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hnotcomm : ¬ Commute A B := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  refine ⟨hAsym, hBsym, hnotcomm, ?_⟩
  rintro ⟨U, d₁, d₂, h₁, h₂⟩
  rw [Matrix.coe_units_inv] at h₁ h₂
  exact hnotcomm (Matrix.commute_of_simultaneous_diag U.isUnit h₁ h₂)

end Examples

end Matrix
