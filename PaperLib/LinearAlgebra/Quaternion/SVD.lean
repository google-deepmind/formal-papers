module

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quaternionic Hermitian Spectral Theorem and Singular Value Decomposition

Hermitian spectral theorem, positive semidefinite characterizations, singular value decomposition
(QSVD), canonical singular values with Kramers multiplicity `2`, and rectangular diagonal helpers
over `ℝ`, `ℂ`, and `ℍ[ℝ]`. Frobenius-norm Eckart–Young, quaternionic matrix rank, and spectral-gap
uniqueness are built on top of this module in `PaperLib.LinearAlgebra.Quaternion.EckartYoung`.

## Main declarations

* `Matrix.rectDiagonal_conjTranspose`, `Matrix.rectDiagonal_mul_apply`,
  `Matrix.conjTranspose_rectDiagonal_mul_rectDiagonal`,
  `Matrix.singularValues_toEuclideanLin_of_ordered_svd`.
* `Matrix.IsHermitian.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion`,
  `Matrix.IsHermitian.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal`,
  `Matrix.IsHermitian.exists_quatUnitary_mul_diagonal_mul_conjTranspose`,
  `Matrix.IsHermitian.exists_real_eigenpair_quaternion`,
  `Matrix.posSemidef_quatToComplex_iff_exists_unitary_diagonal_nonneg`,
  `Matrix.exists_isHermitian_mul_self_of_posSemidef_quatToComplex`,
  `Matrix.posSemidef_quatToComplex_iff_exists_conjTranspose_mul`.
* `Matrix.exists_ordered_svd_quaternion`, `Matrix.exists_quatUnitary_ext_orthonormal`,
  `Matrix.exists_quatSVD`, `Matrix.quatSingularValue`, `Matrix.quatSingularValue_def`,
  `Matrix.quatSingularValue_antitone`, `Matrix.quatSingularValue_nonneg`,
  `Matrix.singularValues_quatToComplex_two_mul`,
  `Matrix.singularValues_quatToComplex_two_mul_add_one`,
  `Matrix.singularValues_quatToComplex_of_le`, `Matrix.quatSingularValue_eq_of_ordered_svd`,
  `Matrix.quatSingularValue_of_ge`, `Matrix.singularValues_quatToComplex_odd_eq_even`.

## References

* F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl. 251 (1997), 21–57.
* J. L. Brenner, *Matrices of quaternions*, Pacific J. Math. 1 (1951), 329–335.
* G. H. Golub and C. H. Reinsch, *Singular value decomposition and least squares solutions*,
  Numer. Math. 14 (1970), 403–420.
* L. Rodman, *Topics in Quaternion Linear Algebra*, Princeton University Press, 2014.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
* Thien Duc Hua, Mohammadali Mohammadi, Hien Quoc Ngo, Michail Matthaiou, *Tri-Hybrid SWIPT with
  Reconfigurable Parasitic Antennas*, arXiv:2610.13402 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix ComplexConjugate InnerProductSpace

namespace Matrix

private lemma unitary_h_mul {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {U : Matrix (Fin n) (Fin n) R} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) R)) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU

private lemma unitary_mul_h {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {U : Matrix (Fin n) (Fin n) R} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) R)) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU

private lemma mul_J_inl {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α (β ⊕ β) ℂ) (r : α) (j : β) :
    (M * Matrix.J β ℂ) r (Sum.inl j) = M r (Sum.inr j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

private lemma mul_J_inr {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α (β ⊕ β) ℂ) (r : α) (j : β) :
    (M * Matrix.J β ℂ) r (Sum.inr j) = -M r (Sum.inl j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

/-! ### 1. Rectangular diagonal API extensions and `RCLike` singular value identification -/

section RectDiagonalAPI

variable {m n p r : ℕ}

/-- Conjugate transpose of `Matrix.rectDiagonal m n d` swaps dimensions and stars entries. -/
@[simp, grind =]
theorem rectDiagonal_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R] (d : Fin r → R) :
    (rectDiagonal m n d)ᴴ = rectDiagonal n m (star d) := by
  ext i j; simp only [conjTranspose_apply, rectDiagonal_def, of_apply, Pi.star_apply]
  split_ifs with h1 h2 h2
  · exact congrArg (star ∘ d) (Fin.ext h1.1)
  · exact (h2 ⟨h1.1.symm, h1.1 ▸ h1.2⟩).elim
  · exact (h1 ⟨h2.1.symm, h2.1 ▸ h2.2⟩).elim
  · simp

/-- Entrywise formula for multiplying `Matrix.rectDiagonal` on the right by a matrix. -/
theorem rectDiagonal_mul_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (d : Fin r → R) (B : Matrix (Fin p) (Fin n) R) (i : Fin m) (j : Fin n) :
    (rectDiagonal m p d * B) i j =
      if h : (i : ℕ) < p ∧ (i : ℕ) < r then d ⟨i, h.2⟩ * B ⟨i, h.1⟩ j else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, h.1⟩ : Fin p)
      (fun _ _ ht ↦ by rw [rectDiagonal_apply_ne m p d (fun e ↦ ht (Fin.ext e.symm)), zero_mul])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim), rectDiagonal_apply_same m p d i ⟨i, h.1⟩ rfl h.2]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_; by_cases hit : (i : ℕ) = (t : ℕ)
    · rw [rectDiagonal_apply_of_ge m p d (by by_contra; exact h ⟨hit ▸ t.isLt, by omega⟩), zero_mul]
    · rw [rectDiagonal_apply_ne m p d hit, zero_mul]

/-- The product `(rectDiagonal m n d)ᴴ * rectDiagonal m n d` is diagonal. -/
theorem conjTranspose_rectDiagonal_mul_rectDiagonal {R : Type*} [NonUnitalNonAssocSemiring R]
    [StarAddMonoid R] (d : Fin r → R) :
    (rectDiagonal m n d)ᴴ * rectDiagonal m n d = diagonal fun j : Fin n ↦
      if h : (j : ℕ) < m ∧ (j : ℕ) < r then star (d ⟨j, h.2⟩) * d ⟨j, h.2⟩ else 0 := by
  ext i j; rw [rectDiagonal_conjTranspose, rectDiagonal_mul_apply]; by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq]; split_ifs with h
    · rw [rectDiagonal_apply_same m n d ⟨i, h.1⟩ i rfl h.2, Pi.star_apply]
    · rfl
  · rw [diagonal_apply_ne _ hij]; split_ifs with h
    · rw [rectDiagonal_apply_ne m n d (Fin.val_ne_of_ne hij), mul_zero]
    · rfl

end RectDiagonalAPI

section RCLikeSVD

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- In an ordered rectangular SVD `A = U * rectDiagonal m n σ * Vᴴ`, `σ i` agrees with
`(toEuclideanLin A).singularValues i`. -/
theorem singularValues_toEuclideanLin_of_ordered_svd {A : Matrix (Fin m) (Fin n) 𝕜}
    {U : Matrix (Fin m) (Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin (min m n) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hanti : Antitone σ) (hnonneg : ∀ i, 0 ≤ σ i)
    (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : 𝕜)) * Vᴴ) (i : Fin (min m n)) :
    (toEuclideanLin A).singularValues i = σ i := by
  rw [hA, singularValues_toEuclideanLin_mul_unitary _ ⟨Vᴴ, Unitary.star_mem hV⟩,
    singularValues_toEuclideanLin_unitary_mul _ ⟨U, hU⟩]
  let D := rectDiagonal m n (fun j : Fin (min m n) ↦ (σ j : 𝕜))
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let μ : Fin n → ℝ := fun j ↦ if hj : (j : ℕ) < m then σ ⟨j, lt_min hj j.isLt⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun j₁ j₂ hj ↦ by
    dsimp only [μ]; by_cases h₁ : (j₁ : ℕ) < m <;> by_cases h₂ : (j₂ : ℕ) < m
    · rw [dite_eq_left h₁, dite_eq_left h₂]; exact pow_le_pow_left₀ (hnonneg _) (hanti hj) 2
    · rw [dite_eq_left h₁, dite_eq_right h₂]; exact sq_nonneg _
    · exact (h₁ (lt_of_le_of_lt hj h₂)).elim
    · rw [dite_eq_right h₁, dite_eq_right h₂]
  have hGram : Dᴴ * D = diagonal (fun j : Fin n ↦ (μ j : 𝕜)) := by
    rw [conjTranspose_rectDiagonal_mul_rectDiagonal]; congr 1; funext j; by_cases hj : (j : ℕ) < m
    · rw [dite_eq_left ⟨hj, lt_min hj j.isLt⟩]; simp [μ, hj, sq]
    · rw [dite_eq_right (fun h ↦ hj h.1)]; simp [μ, hj]
  have heig (j : Fin n) :
      (LinearMap.adjoint (toEuclideanLin D) ∘ₗ toEuclideanLin D) (e j) = (μ j : 𝕜) • e j := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin, ← toLpLin_mul_same,
      ← toEuclideanLin, hGram, toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e (fun t ↦ (μ t : 𝕜)) j
  have hsq' : (toEuclideanLin D).singularValues i ^ 2 = σ i ^ 2 := by
    simpa [μ, lt_of_lt_of_le i.isLt (min_le_left m n)] using
      (toEuclideanLin D).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heig
        ⟨i, lt_of_lt_of_le i.isLt (min_le_right m n)⟩
  exact (sq_eq_sq₀ ((toEuclideanLin D).singularValues_nonneg _) (hnonneg i)).mp hsq'

end RCLikeSVD

/-! ### 2. Quaternion Hermitian spectral theorem and positive semidefiniteness -/

section QuaternionSpectral

private noncomputable def kramersOp {n : ℕ} (v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℂ (Fin n ⊕ Fin n) := WithLp.toLp 2 (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp)

private lemma kramersOp_ofLp {n : ℕ} (v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    (kramersOp v).ofLp = Matrix.J (Fin n) ℂ *ᵥ star v.ofLp := rfl

private lemma map_star_J (n : ℕ) : (Matrix.J (Fin n) ℂ).map star = Matrix.J (Fin n) ℂ :=
  Matrix.map_J (Fin n) (starRingEnd ℂ)

private lemma kramersOp_kramersOp {n : ℕ} (v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    kramersOp (kramersOp v) = -v := by
  ext r
  have hstar : star (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) = Matrix.J (Fin n) ℂ *ᵥ v.ofLp := by
    ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show star (Matrix.J (Fin n) ℂ i j) = Matrix.J (Fin n) ℂ i j from
        congr_fun₂ (map_star_J n) i j, mul_comm]
  change (Matrix.J (Fin n) ℂ *ᵥ star (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp)) r = -(v.ofLp r)
  rw [hstar, Matrix.mulVec_mulVec, Matrix.J_squared, neg_mulVec, one_mulVec, Pi.neg_apply]

private lemma inner_kramersOp_kramersOp {n : ℕ} (u v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    ⟪kramersOp u, kramersOp v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  have hJh : (Matrix.J (Fin n) ℂ)ᴴ = -Matrix.J (Fin n) ℂ := by
    rw [conjTranspose, Matrix.transpose_map, map_star_J, Matrix.J_transpose]
  rw [show ⟪kramersOp u, kramersOp v⟫_ℂ = dotProduct (star (Matrix.J (Fin n) ℂ *ᵥ star u.ofLp))
      (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) by
      simp [EuclideanSpace.inner_eq_star_dotProduct, kramersOp_ofLp, dotProduct_comm],
    star_mulVec, star_star, hJh, Matrix.vecMul_neg, dotProduct_mulVec, Matrix.neg_vecMul,
    Matrix.vecMul_vecMul, Matrix.J_squared, Matrix.vecMul_neg, neg_neg, Matrix.vecMul_one,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm v.ofLp, star_dotProduct, star_star,
    dotProduct_comm]

private lemma inner_self_kramersOp {n : ℕ} (v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    ⟪v, kramersOp v⟫_ℂ = 0 := by
  have hskew : dotProduct (star v.ofLp) (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) =
      -dotProduct (star v.ofLp) (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) := calc
    _ = dotProduct (star v.ofLp ᵥ* Matrix.J (Fin n) ℂ) (star v.ofLp) := dotProduct_mulVec _ _ _
    _ = dotProduct ((Matrix.J (Fin n) ℂ)ᵀ *ᵥ star v.ofLp) (star v.ofLp) := by
          rw [Matrix.mulVec_transpose]
    _ = -dotProduct (star v.ofLp) (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) := by
          rw [Matrix.J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [show ⟪v, kramersOp v⟫_ℂ = dotProduct (star v.ofLp) (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) by
    simp [EuclideanSpace.inner_eq_star_dotProduct, kramersOp_ofLp, dotProduct_comm]]
  have hadd : dotProduct (star v.ofLp) (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) +
      dotProduct (star v.ofLp) (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp) = 0 := by
    conv_lhs => rhs; rw [hskew]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp (by rwa [← two_mul] at hadd)).resolve_left two_ne_zero

private lemma kramersOp_smul {n : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    kramersOp (c • v) = star c • kramersOp v := by ext r; simp [kramersOp_ofLp, mulVec_smul]

private lemma kramersOp_add {n : ℕ} (u v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    kramersOp (u + v) = kramersOp u + kramersOp v := by ext r; simp [kramersOp_ofLp, mulVec_add]

private lemma toEuclideanLin_quatToComplex_kramersOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    toEuclideanLin A.quatToComplex (kramersOp v) =
      kramersOp (toEuclideanLin A.quatToComplex v) := by
  ext r
  have hstar : star (A.quatToComplex *ᵥ v.ofLp) = A.quatToComplex.map star *ᵥ star v.ofLp := by
    ext i; simp [Matrix.mulVec, dotProduct]
  change (A.quatToComplex *ᵥ (Matrix.J (Fin n) ℂ *ᵥ star v.ofLp)) r =
    (Matrix.J (Fin n) ℂ *ᵥ star (A.quatToComplex *ᵥ v.ofLp)) r
  rw [Matrix.mulVec_mulVec, Matrix.quatToComplex_mul_J A, ← Matrix.mulVec_mulVec, hstar]

private lemma kramers_orthogonal_of_mem_orthogonal {n : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n))} {u w : EuclideanSpace ℂ (Fin n ⊕ Fin n)}
    (hu : u ∈ S) (hJu : kramersOp u ∈ S) (hw : w ∈ Sᗮ) :
    ⟪u, w⟫_ℂ = 0 ∧ ⟪w, u⟫_ℂ = 0 ∧ ⟪u, kramersOp w⟫_ℂ = 0 ∧ ⟪w, kramersOp u⟫_ℂ = 0 := by
  have h1 : ⟪u, w⟫_ℂ = 0 := hw u hu
  have h2 : ⟪w, u⟫_ℂ = 0 := by rw [← inner_conj_symm, h1, starRingEnd_apply, star_zero]
  have h3 : ⟪kramersOp u, w⟫_ℂ = 0 := hw (kramersOp u) hJu
  have h4 : ⟪w, kramersOp u⟫_ℂ = 0 := by rw [← inner_conj_symm, h3, starRingEnd_apply, star_zero]
  have h5 : ⟪u, kramersOp w⟫_ℂ = 0 := by
    have hc := inner_kramersOp_kramersOp u (kramersOp w)
    rw [kramersOp_kramersOp, inner_neg_right, h3, neg_zero] at hc
    exact star_eq_zero.mp hc.symm
  exact ⟨h1, h2, h5, h4⟩

private lemma kramers_orthonormal_iff {k n : ℕ} (v : Fin k → EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    Orthonormal ℂ (Sum.elim v (fun j ↦ kramersOp (v j))) ↔
      (∀ i, ‖v i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) ∧
        (∀ i j, ⟪v i, kramersOp (v j)⟫_ℂ = 0) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h.1 (Sum.inl i),
      fun i j hij ↦ by simpa using h.2 (by simp [hij] : (Sum.inl i : Fin k ⊕ Fin k) ≠ Sum.inl j),
      fun i j ↦ by simpa using h.2 (by simp : (Sum.inl i : Fin k ⊕ Fin k) ≠ Sum.inr j)⟩,
    fun ⟨hn, ho, hJ⟩ ↦ orthonormal_iff_ite.mpr fun s₁ s₂ ↦ ?_⟩
  rcases s₁ with i | i <;> rcases s₂ with j | j
  · by_cases hij : i = j
    · subst hij; simp [inner_self_eq_norm_sq_to_K, hn i]
    · simp [ho i j hij, hij]
  · simp [hJ i j]
  · have h0 := hJ j i; rw [← inner_conj_symm] at h0; simp [star_eq_zero.mp h0]
  · simp only [Sum.elim_inr, inner_kramersOp_kramersOp, Sum.inr.injEq]; by_cases hij : i = j
    · subst hij; simp [inner_self_eq_norm_sq_to_K, hn i]
    · simp [ho i j hij, hij]

private lemma kramers_span_closed {k n : ℕ} (v : Fin k → EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    ∀ x ∈ Submodule.span ℂ (Set.range (Sum.elim v (fun j ↦ kramersOp (v j)))),
      kramersOp x ∈ Submodule.span ℂ (Set.range (Sum.elim v (fun j ↦ kramersOp (v j)))) := by
  intro x hx
  refine Submodule.span_induction (by
    rintro _ ⟨a | a, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr a, rfl⟩
    · rw [Sum.elim_inr, kramersOp_kramersOp]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩))
    (by simp [kramersOp])
    (fun _ _ _ _ ha hb ↦ by rw [kramersOp_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [kramersOp_smul]; exact Submodule.smul_mem _ _ ha) hx

/-- Inductive Kramers orthonormal eigenbasis extension in `Sᗮ`. -/
private lemma exists_kramers_eigenbasis_extension {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hH : H.IsHermitian) :
    ∀ (k : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n))),
      Module.finrank ℂ S + 2 * k = 2 * n →
      (∀ x ∈ S, toEuclideanLin H.quatToComplex x ∈ S) → (∀ x ∈ S, kramersOp x ∈ S) →
      ∃ (v : Fin k → EuclideanSpace ℂ (Fin n ⊕ Fin n)) (d : Fin k → ℝ),
        Antitone d ∧ (∀ i, v i ∈ Sᗮ) ∧
        (∀ i, toEuclideanLin H.quatToComplex (v i) = (d i : ℂ) • v i) ∧
        Orthonormal ℂ (Sum.elim v (fun j ↦ kramersOp (v j))) := by
  let T := toEuclideanLin H.quatToComplex
  have hT_sym : T.IsSymmetric := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_quatToComplex_iff.mpr hH).eq]
  intro k; induction k with
  | zero => exact fun S _ _ _ ↦ ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, (kramers_orthonormal_iff Fin.elim0).mpr
        ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | succ k ih =>
    intro S hdim hSH hSJ
    have hSorth_H : ∀ x ∈ Sᗮ, T x ∈ Sᗮ := fun x hx y hy ↦ by
      rw [← hT_sym y x]; exact hx (T y) (hSH y hy)
    have hSorth_J : ∀ x ∈ Sᗮ, kramersOp x ∈ Sᗮ := fun x hx y hy ↦
      (kramers_orthogonal_of_mem_orthogonal hy (hSJ y hy) hx).2.2.1
    have hdim_orth : Module.finrank ℂ Sᗮ = 2 * (k + 1) := by
      have := Submodule.finrank_add_finrank_orthogonal S
      have : Module.finrank ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) = 2 * n := by
        simp [finrank_euclideanSpace, Fintype.card_sum, two_mul]
      omega
    have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ Sᗮ)
    let Ts : Sᗮ →ₗ[ℂ] Sᗮ := T.restrict fun x hx ↦ hSorth_H x hx
    have hTs_sym : Ts.IsSymmetric := fun x y ↦ hT_sym x.val y.val
    let μ : ℝ := ⨆ x : {x : Sᗮ // x ≠ 0}, RCLike.re ⟪Ts x, x⟫_ℂ / ‖(x : Sᗮ)‖ ^ 2
    obtain ⟨w, hw_eig, hw_ne⟩ :=
      (hTs_sym.hasEigenvalue_iSup_of_finiteDimensional :
        Module.End.HasEigenvalue Ts (μ : ℂ)).exists_hasEigenvector
    let v₀ : EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
      (‖(w : EuclideanSpace ℂ (Fin n ⊕ Fin n))‖ : ℂ)⁻¹ • w.val
    have hv₀_mem : v₀ ∈ Sᗮ := Sᗮ.smul_mem _ w.property
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦ hw_ne (Subtype.ext h0))]
    have hv₀_eig : T v₀ = (μ : ℂ) • v₀ := by
      have hTw : T w.val = (μ : ℂ) • w.val :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_eig)
      dsimp only [v₀]; rw [map_smul, hTw, smul_comm]
    have hJv₀_eig : T (kramersOp v₀) = (μ : ℂ) • kramersOp v₀ := by
      rw [toEuclideanLin_quatToComplex_kramersOp, hv₀_eig, kramersOp_smul]; simp
    have hμ_ge (x : EuclideanSpace ℂ (Fin n ⊕ Fin n)) (hx : x ∈ Sᗮ) (hxn : ‖x‖ = 1) :
        RCLike.re ⟪T x, x⟫_ℂ ≤ μ := by
      have hx_ne : (⟨x, hx⟩ : Sᗮ) ≠ 0 := fun h0 ↦ by
        have h1 : x = 0 := congrArg Subtype.val h0
        rw [h1, norm_zero] at hxn; exact zero_ne_one hxn
      have hbdd : BddAbove (Set.range fun y : {y : Sᗮ // y ≠ 0} ↦
          RCLike.re ⟪Ts y, y⟫_ℂ / ‖(y : Sᗮ)‖ ^ 2) := ⟨‖Ts.toContinuousLinearMap‖, by
        rintro _ ⟨y, rfl⟩; rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr y.property))]
        calc RCLike.re ⟪Ts y, y⟫_ℂ ≤ ‖⟪Ts y, y⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖Ts y‖ * ‖(y : Sᗮ)‖ := norm_inner_le_norm _ _
          _ ≤ (‖Ts.toContinuousLinearMap‖ * ‖(y : Sᗮ)‖) * ‖(y : Sᗮ)‖ := by
              gcongr; exact Ts.toContinuousLinearMap.le_opNorm y.val
          _ = ‖Ts.toContinuousLinearMap‖ * ‖(y : Sᗮ)‖ ^ 2 := by ring⟩
      simpa [μ, Ts, show ‖(⟨x, hx⟩ : Sᗮ)‖ = 1 from hxn] using le_ciSup hbdd ⟨⟨x, hx⟩, hx_ne⟩
    let P := Submodule.span ℂ (Set.range (Sum.elim (fun _ : Fin 1 ↦ v₀)
      (fun _ : Fin 1 ↦ kramersOp v₀)))
    let S' := S ⊔ P
    have hP_le : P ≤ Sᗮ := Submodule.span_le.mpr fun x ⟨s, hs⟩ ↦ by
      rcases s with _ | _
      · simpa [← hs] using hv₀_mem
      · simpa [← hs] using hSorth_J v₀ hv₀_mem
    have hdim_P : Module.finrank ℂ P = 2 := by
      have hortho : Orthonormal ℂ (Sum.elim (fun _ : Fin 1 ↦ v₀) (fun _ : Fin 1 ↦ kramersOp v₀)) :=
        (kramers_orthonormal_iff (fun _ : Fin 1 ↦ v₀)).mpr
          ⟨fun _ ↦ hv₀_norm, fun i j h ↦ (h (Subsingleton.elim i j)).elim,
            fun _ _ ↦ inner_self_kramersOp v₀⟩
      rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_sum, Fintype.card_fin]
    have hdim_S' : Module.finrank ℂ S' + 2 * k = 2 * n := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq S P
      have hdisj : Disjoint S P := Submodule.disjoint_def.mpr fun x hxS hxP ↦
        inner_self_eq_zero.mp (hP_le hxP x hxS)
      rw [hdisj.eq_bot, finrank_bot, add_zero, hdim_P] at hsup
      have : Module.finrank ℂ S' = Module.finrank ℂ ↥(S ⊔ P) := rfl; omega
    obtain ⟨v', d', hanti', hmem', heig', horth'⟩ := ih S' hdim_S'
      (fun x hx ↦ by
        obtain ⟨s, hs, p, hp, rfl⟩ := Submodule.mem_sup.mp hx; rw [map_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (hSH s hs)) (Submodule.mem_sup_right ?_)
        refine Submodule.span_induction (by
          rintro _ ⟨_ | _, rfl⟩
          · rw [Sum.elim_inl, hv₀_eig]; exact P.smul_mem _ (Submodule.subset_span ⟨Sum.inl 0, rfl⟩)
          · rw [Sum.elim_inr, hJv₀_eig]
            exact P.smul_mem _ (Submodule.subset_span ⟨Sum.inr 0, rfl⟩))
          (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact P.add_mem ha hb)
          (fun c _ _ ha ↦ by rw [map_smul]; exact P.smul_mem c ha) hp)
      (fun x hx ↦ by
        obtain ⟨s, hs, p, hp, rfl⟩ := Submodule.mem_sup.mp hx; rw [kramersOp_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hSJ s hs))
          (Submodule.mem_sup_right (kramers_span_closed (fun _ : Fin 1 ↦ v₀) p hp)))
    obtain ⟨hnorm', horth'', hJorth'⟩ := (kramers_orthonormal_iff v').mp horth'
    have hkv (j : Fin k) := kramers_orthogonal_of_mem_orthogonal
      (Submodule.mem_sup_right (Submodule.subset_span ⟨Sum.inl 0, rfl⟩) : v₀ ∈ S')
      (Submodule.mem_sup_right (Submodule.subset_span ⟨Sum.inr 0, rfl⟩) : kramersOp v₀ ∈ S')
      (hmem' j)
    refine ⟨Fin.cons v₀ v', Fin.cons μ d', ?_,
      Fin.cases hv₀_mem fun j ↦ Submodule.orthogonal_le le_sup_left (hmem' j),
      Fin.cases hv₀_eig heig', (kramers_orthonormal_iff (Fin.cons v₀ v')).mpr
        ⟨Fin.cases hv₀_norm hnorm', ?_, ?_⟩⟩
    · intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact fun _ ↦ le_rfl
      · intro _; simp only [Fin.cons_succ, Fin.cons_zero]
        have hre : RCLike.re ⟪T (v' j'), v' j'⟫_ℂ = d' j' := by
          rw [heig' j', inner_smul_left, inner_self_eq_norm_sq_to_K, hnorm' j']; simp
        rw [← hre]; exact hμ_ge (v' j') (Submodule.orthogonal_le le_sup_left (hmem' j')) (hnorm' j')
      · exact fun h0 ↦ absurd h0 (not_le_of_gt (Fin.succ_pos i'))
      · exact fun hij ↦ hanti' (Fin.succ_le_succ_iff.mp hij)
    · intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact fun h ↦ (h rfl).elim
      · exact fun _ ↦ (hkv j').1
      · exact fun _ ↦ (hkv i').2.1
      · exact fun hij ↦ horth'' i' j' fun h ↦ hij (congrArg Fin.succ h)
    · intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact inner_self_kramersOp v₀
      · exact (hkv j').2.2.1
      · exact (hkv i').2.2.2
      · exact hJorth' i' j'

private lemma exists_quatUnitary_of_kramers_orthonormal {n : ℕ}
    (v : Fin n → EuclideanSpace ℂ (Fin n ⊕ Fin n))
    (horth : Orthonormal ℂ (Sum.elim v (fun j ↦ kramersOp (v j)))) :
    ∃ Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      (∀ r j, Q.quatToComplex r (Sum.inl j) = (v j).ofLp r) ∧
      (∀ r j, Q.quatToComplex r (Sum.inr j) = (kramersOp (v j)).ofLp r) := by
  let W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.of fun r s ↦ Sum.elim (fun j ↦ (v j).ofLp r) (fun j ↦ (kramersOp (v j)).ofLp r) s
  have hWJ : W * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * W.map star := by
    ext r s; rcases s with j | j
    · rw [mul_J_inl, show (Matrix.J (Fin n) ℂ * W.map star) r (Sum.inl j) = (kramersOp (v j)).ofLp r
        by rw [Matrix.mul_apply, kramersOp_ofLp, Matrix.mulVec, dotProduct]
           exact Finset.sum_congr rfl fun _ _ ↦ by simp [W]]; rfl
    · rw [mul_J_inr, show (Matrix.J (Fin n) ℂ * W.map star) r (Sum.inr j) =
          (kramersOp (kramersOp (v j))).ofLp r by
        rw [Matrix.mul_apply, kramersOp_ofLp, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [W], kramersOp_kramersOp]; rfl
  have hWhW : Wᴴ * W = 1 := by
    ext s₁ s₂
    rw [show (Wᴴ * W) s₁ s₂ =
        ⟪Sum.elim v (fun j ↦ kramersOp (v j)) s₁, Sum.elim v (fun j ↦ kramersOp (v j)) s₂⟫_ℂ by
      rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rcases s₁ with i | i <;> rcases s₂ with j | j <;> simp [W, mul_comm],
      orthonormal_iff_ite.mp horth s₁ s₂, Matrix.one_apply]
  have hWu : W ∈ unitaryGroup (Fin n ⊕ Fin n) ℂ := (Matrix.mem_unitaryGroup_iff').mpr hWhW
  obtain ⟨Q, hQ⟩ := (mem_range_quatToComplex_iff (M := W)).mpr hWJ
  refine ⟨Q, ?_, fun _ _ ↦ by rw [hQ]; rfl, fun _ _ ↦ by rw [hQ]; rfl⟩
  rw [Unitary.mem_iff, star_eq_conjTranspose]; constructor <;>
    rw [← quatToComplex_inj, quatToComplex_mul, quatToComplex_conjTranspose, quatToComplex_one, hQ]
  · exact Matrix.mem_unitaryGroup_iff'.mp hWu
  · exact Matrix.mem_unitaryGroup_iff.mp hWu

private lemma quatToComplex_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (diagonal fun i : Fin n ↦ (d i : ℍ[ℝ])).quatToComplex =
      diagonal (Sum.elim (fun i ↦ (d i : ℂ)) (fun i ↦ (d i : ℂ))) := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> by_cases hij : i = j <;>
    simp [quatToComplex_inl_inl, quatToComplex_inl_inr, quatToComplex_inr_inl,
      quatToComplex_inr_inr, hij, Quaternion.cFst_coe, Quaternion.cSnd_coe]

private lemma eq_of_quatToComplex_inl {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    (h : ∀ t (j : Fin n), A.quatToComplex t (Sum.inl j) = B.quatToComplex t (Sum.inl j)) :
    A = B :=
  Matrix.ext fun i j ↦ Quaternion.ext_cFst_cSnd
    (by simpa [quatToComplex_inl_inl] using h (Sum.inl i) j)
    (by have hr := h (Sum.inr i) j
        simp only [quatToComplex_inr_inl, neg_inj, star_inj] at hr; exact hr)

/-- **Quaternion Hermitian Spectral Theorem**: every Hermitian `H : Matrix (Fin n) (Fin n) ℍ[ℝ]`
diagonalizes as `H = Q * diagonal (fun i ↦ (d i : ℍ[ℝ])) * Qᴴ` with unitary `Q` and antitone `d`. -/
theorem IsHermitian.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hH : H.IsHermitian) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℝ),
      Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧ Antitone d ∧
        H = Q * diagonal (fun i ↦ (d i : ℍ[ℝ])) * Qᴴ := by
  obtain ⟨v, d, hanti, _, heig, horth⟩ := exists_kramers_eigenbasis_extension H hH n ⊥ (by simp)
    (by intro x hx; simp at hx; simp [hx]) (by intro x hx; simp at hx; simp [hx, kramersOp])
  obtain ⟨Q, hQ, hQ_inl, _⟩ := exists_quatUnitary_of_kramers_orthonormal v horth
  refine ⟨Q, d, hQ, hanti, ?_⟩
  suffices hHQ : H * Q = Q * diagonal (fun i ↦ (d i : ℍ[ℝ])) by
    calc H = (H * Q) * Qᴴ := by rw [Matrix.mul_assoc, unitary_mul_h hQ, Matrix.mul_one]
      _ = Q * diagonal (fun i ↦ (d i : ℍ[ℝ])) * Qᴴ := by rw [hHQ]
  apply eq_of_quatToComplex_inl; intro r j
  rw [quatToComplex_mul, quatToComplex_mul, quatToComplex_diagonal_real, mul_diagonal,
    show (H.quatToComplex * Q.quatToComplex) r (Sum.inl j) =
      (toEuclideanLin H.quatToComplex (v j)).ofLp r by
      rw [Matrix.mul_apply]; change ∑ t, H.quatToComplex r t * Q.quatToComplex t (Sum.inl j) =
        (H.quatToComplex *ᵥ (v j).ofLp) r; simp [Matrix.mulVec, dotProduct, hQ_inl],
    heig j]
  simp [hQ_inl, mul_comm]

private lemma reindex_mem_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {U : Matrix m m ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ])) :
    Matrix.reindex e e U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  constructor
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.2, Matrix.submatrix_one_equiv]

/-- **Quaternionic Hermitian spectral theorem (conjugation form)**: for every finite index set `n`
and every Hermitian matrix $H \in M_n(\mathbb{H})$, there exist a quaternionic unitary matrix
$U \in \mathrm{U}_n(\mathbb{H})$ and a real tuple $d : n \to \mathbb{R}$ such that
$U^* H U = \mathrm{diag}(d)$. -/
theorem IsHermitian.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ),
      U.valᴴ * H * U.val = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Hfin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ] := Matrix.reindex e e H
  have hHfin : Hfin.IsHermitian := by
    change (Matrix.reindex e e H)ᴴ = Matrix.reindex e e H
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, hH.eq]
  obtain ⟨Q, dfin, hQ, _, hQeq⟩ := hHfin.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion
  have hdiag : Qᴴ * Hfin * Q = Matrix.diagonal (fun i ↦ (dfin i : ℍ[ℝ])) := by
    rw [hQeq]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, unitary_h_mul hQ,
      Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨Matrix.reindex e.symm e.symm Q, reindex_mem_unitary e.symm hQ⟩, dfin ∘ e, ?_⟩
  have hmul : (Matrix.reindex e.symm e.symm Q)ᴴ * H * Matrix.reindex e.symm e.symm Q =
      Matrix.reindex e.symm e.symm (Qᴴ * Hfin * Q) := by
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.reindex_apply]
    have hH' : H = Hfin.submatrix e e := Matrix.ext fun i j ↦ by simp [Hfin]
    conv_lhs => rw [hH']
    change (Qᴴ.submatrix e e * Hfin.submatrix e e) * Q.submatrix e e =
      (Qᴴ * Hfin * Q).submatrix e e
    rw [Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_mul_equiv _ _ _ e]
  rw [hmul, hdiag, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

/-- **Quaternionic Hermitian spectral theorem (factorization form)**: for every finite index set `n`
and every Hermitian matrix $H \in M_n(\mathbb{H})$, there exist a quaternionic unitary matrix
$U \in \mathrm{U}_n(\mathbb{H})$ and a real tuple $d : n \to \mathbb{R}$ such that
$H = U\,\mathrm{diag}(d)\,U^*$. -/
theorem IsHermitian.exists_quatUnitary_mul_diagonal_mul_conjTranspose
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ),
      H = U.val * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.valᴴ := by
  obtain ⟨U, d, hU⟩ := hH.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal
  have hUU : U.val * U.valᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.property.2
  refine ⟨U, d, ?_⟩
  calc
    H = (U.val * U.valᴴ) * H * (U.val * U.valᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = U.val * (U.valᴴ * H * U.val) * U.valᴴ := by simp only [Matrix.mul_assoc]
    _ = U.val * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.valᴴ := by rw [hU]

/-- **Real unit eigenpair of a quaternionic Hermitian matrix**: every Hermitian matrix
$H \in M_n(\mathbb{H})$ on a nonempty finite index set admits a real eigenvalue $\mu \in \mathbb{R}$
and a unit eigenvector $v \in \mathbb{H}^n$ satisfying $v^* v = 1$ and $H v = \mu v$. -/
theorem IsHermitian.exists_real_eigenpair_quaternion {n : Type*} [Fintype n] [Nonempty n]
    {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) :
    ∃ (μ : ℝ) (v : n → ℍ[ℝ]), star v ⬝ᵥ v = 1 ∧ H *ᵥ v = μ • v := by
  classical
  obtain ⟨U, d, hfac⟩ := hH.exists_quatUnitary_mul_diagonal_mul_conjTranspose
  have hUhU : U.valᴴ * U.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.property.1
  let i₀ : n := Classical.arbitrary n
  let v : n → ℍ[ℝ] := U.val *ᵥ Pi.single i₀ 1
  refine ⟨d i₀, v, ?_, ?_⟩
  · rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUhU,
      Matrix.vecMul_one, dotProduct, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hdiag : Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ Pi.single i₀ (1 : ℍ[ℝ]) =
        d i₀ • Pi.single i₀ (1 : ℍ[ℝ]) := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [Matrix.mulVec_diagonal, ← Quaternion.coe_mul_eq_smul]
      · simp [Matrix.mulVec_diagonal, hi]
    calc H *ᵥ v
        = (U.val * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.valᴴ) *ᵥ
            (U.val *ᵥ Pi.single i₀ 1) := by
          rw [hfac]
      _ = (U.val * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *
          (U.valᴴ * U.val)) *ᵥ Pi.single i₀ 1 := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.val *ᵥ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ Pi.single i₀ 1) := by
          rw [hUhU, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = U.val *ᵥ (d i₀ • Pi.single i₀ 1) := by rw [hdiag]
      _ = d i₀ • v := by rw [Matrix.mulVec_smul]

open scoped ComplexOrder in
/-- `H.quatToComplex.PosSemidef` iff `H = Q * diagonal (fun i ↦ (d i : ℍ[ℝ])) * Qᴴ` with unitary
`Q` and antitone nonnegative `d`. -/
theorem posSemidef_quatToComplex_iff_exists_unitary_diagonal_nonneg {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} :
    H.quatToComplex.PosSemidef ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℝ),
        Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧ Antitone d ∧ (∀ i, 0 ≤ d i) ∧
          H = Q * diagonal (fun i ↦ (d i : ℍ[ℝ])) * Qᴴ := by
  refine ⟨fun hpsd ↦ ?_, ?_⟩
  · have hH : H.IsHermitian := isHermitian_quatToComplex_iff.mp hpsd.isHermitian
    obtain ⟨Q, d, hQ, hanti, hHd⟩ := hH.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion
    refine ⟨Q, d, hQ, hanti, fun i ↦ ?_, hHd⟩
    have hdiag : (diagonal (fun j : Fin n ↦ (d j : ℍ[ℝ]))).quatToComplex.PosSemidef := by
      rw [show (diagonal (fun j : Fin n ↦ (d j : ℍ[ℝ]))).quatToComplex =
          Q.quatToComplexᴴ * H.quatToComplex * Q.quatToComplex by
        rw [← quatToComplex_conjTranspose, ← quatToComplex_mul, ← quatToComplex_mul, hHd]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, unitary_h_mul hQ,
          Matrix.one_mul, Matrix.mul_one]]
      exact hpsd.conjTranspose_mul_mul_same Q.quatToComplex
    simpa [quatToComplex_diagonal_real, diagonal_apply, Complex.nonneg_iff] using
      hdiag.diag_nonneg (i := Sum.inl i)
  · rintro ⟨Q, d, _, _, hnn, rfl⟩
    rw [quatToComplex_mul, quatToComplex_mul, quatToComplex_conjTranspose,
      quatToComplex_diagonal_real]
    exact (posSemidef_diagonal_iff.mpr fun s ↦ by
      rcases s with i | i <;> simp [Complex.nonneg_iff, hnn i]).mul_mul_conjTranspose_same _

open scoped ComplexOrder in
/-- **Hermitian square root of a quaternionic PSD matrix**. -/
theorem exists_isHermitian_mul_self_of_posSemidef_quatToComplex {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hH : H.quatToComplex.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℍ[ℝ], B.IsHermitian ∧ B.quatToComplex.PosSemidef ∧ H = B * B := by
  obtain ⟨Q, d, hQ, hanti, hnn, hHd⟩ :=
    posSemidef_quatToComplex_iff_exists_unitary_diagonal_nonneg.mp hH
  let B := Q * diagonal (fun i ↦ (Real.sqrt (d i) : ℍ[ℝ])) * Qᴴ
  refine ⟨B, ?_, posSemidef_quatToComplex_iff_exists_unitary_diagonal_nonneg.mpr
    ⟨Q, fun i ↦ Real.sqrt (d i), hQ, fun _ _ hij ↦ Real.sqrt_le_sqrt (hanti hij),
      fun _ ↦ Real.sqrt_nonneg _, rfl⟩, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 2; exact congrArg diagonal (funext fun i ↦ by simp)
  · rw [hHd, show diagonal (fun i : Fin n ↦ (d i : ℍ[ℝ])) =
        diagonal (fun i ↦ (Real.sqrt (d i) : ℍ[ℝ])) *
          diagonal (fun i ↦ (Real.sqrt (d i) : ℍ[ℝ])) by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal
        (funext fun i ↦ by rw [← Quaternion.coe_mul, Real.mul_self_sqrt (hnn i)])]
    simp only [B, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, unitary_h_mul hQ, Matrix.one_mul]

open scoped ComplexOrder in
/-- `H.quatToComplex.PosSemidef` iff `H = Bᴴ * B` for some `B : Matrix (Fin n) (Fin n) ℍ[ℝ]`. -/
theorem posSemidef_quatToComplex_iff_exists_conjTranspose_mul {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} :
    H.quatToComplex.PosSemidef ↔ ∃ B : Matrix (Fin n) (Fin n) ℍ[ℝ], H = Bᴴ * B :=
  ⟨fun h ↦ let ⟨B, hBh, _, hBB⟩ := exists_isHermitian_mul_self_of_posSemidef_quatToComplex h
      ⟨B, by rwa [hBh.eq]⟩,
   fun ⟨_, h⟩ ↦ by
      rw [h, quatToComplex_mul, quatToComplex_conjTranspose]
      exact posSemidef_conjTranspose_mul_self _⟩

end QuaternionSpectral

/-! ### 3. Quaternion singular value decomposition and doubled complex singular values -/

section QuaternionSVD

/-- Interleaves `Fin k ⊕ Fin k` into `Fin (2 * k)` via `inl i ↦ 2 * i`, `inr i ↦ 2 * i + 1`. -/
@[expose] def quatInterleaveEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
  invFun j := if h : j.val % 2 =
      0 then Sum.inl ⟨j.val / 2, by omega⟩ else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv s := by
    rcases s with i | i
    · simp
    · simp [Fin.ext_iff]; omega
  right_inv j := by
    by_cases h : j.val % 2 = 0 <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr] <;>
      exact Fin.ext (by dsimp; omega)

/-- Reindexing rows and columns preserves singular values of `toEuclideanLin M`. -/
theorem singularValues_reindex {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] [DecidableEq α₂] [DecidableEq β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (M : Matrix α₁ α₂ ℂ) :
    (toEuclideanLin (reindex e₁ e₂ M)).singularValues = (toEuclideanLin M).singularValues := by
  let L₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₁
  let L₂ := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₂).symm
  have hlin : toEuclideanLin (reindex e₁ e₂ M) =
      (L₁ : EuclideanSpace ℂ α₁ →ₗ[ℂ] EuclideanSpace ℂ β₁) ∘ₗ toEuclideanLin M ∘ₗ
        (L₂ : EuclideanSpace ℂ β₂ →ₗ[ℂ] EuclideanSpace ℂ α₂) := by
    ext x i; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, L₁, L₂,
      LinearIsometryEquiv.piLpCongrLeft_symm]
    change (reindex e₁ e₂ M *ᵥ x.ofLp) i = (M *ᵥ (fun a ↦ x.ofLp (e₂ a))) (e₁.symm i)
    rw [reindex_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact Fintype.sum_equiv e₂.symm _ _ (fun _ ↦ by simp)
  rw [hlin, LinearMap.singularValues_linearIsometryEquiv_comp L₁,
    LinearMap.singularValues_comp_linearIsometryEquiv _ L₂]

/-- Repeats each entry of `d : Fin (min m n) → ℝ` twice on `Fin (min (2 * m) (2 * n))`. -/
@[expose] def doubleVec {m n : ℕ} (d : Fin (min m n) → ℝ) : Fin (min (2 * m) (2 * n)) → ℝ :=
  fun j ↦ d ⟨j.val / 2, lt_min (by have := (Nat.lt_min.mp j.isLt).1; omega)
    (by have := (Nat.lt_min.mp j.isLt).2; omega)⟩

/-- Entrywise formula for `Matrix.doubleVec`. -/
@[simp, grind =]
theorem doubleVec_apply {m n : ℕ} (d : Fin (min m n) → ℝ) (j : Fin (min (2 * m) (2 * n))) :
    doubleVec d j = d ⟨j.val / 2, lt_min (by have := (Nat.lt_min.mp j.isLt).1; omega)
      (by have := (Nat.lt_min.mp j.isLt).2; omega)⟩ := rfl

/-- Interleaving `quatToComplex` of a real rectangular diagonal yields the doubled diagonal. -/
theorem reindex_interleave_quatToComplex_rectDiagonal {m n : ℕ} (d : Fin (min m n) → ℝ) :
    reindex (quatInterleaveEquiv m) (quatInterleaveEquiv n)
        (rectDiagonal m n (fun i ↦ (d i : ℍ[ℝ]))).quatToComplex =
      rectDiagonal (2 * m) (2 * n) (fun j ↦ (doubleVec d j : ℂ)) := by
  ext i j; rw [reindex_apply, submatrix_apply]
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
    simp only [quatInterleaveEquiv, Equiv.coe_fn_symm_mk, hi, hj, ↓reduceDIte,
      quatToComplex_inl_inl, quatToComplex_inl_inr, quatToComplex_inr_inl, quatToComplex_inr_inr]
  · by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [rectDiagonal_apply_same m n _ _ _ (by dsimp; omega)
          (lt_min (by dsimp; omega) (by dsimp; omega)),
        rectDiagonal_apply_same (2 * m) (2 * n) _ i j hij (lt_min i.isLt (hij ▸ j.isLt)),
        Quaternion.cFst_coe]; rfl
    · rw [rectDiagonal_apply_ne m n _ (by dsimp; omega),
        rectDiagonal_apply_ne (2 * m) (2 * n) _ hij, Quaternion.cFst_zero]
  · rw [rectDiagonal_apply_ne (2 * m) (2 * n) _ (by omega), rectDiagonal_def, of_apply]
    split_ifs <;> simp [Quaternion.cSnd_coe, Quaternion.cSnd_zero]
  · rw [rectDiagonal_apply_ne (2 * m) (2 * n) _ (by omega), rectDiagonal_def, of_apply]
    split_ifs <;> simp [Quaternion.cSnd_coe, Quaternion.cSnd_zero]
  · by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [rectDiagonal_apply_same m n _ _ _ (by dsimp; omega)
          (lt_min (by dsimp; omega) (by dsimp; omega)),
        rectDiagonal_apply_same (2 * m) (2 * n) _ i j hij (lt_min i.isLt (hij ▸ j.isLt)),
        Quaternion.cFst_coe, RCLike.star_def, Complex.conj_ofReal]; rfl
    · rw [rectDiagonal_apply_ne m n _ (by dsimp; omega),
        rectDiagonal_apply_ne (2 * m) (2 * n) _ hij, Quaternion.cFst_zero, star_zero]

/-- Interleaving the complex adjoint of a quaternionic unitary matrix is complex unitary. -/
theorem quatUnitary_interleave_mem {p : ℕ} {W : Matrix (Fin p) (Fin p) ℍ[ℝ]}
    (hW : W ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    reindex (quatInterleaveEquiv p) (quatInterleaveEquiv p) W.quatToComplex ∈
      unitary (Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]; constructor <;>
    simp [reindex_apply, ← quatToComplex_conjTranspose, ← quatToComplex_mul,
      unitary_h_mul hW, unitary_mul_h hW, quatToComplex_one]

/-- Interleaving `quatToComplex` converts a QSVD into an ordered complex SVD with doubled values. -/
theorem interleave_quatToComplex_ordered_svd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {σ : Fin (min m n) → ℝ} (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) :
    reindex (quatInterleaveEquiv m) (quatInterleaveEquiv n) A.quatToComplex =
      reindex (quatInterleaveEquiv m) (quatInterleaveEquiv m) U.quatToComplex *
        rectDiagonal (2 * m) (2 * n) (fun j ↦ (doubleVec σ j : ℂ)) *
        (reindex (quatInterleaveEquiv n) (quatInterleaveEquiv n) V.quatToComplex)ᴴ := by
  rw [← reindex_interleave_quatToComplex_rectDiagonal, conjTranspose_reindex, hA,
    quatToComplex_mul, quatToComplex_mul, quatToComplex_conjTranspose]
  simp [reindex_apply]

private lemma card_fin_lt {p k : ℕ} (hk : k ≤ p) :
    (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < k).card = k :=
  Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, lt_of_lt_of_le hj hk⟩)
    (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2, Fin.ext rfl⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) (fun _ _ _ _ h ↦ congrArg Fin.val h)

/-- For an antitone `f : Fin p → ℝ`, `0 < f j` iff `j` lies below the count of positive values. -/
theorem antitone_pos_iff_lt_card {p : ℕ} {f : Fin p → ℝ} (hf : Antitone f)
    [DecidablePred (fun i ↦ 0 < f i)] :
    ∀ j : Fin p, 0 < f j ↔ (j : ℕ) < (Finset.univ.filter fun i : Fin p ↦ 0 < f i).card := by
  let r := (Finset.univ.filter fun i : Fin p ↦ 0 < f i).card
  have hr_le : r ≤ p := (Finset.card_filter_le _ _).trans (by simp)
  have hsub : (Finset.univ.filter fun i : Fin p ↦ 0 < f i) =
      Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < r := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (by rw [card_fin_lt hr_le])
    have hle : (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < j.val + 1).card ≤ r :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hj).2
          (hf (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2))⟩
    rw [card_fin_lt j.isLt] at hle; omega
  exact fun j ↦ by simpa using Finset.ext_iff.mp hsub j

/-- **Quaternion Singular Value Decomposition (QSVD)**: every `A : Matrix (Fin m) (Fin n) ℍ[ℝ]`
factors as `U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ` with quaternionic unitary `U`, `V`,
and antitone nonnegative `σ : Fin (min m n) → ℝ`. -/
theorem exists_ordered_svd_quaternion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    ∃ (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) (V : Matrix (Fin n) (Fin n) ℍ[ℝ])
      (σ : Fin (min m n) → ℝ),
      U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) ∧ V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
        Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
        A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ := by
  open scoped ComplexOrder in
  obtain ⟨V, d, hV, hd_anti, hd_nn, hAV⟩ :=
    posSemidef_quatToComplex_iff_exists_unitary_diagonal_nonneg.mp
      (by
        rw [quatToComplex_mul, quatToComplex_conjTranspose]
        exact posSemidef_conjTranspose_mul_self _ : (Aᴴ * A).quatToComplex.PosSemidef)
  let B := A * V
  have hBgram : B.quatToComplexᴴ * B.quatToComplex =
      diagonal (Sum.elim (fun j : Fin n ↦ (d j : ℂ)) (fun j : Fin n ↦ (d j : ℂ))) := by
    rw [← quatToComplex_conjTranspose, ← quatToComplex_mul, ← quatToComplex_diagonal_real]
    congr 1; simp only [B, conjTranspose_mul, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Aᴴ A, hAV]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, unitary_h_mul hV,
      Matrix.one_mul, Matrix.mul_one]
  classical
  let r := (Finset.univ.filter fun j : Fin n ↦ 0 < d j).card
  have hpos_iff (j : Fin n) : 0 < d j ↔ (j : ℕ) < r := antitone_pos_iff_lt_card hd_anti j
  have hr_le_n : r ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  let u₀ : Fin r → EuclideanSpace ℂ (Fin m ⊕ Fin m) := fun j ↦
    let j' : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hr_le_n⟩
    WithLp.toLp 2 fun t ↦ ((Real.sqrt (d j'))⁻¹ : ℂ) * B.quatToComplex t (Sum.inl j')
  have hu₀_Kramers (j : Fin r) (t : Fin m ⊕ Fin m) :
      (kramersOp (u₀ j)).ofLp t = ((Real.sqrt (d ⟨j.val, lt_of_lt_of_le j.isLt hr_le_n⟩))⁻¹ : ℂ) *
        B.quatToComplex t (Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt hr_le_n⟩) := by
    let j' : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hr_le_n⟩
    have hBK : B.quatToComplex t (Sum.inr j') =
        (Matrix.J (Fin m) ℂ *ᵥ star (fun s ↦ B.quatToComplex s (Sum.inl j'))) t := by
      have hJ := congr_fun₂ (Matrix.quatToComplex_mul_J B) t (Sum.inl j')
      rw [← mul_J_inl B.quatToComplex t j', hJ, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [kramersOp_ofLp, hBK]; simp only [u₀, Matrix.mulVec, dotProduct, Pi.star_apply, star_mul',
      RCLike.star_def, Finset.mul_sum, map_inv₀, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu₀_inner (a b : Fin r) : ⟪u₀ a, u₀ b⟫_ℂ = if a = b then 1 else 0 := by
    let a' : Fin n := ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩
    let b' : Fin n := ⟨b.val, lt_of_lt_of_le b.isLt hr_le_n⟩
    rw [show ⟪u₀ a, u₀ b⟫_ℂ = ((Real.sqrt (d a'))⁻¹ : ℂ) * ((Real.sqrt (d b'))⁻¹ : ℂ) *
        (B.quatToComplexᴴ * B.quatToComplex) (Sum.inl a') (Sum.inl b') by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [u₀, conjTranspose_apply, Pi.star_apply, star_mul', RCLike.star_def,
          map_inv₀, Complex.conj_ofReal]; ring, hBgram]
    by_cases hab : a = b
    · subst hab; have hda : 0 < d a' := (hpos_iff a').mpr a.isLt
      rw [show diagonal (Sum.elim (fun j : Fin n ↦ (d j : ℂ)) (fun j : Fin n ↦ (d j : ℂ)))
        (Sum.inl a') (Sum.inl a') = (d a' : ℂ) by simp, ite_eq_left rfl]
      norm_cast; rw [← mul_inv, Real.mul_self_sqrt hda.le, inv_mul_cancel₀ hda.ne']
    · have hab' : a' ≠ b' := fun h ↦ hab (Fin.ext (by simpa [a', b'] using congrArg Fin.val h))
      rw [diagonal_apply_ne _ (by simp [hab']), mul_zero, ite_eq_right hab]
  have hu₀_Jorth (a b : Fin r) : ⟪u₀ a, kramersOp (u₀ b)⟫_ℂ = 0 := by
    let a' : Fin n := ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩
    let b' : Fin n := ⟨b.val, lt_of_lt_of_le b.isLt hr_le_n⟩
    rw [show ⟪u₀ a, kramersOp (u₀ b)⟫_ℂ = ((Real.sqrt (d a'))⁻¹ : ℂ) * ((Real.sqrt (d b'))⁻¹ : ℂ) *
        (B.quatToComplexᴴ * B.quatToComplex) (Sum.inl a') (Sum.inr b') by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [hu₀_Kramers b t]; simp only [u₀, conjTranspose_apply, Pi.star_apply, star_mul',
          RCLike.star_def, map_inv₀, Complex.conj_ofReal]; ring, hBgram]; simp
  have hu₀_norm (a : Fin r) : ‖u₀ a‖ = 1 := by
    have hc := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u₀ a)
    rw [hu₀_inner a a, ite_eq_left rfl] at hc
    have hsq : ‖u₀ a‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hc.symm)
    nlinarith [norm_nonneg (u₀ a)]
  have hu₀_orth : Orthonormal ℂ (Sum.elim u₀ (fun j ↦ kramersOp (u₀ j))) :=
    (kramers_orthonormal_iff u₀).mpr
      ⟨hu₀_norm, fun a b hab ↦ by rw [hu₀_inner a b, ite_eq_right hab], hu₀_Jorth⟩
  let S := Submodule.span ℂ (Set.range (Sum.elim u₀ (fun j ↦ kramersOp (u₀ j))))
  have hdim_S : Module.finrank ℂ S = 2 * r := by
    rw [finrank_span_eq_card hu₀_orth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      two_mul]
  have hr_le_m : r ≤ m := by
    have := Submodule.finrank_le S
    have : Module.finrank ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin m)) = 2 * m := by
      simp [finrank_euclideanSpace, Fintype.card_sum, two_mul]
    omega
  obtain ⟨u₁, _, _, hu₁_mem, _, hu₁_orth⟩ :=
    exists_kramers_eigenbasis_extension (0 : Matrix (Fin m) (Fin m) ℍ[ℝ]) (by simp [IsHermitian])
      (m - r) S (by omega) (by intro x _; simp [quatToComplex_zero]) (kramers_span_closed u₀)
  obtain ⟨hu₁_norm, hu₁_o, hu₁_Jo⟩ := (kramers_orthonormal_iff u₁).mp hu₁_orth
  let e_m : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_le_m))
  let u := fun i ↦ Sum.elim u₀ u₁ (e_m.symm i)
  have hkr (a : Fin r) (b : Fin (m - r)) := kramers_orthogonal_of_mem_orthogonal
    (Submodule.subset_span ⟨Sum.inl a, rfl⟩ : u₀ a ∈ S)
    (Submodule.subset_span ⟨Sum.inr a, rfl⟩ : kramersOp (u₀ a) ∈ S) (hu₁_mem b)
  obtain ⟨U, hU, hU_inl, _⟩ := exists_quatUnitary_of_kramers_orthonormal u
    ((kramers_orthonormal_iff u).mpr
      ⟨fun i ↦ by rcases hi : e_m.symm i with a | b <;> simp [u, hi, hu₀_norm, hu₁_norm],
       fun i j hij ↦ by
        have hsym : e_m.symm i ≠ e_m.symm j := fun h ↦ hij (e_m.symm.injective h)
        rcases hi : e_m.symm i with a | a <;> rcases hj : e_m.symm j with b | b <;>
          simp only [u, hi, hj, Sum.elim_inl, Sum.elim_inr]
        · rw [hu₀_inner a b, ite_eq_right (fun h ↦ hsym (by rw [hi, hj, h]))]
        · exact (hkr a b).1
        · exact (hkr b a).2.1
        · exact hu₁_o a b (fun h ↦ hsym (by rw [hi, hj, h])),
       fun i j ↦ by
        rcases hi : e_m.symm i with a | a <;> rcases hj : e_m.symm j with b | b <;>
          simp only [u, hi, hj, Sum.elim_inl, Sum.elim_inr]
        · exact hu₀_Jorth a b
        · exact (hkr a b).2.2.1
        · exact (hkr b a).2.2.2
        · exact hu₁_Jo a b⟩)
  let σ : Fin (min m n) → ℝ :=
      fun i ↦ Real.sqrt (d ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m n)⟩)
  refine ⟨U, V, σ, hU, hV, fun _ _ hij ↦ Real.sqrt_le_sqrt (hd_anti hij),
    fun _ ↦ Real.sqrt_nonneg _, ?_⟩
  suffices hBV : U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) = B by
    calc A = B * Vᴴ := by simp only [B, Matrix.mul_assoc, unitary_mul_h hV, Matrix.mul_one]
      _ = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ := by rw [hBV]
  apply eq_of_quatToComplex_inl; intro t j
  rw [quatToComplex_mul, Matrix.mul_apply, Fintype.sum_sum_type,
    show ∑ x : Fin m, U.quatToComplex t (Sum.inr x) *
        (rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ]))).quatToComplex (Sum.inr x) (Sum.inl j) = 0 from
      Finset.sum_eq_zero fun x _ ↦ by
        rw [quatToComplex_inr_inl, rectDiagonal_def, of_apply]
        split_ifs <;> simp [Quaternion.cSnd_coe, Quaternion.cSnd_zero], add_zero]
  by_cases hjr : (j : ℕ) < r
  · have hjm : (j : ℕ) < m := lt_of_lt_of_le hjr hr_le_m
    have hcol : e_m.symm ⟨j.val, hjm⟩ = Sum.inl ⟨j.val, hjr⟩ := by apply e_m.injective; simp [e_m]
    rw [Finset.sum_eq_single (⟨j.val, hjm⟩ : Fin m)
      (fun x _ hx ↦ by rw [quatToComplex_inl_inl,
        rectDiagonal_apply_ne m n _ (fun h ↦ hx (Fin.ext h)), Quaternion.cFst_zero, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      quatToComplex_inl_inl, rectDiagonal_apply_same m n _ ⟨j.val, hjm⟩ j rfl (lt_min hjm j.isLt),
      Quaternion.cFst_coe, hU_inl, show u ⟨j.val, hjm⟩ = u₀ ⟨j.val, hjr⟩ by simp [u, hcol]]
    simp only [u₀, σ]; rw [mul_comm, ← mul_assoc,
      show (Real.sqrt (d j) : ℂ) * ((Real.sqrt (d j))⁻¹ : ℂ) = 1 by
        norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr ((hpos_iff j).mpr hjr)).ne', one_mul]
  · have hdj : d j = 0 := le_antisymm (not_lt.mp fun hp ↦ hjr ((hpos_iff j).mp hp)) (hd_nn j)
    have hBz : B.quatToComplex t (Sum.inl j) = 0 := by
      have hdiag := congrArg Complex.reLm (congr_fun₂ hBgram (Sum.inl j) (Sum.inl j))
      rw [Matrix.mul_apply, map_sum] at hdiag
      simp only [diagonal_apply_eq, Sum.elim_inl, hdj, Complex.ofReal_zero, map_zero,
        conjTranspose_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.reLm_coe, Complex.ofReal_re] at hdiag
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp
          hdiag t (Finset.mem_univ t))
    rw [hBz]; refine Finset.sum_eq_zero fun x _ ↦ ?_; rw [quatToComplex_inl_inl]
    by_cases hx : (x : ℕ) = (j : ℕ) ∧ (x : ℕ) < min m n
    · rw [rectDiagonal_apply_same m n _ x j hx.1 hx.2, Quaternion.cFst_coe]
      have hxj : (⟨x, lt_of_lt_of_le hx.2 (min_le_right m n)⟩ : Fin n) = j := Fin.ext hx.1
      simp [σ, hxj, hdj]
    · rw [rectDiagonal_def, of_apply, dite_eq_right hx, Quaternion.cFst_zero, mul_zero]

/-- **Extension of quaternionic orthonormal tuples**: every $\mathbb{H}$-orthonormal $r$-tuple
$v_0, \dots, v_{r-1} \in \mathbb{H}^n$ with $r \le n$ extends to the first $r$ columns of a
quaternionic unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$. -/
theorem exists_quatUnitary_ext_orthonormal {r n : ℕ} (hr : r ≤ n)
    (v : Fin r → Fin n → ℍ[ℝ]) (hv : ∀ a b, star (v a) ⬝ᵥ v b = if a = b then 1 else 0) :
    ∃ U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      ∀ a : Fin r, U.val *ᵥ Pi.single (Fin.castLE hr a) 1 = v a := by
  let A : Matrix (Fin n) (Fin r) ℍ[ℝ] := Matrix.of fun i a ↦ v a i
  have hGram : Aᴴ * A = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    simpa [A, Matrix.mul_apply, dotProduct, conjTranspose_apply, Matrix.one_apply] using hv a b
  obtain ⟨U₀, V, σ, hU₀, hV, _, hnn, hA⟩ := exists_ordered_svd_quaternion A
  let D : Matrix (Fin n) (Fin r) ℍ[ℝ] := rectDiagonal n r (fun i ↦ (σ i : ℍ[ℝ]))
  have hDD : Dᴴ * D = 1 := by
    have hVGram : V * (Dᴴ * D) * Vᴴ = 1 := by
      calc
        V * (Dᴴ * D) * Vᴴ = V * (Dᴴ * (U₀ᴴ * U₀) * D) * Vᴴ := by
          rw [unitary_h_mul hU₀, Matrix.mul_one]
        _ = (U₀ * D * Vᴴ)ᴴ * (U₀ * D * Vᴴ) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Aᴴ * A := by rw [← hA]
        _ = 1 := hGram
    calc
      Dᴴ * D = (Vᴴ * V) * (Dᴴ * D) * (Vᴴ * V) := by
        rw [unitary_h_mul hV, Matrix.one_mul, Matrix.mul_one]
      _ = Vᴴ * (V * (Dᴴ * D) * Vᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [hVGram]
      _ = 1 := by rw [Matrix.mul_one, unitary_h_mul hV]
  have hσ1 : ∀ i : Fin (min n r), σ i = 1 := by
    intro i
    let j : Fin r := ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right n r)⟩
    have hjj := congr_fun₂ hDD j j
    rw [conjTranspose_rectDiagonal_mul_rectDiagonal, diagonal_apply_eq, Matrix.one_apply_eq] at hjj
    have hj : (j : ℕ) < n ∧ (j : ℕ) < min n r := ⟨lt_of_lt_of_le i.isLt (min_le_left n r), i.isLt⟩
    rw [dite_eq_left hj, Quaternion.star_coe, ← Quaternion.coe_mul,
      show (1 : ℍ[ℝ]) = ((1 : ℝ) : ℍ[ℝ]) from rfl, Quaternion.coe_inj] at hjj
    have hsq : σ i * σ i = 1 := hjj
    nlinarith [hnn i]
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let Wb : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) ℍ[ℝ] := Matrix.fromBlocks Vᴴ 0 0 1
  have hWb : Wb ∈ unitary (Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) ℍ[ℝ]) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]
    constructor <;>
      simp [Wb, fromBlocks_conjTranspose, fromBlocks_multiply, unitary_mul_h hV, unitary_h_mul hV,
        fromBlocks_one]
  let W : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.reindex e e Wb
  have hW : W ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := reindex_mem_unitary e hWb
  refine ⟨⟨U₀ * W, Submonoid.mul_mem _ hU₀ hW⟩, fun a ↦ ?_⟩
  have he_inl : e (Sum.inl a) = Fin.castLE hr a := Fin.ext (by simp [e])
  have hWcol : ∀ k : Fin n, W k (Fin.castLE hr a) = (D * Vᴴ) k a := by
    intro k
    dsimp only [W, D]
    rw [← he_inl, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      rectDiagonal_mul_apply]
    by_cases hk : (k : ℕ) < r
    · have hkmin : (k : ℕ) < min n r := lt_min k.isLt hk
      have hsym : e.symm k = Sum.inl ⟨k.val, hk⟩ := by
        apply e.injective
        exact Fin.ext (by simp [e])
      rw [dite_eq_left ⟨hk, hkmin⟩, hsym, hσ1, Quaternion.coe_one, one_mul]
      rfl
    · have hkr : ¬((k : ℕ) < r ∧ (k : ℕ) < min n r) := fun h ↦ hk h.1
      have hsym : e.symm k = Sum.inr ⟨k.val - r, by omega⟩ := by
        apply e.injective
        exact Fin.ext (by simp [e]; omega)
      rw [dite_eq_right hkr, hsym]
      rfl
  funext i
  rw [Matrix.mulVec_single_one]
  calc
    (U₀ * W) i (Fin.castLE hr a) = ∑ k : Fin n, U₀ i k * W k (Fin.castLE hr a) :=
      Matrix.mul_apply
    _ = ∑ k : Fin n, U₀ i k * (D * Vᴴ) k a := Finset.sum_congr rfl fun k _ ↦ by rw [hWcol k]
    _ = (U₀ * (D * Vᴴ)) i a := Matrix.mul_apply.symm
    _ = (U₀ * D * Vᴴ) i a := by rw [Matrix.mul_assoc]
    _ = A i a := congr_fun₂ hA.symm i a
    _ = v a i := rfl

/-- **Quaternionic Singular Value Decomposition (QSVD)**: every rectangular quaternionic matrix
$A \in M_{n_1 \times n_2}(\mathbb{H})$ factors as $A = U \Sigma V^*$ with quaternionic unitary
matrices $U \in \mathrm{U}_{n_1}(\mathbb{H})$ and $V \in \mathrm{U}_{n_2}(\mathbb{H})$ and a
nonnegative real rectangular diagonal matrix $\Sigma \in M_{n_1 \times n_2}(\mathbb{R})$. -/
theorem exists_quatSVD {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℍ[ℝ]) :
    ∃ (U : unitary (Matrix (Fin n₁) (Fin n₁) ℍ[ℝ]))
      (V : unitary (Matrix (Fin n₂) (Fin n₂) ℍ[ℝ]))
      (S : Matrix (Fin n₁) (Fin n₂) ℝ),
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      (∀ i j, 0 ≤ S i j) ∧
      A = U.val * S.map (↑) * V.valᴴ := by
  obtain ⟨U, V, σ, hU, hV, _, hnn, hA⟩ := exists_ordered_svd_quaternion A
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, rectDiagonal n₁ n₂ σ, ?_, ?_, ?_⟩
  · intro i j hij
    exact rectDiagonal_apply_ne n₁ n₂ σ hij
  · intro i j
    rw [rectDiagonal_def, of_apply]
    split_ifs with h
    · exact hnn ⟨i.val, h.2⟩
    · exact le_rfl
  · have hmap : (rectDiagonal n₁ n₂ σ).map (↑) =
        rectDiagonal n₁ n₂ (fun i ↦ (σ i : ℍ[ℝ])) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, rectDiagonal_def, of_apply]
      split_ifs <;> simp
    rw [hmap]
    exact hA

/-- The `k`-th canonical singular value of a quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ]`. -/
@[expose] noncomputable def quatSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) (k : ℕ) : ℝ :=
  (toEuclideanLin A.quatToComplex).singularValues (2 * k)

/-- Defining formula for `Matrix.quatSingularValue`. -/
theorem quatSingularValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) (k : ℕ) :
    quatSingularValue A k = (toEuclideanLin A.quatToComplex).singularValues (2 * k) := rfl

/-- `Matrix.quatSingularValue A` is antitone. -/
theorem quatSingularValue_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    Antitone (quatSingularValue A) := fun _ _ hij ↦
  (toEuclideanLin A.quatToComplex).singularValues_antitone (Nat.mul_le_mul_left 2 hij)

/-- Every quaternionic singular value is nonnegative. -/
theorem quatSingularValue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) (k : ℕ) :
    0 ≤ quatSingularValue A k := (toEuclideanLin A.quatToComplex).singularValues_nonneg (2 * k)

private lemma singularValues_quatToComplex_eq_doubleVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ]} {σ : Fin (min m n) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) (j : Fin (min (2 * m) (2 * n))) :
    (toEuclideanLin A.quatToComplex).singularValues j = doubleVec σ j := by
  rw [← singularValues_reindex (quatInterleaveEquiv m) (quatInterleaveEquiv n) A.quatToComplex]
  exact singularValues_toEuclideanLin_of_ordered_svd
    (quatUnitary_interleave_mem hU) (quatUnitary_interleave_mem hV)
    (fun _ _ h ↦ hanti (Nat.div_le_div_right h)) (fun _ ↦ hnn _)
    (interleave_quatToComplex_ordered_svd hA) j

/-- In any ordered QSVD `A = U * rectDiagonal m n σ * Vᴴ`, `A.quatToComplex` has singular value
`σ k` at index `2 * k`. -/
theorem singularValues_quatToComplex_two_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ]} {σ : Fin (min m n) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) (k : Fin (min m n)) :
    (toEuclideanLin A.quatToComplex).singularValues (2 * k.val) = σ k := by
  simpa [doubleVec] using singularValues_quatToComplex_eq_doubleVec hU hV hanti hnn hA
    ⟨2 * k.val, lt_min (by have := (Nat.lt_min.mp k.isLt).1; omega)
      (by have := (Nat.lt_min.mp k.isLt).2; omega)⟩

/-- In any ordered QSVD `A = U * rectDiagonal m n σ * Vᴴ`, `A.quatToComplex` also has singular
value `σ k` at the odd index `2 * k + 1` (Kramers multiplicity `2`). -/
theorem singularValues_quatToComplex_two_mul_add_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ]} {σ : Fin (min m n) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) (k : Fin (min m n)) :
    (toEuclideanLin A.quatToComplex).singularValues (2 * k.val + 1) = σ k := by
  have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
  simpa [doubleVec, hdiv] using singularValues_quatToComplex_eq_doubleVec hU hV hanti hnn hA
    ⟨2 * k.val + 1, lt_min (by have := (Nat.lt_min.mp k.isLt).1; omega)
      (by have := (Nat.lt_min.mp k.isLt).2; omega)⟩

/-- All singular values of `A.quatToComplex` at indices `j ≥ 2 * min m n` vanish. -/
theorem singularValues_quatToComplex_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ])
    {j : ℕ} (hj : 2 * min m n ≤ j) : (toEuclideanLin A.quatToComplex).singularValues j = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, ← rank_eq_finrank_range_toEuclideanLin]
  have h1 : A.quatToComplex.rank ≤ 2 * m := by
    simpa [Fintype.card_sum, two_mul] using rank_le_card_height A.quatToComplex
  have h2 : A.quatToComplex.rank ≤ 2 * n := by
    simpa [Fintype.card_sum, two_mul] using rank_le_card_width A.quatToComplex
  omega

/-- The singular values in any ordered QSVD of `A` coincide with `Matrix.quatSingularValue A`. -/
theorem quatSingularValue_eq_of_ordered_svd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ]} {σ : Fin (min m n) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) (k : Fin (min m n)) :
    quatSingularValue A k = σ k := singularValues_quatToComplex_two_mul hU hV hanti hnn hA k

/-- For `k ≥ min m n`, `Matrix.quatSingularValue A k = 0`. -/
theorem quatSingularValue_of_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ])
    {k : ℕ} (hk : min m n ≤ k) : quatSingularValue A k = 0 :=
  singularValues_quatToComplex_of_le A (Nat.mul_le_mul_left 2 hk)

/-- Paired complex singular values: `σ_{2k + 1}(A.quatToComplex) = quatSingularValue A k`. -/
theorem singularValues_quatToComplex_odd_eq_even {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) (k : ℕ) :
    (toEuclideanLin A.quatToComplex).singularValues (2 * k + 1) = quatSingularValue A k := by
  by_cases hk : k < min m n
  · obtain ⟨U, V, σ, hU, hV, hanti, hnn, hA⟩ := exists_ordered_svd_quaternion A
    rw [singularValues_quatToComplex_two_mul_add_one hU hV hanti hnn hA ⟨k, hk⟩,
      ← quatSingularValue_eq_of_ordered_svd hU hV hanti hnn hA ⟨k, hk⟩]
  · rw [singularValues_quatToComplex_of_le A (by omega), quatSingularValue_of_ge A (not_lt.mp hk)]

end QuaternionSVD

end Matrix
