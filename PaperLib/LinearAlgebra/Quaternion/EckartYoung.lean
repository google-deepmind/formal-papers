module

public import PaperLib.LinearAlgebra.Quaternion.SVD
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Quaternionic Matrix Rank, Frobenius Eckart–Young, and Spectral-Gap Uniqueness

Rank-`k` SVD truncation, Frobenius-norm Eckart–Young theorem and spectral-gap uniqueness over
`ℝ`, `ℂ`, and `ℍ[ℝ]`, quaternionic matrix rank (`Matrix.quatRank`) with `2 * A.quatRank =
A.quatToComplex.rank`, Frobenius norm doubling under `Matrix.quatToComplex`, and `Fin 2`
positive/negative witnesses.

## Main declarations

* `Matrix.mul_rectDiagonal_apply`, `Matrix.rectDiagonal_mul_conjTranspose_rectDiagonal`,
  `Matrix.rectDiagonal_sub`, `Matrix.exists_ordered_svd_rclike`.
* `Matrix.svdTrunc`, `Matrix.svdTrunc_def`, `Matrix.svdTrunc_zero`,
  `Matrix.frobenius_norm_sq_rectDiagonal`, `Matrix.rank_svdTrunc_le`,
  `Matrix.frobenius_norm_sq_sub_le_of_rank_le`, `Matrix.frobenius_norm_sq_sub_svdTrunc_eq`,
  `Matrix.svdTrunc_eq_of_singularValue_gap`, `Matrix.svdTrunc_fromBlocks_eq`.
* `Matrix.quatRank`, `Matrix.quatRank_le_of_eq_mul`, `Matrix.exists_mul_eq_of_quatRank`,
  `Matrix.quatRank_zero`, `Matrix.quatRank_svdTrunc_le`,
  `Matrix.two_mul_quatRank_eq_rank_quatToComplex`, `Matrix.quatRank_eq_card_pos_quatSingularValue`,
  `Matrix.quatRank_eq_zero_iff`, `Matrix.frobenius_norm_sq_quatToComplex`,
  `Matrix.frobenius_norm_sq_sub_le_of_quatRank_le`,
  `Matrix.frobenius_norm_sq_sub_quatSvdTrunc_eq`, `Matrix.quatSvdTrunc_eq_of_singularValue_gap`.
* `Matrix.exists_fin_two_quatRank_eq_one`, `Matrix.exists_fin_two_quatRank_eq_two`,
  `Matrix.exists_fin_two_isHermitian_not_posSemidef_quatToComplex`.

## References

* Sebastiaan P. C. van Schie, Boris Kramer, John T. Hwang, *Weighted Proper Orthogonal
  Decomposition for High-Dimensional Optimization*, arXiv:2508.09084 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion Matrix ComplexConjugate InnerProductSpace

namespace Matrix

private lemma unitary_h_mul' {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {U : Matrix (Fin n) (Fin n) R} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) R)) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU

private lemma unitary_mul_h' {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {U : Matrix (Fin n) (Fin n) R} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) R)) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU

private lemma reindex_mul {α₁ α₂ α₃ β₁ β₂ β₃ R : Type*} [Fintype α₂] [Fintype β₂]
    [NonUnitalNonAssocSemiring R] (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (e₃ : α₃ ≃ β₃)
    (A : Matrix α₁ α₂ R) (B : Matrix α₂ α₃ R) :
    reindex e₁ e₂ A * reindex e₂ e₃ B = reindex e₁ e₃ (A * B) := by simp [reindex_apply]

/-! ### 1. Rectangular diagonal helpers, `RCLike` ordered SVD, and Eckart–Young -/

section RCLikeEckartYoung

variable {𝕜 : Type*} [RCLike 𝕜] {m n p r : ℕ}

/-- Entrywise formula for multiplying a matrix on the right by `Matrix.rectDiagonal`. -/
theorem mul_rectDiagonal_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin m) (Fin p) R) (d : Fin r → R) (i : Fin m) (j : Fin n) :
    (A * rectDiagonal p n d) i j =
      if h : (j : ℕ) < p ∧ (j : ℕ) < r then A i ⟨j, h.1⟩ * d ⟨j, h.2⟩ else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h.1⟩ : Fin p)
      (fun _ _ ht ↦ by rw [rectDiagonal_apply_ne p n d (fun e ↦ ht (Fin.ext e)), mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim), rectDiagonal_apply_same p n d ⟨j, h.1⟩ j rfl h.2]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_; by_cases htj : (t : ℕ) = (j : ℕ)
    · rw [rectDiagonal_apply_of_ge p n d (by by_contra; exact h ⟨htj ▸ t.isLt, htj ▸ by omega⟩),
        mul_zero]
    · rw [rectDiagonal_apply_ne p n d htj, mul_zero]

/-- The product `rectDiagonal m n d * (rectDiagonal m n d)ᴴ` is diagonal. -/
theorem rectDiagonal_mul_conjTranspose_rectDiagonal {R : Type*} [NonUnitalNonAssocSemiring R]
    [StarAddMonoid R] (d : Fin r → R) :
    rectDiagonal m n d * (rectDiagonal m n d)ᴴ = diagonal fun i : Fin m ↦
      if h : (i : ℕ) < n ∧ (i : ℕ) < r then d ⟨i, h.2⟩ * star (d ⟨i, h.2⟩) else 0 := by
  simpa [rectDiagonal_conjTranspose, star_star] using
    conjTranspose_rectDiagonal_mul_rectDiagonal (m := n) (n := m) (star d)

/-- Subtracting two rectangular diagonal matrices subtracts their diagonal vectors. -/
theorem rectDiagonal_sub {R : Type*} [AddGroup R] (d₁ d₂ : Fin r → R) :
    rectDiagonal m n d₁ - rectDiagonal m n d₂ = rectDiagonal m n (d₁ - d₂) := by
  ext i j; simp only [Matrix.sub_apply, rectDiagonal_def, of_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- Full ordered singular value decomposition over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem exists_ordered_svd_rclike (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜),
      U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧ V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
        A = U * rectDiagonal m n (fun i : Fin (min m n) ↦
          ((toEuclideanLin A).singularValues i : 𝕜)) * Vᴴ := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜; let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U, V, hUV⟩ := (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  rw [show (Matrix.of fun (j : Fin m) (i : Fin n) ↦
        if (j : ℕ) = i then ((toEuclideanLin A).singularValues i : 𝕜) else 0) =
      rectDiagonal m n (fun i : Fin (min m n) ↦ ((toEuclideanLin A).singularValues i : 𝕜)) by
      ext j i; by_cases hji : (j : ℕ) = (i : ℕ)
      · rw [of_apply, ite_eq_left hji, rectDiagonal_apply_same m n _ j i hji
          (lt_min j.isLt (hji ▸ i.isLt))]; simp [hji]
      · rw [of_apply, ite_eq_right hji, rectDiagonal_apply_ne m n _ hji],
    show (U : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] _) = U.toLinearEquiv.toLinearMap from rfl,
    show (V : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] _) = V.toLinearEquiv.toLinearMap from rfl] at hUV
  refine ⟨U.toMatrix f.toBasis f.toBasis, (V.toMatrix e.toBasis e.toBasis)ᴴ,
    U.toMatrix_mem_unitaryGroup f f, Unitary.star_mem (V.toMatrix_mem_unitaryGroup e e), ?_⟩
  rw [conjTranspose_conjTranspose]
  simpa only [e, f, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using
    congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hUV

/-- Rank-`k` truncation of an SVD factorization `U * rectDiagonal m n σ * Vᴴ`. -/
def svdTrunc {R : Type*} [Zero R] [Star R] [NonUnitalNonAssocSemiring R]
    (U : Matrix (Fin m) (Fin m) R) (σ : Fin (min m n) → R)
    (V : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (Fin m) (Fin n) R :=
  U * rectDiagonal m n (fun i : Fin (min m n) ↦ if (i : ℕ) < k then σ i else 0) * Vᴴ

/-- Defining formula for `Matrix.svdTrunc`. -/
theorem svdTrunc_def {R : Type*} [Zero R] [Star R] [NonUnitalNonAssocSemiring R]
    (U : Matrix (Fin m) (Fin m) R) (σ : Fin (min m n) → R)
    (V : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    svdTrunc U σ V k =
      U * rectDiagonal m n (fun i : Fin (min m n) ↦ if (i : ℕ) < k then σ i else 0) * Vᴴ := rfl

/-- At `k = 0`, `Matrix.svdTrunc` vanishes. -/
@[simp, grind =]
theorem svdTrunc_zero {R : Type*} [NonUnitalSemiring R] [Star R]
    (U : Matrix (Fin m) (Fin m) R) (σ : Fin (min m n) → R) (V : Matrix (Fin n) (Fin n) R) :
    svdTrunc U σ V 0 = 0 := by
  rw [svdTrunc_def, show rectDiagonal m n (fun i ↦ if (i : ℕ) < 0 then σ i else 0) = 0 by
    ext i j; simp [rectDiagonal_def], Matrix.mul_zero, Matrix.zero_mul]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_re_trace (B : Matrix (Fin m) (Fin n) 𝕜) :
    ‖B‖ ^ 2 = RCLike.re (Bᴴ * B).trace := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq]

private theorem frobenius_norm_unitary_mul (U : Matrix (Fin m) (Fin m) 𝕜)
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    open scoped Matrix.Norms.Frobenius in ‖U * A‖ = ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, unitary_h_mul' hU, Matrix.one_mul])

private theorem frobenius_norm_mul_unitary (A : Matrix (Fin m) (Fin n) 𝕜)
    (V : Matrix (Fin n) (Fin n) 𝕜) (hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) :
    open scoped Matrix.Norms.Frobenius in ‖A * V‖ = ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace, conjTranspose_mul,
      Matrix.mul_assoc Vᴴ Aᴴ (A * V), trace_mul_comm Vᴴ, Matrix.mul_assoc Aᴴ (A * V) Vᴴ,
      Matrix.mul_assoc A V Vᴴ, unitary_mul_h' hV, Matrix.mul_one])

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum {α β E : Type*} [Fintype α] [Fintype β]
    [SeminormedAddCommGroup E] (M : Matrix α β E) : ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, ‖M i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- The squared Frobenius norm of `rectDiagonal m n d` equals `∑ i, ‖d i‖ ^ 2`. -/
theorem frobenius_norm_sq_rectDiagonal {E : Type*} [SeminormedAddCommGroup E]
    (d : Fin (min m n) → E) :
    open scoped Matrix.Norms.Frobenius in ‖rectDiagonal m n d‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_eq_sum]
  have hrow (i : Fin m) : ∑ j : Fin n, ‖rectDiagonal m n d i j‖ ^ 2 =
      if h : (i : ℕ) < min m n then ‖d ⟨i, h⟩‖ ^ 2 else 0 := by
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨i, (Nat.lt_min.mp hi).2⟩ : Fin n)
        (fun _ _ hj ↦ by rw [rectDiagonal_apply_ne m n d (fun h ↦ hj (Fin.ext h.symm)),
          norm_zero, zero_pow two_ne_zero])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        rectDiagonal_apply_same m n d i ⟨i, (Nat.lt_min.mp hi).2⟩ rfl hi]
    · exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [rectDiagonal_apply_of_ge m n d (Nat.le_of_not_lt hi), norm_zero, zero_pow two_ne_zero]
  simp_rw [hrow]
  let emb : Fin (min m n) ↪ Fin m := Fin.castLEEmb (Nat.min_le_left m n)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun i _ hi ↦ by
    split_ifs with h
    · exact (hi (Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩)).elim
    · rfl), Finset.sum_map]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [emb, k.isLt]

private lemma rectDiagonal_trunc_eq_mul {R : Type*} [Semiring R] (σ : Fin (min m n) → R) (k : ℕ) :
    rectDiagonal m n (fun i : Fin (min m n) ↦ if (i : ℕ) < k then σ i else 0) =
      rectDiagonal m (min k (min m n))
          (fun i : Fin (min k (min m n)) ↦ σ ⟨i, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) *
        rectDiagonal (min k (min m n)) n (fun _ : Fin (min k (min m n)) ↦ (1 : R)) := by
  rw [rectDiagonal_mul_rectDiagonal]; ext i j; simp only [mul_one, rectDiagonal_def, of_apply]
  by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < min m n
  · rw [dite_eq_left h]; by_cases hk : (i : ℕ) < k
    · rw [dite_eq_left ⟨h.1, lt_min hk h.2⟩, ite_eq_left hk]
    · rw [dite_eq_right (fun h' ↦ hk (lt_of_lt_of_le h'.2 (min_le_left _ _))), ite_eq_right hk]
  · rw [dite_eq_right h,
      dite_eq_right (fun h' ↦ h ⟨h'.1, lt_of_lt_of_le h'.2 (min_le_right _ _)⟩)]

/-- The rank of `svdTrunc U σ V k` over `𝕜` is at most `k`. -/
theorem rank_svdTrunc_le (U : Matrix (Fin m) (Fin m) 𝕜) (σ : Fin (min m n) → 𝕜)
    (V : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) : (svdTrunc U σ V k).rank ≤ k := by
  refine ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans ?_
  rw [rectDiagonal_trunc_eq_mul]
  exact ((rank_mul_le_left _ _).trans (rank_le_width _)).trans (min_le_left _ _)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-norm Eckart–Young lower bound over `𝕜 ∈ {ℝ, ℂ}`**: if `B.rank ≤ k`, then
`∑ i ∈ Finset.Ico k (min m n), ((toEuclideanLin A).singularValues i) ^ 2 ≤ ‖A - B‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_le_of_rank_le (A B : Matrix (Fin m) (Fin n) 𝕜) {k : ℕ}
    (hB : B.rank ≤ k) :
    ∑ i ∈ Finset.Ico k (min m n), ((toEuclideanLin A).singularValues i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  have hmin : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  rw [show ∑ i ∈ Finset.Ico k (min m n), ((toEuclideanLin A).singularValues i) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦
          k ≤ (j : ℕ)),
        ((toEuclideanLin A).singularValues i - (toEuclideanLin B).singularValues i) ^ 2 from
    Finset.sum_bij (fun i hi ↦ ⟨i, hmin.symm ▸ (Finset.mem_Ico.mp hi).2⟩)
      (fun i hi ↦ by simp [(Finset.mem_Ico.mp hi).1]) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun j hj ↦ ⟨j.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, hmin ▸ j.isLt⟩, Fin.ext
          rfl⟩)
      (fun i hi ↦ by
        rw [(LinearMap.singularValues_eq_zero_iff_le_finrank_range (toEuclideanLin B)).mpr
          (by rw [← rank_eq_finrank_range_toEuclideanLin]; exact hB.trans (Finset.mem_Ico.mp hi).1),
          sub_zero])]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    |>.trans (sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-norm Eckart–Young attainment over `𝕜 ∈ {ℝ, ℂ}`**: the squared Frobenius distance
from `A` to `svdTrunc U σ V k` equals `∑_{k ≤ i} σ i ^ 2`. -/
theorem frobenius_norm_sq_sub_svdTrunc_eq {A : Matrix (Fin m) (Fin n) 𝕜}
    {U : Matrix (Fin m) (Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin (min m n) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : 𝕜)) * Vᴴ) (k : ℕ) :
    ‖A - svdTrunc U (fun i ↦ (σ i : 𝕜)) V k‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ k ≤ (i : ℕ)), (σ i) ^ 2 := by
  rw [show A - svdTrunc U (fun i ↦ (σ i : 𝕜)) V k =
      U * rectDiagonal m n (fun i ↦ if k ≤ (i : ℕ) then (σ i : 𝕜) else 0) * Vᴴ by
      rw [hA, svdTrunc_def, ← Matrix.sub_mul, ← Matrix.mul_sub, rectDiagonal_sub]; congr 2
      exact congrArg (rectDiagonal m n) (funext fun i ↦ by
        simp only [Pi.sub_apply]; by_cases hi : (i : ℕ) < k <;>
          simp [hi, show ¬ k ≤ (i : ℕ) ↔ (i : ℕ) < k from not_le]),
    frobenius_norm_mul_unitary _ _ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hV),
    frobenius_norm_unitary_mul _ hU, frobenius_norm_sq_rectDiagonal, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : k ≤ (i : ℕ) <;> simp [hi, sq_abs]

/-- **Spectral-gap uniqueness of the rank-`k` SVD truncation over `𝕜 ∈ {ℝ, ℂ}`**. -/
theorem svdTrunc_eq_of_singularValue_gap {A : Matrix (Fin m) (Fin n) 𝕜}
    {U₁ U₂ : Matrix (Fin m) (Fin m) 𝕜} {V₁ V₂ : Matrix (Fin n) (Fin n) 𝕜}
    {σ₁ σ₂ : Fin (min m n) → ℝ}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (hV₁ : V₁ ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (hV₂ : V₂ ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hanti₁ : Antitone σ₁) (hanti₂ : Antitone σ₂) (hnn₁ : ∀ i, 0 ≤ σ₁ i) (hnn₂ : ∀ i, 0 ≤ σ₂ i)
    (hA₁ : A = U₁ * rectDiagonal m n (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ)
    (hA₂ : A = U₂ * rectDiagonal m n (fun i ↦ (σ₂ i : 𝕜)) * V₂ᴴ) {k : ℕ}
    (hgap : ∀ (i j : Fin (min m n)), (i : ℕ) < k → k ≤ (j : ℕ) → σ₁ j < σ₁ i) :
    svdTrunc U₁ (fun i ↦ (σ₁ i : 𝕜)) V₁ k = svdTrunc U₂ (fun i ↦ (σ₂ i : 𝕜)) V₂ k := by
  have hσeq : σ₁ = σ₂ := funext fun i ↦ by
    rw [← singularValues_toEuclideanLin_of_ordered_svd hU₁ hV₁ hanti₁ hnn₁ hA₁ i,
      singularValues_toEuclideanLin_of_ordered_svd hU₂ hV₂ hanti₂ hnn₂ hA₂ i]
  subst hσeq
  let D : Matrix (Fin m) (Fin n) 𝕜 := rectDiagonal m n (fun i ↦ (σ₁ i : 𝕜))
  let cond : Fin m → Prop :=
      fun i ↦ ∃ hin : (i : ℕ) < n, (i : ℕ) < k ∧ 0 < σ₁ ⟨i, lt_min i.isLt hin⟩
  classical
  let P : Matrix (Fin m) (Fin m) 𝕜 := diagonal fun i : Fin m ↦ if cond i then (1 : 𝕜) else 0
  have hPD : P * D = rectDiagonal m n (fun i ↦ if (i : ℕ) < k then (σ₁ i : 𝕜) else 0) := by
    ext i j; rw [diagonal_mul]; simp only [D, rectDiagonal_def, of_apply]
    by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < min m n
    · rw [dite_eq_left h, dite_eq_left h]; by_cases hk : (i : ℕ) < k
      · rw [ite_eq_left hk]; by_cases hp : 0 < σ₁ ⟨i, h.2⟩
        · rw [ite_eq_left (⟨(Nat.lt_min.mp h.2).2, hk, hp⟩ : cond i), one_mul]
        · rw [ite_eq_right (fun ⟨_, _, hp'⟩ ↦ hp hp'), zero_mul,
            le_antisymm (not_lt.mp hp) (hnn₁ _), RCLike.ofReal_zero]
      · rw [ite_eq_right hk, ite_eq_right (fun ⟨_, hk', _⟩ ↦ hk hk'), zero_mul]
    · rw [dite_eq_right h, dite_eq_right h, mul_zero]
  have hT {U : Matrix (Fin m) (Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜}
      (hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (hA : A = U * D * Vᴴ) :
      svdTrunc U (fun i ↦ (σ₁ i : 𝕜)) V k = (U * P * Uᴴ) * A := by
    rw [svdTrunc_def, ← hPD, hA]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, unitary_h_mul' hU, Matrix.one_mul]
  rw [hT hU₁ hA₁, hT hU₂ hA₂]; suffices hproj : U₁ * P * U₁ᴴ = U₂ * P * U₂ᴴ by rw [hproj]
  let W := U₁ᴴ * U₂
  have hAA {U : Matrix (Fin m) (Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜}
      (hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) (hA : A = U * D * Vᴴ) :
      A * Aᴴ = U * (D * Dᴴ) * Uᴴ := by
    rw [hA]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, unitary_h_mul' hV, Matrix.one_mul]
  have hW_comm : (D * Dᴴ) * W = W * (D * Dᴴ) := calc
    (D * Dᴴ) * W = U₁ᴴ * (U₁ * (D * Dᴴ) * U₁ᴴ) * U₂ := by
      simp only [W, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ U₁, unitary_h_mul' hU₁, Matrix.one_mul]
    _ = U₁ᴴ * (U₂ * (D * Dᴴ) * U₂ᴴ) * U₂ := by rw [← hAA hV₁ hA₁, hAA hV₂ hA₂]
    _ = W * (D * Dᴴ) := by simp only [W, Matrix.mul_assoc, unitary_h_mul' hU₂, Matrix.mul_one]
  let d : Fin m → ℝ := fun i ↦ if hi : (i : ℕ) < n then σ₁ ⟨i, lt_min i.isLt hi⟩ ^ 2 else 0
  have hDD : D * Dᴴ = diagonal fun i : Fin m ↦ (d i : 𝕜) := by
    rw [rectDiagonal_mul_conjTranspose_rectDiagonal]; congr 1; funext i; by_cases hi : (i : ℕ) < n
    · rw [dite_eq_left ⟨hi, lt_min i.isLt hi⟩]; simp [d, hi, sq]
    · rw [dite_eq_right (fun h ↦ hi h.1)]; simp [d, hi]
  have hlt_of (a b : Fin m) (ha : cond a) (hb : ¬ cond b) : d b < d a := by
    obtain ⟨han, hak, hapos⟩ := ha; simp only [d, dite_eq_left han]; split_ifs with hbn
    · by_cases hbk : (b : ℕ) < k
      · rw [le_antisymm (not_lt.mp fun hp ↦ hb ⟨hbn, hbk, hp⟩) (hnn₁ _), zero_pow two_ne_zero]
        exact sq_pos_of_pos hapos
      · exact pow_lt_pow_left₀ (hgap ⟨a, lt_min a.isLt han⟩ ⟨b, lt_min b.isLt hbn⟩ hak
          (not_lt.mp hbk))
          (hnn₁ _) two_ne_zero
    · exact sq_pos_of_pos hapos
  have hPW : P * W = W * P := by
    ext i j; rw [diagonal_mul, mul_diagonal]
    have hij := congr_fun₂ hW_comm i j; rw [hDD, diagonal_mul, mul_diagonal] at hij
    have hdiff : ((d i - d j : ℝ) : 𝕜) * W i j = 0 := by
      rw [RCLike.ofReal_sub, sub_mul, hij, mul_comm, sub_self]
    by_cases hi : cond i <;> by_cases hj : cond j <;> simp only [hi, hj, ↓reduceIte, one_mul,
      mul_one, zero_mul, mul_zero]
    · exact (mul_eq_zero.mp hdiff).resolve_left
        (by exact_mod_cast sub_ne_zero.mpr (hlt_of i j hi hj).ne')
    · exact ((mul_eq_zero.mp hdiff).resolve_left
        (by exact_mod_cast sub_ne_zero.mpr (hlt_of j i hj hi).ne)).symm
  calc U₁ * P * U₁ᴴ = U₁ * (P * W) * U₂ᴴ := by
        rw [← Matrix.mul_one (U₁ * P * U₁ᴴ), ← unitary_mul_h' hU₂]; simp only [W, Matrix.mul_assoc]
    _ = U₂ * P * U₂ᴴ := by
        rw [hPW]; simp only [W, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ U₁ᴴ,
          unitary_mul_h' hU₁, Matrix.one_mul]

private lemma reindex_fromBlocks_rectDiagonal {k m' n' : ℕ} {R : Type*} [Semiring R]
    (a : R) (d : Fin (min m' n') → R) :
    reindex (finSumFinEquiv (m := k) (n := m')) (finSumFinEquiv (m := k) (n := n'))
        (fromBlocks (a • (1 : Matrix (Fin k) (Fin k) R)) 0 0 (rectDiagonal m' n' d)) =
      rectDiagonal (k + m') (k + n') fun i : Fin (min (k + m') (k + n')) ↦
        if hi : (i : ℕ) < k then a
        else d ⟨(i : ℕ) - k, lt_min (by have := (Nat.lt_min.mp i.isLt).1; omega)
          (by have := (Nat.lt_min.mp i.isLt).2; omega)⟩ := by
  have hval {p q : ℕ} {x : Fin (p + q)} :
      (∀ x₁ : Fin p, (finSumFinEquiv (m := p) (n := q)).symm x = Sum.inl x₁ → (x : ℕ) = x₁) ∧
      (∀ x₂ : Fin q, (finSumFinEquiv (m := p) (n := q)).symm x = Sum.inr x₂ →
        (x : ℕ) = p + x₂) :=
    ⟨fun _ hx ↦ by simpa using congrArg (fun t ↦ (finSumFinEquiv (m := p) (n := q) t : ℕ)) hx,
     fun _ hx ↦ by simpa using congrArg (fun t ↦ (finSumFinEquiv (m := p) (n := q) t : ℕ)) hx⟩
  ext i j; rw [reindex_apply, submatrix_apply]
  rcases hi : (finSumFinEquiv (m := k) (n := m')).symm i with i₁ | i₂ <;>
    rcases hj : (finSumFinEquiv (m := k) (n := n')).symm j with j₁ | j₂
  · have hi' := hval.1 i₁ hi; have hj' := hval.1 j₁ hj; rw [fromBlocks_apply₁₁, Matrix.smul_apply]
    by_cases hij : i₁ = j₁
    · subst hij; rw [Matrix.one_apply_eq, smul_eq_mul, mul_one,
        rectDiagonal_apply_same (k + m') (k + n') _ i j (by omega) (lt_min i.isLt (by omega))]
      simp [hi', i₁.isLt]
    · rw [Matrix.one_apply_ne hij, smul_zero, rectDiagonal_apply_ne (k + m') (k + n') _ (by omega)]
  · have := hval.1 i₁ hi; have := hval.2 j₂ hj
    rw [fromBlocks_apply₁₂, Matrix.zero_apply, rectDiagonal_apply_ne (k + m') (k + n') _ (by omega)]
  · have := hval.2 i₂ hi; have := hval.1 j₁ hj
    rw [fromBlocks_apply₂₁, Matrix.zero_apply, rectDiagonal_apply_ne (k + m') (k + n') _ (by omega)]
  · have hi' := hval.2 i₂ hi; have := hval.2 j₂ hj; rw [fromBlocks_apply₂₂]
    by_cases hij : (i₂ : ℕ) = (j₂ : ℕ)
    · rw [rectDiagonal_apply_same m' n' _ i₂ j₂ hij (lt_min i₂.isLt (hij ▸ j₂.isLt)),
        rectDiagonal_apply_same (k + m') (k + n') _ i j (by omega) (lt_min i.isLt (by omega)),
        dite_eq_right (by omega : ¬ (i : ℕ) < k)]
      exact congrArg d (Fin.ext (by simp [hi']))
    · rw [rectDiagonal_apply_ne m' n' _ hij, rectDiagonal_apply_ne (k + m') (k + n') _ (by omega)]

/-- **Block-diagonal spectral-gap uniqueness over `𝕜 ∈ {ℝ, ℂ}`**: if
`A = P * reindex finSumFinEquiv finSumFinEquiv (fromBlocks ((lam : 𝕜) • 1) 0 0 C) * Qᴴ` with
unitary `P`, `Q` and `(toEuclideanLin C).singularValues 0 < lam`, every ordered SVD of `A` has
rank-`k` truncation equal to the top-left `lam • 1` block. -/
theorem svdTrunc_fromBlocks_eq {k m' n' : ℕ}
    {P : Matrix (Fin (k + m')) (Fin (k + m')) 𝕜} {Q : Matrix (Fin (k + n')) (Fin (k + n')) 𝕜}
    {C : Matrix (Fin m') (Fin n') 𝕜} {lam : ℝ}
    (hP : P ∈ unitary (Matrix (Fin (k + m')) (Fin (k + m')) 𝕜))
    (hQ : Q ∈ unitary (Matrix (Fin (k + n')) (Fin (k + n')) 𝕜))
    (hlam : (toEuclideanLin C).singularValues 0 < lam)
    {U : Matrix (Fin (k + m')) (Fin (k + m')) 𝕜} {V : Matrix (Fin (k + n')) (Fin (k + n')) 𝕜}
    {σ : Fin (min (k + m') (k + n')) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin (k + m')) (Fin (k + m')) 𝕜))
    (hV : V ∈ unitary (Matrix (Fin (k + n')) (Fin (k + n')) 𝕜))
    (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (hA : P * reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks ((lam : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)) 0 0 C) * Qᴴ =
      U * rectDiagonal (k + m') (k + n') (fun i ↦ (σ i : 𝕜)) * Vᴴ) :
    svdTrunc U (fun i ↦ (σ i : 𝕜)) V k =
      P * reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks ((lam : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)) 0 0
          (0 : Matrix (Fin m') (Fin n') 𝕜)) * Qᴴ := by
  obtain ⟨Uc, Vc, hUc, hVc, hC⟩ := exists_ordered_svd_rclike C
  let σc : Fin (min m' n') → ℝ := fun i ↦ (toEuclideanLin C).singularValues i
  let σ₀ : Fin (min (k + m') (k + n')) → ℝ := fun i ↦
    if hi : (i : ℕ) < k then lam
    else σc ⟨(i : ℕ) - k, lt_min (by have := (Nat.lt_min.mp i.isLt).1; omega)
      (by have := (Nat.lt_min.mp i.isLt).2; omega)⟩
  have hσc_le (j : Fin (min m' n')) : σc j < lam :=
    lt_of_le_of_lt ((toEuclideanLin C).singularValues_antitone (Nat.zero_le j)) hlam
  have hσ₀_anti : Antitone σ₀ := fun i j hij ↦ by
    dsimp only [σ₀]; by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
    · rw [dite_eq_left hi, dite_eq_left hj]
    · rw [dite_eq_left hi, dite_eq_right hj]; exact (hσc_le _).le
    · exact (hi (lt_of_le_of_lt hij hj)).elim
    · rw [dite_eq_right hi, dite_eq_right hj]
      exact (toEuclideanLin C).singularValues_antitone (Nat.sub_le_sub_right hij k)
  have hσ₀_nn (i : Fin (min (k + m') (k + n'))) : 0 ≤ σ₀ i := by
    dsimp only [σ₀]; split_ifs
    · exact (lt_of_le_of_lt ((toEuclideanLin C).singularValues_nonneg 0) hlam).le
    · exact (toEuclideanLin C).singularValues_nonneg _
  let eL := finSumFinEquiv (m := k) (n := m'); let eR := finSumFinEquiv (m := k) (n := n')
  let U₀ := P * reindex eL eL (fromBlocks 1 0 0 Uc)
  let V₀ := Q * reindex eR eR (fromBlocks 1 0 0 Vc)
  have hfbU {p q : ℕ} {X : Matrix (Fin q) (Fin q) 𝕜} (hX : X ∈ unitary (Matrix (Fin q) (Fin q) 𝕜)) :
      reindex (finSumFinEquiv (m := p) (n := q)) (finSumFinEquiv (m := p) (n := q))
        (fromBlocks (1 : Matrix (Fin p) (Fin p) 𝕜) 0 0 X) ∈
        unitary (Matrix (Fin (p + q)) (Fin (p + q)) 𝕜) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; constructor <;>
      rw [conjTranspose_reindex, reindex_mul, fromBlocks_conjTranspose, fromBlocks_multiply] <;>
      simp [unitary_h_mul' hX, unitary_mul_h' hX]
  have hblock (X : Matrix (Fin m') (Fin n') 𝕜) :
      U₀ * reindex eL eR (fromBlocks ((lam : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)) 0 0 X) * V₀ᴴ =
        P * reindex eL eR
          (fromBlocks ((lam : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)) 0 0 (Uc * X * Vcᴴ)) * Qᴴ := by
    simp only [U₀, V₀, conjTranspose_mul, conjTranspose_reindex, fromBlocks_conjTranspose,
      conjTranspose_one, conjTranspose_zero, Matrix.mul_assoc]; congr 1
    rw [← Matrix.mul_assoc (reindex eL eL _), ← Matrix.mul_assoc (reindex eL eL _ * _),
      reindex_mul, reindex_mul, fromBlocks_multiply, fromBlocks_multiply]; simp [Matrix.mul_assoc]
  have hA₀ : P * reindex eL eR (fromBlocks ((lam : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)) 0 0 C) *
      Qᴴ = U₀ * rectDiagonal (k + m') (k + n') (fun i ↦ (σ₀ i : 𝕜)) * V₀ᴴ := by
    rw [hC, ← hblock, reindex_fromBlocks_rectDiagonal]
    congr 2; exact congrArg (rectDiagonal (k + m') (k + n'))
      (funext fun i ↦ by by_cases hi : (i : ℕ) < k <;> simp [σ₀, σc, hi])
  have hgap (i j : Fin (min (k + m') (k + n'))) (hi : (i : ℕ) < k) (hj : k ≤ (j : ℕ)) :
      σ₀ j < σ₀ i := by
    simp only [σ₀, dite_eq_left hi, dite_eq_right (not_lt.mpr hj)]; exact hσc_le _
  have hzero : (0 : Matrix (Fin m') (Fin n') 𝕜) =
      rectDiagonal m' n' (fun _ : Fin (min m' n') ↦ 0) := by
    ext i j; simp [rectDiagonal_def]
  rw [(svdTrunc_eq_of_singularValue_gap (Submonoid.mul_mem _ hP (hfbU hUc))
    (Submonoid.mul_mem _ hQ (hfbU hVc)) hU hV hσ₀_anti hanti hσ₀_nn hnn
    (hA.symm.trans hA₀) rfl hgap).symm, svdTrunc_def,
    show rectDiagonal (k + m') (k + n') (fun i ↦ if (i : ℕ) < k then (σ₀ i : 𝕜) else 0) =
      reindex eL eR (fromBlocks ((lam : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)) 0 0
        (0 : Matrix (Fin m') (Fin n') 𝕜)) by
      rw [hzero, reindex_fromBlocks_rectDiagonal]
      exact congrArg (rectDiagonal (k + m') (k + n'))
        (funext fun i ↦ by by_cases hi : (i : ℕ) < k <;> simp [σ₀, hi]), hblock]
  simp [eL, eR]

end RCLikeEckartYoung

/-! ### 2. Quaternion rank, Frobenius norm, Eckart–Young, and spectral-gap uniqueness -/

section QuaternionRankAndEckartYoung

private lemma interleave_quatToComplex_svdTrunc {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) (σ : Fin (min m n) → ℝ)
    (V : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : ℕ) :
    reindex (quatInterleaveEquiv m) (quatInterleaveEquiv n)
        (svdTrunc U (fun i ↦ (σ i : ℍ[ℝ])) V k).quatToComplex =
      svdTrunc (reindex (quatInterleaveEquiv m) (quatInterleaveEquiv m) U.quatToComplex)
        (fun j ↦ (doubleVec σ j : ℂ))
        (reindex (quatInterleaveEquiv n) (quatInterleaveEquiv n) V.quatToComplex) (2 * k) := by
  have htrunc : svdTrunc U (fun i ↦ (σ i : ℍ[ℝ])) V k =
      U * rectDiagonal m n (fun i ↦ ((if (i : ℕ) < k then σ i else 0 : ℝ) : ℍ[ℝ])) * Vᴴ := by
    rw [svdTrunc_def]; congr 2
    exact congrArg (rectDiagonal m n) (funext fun i ↦ by split_ifs <;> simp)
  rw [interleave_quatToComplex_ordered_svd htrunc, svdTrunc_def]; congr 2
  exact congrArg (rectDiagonal (2 * m) (2 * n)) (funext fun j ↦ by
    simp only [doubleVec_apply]; by_cases hj : j.val < 2 * k
    · rw [ite_eq_left hj, ite_eq_left (by omega : j.val / 2 < k)]
    · rw [ite_eq_right hj, ite_eq_right (by omega : ¬ j.val / 2 < k), Complex.ofReal_zero])

/-- **Quaternion matrix rank**: least inner dimension `r` with `A = P * Q`. -/
noncomputable def quatRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) : ℕ :=
  @Nat.find (fun r ↦ ∃ (P : Matrix (Fin m) (Fin r) ℍ[ℝ]) (Q : Matrix (Fin r) (Fin n) ℍ[ℝ]),
      A = P * Q) (Classical.decPred _) ⟨n, A, 1, (Matrix.mul_one A).symm⟩

/-- Any quaternionic factorization `A = P * Q` of inner dimension `r` yields `A.quatRank ≤ r`. -/
theorem quatRank_le_of_eq_mul {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    (P : Matrix (Fin m) (Fin r) ℍ[ℝ]) (Q : Matrix (Fin r) (Fin n) ℍ[ℝ]) (hA : A = P * Q) :
    A.quatRank ≤ r :=
  @Nat.find_min' (fun r ↦ ∃ (P : Matrix (Fin m) (Fin r) ℍ[ℝ]) (Q : Matrix (Fin r) (Fin n) ℍ[ℝ]),
      A = P * Q) (Classical.decPred _) ⟨n, A, 1, (Matrix.mul_one A).symm⟩ r ⟨P, Q, hA⟩

/-- Every matrix `A` admits a quaternionic factorization `A = P * Q` of rank `A.quatRank`. -/
theorem exists_mul_eq_of_quatRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    ∃ (P : Matrix (Fin m) (Fin A.quatRank) ℍ[ℝ]) (Q : Matrix (Fin A.quatRank) (Fin n) ℍ[ℝ]),
      A = P * Q :=
  @Nat.find_spec (fun r ↦ ∃ (P : Matrix (Fin m) (Fin r) ℍ[ℝ]) (Q : Matrix (Fin r) (Fin n) ℍ[ℝ]),
      A = P * Q) (Classical.decPred _) ⟨n, A, 1, (Matrix.mul_one A).symm⟩

/-- The quaternion rank of `0` is `0`. -/
@[simp]
theorem quatRank_zero {m n : ℕ} : (0 : Matrix (Fin m) (Fin n) ℍ[ℝ]).quatRank = 0 :=
  Nat.eq_zero_of_le_zero
    (quatRank_le_of_eq_mul (0 : Matrix (Fin m) (Fin 0) ℍ[ℝ]) 0 (Matrix.zero_mul 0).symm)

/-- The quaternion rank of `svdTrunc U σ V k` is at most `k`. -/
theorem quatRank_svdTrunc_le {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (σ : Fin (min m n) → ℍ[ℝ]) (V : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : ℕ) :
    (svdTrunc U σ V k).quatRank ≤ k := by
  have hPQ : svdTrunc U σ V k =
      (U * rectDiagonal m (min k (min m n))
        (fun i : Fin (min k (min m n)) ↦ σ ⟨i, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)) *
      (rectDiagonal (min k (min m n)) n (fun _ : Fin (min k (min m n)) ↦ (1 : ℍ[ℝ])) * Vᴴ) := by
    rw [svdTrunc_def, rectDiagonal_trunc_eq_mul σ k]; simp only [Matrix.mul_assoc]
  exact (quatRank_le_of_eq_mul _ _ hPQ).trans (min_le_left _ _)

/-- **Quaternion rank equals half the complex rank**: `2 * A.quatRank = A.quatToComplex.rank`. -/
theorem two_mul_quatRank_eq_rank_quatToComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    2 * A.quatRank = A.quatToComplex.rank := by
  have hle : A.quatToComplex.rank ≤ 2 * A.quatRank := by
    obtain ⟨P, Q, hPQ⟩ := exists_mul_eq_of_quatRank A
    simpa [hPQ, quatToComplex_mul, Fintype.card_sum, two_mul] using
      (rank_mul_le_left P.quatToComplex Q.quatToComplex).trans (rank_le_card_width P.quatToComplex)
  obtain ⟨U, V, σ, hU, hV, hanti, hnn, hA⟩ := exists_ordered_svd_quaternion A
  classical
  let r₀ := (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < σ i).card
  have hpos_iff (i : Fin (min m n)) : 0 < σ i ↔ (i : ℕ) < r₀ := antitone_pos_iff_lt_card hanti i
  have hqr_le : A.quatRank ≤ r₀ := by
    rw [show A = svdTrunc U (fun i ↦ (σ i : ℍ[ℝ])) V r₀ by
      rw [hA, svdTrunc_def]; congr 2; refine congrArg (rectDiagonal m n) (funext fun i ↦ ?_)
      by_cases hi : (i : ℕ) < r₀
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi,
          show σ i = 0 from le_antisymm (not_lt.mp fun hp ↦ hi ((hpos_iff i).mp hp)) (hnn i),
          Quaternion.coe_zero]]
    exact quatRank_svdTrunc_le U _ V r₀
  have hge : 2 * r₀ ≤ A.quatToComplex.rank := by
    by_contra hlt
    have hidx : r₀ - 1 < min m n := by
      have : r₀ ≤ min m n := (Finset.card_filter_le _ _).trans (by simp); omega
    have h0 : (toEuclideanLin A.quatToComplex).singularValues (2 * (r₀ - 1) + 1) = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin]; omega
    rw [singularValues_quatToComplex_two_mul_add_one hU hV hanti hnn hA ⟨r₀ - 1, hidx⟩] at h0
    exact ((hpos_iff ⟨r₀ - 1, hidx⟩).mpr (by dsimp; omega)).ne' h0
  omega

/-- The quaternion rank of `A` equals the number of strictly positive singular values of `A`. -/
theorem quatRank_eq_card_pos_quatSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    A.quatRank = (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < quatSingularValue A i).card := by
  classical
  have h2 := two_mul_quatRank_eq_rank_quatToComplex A
  have hiff (i : Fin (min m n)) : 0 < quatSingularValue A i ↔ (i : ℕ) < A.quatRank := by
    rw [quatSingularValue_def]; constructor
    · intro h; by_contra hge
      exact h.ne' ((LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr
        (by rw [← rank_eq_finrank_range_toEuclideanLin]; omega))
    · intro h
      refine lt_of_le_of_ne ((toEuclideanLin A.quatToComplex).singularValues_nonneg _) fun heq ↦ ?_
      have hge := (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mp heq.symm
      rw [← rank_eq_finrank_range_toEuclideanLin] at hge; omega
  have hr_le : A.quatRank ≤ min m n := by
    have h1 : A.quatToComplex.rank ≤ 2 * m := by
      simpa [Fintype.card_sum, two_mul] using rank_le_card_height A.quatToComplex
    have h2' : A.quatToComplex.rank ≤ 2 * n := by
      simpa [Fintype.card_sum, two_mul] using rank_le_card_width A.quatToComplex
    omega
  rw [show (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < quatSingularValue A i) =
      Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < A.quatRank by ext i; simp [hiff]]
  exact (Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, lt_of_lt_of_le hj hr_le⟩)
    (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2, Fin.ext rfl⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)).symm

/-- A quaternion matrix has `quatRank = 0` if and only if it is `0`. -/
theorem quatRank_eq_zero_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]} :
    A.quatRank = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, quatRank_zero]⟩
  have hr : A.quatToComplex.rank = 0 := by
    rw [← two_mul_quatRank_eq_rank_quatToComplex, h, mul_zero]
  have hlin : toEuclideanLin A.quatToComplex = 0 := by
    rw [rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero] at hr
    exact LinearMap.ext fun x ↦ by
      have hx := LinearMap.mem_range_self (toEuclideanLin A.quatToComplex) x
      rwa [hr, Submodule.mem_bot] at hx
  exact quatToComplex_injective (by
    rw [quatToComplex_zero, ← toEuclideanLin.injective.eq_iff, map_zero]; exact hlin)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius norm doubling for `quatToComplex`**: `‖A.quatToComplex‖ ^ 2 = 2 * ‖A‖ ^ 2`. -/
theorem frobenius_norm_sq_quatToComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    ‖A.quatToComplex‖ ^ 2 = 2 * ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.mul_sum]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.mul_sum]
  rw [show ((∑ i : Fin m, ∑ j : Fin n, ‖A.quatToComplex (Sum.inl i) (Sum.inl j)‖ ^ 2 +
          ∑ i : Fin m, ∑ j : Fin n, ‖A.quatToComplex (Sum.inr i) (Sum.inl j)‖ ^ 2) +
        (∑ i : Fin m, ∑ j : Fin n, ‖A.quatToComplex (Sum.inl i) (Sum.inr j)‖ ^ 2 +
          ∑ i : Fin m, ∑ j : Fin n, ‖A.quatToComplex (Sum.inr i) (Sum.inr j)‖ ^ 2)) =
      ∑ i : Fin m, ∑ j : Fin n,
        (‖A.quatToComplex (Sum.inl i) (Sum.inl j)‖ ^ 2 +
          ‖A.quatToComplex (Sum.inr i) (Sum.inl j)‖ ^ 2 +
          (‖A.quatToComplex (Sum.inl i) (Sum.inr j)‖ ^ 2 +
            ‖A.quatToComplex (Sum.inr i) (Sum.inr j)‖ ^ 2)) by simp only [Finset.sum_add_distrib]]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [quatToComplex_inl_inl, quatToComplex_inl_inr, quatToComplex_inr_inl,
    quatToComplex_inr_inr, norm_neg, norm_star]
  have hq : ‖A i j‖ ^ 2 = ‖Quaternion.cFst (A i j)‖ ^ 2 + ‖Quaternion.cSnd (A i j)‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_normSq_cFst_add_normSq_cSnd,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  linarith

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_reindex {α₁ α₂ β₁ β₂ E : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] [SeminormedAddCommGroup E]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (M : Matrix α₁ α₂ E) : ‖reindex e₁ e₂ M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    Fintype.sum_equiv e₁.symm _ (fun i ↦ ∑ j : β₂, ‖M i (e₂.symm j)‖ ^ 2)
      (fun _ ↦ by simp [reindex_apply])]
  exact Finset.sum_congr rfl fun _ _ ↦
    Fintype.sum_equiv e₂.symm _ (fun j ↦ ‖M _ j‖ ^ 2) (fun _ ↦ rfl)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_quat_unitary_mul {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have h := congrArg (· ^ 2) (frobenius_norm_unitary_mul _ (quatUnitary_interleave_mem hU)
    (reindex (quatInterleaveEquiv m) (quatInterleaveEquiv n) A.quatToComplex))
  rw [reindex_mul, ← quatToComplex_mul, frobenius_norm_sq_reindex, frobenius_norm_sq_reindex,
    frobenius_norm_sq_quatToComplex, frobenius_norm_sq_quatToComplex] at h; linarith

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_quat_mul_unitary {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) {V : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) : ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  have h := congrArg (· ^ 2) (frobenius_norm_mul_unitary
    (reindex (quatInterleaveEquiv m) (quatInterleaveEquiv n) A.quatToComplex) _
    (quatUnitary_interleave_mem hV))
  rw [reindex_mul, ← quatToComplex_mul, frobenius_norm_sq_reindex, frobenius_norm_sq_reindex,
    frobenius_norm_sq_quatToComplex, frobenius_norm_sq_quatToComplex] at h; linarith

open scoped Matrix.Norms.Frobenius in
/-- **Quaternion Frobenius-norm Eckart–Young lower bound**: if `B.quatRank ≤ k`, then
`∑ i ∈ Finset.Ico k (min m n), (quatSingularValue A i) ^ 2 ≤ ‖A - B‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_le_of_quatRank_le {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℍ[ℝ]) {k : ℕ} (hB : B.quatRank ≤ k) :
    ∑ i ∈ Finset.Ico k (min m n), (quatSingularValue A i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  let eM := quatInterleaveEquiv m; let eN := quatInterleaveEquiv n
  let Ac := reindex eM eN A.quatToComplex; let Bc := reindex eM eN B.quatToComplex
  have hBc_rank : Bc.rank ≤ 2 * k := by
    rw [show Bc.rank = B.quatToComplex.rank from rank_reindex eM eN B.quatToComplex,
      ← two_mul_quatRank_eq_rank_quatToComplex]; exact Nat.mul_le_mul_left 2 hB
  have hEY := frobenius_norm_sq_sub_le_of_rank_le Ac Bc hBc_rank
  have hnorm : ‖Ac - Bc‖ ^ 2 = 2 * ‖A - B‖ ^ 2 := by
    rw [show Ac - Bc = reindex eM eN (A - B).quatToComplex by
      rw [quatToComplex_sub]; ext i j; simp [Ac, Bc, reindex_apply],
      frobenius_norm_sq_reindex, frobenius_norm_sq_quatToComplex]
  have hsum : ∑ j ∈ Finset.Ico (2 * k) (min (2 * m) (2 * n)),
      ((toEuclideanLin Ac).singularValues j) ^ 2 =
      2 * ∑ i ∈ Finset.Ico k (min m n), (quatSingularValue A i) ^ 2 := by
    let f₀ : ℕ ↪ ℕ := ⟨(2 * ·), fun _ _ h ↦ by dsimp at h; omega⟩
    let f₁ : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i + 1, fun _ _ h ↦ by dsimp at h; omega⟩
    have hdisj : Disjoint ((Finset.Ico k (min m n)).map f₀) ((Finset.Ico k (min m n)).map f₁) :=
      Finset.disjoint_left.mpr fun _ h₀ h₁ ↦ by
        rcases Finset.mem_map.mp h₀ with ⟨a, _, rfl⟩; rcases Finset.mem_map.mp h₁ with ⟨b, _, h⟩
        change 2 * b + 1 = 2 * a at h; omega
    have hunion : (Finset.Ico k (min m n)).map f₀ ∪ (Finset.Ico k (min m n)).map f₁ =
        Finset.Ico (2 * k) (min (2 * m) (2 * n)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_Ico]; constructor
      · rintro (⟨a, ⟨h1, h2⟩, rfl⟩ | ⟨a, ⟨h1, h2⟩, rfl⟩)
        · change 2 * k ≤ 2 * a ∧ 2 * a < min (2 * m) (2 * n); omega
        · change 2 * k ≤ 2 * a + 1 ∧ 2 * a + 1 < min (2 * m) (2 * n); omega
      · rintro ⟨h1, h2⟩; by_cases he : x % 2 = 0
        · exact Or.inl ⟨x / 2, ⟨by omega, by omega⟩, by change 2 * (x / 2) = x; omega⟩
        · exact Or.inr ⟨x / 2, ⟨by omega, by omega⟩, by change 2 * (x / 2) + 1 = x; omega⟩
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ((toEuclideanLin Ac).singularValues (2 * i)) ^ 2 +
        ((toEuclideanLin Ac).singularValues (2 * i + 1)) ^ 2 = 2 * (quatSingularValue A i) ^ 2
      rw [singularValues_reindex, singularValues_quatToComplex_odd_eq_even, quatSingularValue_def]
      ring
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Quaternion Frobenius-norm Eckart–Young attainment**: the squared Frobenius distance from `A`
to `svdTrunc U (fun i ↦ (σ i : ℍ[ℝ])) V k` equals `∑_{k ≤ i} σ i ^ 2`. -/
theorem frobenius_norm_sq_sub_quatSvdTrunc_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ]} {σ : Fin (min m n) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) (k : ℕ) :
    ‖A - svdTrunc U (fun i ↦ (σ i : ℍ[ℝ])) V k‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ k ≤ (i : ℕ)), (σ i) ^ 2 := by
  rw [show A - svdTrunc U (fun i ↦ (σ i : ℍ[ℝ])) V k =
      U * rectDiagonal m n (fun i ↦ if k ≤ (i : ℕ) then (σ i : ℍ[ℝ]) else 0) * Vᴴ by
      rw [hA, svdTrunc_def, ← Matrix.sub_mul, ← Matrix.mul_sub, rectDiagonal_sub]; congr 2
      exact congrArg (rectDiagonal m n) (funext fun i ↦ by
        simp only [Pi.sub_apply]; by_cases hi : (i : ℕ) < k <;>
          simp [hi, show ¬ k ≤ (i : ℕ) ↔ (i : ℕ) < k from not_le]),
    frobenius_norm_sq_quat_mul_unitary _
      (by simpa [star_eq_conjTranspose] using Unitary.star_mem hV),
    frobenius_norm_sq_quat_unitary_mul hU, frobenius_norm_sq_rectDiagonal, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : k ≤ (i : ℕ) <;> simp [hi, Quaternion.norm_coe, sq_abs]

/-- **Spectral-gap uniqueness of the rank-`k` quaternion SVD truncation**. -/
theorem quatSvdTrunc_eq_of_singularValue_gap {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]}
    {U₁ U₂ : Matrix (Fin m) (Fin m) ℍ[ℝ]} {V₁ V₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {σ₁ σ₂ : Fin (min m n) → ℝ}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hV₁ : V₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hV₂ : V₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hanti₁ : Antitone σ₁) (hanti₂ : Antitone σ₂) (hnn₁ : ∀ i, 0 ≤ σ₁ i) (hnn₂ : ∀ i, 0 ≤ σ₂ i)
    (hA₁ : A = U₁ * rectDiagonal m n (fun i ↦ (σ₁ i : ℍ[ℝ])) * V₁ᴴ)
    (hA₂ : A = U₂ * rectDiagonal m n (fun i ↦ (σ₂ i : ℍ[ℝ])) * V₂ᴴ) {k : ℕ}
    (hgap : ∀ (i j : Fin (min m n)), (i : ℕ) < k → k ≤ (j : ℕ) → σ₁ j < σ₁ i) :
    svdTrunc U₁ (fun i ↦ (σ₁ i : ℍ[ℝ])) V₁ k = svdTrunc U₂ (fun i ↦ (σ₂ i : ℍ[ℝ])) V₂ k := by
  have hgap2 (i j : Fin (min (2 * m) (2 * n))) (hi : (i : ℕ) < 2 * k) (hj : 2 * k ≤ (j : ℕ)) :
      doubleVec σ₁ j < doubleVec σ₁ i :=
    hgap ⟨i.val / 2, lt_min (by have := (Nat.lt_min.mp i.isLt).1; omega)
        (by have := (Nat.lt_min.mp i.isLt).2; omega)⟩
      ⟨j.val / 2, lt_min (by have := (Nat.lt_min.mp j.isLt).1; omega)
        (by have := (Nat.lt_min.mp j.isLt).2; omega)⟩ (by dsimp; omega) (by dsimp; omega)
  have heq := svdTrunc_eq_of_singularValue_gap
    (quatUnitary_interleave_mem hU₁) (quatUnitary_interleave_mem hV₁)
    (quatUnitary_interleave_mem hU₂) (quatUnitary_interleave_mem hV₂)
    (fun _ _ h ↦ hanti₁ (Nat.div_le_div_right h)) (fun _ _ h ↦ hanti₂ (Nat.div_le_div_right h))
    (fun _ ↦ hnn₁ _) (fun _ ↦ hnn₂ _)
    (interleave_quatToComplex_ordered_svd hA₁) (interleave_quatToComplex_ordered_svd hA₂) hgap2
  exact quatToComplex_injective ((reindex (quatInterleaveEquiv m) (quatInterleaveEquiv n)).injective
    (by rw [interleave_quatToComplex_svdTrunc, interleave_quatToComplex_svdTrunc]; exact heq))

/-! ### 3. Concrete `Fin 2` positive and negative witnesses -/

/-- Positive witness: a nonzero `2 × 2` non-real quaternion matrix of `quatRank = 1`. -/
theorem exists_fin_two_quatRank_eq_one :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ], A.quatRank = 1 ∧ A ≠ 0 := by
  let q : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let P : Matrix (Fin 2) (Fin 1) ℍ[ℝ] := !![1; q]; let Q : Matrix (Fin 1) (Fin 2) ℍ[ℝ] := !![1, q]
  have hne : P * Q ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0; simp [P, Q, Matrix.mul_apply] at h00
  have hle : (P * Q).quatRank ≤ 1 := quatRank_le_of_eq_mul P Q rfl
  have hpos : (P * Q).quatRank ≠ 0 := fun h0 ↦ hne (quatRank_eq_zero_iff.mp h0)
  exact ⟨P * Q, by omega, hne⟩

/-- Positive witness: the `2 × 2` quaternionic identity matrix has `quatRank = 2`. -/
theorem exists_fin_two_quatRank_eq_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ], A.quatRank = 2 := by
  refine ⟨1, ?_⟩
  have h2 := two_mul_quatRank_eq_rank_quatToComplex (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
  rw [quatToComplex_one, Matrix.rank_one] at h2; simp [Fintype.card_sum] at h2; omega

open scoped ComplexOrder in
/-- Negative witness: a Hermitian `2 × 2` quaternion matrix whose complex adjoint is not PSD. -/
theorem exists_fin_two_isHermitian_not_posSemidef_quatToComplex :
    ∃ H : Matrix (Fin 2) (Fin 2) ℍ[ℝ], H.IsHermitian ∧ ¬ H.quatToComplex.PosSemidef := by
  let H : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℍ[ℝ]) else -1
  refine ⟨H, ?_, fun hpsd ↦ ?_⟩
  · rw [IsHermitian, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ by fin_cases i <;> simp)
  · have h1 := hpsd.diag_nonneg (i := Sum.inl 1)
    have hval : H.quatToComplex (Sum.inl 1) (Sum.inl 1) = (-1 : ℂ) := by
      simp [H, quatToComplex_inl_inl, Quaternion.cFst_neg, Quaternion.cFst_one]
    rw [hval, Complex.nonneg_iff] at h1; norm_num at h1

end QuaternionRankAndEckartYoung

end Matrix
