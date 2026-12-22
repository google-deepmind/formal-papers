module

public import PaperLib.Analysis.Matrix.HadamardProduct

import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Matrix Factorization ($\gamma_2$) Norm

For finite matrices $A \in M_{m \times n}(\mathbb{K})$ (`[RCLike 𝕜]`), this module develops the
factorization ($\gamma_2$ / Schur-multiplier) norm
$$
  \gamma_2(A) = \inf \{ r_{\max}(X)\, c_{\max}(Y) \mid t \in \mathbb{N},\,
    X \in M_{m \times t}(\mathbb{K}),\, Y \in M_{t \times n}(\mathbb{K}),\, X Y = A \},
$$
its Hilbert-space inner-product representation theory, compactness attainment in inner dimension
$|m| + |n|$, balanced and asymmetric optimal inner-product factorizations, full norm and involution
API, Hadamard submultiplicativity, submatrix contraction, real-to-complex invariance, comparison
bounds against $r_{\max}$, $c_{\max}$, and the Euclidean spectral operator norm $\|A\|_{2 \to 2}$,
exact evaluations on the all-ones, identity, and rank-one outer-product matrices, the semidefinite
programming characterization via positive-semidefinite block matrices, and strict separation
witnesses on nontrivial carriers.

## Main declarations

- `Matrix.gammaTwoNorm`, `Matrix.gammaTwoNorm_def`, `Matrix.gammaTwoNorm_nonneg`,
  `Matrix.gammaTwoNorm_le_mul_of_eq`, `Matrix.gammaTwoNorm_le_of_inner_eq`.
- `Matrix.exists_gammaTwo_factorization`, `Matrix.exists_gammaTwo_inner_factorization`,
  `Matrix.exists_gammaTwo_inner_factorization_one`.
- `Matrix.gammaTwoNorm_zero`, `Matrix.gammaTwoNorm_eq_zero_iff`, `Matrix.gammaTwoNorm_neg`,
  `Matrix.gammaTwoNorm_smul`, `Matrix.gammaTwoNorm_add_le`, `Matrix.gammaTwoNorm_hadamard_le`,
  `Matrix.gammaTwoNorm_transpose`, `Matrix.gammaTwoNorm_conjTranspose`,
  `Matrix.gammaTwoNorm_submatrix_le`, `Matrix.norm_entry_le_gammaTwoNorm`,
  `Matrix.gammaTwoNorm_map_ofReal`.
- `Matrix.gammaTwoNorm_le_maxRowEuclideanNorm`, `Matrix.gammaTwoNorm_le_maxColEuclideanNorm`,
  `Matrix.gammaTwoNorm_le_l2_opNorm`, `Matrix.gammaTwoNorm_of_const_one`,
  `Matrix.gammaTwoNorm_one`, `Matrix.gammaTwoNorm_vecMulVec`.
- `Matrix.gammaTwoNorm_le_iff_exists_posSemidef_fromBlocks`.
- `Matrix.gammaTwoNorm_of_one_lt_l2_opNorm`, `Matrix.hadamardTwoMatrix`,
  `Matrix.gammaTwoNorm_hadamardTwoMatrix`, `Matrix.not_gammaTwoNorm_le_one_nontrivial`.

## References

* Marcel K. Goh, Hamed Hatami, *Block complexity and idempotent Schur multipliers*,
  arXiv:2506.21752 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Matrix

noncomputable section

/-! ### 1. Definition, Basic Bounds, and Hilbert-Space Representations -/

section Definition

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The **factorization ($\gamma_2$) norm** of a matrix `A : Matrix m n 𝕜`, defined as the
infimum of `X.maxRowEuclideanNorm * Y.maxColEuclideanNorm` over all finite factorizations
`X * Y = A` with inner dimension `t : ℕ`. -/
def gammaTwoNorm (A : Matrix m n 𝕜) : ℝ :=
  sInf { r : ℝ | ∃ (t : ℕ) (X : Matrix m (Fin t) 𝕜) (Y : Matrix (Fin t) n 𝕜),
    X * Y = A ∧ r = X.maxRowEuclideanNorm * Y.maxColEuclideanNorm }

/-- Definitional expansion of `Matrix.gammaTwoNorm`. -/
theorem gammaTwoNorm_def (A : Matrix m n 𝕜) :
    A.gammaTwoNorm =
      sInf { r : ℝ | ∃ (t : ℕ) (X : Matrix m (Fin t) 𝕜) (Y : Matrix (Fin t) n 𝕜),
        X * Y = A ∧ r = X.maxRowEuclideanNorm * Y.maxColEuclideanNorm } := rfl

private lemma gammaTwoSet_bddBelow (A : Matrix m n 𝕜) :
    BddBelow { r : ℝ | ∃ (t : ℕ) (X : Matrix m (Fin t) 𝕜) (Y : Matrix (Fin t) n 𝕜),
      X * Y = A ∧ r = X.maxRowEuclideanNorm * Y.maxColEuclideanNorm } :=
  ⟨0, by
    rintro _ ⟨_, X, Y, -, rfl⟩
    exact mul_nonneg X.maxRowEuclideanNorm_nonneg Y.maxColEuclideanNorm_nonneg⟩

private lemma gammaTwoSet_nonempty (A : Matrix m n 𝕜) :
    { r : ℝ | ∃ (t : ℕ) (X : Matrix m (Fin t) 𝕜) (Y : Matrix (Fin t) n 𝕜),
      X * Y = A ∧ r = X.maxRowEuclideanNorm * Y.maxColEuclideanNorm }.Nonempty := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let X : Matrix m (Fin (Fintype.card n)) 𝕜 := A.submatrix id e.symm
  let Y : Matrix (Fin (Fintype.card n)) n 𝕜 := Matrix.of fun k j ↦ if k = e j then 1 else 0
  refine ⟨_, Fintype.card n, X, Y, ?_, rfl⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [X, Y]
  · intro k _ hne; simp [Y, hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Nonnegativity of `Matrix.gammaTwoNorm`. -/
theorem gammaTwoNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.gammaTwoNorm :=
  le_csInf (gammaTwoSet_nonempty A) fun _ ⟨_, X, Y, _, hr⟩ ↦
    hr ▸ mul_nonneg X.maxRowEuclideanNorm_nonneg Y.maxColEuclideanNorm_nonneg

/-- Any finite matrix factorization `X * Y = A` bounds `A.gammaTwoNorm` above by
`X.maxRowEuclideanNorm * Y.maxColEuclideanNorm`. -/
theorem gammaTwoNorm_le_mul_of_eq {A : Matrix m n 𝕜} {t : ℕ}
    {X : Matrix m (Fin t) 𝕜} {Y : Matrix (Fin t) n 𝕜} (hXY : X * Y = A) :
    A.gammaTwoNorm ≤ X.maxRowEuclideanNorm * Y.maxColEuclideanNorm :=
  csInf_le (gammaTwoSet_bddBelow A) ⟨t, X, Y, hXY, rfl⟩

/-- **Hilbert-space inner-product upper bound**: for any inner product space `E` over `𝕜` and
families `u : m → E`, `v : n → E` representing `A i j = ⟪u i, v j⟫_𝕜` with `‖u i‖ ≤ r` and
`‖v j‖ ≤ c` (`0 ≤ r`, `0 ≤ c`), we have `A.gammaTwoNorm ≤ r * c`. -/
theorem gammaTwoNorm_le_of_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {A : Matrix m n 𝕜} {u : m → E} {v : n → E} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hA : ∀ i j, A i j = ⟪u i, v j⟫_𝕜) (hu : ∀ i, ‖u i‖ ≤ r) (hv : ∀ j, ‖v j‖ ≤ c) :
    A.gammaTwoNorm ≤ r * c := by
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range u ∪ Set.range v)
  have hfin : FiniteDimensional 𝕜 S :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_range u).union (Set.finite_range v))
  let b := stdOrthonormalBasis 𝕜 S
  let d : ℕ := Module.finrank 𝕜 S
  let u' : m → S := fun i ↦ ⟨u i, Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)⟩
  let v' : n → S := fun j ↦ ⟨v j, Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)⟩
  let X : Matrix m (Fin d) 𝕜 := Matrix.of fun i k ↦ star ((b.repr (u' i)).ofLp k)
  let Y : Matrix (Fin d) n 𝕜 := Matrix.of fun k j ↦ (b.repr (v' j)).ofLp k
  have hXY : X * Y = A := by
    ext i j
    rw [Matrix.mul_apply, hA i j]
    have hinner : ⟪b.repr (u' i), b.repr (v' j)⟫_𝕜 = ⟪u i, v j⟫_𝕜 := by
      simp [u', v']
    rw [← hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [X, Y, RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hX : X.maxRowEuclideanNorm ≤ r := by
    rw [maxRowEuclideanNorm_le_iff _ hr]
    intro i
    have hnorm : Real.sqrt (∑ k : Fin d, ‖X i k‖ ^ 2) = ‖u i‖ := by
      calc Real.sqrt (∑ k : Fin d, ‖X i k‖ ^ 2)
          = Real.sqrt (∑ k : Fin d, ‖(b.repr (u' i)).ofLp k‖ ^ 2) := by
            simp [X]
        _ = ‖b.repr (u' i)‖ := (EuclideanSpace.norm_eq (b.repr (u' i))).symm
        _ = ‖u' i‖ := b.repr.norm_map (u' i)
        _ = ‖u i‖ := rfl
    exact hnorm ▸ hu i
  have hY : Y.maxColEuclideanNorm ≤ c := by
    rw [maxColEuclideanNorm_le_iff _ hc]
    intro j
    have hnorm : Real.sqrt (∑ k : Fin d, ‖Y k j‖ ^ 2) = ‖v j‖ := by
      calc Real.sqrt (∑ k : Fin d, ‖Y k j‖ ^ 2)
          = Real.sqrt (∑ k : Fin d, ‖(b.repr (v' j)).ofLp k‖ ^ 2) := by
            simp [Y]
        _ = ‖b.repr (v' j)‖ := (EuclideanSpace.norm_eq (b.repr (v' j))).symm
        _ = ‖v' j‖ := b.repr.norm_map (v' j)
        _ = ‖v j‖ := rfl
    exact hnorm ▸ hv j
  exact (gammaTwoNorm_le_mul_of_eq hXY).trans
    (mul_le_mul hX hY Y.maxColEuclideanNorm_nonneg hr)

end Definition

/-! ### 2. Gram Compression, Compactness Attainment, and Optimal Inner-Product Factorizations -/

section Attainment

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma exists_balanced_compression_of_posSemidef_fromBlocks
    {A : Matrix m n 𝕜} {D₁ : Matrix m m 𝕜} {D₂ : Matrix n n 𝕜} {c : ℝ}
    (hpsd : (Matrix.fromBlocks D₁ A Aᴴ D₂).PosSemidef)
    (hD₁ : ∀ i, RCLike.re (D₁ i i) ≤ c) (hD₂ : ∀ j, RCLike.re (D₂ j j) ≤ c) :
    ∃ (X : Matrix m (Fin (Fintype.card m + Fintype.card n)) 𝕜)
      (Y : Matrix (Fin (Fintype.card m + Fintype.card n)) n 𝕜),
      X * Y = A ∧ X.maxRowEuclideanNorm ≤ √c ∧ Y.maxColEuclideanNorm ≤ √c := by
  let t₀ := Fintype.card m + Fintype.card n
  let M : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := Matrix.fromBlocks D₁ A Aᴴ D₂
  have hrank : M.rank ≤ Fintype.card (Fin t₀) := by
    simpa [t₀, Fintype.card_sum] using M.rank_le_card_width
  obtain ⟨B, hB⟩ := hpsd.exists_eq_conjTranspose_mul_self_of_rank_le hrank
  let X : Matrix m (Fin t₀) 𝕜 := Matrix.of fun i k ↦ star (B k (Sum.inl i))
  let Y : Matrix (Fin t₀) n 𝕜 := Matrix.of fun k j ↦ B k (Sum.inr j)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun hB (Sum.inl i)) (Sum.inr j)
    simpa [M, X, Y, Matrix.mul_apply] using hij.symm
  · rw [maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg c)]
    intro i
    refine Real.sqrt_le_sqrt ?_
    have hii := congrArg RCLike.re (congrFun (congrFun hB (Sum.inl i)) (Sum.inl i))
    have hsum : ∑ k : Fin t₀, ‖X i k‖ ^ 2 = RCLike.re (D₁ i i) := by
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_sum] at hii
      rw [hii]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖star (B k (Sum.inl i))‖ ^ 2 = RCLike.re (star (B k (Sum.inl i)) * B k (Sum.inl i))
      rw [norm_star, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact hsum.symm ▸ hD₁ i
  · rw [maxColEuclideanNorm_le_iff _ (Real.sqrt_nonneg c)]
    intro j
    refine Real.sqrt_le_sqrt ?_
    have hjj := congrArg RCLike.re (congrFun (congrFun hB (Sum.inr j)) (Sum.inr j))
    have hsum : ∑ k : Fin t₀, ‖Y k j‖ ^ 2 = RCLike.re (D₂ j j) := by
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_sum] at hjj
      rw [hjj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖B k (Sum.inr j)‖ ^ 2 = RCLike.re (star (B k (Sum.inr j)) * B k (Sum.inr j))
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact hsum.symm ▸ hD₂ j

private lemma exists_posSemidef_fromBlocks_of_mul_eq
    {A : Matrix m n 𝕜} {t : ℕ} {X : Matrix m (Fin t) 𝕜} {Y : Matrix (Fin t) n 𝕜}
    (hXY : X * Y = A) {c : ℝ} (hc : 0 ≤ c)
    (hX : X.maxRowEuclideanNorm ≤ √c) (hY : Y.maxColEuclideanNorm ≤ √c) :
    ∃ (D₁ : Matrix m m 𝕜) (D₂ : Matrix n n 𝕜),
      (Matrix.fromBlocks D₁ A Aᴴ D₂).PosSemidef ∧
        (∀ i, RCLike.re (D₁ i i) ≤ c) ∧ (∀ j, RCLike.re (D₂ j j) ≤ c) := by
  let B : Matrix (Fin t) (m ⊕ n) 𝕜 := Matrix.of fun k p ↦ match p with
    | Sum.inl i => star (X i k)
    | Sum.inr j => Y k j
  refine ⟨X * Xᴴ, Yᴴ * Y, ?_, ?_, ?_⟩
  · have hBB : Bᴴ * B = Matrix.fromBlocks (X * Xᴴ) A Aᴴ (Yᴴ * Y) := by
      ext (i | j) (i' | j')
      · simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · simpa [B, Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrFun (congrFun hXY i) j'
      · have hij := congrFun (congrFun hXY i') j
        simpa [B, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
          congrArg star hij
      · simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact hBB ▸ Matrix.posSemidef_conjTranspose_mul_self B
  · intro i
    have hii : RCLike.re ((X * Xᴴ) i i) = ∑ k : Fin t, ‖X i k‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hii]
    calc ∑ k : Fin t, ‖X i k‖ ^ 2
        ≤ X.maxRowEuclideanNorm ^ 2 := X.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i
      _ ≤ (√c) ^ 2 := pow_le_pow_left₀ X.maxRowEuclideanNorm_nonneg hX 2
      _ = c := Real.sq_sqrt hc
  · intro j
    have hjj : RCLike.re ((Yᴴ * Y) j j) = ∑ k : Fin t, ‖Y k j‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hjj]
    calc ∑ k : Fin t, ‖Y k j‖ ^ 2
        ≤ Y.maxColEuclideanNorm ^ 2 := Y.sum_norm_sq_col_le_maxColEuclideanNorm_sq j
      _ ≤ (√c) ^ 2 := pow_le_pow_left₀ Y.maxColEuclideanNorm_nonneg hY 2
      _ = c := Real.sq_sqrt hc

private lemma exists_balanced_compression_of_mul_eq
    {A : Matrix m n 𝕜} {t : ℕ} {X : Matrix m (Fin t) 𝕜} {Y : Matrix (Fin t) n 𝕜}
    (hXY : X * Y = A) :
    ∃ (X' : Matrix m (Fin (Fintype.card m + Fintype.card n)) 𝕜)
      (Y' : Matrix (Fin (Fintype.card m + Fintype.card n)) n 𝕜),
      X' * Y' = A ∧
        X'.maxRowEuclideanNorm ≤ √(X.maxRowEuclideanNorm * Y.maxColEuclideanNorm) ∧
        Y'.maxColEuclideanNorm ≤ √(X.maxRowEuclideanNorm * Y.maxColEuclideanNorm) := by
  let r := X.maxRowEuclideanNorm
  let s := Y.maxColEuclideanNorm
  have hr : 0 ≤ r := X.maxRowEuclideanNorm_nonneg
  have hs : 0 ≤ s := Y.maxColEuclideanNorm_nonneg
  by_cases h0 : r = 0 ∨ s = 0
  · have hA0 : A = 0 := by
      ext i j
      rw [← hXY, Matrix.mul_apply]
      rcases h0 with hr0 | hs0
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hxi : ∑ l : Fin t, ‖X i l‖ ^ 2 ≤ 0 := by
          have := X.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i
          rwa [show X.maxRowEuclideanNorm = 0 from hr0, zero_pow two_ne_zero] at this
        have hxk : ‖X i k‖ ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖X i l‖) (Finset.mem_univ k)).trans hxi)
          (sq_nonneg _)
        rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hxk), zero_mul]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hyj : ∑ l : Fin t, ‖Y l j‖ ^ 2 ≤ 0 := by
          have := Y.sum_norm_sq_col_le_maxColEuclideanNorm_sq j
          rwa [show Y.maxColEuclideanNorm = 0 from hs0, zero_pow two_ne_zero] at this
        have hyk : ‖Y k j‖ ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖Y l j‖) (Finset.mem_univ k)).trans hyj)
          (sq_nonneg _)
        rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hyk), mul_zero]
    refine ⟨0, 0, by simp [hA0], ?_, ?_⟩
    · simp [Real.sqrt_nonneg]
    · simp [Real.sqrt_nonneg]
  · push Not at h0
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0.1)
    have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm h0.2)
    let α : ℝ := √(s / r)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hs_pos hr_pos)
    let Xb : Matrix m (Fin t) 𝕜 := (α : 𝕜) • X
    let Yb : Matrix (Fin t) n 𝕜 := ((α⁻¹ : ℝ) : 𝕜) • Y
    have hXbYb : Xb * Yb = A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hα_pos.ne', RCLike.ofReal_one, one_smul, hXY]
    have hXb : Xb.maxRowEuclideanNorm ≤ √(r * s) := by
      rw [maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
      intro i
      have hrow : Real.sqrt (∑ k : Fin t, ‖Xb i k‖ ^ 2) =
          α * Real.sqrt (∑ k : Fin t, ‖X i k‖ ^ 2) := by
        simp only [Xb, Matrix.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_pos hα_pos, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg α),
          Real.sqrt_sq hα_pos.le]
      have hαr : α * r = √(r * s) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [mul_pow, Real.sq_sqrt (div_nonneg hs hr), Real.sq_sqrt (mul_nonneg hr hs)]
        field_simp [hr_pos.ne']
      rw [hrow, ← hαr]
      exact mul_le_mul_of_nonneg_left (X.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i) hα_pos.le
    have hYb : Yb.maxColEuclideanNorm ≤ √(r * s) := by
      rw [maxColEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
      intro j
      have hcol : Real.sqrt (∑ k : Fin t, ‖Yb k j‖ ^ 2) =
          α⁻¹ * Real.sqrt (∑ k : Fin t, ‖Y k j‖ ^ 2) := by
        simp only [Yb, Matrix.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hα_pos), mul_pow, ← Finset.mul_sum,
          Real.sqrt_mul (sq_nonneg α⁻¹), Real.sqrt_sq (inv_pos.mpr hα_pos).le]
      have hαs : α⁻¹ * s = √(r * s) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hs hr), Real.sq_sqrt (mul_nonneg hr hs)]
        field_simp [hs_pos.ne']
      rw [hcol, ← hαs]
      exact mul_le_mul_of_nonneg_left (Y.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j)
        (inv_pos.mpr hα_pos).le
    obtain ⟨D₁, D₂, hpsd, hD₁, hD₂⟩ :=
      exists_posSemidef_fromBlocks_of_mul_eq hXbYb (mul_nonneg hr hs) hXb hYb
    exact exists_balanced_compression_of_posSemidef_fromBlocks hpsd hD₁ hD₂

private lemma continuous_finset_sum_fun {X α ι : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] (s : Finset ι) (f : ι → X → α)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sup_fun {X α ι : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [SemilatticeSup α] [OrderBot α] [ContinuousSup α] (s : Finset ι) (f : ι → X → α)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ s.sup fun i ↦ f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have heq : (fun x ↦ (insert a t).sup fun i ↦ f i x) =
        fun x ↦ f a x ⊔ t.sup fun i ↦ f i x := by
      funext x; exact Finset.sup_insert
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_maxRowEuclideanNorm {p q : Type*} [Fintype p] [Fintype q] :
    Continuous (maxRowEuclideanNorm : Matrix p q 𝕜 → ℝ) := by
  have heq : (maxRowEuclideanNorm : Matrix p q 𝕜 → ℝ) =
      fun X ↦ ↑(Finset.univ.sup fun i : p ↦ ‖WithLp.toLp 2 (X i)‖₊) := by
    funext X; exact maxRowEuclideanNorm_def X
  rw [heq]
  refine Continuous.comp NNReal.continuous_coe ?_
  refine continuous_finset_sup_fun Finset.univ _ fun i _ ↦ ?_
  exact ((PiLp.continuous_toLp 2 (fun _ : q ↦ 𝕜)).comp (continuous_apply i)).nnNorm

private lemma continuous_maxColEuclideanNorm {p q : Type*} [Fintype p] [Fintype q] :
    Continuous (maxColEuclideanNorm : Matrix p q 𝕜 → ℝ) := by
  have heq : (maxColEuclideanNorm : Matrix p q 𝕜 → ℝ) = fun Y ↦ Yᵀ.maxRowEuclideanNorm := by
    funext Y; exact (maxRowEuclideanNorm_transpose Y).symm
  rw [heq]
  exact continuous_maxRowEuclideanNorm.comp
    (continuous_pi fun j ↦ continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i))

/-- **Compactness attainment**: every matrix `A : Matrix m n 𝕜` attains its $\gamma_2$ norm via a
balanced factorization `X * Y = A` with inner dimension `Fintype.card m + Fintype.card n` and
`X.maxRowEuclideanNorm ≤ √(A.gammaTwoNorm)` and `Y.maxColEuclideanNorm ≤ √(A.gammaTwoNorm)`. -/
theorem exists_gammaTwo_factorization (A : Matrix m n 𝕜) :
    ∃ (X : Matrix m (Fin (Fintype.card m + Fintype.card n)) 𝕜)
      (Y : Matrix (Fin (Fintype.card m + Fintype.card n)) n 𝕜),
      X * Y = A ∧ X.maxRowEuclideanNorm ≤ √(A.gammaTwoNorm) ∧
        Y.maxColEuclideanNorm ≤ √(A.gammaTwoNorm) := by
  let t₀ := Fintype.card m + Fintype.card n
  let R : ℝ := √(A.gammaTwoNorm + 1)
  let BX : Set (Matrix m (Fin t₀) 𝕜) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R
  let BY : Set (Matrix (Fin t₀) n 𝕜) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R
  have hB_compact : IsCompact (BX ×ˢ BY) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R)
  let K : Set (Matrix m (Fin t₀) 𝕜 × Matrix (Fin t₀) n 𝕜) :=
    { p | p.1 * p.2 = A ∧ p.1.maxRowEuclideanNorm ≤ R ∧ p.2.maxColEuclideanNorm ≤ R }
  have hK_sub : K ⊆ BX ×ˢ BY := by
    rintro ⟨X, Y⟩ ⟨-, hX, hY⟩
    refine ⟨fun i _ k _ ↦ ?_, fun k _ j _ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖X i k‖
          = √(‖X i k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(∑ k' : Fin t₀, ‖X i k'‖ ^ 2) := Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun k' ↦ ‖X i k'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ k))
        _ ≤ X.maxRowEuclideanNorm := X.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
        _ ≤ R := hX
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖Y k j‖
          = √(‖Y k j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(∑ k' : Fin t₀, ‖Y k' j‖ ^ 2) := Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun k' ↦ ‖Y k' j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ k))
        _ ≤ Y.maxColEuclideanNorm := Y.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j
        _ ≤ R := hY
  have hmul_cont : Continuous (fun p : Matrix m (Fin t₀) 𝕜 × Matrix (Fin t₀) n 𝕜 ↦ p.1 * p.2) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simpa only [Matrix.mul_apply] using continuous_finset_sum_fun Finset.univ
        (fun k (p : Matrix m (Fin t₀) 𝕜 × Matrix (Fin t₀) n 𝕜) ↦ p.1 i k * p.2 k j) fun k _ ↦
        ((continuous_apply k).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply j).comp ((continuous_apply k).comp continuous_snd))
  have hK_eq : K = { p : Matrix m (Fin t₀) 𝕜 × Matrix (Fin t₀) n 𝕜 | p.1 * p.2 = A } ∩
      { p | p.1.maxRowEuclideanNorm ≤ R } ∩ { p | p.2.maxColEuclideanNorm ≤ R } := by
    ext p; simp [K, and_assoc]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact ((isClosed_eq hmul_cont continuous_const).inter
      (isClosed_le (continuous_maxRowEuclideanNorm.comp continuous_fst) continuous_const)).inter
      (isClosed_le (continuous_maxColEuclideanNorm.comp continuous_snd) continuous_const)
  have hK_compact : IsCompact K := hB_compact.of_isClosed_subset hK_closed hK_sub
  have hex_eps : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ p ∈ K, max p.1.maxRowEuclideanNorm p.2.maxColEuclideanNorm ≤ √(A.gammaTwoNorm + ε) := by
    intro ε hε hε1
    obtain ⟨r, ⟨t, X₀, Y₀, hXY₀, rfl⟩, hr_lt⟩ :=
      exists_lt_of_csInf_lt (gammaTwoSet_nonempty A) (lt_add_of_pos_right A.gammaTwoNorm hε)
    obtain ⟨X, Y, hXY, hX, hY⟩ := exists_balanced_compression_of_mul_eq hXY₀
    have hsqrt : √(X₀.maxRowEuclideanNorm * Y₀.maxColEuclideanNorm) ≤ √(A.gammaTwoNorm + ε) :=
      Real.sqrt_le_sqrt hr_lt.le
    have hleR : √(A.gammaTwoNorm + ε) ≤ R := Real.sqrt_le_sqrt (by linarith)
    exact ⟨⟨X, Y⟩, ⟨hXY, hX.trans (hsqrt.trans hleR), hY.trans (hsqrt.trans hleR)⟩,
      max_le (hX.trans hsqrt) (hY.trans hsqrt)⟩
  obtain ⟨p₀, hp₀, -⟩ := hex_eps zero_lt_one le_rfl
  let obj : Matrix m (Fin t₀) 𝕜 × Matrix (Fin t₀) n 𝕜 → ℝ :=
    fun p ↦ max p.1.maxRowEuclideanNorm p.2.maxColEuclideanNorm
  have hobj_cont : Continuous obj :=
    (continuous_maxRowEuclideanNorm.comp continuous_fst).max
      (continuous_maxColEuclideanNorm.comp continuous_snd)
  obtain ⟨⟨X, Y⟩, hXY_K, hmin⟩ := hK_compact.exists_isMinOn ⟨p₀, hp₀⟩ hobj_cont.continuousOn
  have hle_sqrt : obj (X, Y) ≤ √(A.gammaTwoNorm) := by
    by_contra! hgt
    have hobj_pos : 0 < obj (X, Y) := (Real.sqrt_nonneg _).trans_lt hgt
    have hsq : A.gammaTwoNorm < obj (X, Y) ^ 2 := by
      calc A.gammaTwoNorm
          = (√(A.gammaTwoNorm)) ^ 2 := (Real.sq_sqrt (gammaTwoNorm_nonneg A)).symm
        _ < obj (X, Y) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg A.gammaTwoNorm]) hgt
    let ε : ℝ := min 1 ((obj (X, Y) ^ 2 - A.gammaTwoNorm) / 2)
    have hε_pos : 0 < ε := lt_min zero_lt_one (by linarith)
    obtain ⟨q, hqK, hq_le⟩ := hex_eps hε_pos (min_le_left _ _)
    have hq_lt : √(A.gammaTwoNorm + ε) < obj (X, Y) := by
      refine (Real.sqrt_lt' hobj_pos).mpr ?_
      linarith [min_le_right 1 ((obj (X, Y) ^ 2 - A.gammaTwoNorm) / 2)]
    exact absurd (hmin hqK) (not_le_of_gt (hq_le.trans_lt hq_lt))
  exact ⟨X, Y, hXY_K.1, (le_max_left _ _).trans hle_sqrt, (le_max_right _ _).trans hle_sqrt⟩

/-- **Balanced Euclidean inner-product attainment**: every matrix `A : Matrix m n 𝕜` admits
vectors `u : m → EuclideanSpace 𝕜 (Fin t)` and `v : n → EuclideanSpace 𝕜 (Fin t)` with
`A i j = ⟪u i, v j⟫_𝕜` and `‖u i‖ ≤ √(A.gammaTwoNorm)`, `‖v j‖ ≤ √(A.gammaTwoNorm)`. -/
theorem exists_gammaTwo_inner_factorization (A : Matrix m n 𝕜) :
    ∃ (t : ℕ) (u : m → EuclideanSpace 𝕜 (Fin t)) (v : n → EuclideanSpace 𝕜 (Fin t)),
      (∀ i j, A i j = ⟪u i, v j⟫_𝕜) ∧
        (∀ i, ‖u i‖ ≤ √(A.gammaTwoNorm)) ∧ (∀ j, ‖v j‖ ≤ √(A.gammaTwoNorm)) := by
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_gammaTwo_factorization A
  refine ⟨Fintype.card m + Fintype.card n,
    fun i ↦ WithLp.toLp 2 (fun k ↦ star (X i k)),
    fun j ↦ WithLp.toLp 2 (fun k ↦ Y k j), ?_, ?_, ?_⟩
  · intro i j
    rw [← hXY, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
  · intro i
    have hnorm : ‖WithLp.toLp 2 (fun k ↦ star (X i k))‖ =
        Real.sqrt (∑ k, ‖X i k‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp
    exact hnorm ▸ (X.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i).trans hX
  · intro j
    have hnorm : ‖WithLp.toLp 2 (fun k ↦ Y k j)‖ =
        Real.sqrt (∑ k, ‖Y k j‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq]
    exact hnorm ▸ (Y.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j).trans hY

/-- **Asymmetric Euclidean inner-product attainment**: every matrix `A : Matrix m n 𝕜` (zero or
nonzero) admits vectors `u : m → EuclideanSpace 𝕜 (Fin t)` and `v : n → EuclideanSpace 𝕜 (Fin t)`
with `A i j = ⟪u i, v j⟫_𝕜`, `‖u i‖ ≤ 1`, and `‖v j‖ ≤ A.gammaTwoNorm`. -/
theorem exists_gammaTwo_inner_factorization_one (A : Matrix m n 𝕜) :
    ∃ (t : ℕ) (u : m → EuclideanSpace 𝕜 (Fin t)) (v : n → EuclideanSpace 𝕜 (Fin t)),
      (∀ i j, A i j = ⟪u i, v j⟫_𝕜) ∧
        (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ A.gammaTwoNorm) := by
  obtain ⟨t, u, v, hA, hu, hv⟩ := exists_gammaTwo_inner_factorization A
  rcases eq_or_lt_of_le (gammaTwoNorm_nonneg A) with h0 | hpos
  · refine ⟨t, u, v, hA, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hui := hu i
      rw [← h0, Real.sqrt_zero] at hui
      exact hui.trans zero_le_one
    · have hvj := hv j
      rw [← h0, Real.sqrt_zero] at hvj
      exact hvj.trans h0.le
  · let s : ℝ := √(A.gammaTwoNorm)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    refine ⟨t, fun i ↦ ((s⁻¹ : ℝ) : 𝕜) • u i, fun j ↦ (s : 𝕜) • v j, ?_, ?_, ?_⟩
    · intro i j
      rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
        ← RCLike.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', RCLike.ofReal_one, one_mul, hA i j]
    · intro i
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hs_pos)]
      calc s⁻¹ * ‖u i‖
          ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left (hu i) (inv_pos.mpr hs_pos).le
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
    · intro j
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hs_pos]
      calc s * ‖v j‖
          ≤ s * s := mul_le_mul_of_nonneg_left (hv j) hs_pos.le
        _ = A.gammaTwoNorm := Real.mul_self_sqrt hpos.le

end Attainment

/-! ### 3. Norm Properties, Involutions, Submatrices, and Comparison Bounds -/

section NormAPI

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Every matrix entry is bounded in norm by `A.gammaTwoNorm`: `‖A i j‖ ≤ A.gammaTwoNorm`. -/
theorem norm_entry_le_gammaTwoNorm (A : Matrix m n 𝕜) (i : m) (j : n) :
    ‖A i j‖ ≤ A.gammaTwoNorm := by
  obtain ⟨t, u, v, hA, hu, hv⟩ := exists_gammaTwo_inner_factorization_one A
  rw [hA i j]
  calc ‖⟪u i, v j⟫_𝕜‖
      ≤ ‖u i‖ * ‖v j‖ := norm_inner_le_norm (u i) (v j)
    _ ≤ 1 * A.gammaTwoNorm := mul_le_mul (hu i) (hv j) (norm_nonneg _) zero_le_one
    _ = A.gammaTwoNorm := one_mul _

/-- The zero matrix has `gammaTwoNorm` equal to `0`. -/
@[simp, grind =] theorem gammaTwoNorm_zero : (0 : Matrix m n 𝕜).gammaTwoNorm = 0 := by
  refine le_antisymm ?_ (gammaTwoNorm_nonneg 0)
  have h := gammaTwoNorm_le_mul_of_eq
    (show (0 : Matrix m (Fin 0) 𝕜) * (0 : Matrix (Fin 0) n 𝕜) = 0 by simp)
  simpa using h

/-- `A.gammaTwoNorm = 0` if and only if `A = 0`. -/
@[simp] theorem gammaTwoNorm_eq_zero_iff {A : Matrix m n 𝕜} : A.gammaTwoNorm = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gammaTwoNorm_zero⟩
  ext i j
  have hle := norm_entry_le_gammaTwoNorm A i j
  rw [h] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Negation invariance of `Matrix.gammaTwoNorm`: `(-A).gammaTwoNorm = A.gammaTwoNorm`. -/
@[simp, grind =] theorem gammaTwoNorm_neg (A : Matrix m n 𝕜) :
    (-A).gammaTwoNorm = A.gammaTwoNorm := by
  have hle (B : Matrix m n 𝕜) : (-B).gammaTwoNorm ≤ B.gammaTwoNorm := by
    obtain ⟨t, u, v, hB, hu, hv⟩ := exists_gammaTwo_inner_factorization_one B
    exact (gammaTwoNorm_le_of_inner_eq zero_le_one (gammaTwoNorm_nonneg B)
      (u := fun i ↦ -u i) (v := v)
      (fun i j ↦ by simp [hB i j]) (fun i ↦ by simpa using hu i) hv).trans_eq (one_mul _)
  exact le_antisymm (hle A) (by simpa using hle (-A))

/-- Absolute homogeneity of `Matrix.gammaTwoNorm`: `(c • A).gammaTwoNorm = ‖c‖ * A.gammaTwoNorm`. -/
@[simp, grind =] theorem gammaTwoNorm_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    (c • A).gammaTwoNorm = ‖c‖ * A.gammaTwoNorm := by
  by_cases hc : c = 0
  · simp [hc]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hle (d : 𝕜) (B : Matrix m n 𝕜) : (d • B).gammaTwoNorm ≤ ‖d‖ * B.gammaTwoNorm := by
    obtain ⟨t, u, v, hB, hu, hv⟩ := exists_gammaTwo_inner_factorization_one B
    exact gammaTwoNorm_le_of_inner_eq (norm_nonneg d) (gammaTwoNorm_nonneg B)
      (u := fun i ↦ star d • u i) (v := v)
      (fun i j ↦ by simp [inner_smul_left, hB i j])
      (fun i ↦ by
        rw [norm_smul, norm_star]
        exact mul_le_of_le_one_right (norm_nonneg d) (hu i))
      hv
  refine le_antisymm (hle c A) ?_
  have hback := hle c⁻¹ (c • A)
  rw [inv_smul_smul₀ hc, norm_inv] at hback
  exact (le_inv_mul_iff₀ hc_pos).mp hback

/-- Triangle inequality (subadditivity) of `Matrix.gammaTwoNorm`:
`(A + B).gammaTwoNorm ≤ A.gammaTwoNorm + B.gammaTwoNorm`. -/
theorem gammaTwoNorm_add_le (A B : Matrix m n 𝕜) :
    (A + B).gammaTwoNorm ≤ A.gammaTwoNorm + B.gammaTwoNorm := by
  obtain ⟨t₁, u₁, v₁, hA, hu₁, hv₁⟩ := exists_gammaTwo_inner_factorization A
  obtain ⟨t₂, u₂, v₂, hB, hu₂, hv₂⟩ := exists_gammaTwo_inner_factorization B
  let u : m → EuclideanSpace 𝕜 (Fin (t₁ + t₂)) := fun i ↦
    WithLp.toLp 2 (Fin.append (u₁ i).ofLp (u₂ i).ofLp)
  let v : n → EuclideanSpace 𝕜 (Fin (t₁ + t₂)) := fun j ↦
    WithLp.toLp 2 (Fin.append (v₁ j).ofLp (v₂ j).ofLp)
  have hinner (i : m) (j : n) : (A + B) i j = ⟪u i, v j⟫_𝕜 := by
    rw [Matrix.add_apply, hA i j, hB i j]
    conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_add]
    congr 1
    · rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [u, v]
    · rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [u, v]
  have hu_le (i : m) : ‖u i‖ ≤ √(A.gammaTwoNorm + B.gammaTwoNorm) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_add]
    have h1 : ∑ k : Fin t₁, ‖(u i).ofLp (Fin.castAdd t₂ k)‖ ^ 2 ≤ A.gammaTwoNorm := by
      have hsq : ∑ k : Fin t₁, ‖(u₁ i).ofLp k‖ ^ 2 = ‖u₁ i‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (u₁ i)).symm
      simpa [u, hsq] using (pow_le_pow_left₀ (norm_nonneg _) (hu₁ i) 2).trans_eq
        (Real.sq_sqrt (gammaTwoNorm_nonneg A))
    have h2 : ∑ k : Fin t₂, ‖(u i).ofLp (Fin.natAdd t₁ k)‖ ^ 2 ≤ B.gammaTwoNorm := by
      have hsq : ∑ k : Fin t₂, ‖(u₂ i).ofLp k‖ ^ 2 = ‖u₂ i‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (u₂ i)).symm
      simpa [u, hsq] using (pow_le_pow_left₀ (norm_nonneg _) (hu₂ i) 2).trans_eq
        (Real.sq_sqrt (gammaTwoNorm_nonneg B))
    exact add_le_add h1 h2
  have hv_le (j : n) : ‖v j‖ ≤ √(A.gammaTwoNorm + B.gammaTwoNorm) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_add]
    have h1 : ∑ k : Fin t₁, ‖(v j).ofLp (Fin.castAdd t₂ k)‖ ^ 2 ≤ A.gammaTwoNorm := by
      have hsq : ∑ k : Fin t₁, ‖(v₁ j).ofLp k‖ ^ 2 = ‖v₁ j‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (v₁ j)).symm
      simpa [v, hsq] using (pow_le_pow_left₀ (norm_nonneg _) (hv₁ j) 2).trans_eq
        (Real.sq_sqrt (gammaTwoNorm_nonneg A))
    have h2 : ∑ k : Fin t₂, ‖(v j).ofLp (Fin.natAdd t₁ k)‖ ^ 2 ≤ B.gammaTwoNorm := by
      have hsq : ∑ k : Fin t₂, ‖(v₂ j).ofLp k‖ ^ 2 = ‖v₂ j‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (v₂ j)).symm
      simpa [v, hsq] using (pow_le_pow_left₀ (norm_nonneg _) (hv₂ j) 2).trans_eq
        (Real.sq_sqrt (gammaTwoNorm_nonneg B))
    exact add_le_add h1 h2
  have hle :=
    gammaTwoNorm_le_of_inner_eq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hinner hu_le hv_le
  rwa [Real.mul_self_sqrt (add_nonneg (gammaTwoNorm_nonneg A) (gammaTwoNorm_nonneg B))] at hle

private lemma norm_toLp_prod {p₁ p₂ : Type*} [Fintype p₁] [Fintype p₂]
    (x : EuclideanSpace 𝕜 p₁) (y : EuclideanSpace 𝕜 p₂) :
    ‖WithLp.toLp 2 (fun q : p₁ × p₂ ↦ x.ofLp q.1 * y.ofLp q.2)‖ = ‖x‖ * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k₂ _ ↦ by simp [norm_mul, mul_pow]

/-- Submultiplicativity of `Matrix.gammaTwoNorm` under the Hadamard product:
`(A ⊙ B).gammaTwoNorm ≤ A.gammaTwoNorm * B.gammaTwoNorm`. -/
theorem gammaTwoNorm_hadamard_le (A B : Matrix m n 𝕜) :
    (A ⊙ B).gammaTwoNorm ≤ A.gammaTwoNorm * B.gammaTwoNorm := by
  obtain ⟨t₁, u₁, v₁, hA, hu₁, hv₁⟩ := exists_gammaTwo_inner_factorization_one A
  obtain ⟨t₂, u₂, v₂, hB, hu₂, hv₂⟩ := exists_gammaTwo_inner_factorization_one B
  let u : m → EuclideanSpace 𝕜 (Fin t₁ × Fin t₂) := fun i ↦
    WithLp.toLp 2 fun p ↦ (u₁ i).ofLp p.1 * (u₂ i).ofLp p.2
  let v : n → EuclideanSpace 𝕜 (Fin t₁ × Fin t₂) := fun j ↦
    WithLp.toLp 2 fun p ↦ (v₁ j).ofLp p.1 * (v₂ j).ofLp p.2
  have hinner (i : m) (j : n) : (A ⊙ B) i j = ⟪u i, v j⟫_𝕜 := by
    rw [Matrix.hadamard_apply, hA i j, hB i j, PiLp.inner_apply, PiLp.inner_apply,
      PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [u, v, RCLike.inner_apply, map_mul]
    ring
  have hu_le (i : m) : ‖u i‖ ≤ 1 := by
    change ‖WithLp.toLp 2 (fun p : Fin t₁ × Fin t₂ ↦ (u₁ i).ofLp p.1 * (u₂ i).ofLp p.2)‖ ≤ 1
    rw [norm_toLp_prod]
    calc ‖u₁ i‖ * ‖u₂ i‖ ≤ 1 * 1 := mul_le_mul (hu₁ i) (hu₂ i) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hv_le (j : n) : ‖v j‖ ≤ A.gammaTwoNorm * B.gammaTwoNorm := by
    change ‖WithLp.toLp 2 (fun p : Fin t₁ × Fin t₂ ↦ (v₁ j).ofLp p.1 * (v₂ j).ofLp p.2)‖ ≤ _
    rw [norm_toLp_prod]
    exact mul_le_mul (hv₁ j) (hv₂ j) (norm_nonneg _) (gammaTwoNorm_nonneg A)
  have hle := gammaTwoNorm_le_of_inner_eq zero_le_one
    (mul_nonneg (gammaTwoNorm_nonneg A) (gammaTwoNorm_nonneg B)) hinner hu_le hv_le
  rwa [one_mul] at hle

private lemma gammaTwoNorm_transpose_le (A : Matrix m n 𝕜) :
    Aᵀ.gammaTwoNorm ≤ A.gammaTwoNorm := by
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_gammaTwo_factorization A
  have hmul : Yᵀ * Xᵀ = Aᵀ := by rw [← Matrix.transpose_mul, hXY]
  calc Aᵀ.gammaTwoNorm
      ≤ Yᵀ.maxRowEuclideanNorm * Xᵀ.maxColEuclideanNorm := gammaTwoNorm_le_mul_of_eq hmul
    _ = X.maxRowEuclideanNorm * Y.maxColEuclideanNorm := by
        rw [maxRowEuclideanNorm_transpose, maxColEuclideanNorm_transpose, mul_comm]
    _ ≤ √(A.gammaTwoNorm) * √(A.gammaTwoNorm) :=
        mul_le_mul hX hY Y.maxColEuclideanNorm_nonneg (Real.sqrt_nonneg _)
    _ = A.gammaTwoNorm := Real.mul_self_sqrt (gammaTwoNorm_nonneg A)

/-- Transpose invariance of `Matrix.gammaTwoNorm`: `Aᵀ.gammaTwoNorm = A.gammaTwoNorm`. -/
@[simp, grind =] theorem gammaTwoNorm_transpose (A : Matrix m n 𝕜) :
    Aᵀ.gammaTwoNorm = A.gammaTwoNorm :=
  le_antisymm (gammaTwoNorm_transpose_le A) (by simpa using gammaTwoNorm_transpose_le Aᵀ)

private lemma gammaTwoNorm_conjTranspose_le (A : Matrix m n 𝕜) :
    Aᴴ.gammaTwoNorm ≤ A.gammaTwoNorm := by
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_gammaTwo_factorization A
  have hmul : Yᴴ * Xᴴ = Aᴴ := by rw [← Matrix.conjTranspose_mul, hXY]
  calc Aᴴ.gammaTwoNorm
      ≤ Yᴴ.maxRowEuclideanNorm * Xᴴ.maxColEuclideanNorm := gammaTwoNorm_le_mul_of_eq hmul
    _ = X.maxRowEuclideanNorm * Y.maxColEuclideanNorm := by
        rw [maxRowEuclideanNorm_conjTranspose, maxColEuclideanNorm_conjTranspose, mul_comm]
    _ ≤ √(A.gammaTwoNorm) * √(A.gammaTwoNorm) :=
        mul_le_mul hX hY Y.maxColEuclideanNorm_nonneg (Real.sqrt_nonneg _)
    _ = A.gammaTwoNorm := Real.mul_self_sqrt (gammaTwoNorm_nonneg A)

/-- Conjugate-transpose invariance of `Matrix.gammaTwoNorm`: `Aᴴ.gammaTwoNorm = A.gammaTwoNorm`. -/
@[simp, grind =] theorem gammaTwoNorm_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.gammaTwoNorm = A.gammaTwoNorm :=
  le_antisymm (gammaTwoNorm_conjTranspose_le A) (by simpa using gammaTwoNorm_conjTranspose_le Aᴴ)

/-- Submatrix contraction of `Matrix.gammaTwoNorm`: for arbitrary finite `m', n'` and arbitrary
index maps `f : m' → m`, `g : n' → n`, `(A.submatrix f g).gammaTwoNorm ≤ A.gammaTwoNorm`. -/
theorem gammaTwoNorm_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    (A : Matrix m n 𝕜) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).gammaTwoNorm ≤ A.gammaTwoNorm := by
  obtain ⟨t, u, v, hA, hu, hv⟩ := exists_gammaTwo_inner_factorization_one A
  have hle := gammaTwoNorm_le_of_inner_eq zero_le_one (gammaTwoNorm_nonneg A)
    (A := A.submatrix f g) (u := fun i' ↦ u (f i')) (v := fun j' ↦ v (g j'))
    (fun i' j' ↦ by simp [hA]) (fun i' ↦ hu (f i')) (fun j' ↦ hv (g j'))
  rwa [one_mul] at hle

/-- Real-to-complex embedding preserves `Matrix.gammaTwoNorm`:
`(A.map Complex.ofReal).gammaTwoNorm = A.gammaTwoNorm` for `A : Matrix m n ℝ`. -/
theorem gammaTwoNorm_map_ofReal (A : Matrix m n ℝ) :
    (A.map Complex.ofReal).gammaTwoNorm = A.gammaTwoNorm := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hXY, hX, hY⟩ := exists_gammaTwo_factorization A
    let Xc := X.map Complex.ofReal
    let Yc := Y.map Complex.ofReal
    have hmul : Xc * Yc = A.map Complex.ofReal := by
      ext i j
      rw [← hXY, Matrix.mul_apply, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Xc, Yc, Complex.ofReal_mul]
    have hXc : Xc.maxRowEuclideanNorm ≤ √(A.gammaTwoNorm) := by
      rw [maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
      intro i
      have hrow : Real.sqrt (∑ k, ‖Xc i k‖ ^ 2) = Real.sqrt (∑ k, ‖X i k‖ ^ 2) := by
        simp [Xc, Complex.norm_real]
      exact hrow ▸ (X.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i).trans hX
    have hYc : Yc.maxColEuclideanNorm ≤ √(A.gammaTwoNorm) := by
      rw [maxColEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
      intro j
      have hcol : Real.sqrt (∑ k, ‖Yc k j‖ ^ 2) = Real.sqrt (∑ k, ‖Y k j‖ ^ 2) := by
        simp [Yc, Complex.norm_real]
      exact hcol ▸ (Y.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j).trans hY
    calc (A.map Complex.ofReal).gammaTwoNorm
        ≤ Xc.maxRowEuclideanNorm * Yc.maxColEuclideanNorm := gammaTwoNorm_le_mul_of_eq hmul
      _ ≤ √(A.gammaTwoNorm) * √(A.gammaTwoNorm) :=
          mul_le_mul hXc hYc Yc.maxColEuclideanNorm_nonneg (Real.sqrt_nonneg _)
      _ = A.gammaTwoNorm := Real.mul_self_sqrt (gammaTwoNorm_nonneg A)
  · obtain ⟨t, u, v, hA, hu, hv⟩ := exists_gammaTwo_inner_factorization_one (A.map Complex.ofReal)
    let u' : m → EuclideanSpace ℝ (Fin t × Bool) := fun i ↦
      WithLp.toLp 2 fun p ↦ if p.2 then ((u i).ofLp p.1).re else ((u i).ofLp p.1).im
    let v' : n → EuclideanSpace ℝ (Fin t × Bool) := fun j ↦
      WithLp.toLp 2 fun p ↦ if p.2 then ((v j).ofLp p.1).re else ((v j).ofLp p.1).im
    have hinner (i : m) (j : n) : A i j = ⟪u' i, v' j⟫_ℝ := by
      have hre : A i j = (⟪u i, v j⟫_ℂ).re := by
        have := congrArg Complex.re (hA i j)
        simpa using this
      rw [hre, PiLp.inner_apply, Complex.re_sum, PiLp.inner_apply,
        ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [u', v', Complex.mul_re]
    have hnorm_eq (w : EuclideanSpace ℂ (Fin t)) :
        ‖WithLp.toLp 2 (fun p : Fin t × Bool ↦
          if p.2 then (w.ofLp p.1).re else (w.ofLp p.1).im)‖ = ‖w‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hu' (i : m) : ‖u' i‖ ≤ 1 := (hnorm_eq (u i)).symm ▸ hu i
    have hv' (j : n) : ‖v' j‖ ≤ (A.map Complex.ofReal).gammaTwoNorm :=
      (hnorm_eq (v j)).symm ▸ hv j
    have hle := gammaTwoNorm_le_of_inner_eq zero_le_one (gammaTwoNorm_nonneg _) hinner hu' hv'
    rwa [one_mul] at hle

end NormAPI

/-! ### 4. Envelope and Spectral Bounds and Exact Matrix Evaluations -/

section BoundsAndEvaluations

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- `A.gammaTwoNorm` is bounded above by the maximum Euclidean row norm `A.maxRowEuclideanNorm`. -/
theorem gammaTwoNorm_le_maxRowEuclideanNorm (A : Matrix m n 𝕜) :
    A.gammaTwoNorm ≤ A.maxRowEuclideanNorm := by
  classical
  let u : m → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 fun j ↦ star (A i j)
  let v : n → EuclideanSpace 𝕜 n := fun j ↦ PiLp.single 2 j (1 : 𝕜)
  have hinner (i : m) (j : n) : A i j = ⟪u i, v j⟫_𝕜 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [u, v, RCLike.inner_apply, RCLike.star_def]
    · intro k _ hk; simp [v, hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hu (i : m) : ‖u i‖ ≤ A.maxRowEuclideanNorm := by
    have hnorm : ‖u i‖ = Real.sqrt (∑ j : n, ‖A i j‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp [u]
    exact hnorm ▸ A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
  have hv (j : n) : ‖v j‖ ≤ 1 := by simp [v, PiLp.norm_single]
  have hle := gammaTwoNorm_le_of_inner_eq A.maxRowEuclideanNorm_nonneg zero_le_one hinner hu hv
  rwa [mul_one] at hle

/-- `A.gammaTwoNorm` is bounded above by the maximum Euclidean column norm
`A.maxColEuclideanNorm`. -/
theorem gammaTwoNorm_le_maxColEuclideanNorm (A : Matrix m n 𝕜) :
    A.gammaTwoNorm ≤ A.maxColEuclideanNorm := by
  rw [← gammaTwoNorm_transpose, ← maxRowEuclideanNorm_transpose]
  exact gammaTwoNorm_le_maxRowEuclideanNorm Aᵀ

open scoped Matrix.Norms.L2Operator in
/-- In `Matrix.Norms.L2Operator` scope, `A.gammaTwoNorm` is bounded above by the Euclidean
spectral operator norm `‖A‖`. -/
theorem gammaTwoNorm_le_l2_opNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    A.gammaTwoNorm ≤ ‖A‖ :=
  A.gammaTwoNorm_le_maxRowEuclideanNorm.trans (maxRowEuclideanNorm_le_l2_opNorm A)

/-- The all-ones matrix `Matrix.of (1 : m → n → 𝕜)` has `gammaTwoNorm` at most `1`, including when
`m` or `n` is empty. -/
theorem gammaTwoNorm_of_const_one_le_one :
    (Matrix.of (1 : m → n → 𝕜)).gammaTwoNorm ≤ 1 := by
  have hle := gammaTwoNorm_le_of_inner_eq (E := 𝕜) zero_le_one zero_le_one
    (A := Matrix.of (1 : m → n → 𝕜)) (u := fun _ : m ↦ (1 : 𝕜)) (v := fun _ : n ↦ (1 : 𝕜))
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  rwa [one_mul] at hle

/-- On nonempty finite index sets `m` and `n`, the all-ones matrix `Matrix.of (1 : m → n → 𝕜)`
has `gammaTwoNorm` equal to `1`. -/
@[simp] theorem gammaTwoNorm_of_const_one [Nonempty m] [Nonempty n] :
    (Matrix.of (1 : m → n → 𝕜)).gammaTwoNorm = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine le_antisymm gammaTwoNorm_of_const_one_le_one ?_
  simpa using norm_entry_le_gammaTwoNorm (Matrix.of (1 : m → n → 𝕜)) i₀ j₀

/-- The identity matrix `(1 : Matrix n n 𝕜)` has `gammaTwoNorm` at most `1`, including when `n`
is empty. -/
theorem gammaTwoNorm_one_le_one [DecidableEq n] : (1 : Matrix n n 𝕜).gammaTwoNorm ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact (gammaTwoNorm_le_l2_opNorm (1 : Matrix n n 𝕜)).trans l2_opNorm_one_le

/-- On a nonempty finite index set `n`, the identity matrix `(1 : Matrix n n 𝕜)` has
`gammaTwoNorm` equal to `1`. -/
@[simp] theorem gammaTwoNorm_one [DecidableEq n] [Nonempty n] :
    (1 : Matrix n n 𝕜).gammaTwoNorm = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine le_antisymm gammaTwoNorm_one_le_one ?_
  simpa using norm_entry_le_gammaTwoNorm (1 : Matrix n n 𝕜) i₀ i₀

/-- Exact `gammaTwoNorm` of a rank-one outer product `Matrix.vecMulVec u v`:
`(Matrix.vecMulVec u v).gammaTwoNorm = ‖u‖ * ‖v‖`. -/
theorem gammaTwoNorm_vecMulVec (u : m → 𝕜) (v : n → 𝕜) :
    (Matrix.vecMulVec u v).gammaTwoNorm = ‖u‖ * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · exact gammaTwoNorm_le_of_inner_eq (E := 𝕜) (norm_nonneg u) (norm_nonneg v)
      (A := Matrix.vecMulVec u v) (u := fun i ↦ star (u i)) (v := v)
      (fun i j ↦ by simp [Matrix.vecMulVec_apply, RCLike.inner_apply, RCLike.star_def, mul_comm])
      (fun i ↦ by simpa only [norm_star] using norm_le_pi_norm u i)
      (fun j ↦ norm_le_pi_norm v j)
  · rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
    · simp [Subsingleton.elim u 0, Subsingleton.elim (Matrix.vecMulVec (0 : m → 𝕜) v) 0]
    rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
    · simp [Subsingleton.elim v 0, Subsingleton.elim (Matrix.vecMulVec u (0 : n → 𝕜)) 0]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
      (fun i : m ↦ ‖u i‖₊)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j₀, Finset.mem_univ j₀⟩
      (fun j : n ↦ ‖v j‖₊)
    have hu_eq : ‖u‖ = ‖u i‖ := by rw [Pi.norm_def, hi, coe_nnNorm]
    have hv_eq : ‖v‖ = ‖v j‖ := by rw [Pi.norm_def, hj, coe_nnNorm]
    rw [hu_eq, hv_eq, ← norm_mul]
    simpa [Matrix.vecMulVec_apply] using norm_entry_le_gammaTwoNorm (Matrix.vecMulVec u v) i j

end BoundsAndEvaluations

/-! ### 5. Semidefinite Programming Characterization -/

section SDP

/-- **Semidefinite characterization of the $\gamma_2$ norm**: for `0 ≤ c`, `A.gammaTwoNorm ≤ c`
if and only if there exist `D₁ : Matrix m m 𝕜` and `D₂ : Matrix n n 𝕜` such that the block matrix
`Matrix.fromBlocks D₁ A Aᴴ D₂` is positive semidefinite and `RCLike.re (D₁ i i) ≤ c`,
`RCLike.re (D₂ j j) ≤ c` for all `i : m` and `j : n`. -/
theorem gammaTwoNorm_le_iff_exists_posSemidef_fromBlocks
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    A.gammaTwoNorm ≤ c ↔
      ∃ (D₁ : Matrix m m 𝕜) (D₂ : Matrix n n 𝕜),
        (Matrix.fromBlocks D₁ A Aᴴ D₂).PosSemidef ∧
          (∀ i, RCLike.re (D₁ i i) ≤ c) ∧ (∀ j, RCLike.re (D₂ j j) ≤ c) := by
  refine ⟨fun hle ↦ ?_, fun ⟨D₁, D₂, hpsd, hD₁, hD₂⟩ ↦ ?_⟩
  · obtain ⟨X, Y, hXY, hX, hY⟩ := exists_gammaTwo_factorization A
    have hsqrt : √(A.gammaTwoNorm) ≤ √c := Real.sqrt_le_sqrt hle
    exact exists_posSemidef_fromBlocks_of_mul_eq hXY hc (hX.trans hsqrt) (hY.trans hsqrt)
  · obtain ⟨X, Y, hXY, hX, hY⟩ := exists_balanced_compression_of_posSemidef_fromBlocks hpsd hD₁ hD₂
    calc A.gammaTwoNorm
        ≤ X.maxRowEuclideanNorm * Y.maxColEuclideanNorm := gammaTwoNorm_le_mul_of_eq hXY
      _ ≤ √c * √c := mul_le_mul hX hY Y.maxColEuclideanNorm_nonneg (Real.sqrt_nonneg c)
      _ = c := Real.mul_self_sqrt hc

end SDP

/-! ### 6. Strict Separation and Non-Vacuity Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- On any nontrivial finite index set `n` (`|n| ≥ 2`), the all-ones matrix
`J = Matrix.of (1 : n → n → 𝕜)` strictly separates `gammaTwoNorm`, `maxRowEuclideanNorm`, and
the Euclidean spectral norm (`0 < γ₂(J) = 1 < r_max(J) < ‖J‖`), and admits the explicit SDP
certificate `D₁ = D₂ = J` at `c = 1`. -/
theorem gammaTwoNorm_of_one_lt_l2_opNorm (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] :
    0 < (Matrix.of (1 : n → n → 𝕜)).gammaTwoNorm ∧
      (Matrix.of (1 : n → n → 𝕜)).gammaTwoNorm = 1 ∧
      (Matrix.of (1 : n → n → 𝕜)).gammaTwoNorm <
        (Matrix.of (1 : n → n → 𝕜)).maxRowEuclideanNorm ∧
      (Matrix.of (1 : n → n → 𝕜)).maxRowEuclideanNorm < ‖Matrix.of (1 : n → n → 𝕜)‖ ∧
      (Matrix.fromBlocks (Matrix.of (1 : n → n → 𝕜)) (Matrix.of (1 : n → n → 𝕜))
        (Matrix.of (1 : n → n → 𝕜))ᴴ (Matrix.of (1 : n → n → 𝕜))).PosSemidef := by
  let J : Matrix n n 𝕜 := Matrix.of (1 : n → n → 𝕜)
  have hγ : J.gammaTwoNorm = 1 := gammaTwoNorm_of_const_one
  have hrow : J.maxRowEuclideanNorm = √(Fintype.card n : ℝ) := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
    refine le_antisymm ((maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)).mpr fun i ↦ ?_) ?_
    · simp [J]
    · simpa [J] using J.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i₀
  have hcard : (1 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.one_lt_card
  have hsqrt_gt : 1 < √(Fintype.card n : ℝ) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hsqrt_lt : √(Fintype.card n : ℝ) < Fintype.card n := by
    refine (Real.sqrt_lt' (by linarith)).mpr ?_
    nlinarith
  have hpsd : (Matrix.fromBlocks J J Jᴴ J).PosSemidef := by
    have heq : Matrix.fromBlocks J J Jᴴ J = Matrix.of (1 : n ⊕ n → n ⊕ n → 𝕜) := by
      ext (i | i) (j | j) <;> simp [J]
    exact heq ▸ posSemidef_of_one
  refine ⟨by rw [hγ]; exact zero_lt_one, hγ, by rw [hγ, hrow]; exact hsqrt_gt,
    by rw [hrow, l2_opNorm_of_one]; exact hsqrt_lt, hpsd⟩

/-- The $2 \times 2$ Hadamard matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ over `𝕜`. -/
def hadamardTwoMatrix (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Definitional expansion of `Matrix.hadamardTwoMatrix`. -/
theorem hadamardTwoMatrix_def (𝕜 : Type*) [Ring 𝕜] :
    hadamardTwoMatrix 𝕜 = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- Entrywise evaluation of `Matrix.hadamardTwoMatrix`. -/
@[simp, grind =] theorem hadamardTwoMatrix_apply {𝕜 : Type*} [Ring 𝕜] (i j : Fin 2) :
    hadamardTwoMatrix 𝕜 i j = if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- Every entry of `hadamardTwoMatrix 𝕜` has norm `1`, while its `gammaTwoNorm` equals `√2`. -/
theorem gammaTwoNorm_hadamardTwoMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (∀ i j, ‖hadamardTwoMatrix 𝕜 i j‖ = 1) ∧
      (hadamardTwoMatrix 𝕜).gammaTwoNorm = √2 ∧
      1 < (hadamardTwoMatrix 𝕜).gammaTwoNorm := by
  let H := hadamardTwoMatrix 𝕜
  have hentry : ∀ i j, ‖H i j‖ = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hle : H.gammaTwoNorm ≤ √2 := by
    have hHH : Hᴴ * H = (2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
    have hnorm_sq : ‖H‖ ^ 2 ≤ 2 := by
      rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, hHH, norm_smul]
      calc ‖(2 : 𝕜)‖ * ‖(1 : Matrix (Fin 2) (Fin 2) 𝕜)‖
          ≤ 2 * 1 := mul_le_mul (by norm_num) l2_opNorm_one_le (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hnorm : ‖H‖ ≤ √2 := by
      rw [← Real.sqrt_sq (norm_nonneg H)]
      exact Real.sqrt_le_sqrt hnorm_sq
    exact (gammaTwoNorm_le_l2_opNorm H).trans hnorm
  have hge : √2 ≤ H.gammaTwoNorm := by
    obtain ⟨t, u, v, hA, hu, hv⟩ := exists_gammaTwo_inner_factorization_one H
    have h0 : ‖u 0 + u 1‖ * H.gammaTwoNorm ≥ 2 := by
      have h2 : (2 : 𝕜) = ⟪u 0 + u 1, v 0⟫_𝕜 := by
        rw [inner_add_left, ← hA 0 0, ← hA 1 0]
        simp [H]; norm_num
      have hnorm : (2 : ℝ) = ‖⟪u 0 + u 1, v 0⟫_𝕜‖ := by rw [← h2]; norm_num
      calc (2 : ℝ) = ‖⟪u 0 + u 1, v 0⟫_𝕜‖ := hnorm
        _ ≤ ‖u 0 + u 1‖ * ‖v 0‖ := norm_inner_le_norm _ _
        _ ≤ ‖u 0 + u 1‖ * H.gammaTwoNorm := mul_le_mul_of_nonneg_left (hv 0) (norm_nonneg _)
    have h1 : ‖u 0 - u 1‖ * H.gammaTwoNorm ≥ 2 := by
      have h2 : (2 : 𝕜) = ⟪u 0 - u 1, v 1⟫_𝕜 := by
        rw [inner_sub_left, ← hA 0 1, ← hA 1 1]
        simp [H]; norm_num
      have hnorm : (2 : ℝ) = ‖⟪u 0 - u 1, v 1⟫_𝕜‖ := by rw [← h2]; norm_num
      calc (2 : ℝ) = ‖⟪u 0 - u 1, v 1⟫_𝕜‖ := hnorm
        _ ≤ ‖u 0 - u 1‖ * ‖v 1‖ := norm_inner_le_norm _ _
        _ ≤ ‖u 0 - u 1‖ * H.gammaTwoNorm := mul_le_mul_of_nonneg_left (hv 1) (norm_nonneg _)
    have hpar := parallelogram_law_with_norm 𝕜 (u 0) (u 1)
    have hu01 : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 ≤ 2 := by
      have s0 : ‖u 0‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hu 0) 2
      have s1 : ‖u 1‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hu 1) 2
      linarith
    have hsq : 8 ≤ 4 * H.gammaTwoNorm ^ 2 := by
      calc (8 : ℝ) = 2 ^ 2 + 2 ^ 2 := by norm_num
        _ ≤ (‖u 0 + u 1‖ * H.gammaTwoNorm) ^ 2 + (‖u 0 - u 1‖ * H.gammaTwoNorm) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (by norm_num) h0 2) (pow_le_pow_left₀ (by norm_num) h1 2)
        _ = (‖u 0 + u 1‖ ^ 2 + ‖u 0 - u 1‖ ^ 2) * H.gammaTwoNorm ^ 2 := by ring
        _ = (2 * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)) * H.gammaTwoNorm ^ 2 := by rw [hpar]
        _ ≤ (2 * 2) * H.gammaTwoNorm ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = 4 * H.gammaTwoNorm ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨gammaTwoNorm_nonneg H, by linarith⟩
  have hγ : H.gammaTwoNorm = √2 := le_antisymm hle hge
  exact ⟨hentry, hγ, hγ ▸ (Real.lt_sqrt zero_le_one).mpr (by norm_num)⟩

/-- Negative witness on arbitrary nontrivial finite carriers `m` and `n`: there exists
`A : Matrix m n 𝕜` with every entry of norm at most `1` such that `¬ (A.gammaTwoNorm ≤ 1)` (and
hence no `D₁, D₂` satisfy the `c = 1` SDP condition of
`gammaTwoNorm_le_iff_exists_posSemidef_fromBlocks`). -/
theorem not_gammaTwoNorm_le_one_nontrivial (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Fintype n]
    [Nontrivial m] [Nontrivial n] :
    ∃ A : Matrix m n 𝕜, (∀ i j, ‖A i j‖ ≤ 1) ∧ ¬ A.gammaTwoNorm ≤ 1 ∧
      ¬ ∃ (D₁ : Matrix m m 𝕜) (D₂ : Matrix n n 𝕜),
        (Matrix.fromBlocks D₁ A Aᴴ D₂).PosSemidef ∧
          (∀ i, RCLike.re (D₁ i i) ≤ 1) ∧ (∀ j, RCLike.re (D₂ j j) ≤ 1) := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne m
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne n
  let A : Matrix m n 𝕜 := Matrix.of fun i j ↦
    if i = i₀ ∧ j = j₀ then 1
    else if i = i₀ ∧ j = j₁ then 1
    else if i = i₁ ∧ j = j₀ then 1
    else if i = i₁ ∧ j = j₁ then -1
    else 0
  let f : Fin 2 → m := ![i₀, i₁]
  let g : Fin 2 → n := ![j₀, j₁]
  have hsub : A.submatrix f g = hadamardTwoMatrix 𝕜 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, f, g, hj, hi.symm, hj.symm, hadamardTwoMatrix_apply]
  have hgt : 1 < A.gammaTwoNorm := by
    have hH := (gammaTwoNorm_hadamardTwoMatrix 𝕜).2.2
    rw [← hsub] at hH
    exact hH.trans_le (gammaTwoNorm_submatrix_le A f g)
  have hnot : ¬ A.gammaTwoNorm ≤ 1 := not_le_of_gt hgt
  refine ⟨A, fun i j ↦ ?_, hnot, ?_⟩
  · simp only [A, Matrix.of_apply]
    split_ifs <;> norm_num
  · rwa [← gammaTwoNorm_le_iff_exists_posSemidef_fromBlocks A zero_le_one]

end Witnesses

end

end Matrix
