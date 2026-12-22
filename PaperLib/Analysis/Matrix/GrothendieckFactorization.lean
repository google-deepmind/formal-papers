module

public import PaperLib.Analysis.Matrix.FactorizationNorm
public import PaperLib.Analysis.Matrix.SchurMultiplier

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Grothendieck's Factorization Identity for Schur Multipliers

For finite rectangular matrices $A \in M_{m \times n}(\mathbb{K})$ over any `[RCLike 𝕜]`
($\mathbb{R}$ or $\mathbb{C}$), this module establishes Grothendieck's fundamental duality identity
identifying the Schur multiplier norm with the factorization ($\gamma_2$) norm:
$$
  \|A\|_m = \gamma_2(A).
$$

Both directions are proved constructively or under standard Lean axioms without external axioms:
1. The upper bound $\|A\|_m \le \gamma_2(A)$ uses an optimal balanced factorization $A = X Y$ from
   `Matrix.exists_gammaTwo_factorization` together with the Kronecker-product compression
   $\langle z, ((X Y) \odot B) y \rangle = \langle L z, (B \otimes I_t) R y \rangle$ and
   `Matrix.l2_opNorm_kronecker`.
2. The lower bound $\gamma_2(A) \le \|A\|_m$ uses geometric Hahn--Banach separation
   (`geometric_hahn_banach_point_closed`) on the closed convex set of diagonal bounds of
   semidefinite block extensions
   $\begin{pmatrix} H_1 & A \\ A^{\mathsf{H}} & H_2 \end{pmatrix} \succeq 0$, rescaling to
   normalized probability weights $(p', q')$ via AM--GM, and matching the resulting weighted
   matrix $X = \mathrm{diag}(\sqrt{p'})\, A\, \mathrm{diag}(\sqrt{q'})$ against its singular value
   decomposition (`Matrix.exists_unitary_mul_diagonal_mul_unitary`) and tiny-weight Schur
   complements on the zero-weight support.

As corollaries, we obtain the semidefinite programming characterization of the Schur multiplier
norm, the exact evaluation $\|L_2\|_m = 2 / \sqrt{3}$ for the $2 \times 2$ lower-triangular
all-ones matrix (Livshits corner matrix), and positive and negative `[Nontrivial]` separation
witnesses.

## Main declarations

- `Matrix.schurMultiplierNorm_le_gammaTwoNorm`: $\|A\|_m \le \gamma_2(A)$.
- `Matrix.gammaTwoNorm_le_schurMultiplierNorm`: $\gamma_2(A) \le \|A\|_m$.
- `Matrix.schurMultiplierNorm_eq_gammaTwoNorm`: $\|A\|_m = \gamma_2(A)$.
- `Matrix.schurMultiplierNorm_le_iff_exists_posSemidef_fromBlocks`: SDP characterization of
  `A.schurMultiplierNorm ≤ c`.
- `Matrix.schurMultiplierNorm_livshitsCorner`: exact evaluation
  `(!![(1 : 𝕜), 0; 1, 1]).schurMultiplierNorm = 2 / Real.sqrt 3`.
- `Matrix.schurMultiplierNorm_le_one_posSemidef_witness`,
  `Matrix.not_schurMultiplierNorm_le_one_nontrivial`: positive and negative `[Nontrivial]`
  witnesses.

## References

* Marcel K. Goh, Hamed Hatami, *Block complexity and idempotent Schur multipliers*,
  arXiv:2506.21752 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator InnerProductSpace Kronecker ComplexOrder

namespace Matrix

noncomputable section

/-! ### Helper Lemmas -/

section Helpers

private lemma l2_opNorm_le_of_forall {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c :=
  l2_opNorm_def A ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

end Helpers

/-! ### Upper Bound: Schur Multiplier Norm ≤ Factorization Norm -/

section UpperBound

private lemma l2_opNorm_hadamard_mul_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {t : ℕ} (X : Matrix m (Fin t) 𝕜) (Y : Matrix (Fin t) n 𝕜)
    (B : Matrix m n 𝕜) :
    ‖(X * Y) ⊙ B‖ ≤ X.maxRowEuclideanNorm * Y.maxColEuclideanNorm * ‖B‖ := by
  classical
  let r := X.maxRowEuclideanNorm
  let c := Y.maxColEuclideanNorm
  have hr : 0 ≤ r := X.maxRowEuclideanNorm_nonneg
  have hc : 0 ≤ c := Y.maxColEuclideanNorm_nonneg
  refine l2_opNorm_le_of_forall (by positivity) fun y ↦ ?_
  let z : EuclideanSpace 𝕜 m := ((X * Y) ⊙ B).toEuclideanLin y
  by_cases hz : ‖z‖ = 0
  · change ‖z‖ ≤ _
    rw [hz]
    positivity
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    let L : EuclideanSpace 𝕜 (m × Fin t) :=
      WithLp.toLp 2 fun p ↦ star (X p.1 p.2) * z.ofLp p.1
    let R : EuclideanSpace 𝕜 (n × Fin t) :=
      WithLp.toLp 2 fun p ↦ Y p.2 p.1 * y.ofLp p.1
    have hL : ‖L‖ ≤ r * ‖z‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrow : ∑ k : Fin t, ‖L.ofLp (i, k)‖ ^ 2 =
          (∑ k : Fin t, ‖X i k‖ ^ 2) * ‖z.ofLp i‖ ^ 2 := by
        simp only [L, norm_mul, norm_star, mul_pow, ← Finset.sum_mul]
      rw [hrow]
      exact mul_le_mul_of_nonneg_right (X.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i)
        (sq_nonneg _)
    have hR : ‖R‖ ≤ c * ‖y‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcol : ∑ k : Fin t, ‖R.ofLp (j, k)‖ ^ 2 =
          (∑ k : Fin t, ‖Y k j‖ ^ 2) * ‖y.ofLp j‖ ^ 2 := by
        simp only [R, norm_mul, mul_pow, ← Finset.sum_mul]
      rw [hcol]
      exact mul_le_mul_of_nonneg_right (Y.sum_norm_sq_col_le_maxColEuclideanNorm_sq j)
        (sq_nonneg _)
    have hinner : ⟪z, ((X * Y) ⊙ B).toEuclideanLin y⟫_𝕜 =
        ⟪L, (B ⊗ₖ (1 : Matrix (Fin t) (Fin t) 𝕜)).toEuclideanLin R⟫_𝕜 := by
      have hLHS : ⟪z, ((X * Y) ⊙ B).toEuclideanLin y⟫_𝕜 =
          ∑ i : m, ∑ j : n, ∑ k : Fin t,
            star (z.ofLp i) * X i k * Y k j * B i j * y.ofLp j := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, toLpLin_apply,
          mulVec, dotProduct, hadamard_apply, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hRHS : ⟪L, (B ⊗ₖ (1 : Matrix (Fin t) (Fin t) 𝕜)).toEuclideanLin R⟫_𝕜 =
          ∑ i : m, ∑ j : n, ∑ k : Fin t,
            star (z.ofLp i) * X i k * Y k j * B i j * y.ofLp j := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, toLpLin_apply,
          mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product, kroneckerMap_apply]
        have hslice (i : m) (k : Fin t) :
            (∑ j : n, ∑ l : Fin t, B i j * (1 : Matrix (Fin t) (Fin t) 𝕜) k l * R.ofLp (j, l)) =
              ∑ j : n, B i j * (Y k j * y.ofLp j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp [R]
          · intro l _ hlk; simp [hlk.symm]
          · exact fun hk ↦ absurd (Finset.mem_univ k) hk
        calc ∑ i : m, ∑ k : Fin t,
                (∑ j : n, ∑ l : Fin t,
                  B i j * (1 : Matrix (Fin t) (Fin t) 𝕜) k l * R.ofLp (j, l)) *
                star (L.ofLp (i, k))
            = ∑ i : m, ∑ k : Fin t,
                (∑ j : n, B i j * (Y k j * y.ofLp j)) * star (L.ofLp (i, k)) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hslice i k]
          _ = ∑ i : m, ∑ k : Fin t, ∑ j : n,
                star (z.ofLp i) * X i k * Y k j * B i j * y.ofLp j := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [L, star_mul, star_star]
              ring
          _ = ∑ i : m, ∑ j : n, ∑ k : Fin t,
                star (z.ofLp i) * X i k * Y k j * B i j * y.ofLp j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      exact hLHS.trans hRHS.symm
    have hkron : ‖B ⊗ₖ (1 : Matrix (Fin t) (Fin t) 𝕜)‖ ≤ ‖B‖ := by
      rw [l2_opNorm_kronecker]
      exact mul_le_of_le_one_right (norm_nonneg B) l2_opNorm_one_le
    have hsq : ‖z‖ * ‖z‖ ≤ r * c * ‖B‖ * ‖y‖ * ‖z‖ := by
      have hself : ‖z‖ * ‖z‖ = ‖⟪z, ((X * Y) ⊙ B).toEuclideanLin y⟫_𝕜‖ := by
        change ‖z‖ * ‖z‖ = ‖⟪z, z⟫_𝕜‖
        rw [← sq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
          abs_of_nonneg (sq_nonneg _)]
      rw [hself, hinner]
      calc ‖⟪L, (B ⊗ₖ (1 : Matrix (Fin t) (Fin t) 𝕜)).toEuclideanLin R⟫_𝕜‖
          ≤ ‖L‖ * ‖(B ⊗ₖ (1 : Matrix (Fin t) (Fin t) 𝕜)).toEuclideanLin R‖ :=
            norm_inner_le_norm _ _
        _ ≤ (r * ‖z‖) * (‖B ⊗ₖ (1 : Matrix (Fin t) (Fin t) 𝕜)‖ * ‖R‖) :=
            mul_le_mul hL ((B ⊗ₖ (1 : Matrix (Fin t) (Fin t) 𝕜)).l2_opNorm_mulVec R)
              (norm_nonneg _) (by positivity)
        _ ≤ (r * ‖z‖) * (‖B‖ * (c * ‖y‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hkron hR (norm_nonneg _) (norm_nonneg B)) (by positivity)
        _ = r * c * ‖B‖ * ‖y‖ * ‖z‖ := by ring
    exact le_of_mul_le_mul_right hsq hz_pos

/-- **Upper half of Grothendieck's factorization identity**: for every matrix `A : Matrix m n 𝕜`
over `[RCLike 𝕜]`, `A.schurMultiplierNorm ≤ A.gammaTwoNorm`. -/
theorem schurMultiplierNorm_le_gammaTwoNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : A.schurMultiplierNorm ≤ A.gammaTwoNorm := by
  refine (schurMultiplierNorm_le_iff A).mpr fun B hB ↦ ?_
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_gammaTwo_factorization A
  calc ‖A ⊙ B‖
      = ‖(X * Y) ⊙ B‖ := by rw [hXY]
    _ ≤ X.maxRowEuclideanNorm * Y.maxColEuclideanNorm * ‖B‖ := l2_opNorm_hadamard_mul_le X Y B
    _ ≤ (√(A.gammaTwoNorm) * √(A.gammaTwoNorm)) * 1 :=
        mul_le_mul (mul_le_mul hX hY Y.maxColEuclideanNorm_nonneg (Real.sqrt_nonneg _)) hB
          (norm_nonneg _) (by positivity)
    _ = A.gammaTwoNorm := by rw [mul_one, Real.mul_self_sqrt (gammaTwoNorm_nonneg A)]

end UpperBound

/-! ### Lower Bound: Factorization Norm ≤ Schur Multiplier Norm -/

section LowerBound

private lemma posSemidef_fromBlocks_smul_inv_mul_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜]
    [Finite m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.fromBlocks ((ε⁻¹ : 𝕜) • (A * Aᴴ)) A Aᴴ ((ε : 𝕜) • (1 : Matrix n n 𝕜))).PosSemidef := by
  let instm := Fintype.ofFinite m
  let s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε
  let B : Matrix n (m ⊕ n) 𝕜 :=
    Matrix.fromCols (((s⁻¹ : ℝ) : 𝕜) • Aᴴ) ((s : 𝕜) • (1 : Matrix n n 𝕜))
  have hBB : Bᴴ * B =
      Matrix.fromBlocks ((ε⁻¹ : 𝕜) • (A * Aᴴ)) A Aᴴ ((ε : 𝕜) • (1 : Matrix n n 𝕜)) := by
    have hs_sq : ((s : 𝕜) * (s : 𝕜)) = (ε : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hε.le]
    have hsi_sq : (((s⁻¹ : ℝ) : 𝕜) * ((s⁻¹ : ℝ) : 𝕜)) = (ε⁻¹ : 𝕜) := by
      rw [← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hε.le, RCLike.ofReal_inv]
    have hss : ((s : 𝕜) * ((s⁻¹ : ℝ) : 𝕜)) = 1 := by
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', RCLike.ofReal_one]
    have hss' : (((s⁻¹ : ℝ) : 𝕜) * (s : 𝕜)) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', RCLike.ofReal_one]
    simp only [B, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_smul,
      conjTranspose_conjTranspose, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal,
      fromRows_mul_fromCols, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.mul_one, hs_sq, hsi_sq, hss, hss', one_smul]
  exact hBB ▸ Matrix.posSemidef_conjTranspose_mul_self B

private lemma posSemidef_fromBlocks_smul_left_conjTranspose_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Finite n] [DecidableEq m] (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.fromBlocks ((ε : 𝕜) • (1 : Matrix m m 𝕜)) A Aᴴ ((ε⁻¹ : 𝕜) • (Aᴴ * A))).PosSemidef := by
  let instn := Fintype.ofFinite n
  let s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε
  let B : Matrix m (m ⊕ n) 𝕜 :=
    Matrix.fromCols ((s : 𝕜) • (1 : Matrix m m 𝕜)) (((s⁻¹ : ℝ) : 𝕜) • A)
  have hBB : Bᴴ * B =
      Matrix.fromBlocks ((ε : 𝕜) • (1 : Matrix m m 𝕜)) A Aᴴ ((ε⁻¹ : 𝕜) • (Aᴴ * A)) := by
    have hs_sq : ((s : 𝕜) * (s : 𝕜)) = (ε : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hε.le]
    have hsi_sq : (((s⁻¹ : ℝ) : 𝕜) * ((s⁻¹ : ℝ) : 𝕜)) = (ε⁻¹ : 𝕜) := by
      rw [← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hε.le, RCLike.ofReal_inv]
    have hss : ((s : 𝕜) * ((s⁻¹ : ℝ) : 𝕜)) = 1 := by
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', RCLike.ofReal_one]
    have hss' : (((s⁻¹ : ℝ) : 𝕜) * (s : 𝕜)) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', RCLike.ofReal_one]
    simp only [B, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_smul,
      conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal, fromRows_mul_fromCols,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      hs_sq, hsi_sq, hss, hss', one_smul]
  exact hBB ▸ Matrix.posSemidef_conjTranspose_mul_self B

private lemma posSemidef_fromBlocks_rescale {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A : Matrix m n 𝕜} {H₁ : Matrix m m 𝕜} {H₂ : Matrix n n 𝕜}
    (h : (Matrix.fromBlocks H₁ A Aᴴ H₂).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (Matrix.fromBlocks (t • H₁) A Aᴴ (t⁻¹ • H₂)).PosSemidef := by
  classical
  let instm := Fintype.ofFinite m
  let instn := Fintype.ofFinite n
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  let D : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    Matrix.fromBlocks ((s : 𝕜) • (1 : Matrix m m 𝕜)) 0 0 (((s⁻¹ : ℝ) : 𝕜) • (1 : Matrix n n 𝕜))
  have hD : D * Matrix.fromBlocks H₁ A Aᴴ H₂ * Dᴴ =
      Matrix.fromBlocks (t • H₁) A Aᴴ (t⁻¹ • H₂) := by
    have hs_sq : ((s : 𝕜) * (s : 𝕜)) = (t : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt ht.le]
    have hsi_sq : (((s⁻¹ : ℝ) : 𝕜) * ((s⁻¹ : ℝ) : 𝕜)) = ((t⁻¹ : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le]
    have hss : ((s : 𝕜) * ((s⁻¹ : ℝ) : 𝕜)) = 1 := by
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', RCLike.ofReal_one]
    have hss' : (((s⁻¹ : ℝ) : 𝕜) * (s : 𝕜)) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', RCLike.ofReal_one]
    simp only [D, fromBlocks_conjTranspose, conjTranspose_smul, conjTranspose_one,
      conjTranspose_zero, RCLike.star_def, RCLike.conj_ofReal, fromBlocks_multiply,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, smul_smul, hs_sq, hsi_sq, hss, hss', one_smul]
    simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hD ▸ h.mul_mul_conjTranspose_same D

private def sdpDiagSet {𝕜 m n : Type*} [RCLike 𝕜]
    (A : Matrix m n 𝕜) : Set ((m → ℝ) × (n → ℝ)) :=
  { v | ∃ (H₁ : Matrix m m 𝕜) (H₂ : Matrix n n 𝕜),
    (Matrix.fromBlocks H₁ A Aᴴ H₂).PosSemidef ∧
      (∀ i, RCLike.re (H₁ i i) ≤ v.1 i) ∧ (∀ j, RCLike.re (H₂ j j) ≤ v.2 j) }

private lemma re_ofReal_mul {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) (z : 𝕜) :
    RCLike.re ((a : 𝕜) * z) = a * RCLike.re z := by
  rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]

private lemma re_real_smul {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) (z : 𝕜) :
    RCLike.re (a • z) = a * RCLike.re z := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, re_ofReal_mul]

private lemma convex_sdpDiagSet {𝕜 m n : Type*} [RCLike 𝕜]
    (A : Matrix m n 𝕜) : Convex ℝ (sdpDiagSet A) := by
  rintro ⟨x₁, y₁⟩ ⟨H₁, H₂, hM, hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨K₁, K₂, hN, hx₂, hy₂⟩ a b ha hb hab
  refine ⟨a • H₁ + b • K₁, a • H₂ + b • K₂, ?_, ?_, ?_⟩
  · have ha' : (0 : 𝕜) ≤ (a : 𝕜) := RCLike.ofReal_nonneg.mpr ha
    have hb' : (0 : 𝕜) ≤ (b : 𝕜) := RCLike.ofReal_nonneg.mpr hb
    have hab' : (a : 𝕜) + (b : 𝕜) = 1 := by exact_mod_cast hab
    have hcomb : Matrix.fromBlocks (a • H₁ + b • K₁) A Aᴴ (a • H₂ + b • K₂) =
        (a : 𝕜) • Matrix.fromBlocks H₁ A Aᴴ H₂ + (b : 𝕜) • Matrix.fromBlocks K₁ A Aᴴ K₂ := by
      ext (i | j) (i' | j')
      · simp only [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      · simp only [fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [← add_mul, hab', one_mul]
      · simp only [fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [← add_mul, hab', one_mul]
      · simp only [fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [hcomb]
    exact (hM.smul ha').add (hN.smul hb')
  · intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, map_add, re_real_smul,
      Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₁ i) ha) (mul_le_mul_of_nonneg_left (hx₂ i) hb)
  · intro j
    simp only [Matrix.add_apply, Matrix.smul_apply, map_add, re_real_smul,
      Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy₁ j) ha) (mul_le_mul_of_nonneg_left (hy₂ j) hb)

private lemma isClosed_sdpDiagSet {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    (A : Matrix m n 𝕜) : IsClosed (sdpDiagSet A) := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  refine isSeqClosed_iff_isClosed.mp fun v w hv hw ↦ ?_
  choose H₁ H₂ hpsd hre₁ hre₂ using hv
  obtain ⟨C₀, hC₀⟩ := hw.norm.bddAbove_range
  let C : ℝ := max 0 C₀
  have hC_nonneg : 0 ≤ C := le_max_left 0 C₀
  have hv_le (k : ℕ) : (∀ i, (v k).1 i ≤ C) ∧ (∀ j, (v k).2 j ≤ C) := by
    have hvk : ‖v k‖ ≤ C := (hC₀ ⟨k, rfl⟩).trans (le_max_right 0 C₀)
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · calc (v k).1 i ≤ ‖(v k).1 i‖ := Real.le_norm_self _
        _ ≤ ‖(v k).1‖ := norm_le_pi_norm (v k).1 i
        _ ≤ ‖v k‖ := le_max_left _ _
        _ ≤ C := hvk
    · calc (v k).2 j ≤ ‖(v k).2 j‖ := Real.le_norm_self _
        _ ≤ ‖(v k).2‖ := norm_le_pi_norm (v k).2 j
        _ ≤ ‖v k‖ := le_max_right _ _
        _ ≤ C := hvk
  have hentry_bound (k : ℕ) : (∀ i₁ i₂, ‖H₁ k i₁ i₂‖ ≤ C) ∧ (∀ j₁ j₂, ‖H₂ k j₁ j₂‖ ≤ C) := by
    let M : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := Matrix.fromBlocks (H₁ k) A Aᴴ (H₂ k)
    have hdiag (a : m ⊕ n) : ‖M a a‖ ≤ C := by
      have hre_nonneg : 0 ≤ RCLike.re (M a a) :=
        (RCLike.nonneg_iff.mp (by simpa using (hpsd k).diag_nonneg (i := a))).1
      have hM_eq : (RCLike.re (M a a) : 𝕜) = M a a := by
        refine RCLike.conj_eq_iff_re.mp ?_
        rw [← RCLike.star_def]
        exact (hpsd k).isHermitian.apply a a
      have hnorm_eq : ‖M a a‖ = RCLike.re (M a a) := by
        conv_lhs => rw [← hM_eq]
        rw [RCLike.norm_ofReal, abs_of_nonneg hre_nonneg]
      rw [hnorm_eq]
      rcases a with i | j
      · exact (hre₁ k i).trans ((hv_le k).1 i)
      · exact (hre₂ k j).trans ((hv_le k).2 j)
    have hM := (hpsd k).norm_le_of_norm_apply_self_le hdiag
    exact ⟨fun i₁ i₂ ↦ hM (Sum.inl i₁) (Sum.inl i₂),
      fun j₁ j₂ ↦ hM (Sum.inr j₁) (Sum.inr j₂)⟩
  let B₁ : Set (Matrix m m 𝕜) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall 0 C
  let B₂ : Set (Matrix n n 𝕜) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall 0 C
  have hcomp : IsCompact (B₁ ×ˢ B₂) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 C).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 C)
  have hmem (k : ℕ) : (H₁ k, H₂ k) ∈ B₁ ×ˢ B₂ :=
    ⟨fun i₁ _ i₂ _ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hentry_bound k).1 i₁ i₂,
     fun j₁ _ j₂ _ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hentry_bound k).2 j₁ j₂⟩
  have hle_prin : Filter.map (fun k ↦ (H₁ k, H₂ k)) Filter.atTop ≤ Filter.principal (B₁ ×ˢ B₂) :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hmem))
  obtain ⟨⟨K₁, K₂⟩, -, hcl⟩ := hcomp.exists_clusterPt hle_prin
  have hcont_blk : Continuous fun p : Matrix m m 𝕜 × Matrix n n 𝕜 ↦
      Matrix.fromBlocks p.1 A Aᴴ p.2 := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    rcases a with i | j <;> rcases b with i' | j'
    · exact (continuous_apply i').comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply j').comp ((continuous_apply j).comp continuous_snd)
  have hcl_M : ClusterPt (Matrix.fromBlocks K₁ A Aᴴ K₂)
      (Filter.map (fun k ↦ Matrix.fromBlocks (H₁ k) A Aᴴ (H₂ k)) Filter.atTop) := by
    simpa only [Filter.map_map, Function.comp_def] using
      hcl.map hcont_blk.continuousAt Filter.tendsto_map
  have hK_psd : (Matrix.fromBlocks K₁ A Aᴴ K₂).PosSemidef := by
    have hmem_cl : Matrix.fromBlocks K₁ A Aᴴ K₂ ∈
        closure {M : Matrix (m ⊕ n) (m ⊕ n) 𝕜 | M.PosSemidef} :=
      mem_closure_iff_clusterPt.mpr (hcl_M.mono (Filter.le_principal_iff.mpr
        (Filter.eventually_map.mpr (Filter.Eventually.of_forall hpsd))))
    rwa [isClosed_setOfPred_posSemidef.closure_eq] at hmem_cl
  refine ⟨K₁, K₂, hK_psd, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont_i : Continuous fun p : Matrix m m 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (p.1 i i) :=
      RCLike.continuous_re.comp
        ((continuous_apply i).comp ((continuous_apply i).comp continuous_fst))
    have hcl_i : ClusterPt (RCLike.re (K₁ i i))
        (Filter.map (fun k ↦ RCLike.re (H₁ k i i)) Filter.atTop) := by
      simpa only [Filter.map_map, Function.comp_def] using
        hcl.map hcont_i.continuousAt Filter.tendsto_map
    have hw_i : Filter.Tendsto (fun k ↦ (v k).1 i) Filter.atTop (nhds (w.1 i)) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hw
    have hfreq1 : ∃ᶠ k in Filter.atTop, RCLike.re (K₁ i i) - ε / 2 < RCLike.re (H₁ k i i) :=
      hcl_i.frequently (Ioi_mem_nhds (by linarith))
    have hev2 : ∀ᶠ k in Filter.atTop, (v k).1 i < w.1 i + ε / 2 :=
      hw_i.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (hfreq1.and_eventually hev2).exists
    linarith [hre₁ k i]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont_j : Continuous fun p : Matrix m m 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (p.2 j j) :=
      RCLike.continuous_re.comp
        ((continuous_apply j).comp ((continuous_apply j).comp continuous_snd))
    have hcl_j : ClusterPt (RCLike.re (K₂ j j))
        (Filter.map (fun k ↦ RCLike.re (H₂ k j j)) Filter.atTop) := by
      simpa only [Filter.map_map, Function.comp_def] using
        hcl.map hcont_j.continuousAt Filter.tendsto_map
    have hw_j : Filter.Tendsto (fun k ↦ (v k).2 j) Filter.atTop (nhds (w.2 j)) :=
      ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hw
    have hfreq1 : ∃ᶠ k in Filter.atTop, RCLike.re (K₂ j j) - ε / 2 < RCLike.re (H₂ k j j) :=
      hcl_j.frequently (Ioi_mem_nhds (by linarith))
    have hev2 : ∀ᶠ k in Filter.atTop, (v k).2 j < w.2 j + ε / 2 :=
      hw_j.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (hfreq1.and_eventually hev2).exists
    linarith [hre₂ k j]

private lemma sdpDiagSet_sep_coords_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜)
    (f : StrongDual ℝ ((m → ℝ) × (n → ℝ))) (u : ℝ)
    (hfu_gt : ∀ w ∈ sdpDiagSet A, u < f w) :
    (∀ i : m, 0 ≤ f (Pi.single i 1, 0)) ∧ (∀ j : n, 0 ≤ f (0, Pi.single j 1)) := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hbase : ((fun i ↦ RCLike.re ((A * Aᴴ) i i)), (fun _ : n ↦ (1 : ℝ))) ∈ sdpDiagSet A :=
    ⟨(1 : 𝕜) • (A * Aᴴ), (1 : 𝕜) • (1 : Matrix n n 𝕜),
      by simpa using posSemidef_fromBlocks_smul_inv_mul_conjTranspose A zero_lt_one,
      fun i ↦ by simp, fun j ↦ by simp⟩
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · by_contra! hneg
    let x₀ : m → ℝ := fun k ↦ RCLike.re ((A * Aᴴ) k k)
    let y₀ : n → ℝ := fun _ ↦ 1
    let t : ℝ := max 0 ((u - f (x₀, y₀)) / f (Pi.single i 1, 0)) + 1
    have ht_nonneg : 0 ≤ t := by positivity
    have hmem : (x₀ + t • Pi.single i (1 : ℝ), y₀) ∈ sdpDiagSet A := by
      obtain ⟨H₁, H₂, hpsd, h₁, h₂⟩ := hbase
      refine ⟨H₁, H₂, hpsd, fun k ↦ (h₁ k).trans ?_, h₂⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₀]
      exact le_add_of_nonneg_right
        (mul_nonneg ht_nonneg (by by_cases h : k = i <;> simp [h]))
    have hlt := hfu_gt _ hmem
    have hf_val :
        f (x₀ + t • Pi.single i (1 : ℝ), y₀) = f (x₀, y₀) + t * f (Pi.single i 1, 0) := by
      have : (x₀ + t • Pi.single i (1 : ℝ), y₀) =
          (x₀, y₀) + t • (Pi.single i (1 : ℝ), (0 : n → ℝ)) := by ext k <;> simp
      rw [this, map_add, map_smul, smul_eq_mul]
    have ht_gt : (u - f (x₀, y₀)) / f (Pi.single i 1, 0) < t := by
      linarith [le_max_right 0 ((u - f (x₀, y₀)) / f (Pi.single i 1, 0))]
    have hprod_lt : t * f (Pi.single i 1, 0) < u - f (x₀, y₀) :=
      (div_lt_iff_of_neg hneg).mp ht_gt
    linarith
  · by_contra! hneg
    let x₀ : m → ℝ := fun k ↦ RCLike.re ((A * Aᴴ) k k)
    let y₀ : n → ℝ := fun _ ↦ 1
    let t : ℝ := max 0 ((u - f (x₀, y₀)) / f (0, Pi.single j 1)) + 1
    have ht_nonneg : 0 ≤ t := by positivity
    have hmem : (x₀, y₀ + t • Pi.single j (1 : ℝ)) ∈ sdpDiagSet A := by
      obtain ⟨H₁, H₂, hpsd, h₁, h₂⟩ := hbase
      refine ⟨H₁, H₂, hpsd, h₁, fun k ↦ (h₂ k).trans ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀]
      exact le_add_of_nonneg_right
        (mul_nonneg ht_nonneg (by by_cases h : k = j <;> simp [h]))
    have hlt := hfu_gt _ hmem
    have hf_val :
        f (x₀, y₀ + t • Pi.single j (1 : ℝ)) = f (x₀, y₀) + t * f (0, Pi.single j 1) := by
      have : (x₀, y₀ + t • Pi.single j (1 : ℝ)) =
          (x₀, y₀) + t • ((0 : m → ℝ), Pi.single j (1 : ℝ)) := by ext k <;> simp
      rw [this, map_add, map_smul, smul_eq_mul]
    have ht_gt : (u - f (x₀, y₀)) / f (0, Pi.single j 1) < t := by
      linarith [le_max_right 0 ((u - f (x₀, y₀)) / f (0, Pi.single j 1))]
    have hprod_lt : t * f (0, Pi.single j 1) < u - f (x₀, y₀) :=
      (div_lt_iff_of_neg hneg).mp ht_gt
    linarith

private lemma sdpDiagSet_sep_sums_pos {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜)
    (f : StrongDual ℝ ((m → ℝ) × (n → ℝ))) (u : ℝ) (hu_pos : 0 < u)
    (hfu_gt : ∀ w ∈ sdpDiagSet A, u < f w)
    (hp_nonneg : ∀ i : m, 0 ≤ f (Pi.single i 1, 0))
    (hq_nonneg : ∀ j : n, 0 ≤ f (0, Pi.single j 1))
    (hf_eq : ∀ x y, f (x, y) = ∑ i, x i * f (Pi.single i 1, 0) + ∑ j, y j * f (0, Pi.single j 1)) :
    (0 < ∑ i : m, f (Pi.single i 1, 0)) ∧ (0 < ∑ j : n, f (0, Pi.single j 1)) := by
  let S₁ : ℝ := ∑ i, f (Pi.single i 1, 0)
  let S₂ : ℝ := ∑ j, f (0, Pi.single j 1)
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ hp_nonneg i
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun j _ ↦ hq_nonneg j
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hS₁0 : S₁ = 0 := le_antisymm hle hS₁_nonneg
    have hp0 : ∀ i, f (Pi.single i 1, 0) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hp_nonneg k)).mp hS₁0 i (Finset.mem_univ i)
    let ε : ℝ := u / (2 * (S₂ + 1))
    have hε : 0 < ε := by positivity
    have hmem : ((fun i ↦ ε⁻¹ * RCLike.re ((A * Aᴴ) i i)), (fun _ : n ↦ ε)) ∈ sdpDiagSet A :=
      ⟨(ε⁻¹ : 𝕜) • (A * Aᴴ), (ε : 𝕜) • (1 : Matrix n n 𝕜),
        posSemidef_fromBlocks_smul_inv_mul_conjTranspose A hε,
        fun i ↦ by rw [Matrix.smul_apply, smul_eq_mul, ← RCLike.ofReal_inv, re_ofReal_mul],
        fun j ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, re_ofReal_mul, Matrix.one_apply_eq,
            RCLike.one_re, mul_one]⟩
    have hlt := hfu_gt _ hmem
    rw [hf_eq] at hlt
    simp only [hp0, mul_zero, Finset.sum_const_zero, zero_add] at hlt
    have hq_eq : ∑ j : n, ε * f (0, Pi.single j 1) = ε * S₂ := by rw [← Finset.mul_sum]
    rw [hq_eq] at hlt
    have hε_le : ε * S₂ ≤ u / 2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : S₂ ≤ S₂ + 1 := by linarith
      nlinarith
    linarith
  · by_contra! hle
    have hS₂0 : S₂ = 0 := le_antisymm hle hS₂_nonneg
    have hq0 : ∀ j, f (0, Pi.single j 1) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hq_nonneg k)).mp hS₂0 j (Finset.mem_univ j)
    let ε : ℝ := u / (2 * (S₁ + 1))
    have hε : 0 < ε := by positivity
    have hmem : ((fun _ : m ↦ ε), (fun j ↦ ε⁻¹ * RCLike.re ((Aᴴ * A) j j))) ∈ sdpDiagSet A :=
      ⟨(ε : 𝕜) • (1 : Matrix m m 𝕜), (ε⁻¹ : 𝕜) • (Aᴴ * A),
        posSemidef_fromBlocks_smul_left_conjTranspose_mul A hε,
        fun i ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, re_ofReal_mul, Matrix.one_apply_eq,
            RCLike.one_re, mul_one],
        fun j ↦ by rw [Matrix.smul_apply, smul_eq_mul, ← RCLike.ofReal_inv, re_ofReal_mul]⟩
    have hlt := hfu_gt _ hmem
    rw [hf_eq] at hlt
    simp only [hq0, mul_zero, Finset.sum_const_zero, add_zero] at hlt
    have hp_eq : ∑ i : m, ε * f (Pi.single i 1, 0) = ε * S₁ := by rw [← Finset.mul_sum]
    rw [hp_eq] at hlt
    have hε_le : ε * S₁ ≤ u / 2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : S₁ ≤ S₁ + 1 := by linarith
      nlinarith
    linarith

private lemma exists_weights_sdp_lower_bound {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (hgt : 1 < A.gammaTwoNorm) :
    ∃ (p' : m → ℝ) (q' : n → ℝ) (r : ℝ),
      (∀ i, 0 ≤ p' i) ∧ (∀ j, 0 ≤ q' j) ∧ (∑ i, p' i = 1) ∧ (∑ j, q' j = 1) ∧
      0 < r ∧ 2 * r < 1 ∧
      ∀ (H₁ : Matrix m m 𝕜) (H₂ : Matrix n n 𝕜),
        (Matrix.fromBlocks H₁ A Aᴴ H₂).PosSemidef →
        1 < r * (∑ i, p' i * RCLike.re (H₁ i i) + ∑ j, q' j * RCLike.re (H₂ j j)) := by
  classical
  let ones : (m → ℝ) × (n → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)
  have hnot : ones ∉ sdpDiagSet A := by
    rintro ⟨H₁, H₂, hpsd, h₁, h₂⟩
    have hle : A.gammaTwoNorm ≤ 1 :=
      (gammaTwoNorm_le_iff_exists_posSemidef_fromBlocks A zero_le_one).mpr
        ⟨H₁, H₂, hpsd, h₁, h₂⟩
    linarith
  obtain ⟨f, u, hfu_lt, hfu_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_sdpDiagSet A) (isClosed_sdpDiagSet A) hnot
  let p : m → ℝ := fun i ↦ f (Pi.single i 1, 0)
  let q : n → ℝ := fun j ↦ f (0, Pi.single j 1)
  have hf_eq (x : m → ℝ) (y : n → ℝ) : f (x, y) = ∑ i, x i * p i + ∑ j, y j * q j := by
    have hdecomp : (x, y) =
        ∑ i : m, x i • (Pi.single i (1 : ℝ), (0 : n → ℝ)) +
          ∑ j : n, y j • ((0 : m → ℝ), Pi.single j (1 : ℝ)) := by
      ext i
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, p, q]
  obtain ⟨hp_nonneg, hq_nonneg⟩ := sdpDiagSet_sep_coords_nonneg A f u hfu_gt
  let S₁ : ℝ := ∑ i, p i
  let S₂ : ℝ := ∑ j, q j
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ hp_nonneg i
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun j _ ↦ hq_nonneg j
  have hsum_lt_u : S₁ + S₂ < u := by simpa [ones, S₁, S₂, hf_eq] using hfu_lt
  have hu_pos : 0 < u := by linarith
  obtain ⟨hS₁_pos, hS₂_pos⟩ :=
    sdpDiagSet_sep_sums_pos A f u hu_pos hfu_gt hp_nonneg hq_nonneg hf_eq
  change 0 < S₁ at hS₁_pos
  change 0 < S₂ at hS₂_pos
  let p' : m → ℝ := fun i ↦ p i / S₁
  let q' : n → ℝ := fun j ↦ q j / S₂
  let r : ℝ := Real.sqrt (S₁ * S₂) / u
  have hp'1 : ∑ i, p' i = 1 := by simp only [p', ← Finset.sum_div]; exact div_self hS₁_pos.ne'
  have hq'1 : ∑ j, q' j = 1 := by simp only [q', ← Finset.sum_div]; exact div_self hS₂_pos.ne'
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (mul_pos hS₁_pos hS₂_pos)) hu_pos
  have hamgm : 2 * Real.sqrt (S₁ * S₂) ≤ S₁ + S₂ := by
    have hsq : 0 ≤ (Real.sqrt S₁ - Real.sqrt S₂) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt S₁ ^ 2 = S₁ := Real.sq_sqrt hS₁_pos.le
    have h2 : Real.sqrt S₂ ^ 2 = S₂ := Real.sq_sqrt hS₂_pos.le
    have h12 : Real.sqrt S₁ * Real.sqrt S₂ = Real.sqrt (S₁ * S₂) :=
      (Real.sqrt_mul hS₁_pos.le S₂).symm
    linarith
  have h2r : 2 * r < 1 := by
    rw [show 2 * r = (2 * Real.sqrt (S₁ * S₂)) / u by ring, div_lt_one hu_pos]
    exact hamgm.trans_lt hsum_lt_u
  refine ⟨p', q', r, fun i ↦ div_nonneg (hp_nonneg i) hS₁_pos.le,
    fun j ↦ div_nonneg (hq_nonneg j) hS₂_pos.le, hp'1, hq'1, hr_pos, h2r, ?_⟩
  intro H₁ H₂ hpsd
  let t : ℝ := Real.sqrt (S₂ / S₁)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hS₂_pos hS₁_pos)
  have hmem : ((fun i ↦ t * RCLike.re (H₁ i i)), (fun j ↦ t⁻¹ * RCLike.re (H₂ j j))) ∈
      sdpDiagSet A :=
    ⟨t • H₁, t⁻¹ • H₂, posSemidef_fromBlocks_rescale hpsd ht,
      fun i ↦ by rw [Matrix.smul_apply, re_real_smul],
      fun j ↦ by rw [Matrix.smul_apply, re_real_smul]⟩
  have hlt := hfu_gt _ hmem
  rw [hf_eq] at hlt
  have htS₁ : t * S₁ = Real.sqrt (S₁ * S₂) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg hS₂_pos.le hS₁_pos.le), Real.sq_sqrt (by positivity)]
    field_simp [hS₁_pos.ne']
  have htS₂ : t⁻¹ * S₂ = Real.sqrt (S₁ * S₂) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hS₂_pos.le hS₁_pos.le),
      Real.sq_sqrt (by positivity)]
    field_simp [hS₂_pos.ne']
  have hsum₁ : ∑ i : m, (t * RCLike.re (H₁ i i)) * p i =
      Real.sqrt (S₁ * S₂) * ∑ i : m, p' i * RCLike.re (H₁ i i) := by
    rw [← htS₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [p']; field_simp [hS₁_pos.ne']
  have hsum₂ : ∑ j : n, (t⁻¹ * RCLike.re (H₂ j j)) * q j =
      Real.sqrt (S₁ * S₂) * ∑ j : n, q' j * RCLike.re (H₂ j j) := by
    rw [← htS₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [q']; field_simp [hS₂_pos.ne']
  rw [hsum₁, hsum₂, ← mul_add] at hlt
  have hdiv := (div_lt_div_iff_of_pos_right hu_pos).mpr hlt
  rw [div_self hu_pos.ne'] at hdiv
  simpa [r, div_mul_eq_mul_div] using hdiv

private lemma exists_partialIsometry_embed {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n 𝕜) :
    ∃ (N : ℕ) (Pm : Matrix m (Fin N) 𝕜) (Qn : Matrix (Fin N) n 𝕜),
      Pm * Pmᴴ = 1 ∧ Qnᴴ * Qn = 1 ∧ ‖Pm‖ ≤ 1 ∧ ‖Qn‖ ≤ 1 ∧
      Pm * (Pmᴴ * X * Qnᴴ) * Qn = X ∧
      Pmᴴ * Pm * (Pmᴴ * X * Qnᴴ) = Pmᴴ * X * Qnᴴ ∧
      (Pmᴴ * X * Qnᴴ) * Qn * Qnᴴ = Pmᴴ * X * Qnᴴ := by
  let N : ℕ := Fintype.card m + Fintype.card n
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Pm : Matrix m (Fin N) 𝕜 := Matrix.of fun i k ↦ if (k : ℕ) = (em i : ℕ) then 1 else 0
  let Qn : Matrix (Fin N) n 𝕜 := Matrix.of fun k j ↦ if (k : ℕ) = (en j : ℕ) then 1 else 0
  have hPm_mul : Pm * Pmᴴ = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply]
    let k₁ : Fin N := ⟨(em i₁).val, Nat.lt_of_lt_of_le (em i₁).isLt (Nat.le_add_right _ _)⟩
    rw [Finset.sum_eq_single k₁]
    · by_cases h : i₁ = i₂
      · subst h; simp [Pm, k₁]
      · have hne : (em i₁ : ℕ) ≠ (em i₂ : ℕ) := fun he ↦ h (em.injective (Fin.ext he))
        simp [Pm, k₁, h, hne]
    · intro k _ hk
      have hne : (k : ℕ) ≠ (em i₁ : ℕ) := fun he ↦ hk (Fin.ext he)
      simp [Pm, hne]
    · exact fun hk ↦ absurd (Finset.mem_univ k₁) hk
  have hQn_mul : Qnᴴ * Qn = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply]
    let k₁ : Fin N := ⟨(en j₁).val, Nat.lt_of_lt_of_le (en j₁).isLt (Nat.le_add_left _ _)⟩
    rw [Finset.sum_eq_single k₁]
    · by_cases h : j₁ = j₂
      · subst h; simp [Qn, k₁]
      · have hne : (en j₁ : ℕ) ≠ (en j₂ : ℕ) := fun he ↦ h (en.injective (Fin.ext he))
        simp [Qn, k₁, hne, h]
    · intro k _ hk
      have hne : (k : ℕ) ≠ (en j₁ : ℕ) := fun he ↦ hk (Fin.ext he)
      simp [Qn, hne]
    · exact fun hk ↦ absurd (Finset.mem_univ k₁) hk
  have hPm_norm : ‖Pm‖ ≤ 1 := by
    have hsq : ‖Pm‖ * ‖Pm‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose, ← l2_opNorm_conjTranspose_mul_self,
        conjTranspose_conjTranspose, hPm_mul]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg Pm]
  have hQn_norm : ‖Qn‖ ≤ 1 := by
    have hsq : ‖Qn‖ * ‖Qn‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hQn_mul]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg Qn]
  refine ⟨N, Pm, Qn, hPm_mul, hQn_mul, hPm_norm, hQn_norm, ?_, ?_, ?_⟩
  · calc Pm * (Pmᴴ * X * Qnᴴ) * Qn = (Pm * Pmᴴ) * X * (Qnᴴ * Qn) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hPm_mul, hQn_mul, Matrix.one_mul, Matrix.mul_one]
  · calc Pmᴴ * Pm * (Pmᴴ * X * Qnᴴ) = Pmᴴ * (Pm * Pmᴴ) * X * Qnᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Pmᴴ * X * Qnᴴ := by rw [hPm_mul, Matrix.mul_one]
  · calc (Pmᴴ * X * Qnᴴ) * Qn * Qnᴴ = Pmᴴ * X * (Qnᴴ * Qn) * Qnᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Pmᴴ * X * Qnᴴ := by rw [hQn_mul, Matrix.mul_one]

private lemma exists_svd_lift_posSemidef {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n 𝕜) :
    ∃ (W : Matrix m n 𝕜) (P₁ : Matrix m m 𝕜) (P₂ : Matrix n n 𝕜),
      ‖W‖ ≤ 1 ∧ (Matrix.fromBlocks P₁ X Xᴴ P₂).PosSemidef ∧
      P₁.trace = (Wᴴ * X).trace ∧ P₂.trace = (Wᴴ * X).trace := by
  classical
  obtain ⟨N, Pm, Qn, hPm_mul, hQn_mul, hPm_norm, hQn_norm, hPMQ, hPMX, hMXQ⟩ :=
    exists_partialIsometry_embed X
  let MX : Matrix (Fin N) (Fin N) 𝕜 := Pmᴴ * X * Qnᴴ
  obtain ⟨U, V, hMX⟩ := exists_unitary_mul_diagonal_mul_unitary MX
  let U₀ : Matrix (Fin N) (Fin N) 𝕜 := U
  let V₀ : Matrix (Fin N) (Fin N) 𝕜 := V
  let σ : Fin N → ℝ := fun k ↦ MX.toEuclideanLin.singularValues k
  let σk : Fin N → 𝕜 := fun k ↦ (σ k : 𝕜)
  have hMX' : MX = U₀ * diagonal σk * V₀ := hMX
  have hσ_nonneg (k : Fin N) : 0 ≤ σ k := MX.toEuclideanLin.singularValues_nonneg k
  have hUU : U₀ᴴ * U₀ = 1 := mem_unitaryGroup_iff'.mp U.property
  have hVV : V₀ᴴ * V₀ = 1 := mem_unitaryGroup_iff'.mp V.property
  have hVV' : V₀ * V₀ᴴ = 1 := mem_unitaryGroup_iff.mp V.property
  have hU_norm : ‖U₀‖ ≤ 1 := by
    have hsq : ‖U₀‖ * ‖U₀‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hUU]; exact l2_opNorm_one_le
    nlinarith [norm_nonneg U₀]
  have hV_norm : ‖V₀‖ ≤ 1 := by
    have hsq : ‖V₀‖ * ‖V₀‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hVV]; exact l2_opNorm_one_le
    nlinarith [norm_nonneg V₀]
  let W : Matrix m n 𝕜 := Pm * U₀ * V₀ * Qn
  have hW_norm : ‖W‖ ≤ 1 := by
    calc ‖W‖
        ≤ ‖Pm * U₀ * V₀‖ * ‖Qn‖ := l2_opNorm_mul _ _
      _ ≤ (‖Pm * U₀‖ * ‖V₀‖) * ‖Qn‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖Pm‖ * ‖U₀‖) * ‖V₀‖) * ‖Qn‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((1 * 1) * 1) * 1 := by gcongr
      _ = 1 := by ring
  let P₁ : Matrix m m 𝕜 := Pm * (U₀ * diagonal σk * U₀ᴴ) * Pmᴴ
  let P₂ : Matrix n n 𝕜 := Qnᴴ * (V₀ᴴ * diagonal σk * V₀) * Qn
  have hP_psd : (Matrix.fromBlocks P₁ X Xᴴ P₂).PosSemidef := by
    let S : Matrix (Fin N) (Fin N) 𝕜 := diagonal fun k ↦ (Real.sqrt (σ k) : 𝕜)
    have hSS : S * S = diagonal σk := by
      ext a b
      rw [diagonal_mul_diagonal]
      by_cases hab : a = b
      · subst hab; simp only [σk, diagonal_apply_eq]
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hσ_nonneg a)]
      · simp [hab]
    have hS_herm : Sᴴ = S := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [S, RCLike.star_def, RCLike.conj_ofReal]
      · simp [S, hab, Ne.symm hab]
    let C : Matrix (Fin N) (m ⊕ n) 𝕜 := Matrix.fromCols (S * U₀ᴴ * Pmᴴ) (S * V₀ * Qn)
    have hCC : Cᴴ * C = Matrix.fromBlocks P₁ X Xᴴ P₂ := by
      have h11 : (S * U₀ᴴ * Pmᴴ)ᴴ * (S * U₀ᴴ * Pmᴴ) = P₁ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS_herm]
        calc Pm * (U₀ * S) * (S * U₀ᴴ * Pmᴴ)
            = Pm * (U₀ * (S * S) * U₀ᴴ) * Pmᴴ := by simp only [Matrix.mul_assoc]
          _ = P₁ := by rw [hSS]
      have h12 : (S * U₀ᴴ * Pmᴴ)ᴴ * (S * V₀ * Qn) = X := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS_herm]
        calc Pm * (U₀ * S) * (S * V₀ * Qn)
            = Pm * (U₀ * (S * S) * V₀) * Qn := by simp only [Matrix.mul_assoc]
          _ = Pm * MX * Qn := by rw [hSS, ← hMX']
          _ = X := hPMQ
      have h21 : (S * V₀ * Qn)ᴴ * (S * U₀ᴴ * Pmᴴ) = Xᴴ := by
        simpa [conjTranspose_mul] using congrArg conjTranspose h12
      have h22 : (S * V₀ * Qn)ᴴ * (S * V₀ * Qn) = P₂ := by
        simp only [conjTranspose_mul, hS_herm]
        calc Qnᴴ * (V₀ᴴ * S) * (S * V₀ * Qn)
            = Qnᴴ * (V₀ᴴ * (S * S) * V₀) * Qn := by simp only [Matrix.mul_assoc]
          _ = P₂ := by rw [hSS]
      simp only [C, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
        h11, h12, h21, h22]
    exact hCC ▸ Matrix.posSemidef_conjTranspose_mul_self C
  have hP₁_tr : P₁.trace = (diagonal σk).trace := by
    have hkill : Pmᴴ * Pm * (U₀ * diagonal σk * U₀ᴴ) = U₀ * diagonal σk * U₀ᴴ := by
      have hUV : U₀ * diagonal σk = MX * V₀ᴴ := by
        rw [hMX', Matrix.mul_assoc, Matrix.mul_assoc, hVV', Matrix.mul_one]
      calc Pmᴴ * Pm * (U₀ * diagonal σk * U₀ᴴ)
          = (Pmᴴ * Pm * (U₀ * diagonal σk)) * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = (Pmᴴ * Pm * (MX * V₀ᴴ)) * U₀ᴴ := by rw [hUV]
        _ = ((Pmᴴ * Pm * MX) * V₀ᴴ) * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = (MX * V₀ᴴ) * U₀ᴴ := by rw [hPMX]
        _ = U₀ * diagonal σk * U₀ᴴ := by rw [← hUV]
    calc P₁.trace
        = (Pmᴴ * (Pm * (U₀ * diagonal σk * U₀ᴴ))).trace := trace_mul_comm _ _
      _ = ((Pmᴴ * Pm) * (U₀ * diagonal σk * U₀ᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (U₀ * diagonal σk * U₀ᴴ).trace := by rw [hkill]
      _ = (diagonal σk * (U₀ᴴ * U₀)).trace := by
          simpa [Matrix.mul_assoc] using trace_mul_comm U₀ (diagonal σk * U₀ᴴ)
      _ = (diagonal σk).trace := by rw [hUU, Matrix.mul_one]
  have hP₂_tr : P₂.trace = (diagonal σk).trace := by
    have hkill : (V₀ᴴ * diagonal σk * V₀) * (Qn * Qnᴴ) = V₀ᴴ * diagonal σk * V₀ := by
      have hUV : diagonal σk * V₀ = U₀ᴴ * MX := by
        rw [hMX', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      calc (V₀ᴴ * diagonal σk * V₀) * (Qn * Qnᴴ)
          = V₀ᴴ * (diagonal σk * V₀ * Qn * Qnᴴ) := by simp only [Matrix.mul_assoc]
        _ = V₀ᴴ * ((U₀ᴴ * MX) * Qn * Qnᴴ) := by rw [hUV]
        _ = V₀ᴴ * (U₀ᴴ * (MX * Qn * Qnᴴ)) := by simp only [Matrix.mul_assoc]
        _ = V₀ᴴ * (U₀ᴴ * MX) := by rw [hMXQ]
        _ = V₀ᴴ * diagonal σk * V₀ := by rw [← hUV, Matrix.mul_assoc]
    calc P₂.trace
        = ((V₀ᴴ * diagonal σk * V₀) * (Qn * Qnᴴ)).trace := by
          simpa [P₂, Matrix.mul_assoc] using
            trace_mul_comm Qnᴴ ((V₀ᴴ * diagonal σk * V₀) * Qn)
      _ = (V₀ᴴ * diagonal σk * V₀).trace := by rw [hkill]
      _ = (diagonal σk * (V₀ * V₀ᴴ)).trace := by
          simpa [Matrix.mul_assoc] using trace_mul_comm V₀ᴴ (diagonal σk * V₀)
      _ = (diagonal σk).trace := by rw [hVV', Matrix.mul_one]
  have hWX_tr : (Wᴴ * X).trace = (diagonal σk).trace := by
    have hX : X = Pm * MX * Qn := hPMQ.symm
    have hPMX' : Pmᴴ * Pm * MX = MX := hPMX
    have hMXQ' : MX * Qn * Qnᴴ = MX := hMXQ
    calc (Wᴴ * X).trace
        = (Qnᴴ * V₀ᴴ * U₀ᴴ * (Pmᴴ * Pm * MX) * Qn).trace := by
          conv_lhs => rw [hX]
          simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = (Qnᴴ * (V₀ᴴ * U₀ᴴ * MX * Qn)).trace := by
          rw [hPMX']; simp only [Matrix.mul_assoc]
      _ = ((V₀ᴴ * U₀ᴴ * MX * Qn) * Qnᴴ).trace := trace_mul_comm Qnᴴ (V₀ᴴ * U₀ᴴ * MX * Qn)
      _ = (V₀ᴴ * U₀ᴴ * (MX * Qn * Qnᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (V₀ᴴ * U₀ᴴ * MX).trace := by rw [hMXQ']
      _ = (V₀ᴴ * (U₀ᴴ * U₀) * diagonal σk * V₀).trace := by
          rw [hMX']; simp only [Matrix.mul_assoc]
      _ = (V₀ᴴ * diagonal σk * V₀).trace := by rw [hUU, Matrix.mul_one]
      _ = (diagonal σk * (V₀ * V₀ᴴ)).trace := by
          simpa [Matrix.mul_assoc] using trace_mul_comm V₀ᴴ (diagonal σk * V₀)
      _ = (diagonal σk).trace := by rw [hVV', Matrix.mul_one]
  exact ⟨W, P₁, P₂, hW_norm, hP_psd, hP₁_tr.trans hWX_tr.symm, hP₂_tr.trans hWX_tr.symm⟩

private lemma sum_weighted_re_diag_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (P E : Matrix ι ι 𝕜) (hP : P.PosSemidef)
    (hE : ∀ i, p i ≠ 0 → E i i = 0) (δ : ℝ) :
    let D : Matrix ι ι 𝕜 := diagonal fun i ↦ if p i = 0 then 0 else ((Real.sqrt (p i))⁻¹ : 𝕜)
    ∑ i, p i * RCLike.re ((D * P * D + (δ⁻¹ : 𝕜) • E + (δ : 𝕜) • 1) i i) ≤
      RCLike.re P.trace + (∑ i, p i) * δ := by
  intro D
  have hterm (i : ι) :
      p i * RCLike.re ((D * P * D + (δ⁻¹ : 𝕜) • E + (δ : 𝕜) • 1) i i) ≤
        RCLike.re (P i i) + p i * δ := by
    have hre : RCLike.re ((D * P * D + (δ⁻¹ : 𝕜) • E + (δ : 𝕜) • 1) i i) =
        RCLike.re ((D * P * D) i i) + δ⁻¹ * RCLike.re (E i i) + δ := by
      simp only [Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, ← RCLike.ofReal_inv, re_ofReal_mul, mul_one, RCLike.ofReal_re]
    rw [hre]
    by_cases hpi : p i = 0
    · have hP_nonneg : 0 ≤ RCLike.re (P i i) :=
        (RCLike.nonneg_iff.mp (by simpa using hP.diag_nonneg (i := i))).1
      simpa [hpi] using hP_nonneg
    · have hD_term : p i * RCLike.re ((D * P * D) i i) = RCLike.re (P i i) := by
        have hmul : (D * P * D) i i =
            (((Real.sqrt (p i))⁻¹ * (Real.sqrt (p i))⁻¹ : ℝ) : 𝕜) * P i i := by
          simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, hpi, ↓reduceIte]
          rw [mul_assoc, mul_comm (P i i), ← mul_assoc, ← RCLike.ofReal_inv,
            ← RCLike.ofReal_mul]
        rw [hmul, re_ofReal_mul, ← mul_assoc]
        have hsq : p i * ((Real.sqrt (p i))⁻¹ * (Real.sqrt (p i))⁻¹) = 1 := by
          have hpi_pos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
          rw [← mul_inv, Real.mul_self_sqrt (hp i), mul_inv_cancel₀ hpi_pos.ne']
        rw [hsq, one_mul]
      rw [mul_add, mul_add, hD_term, hE i hpi, map_zero, mul_zero, mul_zero, add_zero]
  calc ∑ i, p i * RCLike.re ((D * P * D + (δ⁻¹ : 𝕜) • E + (δ : 𝕜) • 1) i i)
      ≤ ∑ i, (RCLike.re (P i i) + p i * δ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i, RCLike.re (P i i)) + (∑ i, p i) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = RCLike.re P.trace + (∑ i, p i) * δ := by simp [Matrix.trace]

private lemma exists_svd_sdp_certificate {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) (p' : m → ℝ) (q' : n → ℝ)
    (hp : ∀ i, 0 ≤ p' i) (hq : ∀ j, 0 ≤ q' j) :
    ∃ W : Matrix m n 𝕜, ‖W‖ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (H₁ : Matrix m m 𝕜) (H₂ : Matrix n n 𝕜),
        (Matrix.fromBlocks H₁ A Aᴴ H₂).PosSemidef ∧
        ∑ i, p' i * RCLike.re (H₁ i i) + ∑ j, q' j * RCLike.re (H₂ j j) ≤
          2 * RCLike.re
            ((Wᴴ * (Matrix.diagonal (fun i ↦ (Real.sqrt (p' i) : 𝕜)) * A *
              Matrix.diagonal (fun j ↦ (Real.sqrt (q' j) : 𝕜)))).trace) +
            (∑ i, p' i + ∑ j, q' j) * δ := by
  let α : m → ℝ := fun i ↦ Real.sqrt (p' i)
  let β : n → ℝ := fun j ↦ Real.sqrt (q' j)
  let X : Matrix m n 𝕜 :=
    Matrix.diagonal (fun i ↦ (α i : 𝕜)) * A * Matrix.diagonal (fun j ↦ (β j : 𝕜))
  obtain ⟨W, P₁, P₂, hW_norm, hP_psd, hP₁_tr, hP₂_tr⟩ := exists_svd_lift_posSemidef X
  refine ⟨W, hW_norm, fun δ hδ ↦ ?_⟩
  let Dm : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ if p' i = 0 then 0 else ((α i)⁻¹ : 𝕜)
  let Dn : Matrix n n 𝕜 := Matrix.diagonal fun j ↦ if q' j = 0 then 0 else ((β j)⁻¹ : 𝕜)
  let A_supp : Matrix m n 𝕜 := Dm * X * Dn
  let A_r : Matrix m n 𝕜 := Matrix.of fun i j ↦ if p' i = 0 then A i j else 0
  let A_c : Matrix m n 𝕜 := Matrix.of fun i j ↦ if p' i ≠ 0 ∧ q' j = 0 then A i j else 0
  have hA_split : A_supp + A_r + A_c = A := by
    ext i j
    have hAs : A_supp i j = if p' i = 0 ∨ q' j = 0 then 0 else A i j := by
      simp only [A_supp, X, Dm, Dn, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hpi : p' i = 0
      · simp [hpi]
      · by_cases hqj : q' j = 0
        · simp [hpi, hqj]
        · have hα : (α i : 𝕜) ≠ 0 :=
            RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (hp i) (Ne.symm hpi))).ne'
          have hβ : (β j : 𝕜) ≠ 0 :=
            RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (hq j) (Ne.symm hqj))).ne'
          simp only [hpi, hqj, or_self, ↓reduceIte]
          calc ((α i)⁻¹ : 𝕜) * ((α i : 𝕜) * A i j * (β j : 𝕜)) * ((β j)⁻¹ : 𝕜)
              = (((α i)⁻¹ : 𝕜) * (α i : 𝕜)) * A i j * ((β j : 𝕜) * ((β j)⁻¹ : 𝕜)) := by ring
            _ = 1 * A i j * 1 := by rw [inv_mul_cancel₀ hα, mul_inv_cancel₀ hβ]
            _ = A i j := by ring
    simp only [Matrix.add_apply, hAs, A_r, A_c, Matrix.of_apply]
    by_cases hpi : p' i = 0 <;> by_cases hqj : q' j = 0 <;> simp [hpi, hqj]
  have hsupp_psd :
      (Matrix.fromBlocks (Dm * P₁ * Dm) A_supp A_suppᴴ (Dn * P₂ * Dn)).PosSemidef := by
    let D : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := Matrix.fromBlocks Dm 0 0 Dn
    have hDm : Dmᴴ = Dm := by
      ext i₁ i₂
      by_cases hi : i₁ = i₂
      · subst hi; by_cases hpi : p' i₁ = 0 <;> simp [Dm, hpi, RCLike.star_def, RCLike.conj_ofReal]
      · simp [Dm, hi, Ne.symm hi]
    have hDn : Dnᴴ = Dn := by
      ext j₁ j₂
      by_cases hj : j₁ = j₂
      · subst hj; by_cases hqj : q' j₁ = 0 <;> simp [Dn, hqj, RCLike.star_def, RCLike.conj_ofReal]
      · simp [Dn, hj, Ne.symm hj]
    have hD : D * Matrix.fromBlocks P₁ X Xᴴ P₂ * Dᴴ =
        Matrix.fromBlocks (Dm * P₁ * Dm) A_supp A_suppᴴ (Dn * P₂ * Dn) := by
      have hAs' : (Dn * Xᴴ * Dm) = A_suppᴴ := by
        simp [A_supp, conjTranspose_mul, hDm, hDn, Matrix.mul_assoc]
      simp only [D, fromBlocks_conjTranspose, hDm, hDn, conjTranspose_zero, fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, A_supp, hAs']
    exact hD ▸ hP_psd.mul_mul_conjTranspose_same D
  let H₁ : Matrix m m 𝕜 := Dm * P₁ * Dm + (δ⁻¹ : 𝕜) • (A_r * A_rᴴ) + (δ : 𝕜) • 1
  let H₂ : Matrix n n 𝕜 := Dn * P₂ * Dn + (δ : 𝕜) • 1 + (δ⁻¹ : 𝕜) • (A_cᴴ * A_c)
  refine ⟨H₁, H₂, ?_, ?_⟩
  · have hA_split_conj : A_suppᴴ + A_rᴴ + A_cᴴ = Aᴴ := by
      rw [← conjTranspose_add, ← conjTranspose_add, hA_split]
    have hsum : Matrix.fromBlocks H₁ A Aᴴ H₂ =
        Matrix.fromBlocks (Dm * P₁ * Dm) A_supp A_suppᴴ (Dn * P₂ * Dn) +
          Matrix.fromBlocks ((δ⁻¹ : 𝕜) • (A_r * A_rᴴ)) A_r A_rᴴ ((δ : 𝕜) • 1) +
          Matrix.fromBlocks ((δ : 𝕜) • 1) A_c A_cᴴ ((δ⁻¹ : 𝕜) • (A_cᴴ * A_c)) := by
      simp only [fromBlocks_add, H₁, H₂, hA_split, hA_split_conj]
    rw [hsum]
    exact (hsupp_psd.add (posSemidef_fromBlocks_smul_inv_mul_conjTranspose A_r hδ)).add
      (posSemidef_fromBlocks_smul_left_conjTranspose_mul A_c hδ)
  · have h1_le : ∑ i, p' i * RCLike.re (H₁ i i) ≤ RCLike.re P₁.trace + (∑ i, p' i) * δ :=
      sum_weighted_re_diag_le p' hp P₁ (A_r * A_rᴴ) hP_psd.toBlocks₁₁ (fun i hpi ↦ by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [A_r, hpi]) δ
    have h2_le : ∑ j, q' j * RCLike.re (H₂ j j) ≤ RCLike.re P₂.trace + (∑ j, q' j) * δ := by
      have hH₂ : H₂ = (diagonal fun j ↦ if q' j = 0 then 0 else ((Real.sqrt (q' j))⁻¹ : 𝕜)) *
          P₂ * (diagonal fun j ↦ if q' j = 0 then 0 else ((Real.sqrt (q' j))⁻¹ : 𝕜)) +
          (δ⁻¹ : 𝕜) • (A_cᴴ * A_c) + (δ : 𝕜) • 1 := add_right_comm _ _ _
      rw [hH₂]
      exact sum_weighted_re_diag_le q' hq P₂ (A_cᴴ * A_c) hP_psd.toBlocks₂₂ (fun j hqj ↦ by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun i _ ↦ by simp [A_c, hqj]) δ
    calc ∑ i, p' i * RCLike.re (H₁ i i) + ∑ j, q' j * RCLike.re (H₂ j j)
        ≤ (RCLike.re P₁.trace + (∑ i, p' i) * δ) + (RCLike.re P₂.trace + (∑ j, q' j) * δ) :=
          add_le_add h1_le h2_le
      _ = 2 * RCLike.re ((Wᴴ * X).trace) + (∑ i, p' i + ∑ j, q' j) * δ := by
          rw [hP₁_tr, hP₂_tr]; ring

private lemma gammaTwoNorm_le_one_of_schurMultiplierNorm_le_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (hA : A.schurMultiplierNorm ≤ 1) :
    A.gammaTwoNorm ≤ 1 := by
  classical
  by_contra! hgt
  obtain ⟨p', q', r, hp, hq, hp1, hq1, hr_pos, h2r, hsdp⟩ :=
    exists_weights_sdp_lower_bound A hgt
  obtain ⟨W, hW_norm, hcert⟩ := exists_svd_sdp_certificate A p' q' hp hq
  let α : m → ℝ := fun i ↦ Real.sqrt (p' i)
  let β : n → ℝ := fun j ↦ Real.sqrt (q' j)
  let X : Matrix m n 𝕜 :=
    Matrix.diagonal (fun i ↦ (α i : 𝕜)) * A * Matrix.diagonal (fun j ↦ (β j : 𝕜))
  have htr_le : RCLike.re (Wᴴ * X).trace ≤ 1 := by
    let u : EuclideanSpace 𝕜 m := WithLp.toLp 2 fun i ↦ (α i : 𝕜)
    let v : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ (β j : 𝕜)
    have hu_norm : ‖u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : m, ‖u.ofLp i‖ ^ 2 = ∑ i : m, p' i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u, RCLike.norm_ofReal, sq_abs]
        exact Real.sq_sqrt (hp i)
      rw [hsum, hp1, one_pow]
    have hv_norm : ‖v‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : n, ‖v.ofLp j‖ ^ 2 = ∑ j : n, q' j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [v, RCLike.norm_ofReal, sq_abs]
        exact Real.sq_sqrt (hq j)
      rw [hsum, hq1, one_pow]
    have htr_eq : (Wᴴ * X).trace = ⟪u, (A ⊙ W.map star).toEuclideanLin v⟫_𝕜 := by
      have hX_entry (i : m) (j : n) : X i j = (α i : 𝕜) * A i j * (β j : 𝕜) := by
        simp [X, mul_assoc]
      have hLHS : (Wᴴ * X).trace =
          ∑ i : m, ∑ j : n, (α i : 𝕜) * A i j * star (W i j) * (β j : 𝕜) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, hX_entry]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hRHS : ⟪u, (A ⊙ W.map star).toEuclideanLin v⟫_𝕜 =
          ∑ i : m, ∑ j : n, (α i : 𝕜) * A i j * star (W i j) * (β j : 𝕜) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct,
          hadamard_apply, map_apply, u, v, RCLike.conj_ofReal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      exact hLHS.trans hRHS.symm
    have hW_star : ‖W.map star‖ ≤ 1 := (l2_opNorm_map_star W).le.trans hW_norm
    calc RCLike.re (Wᴴ * X).trace
        ≤ ‖(Wᴴ * X).trace‖ := RCLike.re_le_norm _
      _ = ‖⟪u, (A ⊙ W.map star).toEuclideanLin v⟫_𝕜‖ := by rw [htr_eq]
      _ ≤ ‖u‖ * ‖(A ⊙ W.map star).toEuclideanLin v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A ⊙ W.map star‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((A ⊙ W.map star).l2_opNorm_mulVec v) (norm_nonneg _)
      _ ≤ 1 * (A.schurMultiplierNorm * 1) := by
          rw [hu_norm, hv_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (l2_opNorm_hadamard_le_schurMultiplierNorm hW_star)
              zero_le_one) zero_le_one
      _ ≤ 1 := by linarith
  let δ : ℝ := (1 - 2 * r) / (4 * r)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨H₁, H₂, hpsd, hbound⟩ := hcert δ hδ
  have hlt := hsdp H₁ H₂ hpsd
  have hle' : r * (∑ i, p' i * RCLike.re (H₁ i i) + ∑ j, q' j * RCLike.re (H₂ j j)) ≤
      r * (2 * RCLike.re (Wᴴ * X).trace + 2 * δ) := by
    refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
    simpa [hp1, hq1, show (1 : ℝ) + 1 = 2 by norm_num] using hbound
  have h1_lt : 1 < 2 * r * RCLike.re (Wᴴ * X).trace + 2 * r * δ := by linarith
  have h2rδ : 2 * r * δ = (1 - 2 * r) / 2 := by
    dsimp [δ]; field_simp [hr_pos.ne']; norm_num
  have hle_2r : 2 * r * RCLike.re (Wᴴ * X).trace ≤ 2 * r := by
    simpa using mul_le_mul_of_nonneg_left htr_le (by positivity : 0 ≤ 2 * r)
  linarith

/-- **Lower half of Grothendieck's factorization identity**: for every matrix `A : Matrix m n 𝕜`
over `[RCLike 𝕜]`, `A.gammaTwoNorm ≤ A.schurMultiplierNorm`. -/
theorem gammaTwoNorm_le_schurMultiplierNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : A.gammaTwoNorm ≤ A.schurMultiplierNorm := by
  by_cases hA : A = 0
  · simp [hA]
  · have hpos : 0 < A.schurMultiplierNorm :=
      lt_of_le_of_ne A.schurMultiplierNorm_nonneg
        (Ne.symm (mt A.schurMultiplierNorm_eq_zero_iff.mp hA))
    let c : 𝕜 := ((A.schurMultiplierNorm⁻¹ : ℝ) : 𝕜)
    have hc_norm : ‖c‖ = A.schurMultiplierNorm⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos)]
    have hcA_schur : (c • A).schurMultiplierNorm ≤ 1 := by
      rw [schurMultiplierNorm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
    have hcA_gamma := gammaTwoNorm_le_one_of_schurMultiplierNorm_le_one (c • A) hcA_schur
    rw [gammaTwoNorm_smul, hc_norm, inv_mul_le_iff₀ hpos, mul_one] at hcA_gamma
    exact hcA_gamma

end LowerBound

/-! ### Grothendieck's Identity and Corollaries -/

section Corollaries

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Grothendieck's factorization identity**: for any finite rectangular matrix
`A : Matrix m n 𝕜` over `[RCLike 𝕜]`, the Schur multiplier norm equals the $\gamma_2$ factorization
norm: `A.schurMultiplierNorm = A.gammaTwoNorm`. -/
theorem schurMultiplierNorm_eq_gammaTwoNorm (A : Matrix m n 𝕜) :
    A.schurMultiplierNorm = A.gammaTwoNorm :=
  le_antisymm (schurMultiplierNorm_le_gammaTwoNorm A) (gammaTwoNorm_le_schurMultiplierNorm A)

/-- **Semidefinite programming characterization of the Schur multiplier norm**: for `0 ≤ c`,
`A.schurMultiplierNorm ≤ c` if and only if there exist `D₁ : Matrix m m 𝕜` and
`D₂ : Matrix n n 𝕜` with `(Matrix.fromBlocks D₁ A Aᴴ D₂).PosSemidef`,
`∀ i, RCLike.re (D₁ i i) ≤ c`, and `∀ j, RCLike.re (D₂ j j) ≤ c`. -/
theorem schurMultiplierNorm_le_iff_exists_posSemidef_fromBlocks (A : Matrix m n 𝕜) {c : ℝ}
    (hc : 0 ≤ c) :
    A.schurMultiplierNorm ≤ c ↔
      ∃ (D₁ : Matrix m m 𝕜) (D₂ : Matrix n n 𝕜),
        (Matrix.fromBlocks D₁ A Aᴴ D₂).PosSemidef ∧
          (∀ i, RCLike.re (D₁ i i) ≤ c) ∧ (∀ j, RCLike.re (D₂ j j) ≤ c) := by
  rw [schurMultiplierNorm_eq_gammaTwoNorm, gammaTwoNorm_le_iff_exists_posSemidef_fromBlocks A hc]

end Corollaries

section Witnesses

private lemma schurMultiplierNorm_livshitsCorner_le (𝕜 : Type*) [RCLike 𝕜] :
    (!![(1 : 𝕜), 0; 1, 1]).schurMultiplierNorm ≤ 2 / Real.sqrt 3 := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 0; 1, 1]
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr h3_pos
  let u : Fin 2 → EuclideanSpace 𝕜 (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![((1 / 2 : ℝ) : 𝕜), ((Real.sqrt 3 / 2 : ℝ) : 𝕜)]]
  let v : Fin 2 → EuclideanSpace 𝕜 (Fin 2) :=
    ![WithLp.toLp 2 ![1, ((1 / Real.sqrt 3 : ℝ) : 𝕜)],
      WithLp.toLp 2 ![0, ((2 / Real.sqrt 3 : ℝ) : 𝕜)]]
  have hinner : ∀ i j : Fin 2, A i j = ⟪u i, v j⟫_𝕜 := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp [A, u, v, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
    · simp [A, u, v, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
    · simp only [A, u, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, RCLike.conj_ofReal]
      have hreal : (1 : ℝ) * (1 / 2) + (1 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by
        field_simp [hs3_pos.ne']; norm_num
      calc (1 : 𝕜) = ((1 : ℝ) : 𝕜) := by norm_num
        _ = ((1 : ℝ) * (1 / 2) + (1 / Real.sqrt 3) * (Real.sqrt 3 / 2) : ℝ) := by rw [hreal]
        _ = _ := by push_cast; rfl
    · simp only [A, u, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, RCLike.conj_ofReal]
      have hreal : (0 : ℝ) * (1 / 2) + (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by
        field_simp [hs3_pos.ne']; norm_num
      calc (1 : 𝕜) = ((1 : ℝ) : 𝕜) := by norm_num
        _ = ((0 : ℝ) * (1 / 2) + (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) : ℝ) := by rw [hreal]
        _ = _ := by push_cast; rfl
  have hu : ∀ i : Fin 2, ‖u i‖ ≤ 1 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]; simp [u]
    · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]
      simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_toLp,
        RCLike.norm_ofReal, sq_abs]
      rw [div_pow, div_pow, Real.sq_sqrt h3_pos.le]; norm_num
  have hv : ∀ j : Fin 2, ‖v j‖ ≤ 2 / Real.sqrt 3 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt h3_pos.le]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, norm_one,
        one_pow, RCLike.norm_ofReal, sq_abs]
      rw [div_pow, Real.sq_sqrt h3_pos.le]; norm_num
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt h3_pos.le]
      simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_toLp, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        RCLike.norm_ofReal, sq_abs]
      rw [div_pow, Real.sq_sqrt h3_pos.le]
  have hγ := gammaTwoNorm_le_of_inner_eq zero_le_one (by positivity) hinner hu hv
  rw [one_mul] at hγ
  exact (schurMultiplierNorm_le_gammaTwoNorm A).trans hγ

private lemma le_schurMultiplierNorm_livshitsCorner (𝕜 : Type*) [RCLike 𝕜] :
    2 / Real.sqrt 3 ≤ (!![(1 : 𝕜), 0; 1, 1]).schurMultiplierNorm := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 0; 1, 1]
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr h3_pos
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt h3_pos.le
  let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
    ((1 / Real.sqrt 3 : ℝ) : 𝕜) • !![((Real.sqrt 2 : ℝ) : 𝕜), 1; 1, -((Real.sqrt 2 : ℝ) : 𝕜)]
  have hB_orth : Bᴴ * B = 1 := by
    ext i j; revert i j
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [B, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul, map_one,
        RCLike.conj_ofReal, Matrix.one_apply_eq]
      have hreal : (1 / Real.sqrt 3 * Real.sqrt 2) * (1 / Real.sqrt 3 * Real.sqrt 2) +
          (1 / Real.sqrt 3 * 1) * (1 / Real.sqrt 3 * 1) = 1 := by
        field_simp [hs3_pos.ne']
        linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs3_sq]
      calc ((1 / Real.sqrt 3 : ℝ) : 𝕜) * (Real.sqrt 2 : 𝕜) *
            (((1 / Real.sqrt 3 : ℝ) : 𝕜) * (Real.sqrt 2 : 𝕜)) +
            ((1 / Real.sqrt 3 : ℝ) : 𝕜) * 1 * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * 1)
          = (((1 / Real.sqrt 3 * Real.sqrt 2) * (1 / Real.sqrt 3 * Real.sqrt 2) +
              (1 / Real.sqrt 3 * 1) * (1 / Real.sqrt 3 * 1) : ℝ) : 𝕜) := by push_cast; ring
        _ = 1 := by rw [hreal, RCLike.ofReal_one]
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [B, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul, map_one,
        RCLike.conj_ofReal, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [B, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul, map_one, map_neg,
        RCLike.conj_ofReal, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [B, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul, map_one, map_neg,
        RCLike.conj_ofReal, Matrix.one_apply_eq]
      have hreal : (1 / Real.sqrt 3 * 1) * (1 / Real.sqrt 3 * 1) +
          (1 / Real.sqrt 3 * -Real.sqrt 2) * (1 / Real.sqrt 3 * -Real.sqrt 2) = 1 := by
        field_simp [hs3_pos.ne']
        linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs3_sq]
      calc ((1 / Real.sqrt 3 : ℝ) : 𝕜) * 1 * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * 1) +
            ((1 / Real.sqrt 3 : ℝ) : 𝕜) * -(Real.sqrt 2 : 𝕜) *
              (((1 / Real.sqrt 3 : ℝ) : 𝕜) * -(Real.sqrt 2 : 𝕜))
          = (((1 / Real.sqrt 3 * 1) * (1 / Real.sqrt 3 * 1) +
              (1 / Real.sqrt 3 * -Real.sqrt 2) * (1 / Real.sqrt 3 * -Real.sqrt 2) : ℝ) : 𝕜) := by
            push_cast; ring
        _ = 1 := by rw [hreal, RCLike.ofReal_one]
  have hB_le : ‖B‖ ≤ 1 := by
    have hsq : ‖B‖ * ‖B‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hB_orth]; exact l2_opNorm_one_le
    nlinarith [norm_nonneg B]
  let x : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : 𝕜), -1]
  have hx_sq : ‖x‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hABx_sq : ‖(A ⊙ B).toEuclideanLin x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, A, B, x, hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, WithLp.ofLp_toLp]
    have h0 : (1 : 𝕜) * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜)) *
        ((Real.sqrt 2 : ℝ) : 𝕜) + (0 : 𝕜) * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * 1) * (-1 : 𝕜) =
        ((2 / Real.sqrt 3 : ℝ) : 𝕜) := by
      have hreal : 1 * (1 / Real.sqrt 3 * Real.sqrt 2) * Real.sqrt 2 +
          0 * (1 / Real.sqrt 3 * 1) * (-1) = 2 / Real.sqrt 3 := by
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [hs3_pos.ne']; linarith
      calc (1 : 𝕜) * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜)) *
            ((Real.sqrt 2 : ℝ) : 𝕜) + (0 : 𝕜) * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * 1) * (-1 : 𝕜)
          = ((1 * (1 / Real.sqrt 3 * Real.sqrt 2) * Real.sqrt 2 +
              0 * (1 / Real.sqrt 3 * 1) * (-1) : ℝ) : 𝕜) := by push_cast; ring
        _ = ((2 / Real.sqrt 3 : ℝ) : 𝕜) := by rw [hreal]
    have h1 : (1 : 𝕜) * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * 1) * ((Real.sqrt 2 : ℝ) : 𝕜) +
        (1 : 𝕜) * (((1 / Real.sqrt 3 : ℝ) : 𝕜) * (-((Real.sqrt 2 : ℝ) : 𝕜))) * (-1 : 𝕜) =
        ((2 * Real.sqrt 2 / Real.sqrt 3 : ℝ) : 𝕜) := by push_cast; ring
    rw [h0, h1, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs, div_pow, div_pow,
      Real.sq_sqrt h3_pos.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h_op : 2 / Real.sqrt 3 ≤ ‖A ⊙ B‖ := by
    have hx_pos : 0 < ‖x‖ := by
      by_contra! hle'
      have hx0 : ‖x‖ = 0 := le_antisymm hle' (norm_nonneg x)
      linarith [show ‖x‖ ^ 2 = 0 by rw [hx0]; ring]
    have hsq : (2 / Real.sqrt 3 * ‖x‖) ^ 2 ≤ ‖(A ⊙ B).toEuclideanLin x‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt h3_pos.le, hx_sq, hABx_sq]; norm_num
    have hmul : 2 / Real.sqrt 3 * ‖x‖ ≤ ‖(A ⊙ B).toEuclideanLin x‖ :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
    exact le_of_mul_le_mul_right (hmul.trans ((A ⊙ B).l2_opNorm_mulVec x)) hx_pos
  exact h_op.trans (l2_opNorm_hadamard_le_schurMultiplierNorm hB_le)

/-- Exact evaluation of the $2 \times 2$ lower-triangular all-ones matrix (Livshits corner matrix):
`(!![(1 : 𝕜), 0; 1, 1]).schurMultiplierNorm = 2 / Real.sqrt 3`. -/
theorem schurMultiplierNorm_livshitsCorner (𝕜 : Type*) [RCLike 𝕜] :
    (!![(1 : 𝕜), 0; 1, 1]).schurMultiplierNorm = 2 / Real.sqrt 3 :=
  le_antisymm (schurMultiplierNorm_livshitsCorner_le 𝕜) (le_schurMultiplierNorm_livshitsCorner 𝕜)

/-- Positive `[Nontrivial]` witness for Grothendieck's identity and the SDP characterization: on
any nontrivial finite index set `n` (`|n| ≥ 2`), the all-ones matrix `J = Matrix.of (1 : n → n → 𝕜)`
satisfies `0 < J.schurMultiplierNorm = 1 < ‖J‖` and admits the explicit PSD block certificate
`D₁ = D₂ = J`. -/
theorem schurMultiplierNorm_le_one_posSemidef_witness (𝕜 n : Type*) [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Nontrivial n] :
    0 < (Matrix.of (1 : n → n → 𝕜)).schurMultiplierNorm ∧
      (Matrix.of (1 : n → n → 𝕜)).schurMultiplierNorm = 1 ∧
      (Matrix.of (1 : n → n → 𝕜)).schurMultiplierNorm < ‖Matrix.of (1 : n → n → 𝕜)‖ ∧
      (Matrix.fromBlocks (Matrix.of (1 : n → n → 𝕜)) (Matrix.of (1 : n → n → 𝕜))
        (Matrix.of (1 : n → n → 𝕜))ᴴ (Matrix.of (1 : n → n → 𝕜))).PosSemidef := by
  have hγ := gammaTwoNorm_of_one_lt_l2_opNorm 𝕜 n
  have heq : (Matrix.of (1 : n → n → 𝕜)).schurMultiplierNorm =
      (Matrix.of (1 : n → n → 𝕜)).gammaTwoNorm :=
    schurMultiplierNorm_eq_gammaTwoNorm _
  refine ⟨heq ▸ hγ.1, heq ▸ hγ.2.1, ?_, hγ.2.2.2.2⟩
  rw [heq]
  exact hγ.2.2.1.trans hγ.2.2.2.1

/-- Negative `[Nontrivial]` witness: on arbitrary nontrivial finite carriers `m` and `n`, there
exists `A : Matrix m n 𝕜` with every entry of norm at most `1` such that
`¬ A.schurMultiplierNorm ≤ 1` (and no `D₁, D₂` satisfy the `c = 1` SDP condition of
`schurMultiplierNorm_le_iff_exists_posSemidef_fromBlocks`). -/
theorem not_schurMultiplierNorm_le_one_nontrivial (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] [Nontrivial m] [Nontrivial n] :
    ∃ A : Matrix m n 𝕜, (∀ i j, ‖A i j‖ ≤ 1) ∧ ¬ A.schurMultiplierNorm ≤ 1 ∧
      ¬ ∃ (D₁ : Matrix m m 𝕜) (D₂ : Matrix n n 𝕜),
        (Matrix.fromBlocks D₁ A Aᴴ D₂).PosSemidef ∧
          (∀ i, RCLike.re (D₁ i i) ≤ 1) ∧ (∀ j, RCLike.re (D₂ j j) ≤ 1) := by
  obtain ⟨A, hA_entry, hA_gamma, hA_sdp⟩ := not_gammaTwoNorm_le_one_nontrivial 𝕜 m n
  exact ⟨A, hA_entry, by rwa [schurMultiplierNorm_eq_gammaTwoNorm A], hA_sdp⟩

end Witnesses

end

end Matrix
