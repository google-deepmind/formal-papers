/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.Basic
public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevPoly

/-!
# Chebyshev and Liu–Morse Accelerated Matrix Gossip Protocols

Consensus spectral decomposition and Euclidean operator-norm contraction bounds for two-step
polynomial accelerated gossip matrix protocols on symmetric balanced consensus matrices over
arbitrary finite index types `ι : Type*`:

1. **Consensus spectral decomposition**:
   for any balanced consensus matrix `W` and polynomial `P ∈ ℝ[X]`,
   `aeval W P = consensusProjMatrix ι * aeval (W - J) P + P(1) • J` with
   `J = Matrix.completeConsensus ι`, so `P(1) = 1` preserves `Matrix.IsBalancedConsensus`; when `W`
   is symmetric, `‖toEuclideanCLM (aeval W P - J)‖ ≤ max_i |P(λ_i(W - J))|`, and when `W` is
   positive semidefinite every eigenvalue of `W - J` is nonnegative.
2. **Liu–Morse momentum gossip (`Matrix.liuMorseMatrix`)**:
   the second-order matrix recurrence `M_{t+1} = (1 + η) W M_t - η M_{t-1}` with `M_{-1} = M_0 = 1`,
   realized as `aeval W (Polynomial.liuMorsePoly η t)`, preserving `IsBalancedConsensus` and
   symmetry, and achieving `‖toEuclideanCLM (M_t - J)‖ ≤ ((1 - √η) * t + 2) * (√η)^t`,
   `‖toEuclideanCLM (M_T - J)‖^2 ≤ 1 / 2` for `T ≥ 2 / √(1 - √ρ_W)`, and
   `‖toEuclideanCLM (M_T - J)‖^2 ≤ ε` for any `0 < ε` and
   `T ≥ max (2 / √(1 - √ρ_W)) (log (4 / ε) / √(1 - √ρ_W))` on symmetric PSD `W`.
3. **Chebyshev first-kind gossip (`Matrix.chebyshevGossipMatrix`)**:
   the rescaled Chebyshev matrix polynomial `aeval W (Polynomial.chebyshevGossipPoly r t)` and its
   three-term consensus recursion, preserving `IsBalancedConsensus` and symmetry and satisfying
   `‖toEuclideanCLM (M_t^{Cheb} - J)‖ ≤ 2 * (1 - √(1 - √ρ_W))^t` as well as target-accuracy
   bounds `≤ 1 / 2` and `≤ ε` (`0 < ε`) for every symmetric balanced consensus matrix `W`
   (including matrices with negative eigenvalues).
4. **Non-degenerate witnesses and negative sharpness**:
   `Matrix.psdGossipFin2` demonstrating strict contraction under `liuMorseMatrix`, alongside
   `Matrix.nearBipartiteGossipFin2` demonstrating that non-PSD symmetric balanced matrices can
   amplify (`‖M_1 - J‖ > 1`) under the stationary Liu–Morse protocol while contracting strictly
   under `chebyshevGossipMatrix`.
5. **Kronecker-lifted vector dynamics on `PiLp 2 (fun _ : ι ↦ E)`**:
   the two-step vector state recurrence `Matrix.accGossipState` realizes
   `kronIdMap (liuMorseMatrix W η k) Y` over any real inner product space `E`, transferring
   consensus-mean invariance and both Liu–Morse (exact and pure geometric) and first-kind
   Chebyshev operator-norm bounds directly to `L²(ι; E)` disagreement contraction.

## Main definitions

* `Matrix.liuMorseMatrix`: second-order Liu–Morse accelerated gossip matrix sequence.
* `Matrix.chebyshevGossipMatrix`: first-kind Chebyshev accelerated gossip matrix sequence.
* `Matrix.accGossipState`: two-step accelerated gossip state sequence on `PiLp 2 (fun _ : ι ↦ E)`.
* `Matrix.psdGossipFin2`: `2 × 2` symmetric PSD balanced consensus matrix witness.

## Main results

* `Matrix.aeval_eq_consensusProj_mul_aeval_sub_add`, `Matrix.IsBalancedConsensus.aeval_of_eval_one`,
  `Matrix.isSymm_aeval`, `Matrix.abs_eigenvalue_le_l2OpNorm`,
  `Matrix.eigenvalue_nonneg_of_posSemidef_sub_completeConsensus`,
  `Matrix.l2OpNorm_aeval_le_of_isHermitian`, `Matrix.l2OpNorm_aeval_sub_completeConsensus_le`.
* `Matrix.liuMorseMatrix_zero`, `Matrix.liuMorseMatrix_one`, `Matrix.liuMorseMatrix_add_two`,
  `Matrix.liuMorseMatrix_eq_aeval`, `Matrix.IsBalancedConsensus.liuMorseMatrix`,
  `Matrix.isSymm_liuMorseMatrix`, `Matrix.l2OpNorm_liuMorseMatrix_sub_completeConsensus_le`,
  `Matrix.l2OpNorm_liuMorseMatrix_sub_completeConsensus_le_geometric`,
  `Matrix.l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_half`,
  `Matrix.l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_of_eps`.
* `Matrix.chebyshevGossipMatrix_eq_aeval`, `Matrix.chebyshevGossipMatrix_zero`,
  `Matrix.chebyshevGossipMatrix_one`, `Matrix.chebyshevGossipMatrix_add_two`,
  `Matrix.IsBalancedConsensus.chebyshevGossipMatrix`, `Matrix.isSymm_chebyshevGossipMatrix`,
  `Matrix.l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le`,
  `Matrix.l2OpNorm_sq_chebyshevGossipMatrix_sub_completeConsensus_le_half`,
  `Matrix.l2OpNorm_sq_chebyshevGossipMatrix_sub_completeConsensus_le_of_eps`.
* `Matrix.accGossipState_zero`, `Matrix.accGossipState_succ`,
  `Matrix.accGossipState_snd_eq_kronIdMap_liuMorseMatrix`,
  `Matrix.kronIdMap_completeConsensus_liuMorseMatrix`,
  `Matrix.kronIdMap_completeConsensus_chebyshevGossipMatrix`,
  `Matrix.norm_kronIdMap_liuMorseMatrix_sub_completeConsensus_le`,
  `Matrix.norm_kronIdMap_liuMorseMatrix_sub_completeConsensus_le_geometric`,
  `Matrix.norm_kronIdMap_chebyshevGossipMatrix_sub_completeConsensus_le`.
* `Matrix.psdGossipFin2_def`, `Matrix.psdGossipFin2_apply`, `Matrix.posSemidef_psdGossipFin2`,
  `Matrix.isBalancedConsensus_psdGossipFin2`, `Matrix.l2OpNorm_liuMorseMatrix_psdGossipFin2_one`,
  `Matrix.one_lt_l2OpNorm_liuMorseMatrix_nearBipartiteGossipFin2_one`,
  `Matrix.l2OpNorm_chebyshevGossipMatrix_nearBipartiteGossipFin2_one`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* N. Loizou and P. Richtárik, "Revisiting Randomized Gossip Algorithms: General Framework,
  Convergence Rates and Novel Block and Accelerated Protocols," *IEEE Trans. Inform. Theory*
  67(12):8300–8324, 2021, `doi:10.1109/tit.2021.3113285`.
* N. Loizou and P. Richtárik, "Accelerated Gossip via Stochastic Heavy Ball Method," *Allerton
  Conference on Communication, Control, and Computing*, 2018,
  `doi:10.1109/allerton.2018.8636082`.
* Yan Huang, Jinming Xu, Jiming Chen, Karl Henrik Johansson, *An Optimistic Gradient Tracking
  Method for Distributed Minimax Optimization*, arXiv:2508.21431 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

open Polynomial
open scoped BigOperators InnerProductSpace

/-! ### 1. Polynomial Consensus Algebra and Spectral Operator-Norm Bounds -/

section ConsensusSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma consensusProj_mul_sub_completeConsensus {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) :
    consensusProjMatrix ι * (W - completeConsensus ι) = W - completeConsensus ι := by
  rw [consensusProjMatrix_eq_one_sub_completeConsensus, sub_mul, one_mul, mul_sub,
    hW.completeConsensus_mul, completeConsensus_mul_self, sub_self, sub_zero]

private lemma sub_completeConsensus_mul_consensusProj {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) :
    (W - completeConsensus ι) * consensusProjMatrix ι = W - completeConsensus ι := by
  rw [consensusProjMatrix_eq_one_sub_completeConsensus, mul_sub, mul_one, sub_mul,
    hW.mul_completeConsensus, completeConsensus_mul_self, sub_self, sub_zero]

private lemma commute_consensusProj_aeval_sub {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (R : ℝ[X]) :
    consensusProjMatrix ι * Polynomial.aeval (W - completeConsensus ι) R =
      Polynomial.aeval (W - completeConsensus ι) R * consensusProjMatrix ι := by
  have hcomm : Commute (consensusProjMatrix ι) (W - completeConsensus ι) :=
    (consensusProj_mul_sub_completeConsensus hW).trans
      (sub_completeConsensus_mul_consensusProj hW).symm
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, (hcomm.pow_right n).eq]

private lemma aeval_sub_completeConsensus_algHom_aux {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) :
    ∀ P : ℝ[X], Polynomial.aeval W P =
      consensusProjMatrix ι * Polynomial.aeval (W - completeConsensus ι) P +
        (P.eval 1) • completeConsensus ι := by
  let J := completeConsensus ι
  let Pproj := consensusProjMatrix ι
  let f₁ : ℝ[X] →ₐ[ℝ] Matrix ι ι ℝ := Polynomial.aeval W
  let f₂ : ℝ[X] →ₐ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun P ↦ Pproj * Polynomial.aeval (W - J) P + (P.eval 1) • J
      map_one' := by
        simp [Pproj, J, consensusProjMatrix_eq_one_sub_completeConsensus]
      map_mul' := fun P Q ↦ by
        have hPA : ∀ R : ℝ[X], Pproj * Polynomial.aeval (W - J) R =
            Polynomial.aeval (W - J) R * Pproj := commute_consensusProj_aeval_sub hW
        have h_mul_J : ∀ R : ℝ[X], Polynomial.aeval (W - J) R * J = (R.eval 0) • J := fun R ↦ by
          induction R using Polynomial.induction_on' with
          | add R₁ R₂ ih₁ ih₂ => simp [add_mul, add_smul, ih₁, ih₂]
          | monomial n a =>
            have hWJ : (W - J) * J = 0 := by simp [J, sub_mul, hW.mul_completeConsensus]
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, eval_mul, eval_C,
              eval_pow, eval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
            rcases n with _ | n
            · simp
            · simp [pow_succ, Matrix.mul_assoc, hWJ]
        have hPJ : Pproj * J = 0 := consensusProjMatrix_mul_completeConsensus
        have hJP : J * Pproj = 0 := completeConsensus_mul_consensusProjMatrix
        simp only [map_mul, eval_mul]
        calc Pproj * (Polynomial.aeval (W - J) P * Polynomial.aeval (W - J) Q) +
              (P.eval 1 * Q.eval 1) • J
            = (Pproj * Pproj) * (Polynomial.aeval (W - J) P * Polynomial.aeval (W - J) Q) +
                (P.eval 1 * Q.eval 1) • (J * J) := by
              rw [consensusProjMatrix_mul_self, completeConsensus_mul_self]
          _ = (Pproj * Polynomial.aeval (W - J) P) * (Pproj * Polynomial.aeval (W - J) Q) +
                ((P.eval 1) • J) * ((Q.eval 1) • J) := by
              congr 1
              · calc (Pproj * Pproj) * (Polynomial.aeval (W - J) P * Polynomial.aeval (W - J) Q)
                    = Pproj * (Pproj * Polynomial.aeval (W - J) P) *
                        Polynomial.aeval (W - J) Q := by simp only [Matrix.mul_assoc]
                  _ = Pproj * (Polynomial.aeval (W - J) P * Pproj) *
                        Polynomial.aeval (W - J) Q := by rw [hPA P]
                  _ = (Pproj * Polynomial.aeval (W - J) P) *
                        (Pproj * Polynomial.aeval (W - J) Q) := by simp only [Matrix.mul_assoc]
              · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = (Pproj * Polynomial.aeval (W - J) P + (P.eval 1) • J) *
                (Pproj * Polynomial.aeval (W - J) Q + (Q.eval 1) • J) := by
              rw [add_mul, mul_add, mul_add]
              have h1 : ((P.eval 1) • J) * (Pproj * Polynomial.aeval (W - J) Q) = 0 := by
                rw [Matrix.smul_mul, ← Matrix.mul_assoc, hJP, zero_mul, smul_zero]
              have h2 : (Pproj * Polynomial.aeval (W - J) P) * ((Q.eval 1) • J) = 0 := by
                rw [Matrix.mul_smul, Matrix.mul_assoc, h_mul_J P, Matrix.mul_smul, hPJ,
                  smul_zero, smul_zero]
              rw [h1, h2, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun P Q ↦ by simp [mul_add, add_smul]; abel
      commutes' := fun a ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, eval_smul, eval_one,
          smul_eq_mul, mul_one, Matrix.mul_smul, Pproj, J,
          consensusProjMatrix_eq_one_sub_completeConsensus, smul_sub, sub_add_cancel] }
  have heq : f₁ = f₂ := Polynomial.algHom_ext (by
    simp only [f₁, f₂, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, aeval_X,
      eval_X, one_smul, Pproj, J]
    rw [consensusProj_mul_sub_completeConsensus hW, sub_add_cancel])
  intro P
  exact AlgHom.congr_fun heq P

/-- Polynomial decomposition for balanced consensus matrices:
`aeval W P = consensusProjMatrix ι * aeval (W - J) P + (P.eval 1) • J`. -/
theorem aeval_eq_consensusProj_mul_aeval_sub_add {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (P : ℝ[X]) :
    Polynomial.aeval W P =
      consensusProjMatrix ι * Polynomial.aeval (W - completeConsensus ι) P +
        (P.eval 1) • completeConsensus ι :=
  aeval_sub_completeConsensus_algHom_aux hW P

/-- Any polynomial `P` with `P.eval 1 = 1` preserves `Matrix.IsBalancedConsensus`. -/
theorem IsBalancedConsensus.aeval_of_eval_one {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    {P : ℝ[X]} (hP1 : P.eval 1 = 1) : (Polynomial.aeval W P).IsBalancedConsensus := by
  rw [aeval_eq_consensusProj_mul_aeval_sub_add hW P, hP1, one_smul, isBalancedConsensus_iff_sum]
  set M := consensusProjMatrix ι * Polynomial.aeval (W - Matrix.completeConsensus ι) P
  have hcol_M : ∀ j, ∑ i, M i j = 0 := fun j ↦ by
    have hsum : ∑ i, M i j = ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1)) := by
      simp [dotProduct]
    rw [hsum]
    dsimp [M]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_consensusProjMatrix,
      consensusProjMatrix_mulVec_const, zero_dotProduct]
  have hrow_M : ∀ i, ∑ j, M i j = 0 := fun i ↦ by
    have hmul : M *ᵥ (fun _ ↦ 1) = 0 := by
      dsimp [M]
      rw [commute_consensusProj_aeval_sub hW P, ← mulVec_mulVec,
        consensusProjMatrix_mulVec_const, mulVec_zero]
    simpa [mulVec, dotProduct] using congrFun hmul i
  constructor
  · intro i
    simp only [Matrix.add_apply, Finset.sum_add_distrib, hrow_M i, zero_add,
      completeConsensus_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ι _ ⟨i⟩)
    exact mul_inv_cancel₀ hne
  · intro j
    simp only [Matrix.add_apply, Finset.sum_add_distrib, hcol_M j, zero_add,
      completeConsensus_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ι _ ⟨j⟩)
    exact mul_inv_cancel₀ hne

/-- Polynomials in a symmetric real matrix are symmetric. -/
theorem isSymm_aeval {W : Matrix ι ι ℝ} (hW : W.IsSymm) (P : ℝ[X]) :
    (Polynomial.aeval W P).IsSymm := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, IsSymm, transpose_add, ih₁, ih₂]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, IsSymm, transpose_smul,
      transpose_pow, hW]

/-- Every eigenvalue `μ` of a Hermitian matrix `A` satisfies `|μ| ≤ ‖toEuclideanCLM A‖`. -/
theorem abs_eigenvalue_le_l2OpNorm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    |hA.eigenvalues i| ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ := by
  let v := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hmul : toEuclideanCLM (n := ι) (𝕜 := ℝ) A v = hA.eigenvalues i • v := by
    apply WithLp.ofLp_injective
    simpa [ofLp_toEuclideanCLM, v] using hA.mulVec_eigenvectorBasis i
  have hle := (toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm v
  simp only [hmul, norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at hle
  exact hle

/-- If `W` is balanced consensus and positive semidefinite, every eigenvalue of `W - J` is
nonnegative. -/
theorem eigenvalue_nonneg_of_posSemidef_sub_completeConsensus {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef) (i : ι) :
    0 ≤ ((hPSD.isHermitian.sub isHermitian_completeConsensus).eigenvalues i) := by
  set A := W - completeConsensus ι
  set hA := hPSD.isHermitian.sub isHermitian_completeConsensus
  set μ := hA.eigenvalues i
  set v : ι → ℝ := ⇑(hA.eigenvectorBasis i)
  have heig : A *ᵥ v = μ • v := hA.mulVec_eigenvectorBasis i
  have h1A : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    have hAT : Aᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
      rw [transpose_sub, transpose_completeConsensus, sub_mulVec, completeConsensus_mulVec_const]
      have hWT : Wᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := hW.transpose.mulVec_one
      rw [hWT, sub_self]
    rw [hAT, zero_dotProduct]
  have hv1 : (fun _ ↦ (1 : ℝ)) ⬝ᵥ v = 0 ∨ μ = 0 := by
    rw [heig, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h1A
    exact h1A.symm
  rcases hv1 with hv0 | hμ0
  · have hJv : completeConsensus ι *ᵥ v = 0 := by
      ext j
      rw [completeConsensus_mulVec_apply]
      have hsum : ∑ k, v k = 0 := by simpa [dotProduct] using hv0
      simp [hsum]
    have hvv_one : v ⬝ᵥ v = 1 := by
      have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simpa [v, dotProduct, sq] using h1
    have hquad : μ = v ⬝ᵥ (W *ᵥ v) := by
      calc μ = μ * (v ⬝ᵥ v) := by rw [hvv_one, mul_one]
        _ = v ⬝ᵥ (μ • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = v ⬝ᵥ (A *ᵥ v) := by rw [heig]
        _ = v ⬝ᵥ (W *ᵥ v - completeConsensus ι *ᵥ v) := by dsimp [A]; rw [sub_mulVec]
        _ = v ⬝ᵥ (W *ᵥ v) := by rw [hJv, sub_zero]
    rw [hquad]
    simpa [star_trivial] using hPSD.dotProduct_mulVec_nonneg v
  · rw [hμ0]

/-- Spectral operator-norm bound for `Polynomial.aeval A P` on any Hermitian matrix `A` when
`|P(λ_i)| ≤ B` on every eigenvalue of `A`. -/
theorem l2OpNorm_aeval_le_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {P : ℝ[X]}
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i, |P.eval (hA.eigenvalues i)| ≤ B) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (Polynomial.aeval A P)‖ ≤ B := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hus : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  let φ : ℝ[X] →ₐ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun Q ↦ U * diagonal (fun i ↦ Q.eval (hA.eigenvalues i)) * star U
      map_one' := by
        simp only [eval_one, diagonal_one, Matrix.mul_one, hus]
      map_mul' := fun Q₁ Q₂ ↦ by
        simp only [eval_mul]
        calc U * diagonal (fun i ↦ Q₁.eval (hA.eigenvalues i) * Q₂.eval (hA.eigenvalues i)) *
              star U
            = U * (diagonal (fun i ↦ Q₁.eval (hA.eigenvalues i)) *
                diagonal (fun i ↦ Q₂.eval (hA.eigenvalues i))) * star U := by
              rw [diagonal_mul_diagonal]
          _ = (U * diagonal (fun i ↦ Q₁.eval (hA.eigenvalues i)) * star U) *
                (U * diagonal (fun i ↦ Q₂.eval (hA.eigenvalues i)) * star U) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (star U) U, hsu, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun Q₁ Q₂ ↦ by
        simp only [eval_add, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]
      commutes' := fun a ↦ by
        have hfun : (fun i ↦ (algebraMap ℝ ℝ[X] a).eval (hA.eigenvalues i)) = fun _ ↦ a := by
          ext i; simp [Polynomial.algebraMap_eq]
        have hdiag : diagonal (fun _ : ι ↦ a) = a • (1 : Matrix ι ι ℝ) := by
          rw [← diagonal_one, ← diagonal_smul]; simp [Pi.smul_def]
        rw [hfun, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus,
          Algebra.algebraMap_eq_smul_one] }
  have hφ : Polynomial.aeval A P = φ P := by
    have heq : Polynomial.aeval A = φ := Polynomial.algHom_ext (by
      simp only [aeval_X, φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        eval_X]
      exact hspec)
    exact AlgHom.congr_fun heq P
  set M := Polynomial.aeval A P
  have hM_spec : M = U * diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * star U := hφ
  have hM_symm : M.IsSymm := isSymm_aeval hA.isSymm P
  have hMM : B ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M =
      U * diagonal (fun i ↦ B ^ 2 - (P.eval (hA.eigenvalues i)) ^ 2) * star U := by
    rw [hM_symm, hM_spec]
    have hMsq : (U * diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * star U) *
        (U * diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * star U) =
        U * diagonal (fun i ↦ (P.eval (hA.eigenvalues i)) ^ 2) * star U := by
      calc (U * diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * star U) *
            (U * diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * star U)
          = U * diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * (star U * U) *
              diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ P.eval (hA.eigenvalues i)) *
              diagonal (fun i ↦ P.eval (hA.eigenvalues i))) * star U := by
            simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
        _ = U * diagonal (fun i ↦ (P.eval (hA.eigenvalues i)) ^ 2) * star U := by
            rw [diagonal_mul_diagonal]; simp [sq]
    have hdiag : B ^ 2 • (1 : Matrix ι ι ℝ) = U * diagonal (fun _ ↦ B ^ 2) * star U := by
      calc B ^ 2 • (1 : Matrix ι ι ℝ) = U * (B ^ 2 • (1 : Matrix ι ι ℝ)) * star U := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus]
        _ = U * diagonal (fun _ ↦ B ^ 2) * star U := by
            simp [← diagonal_one, ← diagonal_smul, Pi.smul_def]
    rw [hMsq, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hPSD : (B ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M).PosSemidef := by
    rw [hMM]
    refine (IsUnit.posSemidef_star_right_conjugate_iff (U := U) Unitary.isUnit_coe).mpr ?_
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (diagonal_transpose _)) fun v ↦ ?_
    simp only [star_trivial, dotProduct, mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hsq : v i * ((B ^ 2 - (P.eval (hA.eigenvalues i)) ^ 2) * v i) =
        (B ^ 2 - (P.eval (hA.eigenvalues i)) ^ 2) * (v i) ^ 2 := by ring
    rw [hsq]
    have hle : (P.eval (hA.eigenvalues i)) ^ 2 ≤ B ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB i) 2
    exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun u ↦ ?_
  have hnorm : ‖kronIdMap (E := ℝ) M (WithLp.toLp 2 fun i ↦ u.ofLp i)‖ ≤
      B * ‖WithLp.toLp 2 fun i ↦ u.ofLp i‖ :=
    norm_kronIdMap_le_of_mul_transpose hB0 hPSD _
  have hEq : kronIdMap (E := ℝ) M (WithLp.toLp 2 fun i ↦ u.ofLp i) =
      toEuclideanCLM (n := ι) (𝕜 := ℝ) M u := by
    ext i
    simp [kronIdMap_apply, ofLp_toEuclideanCLM, mulVec, dotProduct, mul_comm]
  rw [hEq] at hnorm
  simpa using hnorm

/-- Consensus-disagreement spectral norm bound for any polynomial `P` with `P.eval 1 = 1` applied
to a symmetric balanced consensus matrix `W`. -/
theorem l2OpNorm_aeval_sub_completeConsensus_le {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (hSym : W.IsSymm) {P : ℝ[X]} (hP1 : P.eval 1 = 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i,
      |P.eval ((isHermitian_iff_isSymm.mpr
          (hSym.sub (isSymm_completeConsensus ι))).eigenvalues i)| ≤ B) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (Polynomial.aeval W P - completeConsensus ι)‖ ≤ B := by
  rw [aeval_eq_consensusProj_mul_aeval_sub_add hW P, hP1, one_smul, add_sub_cancel_right]
  have hmul : toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (consensusProjMatrix ι * Polynomial.aeval (W - completeConsensus ι) P) =
      (toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)).comp
        (toEuclideanCLM (n := ι) (𝕜 := ℝ) (Polynomial.aeval (W - completeConsensus ι) P)) :=
    map_mul (toEuclideanCLM (n := ι) (𝕜 := ℝ)) _ _
  rw [hmul]
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι))
    (toEuclideanCLM (n := ι) (𝕜 := ℝ) (Polynomial.aeval (W - completeConsensus ι) P))
  have h2 := l2OpNorm_aeval_le_of_isHermitian
    (isHermitian_iff_isSymm.mpr (hSym.sub (isSymm_completeConsensus ι))) hB0 hB
  calc ‖(toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)).comp
          (toEuclideanCLM (n := ι) (𝕜 := ℝ) (Polynomial.aeval (W - completeConsensus ι) P))‖
      ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)‖ *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (Polynomial.aeval (W - completeConsensus ι) P)‖ := h1
    _ ≤ 1 * B := mul_le_mul l2OpNorm_consensusProjMatrix_le_one h2 (norm_nonneg _) zero_le_one
    _ = B := one_mul B

end ConsensusSpectral

/-! ### 2. Liu–Morse and Chebyshev Matrix Gossip Protocols -/

section MatrixProtocols

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Liu–Morse two-step accelerated consensus weight matrix `M_t` generated by `M_{-1} = M_0 = 1`
and `M_{t+1} = (1 + η) W M_t - η M_{t-1}`. -/
@[expose]
noncomputable def liuMorseMatrix (W : Matrix ι ι ℝ) (η : ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | 1 => (1 + η) • W - η • 1
  | n + 2 => (1 + η) • (W * liuMorseMatrix W η (n + 1)) - η • liuMorseMatrix W η n

/-- Base case `liuMorseMatrix W η 0 = 1`. -/
@[simp] theorem liuMorseMatrix_zero (W : Matrix ι ι ℝ) (η : ℝ) :
    liuMorseMatrix W η 0 = 1 := rfl

/-- First-step case `liuMorseMatrix W η 1 = (1 + η) • W - η • 1`. -/
@[simp] theorem liuMorseMatrix_one (W : Matrix ι ι ℝ) (η : ℝ) :
    liuMorseMatrix W η 1 = (1 + η) • W - η • 1 := rfl

/-- Three-term recurrence for `Matrix.liuMorseMatrix`. -/
theorem liuMorseMatrix_add_two (W : Matrix ι ι ℝ) (η : ℝ) (n : ℕ) :
    liuMorseMatrix W η (n + 2) =
      (1 + η) • (W * liuMorseMatrix W η (n + 1)) - η • liuMorseMatrix W η n := rfl

/-- Polynomial characterization `liuMorseMatrix W η t = aeval W (Polynomial.liuMorsePoly η t)`. -/
theorem liuMorseMatrix_eq_aeval (W : Matrix ι ι ℝ) (η : ℝ) (t : ℕ) :
    liuMorseMatrix W η t = Polynomial.aeval W (liuMorsePoly η t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | n
    · simp
    · simp [Algebra.algebraMap_eq_smul_one]
    · rw [liuMorseMatrix_add_two, liuMorsePoly_add_two, map_sub, map_mul, map_mul,
        map_smul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, ih (n + 1) (by omega), ih n (by omega)]

/-- The Liu–Morse matrix preserves `Matrix.IsBalancedConsensus` for all `η` and `t`. -/
theorem IsBalancedConsensus.liuMorseMatrix {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (η : ℝ) (t : ℕ) : (Matrix.liuMorseMatrix W η t).IsBalancedConsensus := by
  rw [liuMorseMatrix_eq_aeval]
  exact hW.aeval_of_eval_one (liuMorsePoly_eval_one η t)

/-- Symmetry of `Matrix.liuMorseMatrix W η t` when `W` is symmetric. -/
theorem isSymm_liuMorseMatrix {W : Matrix ι ι ℝ} (hW : W.IsSymm) (η : ℝ) (t : ℕ) :
    (liuMorseMatrix W η t).IsSymm := by
  rw [liuMorseMatrix_eq_aeval]
  exact isSymm_aeval hW (liuMorsePoly η t)

private lemma l2OpNorm_eq_zero_sub_completeConsensus {W : Matrix ι ι ℝ}
    (hρ0 : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ = 0) :
    W = completeConsensus ι := by
  have hT0 : toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι) = 0 :=
    norm_eq_zero.mp hρ0
  have hsub0 : W - completeConsensus ι = 0 :=
    toEuclideanCLM.injective (hT0.trans (map_zero _).symm)
  exact sub_eq_zero.mp hsub0

private lemma liuMorseMatrix_eq_completeConsensus_of_zero {W : Matrix ι ι ℝ}
    (hσ0 : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ = 0) (t : ℕ) :
    liuMorseMatrix W 0 (t + 1) = completeConsensus ι := by
  have hWJ : W = completeConsensus ι := l2OpNorm_eq_zero_sub_completeConsensus hσ0
  induction t with
  | zero => simp [hWJ]
  | succ k ih =>
    rw [liuMorseMatrix_add_two, zero_smul, sub_zero, add_zero, one_smul, ih, hWJ,
      completeConsensus_mul_self]

private lemma l2OpNorm_sq_liuMorseMatrix_sub_le_of_poly_sq {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef) {T : ℕ} (hT1 : 1 ≤ T) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hpoly : 0 < ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ →
      ∀ {lam : ℝ}, 0 ≤ lam →
        lam ≤ Real.sqrt (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2) →
        |(liuMorsePoly (chebyshevGossipMomentum
            (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2)) T).eval lam| ^ 2 ≤
          B) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (liuMorseMatrix W
          (chebyshevGossipMomentum
            (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2))
          T - completeConsensus ι)‖ ^ 2 ≤ B := by
  set σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  set ρ := σ ^ 2
  set η := chebyshevGossipMomentum ρ
  have hσ_nn : 0 ≤ σ := norm_nonneg _
  rcases hσ_nn.eq_or_lt with hσ0 | hσ_pos
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hT1
    have hη0 : η = 0 := by simp [η, ρ, ← hσ0]
    rw [hη0, liuMorseMatrix_eq_completeConsensus_of_zero hσ0.symm t, sub_self, map_zero, norm_zero]
    simpa using hB0
  · have hr : Real.sqrt ρ = σ := Real.sqrt_sq hσ_nn
    have hsb_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    rw [liuMorseMatrix_eq_aeval]
    have hnorm : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (Polynomial.aeval W (liuMorsePoly η T) - completeConsensus ι)‖ ≤ Real.sqrt B := by
      refine l2OpNorm_aeval_sub_completeConsensus_le hW hPSD.isHermitian.isSymm
        (liuMorsePoly_eval_one η T) hsb_nn fun i ↦ ?_
      set hA := isHermitian_iff_isSymm.mpr
        (hPSD.isHermitian.isSymm.sub (isSymm_completeConsensus ι))
      have heig0 : 0 ≤ hA.eigenvalues i :=
        eigenvalue_nonneg_of_posSemidef_sub_completeConsensus hW hPSD i
      have heig1 : hA.eigenvalues i ≤ Real.sqrt ρ := by
        rw [hr]
        exact (le_abs_self _).trans (abs_eigenvalue_le_l2OpNorm hA i)
      have hsq : |(liuMorsePoly η T).eval (hA.eigenvalues i)| ^ 2 ≤ Real.sqrt B ^ 2 := by
        rw [Real.sq_sqrt hB0]
        exact hpoly hσ_pos heig0 heig1
      exact le_of_sq_le_sq hsq hsb_nn
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [Real.sq_sqrt hB0] at hsq

/-- Operator-norm bound for Liu–Morse gossip on symmetric PSD balanced consensus matrices:
when `ρ_W = ‖toEuclideanCLM (W - J)‖^2 < 1`, we obtain
`‖toEuclideanCLM (M_t - J)‖ ≤ ((1 - √η) * t + 2) * (√η)^t`. -/
theorem l2OpNorm_liuMorseMatrix_sub_completeConsensus_le {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1) (t : ℕ) :
    let ρ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2
    let η := chebyshevGossipMomentum ρ
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (liuMorseMatrix W η t - completeConsensus ι)‖ ≤
      ((1 - Real.sqrt η) * t + 2) * (Real.sqrt η) ^ t := by
  dsimp only
  set σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  set ρ := σ ^ 2
  set η := chebyshevGossipMomentum ρ
  have hσ_nn : 0 ≤ σ := norm_nonneg _
  rcases hσ_nn.eq_or_lt with hσ0 | hσ_pos
  · have hη0 : η = 0 := by simp [η, ρ, ← hσ0]
    rcases t with _ | t
    · simp only [liuMorseMatrix_zero, Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one]
      have hsub : (1 : Matrix ι ι ℝ) - completeConsensus ι = consensusProjMatrix ι :=
        consensusProjMatrix_eq_one_sub_completeConsensus.symm
      rw [hsub]
      exact l2OpNorm_consensusProjMatrix_le_one.trans (by norm_num)
    · rw [hη0, liuMorseMatrix_eq_completeConsensus_of_zero hσ0.symm t, sub_self, map_zero,
        norm_zero]
      simp
  · have hρ_pos : 0 < ρ := sq_pos_of_pos hσ_pos
    have hq_le : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (chebyshevGossipMomentum_lt_one hρ_lt).le
    have hB0 : 0 ≤ ((1 - Real.sqrt η) * t + 2) * (Real.sqrt η) ^ t := by positivity
    rw [liuMorseMatrix_eq_aeval]
    refine l2OpNorm_aeval_sub_completeConsensus_le hW hPSD.isHermitian.isSymm
      (liuMorsePoly_eval_one η t) hB0 fun i ↦ ?_
    set hA := isHermitian_iff_isSymm.mpr
      (hPSD.isHermitian.isSymm.sub (isSymm_completeConsensus ι))
    have heig0 : 0 ≤ hA.eigenvalues i :=
      eigenvalue_nonneg_of_posSemidef_sub_completeConsensus hW hPSD i
    have heig1 : hA.eigenvalues i ≤ Real.sqrt ρ := by
      rw [Real.sqrt_sq hσ_nn]
      exact (le_abs_self _).trans (abs_eigenvalue_le_l2OpNorm hA i)
    exact abs_liuMorsePoly_eval_le hρ_pos hρ_lt t heig0 heig1

/-- Pure geometric operator-norm bound for Liu–Morse gossip on symmetric PSD balanced consensus
matrices: `‖toEuclideanCLM (M_t - J)‖ ≤ 2 * (1 - (1 / √2) * √(1 - σ)) ^ t` where
`σ = ‖toEuclideanCLM (W - J)‖`. -/
theorem l2OpNorm_liuMorseMatrix_sub_completeConsensus_le_geometric {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1) (t : ℕ) :
    let σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (liuMorseMatrix W (chebyshevGossipMomentum (σ ^ 2)) t - completeConsensus ι)‖ ≤
      2 * (1 - (1 / Real.sqrt 2) * Real.sqrt (1 - σ)) ^ t := by
  dsimp only
  set σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  have h1 := l2OpNorm_liuMorseMatrix_sub_completeConsensus_le hW hPSD hρ_lt t
  have h2 := liuMorse_envelope_le_geometric (sq_nonneg σ) hρ_lt t
  rw [Real.sqrt_sq (norm_nonneg _)] at h2
  exact h1.trans h2

/-- Squared spectral gap bound `‖toEuclideanCLM (M_T - J)‖^2 ≤ 1 / 2` for Liu–Morse gossip on
symmetric PSD balanced consensus matrices at `T ≥ 2 / √(1 - √ρ_W)`. -/
theorem l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_half {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1) {T : ℕ}
    (hT : 2 / Real.sqrt (1 - ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖) ≤ T) :
    let ρ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (liuMorseMatrix W (chebyshevGossipMomentum ρ) T - completeConsensus ι)‖ ^ 2 ≤ 1 / 2 := by
  dsimp only
  set σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  set ρ := σ ^ 2
  have hσ_nn : 0 ≤ σ := norm_nonneg _
  have hσ1 : σ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa [ρ] using hρ_lt)
  have hT_pos : (0 : ℝ) < T := by
    have : 0 < Real.sqrt (1 - σ) := Real.sqrt_pos.mpr (by linarith)
    exact lt_of_lt_of_le (by positivity) hT
  have hT1 : 1 ≤ T := Nat.cast_pos.mp hT_pos
  refine l2OpNorm_sq_liuMorseMatrix_sub_le_of_poly_sq hW hPSD hT1 (by norm_num) ?_
  intro hσ_pos _ hlam0 hlam1
  have hρ_pos : 0 < ρ := sq_pos_of_pos hσ_pos
  have hT' : 2 / Real.sqrt (1 - Real.sqrt ρ) ≤ T := by rwa [Real.sqrt_sq hσ_nn]
  exact abs_liuMorsePoly_eval_sq_le_half hρ_pos hρ_lt hT' hlam0 hlam1

/-- Target-accuracy `≤ ε` squared spectral gap bound for Liu–Morse gossip on symmetric PSD
balanced consensus matrices when `0 < ε` and
`T ≥ max (2 / √(1 - √ρ_W)) (log (4 / ε) / √(1 - √ρ_W))`. -/
theorem l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_of_eps {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1) {ε : ℝ}
    (hε : 0 < ε) {T : ℕ}
    (hT1 : 2 / Real.sqrt (1 - ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖) ≤ T)
    (hT2 : Real.log (4 / ε) /
        Real.sqrt (1 - ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖) ≤ T) :
    let ρ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (liuMorseMatrix W (chebyshevGossipMomentum ρ) T - completeConsensus ι)‖ ^ 2 ≤ ε := by
  dsimp only
  set σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  set ρ := σ ^ 2
  have hσ_nn : 0 ≤ σ := norm_nonneg _
  have hσ1 : σ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa [ρ] using hρ_lt)
  have hT_pos : (0 : ℝ) < T := by
    have : 0 < Real.sqrt (1 - σ) := Real.sqrt_pos.mpr (by linarith)
    exact lt_of_lt_of_le (by positivity) hT1
  have hTone : 1 ≤ T := Nat.cast_pos.mp hT_pos
  refine l2OpNorm_sq_liuMorseMatrix_sub_le_of_poly_sq hW hPSD hTone hε.le ?_
  intro hσ_pos _ hlam0 hlam1
  have hρ_pos : 0 < ρ := sq_pos_of_pos hσ_pos
  have hr : Real.sqrt ρ = σ := Real.sqrt_sq hσ_nn
  exact abs_liuMorsePoly_eval_sq_le_of_eps hρ_pos hρ_lt hε (by rwa [hr]) (by rwa [hr]) hlam0 hlam1

/-- Chebyshev first-kind accelerated consensus matrix `M_t^{Cheb} = T_t(W / r) / T_t(1 / r)`. -/
@[expose]
noncomputable def chebyshevGossipMatrix (W : Matrix ι ι ℝ) (r : ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  Polynomial.aeval W (chebyshevGossipPoly r t)

/-- Definitional unfolding of `Matrix.chebyshevGossipMatrix`. -/
theorem chebyshevGossipMatrix_eq_aeval (W : Matrix ι ι ℝ) (r : ℝ) (t : ℕ) :
    chebyshevGossipMatrix W r t = Polynomial.aeval W (chebyshevGossipPoly r t) := rfl

/-- Base case `chebyshevGossipMatrix W r 0 = 1`. -/
@[simp] theorem chebyshevGossipMatrix_zero (W : Matrix ι ι ℝ) (r : ℝ) :
    chebyshevGossipMatrix W r 0 = 1 := by
  rw [chebyshevGossipMatrix_eq_aeval, chebyshevGossipPoly_zero, map_one]

/-- First-step identity `chebyshevGossipMatrix W r 1 = W`. -/
@[simp] theorem chebyshevGossipMatrix_one (W : Matrix ι ι ℝ) (r : ℝ) :
    chebyshevGossipMatrix W r 1 = W := by
  rw [chebyshevGossipMatrix_eq_aeval, chebyshevGossipPoly_one, aeval_X]

/-- Three-term consensus recurrence for `chebyshevGossipMatrix W r (t + 2)` when `0 < r < 1`. -/
theorem chebyshevGossipMatrix_add_two (W : Matrix ι ι ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (t : ℕ) :
    let c := fun k : ℕ ↦ (Chebyshev.T ℝ k).eval r⁻¹
    chebyshevGossipMatrix W r (t + 2) =
      (2 * c (t + 1) / (r * c (t + 2))) • (W * chebyshevGossipMatrix W r (t + 1)) -
        (c t / c (t + 2)) • chebyshevGossipMatrix W r t := by
  dsimp only
  rw [chebyshevGossipMatrix_eq_aeval, chebyshevGossipPoly_add_two h0 h1 t,
     map_sub, map_smul, map_smul, map_mul, aeval_X,
    ← chebyshevGossipMatrix_eq_aeval, ← chebyshevGossipMatrix_eq_aeval]

/-- `Matrix.chebyshevGossipMatrix W r t` preserves `Matrix.IsBalancedConsensus`. -/
theorem IsBalancedConsensus.chebyshevGossipMatrix {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    (Matrix.chebyshevGossipMatrix W r t).IsBalancedConsensus := by
  rw [chebyshevGossipMatrix_eq_aeval]
  exact hW.aeval_of_eval_one (chebyshevGossipPoly_eval_one hr0 hr1 t)

/-- Symmetry of `Matrix.chebyshevGossipMatrix W r t` when `W` is symmetric. -/
theorem isSymm_chebyshevGossipMatrix {W : Matrix ι ι ℝ} (hW : W.IsSymm) (r : ℝ) (t : ℕ) :
    (chebyshevGossipMatrix W r t).IsSymm := by
  rw [chebyshevGossipMatrix_eq_aeval]
  exact isSymm_aeval hW (chebyshevGossipPoly r t)

/-- Operator-norm bound for Chebyshev first-kind gossip on any symmetric balanced consensus
matrix `W`: `‖toEuclideanCLM (M_t^{Cheb} - J)‖ ≤ 2 * (1 - √(1 - √ρ_W))^t`. -/
theorem l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (chebyshevGossipMatrix W r t - completeConsensus ι)‖ ≤
      2 * (1 - Real.sqrt (1 - r)) ^ t := by
  dsimp only
  set r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hρ_lt)
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · have hWJ : W = completeConsensus ι := l2OpNorm_eq_zero_sub_completeConsensus hr0.symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hM : chebyshevGossipMatrix W r (k + 1) = completeConsensus ι := by
      rw [chebyshevGossipMatrix_eq_aeval,
        chebyshevGossipPoly_of_nonpos (le_of_eq hr0.symm) (Nat.succ_ne_zero k), aeval_X, hWJ]
    rw [hM, sub_self, map_zero, norm_zero, ← hr0]
    norm_num
  · have hB0 : 0 ≤ 2 * (1 - Real.sqrt (1 - r)) ^ t := by
      have : Real.sqrt (1 - r) < 1 := by
        calc Real.sqrt (1 - r) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
          _ = 1 := Real.sqrt_one
      positivity
    rw [chebyshevGossipMatrix_eq_aeval]
    refine l2OpNorm_aeval_sub_completeConsensus_le hW hSym
      (chebyshevGossipPoly_eval_one hr_nn hr1 t) hB0 fun i ↦ ?_
    set hA := isHermitian_iff_isSymm.mpr (hSym.sub (isSymm_completeConsensus ι))
    exact abs_chebyshevGossipPoly_eval_le hr_pos hr1 t (abs_eigenvalue_le_l2OpNorm hA i)

private lemma l2OpNorm_sq_chebyshevGossipMatrix_sub_le_of_poly_sq {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1) {T : ℕ}
    (hT1 : 1 ≤ T) {B : ℝ} (hB0 : 0 ≤ B)
    (hpoly : 0 < ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ →
      ∀ {lam : ℝ}, |lam| ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ →
        |(chebyshevGossipPoly
            ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ T).eval lam| ^ 2 ≤ B) :
    let r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (chebyshevGossipMatrix W r T - completeConsensus ι)‖ ^ 2 ≤
      B := by
  dsimp only
  set r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hρ_lt)
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · have hWJ : W = completeConsensus ι := l2OpNorm_eq_zero_sub_completeConsensus hr0.symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT1
    have hM : chebyshevGossipMatrix W r (k + 1) = completeConsensus ι := by
      rw [chebyshevGossipMatrix_eq_aeval,
        chebyshevGossipPoly_of_nonpos (le_of_eq hr0.symm) (Nat.succ_ne_zero k), aeval_X, hWJ]
    rw [hM, sub_self, map_zero, norm_zero]
    simpa using hB0
  · have hsb_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    rw [chebyshevGossipMatrix_eq_aeval]
    have hnorm : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (Polynomial.aeval W (chebyshevGossipPoly r T) - completeConsensus ι)‖ ≤ Real.sqrt B := by
      refine l2OpNorm_aeval_sub_completeConsensus_le hW hSym
        (chebyshevGossipPoly_eval_one hr_nn hr1 T) hsb_nn fun i ↦ ?_
      set hA := isHermitian_iff_isSymm.mpr (hSym.sub (isSymm_completeConsensus ι))
      have hsq : |(chebyshevGossipPoly r T).eval (hA.eigenvalues i)| ^ 2 ≤ Real.sqrt B ^ 2 := by
        rw [Real.sq_sqrt hB0]
        exact hpoly hr_pos (abs_eigenvalue_le_l2OpNorm hA i)
      exact le_of_sq_le_sq hsq hsb_nn
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [Real.sq_sqrt hB0] at hsq

/-- Squared spectral gap bound `‖toEuclideanCLM (M_T^{Cheb} - J)‖^2 ≤ 1 / 2` for Chebyshev
gossip on any symmetric balanced consensus matrix `W` at `T ≥ log (2 * √2) / √(1 - √ρ_W)`. -/
theorem l2OpNorm_sq_chebyshevGossipMatrix_sub_completeConsensus_le_half {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1) {T : ℕ}
    (hT : Real.log (2 * Real.sqrt 2) /
        Real.sqrt (1 - ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖) ≤ T) :
    let r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (chebyshevGossipMatrix W r T - completeConsensus ι)‖ ^ 2 ≤
      1 / 2 := by
  dsimp only
  set r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  have hr1 : r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hρ_lt)
  have hT_pos : (0 : ℝ) < T := by
    have hnum : 0 < Real.log (2 * Real.sqrt 2) := Real.log_pos (by
      have : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      linarith)
    have hden : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (by linarith)
    exact lt_of_lt_of_le (div_pos hnum hden) hT
  have hT1 : 1 ≤ T := Nat.cast_pos.mp hT_pos
  exact l2OpNorm_sq_chebyshevGossipMatrix_sub_le_of_poly_sq hW hSym hρ_lt hT1 (by norm_num)
    fun hr_pos {_} hlam ↦ abs_chebyshevGossipPoly_eval_sq_le_half hr_pos hr1 hT hlam

/-- Target-accuracy `≤ ε` squared spectral gap bound for Chebyshev first-kind gossip on any
symmetric balanced consensus matrix `W` when `0 < ε` and
`T ≥ log (4 / ε) / (2 * √(1 - √ρ_W))`. -/
theorem l2OpNorm_sq_chebyshevGossipMatrix_sub_completeConsensus_le_of_eps {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1) {ε : ℝ}
    (hε : 0 < ε) {T : ℕ}
    (hT : Real.log (4 / ε) /
        (2 * Real.sqrt (1 - ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖)) ≤ T) :
    let r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (chebyshevGossipMatrix W r T - completeConsensus ι)‖ ^ 2 ≤
      ε := by
  dsimp only
  set r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  have hr1 : r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hρ_lt)
  rcases Nat.eq_zero_or_pos T with rfl | hT1
  · have hden : 0 < 2 * Real.sqrt (1 - r) := mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith))
    have hlog_le : Real.log (4 / ε) ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left hT hden.le
      rw [Nat.cast_zero, mul_zero, mul_div_cancel₀ _ hden.ne'] at hm
      exact hm
    have h4_le : 4 ≤ ε := by
      have hexp : 4 / ε ≤ 1 := by
        calc 4 / ε = Real.exp (Real.log (4 / ε)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_le
          _ = 1 := Real.exp_zero
      exact (div_le_one hε).mp hexp
    rw [chebyshevGossipMatrix_zero, ← consensusProjMatrix_eq_one_sub_completeConsensus]
    have hle1 : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)‖ ^ 2 ≤ 1 := by
      simpa using
        pow_le_pow_left₀ (norm_nonneg _) (l2OpNorm_consensusProjMatrix_le_one (ι := ι)) 2
    linarith
  · exact l2OpNorm_sq_chebyshevGossipMatrix_sub_le_of_poly_sq hW hSym hρ_lt hT1 hε.le
      fun hr_pos {_} hlam ↦ abs_chebyshevGossipPoly_eval_sq_le_of_eps hr_pos hr1 hε hT hlam

end MatrixProtocols

/-! ### 3. Kronecker-Lifted Vector Dynamics on `PiLp 2 (fun _ : ι ↦ E)` -/

section KroneckerProtocols

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Two-step state sequence `k ↦ (x_{k-1}, x_k)` for Chebyshev-accelerated gossip with step
`(u, v) ↦ (v, (1 + η) • (W ⊗ I_E) v - η • u)` starting from `(Y, Y)`. -/
@[expose]
def accGossipState (W : Matrix ι ι ℝ) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) :
    ℕ → (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 => (Y, Y)
  | k + 1 =>
    let p := accGossipState W η Y k
    (p.2, (1 + η) • kronIdMap W p.2 - η • p.1)

/-- Base case `accGossipState W η Y 0 = (Y, Y)`. -/
@[simp] theorem accGossipState_zero (W : Matrix ι ι ℝ) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) :
    accGossipState W η Y 0 = (Y, Y) := rfl

/-- Step equation for `Matrix.accGossipState`. -/
@[simp] theorem accGossipState_succ (W : Matrix ι ι ℝ) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E)
    (k : ℕ) :
    accGossipState W η Y (k + 1) =
      ((accGossipState W η Y k).2,
        (1 + η) • kronIdMap W (accGossipState W η Y k).2 -
          η • (accGossipState W η Y k).1) := rfl

/-- The second component of `Matrix.accGossipState W η Y k` coincides with the Kronecker lift
`kronIdMap (liuMorseMatrix W η k) Y`. -/
theorem accGossipState_snd_eq_kronIdMap_liuMorseMatrix [DecidableEq ι]
    (W : Matrix ι ι ℝ) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    (accGossipState W η Y k).2 = kronIdMap (liuMorseMatrix W η k) Y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kronIdMap_id]
  | one =>
    simp only [accGossipState_succ, accGossipState_zero, liuMorseMatrix_one, kronIdMap_sub,
      kronIdMap_smul, kronIdMap_id, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  | more k ih0 ih1 =>
    have h1 : (accGossipState W η Y (k + 1)).1 = (accGossipState W η Y k).2 := rfl
    rw [accGossipState_succ, h1, ih1, ih0, liuMorseMatrix_add_two, kronIdMap_sub, kronIdMap_smul,
      kronIdMap_smul, kronIdMap_mul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]

/-- The Kronecker lift of `Matrix.liuMorseMatrix W η t` preserves the consensus average
`kronIdMap (completeConsensus ι) Y` for every balanced consensus matrix `W`. -/
theorem kronIdMap_completeConsensus_liuMorseMatrix [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    kronIdMap (completeConsensus ι) (kronIdMap (liuMorseMatrix W η t) Y) =
      kronIdMap (completeConsensus ι) Y :=
  kronIdMap_completeConsensus_eq_of_isBalancedConsensus (hW.liuMorseMatrix η t) Y

/-- The Kronecker lift of `Matrix.chebyshevGossipMatrix W r t` preserves the consensus average
`kronIdMap (completeConsensus ι) Y` for every balanced consensus matrix `W` and `0 ≤ r < 1`. -/
theorem kronIdMap_completeConsensus_chebyshevGossipMatrix [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (Y : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    kronIdMap (completeConsensus ι) (kronIdMap (chebyshevGossipMatrix W r t) Y) =
      kronIdMap (completeConsensus ι) Y :=
  kronIdMap_completeConsensus_eq_of_isBalancedConsensus (hW.chebyshevGossipMatrix hr0 hr1 t) Y

/-- Lifted `L²(ι; E)` disagreement contraction bound for the Liu–Morse accelerated gossip protocol
on symmetric PSD balanced consensus matrices. -/
theorem norm_kronIdMap_liuMorseMatrix_sub_completeConsensus_le [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1)
    (Y : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    let ρ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2
    let η := chebyshevGossipMomentum ρ
    ‖kronIdMap (liuMorseMatrix W η t) Y - kronIdMap (completeConsensus ι) Y‖ ≤
      ((1 - Real.sqrt η) * t + 2) * (Real.sqrt η) ^ t *
        ‖Y - kronIdMap (completeConsensus ι) Y‖ := by
  dsimp only
  set ρ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2
  set η := chebyshevGossipMomentum ρ
  rw [← kronIdMap_sub_completeConsensus_eq (hW.liuMorseMatrix η t) Y]
  exact (norm_kronIdMap_le_l2OpNorm_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_right
      (l2OpNorm_liuMorseMatrix_sub_completeConsensus_le hW hPSD hρ_lt t) (norm_nonneg _))

/-- Pure geometric lifted `L²(ι; E)` disagreement contraction bound for the Liu–Morse accelerated
gossip protocol on symmetric PSD balanced consensus matrices. -/
theorem norm_kronIdMap_liuMorseMatrix_sub_completeConsensus_le_geometric [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1)
    (Y : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    let σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
    ‖kronIdMap (liuMorseMatrix W (chebyshevGossipMomentum (σ ^ 2)) t) Y -
        kronIdMap (completeConsensus ι) Y‖ ≤
      2 * (1 - (1 / Real.sqrt 2) * Real.sqrt (1 - σ)) ^ t *
        ‖Y - kronIdMap (completeConsensus ι) Y‖ := by
  dsimp only
  set σ := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  rw [← kronIdMap_sub_completeConsensus_eq
    (hW.liuMorseMatrix (chebyshevGossipMomentum (σ ^ 2)) t) Y]
  exact (norm_kronIdMap_le_l2OpNorm_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_right
      (l2OpNorm_liuMorseMatrix_sub_completeConsensus_le_geometric hW hPSD hρ_lt t) (norm_nonneg _))

/-- Lifted `L²(ι; E)` disagreement contraction bound for the first-kind Chebyshev accelerated
gossip protocol on any symmetric balanced consensus matrix `W`. -/
theorem norm_kronIdMap_chebyshevGossipMatrix_sub_completeConsensus_le [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) (hSym : W.IsSymm)
    (hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1)
    (Y : PiLp 2 fun _ : ι ↦ E) {t : ℕ} (ht : 1 ≤ t) :
    let r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
    ‖kronIdMap (chebyshevGossipMatrix W r t) Y - kronIdMap (completeConsensus ι) Y‖ ≤
      2 * (1 - Real.sqrt (1 - r)) ^ t * ‖Y - kronIdMap (completeConsensus ι) Y‖ := by
  dsimp only
  set r := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖
  have hr1 : r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hρ_lt)
  rw [← kronIdMap_sub_completeConsensus_eq (hW.chebyshevGossipMatrix (norm_nonneg _) hr1 t) Y]
  exact (norm_kronIdMap_le_l2OpNorm_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_right
      (l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le hW hSym hρ_lt ht) (norm_nonneg _))

end KroneckerProtocols

/-! ### 4. Non-Degenerate Witnesses and Negative Sharpness -/

section Witnesses

/-- Symmetric positive semidefinite `2 × 2` doubly stochastic gossip matrix with diagonal entries
`4 / 5` and off-diagonal entries `1 / 5` (eigenvalues `1` and `3 / 5`, exact `η = 1 / 9`). -/
@[expose]
noncomputable def psdGossipFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (4 / 5 : ℝ) else 1 / 5

/-- Definitional expansion of `Matrix.psdGossipFin2`. -/
theorem psdGossipFin2_def :
    psdGossipFin2 = Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5 := rfl

/-- Entry formula for `Matrix.psdGossipFin2`. -/
@[simp] theorem psdGossipFin2_apply (i j : Fin 2) :
    psdGossipFin2 i j = if i = j then (4 / 5 : ℝ) else 1 / 5 := rfl

/-- `Matrix.psdGossipFin2` is positive semidefinite. -/
theorem posSemidef_psdGossipFin2 : psdGossipFin2.PosSemidef := by
  have hHerm : psdGossipFin2.IsHermitian := isHermitian_iff_isSymm.mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, psdGossipFin2_apply]
  norm_num
  nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

/-- `Matrix.psdGossipFin2` is a balanced consensus matrix. -/
theorem isBalancedConsensus_psdGossipFin2 : psdGossipFin2.IsBalancedConsensus := by
  rw [isBalancedConsensus_iff_sum]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- On `Matrix.psdGossipFin2` (`‖W - J‖ = 3 / 5`), one step of the Liu–Morse protocol reduces
the consensus-disagreement operator norm strictly to `5 / 9 < 3 / 5`. -/
theorem l2OpNorm_liuMorseMatrix_psdGossipFin2_one :
    let ρ := ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (psdGossipFin2 - completeConsensus (Fin 2))‖ ^ 2
    ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (liuMorseMatrix psdGossipFin2 (chebyshevGossipMomentum ρ) 1 -
          completeConsensus (Fin 2))‖ = 5 / 9 := by
  dsimp only
  have hW_sub : psdGossipFin2 - completeConsensus (Fin 2) =
      (3 / 5 : ℝ) • consensusProjMatrix (Fin 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [consensusProjMatrix_apply] <;> norm_num
  have hσ : ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (psdGossipFin2 - completeConsensus (Fin 2))‖ = 3 / 5 := by
    rw [hW_sub, map_smul, norm_smul, l2OpNorm_consensusProjMatrix]
    norm_num
  have hρ : ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (psdGossipFin2 - completeConsensus (Fin 2))‖ ^ 2 = 9 / 25 := by
    rw [hσ]; norm_num
  have hη : chebyshevGossipMomentum (9 / 25) = 1 / 9 := by
    rw [chebyshevGossipMomentum_def, show (1 - 9 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hM_sub : liuMorseMatrix psdGossipFin2 (1 / 9) 1 - completeConsensus (Fin 2) =
      (5 / 9 : ℝ) • consensusProjMatrix (Fin 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [consensusProjMatrix_apply] <;> norm_num
  rw [hρ, hη, hM_sub, map_smul, norm_smul, l2OpNorm_consensusProjMatrix]
  norm_num

/-- Negative sharpness witness: on the non-PSD symmetric doubly stochastic matrix
`Matrix.nearBipartiteGossipFin2`, one step of the stationary Liu–Morse gossip matrix amplifies the
disagreement norm strictly above `1`. -/
theorem one_lt_l2OpNorm_liuMorseMatrix_nearBipartiteGossipFin2_one :
    let ρ := ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (nearBipartiteGossipFin2 - completeConsensus (Fin 2))‖ ^ 2
    1 < ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (liuMorseMatrix nearBipartiteGossipFin2 (chebyshevGossipMomentum ρ) 1 -
        completeConsensus (Fin 2))‖ := by
  dsimp only
  have hσ := l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus
  set ρ := ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
    (nearBipartiteGossipFin2 - completeConsensus (Fin 2))‖ ^ 2
  have hρ_eq : ρ = (0.98 : ℝ) ^ 2 := by dsimp [ρ]; rw [hσ]
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; norm_num
  have hρ_lt : ρ < 1 := by rw [hρ_eq]; norm_num
  set η := chebyshevGossipMomentum ρ
  have hη_pos : 0 < η := chebyshevGossipMomentum_pos hρ_pos hρ_lt.le
  have hM_sub : liuMorseMatrix nearBipartiteGossipFin2 η 1 - completeConsensus (Fin 2) =
      (-(0.98 + 1.98 * η) : ℝ) • consensusProjMatrix (Fin 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [consensusProjMatrix_apply] <;> ring
  rw [hM_sub, map_smul, norm_smul, l2OpNorm_consensusProjMatrix, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity)]
  have hs_lt : Real.sqrt (1 - ρ) < 1 / 5 := by
    rw [Real.sqrt_lt' (by norm_num), hρ_eq]; norm_num
  have hη_gt : 2 / 3 < η := by
    rw [show η = chebyshevGossipMomentum ρ from rfl, chebyshevGossipMomentum_def,
      lt_div_iff₀ (by positivity)]
    linarith [Real.sqrt_nonneg (1 - ρ)]
  linarith

/-- On `Matrix.nearBipartiteGossipFin2`, the first-kind Chebyshev gossip matrix at `t = 1`
coincides with `nearBipartiteGossipFin2` and has disagreement norm `0.98 < 1`. -/
theorem l2OpNorm_chebyshevGossipMatrix_nearBipartiteGossipFin2_one :
    let r := ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (nearBipartiteGossipFin2 - completeConsensus (Fin 2))‖
    ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (chebyshevGossipMatrix nearBipartiteGossipFin2 r 1 - completeConsensus (Fin 2))‖ = 0.98 := by
  dsimp only
  rw [chebyshevGossipMatrix_one]
  exact l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus

end Witnesses

end Matrix
