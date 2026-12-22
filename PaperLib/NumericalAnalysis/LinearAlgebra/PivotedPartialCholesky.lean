module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Pivoted Partial Cholesky Factorization and Schur Complement Equivalence

Paper-independent numerical linear algebra foundations for rank-1 Schur-complement pivoted partial
Cholesky factorizations `G = G_k + L_k * L_kᴴ` on positive semidefinite Hermitian matrices over an
`RCLike` scalar field `𝕜` (`ℝ` or `ℂ`):

1. **Rank-One Partial Cholesky Step**: column normalization `ℓ_p(i) = G_k[i, p] / √(Re(G_k[p, p]))`,
   residual update `G_{k+1} = G_k - ℓ_p * ℓ_pᴴ`, annihilation of the `p`-th row and column,
   preservation of positive semidefiniteness, and the exact real trace reduction formula.
2. **Multi-Step Factorization, Nyström Equivalence, and Greedy Diagonal Pivoting**: inductive
   decomposition `G_k + L_k * L_kᴴ = G`, invertibility of `G[I_k, I_k]`, equality
   `L_k * L_kᴴ = G.nystromApprox I_k`, incremental Schur-complement diagonal update identity, and
   breakdown-free strict positivity of greedy diagonal pivots whenever `G_k ≠ 0`.
3. **Diagonal-Weighted Pivot Sampling and Expected Trace Contraction**: the canonical probability
   mass function `ℙ(i_{k+1} = j) = Re(G_k[j, j]) / Re(tr(G_k))`, exact one-step expected trace
   identity `𝔼[Re(tr(G_{k+1}))] = Re(tr(G_k)) - ‖G_k‖_F² / Re(tr(G_k))`, one-step contraction
   `≤ (1 - 1 / M) Re(tr(G_k))`, and `S`-step contraction `≤ (1 - 1 / M)^S Re(tr(G))`.
4. **Non-Degenerate `2 × 2` Witness**: explicit positive definite `2 × 2` verification of greedy
   pivoting, two-step Nyström reconstruction, and expected trace reduction.

## Main declarations

- `Matrix.partialCholeskyCol`, `Matrix.partialCholeskyStep`,
  `Matrix.partialCholeskyStep_posSemidef`, `Matrix.partialCholeskyStep_trace_re`.
- `Matrix.prefixPivots`, `Matrix.partialCholeskyState`, `Matrix.partialCholeskyResidual`,
  `Matrix.partialCholeskyFactor`, `Matrix.partialCholeskyResidual_add_factor_mul_conjTranspose`,
  `Matrix.partialCholeskyState_posSemidef_and_pivot_zero`,
  `Matrix.partialCholesky_mul_conjTranspose_eq_nystromApprox`.
- `Matrix.exists_pos_diag_pivot_of_posSemidef_ne_zero`, `Matrix.schur_diag_update_eq`,
  `Matrix.greedy_schur_pivot_iff`.
- `Matrix.diagWeightedPivotProb`, `Matrix.diagWeightedPivotPMF`,
  `Matrix.diagWeightedPivot_expected_trace_residual`,
  `Matrix.diagWeightedPivot_expected_trace_le`,
  `Matrix.diagWeightedPivot_multistep_expected_trace_le`.
- `Matrix.exists_pivotedPartialCholesky_fin_two_witness`.

## References

* Peter Oehme, *Randomized Methods for Kernelized DMD*, arXiv:2601.22867 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped ComplexOrder

namespace Matrix

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### 1. Rank-One Partial Cholesky Step -/

section RankOneStep

private lemma isHermitian_vecMulVec_star {M : ℕ} (u : Fin M → 𝕜) :
    (Matrix.vecMulVec u (star u)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma single_quad_form {M : ℕ} (G : Matrix (Fin M) (Fin M) 𝕜) (i j : Fin M) :
    star (Pi.single i 1 : Fin M → 𝕜) ⬝ᵥ (G *ᵥ Pi.single j 1) = G i j := by
  simp [dotProduct, mulVec, Pi.single_apply]

private lemma eq_ofReal_re_of_im_eq_zero {z : 𝕜} (him : RCLike.im z = 0) :
    z = (RCLike.re z : 𝕜) := by
  apply RCLike.ext
  · simp
  · simp [him]

private lemma normSq_eq_mul_star {z : 𝕜} :
    (RCLike.normSq z : 𝕜) = z * star z := by
  rw [RCLike.star_def, RCLike.mul_conj, RCLike.normSq_eq_def', RCLike.ofReal_pow]

private lemma normSq_eq_re_sq_add_im_sq (z : 𝕜) :
    RCLike.normSq z = (RCLike.re z) ^ 2 + (RCLike.im z) ^ 2 := by
  rw [RCLike.normSq_apply]
  ring

private lemma posSemidef_diag_re_nonneg {M : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (j : Fin M) :
    0 ≤ RCLike.re (G j j) := by
  have h := (RCLike.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg (Pi.single j 1))).1
  rwa [single_quad_form] at h

private lemma posSemidef_col_eq_zero_of_diag_re_eq_zero {M : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) {p : Fin M}
    (hp : RCLike.re (G p p) = 0) (i : Fin M) :
    G i p = 0 := by
  have hdiag_c : G p p = 0 := by
    have him : RCLike.im (G p p) = 0 := RCLike.conj_eq_iff_im.mp (hG.isHermitian.apply p p)
    apply RCLike.ext <;> simp [hp, him]
  by_contra hne
  let c : 𝕜 := G i p
  let t : ℝ := (RCLike.re (G i i) + 1) / RCLike.normSq c
  let v : Fin M → 𝕜 := Pi.single i 1 - ((t : 𝕜) * star c) • Pi.single p 1
  have hv := (RCLike.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg v)).1
  have hpi : G p i = star c := (hG.isHermitian.apply p i).symm
  have hexp :
      star v ⬝ᵥ (G *ᵥ v) = G i i - ((2 * t * RCLike.normSq c : ℝ) : 𝕜) := by
    dsimp [v]
    rw [star_sub, star_smul, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      single_quad_form, single_quad_form, single_quad_form, single_quad_form, hdiag_c, hpi]
    simp only [RCLike.star_def, map_mul, RCLike.conj_ofReal, starRingEnd_self_apply, smul_eq_mul]
    have hcs : c * (starRingEnd 𝕜) c = (RCLike.normSq c : 𝕜) := by
      simpa [RCLike.star_def] using (normSq_eq_mul_star (z := c)).symm
    have hsc : (starRingEnd 𝕜) c * c = (RCLike.normSq c : 𝕜) := by
      rw [mul_comm]
      exact hcs
    have hterm1 : ((t : 𝕜) * (starRingEnd 𝕜) c) * G i p = (t : 𝕜) * (RCLike.normSq c : 𝕜) := by
      change ((t : 𝕜) * (starRingEnd 𝕜) c) * c = (t : 𝕜) * (RCLike.normSq c : 𝕜)
      rw [mul_assoc, hsc]
    rw [hterm1]
    simp only [mul_zero, sub_zero, mul_assoc, hcs, RCLike.ofReal_ofNat]
    ring
  rw [hexp, map_sub, RCLike.ofReal_re, sub_nonneg] at hv
  have hcpos : 0 < RCLike.normSq c := RCLike.normSq_pos.mpr hne
  have ht_eq : 2 * t * RCLike.normSq c = 2 * (RCLike.re (G i i) + 1) := by
    dsimp [t]
    field_simp [ne_of_gt hcpos]
  have hii_nonneg : 0 ≤ RCLike.re (G i i) := posSemidef_diag_re_nonneg hG i
  linarith

/-- Single-step partial Cholesky column vector `ℓ_p(i) = G_k[i, p] / √(Re(G_k[p, p]))` for
pivot `p : Fin M`. -/
noncomputable def partialCholeskyCol {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (p : Fin M) : Fin M → 𝕜 :=
  fun i ↦ G_k i p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜)

/-- Definitional expansion of `Matrix.partialCholeskyCol`. -/
theorem partialCholeskyCol_def {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (p : Fin M) :
    partialCholeskyCol G_k p = fun i ↦ G_k i p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜) := by
  unfold partialCholeskyCol
  rfl

/-- Entrywise evaluation of `Matrix.partialCholeskyCol`. -/
@[simp, grind =]
theorem partialCholeskyCol_apply {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (p i : Fin M) :
    partialCholeskyCol G_k p i = G_k i p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜) := by
  unfold partialCholeskyCol
  rfl

/-- Rank-1 partial Cholesky residual update `G_{k+1} = G_k - ℓ_p * ℓ_pᴴ`. -/
noncomputable def partialCholeskyStep {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (p : Fin M) : Matrix (Fin M) (Fin M) 𝕜 :=
  G_k - Matrix.vecMulVec (partialCholeskyCol G_k p) (star (partialCholeskyCol G_k p))

/-- Definitional expansion of `Matrix.partialCholeskyStep`. -/
theorem partialCholeskyStep_def {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (p : Fin M) :
    partialCholeskyStep G_k p =
      G_k - Matrix.vecMulVec (partialCholeskyCol G_k p) (star (partialCholeskyCol G_k p)) := by
  unfold partialCholeskyStep
  rfl

/-- Entrywise evaluation of `Matrix.partialCholeskyStep`: when `0 < Re(G_k[p, p])`,
`(partialCholeskyStep G_k p) i j = G_k[i, j] - G_k[i, p] * star (G_k[j, p]) / Re(G_k[p, p])`. -/
theorem partialCholeskyStep_apply {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} {p : Fin M} (hp : 0 < RCLike.re (G_k p p)) (i j : Fin M) :
    partialCholeskyStep G_k p i j =
      G_k i j - G_k i p * star (G_k j p) / (RCLike.re (G_k p p) : 𝕜) := by
  simp only [partialCholeskyStep_def, Matrix.sub_apply, vecMulVec_apply,
    partialCholeskyCol_apply, Pi.star_apply, star_div₀, RCLike.star_def, RCLike.conj_ofReal]
  congr 1
  rw [div_mul_div_comm, ← RCLike.ofReal_mul, Real.mul_self_sqrt (le_of_lt hp)]

/-- The rank-1 partial Cholesky update preserves Hermitian symmetry. -/
theorem partialCholeskyStep_isHermitian {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hH : G_k.IsHermitian) (p : Fin M) :
    (partialCholeskyStep G_k p).IsHermitian := by
  rw [partialCholeskyStep_def]
  exact hH.sub (isHermitian_vecMulVec_star _)

/-- After pivoting on index `p` (`0 < Re(G_k[p, p])`), the `p`-th column of the Hermitian residual
`partialCholeskyStep G_k p` vanishes identically. -/
theorem partialCholeskyStep_col_eq_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hH : G_k.IsHermitian)
    {p : Fin M} (hp : 0 < RCLike.re (G_k p p)) (i : Fin M) :
    partialCholeskyStep G_k p i p = 0 := by
  have hdiag : G_k p p = (RCLike.re (G_k p p) : 𝕜) :=
    eq_ofReal_re_of_im_eq_zero (RCLike.conj_eq_iff_im.mp (hH.apply p p))
  have hpne : (RCLike.re (G_k p p) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (ne_of_gt hp)
  rw [partialCholeskyStep_apply hp i p, hdiag]
  simp [hpne]

/-- After pivoting on index `p` (`0 < Re(G_k[p, p])`), the `p`-th row of the Hermitian residual
`partialCholeskyStep G_k p` vanishes identically. -/
theorem partialCholeskyStep_row_eq_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hH : G_k.IsHermitian)
    {p : Fin M} (hp : 0 < RCLike.re (G_k p p)) (j : Fin M) :
    partialCholeskyStep G_k p p j = 0 := by
  have hcol := partialCholeskyStep_col_eq_zero hH hp j
  have hsym := (partialCholeskyStep_isHermitian hH p).apply j p
  rw [hcol] at hsym
  exact star_eq_zero.mp hsym

/-- **Positive semidefiniteness of the rank-1 partial Cholesky / Schur complement residual**:
if `G_k.PosSemidef` and `0 < Re(G_k[p, p])`, then `(partialCholeskyStep G_k p).PosSemidef`. -/
theorem partialCholeskyStep_posSemidef {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef)
    {p : Fin M} (hp : 0 < RCLike.re (G_k p p)) :
    (partialCholeskyStep G_k p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partialCholeskyStep_isHermitian hGk.isHermitian p, fun x ↦ ?_⟩
  have hdiag : G_k p p = (RCLike.re (G_k p p) : 𝕜) :=
    eq_ofReal_re_of_im_eq_zero (RCLike.conj_eq_iff_im.mp (hGk.isHermitian.apply p p))
  have hquad :
      star x ⬝ᵥ (partialCholeskyStep G_k p *ᵥ x) =
        star x ⬝ᵥ (G_k *ᵥ x) -
          ((RCLike.normSq ((G_k *ᵥ x) p) / RCLike.re (G_k p p) : ℝ) : 𝕜) := by
    rw [partialCholeskyStep_def, sub_mulVec, dotProduct_sub]
    congr 1
    have h1 :
        (∑ i : Fin M, star (x i) * (G_k i p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜))) =
          star (∑ i : Fin M, G_k p i * x i) / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜) := by
      rw [star_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi : star (G_k i p) = G_k p i := hGk.isHermitian.apply p i
      calc
        star (x i) * (G_k i p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜))
            = (star (x i) * star (G_k p i)) / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜) := by
              rw [← hpi, star_star, mul_div_assoc]
        _ = star (G_k p i * x i) / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜) := by
              rw [star_mul', mul_comm]
    have h2 :
        (∑ j : Fin M, star (G_k j p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜)) * x j) =
          (∑ j : Fin M, G_k p j * x j) / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpj : star (G_k j p) = G_k p j := hGk.isHermitian.apply p j
      rw [star_div₀, hpj, RCLike.star_def, RCLike.conj_ofReal, div_mul_eq_mul_div]
    have hfactor :
        star x ⬝ᵥ (Matrix.vecMulVec (partialCholeskyCol G_k p)
          (star (partialCholeskyCol G_k p)) *ᵥ x) =
        (∑ i : Fin M, star (x i) * (G_k i p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜))) *
          (∑ j : Fin M, star (G_k j p / (Real.sqrt (RCLike.re (G_k p p)) : 𝕜)) * x j) := by
      simp only [dotProduct, mulVec, vecMulVec_apply, partialCholeskyCol_apply, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hfactor, h1, h2, div_mul_div_comm, ← RCLike.ofReal_mul, Real.mul_self_sqrt (le_of_lt hp),
      RCLike.ofReal_div]
    congr 1
    have hns : (RCLike.normSq ((G_k *ᵥ x) p) : 𝕜) =
        star ((G_k *ᵥ x) p) * (G_k *ᵥ x) p := by
      rw [mul_comm]
      exact normSq_eq_mul_star
    simpa [mulVec, dotProduct] using hns.symm
  have hx0 := RCLike.nonneg_iff.mp (hGk.dotProduct_mulVec_nonneg x)
  have hxre : star x ⬝ᵥ (G_k *ᵥ x) = (RCLike.re (star x ⬝ᵥ (G_k *ᵥ x)) : 𝕜) :=
    eq_ofReal_re_of_im_eq_zero hx0.2
  rw [hquad, hxre, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg, sub_nonneg]
  let alpha : ℝ := RCLike.re (G_k p p)
  let beta : 𝕜 := (G_k *ᵥ x) p
  let v : Fin M → 𝕜 := (alpha : 𝕜) • x - beta • Pi.single p 1
  have hv := (RCLike.nonneg_iff.mp (hGk.dotProduct_mulVec_nonneg v)).1
  have hHermForm :
      star (Pi.single p 1 : Fin M → 𝕜) ⬝ᵥ (G_k *ᵥ x) = beta := by
    simp [beta, dotProduct, mulVec, Pi.single_apply]
  have hHermFormSym :
      star x ⬝ᵥ (G_k *ᵥ (Pi.single p 1 : Fin M → 𝕜)) = star beta := by
    simp only [beta, dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : star (G_k i p) = G_k p i := hGk.isHermitian.apply p i
    rw [← hpi, star_star, mul_comm]
    rfl
  have hpp :
      star (Pi.single p 1 : Fin M → 𝕜) ⬝ᵥ (G_k *ᵥ (Pi.single p 1 : Fin M → 𝕜)) = (alpha : 𝕜) := by
    rw [single_quad_form, hdiag]
  have hexpand :
      star v ⬝ᵥ (G_k *ᵥ v) =
        ((alpha ^ 2 : ℝ) : 𝕜) * (star x ⬝ᵥ (G_k *ᵥ x)) -
          ((alpha * RCLike.normSq beta : ℝ) : 𝕜) := by
    dsimp [v]
    rw [star_sub, star_smul, star_smul, mulVec_sub, mulVec_smul, mulVec_smul,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hHermForm, hHermFormSym, hpp]
    simp only [RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul,
      RCLike.ofReal_pow, RCLike.ofReal_mul]
    have hbb : beta * (starRingEnd 𝕜) beta = (RCLike.normSq beta : 𝕜) := by
      simpa [RCLike.star_def] using (normSq_eq_mul_star (z := beta)).symm
    have hzero : (starRingEnd 𝕜) beta * ((alpha : 𝕜) * beta) -
        (starRingEnd 𝕜) beta * (beta * (alpha : 𝕜)) = 0 := by ring
    rw [hbb, hzero, sub_zero, ← RCLike.ofReal_mul, ← mul_assoc, ← sq, ← RCLike.ofReal_pow]
  rw [hexpand, map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re, sub_nonneg] at hv
  have hdiv : alpha * RCLike.normSq beta ≤ alpha * (alpha * RCLike.re (star x ⬝ᵥ (G_k *ᵥ x))) := by
    linarith [show alpha ^ 2 * RCLike.re (star x ⬝ᵥ (G_k *ᵥ x)) =
      alpha * (alpha * RCLike.re (star x ⬝ᵥ (G_k *ᵥ x))) by ring]
  have hle : RCLike.normSq beta ≤ alpha * RCLike.re (star x ⬝ᵥ (G_k *ᵥ x)) :=
    le_of_mul_le_mul_left hdiv hp
  exact (div_le_iff₀' hp).mpr hle

/-- Unconditional positive semidefiniteness of `partialCholeskyStep G_k p` for any pivot `p`
whenever `G_k.PosSemidef` (when `Re(G_k[p, p]) = 0`, the step reduces to `G_k` itself). -/
theorem partialCholeskyStep_posSemidef_of_posSemidef {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) (p : Fin M) :
    (partialCholeskyStep G_k p).PosSemidef := by
  by_cases hp : 0 < RCLike.re (G_k p p)
  · exact partialCholeskyStep_posSemidef hGk hp
  · have hp0 : RCLike.re (G_k p p) = 0 :=
    le_antisymm (not_lt.mp hp) (posSemidef_diag_re_nonneg hGk p)
    have hcol0 : partialCholeskyCol G_k p = 0 := by
      ext i
      simp [partialCholeskyCol_apply, hp0]
    have hstep : partialCholeskyStep G_k p = G_k := by
      simp [partialCholeskyStep_def, hcol0]
    rwa [hstep]

/-- **Real trace decrease under a rank-1 partial Cholesky step**:
`Re(tr(G_{k+1})) = Re(tr(G_k)) - (∑_i ‖G_k[i, p]‖²) / Re(G_k[p, p])`. -/
theorem partialCholeskyStep_trace_re {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} {p : Fin M} (hp : 0 < RCLike.re (G_k p p)) :
    RCLike.re (Matrix.trace (partialCholeskyStep G_k p)) =
      RCLike.re (Matrix.trace G_k) -
        (∑ i : Fin M, RCLike.normSq (G_k i p)) / RCLike.re (G_k p p) := by
  simp only [Matrix.trace, Matrix.diag, partialCholeskyStep_apply hp, map_sum, map_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnum : G_k i p * star (G_k i p) = (RCLike.normSq (G_k i p) : 𝕜) :=
    normSq_eq_mul_star.symm
  rw [hnum, ← RCLike.ofReal_div, RCLike.ofReal_re]

end RankOneStep

/-! ### 2. Multi-Step Partial Cholesky, Nyström Equivalence, and Greedy Pivoting -/

section MultiStepAndGreedy

/-- The first `m` pivots of a `k`-step pivot sequence `I : Fin k → Fin M`. -/
@[expose]
def prefixPivots {M k m : ℕ} (I : Fin k → Fin M) (hm : m ≤ k) : Fin m → Fin M :=
  fun s ↦ I ⟨s.val, lt_of_lt_of_le s.isLt hm⟩

/-- Entrywise evaluation of `Matrix.prefixPivots`. -/
@[simp, grind =]
theorem prefixPivots_apply {M k m : ℕ} (I : Fin k → Fin M) (hm : m ≤ k) (s : Fin m) :
    prefixPivots I hm s = I ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ := rfl

/-- Recursive multi-step pivoted partial Cholesky state `(G_k, L_k)` after `k` pivot steps
`I : Fin k → Fin M`, starting from `(G, 0)` at `k = 0`. -/
noncomputable def partialCholeskyState {M : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) :
    ∀ {k : ℕ}, (Fin k → Fin M) → Matrix (Fin M) (Fin M) 𝕜 × Matrix (Fin M) (Fin k) 𝕜
  | 0, _ => (G, 0)
  | k + 1, I =>
      let prev := partialCholeskyState G (Fin.init I)
      let col := partialCholeskyCol prev.1 (I (Fin.last k))
      (partialCholeskyStep prev.1 (I (Fin.last k)),
        Matrix.of fun i j ↦ Fin.lastCases (col i) (fun j' ↦ prev.2 i j') j)

/-- The residual Schur complement matrix `G_k` after `k` pivoted partial Cholesky steps. -/
noncomputable def partialCholeskyResidual {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin k → Fin M) : Matrix (Fin M) (Fin M) 𝕜 :=
  (partialCholeskyState G I).1

/-- Definitional expansion of `Matrix.partialCholeskyResidual`. -/
theorem partialCholeskyResidual_def {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin k → Fin M) :
    partialCholeskyResidual G I = (partialCholeskyState G I).1 := by
  unfold partialCholeskyResidual
  rfl

/-- Zero-step partial Cholesky residual equals the original matrix `G`. -/
@[simp]
theorem partialCholeskyResidual_zero {M : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin 0 → Fin M) :
    partialCholeskyResidual G I = G := by
  unfold partialCholeskyResidual partialCholeskyState
  rfl

/-- One-step recurrence for `Matrix.partialCholeskyResidual`. -/
theorem partialCholeskyResidual_succ {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin (k + 1) → Fin M) :
    partialCholeskyResidual G I =
      partialCholeskyStep (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)) := by
  simp only [partialCholeskyResidual, partialCholeskyState]

/-- The `M × k` partial Cholesky factor `L_k` after `k` pivoted partial Cholesky steps. -/
noncomputable def partialCholeskyFactor {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin k → Fin M) : Matrix (Fin M) (Fin k) 𝕜 :=
  (partialCholeskyState G I).2

/-- Definitional expansion of `Matrix.partialCholeskyFactor`. -/
theorem partialCholeskyFactor_def {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin k → Fin M) :
    partialCholeskyFactor G I = (partialCholeskyState G I).2 := by
  unfold partialCholeskyFactor
  rfl

/-- **Exact additive decomposition `G_k + L_k * L_kᴴ = G`** for every step `k` of pivoted
partial Cholesky factorization. -/
theorem partialCholeskyResidual_add_factor_mul_conjTranspose {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin k → Fin M) :
    partialCholeskyResidual G I +
      partialCholeskyFactor G I * (partialCholeskyFactor G I)ᴴ = G := by
  induction k with
  | zero =>
      ext i j
      simp [partialCholeskyResidual, partialCholeskyFactor, partialCholeskyState]
  | succ k ih =>
      have hstep :
          partialCholeskyFactor G I * (partialCholeskyFactor G I)ᴴ =
            partialCholeskyFactor G (Fin.init I) * (partialCholeskyFactor G (Fin.init I))ᴴ +
              Matrix.vecMulVec
                (partialCholeskyCol (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)))
                (star (partialCholeskyCol
                  (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)))) := by
        ext i j
        simp only [partialCholeskyFactor, partialCholeskyResidual, partialCholeskyState,
          Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, Matrix.add_apply,
          vecMulVec_apply, Pi.star_apply, Fin.sum_univ_castSucc, Fin.lastCases_last,
          Fin.lastCases_castSucc]
      have hres := partialCholeskyResidual_succ G I
      rw [hres, hstep, partialCholeskyStep_def]
      calc
        partialCholeskyResidual G (Fin.init I) -
            Matrix.vecMulVec
              (partialCholeskyCol (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)))
              (star (partialCholeskyCol
                (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)))) +
            (partialCholeskyFactor G (Fin.init I) * (partialCholeskyFactor G (Fin.init I))ᴴ +
              Matrix.vecMulVec
                (partialCholeskyCol (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)))
                (star (partialCholeskyCol
                  (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)))))
            = partialCholeskyResidual G (Fin.init I) +
                partialCholeskyFactor G (Fin.init I) *
                  (partialCholeskyFactor G (Fin.init I))ᴴ := by abel
        _ = G := ih (Fin.init I)

/-- When `G` is positive semidefinite and every selected pivot diagonal is strictly positive,
the `k`-step partial Cholesky residual `G_k` remains positive semidefinite and vanishes on every
pivoted row and column. -/
theorem partialCholeskyState_posSemidef_and_pivot_zero {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (I : Fin k → Fin M)
    (hpiv : ∀ t : Fin k,
      0 < RCLike.re ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t))) :
    (partialCholeskyResidual G I).PosSemidef ∧
      ∀ t : Fin k, ∀ i : Fin M,
        partialCholeskyResidual G I i (I t) = 0 ∧
          partialCholeskyResidual G I (I t) i = 0 := by
  induction k with
  | zero =>
      refine ⟨?_, fun t ↦ Fin.elim0 t⟩
      simpa [partialCholeskyResidual_zero] using hG
  | succ k ih =>
      have hinit_take : Fin.init I = prefixPivots I (Nat.le_succ k) := by
        ext s
        rfl
      have hpiv_init : ∀ t : Fin k,
          0 < RCLike.re ((partialCholeskyResidual G
            (prefixPivots (Fin.init I) (Nat.le_of_lt t.isLt)))
            (Fin.init I t) (Fin.init I t)) := by
        intro t
        have htake : prefixPivots (Fin.init I) (Nat.le_of_lt t.isLt) =
            prefixPivots I (Nat.le_of_lt (t.castSucc).isLt) := by
          ext s
          rfl
        rw [htake]
        exact hpiv t.castSucc
      obtain ⟨hGk_psd, hGk_zero⟩ := ih (Fin.init I) hpiv_init
      have hlast_pos : 0 < RCLike.re (partialCholeskyResidual G (Fin.init I)
          (I (Fin.last k)) (I (Fin.last k))) := by
        have h := hpiv (Fin.last k)
        rwa [← hinit_take] at h
      have hres := partialCholeskyResidual_succ G I
      refine ⟨?_, ?_⟩
      · rw [hres]
        exact partialCholeskyStep_posSemidef hGk_psd hlast_pos
      · intro t i
        refine Fin.lastCases ?_ (fun t' ↦ ?_) t
        · rw [hres]
          exact ⟨partialCholeskyStep_col_eq_zero hGk_psd.isHermitian hlast_pos i,
            partialCholeskyStep_row_eq_zero hGk_psd.isHermitian hlast_pos i⟩
        · have hprev := hGk_zero t' i
          have hrow_prev :
              partialCholeskyResidual G (Fin.init I) (I t'.castSucc) (I (Fin.last k)) = 0 :=
            (hGk_zero t' (I (Fin.last k))).2
          rw [hres]
          refine ⟨?_, ?_⟩
          · rw [partialCholeskyStep_apply hlast_pos i (I t'.castSucc)]
            have h1 : partialCholeskyResidual G (Fin.init I) i (I t'.castSucc) = 0 := hprev.1
            simp [h1, hrow_prev]
          · rw [partialCholeskyStep_apply hlast_pos (I t'.castSucc) i]
            have h1 : partialCholeskyResidual G (Fin.init I) (I t'.castSucc) i = 0 := hprev.2
            simp [h1, hrow_prev]

/-- Unconditional positive semidefiniteness of `partialCholeskyResidual G I` for any pivot
sequence `I : Fin k → Fin M` whenever `G.PosSemidef`. -/
theorem partialCholeskyResidual_posSemidef {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (I : Fin k → Fin M) :
    (partialCholeskyResidual G I).PosSemidef := by
  induction k with
  | zero =>
      rw [partialCholeskyResidual_zero]
      exact hG
  | succ k ih =>
      rw [partialCholeskyResidual_succ]
      exact partialCholeskyStep_posSemidef_of_posSemidef (ih (Fin.init I)) (I (Fin.last k))

private lemma partialCholeskyFactor_submatrix_diag {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (I : Fin k → Fin M)
    (hpiv : ∀ t : Fin k,
      0 < RCLike.re ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t))) (t : Fin k) :
    partialCholeskyFactor G I (I t) t =
      (Real.sqrt (RCLike.re ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t))) : 𝕜) := by
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
      have hpiv_init : ∀ s : Fin k,
          0 < RCLike.re ((partialCholeskyResidual G
            (prefixPivots (Fin.init I) (Nat.le_of_lt s.isLt)))
            (Fin.init I s) (Fin.init I s)) := by
        intro s
        have ht : prefixPivots (Fin.init I) (Nat.le_of_lt s.isLt) =
            prefixPivots I (Nat.le_of_lt (s.castSucc).isLt) := by
          ext u
          rfl
        rw [ht]
        exact hpiv s.castSucc
      refine Fin.lastCases ?_ (fun t' ↦ ?_) t
      · have hinit_take : Fin.init I = prefixPivots I (Nat.le_succ k) := by
          ext s
          rfl
        have hpos :
            0 < RCLike.re (partialCholeskyResidual G (Fin.init I)
              (I (Fin.last k)) (I (Fin.last k))) := by
          have h := hpiv (Fin.last k)
          rwa [← hinit_take] at h
        obtain ⟨hGk_psd, _⟩ :=
          partialCholeskyState_posSemidef_and_pivot_zero hG (Fin.init I) hpiv_init
        have hdiag :
            partialCholeskyResidual G (Fin.init I) (I (Fin.last k)) (I (Fin.last k)) =
              (RCLike.re (partialCholeskyResidual G (Fin.init I)
                (I (Fin.last k)) (I (Fin.last k))) : 𝕜) :=
          eq_ofReal_re_of_im_eq_zero
            (RCLike.conj_eq_iff_im.mp (hGk_psd.isHermitian.apply (I (Fin.last k)) (I (Fin.last k))))
        have hsqrt_ne :
            (Real.sqrt (RCLike.re (partialCholeskyResidual G (Fin.init I)
              (I (Fin.last k)) (I (Fin.last k)))) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
        simp only [partialCholeskyFactor, partialCholeskyState,
          Matrix.of_apply, Fin.lastCases_last, partialCholeskyCol_apply]
        rw [← partialCholeskyResidual_def, ← hinit_take]
        conv_lhs => rw [hdiag]
        simp only [RCLike.ofReal_re]
        rw [div_eq_iff hsqrt_ne, ← RCLike.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos)]
      · have hih := ih (Fin.init I) hpiv_init t'
        simp only [partialCholeskyFactor, partialCholeskyState, Matrix.of_apply,
          Fin.lastCases_castSucc]
        exact hih

private lemma partialCholeskyFactor_submatrix_isLowerTriangular {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (I : Fin k → Fin M)
    (hpiv : ∀ t : Fin k,
      0 < RCLike.re ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t))) :
    ((partialCholeskyFactor G I).submatrix I id).IsLowerTriangular := by
  intro s t hst
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
      have hpiv_init : ∀ u : Fin k,
          0 < RCLike.re ((partialCholeskyResidual G
            (prefixPivots (Fin.init I) (Nat.le_of_lt u.isLt)))
            (Fin.init I u) (Fin.init I u)) := by
        intro u
        have ht : prefixPivots (Fin.init I) (Nat.le_of_lt u.isLt) =
            prefixPivots I (Nat.le_of_lt (u.castSucc).isLt) := by
          ext w
          rfl
        rw [ht]
        exact hpiv u.castSucc
      have hst_lt : s < t := hst
      revert hst_lt
      refine Fin.lastCases (fun hst_lt ↦ ?_) (fun t' hst_lt ↦ ?_) t
      · have hs_lt : s.val < k := Fin.lt_def.mp hst_lt
        let s' : Fin k := ⟨s.val, hs_lt⟩
        have hs_eq : s = s'.castSucc := by
          ext
          rfl
        obtain ⟨_, hGk_zero⟩ :=
          partialCholeskyState_posSemidef_and_pivot_zero hG (Fin.init I) hpiv_init
        have hzero_entry :
            partialCholeskyResidual G (Fin.init I) (I s) (I (Fin.last k)) = 0 := by
          rw [hs_eq]
          exact (hGk_zero s' (I (Fin.last k))).2
        simp only [Matrix.submatrix_apply, id_eq, partialCholeskyFactor,
          partialCholeskyState, Matrix.of_apply, Fin.lastCases_last, partialCholeskyCol_apply]
        rw [← partialCholeskyResidual_def, hzero_entry, zero_div]
      · have hs_lt : s.val < k := lt_trans (Fin.lt_def.mp hst_lt) t'.isLt
        let s' : Fin k := ⟨s.val, hs_lt⟩
        have hs_eq : s = s'.castSucc := by
          ext
          rfl
        have hst_sub : OrderDual.toDual t' < OrderDual.toDual s' := Fin.lt_def.mp hst_lt
        have hih := ih (Fin.init I) hpiv_init (s := s') (t := t') hst_sub
        rw [hs_eq]
        simp only [Matrix.submatrix_apply, id_eq, partialCholeskyFactor, partialCholeskyState,
          Matrix.of_apply, Fin.lastCases_castSucc]
        exact hih

/-- **Equivalence between pivoted partial Cholesky and the Nyström approximation**:
Under positive pivot diagonals along `I : Fin k → Fin M` for a positive semidefinite matrix `G`,
the principal submatrix `G[I, I]` is invertible and `L_k * L_kᴴ = G.nystromApprox I`. -/
theorem partialCholesky_mul_conjTranspose_eq_nystromApprox {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (I : Fin k → Fin M)
    (hpiv : ∀ t : Fin k,
      0 < RCLike.re ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t))) :
    IsUnit (G.submatrix I I) ∧
      partialCholeskyFactor G I * (partialCholeskyFactor G I)ᴴ = G.nystromApprox I := by
  obtain ⟨_, hzero⟩ := partialCholeskyState_posSemidef_and_pivot_zero hG I hpiv
  have hadd := partialCholeskyResidual_add_factor_mul_conjTranspose G I
  let L : Matrix (Fin M) (Fin k) 𝕜 := partialCholeskyFactor G I
  let B : Matrix (Fin k) (Fin k) 𝕜 := L.submatrix I id
  have hsub_col : G.submatrix id I = L * Bᴴ := by
    ext i t
    have hEntry := congr_fun (congr_fun hadd i) (I t)
    simp only [Matrix.add_apply, (hzero t i).1, zero_add] at hEntry
    simpa [L, B, Matrix.mul_apply, conjTranspose_apply] using hEntry.symm
  have hsub_prin : G.submatrix I I = B * Bᴴ := by
    ext s t
    have hEntry := congr_fun (congr_fun hsub_col (I s)) t
    simpa [B, Matrix.mul_apply, conjTranspose_apply] using hEntry
  have hB_det_ne : B.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular B
      (partialCholeskyFactor_submatrix_isLowerTriangular hG I hpiv),
      Finset.prod_ne_zero_iff]
    intro t _
    dsimp only [B, L]
    rw [Matrix.submatrix_apply, id_eq, partialCholeskyFactor_submatrix_diag hG I hpiv t]
    exact RCLike.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hpiv t)))
  have hB_unit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (Ne.isUnit hB_det_ne)
  have hBH_det_ne : Bᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hB_det_ne
  have hBH_unit : IsUnit Bᴴ := (Matrix.isUnit_iff_isUnit_det Bᴴ).mpr (Ne.isUnit hBH_det_ne)
  have hprin_unit : IsUnit (G.submatrix I I) := by
    rw [hsub_prin]
    exact hB_unit.mul hBH_unit
  refine ⟨hprin_unit, ?_⟩
  rw [Matrix.nystromApprox_def, hprin_unit.pinv_eq_inv, hsub_col, hsub_prin,
    Matrix.mul_inv_rev, conjTranspose_mul, conjTranspose_conjTranspose]
  change L * Lᴴ = L * Bᴴ * ((Bᴴ)⁻¹ * B⁻¹) * (B * Lᴴ)
  calc
    L * Lᴴ = L * (Bᴴ * (Bᴴ)⁻¹) * (B⁻¹ * B) * Lᴴ := by
          rw [Matrix.mul_nonsing_inv Bᴴ ((Matrix.isUnit_iff_isUnit_det Bᴴ).mp hBH_unit),
            Matrix.mul_one,
            Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB_unit),
            Matrix.mul_one]
    _ = L * Bᴴ * ((Bᴴ)⁻¹ * B⁻¹) * (B * Lᴴ) := by simp only [Matrix.mul_assoc]

/-- Under positive pivot diagonals along `I`, the partial Cholesky residual
`partialCholeskyResidual G I` equals the Schur complement
`G - G[:, I] * G[I, I]⁻¹ * G[:, I]ᴴ`. -/
theorem partialCholeskyResidual_eq_schurComplement {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (I : Fin k → Fin M)
    (hpiv : ∀ t : Fin k,
      0 < RCLike.re ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t))) :
    partialCholeskyResidual G I =
      G - G.submatrix id I * (G.submatrix I I)⁻¹ * (G.submatrix id I)ᴴ := by
  obtain ⟨hunit, hnystrom⟩ := partialCholesky_mul_conjTranspose_eq_nystromApprox hG I hpiv
  have hadd := partialCholeskyResidual_add_factor_mul_conjTranspose G I
  rw [hnystrom, Matrix.nystromApprox_def, hunit.pinv_eq_inv] at hadd
  exact eq_sub_of_add_eq hadd

/-- For any nonzero positive semidefinite matrix `G_k`, there exists a diagonal entry with strictly
positive real part. -/
theorem exists_pos_diag_of_posSemidef_ne_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) (hne : G_k ≠ 0) :
    ∃ p : Fin M, 0 < RCLike.re (G_k p p) := by
  by_contra hno
  push Not at hno
  apply hne
  ext i j
  have hp0 : RCLike.re (G_k j j) = 0 := le_antisymm (hno j) (posSemidef_diag_re_nonneg hGk j)
  exact posSemidef_col_eq_zero_of_diag_re_eq_zero hGk hp0 i

/-- For any nonzero positive semidefinite matrix `G_k`, the real part of its trace is strictly
positive. -/
theorem posSemidef_trace_re_pos_of_ne_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) (hne : G_k ≠ 0) :
    0 < RCLike.re (Matrix.trace G_k) := by
  obtain ⟨p, hp⟩ := exists_pos_diag_of_posSemidef_ne_zero hGk hne
  simp only [Matrix.trace, Matrix.diag, map_sum]
  exact Finset.sum_pos' (fun j _ ↦ posSemidef_diag_re_nonneg hGk j) ⟨p, Finset.mem_univ p, hp⟩

/-- **Breakdown-free greedy diagonal pivoting**: when `G_k` is positive semidefinite and nonzero,
any greedy diagonal pivot `p` (maximizing `Re(G_k[j, j])`) has strictly positive diagonal entry
`0 < Re(G_k[p, p])`. -/
theorem pos_diag_of_greedy_pivot_of_posSemidef_ne_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) (hne : G_k ≠ 0)
    {p : Fin M} (hp : ∀ j : Fin M, RCLike.re (G_k j j) ≤ RCLike.re (G_k p p)) :
    0 < RCLike.re (G_k p p) := by
  obtain ⟨q, hq⟩ := exists_pos_diag_of_posSemidef_ne_zero hGk hne
  exact lt_of_lt_of_le hq (hp q)

/-- **Existence of a positive greedy diagonal pivot**: for any nonzero positive semidefinite
matrix `G_k`, there exists a pivot `p : Fin M` maximizing `Re(G_k[j, j])` over all `j : Fin M`
with `0 < Re(G_k[p, p])`. -/
theorem exists_pos_diag_pivot_of_posSemidef_ne_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) (hne : G_k ≠ 0) :
    ∃ p : Fin M, (∀ j : Fin M, RCLike.re (G_k j j) ≤ RCLike.re (G_k p p)) ∧
      0 < RCLike.re (G_k p p) := by
  obtain ⟨q, hq⟩ := exists_pos_diag_of_posSemidef_ne_zero hGk hne
  obtain ⟨p, _, hp_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin M ↦ RCLike.re (G_k j j))
      ⟨q, Finset.mem_univ q⟩
  exact ⟨p, fun j ↦ hp_max j (Finset.mem_univ j), lt_of_lt_of_le hq (hp_max q (Finset.mem_univ q))⟩

/-- **Incremental Schur complement diagonal update identity**:
For `C_k = G[:, I]` and `R_k = C_k * (G[I, I]⁻¹)ᴴ`,
`Re(G[j, j]) - ∑_ℓ Re(C_k[j, ℓ] * star (R_k[j, ℓ])) = Re((G - C_k * G[I, I]⁻¹ * C_kᴴ)[j, j])`. -/
theorem schur_diag_update_eq {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin k → Fin M) (j : Fin M) :
    let Ck : Matrix (Fin M) (Fin k) 𝕜 := G.submatrix id I
    let Rk : Matrix (Fin M) (Fin k) 𝕜 := Ck * ((G.submatrix I I)⁻¹)ᴴ
    RCLike.re (G j j) - ∑ l : Fin k, RCLike.re (Ck j l * star (Rk j l)) =
      RCLike.re ((G - Ck * (G.submatrix I I)⁻¹ * Ckᴴ) j j) := by
  intro Ck Rk
  simp only [Matrix.sub_apply, map_sub, Matrix.mul_apply, conjTranspose_apply, Rk]
  congr 1
  rw [← map_sum]
  congr 1
  simp only [star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Greedy Schur complement pivoting equivalence**:
`p` maximizes `Re((G - C_k * G[I, I]⁻¹ * C_kᴴ)[j, j])` over `j : Fin M` if and only if `p`
maximizes the incremental diagonal update `Re(G[j, j]) - ∑_ℓ Re(C_k[j, ℓ] * star (R_k[j, ℓ]))`. -/
theorem greedy_schur_pivot_iff {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin k → Fin M) (p : Fin M) :
    let Ck : Matrix (Fin M) (Fin k) 𝕜 := G.submatrix id I
    let Rk : Matrix (Fin M) (Fin k) 𝕜 := Ck * ((G.submatrix I I)⁻¹)ᴴ
    (∀ j : Fin M,
      RCLike.re ((G - Ck * (G.submatrix I I)⁻¹ * Ckᴴ) j j) ≤
        RCLike.re ((G - Ck * (G.submatrix I I)⁻¹ * Ckᴴ) p p)) ↔
      (∀ j : Fin M,
        RCLike.re (G j j) - ∑ l : Fin k, RCLike.re (Ck j l * star (Rk j l)) ≤
          RCLike.re (G p p) - ∑ l : Fin k, RCLike.re (Ck p l * star (Rk p l))) := by
  intro Ck Rk
  have h : ∀ j : Fin M,
      RCLike.re ((G - Ck * (G.submatrix I I)⁻¹ * Ckᴴ) j j) =
        RCLike.re (G j j) - ∑ l : Fin k, RCLike.re (Ck j l * star (Rk j l)) :=
    fun j ↦ (schur_diag_update_eq G I j).symm
  simp_rw [h]

end MultiStepAndGreedy

/-! ### 3. Diagonal-Weighted Pivot Sampling and Expected Trace Contraction -/

section DiagonalWeightedSampling

@[simp]
private def finSuccEquivProd (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun I := (Fin.init I, I (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv I := Fin.snoc_init_self I
  right_inv p := Prod.ext (by ext i; simp) (by simp)

/-- The diagonal-weighted pivot sampling probability
`ℙ(i_{k+1} = j) = Re(G_k[j, j]) / Re(tr(G_k))`. -/
noncomputable def diagWeightedPivotProb {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (j : Fin M) : ℝ :=
  RCLike.re (G_k j j) / RCLike.re (Matrix.trace G_k)

/-- Definitional expansion of `Matrix.diagWeightedPivotProb`. -/
theorem diagWeightedPivotProb_def {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (j : Fin M) :
    diagWeightedPivotProb G_k j = RCLike.re (G_k j j) / RCLike.re (Matrix.trace G_k) := by
  unfold diagWeightedPivotProb
  rfl

/-- Nonnegativity of diagonal-weighted pivot probabilities for positive semidefinite matrices. -/
theorem diagWeightedPivotProb_nonneg {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) (j : Fin M) :
    0 ≤ diagWeightedPivotProb G_k j := by
  rw [diagWeightedPivotProb_def]
  have hdiag : 0 ≤ RCLike.re (G_k j j) := posSemidef_diag_re_nonneg hGk j
  have htr : 0 ≤ RCLike.re (Matrix.trace G_k) := by
    simp only [Matrix.trace, Matrix.diag, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ posSemidef_diag_re_nonneg hGk i
  exact div_nonneg hdiag htr

/-- Whenever `Re(tr(G_k)) ≠ 0`, the diagonal-weighted pivot probabilities sum to `1`. -/
theorem sum_diagWeightedPivotProb_eq_one {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (htr : RCLike.re (Matrix.trace G_k) ≠ 0) :
    ∑ j : Fin M, diagWeightedPivotProb G_k j = 1 := by
  simp only [diagWeightedPivotProb_def, ← Finset.sum_div]
  have hsum : (∑ j : Fin M, RCLike.re (G_k j j)) = RCLike.re (Matrix.trace G_k) := by
    simp [Matrix.trace, Matrix.diag, map_sum]
  rw [hsum, div_self htr]

/-- Canonical probability mass function `PMF (Fin M)` for diagonal-weighted pivot sampling
whenever `G_k.PosSemidef` and `0 < Re(tr(G_k))`. -/
noncomputable def diagWeightedPivotPMF {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef)
    (htr : 0 < RCLike.re (Matrix.trace G_k)) : PMF (Fin M) :=
  ⟨fun j ↦ ENNReal.ofReal (diagWeightedPivotProb G_k j), by
    have hsum : (∑ j : Fin M, ENNReal.ofReal (diagWeightedPivotProb G_k j)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ diagWeightedPivotProb_nonneg hGk j),
        sum_diagWeightedPivotProb_eq_one (ne_of_gt htr), ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluation of `Matrix.diagWeightedPivotPMF` at an index `j : Fin M`. -/
@[simp]
theorem diagWeightedPivotPMF_apply {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef)
    (htr : 0 < RCLike.re (Matrix.trace G_k)) (j : Fin M) :
    diagWeightedPivotPMF hGk htr j = ENNReal.ofReal (diagWeightedPivotProb G_k j) := by
  unfold diagWeightedPivotPMF
  rfl

/-- Real-valued probability mass of `Matrix.diagWeightedPivotPMF` at `j : Fin M`. -/
theorem diagWeightedPivotPMF_toReal {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef)
    (htr : 0 < RCLike.re (Matrix.trace G_k)) (j : Fin M) :
    (diagWeightedPivotPMF hGk htr j).toReal = diagWeightedPivotProb G_k j := by
  rw [diagWeightedPivotPMF_apply, ENNReal.toReal_ofReal (diagWeightedPivotProb_nonneg hGk j)]

/-- **One-step expected trace identity for diagonal-weighted pivot sampling**:
When `G_k` is positive semidefinite with `0 < Re(tr(G_k))`,
`∑ p, prob(p) * Re(tr(partialCholeskyStep G_k p)) = Re(tr(G_k)) - ‖G_k‖_F² / Re(tr(G_k))`. -/
theorem diagWeightedPivot_expected_trace_residual {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef)
    (htr : 0 < RCLike.re (Matrix.trace G_k)) :
    ∑ p : Fin M, diagWeightedPivotProb G_k p *
        RCLike.re (Matrix.trace (partialCholeskyStep G_k p)) =
      RCLike.re (Matrix.trace G_k) -
        (∑ i : Fin M, ∑ j : Fin M, RCLike.normSq (G_k i j)) /
          RCLike.re (Matrix.trace G_k) := by
  have htr_ne : RCLike.re (Matrix.trace G_k) ≠ 0 := ne_of_gt htr
  have hterm :
      ∀ p : Fin M,
        diagWeightedPivotProb G_k p * RCLike.re (Matrix.trace (partialCholeskyStep G_k p)) =
          diagWeightedPivotProb G_k p * RCLike.re (Matrix.trace G_k) -
            (∑ i : Fin M, RCLike.normSq (G_k i p)) / RCLike.re (Matrix.trace G_k) := by
    intro p
    by_cases hp : 0 < RCLike.re (G_k p p)
    · rw [partialCholeskyStep_trace_re hp, mul_sub, diagWeightedPivotProb_def]
      congr 1
      field_simp [ne_of_gt hp, htr_ne]
    · have hdiag_zero : RCLike.re (G_k p p) = 0 :=
        le_antisymm (not_lt.mp hp) (posSemidef_diag_re_nonneg hGk p)
      have hprob_zero : diagWeightedPivotProb G_k p = 0 := by
        simp [diagWeightedPivotProb_def, hdiag_zero]
      have hcol_zero : ∀ i : Fin M, G_k i p = 0 :=
        posSemidef_col_eq_zero_of_diag_re_eq_zero hGk hdiag_zero
      simp [hprob_zero, hcol_zero]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_diagWeightedPivotProb_eq_one htr_ne,
    one_mul, ← Finset.sum_div]
  congr 2
  rw [Finset.sum_comm]

/-- **One-step expected trace contraction inequality**:
When `G_k` is positive semidefinite with `0 < Re(tr(G_k))` (which forces `0 < M`),
`∑ p, prob(p) * Re(tr(partialCholeskyStep G_k p)) ≤ (1 - 1 / M) * Re(tr(G_k))`. -/
theorem diagWeightedPivot_expected_trace_le {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef)
    (htr : 0 < RCLike.re (Matrix.trace G_k)) :
    ∑ p : Fin M, diagWeightedPivotProb G_k p *
        RCLike.re (Matrix.trace (partialCholeskyStep G_k p)) ≤
      (1 - 1 / (M : ℝ)) * RCLike.re (Matrix.trace G_k) := by
  have hM : 0 < M := by
    by_contra hM0
    have h0 : M = 0 := by omega
    subst h0
    simp at htr
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [diagWeightedPivot_expected_trace_residual hGk htr]
  set T : ℝ := RCLike.re (Matrix.trace G_k)
  have hT_eq : T = ∑ p : Fin M, RCLike.re (G_k p p) := by
    simp [T, Matrix.trace, Matrix.diag, map_sum]
  have hcs : T ^ 2 ≤ (M : ℝ) * ∑ p : Fin M, (RCLike.re (G_k p p)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin M)) (fun _ ↦ (1 : ℝ)) (fun p ↦ RCLike.re (G_k p p))
    simpa [← hT_eq, Finset.card_univ, Fintype.card_fin] using h
  have hdiag_le_frob :
      (∑ p : Fin M, (RCLike.re (G_k p p)) ^ 2) ≤
        ∑ i : Fin M, ∑ j : Fin M, RCLike.normSq (G_k i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hre_le : (RCLike.re (G_k p p)) ^ 2 ≤ RCLike.normSq (G_k p p) := by
      rw [normSq_eq_re_sq_add_im_sq]
      linarith [sq_nonneg (RCLike.im (G_k p p))]
    have hsingle : RCLike.normSq (G_k p p) ≤ ∑ i : Fin M, RCLike.normSq (G_k i p) :=
      Finset.single_le_sum (fun i _ ↦ RCLike.normSq_nonneg (G_k i p)) (Finset.mem_univ p)
    exact le_trans hre_le hsingle
  have hT_sq : T ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, ∑ j : Fin M, RCLike.normSq (G_k i j) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hdiag_le_frob (le_of_lt hM_pos))
  have hdiv :
      T / (M : ℝ) ≤ (∑ i : Fin M, ∑ j : Fin M, RCLike.normSq (G_k i j)) / T := by
    rw [div_le_div_iff₀ hM_pos htr]
    linarith [show T * T = T ^ 2 by ring]
  linarith [show (1 - 1 / (M : ℝ)) * T = T - T / (M : ℝ) by ring]

/-- Total transition weight at state `G_k` for multi-step diagonal-weighted pivot sampling,
falling back to deterministic pivot `⟨0, hM⟩` once `Re(tr(G_k)) ≤ 0`. -/
noncomputable def diagWeightedPivotStepProb {M : ℕ} (hM : 0 < M)
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (p : Fin M) : ℝ :=
  if 0 < RCLike.re (Matrix.trace G_k) then diagWeightedPivotProb G_k p
  else if p = (⟨0, hM⟩ : Fin M) then 1 else 0

/-- Definitional expansion of `Matrix.diagWeightedPivotStepProb`. -/
theorem diagWeightedPivotStepProb_def {M : ℕ} (hM : 0 < M)
    (G_k : Matrix (Fin M) (Fin M) 𝕜) (p : Fin M) :
    diagWeightedPivotStepProb hM G_k p =
      if 0 < RCLike.re (Matrix.trace G_k) then diagWeightedPivotProb G_k p
      else if p = (⟨0, hM⟩ : Fin M) then 1 else 0 := by
  unfold diagWeightedPivotStepProb
  rfl

private lemma diagWeightedPivotStepProb_nonneg {M : ℕ} (hM : 0 < M)
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) (p : Fin M) :
    0 ≤ diagWeightedPivotStepProb hM G_k p := by
  rw [diagWeightedPivotStepProb_def]
  split_ifs
  · exact diagWeightedPivotProb_nonneg hGk p
  · exact zero_le_one
  · exact le_rfl

private lemma sum_diagWeightedPivotStepProb_eq_one {M : ℕ} (hM : 0 < M)
    (G_k : Matrix (Fin M) (Fin M) 𝕜) :
    ∑ p : Fin M, diagWeightedPivotStepProb hM G_k p = 1 := by
  simp only [diagWeightedPivotStepProb_def]
  split_ifs with htr
  · exact sum_diagWeightedPivotProb_eq_one (ne_of_gt htr)
  · simp

private lemma diagWeightedPivotStep_expected_trace_le {M : ℕ} (hM : 0 < M)
    {G_k : Matrix (Fin M) (Fin M) 𝕜} (hGk : G_k.PosSemidef) :
    ∑ p : Fin M, diagWeightedPivotStepProb hM G_k p *
        RCLike.re (Matrix.trace (partialCholeskyStep G_k p)) ≤
      (1 - 1 / (M : ℝ)) * RCLike.re (Matrix.trace G_k) := by
  by_cases htr : 0 < RCLike.re (Matrix.trace G_k)
  · simp only [diagWeightedPivotStepProb_def, htr, ↓reduceIte]
    exact diagWeightedPivot_expected_trace_le hGk htr
  · simp only [diagWeightedPivotStepProb_def, htr, ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
    have htr_nonneg : 0 ≤ RCLike.re (Matrix.trace G_k) := by
      simp only [Matrix.trace, Matrix.diag, map_sum]
      exact Finset.sum_nonneg fun i _ ↦ posSemidef_diag_re_nonneg hGk i
    have htr0 : RCLike.re (Matrix.trace G_k) = 0 := le_antisymm (not_lt.mp htr) htr_nonneg
    have hp0_nonpos : RCLike.re (G_k ⟨0, hM⟩ ⟨0, hM⟩) ≤ 0 := by
      have hsingle : RCLike.re (G_k ⟨0, hM⟩ ⟨0, hM⟩) ≤ ∑ i : Fin M, RCLike.re (G_k i i) :=
        Finset.single_le_sum (fun i _ ↦ posSemidef_diag_re_nonneg hGk i) (Finset.mem_univ (⟨0,
          hM⟩ : Fin M))
      have hsum : (∑ i : Fin M, RCLike.re (G_k i i)) = 0 := by
        simpa [Matrix.trace, Matrix.diag, map_sum] using htr0
      linarith
    have hp0_zero : RCLike.re (G_k ⟨0, hM⟩ ⟨0, hM⟩) = 0 :=
      le_antisymm hp0_nonpos (posSemidef_diag_re_nonneg hGk ⟨0, hM⟩)
    have hcol0 : partialCholeskyCol G_k ⟨0, hM⟩ = 0 := by
      ext i
      simp [partialCholeskyCol_apply, hp0_zero]
    have hstep0 : partialCholeskyStep G_k ⟨0, hM⟩ = G_k := by
      simp [partialCholeskyStep_def, hcol0]
    rw [hstep0, htr0, mul_zero]

/-- Joint path probability `ℙ(i_1, …, i_S)` of an `S`-step diagonal-weighted pivot sequence
`I : Fin S → Fin M` starting from `G`. -/
noncomputable def diagWeightedPivotSeqProb {M : ℕ} (hM : 0 < M)
    (G : Matrix (Fin M) (Fin M) 𝕜) : ∀ {S : ℕ}, (Fin S → Fin M) → ℝ
  | 0, _ => 1
  | k + 1, I =>
      diagWeightedPivotSeqProb hM G (Fin.init I) *
        diagWeightedPivotStepProb hM (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k))

/-- Zero-step path probability equals `1`. -/
@[simp]
theorem diagWeightedPivotSeqProb_zero {M : ℕ} (hM : 0 < M)
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin 0 → Fin M) :
    diagWeightedPivotSeqProb hM G I = 1 := by
  unfold diagWeightedPivotSeqProb
  rfl

/-- One-step recurrence for `Matrix.diagWeightedPivotSeqProb`. -/
theorem diagWeightedPivotSeqProb_succ {M k : ℕ} (hM : 0 < M)
    (G : Matrix (Fin M) (Fin M) 𝕜) (I : Fin (k + 1) → Fin M) :
    diagWeightedPivotSeqProb hM G I =
      diagWeightedPivotSeqProb hM G (Fin.init I) *
        diagWeightedPivotStepProb hM (partialCholeskyResidual G (Fin.init I)) (I (Fin.last k)) := by
  simp only [diagWeightedPivotSeqProb]

/-- Nonnegativity of `Matrix.diagWeightedPivotSeqProb` for any positive semidefinite matrix `G`. -/
theorem diagWeightedPivotSeqProb_nonneg {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) :
    ∀ {S : ℕ} (I : Fin S → Fin M), 0 ≤ diagWeightedPivotSeqProb hM G I
  | 0, _ => zero_le_one
  | k + 1, I =>
      mul_nonneg (diagWeightedPivotSeqProb_nonneg hM hG (Fin.init I))
        (diagWeightedPivotStepProb_nonneg hM
          (partialCholeskyResidual_posSemidef hG (Fin.init I)) (I (Fin.last k)))

/-- Normalization `∑ I, diagWeightedPivotSeqProb hM G I = 1` over all `S`-step pivot sequences. -/
theorem sum_diagWeightedPivotSeqProb_eq_one {M : ℕ} (hM : 0 < M)
    (G : Matrix (Fin M) (Fin M) 𝕜) :
    ∀ S : ℕ, ∑ I : Fin S → Fin M, diagWeightedPivotSeqProb hM G I = 1
  | 0 => by simp
  | k + 1 => by
      rw [Fintype.sum_equiv (finSuccEquivProd (Fin M) k)
        (fun I ↦ diagWeightedPivotSeqProb hM G I)
        (fun q ↦ diagWeightedPivotSeqProb hM G q.1 *
          diagWeightedPivotStepProb hM (partialCholeskyResidual G q.1) q.2)
        (fun I ↦ by simp [finSuccEquivProd, diagWeightedPivotSeqProb_succ])]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_diagWeightedPivotStepProb_eq_one hM, mul_one]
      exact sum_diagWeightedPivotSeqProb_eq_one hM G k

/-- Canonical joint probability mass function `PMF (Fin S → Fin M)` for `S` steps of
diagonal-weighted partial Cholesky pivoting on `G`. -/
noncomputable def diagWeightedPivotSeqPMF {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (S : ℕ) : PMF (Fin S → Fin M) :=
  ⟨fun I ↦ ENNReal.ofReal (diagWeightedPivotSeqProb hM G I), by
    have hsum : (∑ I : Fin S → Fin M, ENNReal.ofReal (diagWeightedPivotSeqProb hM G I)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ ↦ diagWeightedPivotSeqProb_nonneg hM hG I),
        sum_diagWeightedPivotSeqProb_eq_one hM G S, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluation of `Matrix.diagWeightedPivotSeqPMF` at a pivot sequence `I : Fin S → Fin M`. -/
@[simp]
theorem diagWeightedPivotSeqPMF_apply {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (S : ℕ) (I : Fin S → Fin M) :
    diagWeightedPivotSeqPMF hM hG S I = ENNReal.ofReal (diagWeightedPivotSeqProb hM G I) := by
  unfold diagWeightedPivotSeqPMF
  rfl

/-- Real-valued probability mass of `Matrix.diagWeightedPivotSeqPMF` at `I : Fin S → Fin M`. -/
theorem diagWeightedPivotSeqPMF_toReal {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) (S : ℕ) (I : Fin S → Fin M) :
    (diagWeightedPivotSeqPMF hM hG S I).toReal = diagWeightedPivotSeqProb hM G I := by
  rw [diagWeightedPivotSeqPMF_apply,
    ENNReal.toReal_ofReal (diagWeightedPivotSeqProb_nonneg hM hG I)]

/-- **Multi-step expected trace contraction inequality**:
After `S` steps of diagonal-weighted partial Cholesky pivoting on a positive semidefinite
`M × M` matrix `G` (`0 < M`),
`𝔼[Re(tr(G_S))] ≤ (1 - 1 / M)^S * Re(tr(G))`. -/
theorem diagWeightedPivot_multistep_expected_trace_le {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) 𝕜} (hG : G.PosSemidef) :
    ∀ S : ℕ,
      ∑ I : Fin S → Fin M,
          diagWeightedPivotSeqProb hM G I *
            RCLike.re (Matrix.trace (partialCholeskyResidual G I)) ≤
        (1 - 1 / (M : ℝ)) ^ S * RCLike.re (Matrix.trace G)
  | 0 => by simp
  | k + 1 => by
      have ih := diagWeightedPivot_multistep_expected_trace_le hM hG k
      have hfactor_nonneg : 0 ≤ (1 - 1 / (M : ℝ)) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hle1 : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 (by positivity)
        linarith
      rw [Fintype.sum_equiv (finSuccEquivProd (Fin M) k)
        (fun I ↦ diagWeightedPivotSeqProb hM G I *
          RCLike.re (Matrix.trace (partialCholeskyResidual G I)))
        (fun q ↦ diagWeightedPivotSeqProb hM G q.1 *
          (diagWeightedPivotStepProb hM (partialCholeskyResidual G q.1) q.2 *
            RCLike.re (Matrix.trace (partialCholeskyStep (partialCholeskyResidual G q.1) q.2))))
        (fun I ↦ by
          have h1 : (finSuccEquivProd (Fin M) k I).1 = Fin.init I := rfl
          have h2 : (finSuccEquivProd (Fin M) k I).2 = I (Fin.last k) := rfl
          rw [h1, h2, diagWeightedPivotSeqProb_succ, partialCholeskyResidual_succ]
          ring)]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hstep_sum :
          (∑ I' : Fin k → Fin M,
            diagWeightedPivotSeqProb hM G I' *
              ∑ p : Fin M,
                diagWeightedPivotStepProb hM (partialCholeskyResidual G I') p *
                  RCLike.re (Matrix.trace (partialCholeskyStep (partialCholeskyResidual G I') p))) ≤
          ∑ I' : Fin k → Fin M,
            diagWeightedPivotSeqProb hM G I' *
              ((1 - 1 / (M : ℝ)) * RCLike.re (Matrix.trace (partialCholeskyResidual G I'))) := by
        refine Finset.sum_le_sum fun I' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (diagWeightedPivotStep_expected_trace_le hM (partialCholeskyResidual_posSemidef hG I'))
          (diagWeightedPivotSeqProb_nonneg hM hG I')
      have hpull :
          (∑ I' : Fin k → Fin M,
            diagWeightedPivotSeqProb hM G I' *
              ((1 - 1 / (M : ℝ)) * RCLike.re (Matrix.trace (partialCholeskyResidual G I')))) =
          (1 - 1 / (M : ℝ)) *
            ∑ I' : Fin k → Fin M,
              diagWeightedPivotSeqProb hM G I' *
                RCLike.re (Matrix.trace (partialCholeskyResidual G I')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ ↦ ?_
        ring
      calc
        (∑ I' : Fin k → Fin M,
          diagWeightedPivotSeqProb hM G I' *
            ∑ p : Fin M,
              diagWeightedPivotStepProb hM (partialCholeskyResidual G I') p *
                RCLike.re (Matrix.trace (partialCholeskyStep (partialCholeskyResidual G I') p)))
            ≤ (1 - 1 / (M : ℝ)) *
                ∑ I' : Fin k → Fin M,
                  diagWeightedPivotSeqProb hM G I' *
                    RCLike.re (Matrix.trace (partialCholeskyResidual G I')) := by
              rw [← hpull]
              exact hstep_sum
        _ ≤ (1 - 1 / (M : ℝ)) * ((1 - 1 / (M : ℝ)) ^ k * RCLike.re (Matrix.trace G)) :=
              mul_le_mul_of_nonneg_left ih hfactor_nonneg
        _ = (1 - 1 / (M : ℝ)) ^ (k + 1) * RCLike.re (Matrix.trace G) := by ring

end DiagonalWeightedSampling

/-! ### 4. Non-Degenerate `2 × 2` Witness -/

section Witness

/-- Non-degenerate `2 × 2` witness: the symmetric positive definite matrix `G = [[2, 3], [3, 5]]`
has greedy first pivot `p₀ = 1` (`Re(G[1, 1]) = 5 > 0`), exact two-step partial Cholesky
reconstruction `L_2 * L_2ᴴ = G = G.nystromApprox ![1, 0]`, and one-step diagonal-weighted expected
trace residual `2 / 7 ≤ (1 - 1 / 2) * 7`. -/
theorem exists_pivotedPartialCholesky_fin_two_witness :
    ∃ G : Matrix (Fin 2) (Fin 2) 𝕜,
      G.PosSemidef ∧
      0 < RCLike.re (Matrix.trace G) ∧
      (∀ j : Fin 2, RCLike.re (G j j) ≤ RCLike.re (G 1 1)) ∧
      0 < RCLike.re (G 1 1) ∧
      partialCholeskyFactor G ![1, 0] * (partialCholeskyFactor G ![1, 0])ᴴ = G ∧
      partialCholeskyFactor G ![1, 0] * (partialCholeskyFactor G ![1, 0])ᴴ =
        G.nystromApprox ![1, 0] ∧
      ∑ p : Fin 2, diagWeightedPivotProb G p *
          RCLike.re (Matrix.trace (partialCholeskyStep G p)) ≤
        (1 - 1 / (2 : ℝ)) * RCLike.re (Matrix.trace G) := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
  let G : Matrix (Fin 2) (Fin 2) 𝕜 := Aᴴ * A
  have hG_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have h2 : (starRingEnd 𝕜) (2 : 𝕜) = 2 := by
    rw [← RCLike.ofReal_ofNat 2, RCLike.conj_ofReal]
  have h3 : (starRingEnd 𝕜) (3 : 𝕜) = 3 := by
    rw [← RCLike.ofReal_ofNat 3, RCLike.conj_ofReal]
  have hG_entries :
      G 0 0 = 2 ∧ G 0 1 = 3 ∧ G 1 0 = 3 ∧ G 1 1 = 5 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [G, A, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, h2] <;> norm_num
  have hG00_re : RCLike.re (G 0 0) = 2 := by
    rw [hG_entries.1, ← RCLike.ofReal_ofNat 2, RCLike.ofReal_re]
  have hG11_re : RCLike.re (G 1 1) = 5 := by
    rw [hG_entries.2.2.2, ← RCLike.ofReal_ofNat 5, RCLike.ofReal_re]
  have htr : RCLike.re (Matrix.trace G) = 7 := by
    rw [Matrix.trace_fin_two, map_add, hG00_re, hG11_re]
    norm_num
  have htr_pos : 0 < RCLike.re (Matrix.trace G) := by rw [htr]; norm_num
  have hgreedy : ∀ j : Fin 2, RCLike.re (G j j) ≤ RCLike.re (G 1 1) := by
    intro j
    fin_cases j
    · dsimp; rw [hG00_re, hG11_re]; norm_num
    · dsimp; rw [hG11_re]
  have hp1_pos : 0 < RCLike.re (G 1 1) := by rw [hG11_re]; norm_num
  let I : Fin 2 → Fin 2 := ![1, 0]
  have hpiv : ∀ t : Fin 2,
      0 < RCLike.re ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t)) := by
    intro t
    fin_cases t
    · simpa [I, prefixPivots, partialCholeskyResidual_zero] using hp1_pos
    · have hinit : prefixPivots I (by omega : 1 ≤ 2) = fun _ : Fin 1 ↦ (1 : Fin 2) := by
        ext s
        fin_cases s
        rfl
      have hres1 : partialCholeskyResidual G (fun _ : Fin 1 ↦ (1 : Fin 2)) =
          partialCholeskyStep G 1 := by
        rw [partialCholeskyResidual_succ]
        rfl
      rw [hinit, hres1]
      change 0 < RCLike.re (partialCholeskyStep G 1 0 0)
      rw [partialCholeskyStep_apply hp1_pos 0 0, hG_entries.1, hG_entries.2.1, hG11_re]
      simp only [map_sub, RCLike.star_def, h3]
      have hdiv : RCLike.re ((3 : 𝕜) * 3 / ((5 : ℝ) : 𝕜)) = 9 / 5 := by
        have h9 : (3 : 𝕜) * 3 = ((9 : ℝ) : 𝕜) := by
          rw [← RCLike.ofReal_ofNat 3, ← RCLike.ofReal_mul]
          norm_num
        rw [h9, ← RCLike.ofReal_div, RCLike.ofReal_re]
      have h2re : RCLike.re (2 : 𝕜) = 2 := by
        rw [← RCLike.ofReal_ofNat 2, RCLike.ofReal_re]
      rw [h2re, hdiv]
      norm_num
  obtain ⟨_, hnystrom⟩ := partialCholesky_mul_conjTranspose_eq_nystromApprox hG_psd I hpiv
  have hadd := partialCholeskyResidual_add_factor_mul_conjTranspose G I
  have hres2_zero : partialCholeskyResidual G I = 0 := by
    obtain ⟨_, hzero⟩ := partialCholeskyState_posSemidef_and_pivot_zero hG_psd I hpiv
    ext i j
    have hi : i = I 0 ∨ i = I 1 := by
      fin_cases i <;> simp [I]
    rcases hi with rfl | rfl
    · exact (hzero 0 j).2
    · exact (hzero 1 j).2
  have hfac_eq : partialCholeskyFactor G I * (partialCholeskyFactor G I)ᴴ = G := by
    simpa [hres2_zero] using hadd
  exact ⟨G, hG_psd, htr_pos, hgreedy, hp1_pos, hfac_eq, hnystrom,
    diagWeightedPivot_expected_trace_le hG_psd htr_pos⟩

end Witness

end Matrix
