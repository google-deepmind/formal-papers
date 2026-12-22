module

public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Determinant Supermodularity and Lin's Four-Matrix Inequality

For square matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`) equipped with the Loewner order `MatrixOrder`,
this module establishes:

1. **Loewner monotonicity of the scaled inverse and adjugate**: for positive-definite `Q` with
   `Q ≤ P`, `Q.det • Q⁻¹ ≤ P.det • P⁻¹` and `Q.adjugate ≤ P.adjugate` (extended to
   positive-semidefinite `Q` by continuity).
2. **Hermitian rank-one matrix determinant lemma**: for positive-definite `M` and `v : n → 𝕜`,
   `(M + vecMulVec v (star v)).det = M.det + star v ⬝ᵥ ((M.det • M⁻¹) *ᵥ v)`.
3. **Rank-one increment comparison and full PSD determinant supermodularity**: for `Q ≤ P` with
   `Q.PosSemidef` and `B.PosSemidef`, `P.det + (Q + B).det ≤ (P + B).det + Q.det`, together with
   its `RCLike.re` variant.
4. **Lin's four-matrix determinant inequality (Lin 2014, Lemma 2.2)** and its nonnegative real
   finite-product corollary `Matrix.prod_add_prod_le_prod_add_prod`.
5. **Non-commuting `2 × 2` strict supermodularity witness and hypothesis-sharpness
   counterexamples** when `B` fails to be positive semidefinite or `Q ≤ P` fails.

## Main declarations

- `Matrix.PosDef.det_smul_inv_le_det_smul_inv`, `Matrix.PosDef.adjugate_le_adjugate`,
  `Matrix.PosSemidef.adjugate_le_adjugate`.
- `Matrix.det_add_vecMulVec_smul_inv`, `Matrix.PosDef.det_add_vecMulVec_self_star`.
- `Matrix.PosDef.det_add_vecMulVec_sub_le`, `Matrix.PosDef.det_add_det_add_le_det_add_add_det`,
  `Matrix.PosSemidef.re_det_add_re_det_add_le`,
  `Matrix.PosSemidef.det_add_det_add_le_det_add_add_det`.
- `Matrix.PosSemidef.det_add_det_le_det_add_det`,
  `Matrix.PosSemidef.re_det_add_re_det_le_re_det_add_re_det`,
  `Matrix.prod_add_prod_le_prod_add_prod`.
- `Matrix.detSupermodWitnessQ`, `Matrix.detSupermodWitnessP`, `Matrix.detSupermodWitnessB`,
  `Matrix.detSupermodularity_noncommuting_witness_finTwo`,
  `Matrix.detSupermodIndefB`, `Matrix.detSupermodularity_not_posSemidef_B_counterexample`,
  `Matrix.detSupermodularity_not_le_counterexample`.

## References

* Yongtao Li, Yuejian Peng, *An Oppenheim type inequality for positive definite block matrices*,
  arXiv:2109.02819 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Loewner Monotonicity of Scaled Inverse and Adjugate -/

section ScaledInverseMono

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Loewner monotonicity of the scaled inverse** on positive-definite matrices: if `Q` is
positive definite and `Q ≤ P`, then `Q.det • Q⁻¹ ≤ P.det • P⁻¹`. -/
theorem PosDef.det_smul_inv_le_det_smul_inv {P Q : Matrix n n 𝕜} (hQ : Q.PosDef) (hQP : Q ≤ P) :
    Q.det • Q⁻¹ ≤ P.det • P⁻¹ := by
  let S : Matrix n n 𝕜 := CFC.sqrt Q
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hS_unit : IsUnit S := hQ.isStrictlyPositive.isUnit_cfcSqrt Q
  have hS_pd : S.PosDef := hS_psd.posDef_iff_isUnit.mpr hS_unit
  have hS_sq : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  let T : Matrix n n 𝕜 := S⁻¹
  have hT_pd : T.PosDef := hS_pd.inv
  have hT_herm : Tᴴ = T := hT_pd.isHermitian.eq
  have hT_unit : IsUnit T := hT_pd.isUnit
  let _ : Invertible S := hS_unit.invertible
  let _ : Invertible T := hT_unit.invertible
  have hP_pd : P.PosDef := add_sub_cancel Q P ▸ hQ.add_posSemidef (Matrix.le_iff.mp hQP)
  let _ : Invertible P := hP_pd.isUnit.invertible
  have hTQT : T * Q * T = 1 := by
    calc T * Q * T = S⁻¹ * (S * S) * S⁻¹ := by rw [← hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hTT : T * T = Q⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc T * T * Q = T * (S⁻¹ * (S * S)) := by rw [← hS_sq, Matrix.mul_assoc]
      _ = T * ((S⁻¹ * S) * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.inv_mul_of_invertible]
  let R : Matrix n n 𝕜 := T * P * T
  have hR_one_le : (1 : Matrix n n 𝕜) ≤ R := by
    rw [Matrix.le_iff]
    have hsub : R - 1 = Tᴴ * (P - Q) * T := by
      rw [hT_herm, Matrix.mul_sub, Matrix.sub_mul, hTQT]
    rw [hsub]
    exact (Matrix.le_iff.mp hQP).conjTranspose_mul_mul_same T
  have hR_pd : R.PosDef := by
    simpa only [add_sub_cancel] using PosDef.one.add_posSemidef (Matrix.le_iff.mp hR_one_le)
  have hR_herm := hR_pd.isHermitian
  let lam := hR_herm.eigenvalues
  let U := hR_herm.eigenvectorUnitary
  have hlam : ∀ i, 1 ≤ lam i := by
    intro i
    have hconj : Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
        (diagonal (fun j ↦ ((lam j - 1 : ℝ) : 𝕜))) = R - 1 := by
      have hdiag_eq : diagonal (fun j ↦ ((lam j - 1 : ℝ) : 𝕜)) =
          diagonal (RCLike.ofReal ∘ lam) - 1 := by
        ext a b
        by_cases hab : a = b <;> simp [hab]
      rw [hdiag_eq, map_sub, map_one, ← hR_herm.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply] at hconj
    have hpsd :=
      (IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe).mp
        (hconj ▸ Matrix.le_iff.mp hR_one_le)
    have hle := (posSemidef_diagonal_iff.mp hpsd) i
    rwa [RCLike.ofReal_nonneg, sub_nonneg] at hle
  have hlam_ne : ∀ i, (lam i : 𝕜) ≠ 0 := fun i ↦
    RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hlam i)).ne'
  have hR_inv : R⁻¹ = Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
      (diagonal (fun i ↦ ((lam i)⁻¹ : 𝕜))) := by
    refine Matrix.inv_eq_right_inv ?_
    have hprod_diag :
        diagonal (RCLike.ofReal ∘ lam) * diagonal (fun i ↦ ((lam i)⁻¹ : 𝕜)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i
      simp [Function.comp_apply, mul_inv_cancel₀ (hlam_ne i)]
    conv_lhs => rw [hR_herm.spectral_theorem, ← map_mul, hprod_diag, map_one]
  have hR_scaled : (1 : Matrix n n 𝕜) ≤ R.det • R⁻¹ := by
    rw [Matrix.le_iff]
    let d : n → ℝ := fun i ↦ (∏ j ∈ Finset.univ.erase i, lam j) - 1
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦
      sub_nonneg.mpr (Finset.one_le_prod₀ fun j _ ↦ hlam j)
    have hdiag_eq : R.det • R⁻¹ - 1 = Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
        (diagonal (fun i ↦ (d i : 𝕜))) := by
      have hdetR : R.det = ∏ j, (lam j : 𝕜) := hR_herm.det_eq_prod_eigenvalues
      have hsub_diag : R.det • diagonal (fun i ↦ ((lam i)⁻¹ : 𝕜)) - 1 =
          diagonal (fun i ↦ (d i : 𝕜)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            Matrix.one_apply_eq, smul_eq_mul, d, RCLike.ofReal_sub, RCLike.ofReal_prod,
            RCLike.ofReal_one, hdetR]
          rw [← Finset.prod_erase_mul Finset.univ (fun k ↦ (lam k : 𝕜)) (Finset.mem_univ i),
            mul_assoc, mul_inv_cancel₀ (hlam_ne i), mul_one]
        · simp [hij]
      rw [hR_inv, ← hsub_diag, map_sub, map_smul, map_one]
    rw [hdiag_eq, Unitary.conjStarAlgAut_apply]
    exact (IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe).mpr
      (PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hd_nonneg i))
  have hTRT : T * R⁻¹ * T = P⁻¹ := by
    have hTP : Invertible (T * P) := hT_unit.invertible.mul inferInstance
    have hRinv : R⁻¹ = T⁻¹ * P⁻¹ * T⁻¹ := by
      change (T * P * T)⁻¹ = _
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [hRinv]
    calc T * (T⁻¹ * P⁻¹ * T⁻¹) * T = (T * T⁻¹) * P⁻¹ * (T⁻¹ * T) := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul,
            Matrix.mul_one]
  have hQinv_le : Q⁻¹ ≤ R.det • P⁻¹ := by
    rw [Matrix.le_iff]
    have hcong : Tᴴ * (R.det • R⁻¹ - 1) * T = R.det • P⁻¹ - Q⁻¹ := by
      rw [hT_herm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hTRT,
        Matrix.mul_one, hTT]
    rw [← hcong]
    exact (Matrix.le_iff.mp hR_scaled).conjTranspose_mul_mul_same T
  have hdet_mul : Q.det * R.det = P.det := by
    have hRdet : R.det = Q.det⁻¹ * P.det := by
      calc R.det = T.det * P.det * T.det := by simp only [R, det_mul]
        _ = (T * T).det * P.det := by rw [det_mul]; ring
        _ = Q⁻¹.det * P.det := by rw [hTT]
        _ = Q.det⁻¹ * P.det := by rw [det_nonsing_inv, Ring.inverse_eq_inv]
    rw [hRdet, ← mul_assoc, mul_inv_cancel₀ hQ.det_pos.ne', one_mul]
  have hq_nonneg : 0 ≤ RCLike.re Q.det := hQ.posSemidef.re_det_nonneg
  have hsmul_psd := ((Matrix.le_iff.mp hQinv_le).smul hq_nonneg)
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), hQ.isHermitian.ofReal_re_det,
    smul_sub, smul_smul, hdet_mul] at hsmul_psd
  exact Matrix.le_iff.mpr hsmul_psd

/-- **Loewner monotonicity of the adjugate** on positive-definite matrices: if `Q` is positive
definite and `Q ≤ P`, then `Q.adjugate ≤ P.adjugate`. -/
theorem PosDef.adjugate_le_adjugate {P Q : Matrix n n 𝕜} (hQ : Q.PosDef) (hQP : Q ≤ P) :
    Q.adjugate ≤ P.adjugate := by
  have hP : P.PosDef := add_sub_cancel Q P ▸ hQ.add_posSemidef (Matrix.le_iff.mp hQP)
  rw [adjugate_eq_det_smul_of_mul_eq_one
        (Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')),
      adjugate_eq_det_smul_of_mul_eq_one
        (Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne'))]
  exact hQ.det_smul_inv_le_det_smul_inv hQP

/-- **Loewner monotonicity of the adjugate** on positive-semidefinite matrices: if `Q` is
positive semidefinite and `Q ≤ P`, then `Q.adjugate ≤ P.adjugate`. -/
theorem PosSemidef.adjugate_le_adjugate {P Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) (hQP : Q ≤ P) :
    Q.adjugate ≤ P.adjugate := by
  have h_eps : ∀ ε : ℝ, 0 < ε →
      (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).adjugate ≤
        (P + (ε : 𝕜) • (1 : Matrix n n 𝕜)).adjugate := fun ε hε ↦ by
    have hQε : (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).PosDef := by
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact PosDef.posSemidef_add hQ (PosDef.one.smul hε)
    exact hQε.adjugate_le_adjugate (add_le_add hQP le_rfl)
  have hcontQ : Continuous (fun ε : ℝ ↦ (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).adjugate) := by
    fun_prop
  have hcontP : Continuous (fun ε : ℝ ↦ (P + (ε : 𝕜) • (1 : Matrix n n 𝕜)).adjugate) := by
    fun_prop
  have htQ : Tendsto (fun ε : ℝ ↦ (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).adjugate)
      (𝓝[>] (0 : ℝ)) (𝓝 Q.adjugate) := by
    have h0 := (hcontQ.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [RCLike.ofReal_zero, zero_smul, add_zero] using h0
  have htP : Tendsto (fun ε : ℝ ↦ (P + (ε : 𝕜) • (1 : Matrix n n 𝕜)).adjugate)
      (𝓝[>] (0 : ℝ)) (𝓝 P.adjugate) := by
    have h0 := (hcontP.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [RCLike.ofReal_zero, zero_smul, add_zero] using h0
  exact le_of_tendsto_of_tendsto htQ htP (eventually_nhdsWithin_of_forall h_eps)

end ScaledInverseMono

/-! ### 2. Matrix Determinant Lemma for Rank-One Updates -/

section RankOneDet

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Matrix determinant lemma** (scaled-inverse form) for an invertible matrix `M` over a
commutative ring: `(M + vecMulVec u w).det = M.det + w ⬝ᵥ ((M.det • M⁻¹) *ᵥ u)`. -/
theorem det_add_vecMulVec_smul_inv {M : Matrix n n R} (hM : IsUnit M.det) (u w : n → R) :
    (M + vecMulVec u w).det = M.det + w ⬝ᵥ ((M.det • M⁻¹) *ᵥ u) := by
  rw [Matrix.det_add_vecMulVec, adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv M hM)]

end RankOneDet

section RankOneDetRCLike

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Hermitian rank-one matrix determinant lemma** for positive-definite `M`:
`(M + vecMulVec v (star v)).det = M.det + star v ⬝ᵥ ((M.det • M⁻¹) *ᵥ v)`. -/
theorem PosDef.det_add_vecMulVec_self_star {M : Matrix n n 𝕜} (hM : M.PosDef) (v : n → 𝕜) :
    (M + vecMulVec v (star v)).det = M.det + star v ⬝ᵥ ((M.det • M⁻¹) *ᵥ v) :=
  det_add_vecMulVec_smul_inv (isUnit_iff_ne_zero.mpr hM.det_pos.ne') v (star v)

end RankOneDetRCLike

/-! ### 3. Rank-One Increment Comparison and Full PSD Determinant Supermodularity -/

private lemma add_le_add_of_sub_le {𝕜 : Type*} [RCLike 𝕜] {a b c d e f : 𝕜}
    (h1 : a + b ≤ c + d) (h2 : e - b ≤ f - c) : a + e ≤ f + d := by
  have hsum := add_le_add h1 h2
  calc a + e = (a + b) + (e - b) := by abel
    _ ≤ (c + d) + (f - c) := hsum
    _ = f + d := by abel

section DetSupermodularity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Rank-one increment comparison**: for positive-definite `Q` with `Q ≤ P` and any `v : n → 𝕜`,
`(Q + vecMulVec v (star v)).det - Q.det ≤ (P + vecMulVec v (star v)).det - P.det`. -/
theorem PosDef.det_add_vecMulVec_sub_le {P Q : Matrix n n 𝕜} (hQ : Q.PosDef) (hQP : Q ≤ P)
    (v : n → 𝕜) :
    (Q + vecMulVec v (star v)).det - Q.det ≤ (P + vecMulVec v (star v)).det - P.det := by
  have hP : P.PosDef := add_sub_cancel Q P ▸ hQ.add_posSemidef (Matrix.le_iff.mp hQP)
  rw [hQ.det_add_vecMulVec_self_star v, hP.det_add_vecMulVec_self_star v, add_sub_cancel_left,
    add_sub_cancel_left]
  have hmono := (Matrix.le_iff.mp (hQ.det_smul_inv_le_det_smul_inv hQP)).dotProduct_mulVec_nonneg v
  rwa [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hmono

/-- **Determinant supermodularity** with a positive-definite lower matrix: for `Q.PosDef`,
`Q ≤ P`, and `B.PosSemidef`, `P.det + (Q + B).det ≤ (P + B).det + Q.det`. -/
theorem PosDef.det_add_det_add_le_det_add_add_det {P Q B : Matrix n n 𝕜} (hQ : Q.PosDef)
    (hQP : Q ≤ P) (hB : B.PosSemidef) :
    P.det + (Q + B).det ≤ (P + B).det + Q.det := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  induction m generalizing P Q with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    set B' : Matrix n n 𝕜 := ∑ i : Fin m, vecMulVec (v i.castSucc) (star (v i.castSucc))
    set u : n → 𝕜 := v (Fin.last m)
    have hB' : B'.PosSemidef :=
      posSemidef_sum Finset.univ fun i _ ↦ posSemidef_vecMulVec_self_star _
    have hstep := (hQ.add_posSemidef hB').det_add_vecMulVec_sub_le (add_le_add hQP le_rfl) u
    have hprev := ih hQ hQP (fun i ↦ v i.castSucc) hB'
    rw [add_assoc Q, add_assoc P] at hstep
    exact add_le_add_of_sub_le hprev hstep

/-- **Real-part determinant supermodularity** on the positive-semidefinite cone: for `Q.PosSemidef`,
`Q ≤ P`, and `B.PosSemidef`,
`RCLike.re P.det + RCLike.re (Q + B).det ≤ RCLike.re (P + B).det + RCLike.re Q.det`. -/
theorem PosSemidef.re_det_add_re_det_add_le {P Q B : Matrix n n 𝕜} (hQ : Q.PosSemidef)
    (hQP : Q ≤ P) (hB : B.PosSemidef) :
    RCLike.re P.det + RCLike.re (Q + B).det ≤ RCLike.re (P + B).det + RCLike.re Q.det := by
  have h_eps : ∀ ε : ℝ, 0 < ε →
      RCLike.re (P + (ε : 𝕜) • (1 : Matrix n n 𝕜)).det +
          RCLike.re ((Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)) + B).det ≤
        RCLike.re ((P + (ε : 𝕜) • (1 : Matrix n n 𝕜)) + B).det +
          RCLike.re (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).det := fun ε hε ↦ by
    have hQε : (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).PosDef := by
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact PosDef.posSemidef_add hQ (PosDef.one.smul hε)
    have hpd := hQε.det_add_det_add_le_det_add_add_det (add_le_add hQP le_rfl) hB
    simpa only [map_add] using (RCLike.le_iff_re_im.mp hpd).1
  have hcont1 : Continuous (fun ε : ℝ ↦
      RCLike.re (P + (ε : 𝕜) • (1 : Matrix n n 𝕜)).det +
        RCLike.re ((Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)) + B).det) := by fun_prop
  have hcont2 : Continuous (fun ε : ℝ ↦
      RCLike.re ((P + (ε : 𝕜) • (1 : Matrix n n 𝕜)) + B).det +
        RCLike.re (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).det) := by fun_prop
  have htl : Tendsto (fun ε : ℝ ↦
      RCLike.re (P + (ε : 𝕜) • (1 : Matrix n n 𝕜)).det +
        RCLike.re ((Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)) + B).det)
      (𝓝[>] (0 : ℝ)) (𝓝 (RCLike.re P.det + RCLike.re (Q + B).det)) := by
    have h0 := (hcont1.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [RCLike.ofReal_zero, zero_smul, add_zero, zero_add] using h0
  have htr : Tendsto (fun ε : ℝ ↦
      RCLike.re ((P + (ε : 𝕜) • (1 : Matrix n n 𝕜)) + B).det +
        RCLike.re (Q + (ε : 𝕜) • (1 : Matrix n n 𝕜)).det)
      (𝓝[>] (0 : ℝ)) (𝓝 (RCLike.re (P + B).det + RCLike.re Q.det)) := by
    have h0 := (hcont2.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [RCLike.ofReal_zero, zero_smul, add_zero, zero_add] using h0
  exact le_of_tendsto_of_tendsto htl htr (eventually_nhdsWithin_of_forall h_eps)

/-- **Determinant supermodularity on the positive-semidefinite cone**: for `Q.PosSemidef`,
`Q ≤ P`, and `B.PosSemidef`, `P.det + (Q + B).det ≤ (P + B).det + Q.det`. -/
theorem PosSemidef.det_add_det_add_le_det_add_add_det {P Q B : Matrix n n 𝕜} (hQ : Q.PosSemidef)
    (hQP : Q ≤ P) (hB : B.PosSemidef) :
    P.det + (Q + B).det ≤ (P + B).det + Q.det := by
  have hP : P.PosSemidef := add_sub_cancel Q P ▸ hQ.add (Matrix.le_iff.mp hQP)
  have hre := hQ.re_det_add_re_det_add_le hQP hB
  rw [← hP.isHermitian.ofReal_re_det, ← (hQ.add hB).isHermitian.ofReal_re_det,
    ← (hP.add hB).isHermitian.ofReal_re_det, ← hQ.isHermitian.ofReal_re_det,
    ← RCLike.ofReal_add, ← RCLike.ofReal_add, RCLike.ofReal_le_ofReal]
  exact hre

end DetSupermodularity

/-! ### 4. Lin's Four-Matrix Determinant Inequality and Product Corollary -/

section LinInequality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Lin's four-matrix determinant inequality** (Lin 2014, Lemma 2.2): if `Y` is positive
semidefinite, `Y ≤ W`, `Y ≤ Z`, and `W + Z ≤ X + Y` in the Loewner order, then
`W.det + Z.det ≤ X.det + Y.det`. -/
theorem PosSemidef.det_add_det_le_det_add_det {X Y W Z : Matrix n n 𝕜} (hY : Y.PosSemidef)
    (hYW : Y ≤ W) (hYZ : Y ≤ Z) (hsum : W + Z ≤ X + Y) :
    W.det + Z.det ≤ X.det + Y.det := by
  let B : Matrix n n 𝕜 := Z - Y
  have hB : B.PosSemidef := Matrix.le_iff.mp hYZ
  have hW : W.PosSemidef := add_sub_cancel Y W ▸ hY.add (Matrix.le_iff.mp hYW)
  have hWB_le : W + B ≤ X := by
    have hsub := sub_le_sub_right hsum Y
    simpa only [B, add_sub_assoc, add_sub_cancel_right, sub_self, add_zero] using hsub
  have hdet_le : (W + B).det ≤ X.det := (hW.add hB).det_le_det hWB_le
  have hsuper := hY.det_add_det_add_le_det_add_add_det hYW hB
  have hYB : Y + B = Z := add_sub_cancel Y Z
  rw [hYB] at hsuper
  exact hsuper.trans (add_le_add hdet_le le_rfl)

/-- **Real-part version of Lin's four-matrix determinant inequality**: if `Y` is positive
semidefinite, `Y ≤ W`, `Y ≤ Z`, and `W + Z ≤ X + Y`, then
`RCLike.re W.det + RCLike.re Z.det ≤ RCLike.re X.det + RCLike.re Y.det`. -/
theorem PosSemidef.re_det_add_re_det_le_re_det_add_re_det {X Y W Z : Matrix n n 𝕜}
    (hY : Y.PosSemidef) (hYW : Y ≤ W) (hYZ : Y ≤ Z) (hsum : W + Z ≤ X + Y) :
    RCLike.re W.det + RCLike.re Z.det ≤ RCLike.re X.det + RCLike.re Y.det := by
  simpa only [map_add] using (RCLike.le_iff_re_im.mp (hY.det_add_det_le_det_add_det hYW hYZ hsum)).1

end LinInequality

/-- **Nonnegative real finite-product supermodularity** (diagonal specialization of Lin's
four-matrix determinant inequality): if `0 ≤ y i`, `y i ≤ w i`, `y i ≤ z i`, and
`w i + z i ≤ x i + y i` for all `i ∈ s`, then
`∏ i ∈ s, w i + ∏ i ∈ s, z i ≤ ∏ i ∈ s, x i + ∏ i ∈ s, y i`. -/
theorem prod_add_prod_le_prod_add_prod {ι : Type*} {s : Finset ι} {x y w z : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) (hyw : ∀ i ∈ s, y i ≤ w i) (hyz : ∀ i ∈ s, y i ≤ z i)
    (hsum : ∀ i ∈ s, w i + z i ≤ x i + y i) :
    ∏ i ∈ s, w i + ∏ i ∈ s, z i ≤ ∏ i ∈ s, x i + ∏ i ∈ s, y i := by
  classical
  let X : Matrix s s ℝ := diagonal (fun i ↦ x i.val)
  let Y : Matrix s s ℝ := diagonal (fun i ↦ y i.val)
  let W : Matrix s s ℝ := diagonal (fun i ↦ w i.val)
  let Z : Matrix s s ℝ := diagonal (fun i ↦ z i.val)
  have hY : Y.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ hy i.val i.property
  have hYW : Y ≤ W := by
    dsimp only [Y, W]
    rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (hyw i.val i.property)
  have hYZ : Y ≤ Z := by
    dsimp only [Y, Z]
    rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (hyz i.val i.property)
  have hS : W + Z ≤ X + Y := by
    dsimp only [X, Y, W, Z]
    rw [Matrix.le_iff, diagonal_add, diagonal_add, diagonal_sub, posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (hsum i.val i.property)
  have hdet := hY.det_add_det_le_det_add_det hYW hYZ hS
  simpa only [X, Y, W, Z, det_diagonal, Finset.prod_coe_sort] using hdet

/-! ### 5. Non-Commuting Strict Supermodularity Witness and Sharpness Counterexamples -/

section Witnesses

/-- Non-commuting `2 × 2` positive-definite lower matrix `Q = [[2, 1], [1, 2]]` (`det = 3`). -/
def detSupermodWitnessQ (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(2 : 𝕜), 1], ![1, 2]]

/-- Definitional expansion of `Matrix.detSupermodWitnessQ`. -/
theorem detSupermodWitnessQ_def (𝕜 : Type*) [RCLike 𝕜] :
    detSupermodWitnessQ 𝕜 = Matrix.of ![![(2 : 𝕜), 1], ![1, 2]] := by rfl

/-- Entrywise evaluation of `Matrix.detSupermodWitnessQ`. -/
@[simp, grind =] theorem detSupermodWitnessQ_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) :
    detSupermodWitnessQ 𝕜 i j = ![![(2 : 𝕜), 1], ![1, 2]] i j := by rfl

/-- Non-commuting `2 × 2` positive-definite upper matrix `P = [[5, 1], [1, 3]]` (`det = 14`),
satisfying `Q < P` with `P - Q = diag(3, 1)`. -/
def detSupermodWitnessP (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(5 : 𝕜), 1], ![1, 3]]

/-- Definitional expansion of `Matrix.detSupermodWitnessP`. -/
theorem detSupermodWitnessP_def (𝕜 : Type*) [RCLike 𝕜] :
    detSupermodWitnessP 𝕜 = Matrix.of ![![(5 : 𝕜), 1], ![1, 3]] := by rfl

/-- Entrywise evaluation of `Matrix.detSupermodWitnessP`. -/
@[simp, grind =] theorem detSupermodWitnessP_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) :
    detSupermodWitnessP 𝕜 i j = ![![(5 : 𝕜), 1], ![1, 3]] i j := by rfl

/-- Non-commuting `2 × 2` positive-definite increment `B = [[1, 1], [1, 2]]` (`det = 1`). -/
def detSupermodWitnessB (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(1 : 𝕜), 1], ![1, 2]]

/-- Definitional expansion of `Matrix.detSupermodWitnessB`. -/
theorem detSupermodWitnessB_def (𝕜 : Type*) [RCLike 𝕜] :
    detSupermodWitnessB 𝕜 = Matrix.of ![![(1 : 𝕜), 1], ![1, 2]] := by rfl

/-- Entrywise evaluation of `Matrix.detSupermodWitnessB`. -/
@[simp, grind =] theorem detSupermodWitnessB_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) :
    detSupermodWitnessB 𝕜 i j = ![![(1 : 𝕜), 1], ![1, 2]] i j := by rfl

private lemma posDef_finTwo_of_sq_sum {𝕜 : Type*} [RCLike 𝕜] {M : Matrix (Fin 2) (Fin 2) 𝕜}
    (hH : M.IsHermitian) {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hquad : ∀ x : Fin 2 → 𝕜, star x ⬝ᵥ (M *ᵥ x) =
      (a : 𝕜) * star (x 0 + (b : 𝕜) * x 1) * (x 0 + (b : 𝕜) * x 1) +
        (c : 𝕜) * star (x 1) * x 1) :
    M.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  rw [hquad]
  have hnonneg (z : 𝕜) : 0 ≤ star z * z := by simp [RCLike.star_def, RCLike.conj_mul]
  have hpos_sq {z : 𝕜} (hz : z ≠ 0) : (0 : 𝕜) < star z * z := by
    simpa [RCLike.star_def, RCLike.conj_mul] using
      (RCLike.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz)) :
        (0 : 𝕜) < ((‖z‖ ^ 2 : ℝ) : 𝕜))
  have ha0 : (0 : 𝕜) < (a : 𝕜) := RCLike.ofReal_pos.mpr ha
  have hc0 : (0 : 𝕜) < (c : 𝕜) := RCLike.ofReal_pos.mpr hc
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
    have h01 : x 0 + (b : 𝕜) * x 1 ≠ 0 := by simpa [hx1] using hx0
    have hterm1 : 0 < (a : 𝕜) * star (x 0 + (b : 𝕜) * x 1) * (x 0 + (b : 𝕜) * x 1) := by
      rw [mul_assoc]; exact mul_pos ha0 (hpos_sq h01)
    have hterm2 : 0 ≤ (c : 𝕜) * star (x 1) * x 1 := by
      rw [mul_assoc]; exact mul_nonneg hc0.le (hnonneg _)
    exact add_pos_of_pos_of_nonneg hterm1 hterm2
  · have hterm1 : 0 ≤ (a : 𝕜) * star (x 0 + (b : 𝕜) * x 1) * (x 0 + (b : 𝕜) * x 1) := by
      rw [mul_assoc]; exact mul_nonneg ha0.le (hnonneg _)
    have hterm2 : 0 < (c : 𝕜) * star (x 1) * x 1 := by
      rw [mul_assoc]; exact mul_pos hc0 (hpos_sq hx1)
    exact add_pos_of_nonneg_of_pos hterm1 hterm2

/-- **Non-commuting `2 × 2` strict supermodularity witness**: `Q = [[2, 1], [1, 2]]`,
`P = [[5, 1], [1, 3]]`, and `B = [[1, 1], [1, 2]]` are positive definite, satisfy `Q < P` and
pairwise non-commutativity (`Q * P ≠ P * Q`, `Q * B ≠ B * Q`, `P * B ≠ B * P`), and achieve strict
supermodularity `P.det + (Q + B).det = 22 < 29 = (P + B).det + Q.det`. -/
theorem detSupermodularity_noncommuting_witness_finTwo (𝕜 : Type*) [RCLike 𝕜] :
    let Q := detSupermodWitnessQ 𝕜
    let P := detSupermodWitnessP 𝕜
    let B := detSupermodWitnessB 𝕜
    Q.PosDef ∧ P.PosDef ∧ B.PosDef ∧ Q < P ∧
      Q * P ≠ P * Q ∧ Q * B ≠ B * Q ∧ P * B ≠ B * P ∧
      P.det + (Q + B).det = 22 ∧ (P + B).det + Q.det = 29 ∧
      P.det + (Q + B).det < (P + B).det + Q.det := by
  dsimp only
  let Q := detSupermodWitnessQ 𝕜
  let P := detSupermodWitnessP 𝕜
  let B := detSupermodWitnessB 𝕜
  have hQ_herm : Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hQ_pd : Q.PosDef := posDef_finTwo_of_sq_sum hQ_herm (a := 2) (b := 1 / 2) (c := 3 / 2)
      (by norm_num) (by norm_num) fun x ↦ by
    simp only [Q, dotProduct, mulVec, Fin.sum_univ_two, detSupermodWitnessQ_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_add,
      star_mul, RCLike.star_def, RCLike.conj_ofReal]
    push_cast; ring
  have hB_pd : B.PosDef := posDef_finTwo_of_sq_sum hB_herm (a := 1) (b := 1) (c := 1)
      (by norm_num) (by norm_num) fun x ↦ by
    simp only [B, dotProduct, mulVec, Fin.sum_univ_two, detSupermodWitnessB_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_add,
      star_mul, RCLike.star_def, RCLike.conj_ofReal]
    push_cast; ring
  have hdiff : P - Q = diagonal ![((3 : 𝕜)), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q] <;> norm_num
  have hQP_le : Q ≤ P := by
    rw [Matrix.le_iff, hdiff, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hQP_ne : Q ≠ P := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 0) h
    simp [Q, P] at h00
  have hQP_lt : Q < P := lt_of_le_of_ne hQP_le hQP_ne
  have hP_pd : P.PosDef := add_sub_cancel Q P ▸ hQ_pd.add_posSemidef (Matrix.le_iff.mp hQP_le)
  have hnc_QP : Q * P ≠ P * Q := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 1) h
    simp [Q, P, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  have hnc_QB : Q * B ≠ B * Q := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 1) h
    simp [Q, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hnc_PB : P * B ≠ B * P := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 1) h
    simp [P, B, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  have hlhs : P.det + (Q + B).det = (22 : 𝕜) := by
    simp [P, Q, B, det_fin_two]; norm_num
  have hrhs : (P + B).det + Q.det = (29 : 𝕜) := by
    simp [P, Q, B, det_fin_two]; norm_num
  refine ⟨hQ_pd, hP_pd, hB_pd, hQP_lt, hnc_QP, hnc_QB, hnc_PB, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact_mod_cast (by norm_num : (22 : ℝ) < 29)

/-- Hermitian indefinite `2 × 2` matrix `diag(1, -1)`, used to witness failure of determinant
supermodularity when `B` is not positive semidefinite. -/
def detSupermodIndefB (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  diagonal ![1, (-1 : 𝕜)]

/-- Definitional expansion of `Matrix.detSupermodIndefB`. -/
theorem detSupermodIndefB_def (𝕜 : Type*) [RCLike 𝕜] :
    detSupermodIndefB 𝕜 = diagonal ![1, (-1 : 𝕜)] := by rfl

/-- Entrywise evaluation of `Matrix.detSupermodIndefB`. -/
@[simp, grind =] theorem detSupermodIndefB_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) :
    detSupermodIndefB 𝕜 i j = diagonal ![1, (-1 : 𝕜)] i j := by rfl

/-- **Counterexample when `B` is not positive semidefinite**: for `Q = diag(2, 2)`,
`P = diag(4, 2)`, and indefinite Hermitian `B = diag(1, -1)`, we have `0 < Q ≤ P`,
`(Q + B).PosDef`, `(P + B).PosDef`, `B.IsHermitian`, `¬ B.PosSemidef`, yet
`(P + B).det + Q.det = 9 < 11 = P.det + (Q + B).det`. -/
theorem detSupermodularity_not_posSemidef_B_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 2]
    let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![4, 2]
    let B := detSupermodIndefB 𝕜
    Q.PosDef ∧ P.PosDef ∧ Q ≤ P ∧ (Q + B).PosDef ∧ (P + B).PosDef ∧
      B.IsHermitian ∧ ¬ B.PosSemidef ∧
      (P + B).det + Q.det < P.det + (Q + B).det := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 2]
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![4, 2]
  let B := detSupermodIndefB 𝕜
  have hQ : Q.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP : P.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hQP : Q ≤ P := by
    dsimp only [Q, P]
    rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hQB : (Q + B).PosDef := by
    rw [show Q + B = diagonal ![3, (1 : 𝕜)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, B] <;> norm_num]
    exact posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hPB : (P + B).PosDef := by
    rw [show P + B = diagonal ![5, (1 : 𝕜)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, B] <;> norm_num]
    exact posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hBherm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hBnot : ¬ B.PosSemidef := fun hpsd ↦ by
    rw [show B = diagonal ![1, (-1 : 𝕜)] from detSupermodIndefB_def 𝕜] at hpsd
    have h1 := (posSemidef_diagonal_iff.mp hpsd) 1
    norm_num at h1
  have hval : (P + B).det + Q.det = (9 : 𝕜) ∧ P.det + (Q + B).det = (11 : 𝕜) := by
    simp [Q, P, B, det_fin_two]; constructor <;> norm_num
  refine ⟨hQ, hP, hQP, hQB, hPB, hBherm, hBnot, ?_⟩
  rw [hval.1, hval.2]
  exact_mod_cast (by norm_num : (9 : ℝ) < 11)

/-- **Counterexample when `Q ≤ P` fails**: for `Q = diag(1, 3)`, `P = diag(2, 1)`, and
`B = diag(2, 1)`, all three matrices are positive definite, `¬ Q ≤ P`, and
`(P + B).det + Q.det = 11 < 14 = P.det + (Q + B).det`. -/
theorem detSupermodularity_not_le_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 3]
    let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 1]
    Q.PosDef ∧ P.PosDef ∧ B.PosDef ∧ ¬ Q ≤ P ∧
      (P + B).det + Q.det < P.det + (Q + B).det := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 3]
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 1]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 1]
  have hQ : Q.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP : P.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hnot : ¬ Q ≤ P := fun hle ↦ by
    dsimp only [Q, P] at hle
    rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff] at hle
    have h1 := hle 1
    norm_num at h1
  have hval : (P + B).det + Q.det = (11 : 𝕜) ∧ P.det + (Q + B).det = (14 : 𝕜) := by
    simp [Q, P, B]; constructor <;> norm_num
  refine ⟨hQ, hP, hB, hnot, ?_⟩
  rw [hval.1, hval.2]
  exact_mod_cast (by norm_num : (11 : ℝ) < 14)

end Witnesses

end Matrix
