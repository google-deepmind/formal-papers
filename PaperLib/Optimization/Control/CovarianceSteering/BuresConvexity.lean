module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Variational Bures–Wasserstein Convexity and Kullback–Leibler Covariance Coercivity

Semidefinite variational representations and joint convexity of the Bures–Wasserstein functional on
arbitrary positive-semidefinite covariance cones, together with strict convexity, global lower
bounds, unique attainment, and sublevel compactness of the Kullback–Leibler covariance regularizer
`PaperLib.Matrix.klCovReg W S = (W * S).trace - Real.log S.det` on the positive-definite cone.

## Main declarations

- **Variational block-PSD representations**:
  `PaperLib.Matrix.isGreatest_trace_fromBlocks_posSemidef`,
  `PaperLib.MeasureTheory.isLeast_gaussianWassersteinSq_fromBlocks`.
- **Joint concavity of Bures fidelity & joint convexity of `TauCeti.gaussianWassersteinSq`**:
  `PaperLib.Matrix.concaveOn_trace_sqrt_mul_sqrt_posSemidef`,
  `PaperLib.MeasureTheory.convexOn_gaussianWassersteinSq_cov`,
  `PaperLib.MeasureTheory.convexOn_gaussianWassersteinSq`.
- **Kullback–Leibler covariance regularizer & coercivity**:
  `PaperLib.Matrix.klCovReg`, `PaperLib.Matrix.klCovReg_def`, `PaperLib.Matrix.klCovReg_inv_self`,
  `PaperLib.Matrix.klCovReg_one_one`, `PaperLib.Matrix.card_add_log_det_le_klCovReg`,
  `PaperLib.Matrix.klCovReg_eq_card_add_log_det_iff`,
  `PaperLib.Matrix.strictConvexOn_klCovReg_posDef`, `PaperLib.Matrix.convexOn_klCovReg_posDef`,
  `PaperLib.Matrix.isCompact_posDef_klCovReg_le`.
- **Two-dimensional non-commuting, boundary, and sharpness witnesses (`Fin 2`)**:
  `PaperLib.MeasureTheory.strictConvex_gaussianWassersteinSq_rankOne_finTwo`,
  `PaperLib.Matrix.strictConvex_klCovReg_noncomm_finTwo`,
  `PaperLib.Matrix.not_isCompact_posDef_klCovReg_zero_le_finTwo`.

## References

* Haruto Nakashima, Siddhartha Ganguly, Kenji Kashima, *Unbalanced Optimal Transport and Density
  Control for Discrete-Time Linear Systems*, arXiv:2605.06391 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped Matrix MatrixOrder

/-! ### 1. Variational Block-PSD Representation of Bures Fidelity and `gaussianWassersteinSq` -/

namespace PaperLib.Matrix

section BuresVariational

private lemma convex_setOf_posSemidef {ι : Type*} :
    Convex ℝ {S : Matrix ι ι ℝ | S.PosSemidef} := by
  rw [convex_iff_forall_pos]
  intro A hA B hB a b ha hb _
  exact (hA.smul ha.le).add (hB.smul hb.le)

variable {ι : Type*} [Fintype ι]
attribute [local instance] Classical.decEq

private lemma posSemidef_fromBlocks_factor {S₁ S₂ : Matrix ι ι ℝ} (L M Q : Matrix ι ι ℝ)
    (hLL : L * Lᵀ = S₁) (hMM : M * Mᵀ = S₂) (hQQ : Q * Qᵀ = 1) :
    (Matrix.fromBlocks S₁ (L * (M * Q)ᵀ) (L * (M * Q)ᵀ)ᵀ S₂).PosSemidef := by
  let N : Matrix ι ι ℝ := M * Q
  have hNN : N * Nᵀ = S₂ := by
    calc N * Nᵀ = M * (Q * Qᵀ) * Mᵀ := by simp only [N, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S₂ := by rw [hQQ, Matrix.mul_one, hMM]
  let F : Matrix (ι ⊕ ι) ι ℝ := Matrix.of fun k j ↦
    match k with
    | Sum.inl i => L i j
    | Sum.inr i => N i j
  have hFF : F * Fᴴ = Matrix.fromBlocks S₁ (L * Nᵀ) (L * Nᵀ)ᵀ S₂ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j)
    · simpa [F, Matrix.mul_apply] using congrFun (congrFun hLL i) j
    · simp [F, Matrix.mul_apply]
    · simp [F, Matrix.mul_apply]
    · simpa [F, Matrix.mul_apply] using congrFun (congrFun hNN i) j
  change (Matrix.fromBlocks S₁ (L * Nᵀ) (L * Nᵀ)ᵀ S₂).PosSemidef
  rw [← hFF]
  exact Matrix.posSemidef_self_mul_conjTranspose F

/-- **Variational block-PSD representation of the Bures fidelity**: for arbitrary positive
semidefinite matrices `S₁, S₂ : Matrix ι ι ℝ`, `(CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace`
is the greatest value of `C.trace` over all cross-covariance matrices `C` with
`(Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef`. -/
theorem isGreatest_trace_fromBlocks_posSemidef {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    IsGreatest {t : ℝ | ∃ C : Matrix ι ι ℝ,
        (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef ∧ C.trace = t}
      (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace := by
  refine ⟨?_, ?_⟩
  · let L := CFC.sqrt S₁
    let M := CFC.sqrt S₂
    have hLL : L * Lᵀ = S₁ := hS₁.sqrt_mul_transpose_sqrt
    have hMM : M * Mᵀ = S₂ := hS₂.sqrt_mul_transpose_sqrt
    obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
    have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    refine ⟨L * (M * Q)ᵀ, posSemidef_fromBlocks_factor L M Q hLL hMM hQQ, ?_⟩
    have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm L M
    rw [hLL, hMM] at hbr
    calc (L * (M * Q)ᵀ).trace
        = ((L * (M * Q)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (M * Q * Lᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Lᵀ * (M * Q)).trace := Matrix.trace_mul_comm (M * Q) Lᵀ
      _ = (Lᵀ * M * Q).trace := by rw [Matrix.mul_assoc]
      _ = Matrix.nuclearNorm (Lᵀ * M) := (Matrix.mem_traceMaximizerSet_iff.mp hQmax).2
      _ = (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace := hbr.symm
  · rintro _ ⟨C, hpsd, rfl⟩
    exact (le_abs_self C.trace).trans
      (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hpsd)

/-- **Joint concavity of the Bures fidelity** on the product positive-semidefinite cone
`{p : Matrix ι ι ℝ × Matrix ι ι ℝ | p.1.PosSemidef ∧ p.2.PosSemidef}`. -/
theorem concaveOn_trace_sqrt_mul_sqrt_posSemidef :
    ConcaveOn ℝ {p : Matrix ι ι ℝ × Matrix ι ι ℝ | p.1.PosSemidef ∧ p.2.PosSemidef}
      (fun p ↦ (CFC.sqrt (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1)).trace) := by
  refine ⟨convex_setOf_posSemidef.prod convex_setOf_posSemidef, ?_⟩
  intro p hp q hq a b ha hb hab
  obtain ⟨C₁, hC₁_psd, hC₁_tr⟩ := (isGreatest_trace_fromBlocks_posSemidef hp.1 hp.2).1
  obtain ⟨C₂, hC₂_psd, hC₂_tr⟩ := (isGreatest_trace_fromBlocks_posSemidef hq.1 hq.2).1
  let C : Matrix ι ι ℝ := a • C₁ + b • C₂
  have hblk_eq :
      Matrix.fromBlocks (a • p.1 + b • q.1) C Cᵀ (a • p.2 + b • q.2) =
        a • Matrix.fromBlocks p.1 C₁ C₁ᵀ p.2 + b • Matrix.fromBlocks q.1 C₂ C₂ᵀ q.2 := by
    ext (i | i) (j | j) <;> simp [C]
  have hblk_psd : (Matrix.fromBlocks (a • p.1 + b • q.1) C Cᵀ (a • p.2 + b • q.2)).PosSemidef := by
    rw [hblk_eq]
    exact (hC₁_psd.smul ha).add (hC₂_psd.smul hb)
  have hmax := (isGreatest_trace_fromBlocks_posSemidef
    ((hp.1.smul ha).add (hq.1.smul hb)) ((hp.2.smul ha).add (hq.2.smul hb))).2 ⟨C, hblk_psd, rfl⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  calc a * (CFC.sqrt (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1)).trace +
          b * (CFC.sqrt (CFC.sqrt q.1 * q.2 * CFC.sqrt q.1)).trace
      = C.trace := by
        simp [C, Matrix.trace_add, Matrix.trace_smul, hC₁_tr, hC₂_tr]
    _ ≤ _ := hmax

end BuresVariational

end PaperLib.Matrix

namespace PaperLib.MeasureTheory

section GaussianWassersteinConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Variational block-PSD representation of `TauCeti.gaussianWassersteinSq`**: for arbitrary
positive-semidefinite covariances `S₁, S₂` and means `m₁, m₂`, `gaussianWassersteinSq m₁ m₂ S₁ S₂`
is the least value of `‖m₁ - m₂‖ ^ 2 + S₁.trace + S₂.trace - 2 * C.trace` over all `C` with
`(Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef`. -/
theorem isLeast_gaussianWassersteinSq_fromBlocks {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (m₁ m₂ : EuclideanSpace ℝ ι) :
    IsLeast {v : ℝ | ∃ C : Matrix ι ι ℝ, (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef ∧
        ‖m₁ - m₂‖ ^ 2 + S₁.trace + S₂.trace - 2 * C.trace = v}
      (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  have hmax := PaperLib.Matrix.isGreatest_trace_fromBlocks_posSemidef hS₁ hS₂
  have hdec : (Classical.decEq ι : DecidableEq ι) = ‹DecidableEq ι› := Subsingleton.elim _ _
  rw [hdec] at hmax
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC_psd, hC_tr⟩ := hmax.1
    exact ⟨C, hC_psd, by rw [TauCeti.gaussianWassersteinSq_def, hC_tr]⟩
  · rintro _ ⟨C, hC_psd, rfl⟩
    have hle := hmax.2 ⟨C, hC_psd, rfl⟩
    rw [TauCeti.gaussianWassersteinSq_def]
    linarith

/-- **Joint convexity of `TauCeti.gaussianWassersteinSq` in the covariance pair** on
`{p : Matrix ι ι ℝ × Matrix ι ι ℝ | p.1.PosSemidef ∧ p.2.PosSemidef}` for fixed means `m₁, m₂`. -/
theorem convexOn_gaussianWassersteinSq_cov (m₁ m₂ : EuclideanSpace ℝ ι) :
    ConvexOn ℝ {p : Matrix ι ι ℝ × Matrix ι ι ℝ | p.1.PosSemidef ∧ p.2.PosSemidef}
      (fun p ↦ TauCeti.gaussianWassersteinSq m₁ m₂ p.1 p.2) := by
  have hconc0 := PaperLib.Matrix.concaveOn_trace_sqrt_mul_sqrt_posSemidef (ι := ι)
  have hdec : (Classical.decEq ι : DecidableEq ι) = ‹DecidableEq ι› := Subsingleton.elim _ _
  rw [hdec] at hconc0
  refine ⟨hconc0.1, ?_⟩
  intro p hp q hq a b ha hb hab
  have hconc := hconc0.2 hp hq ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    TauCeti.gaussianWassersteinSq_def, Matrix.trace_add, Matrix.trace_smul] at hconc ⊢
  have hmean : (a + b) * ‖m₁ - m₂‖ ^ 2 = ‖m₁ - m₂‖ ^ 2 := by rw [hab, one_mul]
  linarith

/-- **Joint convexity of `TauCeti.gaussianWassersteinSq` in both means and covariances** on
`{p : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × (EuclideanSpace ℝ ι × Matrix ι ι ℝ) |
  p.1.2.PosSemidef ∧ p.2.2.PosSemidef}`. -/
theorem convexOn_gaussianWassersteinSq :
    ConvexOn ℝ
      {p : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × (EuclideanSpace ℝ ι × Matrix ι ι ℝ) |
        p.1.2.PosSemidef ∧ p.2.2.PosSemidef}
      (fun p ↦ TauCeti.gaussianWassersteinSq p.1.1 p.2.1 p.1.2 p.2.2) := by
  have hconc0 := PaperLib.Matrix.concaveOn_trace_sqrt_mul_sqrt_posSemidef (ι := ι)
  have hdec : (Classical.decEq ι : DecidableEq ι) = ‹DecidableEq ι› := Subsingleton.elim _ _
  rw [hdec] at hconc0
  refine ⟨?_, ?_⟩
  · rw [convex_iff_forall_pos]
    intro p hp q hq a b ha hb _
    exact ⟨(hp.1.smul ha.le).add (hq.1.smul hb.le), (hp.2.smul ha.le).add (hq.2.smul hb.le)⟩
  · intro p hp q hq a b ha hb hab
    have hconc := hconc0.2 (x := (p.1.2, p.2.2)) hp (y := (q.1.2, q.2.2)) hq ha hb hab
    have hnorm_tri :
        ‖(a • p.1.1 + b • q.1.1) - (a • p.2.1 + b • q.2.1)‖ ≤
          a * ‖p.1.1 - p.2.1‖ + b * ‖q.1.1 - q.2.1‖ := by
      calc ‖(a • p.1.1 + b • q.1.1) - (a • p.2.1 + b • q.2.1)‖
          = ‖a • (p.1.1 - p.2.1) + b • (q.1.1 - q.2.1)‖ := by
            congr 1; module
        _ ≤ ‖a • (p.1.1 - p.2.1)‖ + ‖b • (q.1.1 - q.2.1)‖ := norm_add_le _ _
        _ = a * ‖p.1.1 - p.2.1‖ + b * ‖q.1.1 - q.2.1‖ := by
            rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
    have hnorm_sq :
        ‖(a • p.1.1 + b • q.1.1) - (a • p.2.1 + b • q.2.1)‖ ^ 2 ≤
          a * ‖p.1.1 - p.2.1‖ ^ 2 + b * ‖q.1.1 - q.2.1‖ ^ 2 := by
      have hsq1 :
          ‖(a • p.1.1 + b • q.1.1) - (a • p.2.1 + b • q.2.1)‖ ^ 2 ≤
            (a * ‖p.1.1 - p.2.1‖ + b * ‖q.1.1 - q.2.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2
      have hsq2 :
          (a * ‖p.1.1 - p.2.1‖ + b * ‖q.1.1 - q.2.1‖) ^ 2 ≤
            a * ‖p.1.1 - p.2.1‖ ^ 2 + b * ‖q.1.1 - q.2.1‖ ^ 2 := by
        have hdiff :
            a * ‖p.1.1 - p.2.1‖ ^ 2 + b * ‖q.1.1 - q.2.1‖ ^ 2 -
              (a * ‖p.1.1 - p.2.1‖ + b * ‖q.1.1 - q.2.1‖) ^ 2 =
            a * b * (‖p.1.1 - p.2.1‖ - ‖q.1.1 - q.2.1‖) ^ 2 := by
          calc a * ‖p.1.1 - p.2.1‖ ^ 2 + b * ‖q.1.1 - q.2.1‖ ^ 2 -
                  (a * ‖p.1.1 - p.2.1‖ + b * ‖q.1.1 - q.2.1‖) ^ 2
              = (a + b) * (a * ‖p.1.1 - p.2.1‖ ^ 2 + b * ‖q.1.1 - q.2.1‖ ^ 2) -
                  (a * ‖p.1.1 - p.2.1‖ + b * ‖q.1.1 - q.2.1‖) ^ 2 := by
                rw [hab, one_mul]
            _ = a * b * (‖p.1.1 - p.2.1‖ - ‖q.1.1 - q.2.1‖) ^ 2 := by ring
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖p.1.1 - p.2.1‖ - ‖q.1.1 - q.2.1‖))]
      exact hsq1.trans hsq2
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      TauCeti.gaussianWassersteinSq_def, Matrix.trace_add, Matrix.trace_smul] at hconc ⊢
    linarith

end GaussianWassersteinConvexity

end PaperLib.MeasureTheory

/-! ### 2. Kullback–Leibler Covariance Regularizer, Strict Convexity, and Compactness -/

namespace PaperLib.Matrix

section KLCovReg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Kullback–Leibler covariance regularizer** `Φ_W(S) := tr(W S) - log(det S)` for a precision
weight matrix `W` and covariance matrix `S`. -/
def klCovReg (W S : Matrix ι ι ℝ) : ℝ :=
  (W * S).trace - Real.log S.det

/-- Definitional unfolding of `PaperLib.Matrix.klCovReg`. -/
theorem klCovReg_def (W S : Matrix ι ι ℝ) :
    klCovReg W S = (W * S).trace - Real.log S.det := by rfl

/-- At `S = W⁻¹` for positive-definite `W`, `klCovReg W W⁻¹ = card ι + log(det W)`. -/
@[simp, grind =]
theorem klCovReg_inv_self {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    klCovReg W W⁻¹ = Fintype.card ι + Real.log W.det := by
  have hu : IsUnit W.det := isUnit_iff_ne_zero.mpr hW.det_pos.ne'
  rw [klCovReg_def, Matrix.mul_nonsing_inv W hu, Matrix.trace_one, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', Real.log_inv, sub_neg_eq_add]

/-- At the identity matrices `W = 1` and `S = 1`, `klCovReg 1 1 = card ι`. -/
@[simp, grind =]
theorem klCovReg_one_one : klCovReg (1 : Matrix ι ι ℝ) 1 = Fintype.card ι := by
  simp [klCovReg_def, Matrix.trace_one]

private lemma sqrt_posDef_sandwich {W S : Matrix ι ι ℝ} (hW : W.PosDef) (hS : S.PosDef) :
    (CFC.sqrt W * S * CFC.sqrt W).PosDef ∧
      (CFC.sqrt W * S * CFC.sqrt W).trace = (W * S).trace ∧
      Real.log (CFC.sqrt W * S * CFC.sqrt W).det = Real.log W.det + Real.log S.det ∧
      (CFC.sqrt W * S * CFC.sqrt W = 1 ↔ S = W⁻¹) := by
  let C := CFC.sqrt W
  have hC_psd : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)
  have hCt : Cᴴ = C := hC_psd.isHermitian.eq
  have hCC : C * C = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hC_det : C.det ≠ 0 := fun h0 ↦ by
    have hp := hW.det_pos
    rw [← hCC, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det
  have hC_inj : Function.Injective C.vecMul := by
    intro x y hxy
    dsimp only at hxy
    calc x = x ᵥ* (C * C⁻¹) := by rw [Matrix.mul_nonsing_inv C hCu, Matrix.vecMul_one]
      _ = (x ᵥ* C) ᵥ* C⁻¹ := by rw [Matrix.vecMul_vecMul]
      _ = (y ᵥ* C) ᵥ* C⁻¹ := by rw [hxy]
      _ = y ᵥ* (C * C⁻¹) := by rw [← Matrix.vecMul_vecMul]
      _ = y := by rw [Matrix.mul_nonsing_inv C hCu, Matrix.vecMul_one]
  have hM_pd : (C * S * C).PosDef := by
    simpa only [hCt] using hS.mul_mul_conjTranspose_same (B := C) hC_inj
  have hM_tr : (C * S * C).trace = (W * S).trace := by
    rw [show C = CFC.sqrt W from rfl, hW.posSemidef.trace_sqrt_mul_mul_sqrt S,
      Matrix.trace_mul_comm]
  have hdet_eq : (C * S * C).det = W.det * S.det := by
    calc (C * S * C).det = (C.det * C.det) * S.det := by simp only [Matrix.det_mul]; ring
      _ = W.det * S.det := by rw [← Matrix.det_mul, hCC]
  have hM_log : Real.log (C * S * C).det = Real.log W.det + Real.log S.det := by
    rw [hdet_eq, Real.log_mul hW.det_pos.ne' hS.det_pos.ne']
  have hWinv : W⁻¹ = C⁻¹ * C⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc W * (C⁻¹ * C⁻¹) = C * (C * C⁻¹) * C⁻¹ := by simp only [← hCC, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv C hCu, Matrix.mul_one, Matrix.mul_nonsing_inv C hCu]
  have heq_iff : C * S * C = 1 ↔ S = W⁻¹ := by
    refine ⟨fun h1 ↦ ?_, fun hSW ↦ ?_⟩
    · rw [hWinv]
      calc S = (C⁻¹ * C) * S * (C * C⁻¹) := by
            rw [Matrix.nonsing_inv_mul C hCu, Matrix.mul_nonsing_inv C hCu, Matrix.one_mul,
              Matrix.mul_one]
        _ = C⁻¹ * (C * S * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C⁻¹ * C⁻¹ := by rw [h1, Matrix.mul_one]
    · rw [hSW, hWinv]
      calc C * (C⁻¹ * C⁻¹) * C = (C * C⁻¹) * (C⁻¹ * C) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv C hCu, Matrix.nonsing_inv_mul C hCu, Matrix.mul_one]
  exact ⟨hM_pd, hM_tr, hM_log, heq_iff⟩

/-- **Sharp global lower bound of `klCovReg`**: for positive-definite `W` and `S`,
`card ι + log(det W) ≤ klCovReg W S`. -/
theorem card_add_log_det_le_klCovReg {W S : Matrix ι ι ℝ} (hW : W.PosDef) (hS : S.PosDef) :
    (Fintype.card ι : ℝ) + Real.log W.det ≤ klCovReg W S := by
  obtain ⟨hM_pd, hM_tr, hM_log, _⟩ := sqrt_posDef_sandwich hW hS
  have htan := Matrix.log_det_le_trace_sub_card hM_pd
  rw [hM_tr, hM_log] at htan
  rw [klCovReg_def]
  linarith

/-- **Unique global minimizer characterization for `klCovReg`**: for positive-definite `W` and `S`,
`klCovReg W S = card ι + log(det W)` holds if and only if `S = W⁻¹`. -/
theorem klCovReg_eq_card_add_log_det_iff {W S : Matrix ι ι ℝ} (hW : W.PosDef) (hS : S.PosDef) :
    klCovReg W S = Fintype.card ι + Real.log W.det ↔ S = W⁻¹ := by
  obtain ⟨hM_pd, hM_tr, hM_log, heq_iff⟩ := sqrt_posDef_sandwich hW hS
  rw [← heq_iff, ← Matrix.log_det_eq_trace_sub_card_iff hM_pd, hM_tr, hM_log, klCovReg_def]
  constructor <;> intro h <;> linarith

/-- **Strict convexity of `klCovReg W`** on the positive-definite cone `{S | S.PosDef}` for every
matrix `W`. -/
theorem strictConvexOn_klCovReg_posDef (W : Matrix ι ι ℝ) :
    StrictConvexOn ℝ {S : Matrix ι ι ℝ | S.PosDef} (klCovReg W) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, ?_⟩
  intro A hA B hB hne a b ha hb hab
  have hlt := Matrix.neg_log_det_convex_combination_lt hA hB hne ha hb hab
  have htr : (W * (a • A + b • B)).trace = a * (W * A).trace + b * (W * B).trace := by
    simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
  simp only [smul_eq_mul, klCovReg_def] at hlt ⊢
  linarith

/-- Convexity of `klCovReg W` on the positive-definite cone `{S | S.PosDef}`. -/
theorem convexOn_klCovReg_posDef (W : Matrix ι ι ℝ) :
    ConvexOn ℝ {S : Matrix ι ι ℝ | S.PosDef} (klCovReg W) :=
  (strictConvexOn_klCovReg_posDef W).convexOn

private lemma trace_le_two_mul_trace_sub_log_det {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M.trace ≤ 2 * (M.trace - Real.log M.det) := by
  have hhalf_pd : ((1 / 2 : ℝ) • M).PosDef := hM.smul (by norm_num)
  have htan := Matrix.log_det_le_trace_sub_card hhalf_pd
  have hdet : ((1 / 2 : ℝ) • M).det = (1 / 2 : ℝ) ^ Fintype.card ι * M.det := Matrix.det_smul _ _
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ Fintype.card ι := pow_pos (by norm_num) _
  have hlog_pow : Real.log ((1 / 2 : ℝ) ^ Fintype.card ι) =
      -(Fintype.card ι : ℝ) * Real.log 2 := by
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  rw [hdet, Real.log_mul hpow_pos.ne' hM.det_pos.ne', hlog_pow, Matrix.trace_smul,
    smul_eq_mul] at htan
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hcard : (Fintype.card ι : ℝ) * (Real.log 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  linarith

private lemma abs_apply_le_trace_of_posSemidef {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : M.PosSemidef) (i j : α) : |M i j| ≤ M.trace := by
  classical
  have hsym : M j i = M i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq i) j
  have hsingle (a b : α) : Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by
    simp
  have hdiag (k : α) : 0 ≤ M k k := by
    have hq := hM.dotProduct_mulVec_nonneg (Pi.single k 1)
    simpa only [star_trivial, hsingle] using hq
  have hdiag_le (k : α) : M k k ≤ M.trace := by
    rw [Matrix.trace]
    exact Finset.single_le_sum (fun l _ ↦ hdiag l) (Finset.mem_univ k)
  have hplus : 0 ≤ M i i + M j j + 2 * M i j := by
    have hq := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
    simp only [star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsingle,
      hsym] at hq
    linarith
  have hminus : 0 ≤ M i i + M j j - 2 * M i j := by
    have hq := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
    simp only [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsingle,
      hsym] at hq
    linarith
  rw [abs_le]
  constructor <;> linarith [hdiag_le i, hdiag_le j]

/-- **Sublevel compactness of `klCovReg`**: when `W` is positive definite, every sublevel set
`{S : Matrix ι ι ℝ | S.PosDef ∧ klCovReg W S ≤ B}` is compact in `Matrix ι ι ℝ`. -/
theorem isCompact_posDef_klCovReg_le {W : Matrix ι ι ℝ} (hW : W.PosDef) (B : ℝ) :
    IsCompact {S : Matrix ι ι ℝ | S.PosDef ∧ klCovReg W S ≤ B} := by
  have hset_eq :
      {S : Matrix ι ι ℝ | S.PosDef ∧ klCovReg W S ≤ B} =
        {S : Matrix ι ι ℝ | S.PosSemidef} ∩
          {S : Matrix ι ι ℝ | Real.exp ((W * S).trace - B) ≤ S.det} := by
    ext S
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, klCovReg_def]
    refine ⟨fun ⟨hS, hle⟩ ↦ ⟨hS.posSemidef, ?_⟩, fun ⟨hpsd, hexp⟩ ↦ ?_⟩
    · simpa only [Real.exp_log hS.det_pos] using
        Real.exp_le_exp.mpr (by linarith : (W * S).trace - B ≤ Real.log S.det)
    · have hdet_pos : 0 < S.det := (Real.exp_pos _).trans_le hexp
      have hS_pd : S.PosDef := hpsd.posDef_iff_det_ne_zero.mpr hdet_pos.ne'
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      exact ⟨hS_pd, by linarith⟩
  have hclosed : IsClosed {S : Matrix ι ι ℝ | S.PosDef ∧ klCovReg W S ≤ B} := by
    rw [hset_eq]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_le (by fun_prop) continuous_id.matrix_det)
  let C := CFC.sqrt W
  have hCC : C * C = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hC_det : C.det ≠ 0 := fun h0 ↦ by
    have hp := hW.det_pos
    rw [← hCC, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det
  let R_M : ℝ := max (2 * (B - Real.log W.det)) 0
  have hRM_nn : 0 ≤ R_M := le_max_right _ _
  let K : ℝ := ∑ a : ι, ∑ b : ι, |C⁻¹ a b|
  let B_S : ℝ := R_M * K * K
  have hbox : IsCompact (Matrix.of ''
      (Set.univ.pi fun _ : ι ↦ Set.univ.pi fun _ : ι ↦ Set.Icc (-B_S) B_S)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))
  refine hbox.of_isClosed_subset hclosed fun S ⟨hS_pd, hS_le⟩ ↦ ⟨fun i j ↦ S i j, fun i _ j _ ↦ ?_,
    by ext i j; rfl⟩
  obtain ⟨hM_pd, hM_tr, hM_log, _⟩ := sqrt_posDef_sandwich hW hS_pd
  let M := C * S * C
  have hM_bound : M.trace ≤ R_M := by
    have h1 : M.trace ≤ 2 * (M.trace - Real.log M.det) := trace_le_two_mul_trace_sub_log_det hM_pd
    have h2 : M.trace - Real.log M.det ≤ B - Real.log W.det := by
      change (CFC.sqrt W * S * CFC.sqrt W).trace -
        Real.log (CFC.sqrt W * S * CFC.sqrt W).det ≤ _
      rw [hM_tr, hM_log]
      rw [klCovReg_def] at hS_le
      linarith
    exact (h1.trans (by linarith)).trans (le_max_left _ _)
  have hS_recover : S = C⁻¹ * M * C⁻¹ := by
    calc S = (C⁻¹ * C) * S * (C * C⁻¹) := by
          rw [Matrix.nonsing_inv_mul C hCu, Matrix.mul_nonsing_inv C hCu, Matrix.one_mul,
            Matrix.mul_one]
      _ = C⁻¹ * M * C⁻¹ := by simp only [M, Matrix.mul_assoc]
  have hK_row (r : ι) : ∑ a : ι, |C⁻¹ r a| ≤ K :=
    Finset.single_le_sum (f := fun r' : ι ↦ ∑ a : ι, |C⁻¹ r' a|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
  have hK_col (c : ι) : ∑ b : ι, |C⁻¹ b c| ≤ K := by
    change ∑ b : ι, |C⁻¹ b c| ≤ ∑ b : ι, ∑ a : ι, |C⁻¹ b a|
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact Finset.single_le_sum (f := fun c' : ι ↦ ∑ b : ι, |C⁻¹ b c'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have habs : |S i j| ≤ B_S := by
    have hentry : S i j = ∑ a : ι, ∑ b : ι, C⁻¹ i a * M a b * C⁻¹ b j := by
      rw [hS_recover]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hentry]
    calc |∑ a : ι, ∑ b : ι, C⁻¹ i a * M a b * C⁻¹ b j|
        ≤ ∑ a : ι, |∑ b : ι, C⁻¹ i a * M a b * C⁻¹ b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : ι, ∑ b : ι, |C⁻¹ i a * M a b * C⁻¹ b j| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : ι, ∑ b : ι, |C⁻¹ i a| * R_M * |C⁻¹ b j| := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((abs_apply_le_trace_of_posSemidef hM_pd.posSemidef a b).trans hM_bound)
              (abs_nonneg _))
            (abs_nonneg _)
      _ = R_M * (∑ a : ι, |C⁻¹ i a|) * (∑ b : ι, |C⁻¹ b j|) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ R_M * K * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hK_row i) hRM_nn) (hK_col j)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hRM_nn hK_nn)
  exact abs_le.mp habs

end KLCovReg

end PaperLib.Matrix

/-! ### 3. Two-Dimensional Non-Commuting, Boundary, and Sharpness Witnesses (`Fin 2`) -/

section FinTwoWitnesses

namespace PaperLib.MeasureTheory

/-- **Strict joint convexity of `TauCeti.gaussianWassersteinSq` on rank-one boundary covariances**
in `Matrix (Fin 2) (Fin 2) ℝ`: `P₁ = diag(1, 0)` and `P₂ = diag(0, 1)` satisfy
`gaussianWassersteinSq 0 0 P₁ P₂ = gaussianWassersteinSq 0 0 P₂ P₁ = 2`, while at the midpoint
`((P₁ + P₂)/2, (P₂ + P₁)/2) = (I/2, I/2)` the distance vanishes (`0 < 2`). -/
theorem strictConvex_gaussianWassersteinSq_rankOne_finTwo :
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    P₁.PosSemidef ∧ P₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq 0 0 P₁ P₂ = 2 ∧
      TauCeti.gaussianWassersteinSq 0 0 P₂ P₁ = 2 ∧
      TauCeti.gaussianWassersteinSq 0 0
        ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂) ((1 / 2 : ℝ) • P₂ + (1 / 2 : ℝ) • P₁) = 0 := by
  intro P₁ P₂
  have hP₁ : P₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP₂ : P₂.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have h12 : TauCeti.gaussianWassersteinSq 0 0 P₁ P₂ = 2 :=
    _root_.MeasureTheory.wassersteinEDist_two_rankOne_orthogonal_fin_two.2.2.1
  have h21 : TauCeti.gaussianWassersteinSq 0 0 P₂ P₁ = 2 := by
    rw [_root_.MeasureTheory.gaussianWassersteinSq_comm hP₂ hP₁, h12]
  have hmid_eq : (1 / 2 : ℝ) • P₂ + (1 / 2 : ℝ) • P₁ = (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂ :=
    add_comm _ _
  have hmid_psd : ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂).PosSemidef :=
    (hP₁.smul (by norm_num)).add (hP₂.smul (by norm_num))
  exact ⟨hP₁, hP₂, h12, h21, by
    rw [hmid_eq, _root_.MeasureTheory.gaussianWassersteinSq_self hmid_psd]⟩

end PaperLib.MeasureTheory

namespace PaperLib.Matrix

/-- **Strict convexity witness for `klCovReg` on non-commuting positive-definite `2 × 2` matrices**:
`S₁ = diag(2, 1)` and `S₂ = [[2, 1], [1, 2]]` are positive definite, do not commute, and satisfy
strict midpoint convexity `klCovReg 1 ((S₁ + S₂)/2) < (klCovReg 1 S₁ + klCovReg 1 S₂) / 2`. -/
theorem strictConvex_klCovReg_noncomm_finTwo :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    S₁.PosDef ∧ S₂.PosDef ∧ ¬ Commute S₁ S₂ ∧
      klCovReg 1 ((1 / 2 : ℝ) • S₁ + (1 / 2 : ℝ) • S₂) <
        (1 / 2 : ℝ) * klCovReg 1 S₁ + (1 / 2 : ℝ) * klCovReg 1 S₂ := by
  intro S₁ S₂
  have hS₁ : S₁.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hS₂ : S₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S₂]) ?_
    intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hexp : star x ⬝ᵥ S₂ *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [S₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hexp]
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hnc : ¬ Commute S₁ S₂ := by
    intro hc
    have h01 := congrFun (congrFun hc.eq 0) 1
    simp [S₁, S₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hne : S₁ ≠ S₂ := fun h ↦ hnc (h ▸ Commute.refl S₁)
  exact ⟨hS₁, hS₂, hnc,
    (strictConvexOn_klCovReg_posDef 1).2 hS₁ hS₂ hne (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Sharpness of `W.PosDef` in `isCompact_posDef_klCovReg_le`**: for `W = 0` (`PosSemidef` but
not `PosDef` on `Fin 2`), `{S | S.PosDef ∧ klCovReg 0 S ≤ 0}` contains arbitrarily large positive
multiples of the identity and is therefore non-compact. -/
theorem not_isCompact_posDef_klCovReg_zero_le_finTwo :
    (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (∀ R : ℝ, ∃ S : Matrix (Fin 2) (Fin 2) ℝ,
        S.PosDef ∧ klCovReg 0 S ≤ 0 ∧ R < S 0 0) ∧
      ¬ IsCompact {S : Matrix (Fin 2) (Fin 2) ℝ | S.PosDef ∧ klCovReg 0 S ≤ 0} := by
  have hunb : ∀ R : ℝ, ∃ S : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧ klCovReg 0 S ≤ 0 ∧ R < S 0 0 := by
    intro R
    let t : ℝ := max R 1 + 1
    have ht1 : 1 < t := by dsimp [t]; linarith [le_max_right R 1]
    have htR : R < t := by dsimp [t]; linarith [le_max_left R 1]
    refine ⟨t • (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.PosDef.one.smul (by linarith), ?_, ?_⟩
    · rw [klCovReg_def, Matrix.zero_mul, Matrix.trace_zero, zero_sub, neg_nonpos,
        Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact Real.log_nonneg (by nlinarith)
    · simpa using htR
  refine ⟨Matrix.PosSemidef.zero, fun h ↦ by simpa using h.det_pos, hunb, fun hcomp ↦ ?_⟩
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      {S : Matrix (Fin 2) (Fin 2) ℝ | S.PosDef ∧ klCovReg 0 S ≤ 0} :=
    ⟨Matrix.PosDef.one, by simp [klCovReg_def]⟩
  have hcont : ContinuousOn (fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ S 0 0)
      {S : Matrix (Fin 2) (Fin 2) ℝ | S.PosDef ∧ klCovReg 0 S ≤ 0} :=
    ((continuous_apply 0).comp (continuous_apply 0)).continuousOn
  obtain ⟨M, _, hmax⟩ := hcomp.exists_isMaxOn ⟨1, h1_mem⟩ hcont
  obtain ⟨S, hS_pd, hS_le, hgt⟩ := hunb (M 0 0)
  exact hgt.not_ge (hmax ⟨hS_pd, hS_le⟩)

end PaperLib.Matrix

end FinTwoWitnesses

end
