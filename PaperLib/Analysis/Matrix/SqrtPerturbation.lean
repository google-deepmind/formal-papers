module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.Gram.Perturbation
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Birman–Koplienko–Solomyak Square-Root Perturbation Bounds

This module proves the sharp constant-`1` Birman–Koplienko–Solomyak uniform `1/2`-Hölder
perturbation inequality for the principal positive square root `CFC.sqrt` on the positive cone of
Hilbert-space operators and finite-dimensional matrices over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

* For arbitrary nonnegative bounded operators `0 ≤ S` and `0 ≤ T` on any complete `𝕜`-inner
  product space `E`, operator monotonicity of `CFC.sqrt` and spectral shift control yield
  `‖CFC.sqrt S - CFC.sqrt T‖ ≤ √‖S - T‖`, sharpening the factor-`2` bound in
  `PaperLib.Analysis.InnerProductSpace.PositivePerturbation` to the optimal constant `1`.
* Combining this estimate with `TauCeti`'s Gram perturbation inequality yields the rectangular
  target- and source-Gram square-root bounds
  `‖CFC.sqrt (A ∘L A.adjoint) - CFC.sqrt (B ∘L B.adjoint)‖ ≤ √(‖A - B‖ * (‖A - B‖ + 2 * ‖B‖))`
  and the analogous formula for `A.adjoint ∘L A`.
* Lifting via `Matrix.toEuclideanCLM` gives the corresponding `Matrix.Norms.L2Operator` bounds
  on positive-semidefinite matrices `Matrix ι ι 𝕜` and rectangular Gram matrices `A * Aᴴ`
  (and `A * Aᵀ` over `ℝ`).
* Concrete `2 × 2` real witnesses verify equality attainment of constant `1`, strict separation
  from constant `2`, and nontriviality on non-commuting positive-semidefinite matrices.

## Main declarations

* `ContinuousLinearMap.cfcSqrt_add_smul_sub_le_sqrt_smul`: Loewner-shift bound
  `CFC.sqrt (A + δ • 1) - CFC.sqrt A ≤ √δ • 1`.
* `ContinuousLinearMap.norm_cfcSqrt_sub_le_of_nonneg_bks`: sharp constant-`1` operator BKS
  inequality `‖CFC.sqrt S - CFC.sqrt T‖ ≤ √‖S - T‖`.
* `ContinuousLinearMap.norm_cfcSqrt_self_comp_adjoint_sub_le`,
  `ContinuousLinearMap.norm_cfcSqrt_adjoint_comp_self_sub_le`: operator Gram square-root
  perturbation bounds.
* `Matrix.toEuclideanCLM_cfcSqrt_of_posSemidef`: `CFC.sqrt` compatibility with
  `Matrix.toEuclideanCLM` over arbitrary `[RCLike 𝕜]`.
* `Matrix.norm_cfcSqrt_sub_le_of_posSemidef`, `Matrix.norm_cfcSqrt_mul_conjTranspose_sub_le`,
  `Matrix.norm_cfcSqrt_conjTranspose_mul_sub_le`, `Matrix.norm_cfcSqrt_mul_transpose_sub_le`:
  matrix-level `L2Operator` BKS and Gram square-root perturbation inequalities.
* `Matrix.exists_cfcSqrt_bks_sharp_noncommuting_finTwo`: `Fin 2` equality-attainment,
  strict constant-`1` sharpness, and non-commuting PSD witness.

## References

* Frank E. Curtis, Shima Dezfulian, Andreas Waechter, *An Interior-Point Algorithm for
  Continuous Nonlinearly Constrained Optimization with Noisy Function and Derivative
  Evaluations*, arXiv:2502.11302 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### Operator-Level Birman–Koplienko–Solomyak Inequality -/

namespace ContinuousLinearMap

section OperatorBKS

private lemma nonneg_iff_nonneg_complexifyL2 {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {A : X →L[ℝ] X} :
    0 ≤ A ↔ 0 ≤ A.complexifyL2 := by
  rw [nonneg_iff_isPositive, isPositive_def', nonneg_iff_isPositive, isPositive_def',
    isSelfAdjoint_complexifyL2_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z ↦ ?_, fun h x ↦ ?_⟩
  · have hre : (A.complexifyL2 z).ofLp.re = A z.ofLp.re := by simp
    have him : (A.complexifyL2 z).ofLp.im = A z.ofLp.im := by simp
    simpa only [reApplyInnerSelf_apply, RCLike.re_to_real, RCLike.re_to_complex,
      WithLp.complexification_re_inner, hre, him] using add_nonneg (h z.ofLp.re) (h z.ofLp.im)
  · have hz := h (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
    simpa only [reApplyInnerSelf_apply, RCLike.re_to_complex, WithLp.complexification_re_inner,
      complexifyL2_toLp_ofReal, WithLp.ofLp_toLp, TauCeti.Complexification.ofReal_re,
      TauCeti.Complexification.ofReal_im, map_zero, inner_zero_right, add_zero,
      RCLike.re_to_real] using hz

private lemma complexifyL2_cfcSqrt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {S : X →L[ℝ] X} (hS : 0 ≤ S) :
    (CFC.sqrt S).complexifyL2 = CFC.sqrt S.complexifyL2 := by
  have hnonneg : 0 ≤ (CFC.sqrt S).complexifyL2 :=
    nonneg_iff_nonneg_complexifyL2.mp (CFC.sqrt_nonneg S)
  have hsq : (CFC.sqrt S).complexifyL2 * (CFC.sqrt S).complexifyL2 = S.complexifyL2 := by
    rw [mul_def, ← complexifyL2_comp, ← mul_def, CFC.sqrt_mul_sqrt_self S hS]
  exact (CFC.sqrt_unique hsq hnonneg).symm

private lemma cfcSqrt_le_cfcSqrt_real {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {S T : X →L[ℝ] X}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T) :
    CFC.sqrt S ≤ CFC.sqrt T := by
  rw [le_def, ← nonneg_iff_isPositive] at hST
  have hST_c : S.complexifyL2 ≤ T.complexifyL2 := by
    rw [le_def, ← nonneg_iff_isPositive, ← complexifyL2StarAlgHom_apply,
      ← complexifyL2StarAlgHom_apply, ← map_sub, complexifyL2StarAlgHom_apply]
    exact nonneg_iff_nonneg_complexifyL2.mp hST
  have hmono_c : CFC.sqrt S.complexifyL2 ≤ CFC.sqrt T.complexifyL2 :=
    CFC.sqrt_le_sqrt _ _ hST_c
  rw [← complexifyL2_cfcSqrt hS, ← complexifyL2_cfcSqrt hT, le_def,
    ← nonneg_iff_isPositive] at hmono_c
  rw [le_def, ← nonneg_iff_isPositive, nonneg_iff_nonneg_complexifyL2]
  simpa only [← complexifyL2StarAlgHom_apply, map_sub] using hmono_c

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma nonneg_real_smul_one {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r • (1 : E →L[𝕜] E) := by
  have h : r • (1 : E →L[𝕜] E) = (r : 𝕜) • (1 : E →L[𝕜] E) := by
    rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
      Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
  rw [h, nonneg_iff_isPositive, isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
  · rw [reApplyInnerSelf_apply, smul_apply, one_apply_eq_self, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    exact mul_nonneg hr (sq_nonneg ‖x‖)

private lemma cfcSqrt_le_cfcSqrt {S T : E →L[𝕜] E} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) : CFC.sqrt S ≤ CFC.sqrt T := by
  have hST0 : 0 ≤ T - S := by rwa [le_def, ← nonneg_iff_isPositive] at hST
  set sqrtS : E →L[𝕜] E := CFC.sqrt S with hsqrtS_def
  set sqrtT : E →L[𝕜] E := CFC.sqrt T with hsqrtT_def
  set cS : E →L[𝕜] E := cfc Real.sqrt S with hcS_def
  set cT : E →L[𝕜] E := cfc Real.sqrt T with hcT_def
  have hcS : sqrtS = cS := by
    rw [hsqrtS_def, hcS_def, CFC.sqrt_eq_real_sqrt S hS, cfcₙ_eq_cfc]
  have hcT : sqrtT = cT := by
    rw [hsqrtT_def, hcT_def, CFC.sqrt_eq_real_sqrt T hT, cfcₙ_eq_cfc]
  have hrcS := restrictScalars_cfc Real.sqrt S
  have hrcT := restrictScalars_cfc Real.sqrt T
  let _ := InnerProductSpace.rclikeToReal 𝕜 E
  have hnn_iff : ∀ {B : E →L[𝕜] E}, 0 ≤ B.restrictScalars ℝ ↔ 0 ≤ B := fun {B} ↦ by
    rw [nonneg_iff_isPositive, isPositive_def', nonneg_iff_isPositive, isPositive_def',
      isSelfAdjoint_restrictScalars_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
    simp only [reApplyInnerSelf_apply, RCLike.re_to_real, coe_restrictScalars',
      real_inner_eq_re_inner 𝕜]
  have hmono_r : 0 ≤ (sqrtT - sqrtS).restrictScalars ℝ := by
    have hS_r : 0 ≤ S.restrictScalars ℝ := hnn_iff.mpr hS
    have hT_r : 0 ≤ T.restrictScalars ℝ := hnn_iff.mpr hT
    have hST_r : S.restrictScalars ℝ ≤ T.restrictScalars ℝ := by
      rw [le_def, ← nonneg_iff_isPositive]
      exact hnn_iff.mpr hST0
    have hmono : CFC.sqrt (S.restrictScalars ℝ) ≤ CFC.sqrt (T.restrictScalars ℝ) :=
      cfcSqrt_le_cfcSqrt_real hS_r hT_r hST_r
    have hsqrtS : sqrtS.restrictScalars ℝ = CFC.sqrt (S.restrictScalars ℝ) := by
      rw [hcS, hcS_def, hrcS, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hS_r]
    have hsqrtT : sqrtT.restrictScalars ℝ = CFC.sqrt (T.restrictScalars ℝ) := by
      rw [hcT, hcT_def, hrcT, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hT_r]
    rw [← hsqrtS, ← hsqrtT, le_def, ← nonneg_iff_isPositive] at hmono
    simpa only [show sqrtT.restrictScalars ℝ - sqrtS.restrictScalars ℝ =
      (sqrtT - sqrtS).restrictScalars ℝ from ext fun _ ↦ rfl] using hmono
  exact sub_nonneg.mp (hnn_iff.mp hmono_r)

/-- Shifting a nonnegative self-adjoint operator `A` by `δ • 1` (`0 ≤ δ`) increases its principal
square root by at most `√δ • 1` in the Loewner order. -/
theorem cfcSqrt_add_smul_sub_le_sqrt_smul {A : E →L[𝕜] E} (hA : 0 ≤ A)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) - CFC.sqrt A ≤ Real.sqrt δ • (1 : E →L[𝕜] E) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp
  have hsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  set R : E →L[𝕜] E := cfc (fun t : ℝ ↦ Real.sqrt (t + δ)) A
  have hcontR : ContinuousOn (fun t : ℝ ↦ Real.sqrt (t + δ)) (spectrum ℝ A) :=
    (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
  have hR0 : 0 ≤ R := cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hRR : R * R = A + δ • (1 : E →L[𝕜] E) := by
    rw [← cfc_mul _ _ A hcontR hcontR]
    have hadd : cfc (fun t : ℝ ↦ t + δ) A = A + δ • (1 : E →L[𝕜] E) := by
      rw [cfc_add (R := ℝ) (f := fun t : ℝ ↦ t) (g := fun _ ↦ δ) (a := A)
          continuousOn_id continuousOn_const,
        cfc_id' ℝ A, cfc_const δ A, Algebra.algebraMap_eq_smul_one]
    rw [← hadd]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    exact Real.mul_self_sqrt (by linarith)
  have hsqrt_shift : CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) = R := CFC.sqrt_unique hRR hR0
  have hdiff : CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) - CFC.sqrt A =
      cfc (fun t : ℝ ↦ Real.sqrt (t + δ) - Real.sqrt t) A := by
    rw [hsqrt_shift, CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc,
      ← cfc_sub _ _ A hcontR Real.continuous_sqrt.continuousOn]
  rw [hdiff, ← Algebra.algebraMap_eq_smul_one, ← cfc_const (R := ℝ) (Real.sqrt δ) A hsa,
    cfc_le_iff (f := fun t : ℝ ↦ Real.sqrt (t + δ) - Real.sqrt t) (g := fun _ ↦ Real.sqrt δ)
      (a := A) (hcontR.sub Real.continuous_sqrt.continuousOn) continuousOn_const hsa]
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
  rw [sub_le_iff_le_add]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hprod : 0 ≤ Real.sqrt t * Real.sqrt δ :=
    mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg δ)
  nlinarith [Real.sq_sqrt ht0, Real.sq_sqrt hδ]

private lemma cfcSqrt_sub_le_sqrt_norm_smul {S T : E →L[𝕜] E} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    CFC.sqrt S - CFC.sqrt T ≤ Real.sqrt ‖S - T‖ • (1 : E →L[𝕜] E) := by
  have hSsa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS).isSelfAdjoint
  have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hsa : IsSelfAdjoint (S - T) := hSsa.sub hTsa
  have hhi : S - T ≤ ‖S - T‖ • (1 : E →L[𝕜] E) :=
    ((hsa.opNorm_le_iff_smul_one_bounds (norm_nonneg _)).mp le_rfl).2
  have hS_le : S ≤ T + ‖S - T‖ • (1 : E →L[𝕜] E) :=
    (sub_le_iff_le_add.mp hhi).trans_eq (add_comm _ _)
  have hT_shift_nonneg : 0 ≤ T + ‖S - T‖ • (1 : E →L[𝕜] E) :=
    add_nonneg hT (nonneg_real_smul_one (norm_nonneg (S - T)))
  have hmono : CFC.sqrt S ≤ CFC.sqrt (T + ‖S - T‖ • (1 : E →L[𝕜] E)) :=
    cfcSqrt_le_cfcSqrt hS hT_shift_nonneg hS_le
  have hshift := cfcSqrt_add_smul_sub_le_sqrt_smul hT (norm_nonneg (S - T))
  exact (sub_le_sub_right hmono (CFC.sqrt T)).trans hshift

/-- **Birman–Koplienko–Solomyak sharp `1/2`-Hölder inequality for `CFC.sqrt` on the positive cone.**
For all `0 ≤ S` and `0 ≤ T` on an arbitrary complete `𝕜`-inner product space `E`,
`‖CFC.sqrt S - CFC.sqrt T‖ ≤ √‖S - T‖`. -/
theorem norm_cfcSqrt_sub_le_of_nonneg_bks {S T : E →L[𝕜] E} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ Real.sqrt ‖S - T‖ := by
  have hdiff_sa : IsSelfAdjoint (CFC.sqrt S - CFC.sqrt T) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)).isSelfAdjoint.sub
      (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint
  have hhi : CFC.sqrt S - CFC.sqrt T ≤ Real.sqrt ‖S - T‖ • (1 : E →L[𝕜] E) :=
    cfcSqrt_sub_le_sqrt_norm_smul hS hT
  have hrev : CFC.sqrt T - CFC.sqrt S ≤ Real.sqrt ‖S - T‖ • (1 : E →L[𝕜] E) := by
    simpa only [norm_sub_rev] using cfcSqrt_sub_le_sqrt_norm_smul hT hS
  have hlo : (-Real.sqrt ‖S - T‖) • (1 : E →L[𝕜] E) ≤ CFC.sqrt S - CFC.sqrt T := by
    simpa only [neg_smul, neg_sub] using neg_le_neg hrev
  exact (hdiff_sa.opNorm_le_iff_smul_one_bounds (Real.sqrt_nonneg _)).mpr ⟨hlo, hhi⟩

end OperatorBKS

section GramBKS

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Target-Gram square-root perturbation inequality on Hilbert spaces.** For arbitrary
`A, B : E →L[𝕜] F`, `‖CFC.sqrt (A ∘L A.adjoint) - CFC.sqrt (B ∘L B.adjoint)‖` is bounded by
`√(‖A - B‖ * (‖A - B‖ + 2 * ‖B‖))`. -/
theorem norm_cfcSqrt_self_comp_adjoint_sub_le [Algebra ℝ (F →L[𝕜] F)]
    [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)] (A B : E →L[𝕜] F) :
    ‖CFC.sqrt (A ∘L A.adjoint) - CFC.sqrt (B ∘L B.adjoint)‖ ≤
      Real.sqrt (‖A - B‖ * (‖A - B‖ + 2 * ‖B‖)) := by
  have hA : 0 ≤ A ∘L A.adjoint := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint A)
  have hB : 0 ≤ B ∘L B.adjoint := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint B)
  have hgram : ‖A ∘L A.adjoint - B ∘L B.adjoint‖ ≤ ‖A - B‖ * (‖A - B‖ + 2 * ‖B‖) := by
    have hAB : ‖A‖ + ‖B‖ ≤ ‖A - B‖ + 2 * ‖B‖ := by linarith [norm_le_norm_sub_add A B]
    calc ‖A ∘L A.adjoint - B ∘L B.adjoint‖
        ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := norm_self_comp_adjoint_sub_self_comp_adjoint_le A B
      _ ≤ (‖A - B‖ + 2 * ‖B‖) * ‖A - B‖ :=
          mul_le_mul_of_nonneg_right hAB (norm_nonneg (A - B))
      _ = ‖A - B‖ * (‖A - B‖ + 2 * ‖B‖) := mul_comm _ _
  exact (norm_cfcSqrt_sub_le_of_nonneg_bks hA hB).trans (Real.sqrt_le_sqrt hgram)

/-- **Source-Gram square-root perturbation inequality on Hilbert spaces.** For arbitrary
`A, B : E →L[𝕜] F`, `‖CFC.sqrt (A.adjoint ∘L A) - CFC.sqrt (B.adjoint ∘L B)‖` is bounded by
`√(‖A - B‖ * (‖A - B‖ + 2 * ‖B‖))`. -/
theorem norm_cfcSqrt_adjoint_comp_self_sub_le [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (A B : E →L[𝕜] F) :
    ‖CFC.sqrt (A.adjoint ∘L A) - CFC.sqrt (B.adjoint ∘L B)‖ ≤
      Real.sqrt (‖A - B‖ * (‖A - B‖ + 2 * ‖B‖)) := by
  simpa only [adjoint_adjoint, ← adjoint.map_sub, adjoint.norm_map] using
    norm_cfcSqrt_self_comp_adjoint_sub_le A.adjoint B.adjoint

end GramBKS

end ContinuousLinearMap

/-! ### Matrix-Level BKS and Gram Square-Root Perturbation in `L2Operator` Norm -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

section MatrixBKS

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]

private lemma toEuclideanCLM_nonneg [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    (0 : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) ≤
      toEuclideanCLM (𝕜 := 𝕜) A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
    coe_toEuclideanCLM_eq_toEuclideanLin, isPositive_toEuclideanLin_iff]
  exact hA

/-- `Matrix.toEuclideanCLM` commutes with `CFC.sqrt` on positive-semidefinite matrices over any
`RCLike` scalar field (`ℝ` or `ℂ`). -/
theorem toEuclideanCLM_cfcSqrt_of_posSemidef [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) :
    toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) = CFC.sqrt (toEuclideanCLM (𝕜 := 𝕜) A) := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hnonneg : (0 : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) ≤
      toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) :=
    toEuclideanCLM_nonneg hsqrt_psd
  have hsq : toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) * toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) =
      toEuclideanCLM (𝕜 := 𝕜) A := by
    rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  exact (CFC.sqrt_unique hsq hnonneg).symm

/-- **Matrix-level sharp constant-`1` BKS `1/2`-Hölder inequality in Euclidean operator norm.**
For positive-semidefinite matrices `S, T : Matrix ι ι 𝕜`, `‖CFC.sqrt S - CFC.sqrt T‖ ≤ √‖S - T‖`.
-/
theorem norm_cfcSqrt_sub_le_of_posSemidef [DecidableEq ι] {S T : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ Real.sqrt ‖S - T‖ := by
  have heq : ‖CFC.sqrt S - CFC.sqrt T‖ =
      ‖CFC.sqrt (toEuclideanCLM (𝕜 := 𝕜) S) - CFC.sqrt (toEuclideanCLM (𝕜 := 𝕜) T)‖ := by
    rw [← l2_opNorm_toEuclideanCLM, map_sub, toEuclideanCLM_cfcSqrt_of_posSemidef hS,
      toEuclideanCLM_cfcSqrt_of_posSemidef hT]
  rw [heq, ← l2_opNorm_toEuclideanCLM (S - T), map_sub]
  exact ContinuousLinearMap.norm_cfcSqrt_sub_le_of_nonneg_bks
    (toEuclideanCLM_nonneg hS) (toEuclideanCLM_nonneg hT)

variable [Fintype κ] [DecidableEq κ]

private noncomputable def rectToCLM (A : Matrix ι κ 𝕜) :
    EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 ι :=
  ((toEuclideanLin (𝕜 := 𝕜) (m := ι) (n := κ)).trans LinearMap.toContinuousLinearMap) A

private lemma norm_rectToCLM (A : Matrix ι κ 𝕜) : ‖rectToCLM A‖ = ‖A‖ :=
  (l2_opNorm_def A).symm

private lemma rectToCLM_adjoint [DecidableEq ι] (A : Matrix ι κ 𝕜) :
    (rectToCLM A).adjoint = rectToCLM Aᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (rectToCLM Aᴴ) (rectToCLM A)).mpr
    fun x y ↦ ?_).symm
  change ⟪Aᴴ.toEuclideanLin x, y⟫_𝕜 = ⟪x, A.toEuclideanLin y⟫_𝕜
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma rectToCLM_comp_adjoint [DecidableEq ι] (A : Matrix ι κ 𝕜) :
    rectToCLM A ∘L (rectToCLM A).adjoint = toEuclideanCLM (𝕜 := 𝕜) (A * Aᴴ) := by
  rw [rectToCLM_adjoint]
  ext x i
  simp [rectToCLM, toEuclideanCLM_apply, toLpLin_apply, Matrix.mulVec_mulVec]

private lemma rectToCLM_adjoint_comp (A : Matrix ι κ 𝕜) :
    (rectToCLM A).adjoint ∘L rectToCLM A = toEuclideanCLM (𝕜 := 𝕜) (Aᴴ * A) := by
  let _ := Classical.decEq ι
  rw [rectToCLM_adjoint]
  ext x i
  simp [rectToCLM, toEuclideanCLM_apply, toLpLin_apply, Matrix.mulVec_mulVec]

/-- **Matrix target-Gram square-root perturbation bound.** For arbitrary rectangular matrices
`A, B : Matrix ι κ 𝕜`, `‖CFC.sqrt (A * Aᴴ) - CFC.sqrt (B * Bᴴ)‖` in the Euclidean operator
norm is bounded by `√(‖A - B‖ * (‖A - B‖ + 2 * ‖B‖))`. -/
theorem norm_cfcSqrt_mul_conjTranspose_sub_le [DecidableEq ι] (A B : Matrix ι κ 𝕜) :
    ‖CFC.sqrt (A * Aᴴ) - CFC.sqrt (B * Bᴴ)‖ ≤
      Real.sqrt (‖A - B‖ * (‖A - B‖ + 2 * ‖B‖)) := by
  have hA : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hB : (B * Bᴴ).PosSemidef := posSemidef_self_mul_conjTranspose B
  rw [← l2_opNorm_toEuclideanCLM, map_sub, toEuclideanCLM_cfcSqrt_of_posSemidef hA,
    toEuclideanCLM_cfcSqrt_of_posSemidef hB, ← rectToCLM_comp_adjoint A,
    ← rectToCLM_comp_adjoint B]
  have hsub : rectToCLM A - rectToCLM B = rectToCLM (A - B) :=
    (map_sub ((toEuclideanLin (𝕜 := 𝕜) (m := ι) (n := κ)).trans
      LinearMap.toContinuousLinearMap) A B).symm
  simpa only [hsub, norm_rectToCLM] using
    ContinuousLinearMap.norm_cfcSqrt_self_comp_adjoint_sub_le (rectToCLM A) (rectToCLM B)

/-- **Matrix source-Gram square-root perturbation bound.** For arbitrary rectangular matrices
`A, B : Matrix ι κ 𝕜`, `‖CFC.sqrt (Aᴴ * A) - CFC.sqrt (Bᴴ * B)‖` in the Euclidean operator
norm is bounded by `√(‖A - B‖ * (‖A - B‖ + 2 * ‖B‖))`. -/
theorem norm_cfcSqrt_conjTranspose_mul_sub_le (A B : Matrix ι κ 𝕜) :
    ‖CFC.sqrt (Aᴴ * A) - CFC.sqrt (Bᴴ * B)‖ ≤
      Real.sqrt (‖A - B‖ * (‖A - B‖ + 2 * ‖B‖)) := by
  have hA : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hB : (Bᴴ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  rw [← l2_opNorm_toEuclideanCLM, map_sub, toEuclideanCLM_cfcSqrt_of_posSemidef hA,
    toEuclideanCLM_cfcSqrt_of_posSemidef hB, ← rectToCLM_adjoint_comp A,
    ← rectToCLM_adjoint_comp B]
  have hsub : rectToCLM A - rectToCLM B = rectToCLM (A - B) :=
    (map_sub ((toEuclideanLin (𝕜 := 𝕜) (m := ι) (n := κ)).trans
      LinearMap.toContinuousLinearMap) A B).symm
  simpa only [hsub, norm_rectToCLM] using
    ContinuousLinearMap.norm_cfcSqrt_adjoint_comp_self_sub_le (rectToCLM A) (rectToCLM B)

/-- Real specialization of `Matrix.norm_cfcSqrt_mul_conjTranspose_sub_le`:
`‖CFC.sqrt (A * Aᵀ) - CFC.sqrt (B * Bᵀ)‖ ≤ √(‖A - B‖ * (‖A - B‖ + 2 * ‖B‖))`. -/
theorem norm_cfcSqrt_mul_transpose_sub_le [DecidableEq ι] (A B : Matrix ι κ ℝ) :
    ‖CFC.sqrt (A * Aᵀ) - CFC.sqrt (B * Bᵀ)‖ ≤
      Real.sqrt (‖A - B‖ * (‖A - B‖ + 2 * ‖B‖)) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    norm_cfcSqrt_mul_conjTranspose_sub_le A B

end MatrixBKS

/-! ### Sharpness and Non-Commuting `Fin 2` Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- **Sharpness and non-commuting `Fin 2` witness for BKS square-root perturbation.**
Exhibits:
1. Non-commuting positive-semidefinite matrices `S, T : Matrix (Fin 2) (Fin 2) ℝ` (`S * T ≠ T * S`)
   satisfying the BKS bound `‖CFC.sqrt S - CFC.sqrt T‖ ≤ √‖S - T‖`;
2. Equality attainment of constant `1` on `(1, 0) : Matrix (Fin 2) (Fin 2) ℝ`, strictly separating
   constant `1` (`‖CFC.sqrt 1 - CFC.sqrt 0‖ = 1 = √‖1 - 0‖`) from the factor-`2` estimate
   `2 * √‖1 - 0‖` and attaining Gram equality
   `‖CFC.sqrt (1 * 1ᵀ) - CFC.sqrt (0 * 0ᵀ)‖ = √(‖1 - 0‖ * (‖1 - 0‖ + 2‖0‖))`. -/
theorem exists_cfcSqrt_bks_sharp_noncommuting_finTwo :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosSemidef ∧ T.PosSemidef ∧ S * T ≠ T * S ∧
        ‖CFC.sqrt S - CFC.sqrt T‖ ≤ Real.sqrt ‖S - T‖ ∧
        ‖CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) - CFC.sqrt (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ =
          Real.sqrt ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ ∧
        ‖CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) - CFC.sqrt (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ <
          2 * Real.sqrt ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ ∧
        ‖CFC.sqrt ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ) -
            CFC.sqrt ((0 : Matrix (Fin 2) (Fin 2) ℝ) * 0ᵀ)‖ =
          Real.sqrt (‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ *
            (‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ + 2 * ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖)) := by
  let v : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  let S : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec v v
  let T : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hS : S.PosSemidef := posSemidef_vecMulVec_self_star v
  have hT : T.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnc : S * T ≠ T * S := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [S, T, v, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hbks : ‖CFC.sqrt S - CFC.sqrt T‖ ≤ Real.sqrt ‖S - T‖ :=
    norm_cfcSqrt_sub_le_of_posSemidef hS hT
  have heq : ‖CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) - CFC.sqrt (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ =
      Real.sqrt ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ := by
    simp
  have hstrict :
      ‖CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) - CFC.sqrt (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ <
        2 * Real.sqrt ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ := by
    rw [heq]
    simp
  have hgram :
      ‖CFC.sqrt ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ) -
          CFC.sqrt ((0 : Matrix (Fin 2) (Fin 2) ℝ) * 0ᵀ)‖ =
        Real.sqrt (‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ *
          (‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ + 2 * ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖)) := by
    simp
  exact ⟨S, T, hS, hT, hnc, hbks, heq, hstrict, hgram⟩

end Witnesses

end Matrix
