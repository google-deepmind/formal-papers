module

public import PaperLib.Analysis.InnerProductSpace.BlockPositivity
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge

import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Loewner Order Inversion Antitonicity, Resolvent Bounds, and Trace Monotonicity

Loewner order theory (proved under standard Lean axioms) for bounded operators on complete
Hilbert spaces `E →L[𝕜] E` (`[RCLike 𝕜]`) and real Hilbert spaces `H →L[ℝ] H`: operator-inversion
antitonicity, whitened relative perturbation equivalences, quantitative positive-operator resolvent
inequalities, trace-class monotonicity with diagonal resolvent trace formulas, and nontrivial
`Fin 2` witnesses.

## Main declarations & source correspondence

* `thm:loewner-inversion-antitonicity`: `ContinuousLinearMap.ringInverse_pos_smul`,
  `ContinuousLinearMap.ringInverse_le_ringInverse_of_le`,
  `ContinuousLinearMap.isStrictlyPositive_posAddSmulEquiv`,
  `ContinuousLinearMap.posAddSmulEquiv_symm_eq_ringInverse`,
  `ContinuousLinearMap.isPositive_posAddSmulEquiv_symm`,
  `ContinuousLinearMap.posAddSmulEquiv_symm_le_of_le`.
* `thm:loewner-relative-perturbation`: `ContinuousLinearMap.isSelfAdjoint_invSqrt_conj_sub`,
  `ContinuousLinearMap.opNorm_invSqrt_conj_sub_le_iff`,
  `ContinuousLinearMap.smul_le_of_opNorm_invSqrt_conj_sub_le`,
  `ContinuousLinearMap.isStrictlyPositive_of_opNorm_invSqrt_conj_sub_lt_one`,
  `ContinuousLinearMap.ringInverse_le_of_opNorm_invSqrt_conj_sub_le`.
* `prop:loewner-resolvent-bounds`: `ContinuousLinearMap.comp_posAddSmulEquiv_symm_le_one`,
  `ContinuousLinearMap.opNorm_comp_posAddSmulEquiv_symm_le_one`,
  `ContinuousLinearMap.cfcSqrt_comp_posAddSmulEquiv_symm_comp_cfcSqrt_le_one`,
  `ContinuousLinearMap.posAddSmulEquiv_symm_comp_self_comp_symm_le_of_le_smul`,
  `ContinuousLinearMap.posAddSmulEquiv_symm_comp_self_comp_symm_le_inv_four_mul`,
  `ContinuousLinearMap.opNorm_comp_posAddSmulEquiv_symm_sq_le`,
  `ContinuousLinearMap.opNorm_comp_posAddSmulEquiv_symm_le_of_le`.
* `thm:loewner-trace-monotonicity`: `ContinuousLinearMap.nuclearENorm_le_of_nonneg_le`,
  `ContinuousLinearMap.nuclearENorm_lt_top_of_nonneg_le`,
  `ContinuousLinearMap.operatorTrace_nonneg_of_nonneg`,
  `ContinuousLinearMap.re_operatorTrace_le_of_le`,
  `ContinuousLinearMap.operatorTrace_le_of_le`,
  `ContinuousLinearMap.operatorTrace_conj_le_of_le`,
  `ContinuousLinearMap.operatorTrace_conj_posAddSmulEquiv_symm_le_of_le`,
  `ContinuousLinearMap.operatorTrace_diag_eq_tsum`,
  `ContinuousLinearMap.operatorTrace_diag_posAddSmulEquiv_symm`.
* `ex:loewner-fin-two-witnesses`:
  `ContinuousLinearMap.exists_noncommuting_strictlyPositive_ringInverse_le_finTwo`,
  `ContinuousLinearMap.exists_strictlyPositive_le_not_sq_le_finTwo`.

## References

* Cong Ma, Reese Pathak, Martin J. Wainwright, *Optimally tackling covariate shift in RKHS-based
  nonparametric regression*, arXiv:2205.02986 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Operator Inversion Antitonicity in the Loewner Order -/

section ScalingInverse

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)]

/-- Positive real scaling law for `Ring.inverse`: for `0 < c` and a unit `A`,
`Ring.inverse (c • A) = c⁻¹ • Ring.inverse A`. -/
theorem ringInverse_pos_smul {A : E →L[𝕜] E} {c : ℝ} (hc : 0 < c) (hA : IsUnit A) :
    Ring.inverse (c • A) = c⁻¹ • Ring.inverse A := by
  have hcA : IsUnit (c • A) := by
    have hunit : IsUnit (algebraMap ℝ (E →L[𝕜] E) c) :=
      (isUnit_iff_ne_zero.mpr hc.ne').map (algebraMap ℝ (E →L[𝕜] E))
    simpa only [Algebra.smul_def] using hunit.mul hA
  have hmul : (c⁻¹ • Ring.inverse A) * (c • A) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, Ring.inverse_mul_cancel A hA]
  calc Ring.inverse (c • A)
      = 1 * Ring.inverse (c • A) := (one_mul _).symm
    _ = ((c⁻¹ • Ring.inverse A) * (c • A)) * Ring.inverse (c • A) := by rw [hmul]
    _ = (c⁻¹ • Ring.inverse A) * ((c • A) * Ring.inverse (c • A)) := mul_assoc _ _ _
    _ = c⁻¹ • Ring.inverse A := by rw [Ring.mul_inverse_cancel _ hcA, mul_one]

end ScalingInverse

section InversionAntitonicity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma conj_invSqrt_le_conj_invSqrt {S T A : E →L[𝕜] E} (h : S ≤ T) :
    invSqrt A ∘L S ∘L invSqrt A ≤ invSqrt A ∘L T ∘L invSqrt A := by
  simpa only [adjoint_invSqrt] using conj_le_conj_of_le h (invSqrt A)

private lemma conj_cfcSqrt_le_conj_cfcSqrt {S T A : E →L[𝕜] E} (h : S ≤ T) :
    CFC.sqrt A ∘L S ∘L CFC.sqrt A ≤ CFC.sqrt A ∘L T ∘L CFC.sqrt A := by
  simpa only [adjoint_cfcSqrt] using conj_le_conj_of_le h (CFC.sqrt A)

private lemma cfcSqrt_comp_smul_one_comp_cfcSqrt {A : E →L[𝕜] E} (hA : 0 ≤ A) (c : ℝ) :
    CFC.sqrt A ∘L (c • (1 : E →L[𝕜] E)) ∘L CFC.sqrt A = c • A := by
  change CFC.sqrt A * ((c • (1 : E →L[𝕜] E)) * CFC.sqrt A) = c • A
  rw [smul_mul_assoc, one_mul, mul_smul_comm]
  exact congrArg (c • ·) (cfcSqrt_comp_cfcSqrt hA)

private lemma cfcSqrt_comp_self_comp_cfcSqrt {A : E →L[𝕜] E} (hA : 0 ≤ A) :
    CFC.sqrt A ∘L A ∘L CFC.sqrt A = A ∘L A := by
  have hcomm : Commute (CFC.sqrt A) A := by
    rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc]
    exact (Commute.refl A).cfc_real Real.sqrt
  calc CFC.sqrt A ∘L A ∘L CFC.sqrt A
      = CFC.sqrt A ∘L (CFC.sqrt A ∘L A) := by
          change CFC.sqrt A ∘L (A * CFC.sqrt A) = CFC.sqrt A ∘L (CFC.sqrt A * A)
          rw [hcomm.eq]
    _ = (CFC.sqrt A ∘L CFC.sqrt A) ∘L A := (comp_assoc _ _ _).symm
    _ = A ∘L A := by rw [cfcSqrt_comp_cfcSqrt hA]

private lemma smul_real_nonneg {S : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) :
    0 ≤ c • S := by
  have hcast : c • S = (c : 𝕜) • S := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
      RCLike.algebraMap_eq_ofReal, Algebra.smul_def]
  have hSpos := nonneg_iff_isPositive.mp hS
  rw [nonneg_iff_isPositive, isPositive_def', hcast]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff', map_smulₛₗ, starRingEnd_apply, RCLike.star_def, RCLike.conj_ofReal,
      hSpos.isSelfAdjoint.adjoint_eq]
  · rw [reApplyInnerSelf_apply, smul_apply, inner_smul_left, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul]
    exact mul_nonneg hc (hSpos.re_inner_nonneg_left x)

private lemma smul_nonneg_le_smul {S T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) (h : S ≤ T) :
    c • S ≤ c • T := by
  have hsub : 0 ≤ c • (T - S) := smul_real_nonneg hc (sub_nonneg.mpr h)
  rw [smul_sub, sub_nonneg] at hsub
  exact hsub

private lemma isStrictlyPositive_smul_real {A : E →L[𝕜] E} {c : ℝ} (hc : 0 < c)
    (hA : IsStrictlyPositive A) : IsStrictlyPositive (c • A) := by
  refine IsStrictlyPositive.iff_of_unital.mpr ⟨smul_real_nonneg hc.le hA.nonneg, ?_⟩
  have hunit : IsUnit (algebraMap ℝ (E →L[𝕜] E) c) :=
    (isUnit_iff_ne_zero.mpr hc.ne').map (algebraMap ℝ (E →L[𝕜] E))
  simpa only [Algebra.smul_def] using hunit.mul hA.isUnit

/-- **Loewner order antitonicity of operator inversion.** For strictly positive bounded operators
`A, B : E →L[𝕜] E` on a complete Hilbert space over `𝕜`, `A ≤ B` implies
`Ring.inverse B ≤ Ring.inverse A`. -/
theorem ringInverse_le_ringInverse_of_le {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hAB : A ≤ B) :
    Ring.inverse B ≤ Ring.inverse A := by
  have h1 : invSqrt B ∘L A ∘L invSqrt B ≤ 1 := by
    calc invSqrt B ∘L A ∘L invSqrt B
        ≤ invSqrt B ∘L B ∘L invSqrt B := conj_invSqrt_le_conj_invSqrt hAB
      _ = 1 := invSqrt_comp_self_comp_invSqrt hB
  set X : E →L[𝕜] E := CFC.sqrt A ∘L invSqrt B
  have hX_gram : X.adjoint ∘L X ≤ 1 := by
    have heq : X.adjoint ∘L X = invSqrt B ∘L A ∘L invSqrt B := by
      simp only [X, adjoint_comp, adjoint_invSqrt, adjoint_cfcSqrt, comp_assoc]
      rw [← comp_assoc (CFC.sqrt A) (CFC.sqrt A), cfcSqrt_comp_cfcSqrt hA.nonneg]
    rwa [heq]
  have hX_norm : ‖X‖ ≤ 1 := by
    have hnorm_adj : ‖X.adjoint‖ ≤ 1 :=
      (self_comp_adjoint_le_one_iff X.adjoint).mp (by simpa only [adjoint_adjoint] using hX_gram)
    rwa [adjoint.norm_map] at hnorm_adj
  have hXXt : X ∘L X.adjoint ≤ 1 := (self_comp_adjoint_le_one_iff X).mpr hX_norm
  have h2 : CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A ≤ 1 := by
    have heq : X ∘L X.adjoint = CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A := by
      simp only [X, adjoint_comp, adjoint_invSqrt, adjoint_cfcSqrt, comp_assoc]
      rw [← comp_assoc (invSqrt B) (invSqrt B), invSqrt_comp_invSqrt_eq_inv hB]
    rwa [← heq]
  have h3 := conj_invSqrt_le_conj_invSqrt (A := A) h2
  have hlhs : invSqrt A ∘L (CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A) ∘L invSqrt A =
      Ring.inverse B := by
    calc invSqrt A ∘L (CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A) ∘L invSqrt A
        = (invSqrt A ∘L CFC.sqrt A) ∘L Ring.inverse B ∘L (CFC.sqrt A ∘L invSqrt A) := by
            simp only [comp_assoc]
      _ = Ring.inverse B := by
            rw [invSqrt_comp_cfcSqrt hA, cfcSqrt_comp_invSqrt hA, ← mul_def, ← mul_def, one_mul,
              mul_one]
  have hrhs : invSqrt A ∘L (1 : E →L[𝕜] E) ∘L invSqrt A = Ring.inverse A := by
    change invSqrt A * (1 * invSqrt A) = Ring.inverse A
    rw [one_mul]
    exact invSqrt_comp_invSqrt_eq_inv hA
  rwa [hlhs, hrhs] at h3

end InversionAntitonicity

section RealResolventOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a positive operator `T : H →L[ℝ] H` and `0 < lam`, the shifted operator `T + lam • 1`
is strictly positive. -/
theorem isStrictlyPositive_posAddSmulEquiv (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    IsStrictlyPositive (T + lam • (1 : H →L[ℝ] H)) := by
  have hTnn : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hle : lam • (1 : H →L[ℝ] H) ≤ T + lam • (1 : H →L[ℝ] H) := by
    simpa only [zero_add] using add_le_add_left hTnn (lam • (1 : H →L[ℝ] H))
  have hsa : IsSelfAdjoint (T + lam • (1 : H →L[ℝ] H)) :=
    hT.isSelfAdjoint.add (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _))
  exact isStrictlyPositive_of_smul_one_le hsa hlam hle

/-- The inverse resolvent `(posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap` coincides with
`Ring.inverse (T + lam • 1)`. -/
theorem posAddSmulEquiv_symm_eq_ringInverse (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap =
      Ring.inverse (T + lam • (1 : H →L[ℝ] H)) := by
  set e := posAddSmulEquiv T hT hlam
  have he : (e : H →L[ℝ] H) = T + lam • (1 : H →L[ℝ] H) := posAddSmulEquiv_toCLM T hT hlam
  have hunit : IsUnit (T + lam • (1 : H →L[ℝ] H)) :=
    (isStrictlyPositive_posAddSmulEquiv T hT hlam).isUnit
  have hleft : e.symm.toContinuousLinearMap * (T + lam • (1 : H →L[ℝ] H)) = 1 := by
    rw [← he]
    ext v
    exact e.symm_apply_apply v
  calc e.symm.toContinuousLinearMap
      = e.symm.toContinuousLinearMap * ((T + lam • (1 : H →L[ℝ] H)) *
          Ring.inverse (T + lam • (1 : H →L[ℝ] H))) := by
          rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (e.symm.toContinuousLinearMap * (T + lam • (1 : H →L[ℝ] H))) *
          Ring.inverse (T + lam • (1 : H →L[ℝ] H)) := (mul_assoc _ _ _).symm
    _ = Ring.inverse (T + lam • (1 : H →L[ℝ] H)) := by rw [hleft, one_mul]

/-- The inverse resolvent `(posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap` is nonnegative
in the Loewner order. -/
theorem isPositive_posAddSmulEquiv_symm (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap := by
  rw [posAddSmulEquiv_symm_eq_ringInverse T hT hlam,
    ← invSqrt_comp_invSqrt_eq_inv (isStrictlyPositive_posAddSmulEquiv T hT hlam)]
  have h := isPositive_adjoint_comp_self (invSqrt (T + lam • (1 : H →L[ℝ] H)))
  rw [adjoint_invSqrt] at h
  exact nonneg_iff_isPositive.mpr h

/-- **Order antitonicity of positive-operator resolvents.** If `S, T : H →L[ℝ] H` are positive with
`S ≤ T` and `0 < lam`, then `(T + lam • 1)⁻¹ ≤ (S + lam • 1)⁻¹`. -/
theorem posAddSmulEquiv_symm_le_of_le {S T : H →L[ℝ] H}
    (hS : S.IsPositive) (hT : T.IsPositive) (hST : S ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap ≤
      (posAddSmulEquiv S hS hlam).symm.toContinuousLinearMap := by
  rw [posAddSmulEquiv_symm_eq_ringInverse T hT hlam, posAddSmulEquiv_symm_eq_ringInverse S hS hlam]
  exact ringInverse_le_ringInverse_of_le
    (isStrictlyPositive_posAddSmulEquiv S hS hlam)
    (isStrictlyPositive_posAddSmulEquiv T hT hlam)
    (add_le_add_left hST (lam • (1 : H →L[ℝ] H)))

end RealResolventOrder

/-! ### 2. Loewner Relative Perturbation Equivalence -/

section RelativePerturbation

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- For any operator `A` and self-adjoint `B`, the whitened perturbation
`invSqrt A ∘L (B - A) ∘L invSqrt A` is self-adjoint when `A` is self-adjoint. -/
theorem isSelfAdjoint_invSqrt_conj_sub {A B : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (invSqrt A ∘L (B - A) ∘L invSqrt A) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_invSqrt, map_sub,
    hB.adjoint_eq, hA.adjoint_eq, comp_assoc]

/-- **Loewner relative perturbation equivalence.** For strictly positive `A`, self-adjoint `B`,
and `0 ≤ t`, the whitened perturbation `Δ = invSqrt A ∘L (B - A) ∘L invSqrt A` satisfies
`‖Δ‖ ≤ t` if and only if `(1 - t) • A ≤ B ∧ B ≤ (1 + t) • A`. -/
theorem opNorm_invSqrt_conj_sub_le_iff {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsSelfAdjoint B) {t : ℝ} (ht : 0 ≤ t) :
    ‖invSqrt A ∘L (B - A) ∘L invSqrt A‖ ≤ t ↔
      (1 - t) • A ≤ B ∧ B ≤ (1 + t) • A := by
  have hΔsa : IsSelfAdjoint (invSqrt A ∘L (B - A) ∘L invSqrt A) :=
    isSelfAdjoint_invSqrt_conj_sub hA.nonneg.isSelfAdjoint hB
  rw [hΔsa.opNorm_le_iff_smul_one_bounds ht]
  have hΔ_eq : invSqrt A ∘L (B - A) ∘L invSqrt A = invSqrt A ∘L B ∘L invSqrt A - 1 := by
    calc invSqrt A ∘L (B - A) ∘L invSqrt A
        = invSqrt A ∘L (B ∘L invSqrt A - A ∘L invSqrt A) := by rw [sub_comp]
      _ = invSqrt A ∘L B ∘L invSqrt A - invSqrt A ∘L A ∘L invSqrt A := by rw [comp_sub]
      _ = invSqrt A ∘L B ∘L invSqrt A - 1 := by rw [invSqrt_comp_self_comp_invSqrt hA]
  have hconj_id (S : E →L[𝕜] E) :
      CFC.sqrt A ∘L (invSqrt A ∘L S ∘L invSqrt A) ∘L CFC.sqrt A = S := by
    calc CFC.sqrt A ∘L (invSqrt A ∘L S ∘L invSqrt A) ∘L CFC.sqrt A
        = (CFC.sqrt A ∘L invSqrt A) ∘L S ∘L (invSqrt A ∘L CFC.sqrt A) := by
            simp only [comp_assoc]
      _ = S := by
            rw [cfcSqrt_comp_invSqrt hA, invSqrt_comp_cfcSqrt hA, ← mul_def, ← mul_def, one_mul,
              mul_one]
  have hconj_one (c : ℝ) :
      CFC.sqrt A ∘L (c • (1 : E →L[𝕜] E)) ∘L CFC.sqrt A = c • A :=
    cfcSqrt_comp_smul_one_comp_cfcSqrt hA.nonneg c
  have hinv_smul (c : ℝ) :
      invSqrt A ∘L (c • A) ∘L invSqrt A = c • (1 : E →L[𝕜] E) := by
    change invSqrt A * ((c • A) * invSqrt A) = c • (1 : E →L[𝕜] E)
    rw [smul_mul_assoc, mul_smul_comm]
    exact congrArg (c • ·) (invSqrt_comp_self_comp_invSqrt hA)
  rw [hΔ_eq]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (1 - t) • (1 : E →L[𝕜] E) ≤ invSqrt A ∘L B ∘L invSqrt A := by
      have h := add_le_add_left hlo (1 : E →L[𝕜] E)
      rw [sub_add_cancel] at h
      have hsc : (-t) • (1 : E →L[𝕜] E) + 1 = (1 - t) • (1 : E →L[𝕜] E) := by
        rw [sub_smul, one_smul, neg_smul, add_comm, sub_eq_add_neg]
      rwa [hsc] at h
    have hhi' : invSqrt A ∘L B ∘L invSqrt A ≤ (1 + t) • (1 : E →L[𝕜] E) := by
      have h := add_le_add_left hhi (1 : E →L[𝕜] E)
      rw [sub_add_cancel] at h
      have hsc : t • (1 : E →L[𝕜] E) + 1 = (1 + t) • (1 : E →L[𝕜] E) := by
        rw [add_smul, one_smul, add_comm]
      rwa [hsc] at h
    exact ⟨by simpa only [hconj_one, hconj_id] using conj_cfcSqrt_le_conj_cfcSqrt (A := A) hlo',
      by simpa only [hconj_one, hconj_id] using conj_cfcSqrt_le_conj_cfcSqrt (A := A) hhi'⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : (1 - t) • (1 : E →L[𝕜] E) ≤ invSqrt A ∘L B ∘L invSqrt A := by
      simpa only [hinv_smul] using conj_invSqrt_le_conj_invSqrt (A := A) hlo
    have hhi' : invSqrt A ∘L B ∘L invSqrt A ≤ (1 + t) • (1 : E →L[𝕜] E) := by
      simpa only [hinv_smul] using conj_invSqrt_le_conj_invSqrt (A := A) hhi
    refine ⟨?_, ?_⟩
    · have h := sub_le_sub_right hlo' (1 : E →L[𝕜] E)
      have hsc : (1 - t) • (1 : E →L[𝕜] E) - 1 = (-t) • (1 : E →L[𝕜] E) := by
        rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
          add_comm (-(t • (1 : E →L[𝕜] E))), ← add_assoc, add_neg_cancel, zero_add]
      rwa [hsc] at h
    · have h := sub_le_sub_right hhi' (1 : E →L[𝕜] E)
      rwa [add_smul, one_smul, add_sub_cancel_left] at h

/-- Lower Loewner bound from whitened relative perturbation: if
`‖invSqrt A ∘L (B - A) ∘L invSqrt A‖ ≤ t` with `0 ≤ t`, then `(1 - t) • A ≤ B`. -/
theorem smul_le_of_opNorm_invSqrt_conj_sub_le {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsSelfAdjoint B) {t : ℝ} (ht : 0 ≤ t)
    (hΔ : ‖invSqrt A ∘L (B - A) ∘L invSqrt A‖ ≤ t) :
    (1 - t) • A ≤ B :=
  ((opNorm_invSqrt_conj_sub_le_iff hA hB ht).mp hΔ).1

/-- Strict positivity under sub-unit relative perturbation: if `A` is strictly positive, `B` is
self-adjoint, and `‖invSqrt A ∘L (B - A) ∘L invSqrt A‖ ≤ t` with `0 ≤ t < 1`, then `B` is
strictly positive. -/
theorem isStrictlyPositive_of_opNorm_invSqrt_conj_sub_lt_one {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsSelfAdjoint B) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hΔ : ‖invSqrt A ∘L (B - A) ∘L invSqrt A‖ ≤ t) :
    IsStrictlyPositive B := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hle : (1 - t) • A ≤ B := smul_le_of_opNorm_invSqrt_conj_sub_le hA hB ht0 hΔ
  obtain ⟨_, a, ha, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hA
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hB, (1 - t) * a, mul_pos h1t ha, fun x ↦ ?_⟩
  have hBx := re_inner_right_le_of_le hle x
  have hsmul : RCLike.re ⟪x, ((1 - t) • A) x⟫_𝕜 = (1 - t) * RCLike.re ⟪x, A x⟫_𝕜 := by
    have hcast : ((1 - t) • A) x = ((1 - t : ℝ) : 𝕜) • A x := by
      have h1 : (1 - t) • A = ((1 - t : ℝ) : 𝕜) • A := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
          RCLike.algebraMap_eq_ofReal, Algebra.smul_def]
      rw [h1, smul_apply]
    rw [hcast, inner_smul_right, RCLike.re_ofReal_mul]
  rw [hsmul] at hBx
  calc ((1 - t) * a) * ‖x‖ ^ 2
      = (1 - t) * (a * ‖x‖ ^ 2) := mul_assoc _ _ _
    _ ≤ (1 - t) * RCLike.re ⟪x, A x⟫_𝕜 := mul_le_mul_of_nonneg_left (hcoer x) h1t.le
    _ ≤ RCLike.re ⟪x, B x⟫_𝕜 := hBx

/-- **Inverse Loewner comparison under relative perturbation.** For strictly positive `A`,
self-adjoint `B`, and `0 ≤ t < 1`, if `‖invSqrt A ∘L (B - A) ∘L invSqrt A‖ ≤ t`, then
`Ring.inverse B ≤ (1 - t)⁻¹ • Ring.inverse A`. -/
theorem ringInverse_le_of_opNorm_invSqrt_conj_sub_le {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsSelfAdjoint B) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hΔ : ‖invSqrt A ∘L (B - A) ∘L invSqrt A‖ ≤ t) :
    Ring.inverse B ≤ (1 - t)⁻¹ • Ring.inverse A := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hle : (1 - t) • A ≤ B := smul_le_of_opNorm_invSqrt_conj_sub_le hA hB ht0 hΔ
  have hBsp : IsStrictlyPositive B :=
    isStrictlyPositive_of_opNorm_invSqrt_conj_sub_lt_one hA hB ht0 ht1 hΔ
  have hinv := ringInverse_le_ringInverse_of_le (isStrictlyPositive_smul_real h1t hA) hBsp hle
  rwa [ringInverse_pos_smul h1t hA.isUnit] at hinv

end RelativePerturbation

/-! ### 3. Positive-Operator Resolvent Bounds -/

section ResolventBounds

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

private lemma add_smul_comp_posAddSmulEquiv_symm (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    (T + lam • (1 : H →L[ℝ] H)) ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap = 1 := by
  ext v
  simpa only [comp_apply, add_apply, smul_apply, one_apply_eq_self, ContinuousLinearEquiv.coe_coe,
    ← posAddSmulEquiv_apply T hT hlam] using (posAddSmulEquiv T hT hlam).apply_symm_apply v

private lemma comp_posAddSmulEquiv_symm_add_smul (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    T ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap +
      lam • (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap = 1 := by
  have h := add_smul_comp_posAddSmulEquiv_symm T hT hlam
  rw [add_comp, smul_comp] at h
  have h1 : (1 : H →L[ℝ] H) ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap =
      (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap :=
    one_mul (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
  rwa [h1] at h

/-- For a positive operator `T : H →L[ℝ] H` and `0 < lam`, `T ∘L (T + lam • 1)⁻¹ ≤ 1`. -/
theorem comp_posAddSmulEquiv_symm_le_one (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    T ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap ≤ 1 := by
  set R := (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
  have hRnn : 0 ≤ R := isPositive_posAddSmulEquiv_symm T hT hlam
  have hsub : (1 : H →L[ℝ] H) - T ∘L R = lam • R := by
    rw [← comp_posAddSmulEquiv_symm_add_smul T hT hlam, add_sub_cancel_left]
  rw [le_def, ← nonneg_iff_isPositive, hsub]
  exact smul_nonneg hlam.le hRnn

/-- For a positive operator `T : H →L[ℝ] H` and `0 < lam`, `‖T ∘L (T + lam • 1)⁻¹‖ ≤ 1`. -/
theorem opNorm_comp_posAddSmulEquiv_symm_le_one (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖T ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap‖ ≤ 1 := by
  have hnn : 0 ≤ T ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap :=
    nonneg_iff_isPositive.mpr (isPositive_comp_posAddSmulEquiv_symm T hT hlam)
  refine (opNorm_le_iff_le_smul_one_of_nonneg hnn zero_le_one).mpr ?_
  simpa only [one_smul] using comp_posAddSmulEquiv_symm_le_one T hT hlam

/-- For a positive operator `T : H →L[ℝ] H` and `0 < lam`,
`CFC.sqrt T ∘L (T + lam • 1)⁻¹ ∘L CFC.sqrt T ≤ 1`. -/
theorem cfcSqrt_comp_posAddSmulEquiv_symm_comp_cfcSqrt_le_one (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    CFC.sqrt T ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap ∘L CFC.sqrt T ≤ 1 := by
  set R := (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
  have hTnn : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hcomm : Commute T R := by
    change T ∘L R = R ∘L T
    exact comp_posAddSmulEquiv_symm_comm T hT hlam
  have hcomm_sqrt : Commute (CFC.sqrt T) R := by
    rw [CFC.sqrt_eq_real_sqrt T hTnn, cfcₙ_eq_cfc]
    exact hcomm.cfc_real Real.sqrt
  have heq : CFC.sqrt T ∘L R ∘L CFC.sqrt T = T ∘L R := by
    calc CFC.sqrt T ∘L R ∘L CFC.sqrt T
        = CFC.sqrt T ∘L (CFC.sqrt T ∘L R) := by
            change CFC.sqrt T ∘L (R * CFC.sqrt T) = CFC.sqrt T ∘L (CFC.sqrt T * R)
            rw [hcomm_sqrt.eq]
      _ = (CFC.sqrt T ∘L CFC.sqrt T) ∘L R := (comp_assoc _ _ _).symm
      _ = T ∘L R := by rw [cfcSqrt_comp_cfcSqrt hTnn]
  rw [heq]
  exact comp_posAddSmulEquiv_symm_le_one T hT hlam

/-- **Bounded-operator resolvent sandwich inequality.** If `T : H →L[ℝ] H` is positive, `0 ≤ M`,
`T ≤ M • 1`, and `0 < lam`, then `R ∘L T ∘L R ≤ (M / (M + lam)) • R`, where
`R = (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap`. -/
theorem posAddSmulEquiv_symm_comp_self_comp_symm_le_of_le_smul {T : H →L[ℝ] H}
    (hT : T.IsPositive) {M lam : ℝ} (hM : 0 ≤ M) (hTM : T ≤ M • (1 : H →L[ℝ] H))
    (hlam : 0 < lam) :
    let R := (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
    R ∘L T ∘L R ≤ (M / (M + lam)) • R := by
  intro R
  have hMlam : 0 < M + lam := by linarith
  have hR_nn : 0 ≤ R := isPositive_posAddSmulEquiv_symm T hT hlam
  have hR_le : (M + lam)⁻¹ • (1 : H →L[ℝ] H) ≤ R := by
    have hsp1 : IsStrictlyPositive ((M + lam) • (1 : H →L[ℝ] H)) :=
      isStrictlyPositive_of_smul_one_le
        (IsSelfAdjoint.smul (IsSelfAdjoint.all (M + lam)) (IsSelfAdjoint.one _)) hMlam le_rfl
    have hsp2 : IsStrictlyPositive (T + lam • (1 : H →L[ℝ] H)) :=
      isStrictlyPositive_posAddSmulEquiv T hT hlam
    have hle_shift : T + lam • (1 : H →L[ℝ] H) ≤ (M + lam) • (1 : H →L[ℝ] H) := by
      rw [add_smul]
      exact add_le_add_left hTM (lam • (1 : H →L[ℝ] H))
    have hinv := ringInverse_le_ringInverse_of_le hsp2 hsp1 hle_shift
    rw [ringInverse_pos_smul hMlam isUnit_one, Ring.inverse_one,
      ← posAddSmulEquiv_symm_eq_ringInverse T hT hlam] at hinv
    exact hinv
  have hR2_ge : (M + lam)⁻¹ • R ≤ R ∘L R := by
    have hconj := conj_cfcSqrt_le_conj_cfcSqrt (A := R) hR_le
    rwa [cfcSqrt_comp_smul_one_comp_cfcSqrt hR_nn, cfcSqrt_comp_self_comp_cfcSqrt hR_nn] at hconj
  have hlamR2 : (lam / (M + lam)) • R ≤ lam • (R ∘L R) := by
    have h := smul_nonneg_le_smul hlam.le hR2_ge
    rwa [smul_smul, ← div_eq_mul_inv] at h
  have hRTR_eq : R ∘L T ∘L R = R - lam • (R ∘L R) := by
    have h2 : R ∘L (T ∘L R + lam • R) = R ∘L 1 :=
      congrArg (R.comp ·) (comp_posAddSmulEquiv_symm_add_smul T hT hlam)
    rw [comp_add, comp_smul, show R ∘L (1 : H →L[ℝ] H) = R from mul_one R] at h2
    exact eq_sub_of_add_eq h2
  rw [hRTR_eq]
  have hcoeff : (1 : ℝ) - lam / (M + lam) = M / (M + lam) := by field_simp [hMlam.ne']; ring
  have hsub := sub_le_sub_left hlamR2 R
  rwa [show R - (lam / (M + lam)) • R = (M / (M + lam)) • R by rw [← hcoeff, sub_smul, one_smul]]
    at hsub

/-- **Unconditional AM–GM resolvent bound.** For any positive operator `T : H →L[ℝ] H` and
`0 < lam`, `R ∘L T ∘L R ≤ (4 * lam)⁻¹ • 1`, where
`R = (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap`. -/
theorem posAddSmulEquiv_symm_comp_self_comp_symm_le_inv_four_mul (T : H →L[ℝ] H)
    (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    let R := (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
    R ∘L T ∘L R ≤ (4 * lam)⁻¹ • (1 : H →L[ℝ] H) := by
  intro R
  have hRsa : IsSelfAdjoint R := isSelfAdjoint_posAddSmulEquiv_symm T hT hlam
  have hRTR_sa : IsSelfAdjoint (R ∘L T ∘L R) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hRsa.adjoint_eq,
      hT.isSelfAdjoint.adjoint_eq, comp_assoc]
  rw [le_smul_one_iff_upperFormBoundOn hRTR_sa, upperFormBoundOn_iff]
  intro x _
  set y : H := R x
  have hx : T y + lam • y = x := by
    simpa only [y, R, ContinuousLinearEquiv.coe_coe, posAddSmulEquiv_apply] using
      (posAddSmulEquiv T hT hlam).apply_symm_apply x
  have hquad : RCLike.re ⟪(R ∘L T ∘L R) x, x⟫_ℝ = ⟪T y, y⟫_ℝ := by
    simp only [RCLike.re_to_real, comp_apply]
    rw [← hRsa.adjoint_eq, adjoint_inner_left, hRsa.adjoint_eq]
  rw [hquad]
  have hnorm_sq : ‖x‖ ^ 2 = ‖T y‖ ^ 2 + 2 * lam * ⟪T y, y⟫_ℝ + lam ^ 2 * ‖y‖ ^ 2 := by
    rw [← hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow,
      real_inner_smul_right]
    ring
  have hcs : ⟪T y, y⟫_ℝ ≤ ‖T y‖ * ‖y‖ := real_inner_le_norm (T y) y
  have hamgm : 2 * (lam * (‖T y‖ * ‖y‖)) ≤ ‖T y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖T y‖ - lam * ‖y‖)]
  have h4 : 4 * lam * ⟪T y, y⟫_ℝ ≤ ‖x‖ ^ 2 := by nlinarith
  have h4pos : 0 < 4 * lam := by positivity
  rw [inv_mul_eq_div, le_div_iff₀' h4pos]
  exact h4

/-- **Squared operator-norm resolvent inequality.** For positive `T : H →L[ℝ] H`, `0 < lam`,
`R = (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap`, and any bounded `A : H →L[ℝ] H'`,
`‖A ∘L R‖ ^ 2 ≤ lam⁻¹ * ‖A ∘L R ∘L A.adjoint‖`. -/
theorem opNorm_comp_posAddSmulEquiv_symm_sq_le (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (A : H →L[ℝ] H') :
    let R := (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
    ‖A ∘L R‖ ^ 2 ≤ lam⁻¹ * ‖A ∘L R ∘L A.adjoint‖ := by
  intro R
  have hR_nn : 0 ≤ R := isPositive_posAddSmulEquiv_symm T hT hlam
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_posAddSmulEquiv_symm T hT hlam
  have hR_le : R ≤ lam⁻¹ • (1 : H →L[ℝ] H) :=
    (opNorm_le_iff_le_smul_one_of_nonneg hR_nn (inv_nonneg.mpr hlam.le)).mp
      (opNorm_posAddSmulEquiv_symm_le T hT hlam)
  have hR2_le : R ∘L R ≤ lam⁻¹ • R := by
    have hconj := conj_cfcSqrt_le_conj_cfcSqrt (A := R) hR_le
    rwa [cfcSqrt_comp_self_comp_cfcSqrt hR_nn, cfcSqrt_comp_smul_one_comp_cfcSqrt hR_nn] at hconj
  have hconjA := conj_le_conj_of_le hR2_le A.adjoint
  rw [adjoint_adjoint] at hconjA
  have hlhs_A : A ∘L (R ∘L R) ∘L A.adjoint = (A ∘L R) ∘L (A ∘L R).adjoint := by
    simp only [adjoint_comp, hR_sa.adjoint_eq, comp_assoc]
  have hrhs_A : A ∘L (lam⁻¹ • R) ∘L A.adjoint = lam⁻¹ • (A ∘L R ∘L A.adjoint) := by
    simp only [smul_comp, comp_smul]
  rw [hlhs_A, hrhs_A] at hconjA
  have hnn_lhs : 0 ≤ (A ∘L R) ∘L (A ∘L R).adjoint :=
    nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint (A ∘L R))
  have hnorm_le := norm_le_norm_of_nonneg_of_le hnn_lhs hconjA
  have hsq : ‖(A ∘L R) ∘L (A ∘L R).adjoint‖ = ‖A ∘L R‖ ^ 2 := by
    have h := norm_adjoint_comp_self (A ∘L R).adjoint
    rw [adjoint_adjoint, adjoint.norm_map, ← sq] at h
    exact h
  rw [hsq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)] at hnorm_le
  exact hnorm_le

/-- **Relative resolvent domination bound.** If `S, T : H →L[ℝ] H` are positive, `0 < c`,
`c • S ≤ T`, and `0 < lam`, then
`‖CFC.sqrt S ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap ∘L CFC.sqrt S‖ ≤ c⁻¹`. -/
theorem opNorm_comp_posAddSmulEquiv_symm_le_of_le {S T : H →L[ℝ] H}
    (hS : S.IsPositive) (hT : T.IsPositive) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hST : c • S ≤ T) :
    ‖CFC.sqrt S ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap ∘L CFC.sqrt S‖ ≤ c⁻¹ := by
  set R := (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
  have hcS : (c • S).IsPositive :=
    nonneg_iff_isPositive.mp (smul_nonneg hc.le (nonneg_iff_isPositive.mpr hS))
  have hR_le : R ≤ (posAddSmulEquiv (c • S) hcS hlam).symm.toContinuousLinearMap :=
    posAddSmulEquiv_symm_le_of_le hcS hT hST hlam
  have hconj := conj_cfcSqrt_le_conj_cfcSqrt (A := S) hR_le
  have hR_nn : 0 ≤ R := isPositive_posAddSmulEquiv_symm T hT hlam
  have hconj_nn : 0 ≤ CFC.sqrt S ∘L R ∘L CFC.sqrt S := by
    simpa only [adjoint_cfcSqrt, comp_zero, zero_comp] using
      conj_le_conj_of_le hR_nn (CFC.sqrt S)
  have hsqrt_smul : CFC.sqrt (c • S) = (Real.sqrt c) • CFC.sqrt S := by
    refine ((eq_cfcSqrt_iff (smul_nonneg hc.le (nonneg_iff_isPositive.mpr hS))).mpr
      ⟨smul_nonneg (Real.sqrt_nonneg c) (CFC.sqrt_nonneg S), ?_⟩).symm
    rw [smul_comp, comp_smul, smul_smul, Real.mul_self_sqrt hc.le,
      cfcSqrt_comp_cfcSqrt (nonneg_iff_isPositive.mpr hS)]
  have hbound_cS : CFC.sqrt (c • S) ∘L
      (posAddSmulEquiv (c • S) hcS hlam).symm.toContinuousLinearMap ∘L CFC.sqrt (c • S) ≤ 1 :=
    cfcSqrt_comp_posAddSmulEquiv_symm_comp_cfcSqrt_le_one (c • S) hcS hlam
  rw [hsqrt_smul] at hbound_cS
  have hfactor : ((Real.sqrt c) • CFC.sqrt S) ∘L
      (posAddSmulEquiv (c • S) hcS hlam).symm.toContinuousLinearMap ∘L
        ((Real.sqrt c) • CFC.sqrt S) =
      c • (CFC.sqrt S ∘L (posAddSmulEquiv (c • S) hcS hlam).symm.toContinuousLinearMap ∘L
        CFC.sqrt S) := by
    simp only [smul_comp, comp_smul, smul_smul, Real.mul_self_sqrt hc.le]
  rw [hfactor] at hbound_cS
  have hscaled := smul_nonneg_le_smul (inv_nonneg.mpr hc.le) hbound_cS
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hscaled
  exact (opNorm_le_iff_le_smul_one_of_nonneg hconj_nn (inv_nonneg.mpr hc.le)).mpr
    (hconj.trans hscaled)

end ResolventBounds

/-! ### 4. Trace-Class Monotonicity in the Loewner Order -/

section TraceClassMonotonicity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **Loewner monotonicity of the nuclear / trace-class gauge.** If `0 ≤ S` and `S ≤ T`, then
`S.nuclearENorm ≤ T.nuclearENorm`. -/
theorem nuclearENorm_le_of_nonneg_le {S T : E →L[𝕜] E} (hS : 0 ≤ S) (hST : S ≤ T) :
    S.nuclearENorm ≤ T.nuclearENorm :=
  nuclearENorm_le_of_forall_kyFanGauge_le fun k ↦
    (nonneg_iff_isPositive.mp hS).kyFanGauge_mono hST k

/-- **Loewner domination preserves trace-class membership.** If `0 ≤ S`, `S ≤ T`, and
`T.nuclearENorm < ∞`, then `S.nuclearENorm < ∞`. -/
theorem nuclearENorm_lt_top_of_nonneg_le {S T : E →L[𝕜] E}
    (hS : 0 ≤ S) (hST : S ≤ T) (hT : T.nuclearENorm < ∞) :
    S.nuclearENorm < ∞ :=
  (nuclearENorm_le_of_nonneg_le hS hST).trans_lt hT

private lemma mem_traceClass_of_nuclearENorm_lt_top {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

/-- For a nonnegative trace-class operator `S : E →L[𝕜] E`, `0 ≤ RCLike.re S.operatorTrace`. -/
theorem operatorTrace_nonneg_of_nonneg {S : E →L[𝕜] E} (hS : 0 ≤ S) (hStc : S.nuclearENorm < ∞) :
    0 ≤ RCLike.re S.operatorTrace := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have hsum : S.HasSummableDiagonalTrace b₀ :=
    hasSummableDiagonalTrace_of_mem_traceClass (mem_traceClass_of_nuclearENorm_lt_top hStc) b₀
  rw [operatorTrace_def, RCLike.re_tsum 𝕜 hsum]
  exact tsum_nonneg fun i ↦ (nonneg_iff_isPositive.mp hS).re_inner_nonneg_right (b₀ i)

/-- **Loewner monotonicity of the canonical operator trace (general `RCLike 𝕜`).** If `0 ≤ S`,
`S ≤ T`, and `T.nuclearENorm < ∞`, then `S.nuclearENorm < ∞` and
`RCLike.re S.operatorTrace ≤ RCLike.re T.operatorTrace`. -/
theorem re_operatorTrace_le_of_le {S T : E →L[𝕜] E}
    (hS : 0 ≤ S) (hST : S ≤ T) (hT : T.nuclearENorm < ∞) :
    S.nuclearENorm < ∞ ∧ RCLike.re S.operatorTrace ≤ RCLike.re T.operatorTrace := by
  have hStc : S.nuclearENorm < ∞ := nuclearENorm_lt_top_of_nonneg_le hS hST hT
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have hSsum : S.HasSummableDiagonalTrace b₀ :=
    hasSummableDiagonalTrace_of_mem_traceClass (mem_traceClass_of_nuclearENorm_lt_top hStc) b₀
  have hTsum : T.HasSummableDiagonalTrace b₀ :=
    hasSummableDiagonalTrace_of_mem_traceClass (mem_traceClass_of_nuclearENorm_lt_top hT) b₀
  refine ⟨hStc, ?_⟩
  rw [operatorTrace_def, operatorTrace_def, RCLike.re_tsum 𝕜 hSsum, RCLike.re_tsum 𝕜 hTsum]
  exact Summable.tsum_le_tsum (fun i ↦ re_inner_right_le_of_le hST (b₀ i))
    (RCLike.reCLM.summable hSsum) (RCLike.reCLM.summable hTsum)

/-- **Loewner monotonicity of the canonical operator trace on real Hilbert spaces.** If `0 ≤ S`,
`S ≤ T`, and `T.nuclearENorm < ∞`, then `S.nuclearENorm < ∞` and
`S.operatorTrace ≤ T.operatorTrace`. -/
theorem operatorTrace_le_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S T : H →L[ℝ] H}
    (hS : 0 ≤ S) (hST : S ≤ T) (hT : T.nuclearENorm < ∞) :
    S.nuclearENorm < ∞ ∧ S.operatorTrace ≤ T.operatorTrace := by
  simpa only [RCLike.re_to_real] using re_operatorTrace_le_of_le hS hST hT

section TraceConjugation

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma nuclearENorm_cfcSqrt_comp_comp_cfcSqrt_lt_top {M X : E →L[𝕜] E}
    (hM : 0 ≤ M) (hMtc : M.nuclearENorm < ∞) :
    (CFC.sqrt M ∘L X ∘L CFC.sqrt M).nuclearENorm < ∞ := by
  have hM_hs : (CFC.sqrt M).IsHilbertSchmidt := by
    let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b₀,
      hilbertSchmidtEnergy_ne_top_iff_summable _ b₀]
    have hsum : M.HasSummableDiagonalTrace b₀ :=
      hasSummableDiagonalTrace_of_mem_traceClass (mem_traceClass_of_nuclearENorm_lt_top hMtc) b₀
    have hre : Summable fun i ↦ RCLike.re ⟪b₀ i, M (b₀ i)⟫_𝕜 := RCLike.reCLM.summable hsum
    refine hre.congr fun i ↦ ?_
    rw [inner_apply_eq_inner_cfcSqrt hM (b₀ i) (b₀ i), inner_self_eq_norm_sq]
  exact (hM_hs.comp_right X).nuclearENorm_comp_lt_top hM_hs

/-- **Trace antitonicity under inverse congruence.** For a positive trace-class operator
`M : E →L[𝕜] E` and strictly positive operators `A ≤ B`,
`RCLike.re (CFC.sqrt M ∘L Ring.inverse B ∘L CFC.sqrt M).operatorTrace ≤
 RCLike.re (CFC.sqrt M ∘L Ring.inverse A ∘L CFC.sqrt M).operatorTrace`. -/
theorem operatorTrace_conj_le_of_le {M A B : E →L[𝕜] E}
    (hM : 0 ≤ M) (hMtc : M.nuclearENorm < ∞)
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hAB : A ≤ B) :
    RCLike.re (CFC.sqrt M ∘L Ring.inverse B ∘L CFC.sqrt M).operatorTrace ≤
      RCLike.re (CFC.sqrt M ∘L Ring.inverse A ∘L CFC.sqrt M).operatorTrace := by
  have hinv_le : Ring.inverse B ≤ Ring.inverse A := ringInverse_le_ringInverse_of_le hA hB hAB
  have hBinv_nn : 0 ≤ Ring.inverse B := by
    rw [← invSqrt_comp_invSqrt_eq_inv hB]
    have h := isPositive_adjoint_comp_self (invSqrt B)
    rw [adjoint_invSqrt] at h
    exact nonneg_iff_isPositive.mpr h
  have hconj_nn : 0 ≤ CFC.sqrt M ∘L Ring.inverse B ∘L CFC.sqrt M := by
    simpa only [adjoint_cfcSqrt, comp_zero, zero_comp] using
      conj_le_conj_of_le hBinv_nn (CFC.sqrt M)
  have hconj_le : CFC.sqrt M ∘L Ring.inverse B ∘L CFC.sqrt M ≤
      CFC.sqrt M ∘L Ring.inverse A ∘L CFC.sqrt M :=
    conj_cfcSqrt_le_conj_cfcSqrt hinv_le
  have hAtc : (CFC.sqrt M ∘L Ring.inverse A ∘L CFC.sqrt M).nuclearENorm < ∞ :=
    nuclearENorm_cfcSqrt_comp_comp_cfcSqrt_lt_top hM hMtc
  exact (re_operatorTrace_le_of_le hconj_nn hconj_le hAtc).2

end TraceConjugation

section RealTraceAndDiagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Real resolvent specialization of inverse-congruence trace antitonicity.** For positive
trace-class `M : H →L[ℝ] H`, positive `S ≤ T`, and `0 < lam`,
`(CFC.sqrt M ∘L (T + lam • 1)⁻¹ ∘L CFC.sqrt M).operatorTrace ≤
 (CFC.sqrt M ∘L (S + lam • 1)⁻¹ ∘L CFC.sqrt M).operatorTrace`. -/
theorem operatorTrace_conj_posAddSmulEquiv_symm_le_of_le {M S T : H →L[ℝ] H}
    (hM : 0 ≤ M) (hMtc : M.nuclearENorm < ∞)
    (hS : S.IsPositive) (hT : T.IsPositive) (hST : S ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    (CFC.sqrt M ∘L (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap ∘L
        CFC.sqrt M).operatorTrace ≤
      (CFC.sqrt M ∘L (posAddSmulEquiv S hS hlam).symm.toContinuousLinearMap ∘L
        CFC.sqrt M).operatorTrace := by
  rw [posAddSmulEquiv_symm_eq_ringInverse T hT hlam,
    posAddSmulEquiv_symm_eq_ringInverse S hS hlam]
  simpa only [RCLike.re_to_real] using
    operatorTrace_conj_le_of_le hM hMtc
      (isStrictlyPositive_posAddSmulEquiv S hS hlam)
      (isStrictlyPositive_posAddSmulEquiv T hT hlam)
      (add_le_add_left hST (lam • (1 : H →L[ℝ] H)))

private lemma cfcSqrt_apply_of_diag {ι : Type*} {M : H →L[ℝ] H} (b : HilbertBasis ι ℝ H)
    {μ : ι → ℝ} (hM_diag : ∀ i, M (b i) = μ i • b i) (hμ0 : ∀ i, 0 ≤ μ i) :
    0 ≤ M ∧ ∀ i, CFC.sqrt M (b i) = (Real.sqrt (μ i)) • b i := by
  classical
  have hμ_bdd : ∀ i, μ i ≤ ‖M‖ := fun i ↦ by
    have h := M.le_opNorm (b i)
    rw [hM_diag i, norm_smul, b.orthonormal.norm_eq_one i, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hμ0 i)] at h
    exact h
  have hM_coord (x : H) (i : ι) : b.repr (M x) i = μ i * b.repr x i := by
    have h1 : HasSum (fun j ↦ b.repr x j • (μ j • b j)) (M x) :=
      ((b.hasSum_repr x).mapL M).congr_fun fun j ↦ by rw [map_smul, hM_diag j]
    have h2 : HasSum (fun j ↦ ⟪b i, b.repr x j • (μ j • b j)⟫_ℝ) ⟪b i, M x⟫_ℝ :=
      h1.mapL (innerSL ℝ (b i))
    have h3 : HasSum (fun j ↦ if j = i then μ i * b.repr x i else 0) (μ i * b.repr x i) :=
      hasSum_ite_eq i (μ i * b.repr x i)
    have h2' : HasSum (fun j ↦ if j = i then μ i * b.repr x i else 0) ⟪b i, M x⟫_ℝ :=
      h2.congr_fun fun j ↦ by
        rw [real_inner_smul_right, real_inner_smul_right]
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one j, one_pow,
            mul_one, mul_comm]
        · rw [ite_eq_right hji, b.orthonormal.2 (Ne.symm hji), mul_zero, mul_zero]
    rw [b.repr_apply_apply]
    exact h2'.unique h3
  have hM_nn : 0 ≤ M := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ
      rw [← b.repr.inner_map_map (M x) y, ← b.repr.inner_map_map x (M y),
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun i ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hM_coord]
      ring
    · rw [reApplyInnerSelf_apply, RCLike.re_to_real, ← b.repr.inner_map_map (M x) x,
        lp.inner_eq_tsum]
      refine tsum_nonneg fun i ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hM_coord]
      nlinarith [hμ0 i, sq_nonneg (b.repr x i)]
  let d : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨fun i ↦ Real.sqrt (μ i), by
      refine memℓp_infty ⟨Real.sqrt ‖M‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hμ_bdd i)⟩
  let S : H →L[ℝ] H :=
    b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((lp.diagonalCLM (p := (2 : ℝ≥0∞)) d).comp b.repr.toLinearIsometry.toContinuousLinearMap)
  have hS_coord (x : H) (i : ι) : b.repr (S x) i = Real.sqrt (μ i) * b.repr x i := by
    simp [S, d]
  have hS_diag (i : ι) : S (b i) = (Real.sqrt (μ i)) • b i := by
    apply b.repr.injective
    ext j
    rw [hS_coord (b i) j, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
    by_cases hji : j = i
    · subst hji; simp
    · simp [lp.single_apply, Pi.single_eq_of_ne hji]
  have hS_nn : 0 ≤ S := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
      rw [← b.repr.inner_map_map (S x) y, ← b.repr.inner_map_map x (S y),
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun i ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hS_coord]
      ring
    · rw [reApplyInnerSelf_apply, RCLike.re_to_real, ← b.repr.inner_map_map (S x) x,
        lp.inner_eq_tsum]
      refine tsum_nonneg fun i ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hS_coord]
      nlinarith [Real.sqrt_nonneg (μ i), sq_nonneg (b.repr x i)]
  have hS_sq : S ∘L S = M := by
    ext x
    apply b.repr.injective
    ext i
    rw [comp_apply, hS_coord, hS_coord, hM_coord, ← mul_assoc, Real.mul_self_sqrt (hμ0 i)]
  have hS_eq : S = CFC.sqrt M := (eq_cfcSqrt_iff hM_nn).mpr ⟨hS_nn, hS_sq⟩
  exact ⟨hM_nn, fun i ↦ by rw [← hS_eq, hS_diag i]⟩

/-- **Trace of a diagonalizable positive operator.** If a Hilbert basis `b : HilbertBasis ι ℝ H`
diagonalizes `M : H →L[ℝ] H` with nonnegative summable eigenvalues `μ : ι → ℝ`, then `M` is
trace-class (`M.nuclearENorm < ∞`) and `M.operatorTrace = ∑' i, μ i`. -/
theorem operatorTrace_diag_eq_tsum {ι : Type*} {M : H →L[ℝ] H} (b : HilbertBasis ι ℝ H)
    {μ : ι → ℝ} (hM_diag : ∀ i, M (b i) = μ i • b i)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ) :
    M.nuclearENorm < ∞ ∧ M.operatorTrace = ∑' i, μ i := by
  obtain ⟨hM_nn, hsqrt_diag⟩ := cfcSqrt_apply_of_diag b hM_diag hμ0
  have hsqrt_hs : (CFC.sqrt M).IsHilbertSchmidt := by
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      hilbertSchmidtEnergy_ne_top_iff_summable _ b]
    refine hμ_sum.congr fun i ↦ ?_
    rw [hsqrt_diag i, norm_smul, b.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hμ0 i)]
  have hMtc : M.nuclearENorm < ∞ := by
    rw [← cfcSqrt_comp_cfcSqrt hM_nn]
    exact hsqrt_hs.nuclearENorm_comp_lt_top hsqrt_hs
  refine ⟨hMtc, ?_⟩
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (mem_traceClass_of_nuclearENorm_lt_top hMtc) b]
  refine tsum_congr fun i ↦ ?_
  rw [hM_diag i, real_inner_smul_right, real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one i, one_pow, mul_one]

/-- **Exact diagonal resolvent trace formula.** If `b : HilbertBasis ι ℝ H` diagonalizes
`M : H →L[ℝ] H` with nonnegative summable eigenvalues `μ : ι → ℝ`, then for `0 < c` and `0 < lam`,
`(CFC.sqrt M ∘L (c • M + lam • 1)⁻¹ ∘L CFC.sqrt M).operatorTrace = ∑' i, μ i / (c * μ i + lam)`. -/
theorem operatorTrace_diag_posAddSmulEquiv_symm {ι : Type*} {M : H →L[ℝ] H}
    (b : HilbertBasis ι ℝ H) {μ : ι → ℝ} (hM_diag : ∀ i, M (b i) = μ i • b i)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hcM : (c • M).IsPositive) :
    (CFC.sqrt M ∘L (posAddSmulEquiv (c • M) hcM hlam).symm.toContinuousLinearMap ∘L
        CFC.sqrt M).operatorTrace = ∑' i, μ i / (c * μ i + lam) := by
  obtain ⟨hM_nn, hsqrt_diag⟩ := cfcSqrt_apply_of_diag b hM_diag hμ0
  have hMtc : M.nuclearENorm < ∞ := (operatorTrace_diag_eq_tsum b hM_diag hμ0 hμ_sum).1
  set R := (posAddSmulEquiv (c • M) hcM hlam).symm.toContinuousLinearMap
  have htc : (CFC.sqrt M ∘L R ∘L CFC.sqrt M).nuclearENorm < ∞ :=
    nuclearENorm_cfcSqrt_comp_comp_cfcSqrt_lt_top hM_nn hMtc
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (mem_traceClass_of_nuclearENorm_lt_top htc) b]
  refine tsum_congr fun i ↦ ?_
  have hdenom : 0 < c * μ i + lam := by nlinarith [hμ0 i]
  have hR_bi : R (b i) = (c * μ i + lam)⁻¹ • b i := by
    have hf : posAddSmulEquiv (c • M) hcM hlam ((c * μ i + lam)⁻¹ • b i) = b i := by
      rw [posAddSmulEquiv_apply, map_smul, smul_apply, hM_diag i, smul_smul, smul_smul,
        smul_smul, ← add_smul]
      have h1 : (c * μ i + lam)⁻¹ * (c * μ i) + (c * μ i + lam)⁻¹ * lam = 1 := by
        field_simp [hdenom.ne']
      have h2 : (c * μ i + lam)⁻¹ * c * μ i + lam * (c * μ i + lam)⁻¹ = 1 := by
        linarith [h1]
      rw [h2, one_smul]
    have hsymm := congrArg (posAddSmulEquiv (c • M) hcM hlam).symm hf
    rw [(posAddSmulEquiv (c • M) hcM hlam).symm_apply_apply] at hsymm
    exact hsymm.symm
  simp only [comp_apply, hsqrt_diag i, map_smul, hR_bi, smul_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow, mul_one]
  calc Real.sqrt (μ i) * (c * μ i + lam)⁻¹ * Real.sqrt (μ i)
      = (Real.sqrt (μ i) * Real.sqrt (μ i)) * (c * μ i + lam)⁻¹ := by ring
    _ = μ i / (c * μ i + lam) := by rw [Real.mul_self_sqrt (hμ0 i), div_eq_mul_inv]

end RealTraceAndDiagonal

end TraceClassMonotonicity

/-! ### 5. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def symFinTwo (a b d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![a * x 0 + b * x 1, b * x 0 + d * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma symFinTwo_apply (a b d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symFinTwo a b d x = WithLp.toLp 2 ![a * x 0 + b * x 1, b * x 0 + d * x 1] := rfl

private lemma isSelfAdjoint_symFinTwo (a b d : ℝ) : IsSelfAdjoint (symFinTwo a b d) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [coe_coe, symFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma symFinTwo_nonneg_of_pos {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * d) :
    0 ≤ symFinTwo a b d := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_symFinTwo a b d, fun x ↦ ?_⟩
  simp only [reApplyInnerSelf_apply, RCLike.re_to_real, symFinTwo_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hquad : a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
  nlinarith [sq_nonneg (a * x 0 + b * x 1), sq_nonneg (x 1)]

private lemma symFinTwo_sub (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    symFinTwo a₁ b₁ d₁ - symFinTwo a₂ b₂ d₂ = symFinTwo (a₁ - a₂) (b₁ - b₂) (d₁ - d₂) := by
  ext x i
  fin_cases i <;> simp [symFinTwo_apply] <;> ring

private lemma one_smul_one_le_symFinTwo_diag {d : ℝ} (hd : 1 ≤ d) :
    (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ symFinTwo 1 0 d := by
  rw [le_def, ← nonneg_iff_isPositive]
  have hsub : symFinTwo 1 0 d - (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) =
      symFinTwo 0 0 (d - 1) := by
    ext x i; fin_cases i <;> simp [symFinTwo_apply]; ring
  rw [hsub, nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_symFinTwo 0 0 (d - 1), fun x ↦ ?_⟩
  simp only [reApplyInnerSelf_apply, RCLike.re_to_real, symFinTwo_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 1)]

/-- **Positive non-commuting witness for Loewner inversion antitonicity.** On
`EuclideanSpace ℝ (Fin 2)`, there exist non-commuting strictly positive operators `A` and `B`
with `A ≤ B` and `Ring.inverse B ≤ Ring.inverse A`. -/
theorem exists_noncommuting_strictlyPositive_ringInverse_le_finTwo :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ≤ B ∧
      A ∘L B ≠ B ∘L A ∧ Ring.inverse B ≤ Ring.inverse A := by
  let A := symFinTwo 1 0 2
  let B := symFinTwo 3 1 4
  have hA_lo : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ A :=
    one_smul_one_le_symFinTwo_diag (by norm_num)
  have hA_sp : IsStrictlyPositive A :=
    isStrictlyPositive_of_smul_one_le (isSelfAdjoint_symFinTwo 1 0 2) zero_lt_one hA_lo
  have hAB : A ≤ B := by
    rw [le_def, ← nonneg_iff_isPositive, symFinTwo_sub]
    exact symFinTwo_nonneg_of_pos (by norm_num) (by norm_num)
  have hB_sp : IsStrictlyPositive B :=
    isStrictlyPositive_of_smul_one_le (isSelfAdjoint_symFinTwo 3 1 4) zero_lt_one (hA_lo.trans hAB)
  have hnoncomm : A ∘L B ≠ B ∘L A := by
    intro h
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun h (WithLp.toLp 2 ![0, 1]))
    simp [A, B, symFinTwo_apply] at hv
  exact ⟨A, B, hA_sp, hB_sp, hAB, hnoncomm, ringInverse_le_ringInverse_of_le hA_sp hB_sp hAB⟩

/-- **Sharpness counterexample: operator squaring is not Loewner monotone.** On
`EuclideanSpace ℝ (Fin 2)`, there exist strictly positive operators `A` and `B` with `A ≤ B` such
that `¬ (A ∘L A ≤ B ∘L B)`. -/
theorem exists_strictlyPositive_le_not_sq_le_finTwo :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ≤ B ∧ ¬ (A ∘L A ≤ B ∘L B) := by
  let A := symFinTwo 1 0 3
  let B := symFinTwo 2 1 4
  have hA_lo : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ A :=
    one_smul_one_le_symFinTwo_diag (by norm_num)
  have hA_sp : IsStrictlyPositive A :=
    isStrictlyPositive_of_smul_one_le (isSelfAdjoint_symFinTwo 1 0 3) zero_lt_one hA_lo
  have hAB : A ≤ B := by
    rw [le_def, ← nonneg_iff_isPositive, symFinTwo_sub]
    exact symFinTwo_nonneg_of_pos (by norm_num) (by norm_num)
  have hB_sp : IsStrictlyPositive B :=
    isStrictlyPositive_of_smul_one_le (isSelfAdjoint_symFinTwo 2 1 4) zero_lt_one (hA_lo.trans hAB)
  have hnot_sq : ¬ (A ∘L A ≤ B ∘L B) := by
    intro hsq
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 2]
    have hx := re_inner_le_of_le hsq x
    simp only [RCLike.re_to_real, comp_apply, A, B, symFinTwo_apply, x,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hx
    norm_num at hx
  exact ⟨A, B, hA_sp, hB_sp, hAB, hnot_sq⟩

end Witnesses

end ContinuousLinearMap
