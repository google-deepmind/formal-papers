module

public import PaperLib.Analysis.Normed.HomogeneousPoly.Lindenstrauss
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import PaperLib.Analysis.NormaloidOperator.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Minimum Modulus and Absolutely Norm- and Minimum-Attaining Operators

This module develops the minimum modulus `PaperLib.ContinuousLinearMap.minimumModulus`, essential
minimum modulus `PaperLib.ContinuousLinearMap.essentialMinimumModulus`, minimum-attaining operators
`PaperLib.ContinuousLinearMap.IsMinimumAttaining`, and the classes of absolutely norm-attaining
($\mathcal{AN}$) and absolutely minimum-attaining ($\mathcal{AM}$) operators on Hilbert spaces,
extending `PaperLib.ContinuousLinearMap.IsNormAttaining` from
`PaperLib.Analysis.Normed.HomogeneousPoly.Lindenstrauss`.

## Main declarations

* Unit-sphere norm attainment and Hilbert bridges:
  `PaperLib.ContinuousLinearMap.isNormAttaining_iff_exists_norm_eq_one`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_modulus_iff`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_adjoint_comp_self_iff`,
  `PaperLib.ContinuousLinearMap.IsPositive.isNormAttaining_iff_ker_sub_norm_ne_bot`,
  `PaperLib.IsCompactOperator.isNormAttaining`, `PaperLib.Isometry.isNormAttaining`.
* Minimum modulus, minimum-attaining operators, and essential minimum modulus:
  `PaperLib.ContinuousLinearMap.minimumModulus`,
  `PaperLib.ContinuousLinearMap.minimumModulus_def`,
  `PaperLib.ContinuousLinearMap.minimumModulus_zero`,
  `PaperLib.ContinuousLinearMap.minimumModulus_nonneg`,
  `PaperLib.ContinuousLinearMap.minimumModulus_smul`,
  `PaperLib.ContinuousLinearMap.minimumModulus_le_norm_apply_of_norm_eq_one`,
  `PaperLib.ContinuousLinearMap.minimumModulus_mul_norm_le_norm_apply`,
  `PaperLib.ContinuousLinearMap.le_minimumModulus_iff`,
  `PaperLib.ContinuousLinearMap.minimumModulus_le_opNorm`,
  `PaperLib.ContinuousLinearMap.minimumModulus_modulus`,
  `PaperLib.ContinuousLinearMap.minimumModulus_adjoint_comp_self`,
  `PaperLib.ContinuousLinearMap.IsPositive.minimumModulus_eq_rayleighInf`,
  `PaperLib.ContinuousLinearMap.IsPositive.isLeast_realSpectrum_minimumModulus`,
  `PaperLib.ContinuousLinearMap.IsPositive.minimumModulus_mem_spectrum`,
  `PaperLib.ContinuousLinearMap.minimumModulus_pos_iff`,
  `PaperLib.ContinuousLinearMap.IsMinimumAttaining`,
  `PaperLib.ContinuousLinearMap.isMinimumAttaining_def`,
  `PaperLib.ContinuousLinearMap.isMinimumAttaining_iff`,
  `PaperLib.ContinuousLinearMap.isMinimumAttaining_modulus_iff`,
  `PaperLib.ContinuousLinearMap.isMinimumAttaining_of_ker_ne_bot`,
  `PaperLib.ContinuousLinearMap.IsPositive.isMinimumAttaining_iff_ker_sub_minimumModulus_ne_bot`,
  `PaperLib.ContinuousLinearMap.essentialMinimumModulus`,
  `PaperLib.ContinuousLinearMap.essentialMinimumModulus_def`,
  `PaperLib.ContinuousLinearMap.IsPositive.essentialMinimumModulus_eq_essentialInf`,
  `PaperLib.ContinuousLinearMap.essentialMinimumModulus_nonneg`,
  `PaperLib.ContinuousLinearMap.minimumModulus_le_essentialMinimumModulus`,
  `PaperLib.ContinuousLinearMap.mem_realEssentialSpectrum_modulus_essentialMinimumModulus`,
  `PaperLib.ContinuousLinearMap.essentialMinimumModulus_eq_zero_of_isCompactOperator`.
* Absolutely norm- and minimum-attaining operators:
  `PaperLib.ContinuousLinearMap.IsAbsolutelyNormAttaining`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyNormAttaining_def`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyNormAttaining_iff`,
  `PaperLib.ContinuousLinearMap.IsAbsolutelyMinimumAttaining`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyMinimumAttaining_def`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyMinimumAttaining_iff`,
  `PaperLib.ContinuousLinearMap.IsAbsolutelyNormAttaining.isNormAttaining`,
  `PaperLib.ContinuousLinearMap.IsAbsolutelyMinimumAttaining.isMinimumAttaining`,
  `PaperLib.ContinuousLinearMap.IsAbsolutelyNormAttaining.comp_subtypeL`,
  `PaperLib.ContinuousLinearMap.IsAbsolutelyNormAttaining.restrict`,
  `PaperLib.ContinuousLinearMap.IsAbsolutelyMinimumAttaining.comp_subtypeL`,
  `PaperLib.ContinuousLinearMap.IsAbsolutelyMinimumAttaining.restrict`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyNormAttaining_modulus_iff`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyMinimumAttaining_modulus_iff`,
  `PaperLib.IsCompactOperator.isAbsolutelyNormAttaining`,
  `PaperLib.Isometry.isAbsolutelyNormAttaining`,
  `PaperLib.Isometry.isAbsolutelyMinimumAttaining`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyNormAttaining_of_finiteDimensional`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyMinimumAttaining_of_finiteDimensional`.

## References

* G. Ramesh, Shanola S. Sequeira, *Representation and normality of Hyponormal operators in the
  closure of $\mathcal{AN}$-operators*, arXiv:2208.06574 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Submodule Topology _root_.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace PaperLib

namespace ContinuousLinearMap

/-! ### Section 1: Norm-attaining unit-sphere characterizations and Hilbert bridges -/

section NormAttainingSphere

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a nontrivial normed space over `ℝ` or `ℂ`, a bounded operator is norm-attaining iff it
attains its operator norm on the unit sphere. -/
theorem isNormAttaining_iff_exists_norm_eq_one [Nontrivial X] (T : X →L[𝕜] Y) :
    IsNormAttaining T ↔ ∃ x : X, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  rw [isNormAttaining_iff]
  refine ⟨fun ⟨x, hx_le, hTx⟩ ↦ ?_, fun ⟨x, hx1, hTx⟩ ↦ ⟨x, hx1.le, hTx⟩⟩
  by_cases hT : ‖T‖ = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne'], ?_⟩
    simp [norm_eq_zero.mp hT]
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    have h1 : ‖T‖ * 1 ≤ ‖T‖ * ‖x‖ := by
      calc ‖T‖ * 1 = ‖T x‖ := by rw [mul_one, hTx]
        _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    exact ⟨x, le_antisymm hx_le (le_of_mul_le_mul_left h1 hTpos), hTx⟩

end NormAttainingSphere

end ContinuousLinearMap

/-- Every continuous linear isometry is norm-attaining. -/
theorem Isometry.isNormAttaining {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : X →L[𝕜] Y} (hT : Isometry T) :
    ContinuousLinearMap.IsNormAttaining T := by
  by_cases hX : Nontrivial X
  · rw [ContinuousLinearMap.isNormAttaining_iff_exists_norm_eq_one]
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : X := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hnormT : ‖T‖ = 1 := le_antisymm
      (T.opNorm_le_bound zero_le_one fun x ↦ by
        rw [one_mul, hT.norm_map_of_map_zero (map_zero T)])
      (by simpa [hT.norm_map_of_map_zero (map_zero T), hu] using T.le_opNorm u)
    exact ⟨u, hu, by rw [hT.norm_map_of_map_zero (map_zero T), hu, hnormT]⟩
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    rw [Subsingleton.elim T 0]; exact ContinuousLinearMap.isNormAttaining_zero

namespace ContinuousLinearMap

section NormAttainingHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A bounded operator between Hilbert spaces is norm-attaining iff its modulus is
norm-attaining. -/
theorem isNormAttaining_modulus_iff (T : E →L[𝕜] F) :
    IsNormAttaining T.modulus ↔ IsNormAttaining T := by
  simp only [isNormAttaining_iff, norm_modulus_apply, norm_modulus]

/-- A bounded operator between Hilbert spaces is norm-attaining iff `T† ∘L T` is
norm-attaining. -/
theorem isNormAttaining_adjoint_comp_self_iff (T : E →L[𝕜] F) :
    IsNormAttaining (T† ∘L T) ↔ IsNormAttaining T := by
  by_cases hE : Nontrivial E
  · rw [isNormAttaining_iff_exists_norm_eq_one, isNormAttaining_iff_exists_norm_eq_one]
    have hnorm : ‖T† ∘L T‖ = ‖T‖ ^ 2 := by rw [norm_adjoint_comp_self, sq]
    rw [hnorm]
    constructor
    · rintro ⟨x, hx1, hx⟩
      refine ⟨x, hx1, ?_⟩
      by_cases hT0 : ‖T‖ = 0
      · simp [norm_eq_zero.mp hT0]
      · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
        refine le_antisymm ((T.le_opNorm x).trans_eq (by rw [hx1, mul_one])) ?_
        have hle : ‖T‖ ^ 2 ≤ ‖T‖ * ‖T x‖ := calc
          ‖T‖ ^ 2 = ‖(T† ∘L T) x‖ := hx.symm
          _ ≤ ‖T†‖ * ‖T x‖ := T†.le_opNorm (T x)
          _ = ‖T‖ * ‖T x‖ := by rw [adjoint.norm_map]
        nlinarith
    · rintro ⟨x, hx1, hx⟩
      refine ⟨x, hx1, le_antisymm
        (((T† ∘L T).le_opNorm x).trans_eq (by rw [hx1, mul_one, hnorm])) ?_⟩
      calc ‖T‖ ^ 2 = ‖T x‖ ^ 2 := by rw [hx]
        _ = RCLike.re ⟪T x, T x⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) (T x)).symm
        _ = RCLike.re ⟪(T† ∘L T) x, x⟫_𝕜 := by rw [comp_apply, adjoint_inner_left]
        _ ≤ ‖(T† ∘L T) x‖ * ‖x‖ := re_inner_le_norm _ _
        _ = ‖(T† ∘L T) x‖ := by rw [hx1, mul_one]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    simp [Subsingleton.elim T 0]

/-- A positive operator `P` on a nontrivial Hilbert space is norm-attaining iff `‖P‖` is an
eigenvalue of `P`, i.e., `(P - (‖P‖ : 𝕜) • 1).ker ≠ ⊥`. -/
theorem IsPositive.isNormAttaining_iff_ker_sub_norm_ne_bot [Nontrivial E] {P : E →L[𝕜] E}
    (hP : P.IsPositive) :
    IsNormAttaining P ↔ (P - (‖P‖ : 𝕜) • (1 : E →L[𝕜] E)).ker ≠ ⊥ := by
  rw [isNormAttaining_iff_exists_norm_eq_one]
  constructor
  · rintro ⟨x, hx1, hPx⟩
    by_cases hP0 : ‖P‖ = 0
    · simp [norm_eq_zero.mp hP0]
    · have hPpos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg P) (Ne.symm hP0)
      have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; norm_num at hx1
      let Q : E →L[𝕜] E := ((‖P‖ ^ 2 : ℝ) : 𝕜) • (1 : E →L[𝕜] E) - P ∘L P
      have hQapp : ∀ z : E, Q z = ((‖P‖ ^ 2 : ℝ) : 𝕜) • z - P (P z) := fun _ ↦ rfl
      have hcsa : IsSelfAdjoint ((‖P‖ ^ 2 : ℝ) : 𝕜) := by
        rw [IsSelfAdjoint, RCLike.star_def, RCLike.conj_ofReal]
      have hPPsa : IsSelfAdjoint (P ∘L P) := by
        rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, hP.isSelfAdjoint.adjoint_eq]
      have hQsa : IsSelfAdjoint Q := by
        rw [IsSelfAdjoint, star_sub, star_smul, star_one, hcsa.star_eq, hPPsa.star_eq]
      have hQsym : (Q : E →ₗ[𝕜] E).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hQsa
      have hQpos : Q.IsPositive := isPositive_def'.mpr ⟨hQsa, fun z ↦ by
        have hPz_le : ‖P z‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖z‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm z) 2
        have hinner : RCLike.re ⟪P (P z), z⟫_𝕜 = ‖P z‖ ^ 2 := by
          have hs : ⟪P (P z), z⟫_𝕜 = ⟪P z, P z⟫_𝕜 := hP.isSymmetric (P z) z
          rw [hs, inner_self_eq_norm_sq]
        change 0 ≤ RCLike.re ⟪Q z, z⟫_𝕜
        simp only [hQapp, inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hinner]; linarith⟩
      have hQx_inner : RCLike.re ⟪Q x, x⟫_𝕜 = 0 := by
        have hinner : RCLike.re ⟪P (P x), x⟫_𝕜 = ‖P x‖ ^ 2 := by
          have hs : ⟪P (P x), x⟫_𝕜 = ⟪P x, P x⟫_𝕜 := hP.isSymmetric (P x) x
          rw [hs, inner_self_eq_norm_sq]
        simp only [hQapp, inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hx1, one_pow, mul_one, hinner, hPx, sub_self]
      have hQx : Q x = 0 := by
        by_contra hne
        have hpos_qx : 0 < ‖Q x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        let t : ℝ := -‖Q x‖ ^ 2 / (RCLike.re ⟪Q (Q x), Q x⟫_𝕜 + 1)
        have hdenom : 0 < RCLike.re ⟪Q (Q x), Q x⟫_𝕜 + 1 := by
          linarith [hQpos.re_inner_nonneg_left (Q x)]
        have hnonneg := hQpos.re_inner_nonneg_left (x + (t : 𝕜) • Q x)
        have hcross : RCLike.re ⟪Q (Q x), x⟫_𝕜 = ‖Q x‖ ^ 2 := by
          have hs : ⟪Q (Q x), x⟫_𝕜 = ⟪Q x, Q x⟫_𝕜 := hQsym (Q x) x
          rw [hs, inner_self_eq_norm_sq]
        have hcross2 : RCLike.re ⟪Q x, Q x⟫_𝕜 = ‖Q x‖ ^ 2 := inner_self_eq_norm_sq _
        have hexp : RCLike.re ⟪Q (x + (t : 𝕜) • Q x), x + (t : 𝕜) • Q x⟫_𝕜 =
            2 * t * ‖Q x‖ ^ 2 + t ^ 2 * RCLike.re ⟪Q (Q x), Q x⟫_𝕜 := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right,
            inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
            hQx_inner, hcross, hcross2]; ring
        rw [hexp] at hnonneg
        have ht_eq : t * (RCLike.re ⟪Q (Q x), Q x⟫_𝕜 + 1) = -(‖Q x‖ ^ 2) :=
          div_mul_cancel₀ _ hdenom.ne'
        have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) hdenom
        nlinarith [sq_nonneg t, hQpos.re_inner_nonneg_left (Q x)]
      let y : E := (P - (‖P‖ : 𝕜) • (1 : E →L[𝕜] E)) x
      have hPy : P y + (‖P‖ : 𝕜) • y = 0 := by
        have heq : P y + (‖P‖ : 𝕜) • y = -(Q x) := by
          change P (P x - (‖P‖ : 𝕜) • x) + (‖P‖ : 𝕜) • (P x - (‖P‖ : 𝕜) • x) = _
          rw [hQapp, map_sub, map_smul, smul_sub, smul_smul]; push_cast [sq]; abel
        rw [heq, hQx, neg_zero]
      have hy0 : y = 0 := by
        have hre : RCLike.re ⟪P y + (‖P‖ : 𝕜) • y, y⟫_𝕜 = 0 := by
          rw [hPy, inner_zero_left, map_zero]
        have hge : ‖P‖ * ‖y‖ ^ 2 ≤ RCLike.re ⟪P y + (‖P‖ : 𝕜) • y, y⟫_𝕜 := by
          simp only [inner_add_left, map_add, inner_smul_left, RCLike.conj_ofReal,
            RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
          linarith [hP.re_inner_nonneg_left y]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
      exact fun hbot ↦ hx_ne ((Submodule.mem_bot 𝕜).mp (hbot ▸ hy0))
  · intro hne
    obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv_eq : P v = (‖P‖ : 𝕜) • v := sub_eq_zero.mp hv_ker
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne'], ?_⟩
    rw [map_smul, hv_eq, smul_comm, norm_smul, RCLike.norm_ofReal, abs_norm,
      norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hv_pos.ne', mul_one]

end NormAttainingHilbert

end ContinuousLinearMap

/-- Every compact bounded operator between complex Hilbert spaces is norm-attaining. -/
theorem IsCompactOperator.isNormAttaining {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsCompactOperator T) :
    ContinuousLinearMap.IsNormAttaining T := by
  by_cases hT0 : T = 0
  · rw [hT0]; exact ContinuousLinearMap.isNormAttaining_zero
  · rw [← ContinuousLinearMap.isNormAttaining_adjoint_comp_self_iff]
    have hA_ne : T† ∘L T ≠ 0 := fun h0 ↦ hT0 (adjoint_comp_self_eq_zero_iff.mp h0)
    have hA_norm : (T† ∘L T).IsNormaloid :=
      ((isPositive_adjoint_comp_self T).isSelfAdjoint.isStarNormal.isQuasinormal.isHyponormal
        |>.isParanormal.isKParanormal le_rfl).isNormaloid
    obtain ⟨μ, v, hμ, hv1, hAv⟩ :=
      (hT.clm_comp (T†)).exists_unit_eigenvector_of_isNormaloid hA_norm hA_ne
    rw [ContinuousLinearMap.isNormAttaining_iff]
    exact ⟨v, hv1.le, by rw [hAv, norm_smul, hv1, mul_one, hμ]⟩

namespace ContinuousLinearMap

/-! ### Section 2: Minimum modulus, minimum-attaining operators, and essential minimum modulus -/

section MinimumModulus

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The **minimum modulus** of a bounded linear operator `T : E →L[𝕜] F`, defined as
`inf {‖T x‖ | ‖x‖ = 1}`. -/
noncomputable def minimumModulus (T : E →L[𝕜] F) : ℝ :=
  sInf ((fun x : E ↦ ‖T x‖) '' Metric.sphere (0 : E) 1)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.minimumModulus`. -/
theorem minimumModulus_def (T : E →L[𝕜] F) :
    minimumModulus T = sInf ((fun x : E ↦ ‖T x‖) '' Metric.sphere (0 : E) 1) := (rfl)

private lemma bddBelow_image_norm_sphere (T : E →L[𝕜] F) :
    BddBelow ((fun x : E ↦ ‖T x‖) '' Metric.sphere (0 : E) 1) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩

private lemma nonempty_sphere_zero_one (E' : Type*) [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [Nontrivial E'] : (Metric.sphere (0 : E') 1).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E')
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']⟩

/-- The minimum modulus of the zero operator is `0`. -/
@[simp] theorem minimumModulus_zero : minimumModulus (0 : E →L[𝕜] F) = 0 := by
  rw [minimumModulus_def]
  by_cases hE : Nontrivial E
  · obtain ⟨u, hu⟩ := nonempty_sphere_zero_one (𝕜 := 𝕜) E
    have himg : ((fun x : E ↦ ‖(0 : E →L[𝕜] F) x‖) '' Metric.sphere (0 : E) 1) = {0} := by
      ext r; simp only [zero_apply, norm_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨u, hu, hr.symm⟩⟩
    rw [himg, csInf_singleton]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hempty : Metric.sphere (0 : E) 1 = ∅ := by
      ext x; simp only [Metric.mem_sphere, dist_zero_right, mem_empty_iff_false, iff_false]
      rw [Subsingleton.elim x 0, norm_zero]; norm_num
    rw [hempty, image_empty, Real.sInf_empty]

/-- The minimum modulus is always nonnegative. -/
theorem minimumModulus_nonneg (T : E →L[𝕜] F) : 0 ≤ minimumModulus T :=
  Real.sInf_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)

/-- For every unit vector `x`, `minimumModulus T ≤ ‖T x‖`. -/
theorem minimumModulus_le_norm_apply_of_norm_eq_one (T : E →L[𝕜] F) {x : E}
    (hx : ‖x‖ = 1) : minimumModulus T ≤ ‖T x‖ :=
  csInf_le (bddBelow_image_norm_sphere T) ⟨x, by simpa [Metric.mem_sphere] using hx, rfl⟩

/-- Homogeneous lower bound: `minimumModulus T * ‖x‖ ≤ ‖T x‖` for all `x : E`. -/
theorem minimumModulus_mul_norm_le_norm_apply (T : E →L[𝕜] F) (x : E) :
    minimumModulus T * ‖x‖ ≤ ‖T x‖ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle := minimumModulus_le_norm_apply_of_norm_eq_one T hu
    rw [show ‖T u‖ = ‖x‖⁻¹ * ‖T x‖ by simp [u, norm_smul]] at hle
    exact (mul_le_mul_of_nonneg_right hle hpos.le).trans_eq (by field_simp [hpos.ne'])

/-- Characterization of lower bounds on `minimumModulus T` on a nontrivial domain. -/
theorem le_minimumModulus_iff [Nontrivial E] (T : E →L[𝕜] F) {c : ℝ} :
    c ≤ minimumModulus T ↔ ∀ x : E, c * ‖x‖ ≤ ‖T x‖ := by
  refine ⟨fun hc x ↦ (mul_le_mul_of_nonneg_right hc (norm_nonneg x)).trans
      (minimumModulus_mul_norm_le_norm_apply T x), fun h ↦ ?_⟩
  rw [minimumModulus_def]
  refine le_csInf ((nonempty_sphere_zero_one (𝕜 := 𝕜) E).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hx; simpa [hx] using h x

/-- On a nontrivial domain, `minimumModulus T ≤ ‖T‖`. -/
theorem minimumModulus_le_opNorm [Nontrivial E] (T : E →L[𝕜] F) :
    minimumModulus T ≤ ‖T‖ := by
  obtain ⟨u, hu⟩ := nonempty_sphere_zero_one (𝕜 := 𝕜) E
  rw [Metric.mem_sphere, dist_zero_right] at hu
  calc minimumModulus T ≤ ‖T u‖ := minimumModulus_le_norm_apply_of_norm_eq_one T hu
    _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    _ = ‖T‖ := by rw [hu, mul_one]

/-- Positive homogeneity of `minimumModulus`:
`minimumModulus (c • T) = ‖c‖ * minimumModulus T`. -/
theorem minimumModulus_smul (c : 𝕜) (T : E →L[𝕜] F) :
    minimumModulus (c • T) = ‖c‖ * minimumModulus T := by
  by_cases hE : Nontrivial E
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine le_antisymm ?_ ((le_minimumModulus_iff (c • T)).mpr fun x ↦ ?_)
      · rw [← div_le_iff₀' hcpos, le_minimumModulus_iff]; intro x
        rw [div_mul_eq_mul_div, div_le_iff₀' hcpos]
        simpa [smul_apply, norm_smul] using minimumModulus_mul_norm_le_norm_apply (c • T) x
      · rw [smul_apply, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (minimumModulus_mul_norm_le_norm_apply T x) hcpos.le
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    rw [Subsingleton.elim (c • T) 0, Subsingleton.elim T 0, minimumModulus_zero, mul_zero]

end MinimumModulus

section MinimumModulusBanach

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- On complete spaces with nontrivial domain, `0 < minimumModulus T` iff `T` is injective and has
closed range. -/
theorem minimumModulus_pos_iff [Nontrivial E] (T : E →L[𝕜] F) :
    0 < minimumModulus T ↔ Function.Injective T ∧ IsClosed (T.range : Set F) := by
  constructor
  · intro hpos
    have hanti : AntilipschitzWith ⟨(minimumModulus T)⁻¹, inv_nonneg.mpr hpos.le⟩ T :=
      T.antilipschitz_of_bound fun x ↦ by
        change ‖x‖ ≤ (minimumModulus T)⁻¹ * ‖T x‖
        rw [← mul_le_mul_iff_right₀ hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        exact minimumModulus_mul_norm_le_norm_apply T x
    exact ⟨hanti.injective, by
      simpa only [LinearMap.coe_range, coe_coe] using hanti.isClosed_range T.uniformContinuous⟩
  · rintro ⟨hinj, hcl⟩
    obtain ⟨K, hK⟩ := T.antilipschitz_of_injective_of_isClosed_range hinj (by
      simpa only [LinearMap.coe_range, coe_coe] using hcl)
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hle : ((K : ℝ) + 1)⁻¹ ≤ minimumModulus T :=
      (le_minimumModulus_iff T).mpr fun x ↦ by
        have hx := hK.le_mul_norm (map_zero T) x
        rw [inv_mul_le_iff₀ hKpos]
        exact hx.trans (by nlinarith [norm_nonneg (T x)])
    exact (inv_pos.mpr hKpos).trans_le hle

end MinimumModulusBanach

section MinimumModulusHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The minimum modulus of `T.modulus` equals `minimumModulus T`. -/
@[simp] theorem minimumModulus_modulus (T : E →L[𝕜] F) :
    minimumModulus T.modulus = minimumModulus T := by
  simp only [minimumModulus_def, norm_modulus_apply]

omit [CompleteSpace E] in
private lemma minimumModulus_eq_inv_norm_inv_of_isUnit [Nontrivial E] {A : E →L[𝕜] E}
    (hA : IsUnit A) : minimumModulus A = ‖(hA.unit⁻¹ : (E →L[𝕜] E)ˣ).val‖⁻¹ := by
  set B : E →L[𝕜] E := (hA.unit⁻¹ : (E →L[𝕜] E)ˣ).val
  have hBA : B ∘L A = 1 := by
    change B * A = 1; rw [← hA.unit_spec]; exact hA.unit.inv_val
  have hAB : A ∘L B = 1 := by
    change A * B = 1; rw [← hA.unit_spec]; exact hA.unit.val_inv
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have h1 : (1 : E →L[𝕜] E) = 0 := by rw [← hBA, h0, zero_comp]
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (by simpa using DFunLike.congr_fun h1 v)
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
  refine le_antisymm ?_ ((le_minimumModulus_iff A).mpr fun x ↦ ?_)
  · have hm_pos : 0 < minimumModulus A := by
      refine (inv_pos.mpr hB_pos).trans_le ((le_minimumModulus_iff A).mpr fun x ↦ ?_)
      rw [inv_mul_le_iff₀ hB_pos]
      calc ‖x‖ = ‖B (A x)‖ := by simpa using congrArg norm (DFunLike.congr_fun hBA x).symm
        _ ≤ ‖B‖ * ‖A x‖ := B.le_opNorm (A x)
    rw [le_inv_comm₀ hm_pos hB_pos]
    exact B.opNorm_le_bound (inv_nonneg.mpr hm_pos.le) fun y ↦ by
      have h1 := minimumModulus_mul_norm_le_norm_apply A (B y)
      rw [show A (B y) = y by simpa using DFunLike.congr_fun hAB y] at h1
      rwa [inv_mul_eq_div, le_div_iff₀' hm_pos]
  · rw [inv_mul_le_iff₀ hB_pos]
    calc ‖x‖ = ‖B (A x)‖ := by simpa using congrArg norm (DFunLike.congr_fun hBA x).symm
      _ ≤ ‖B‖ * ‖A x‖ := B.le_opNorm (A x)

private lemma minimumModulus_pos_iff_isUnit_of_isSelfAdjoint [Nontrivial E] {A : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) : 0 < minimumModulus A ↔ IsUnit A := by
  rw [minimumModulus_pos_iff]
  constructor
  · rintro ⟨hinj, hcl⟩
    have hdense : A.range.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_range, hA.adjoint_eq,
        LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]
    have htop : A.range = ⊤ := by rwa [hcl.submodule_topologicalClosure_eq] at hdense
    let e : E ≃L[𝕜] E :=
      ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj) htop
    refine ⟨⟨A, (e.symm : E →L[𝕜] E), ?_, ?_⟩, rfl⟩
    · ext x; exact e.apply_symm_apply x
    · ext x; exact e.symm_apply_apply x
  · intro hu
    let B : E →L[𝕜] E := (hu.unit⁻¹ : (E →L[𝕜] E)ˣ).val
    have hBA : B * A = 1 := by rw [← hu.unit_spec]; exact hu.unit.inv_val
    have hAB : A * B = 1 := by rw [← hu.unit_spec]; exact hu.unit.val_inv
    let e : E ≃L[𝕜] E :=
      { A.toLinearMap with
        invFun := B
        left_inv := fun x ↦ DFunLike.congr_fun hBA x
        right_inv := fun x ↦ DFunLike.congr_fun hAB x
        continuous_toFun := A.continuous
        continuous_invFun := B.continuous }
    refine ⟨e.injective, ?_⟩
    have htop : (A.range : Set E) = Set.univ := by
      ext y; simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, mem_univ, iff_true]
      exact ⟨B y, DFunLike.congr_fun hAB y⟩
    rw [htop]; exact isClosed_univ

/-- On a Hilbert space with nontrivial domain,
`minimumModulus (T† ∘L T) = minimumModulus T ^ 2`. -/
theorem minimumModulus_adjoint_comp_self [Nontrivial E] (T : E →L[𝕜] F) :
    minimumModulus (T† ∘L T) = minimumModulus T ^ 2 := by
  set P : E →L[𝕜] E := T.modulus
  have hPsa : IsSelfAdjoint P := T.isSelfAdjoint_modulus
  have hP2 : P ∘L P = T† ∘L T := T.modulus_comp_modulus
  rw [← minimumModulus_modulus T, ← hP2]
  by_cases hu : IsUnit P
  · have hu2 : IsUnit (P ∘L P) := hu.mul hu
    set B : E →L[𝕜] E := (hu.unit⁻¹ : (E →L[𝕜] E)ˣ).val
    have hPB : P * B = 1 := by rw [← hu.unit_spec]; exact hu.unit.val_inv
    have hBP : B * P = 1 := by rw [← hu.unit_spec]; exact hu.unit.inv_val
    have hinv_eq : (hu2.unit⁻¹ : (E →L[𝕜] E)ˣ).val = B ∘L B := by
      have hmul : (hu2.unit⁻¹ : (E →L[𝕜] E)ˣ).val * (P ∘L P) = (B ∘L B) * (P ∘L P) := by
        calc (hu2.unit⁻¹ : (E →L[𝕜] E)ˣ).val * (P ∘L P)
            = (hu2.unit⁻¹ : (E →L[𝕜] E)ˣ).val * (hu2.unit : E →L[𝕜] E) := by
                rw [hu2.unit_spec]
          _ = 1 := hu2.unit.inv_val
          _ = B * P := hBP.symm
          _ = B * 1 * P := by rw [mul_one]
          _ = B * (B * P) * P := by rw [hBP]
          _ = (B ∘L B) * (P ∘L P) := by
                simp only [_root_.ContinuousLinearMap.mul_def, comp_assoc]
      exact hu2.mul_left_inj.mp hmul
    have hBsa : IsSelfAdjoint B := by
      rw [IsSelfAdjoint, star_eq_adjoint]
      have h1 : B† * P = 1 := by
        have hinv := congrArg adjoint hPB
        rwa [_root_.ContinuousLinearMap.mul_def, adjoint_comp, hPsa.adjoint_eq, adjoint_one,
          ← _root_.ContinuousLinearMap.mul_def] at hinv
      exact hu.mul_left_inj.mp (h1.trans hBP.symm)
    rw [minimumModulus_eq_inv_norm_inv_of_isUnit hu2, minimumModulus_eq_inv_norm_inv_of_isUnit hu,
      hinv_eq, inv_pow]
    congr 1; conv_lhs => arg 1; arg 1; rw [← hBsa.adjoint_eq]
    rw [norm_adjoint_comp_self, sq]
  · have hu2 : ¬ IsUnit (P ∘L P) := fun h ↦ hu ((Commute.refl P).isUnit_mul_iff.mp h).1
    have hm1 : minimumModulus P = 0 := le_antisymm
      (not_lt.mp ((minimumModulus_pos_iff_isUnit_of_isSelfAdjoint hPsa).not.mpr hu))
      (minimumModulus_nonneg P)
    have hm2 : minimumModulus (P ∘L P) = 0 := le_antisymm
      (not_lt.mp ((minimumModulus_pos_iff_isUnit_of_isSelfAdjoint
        (hP2.symm ▸ (isPositive_adjoint_comp_self T).isSelfAdjoint)).not.mpr hu2))
      (minimumModulus_nonneg (P ∘L P))
    rw [hm1, hm2, zero_pow two_ne_zero]

end MinimumModulusHilbert

section MinimumModulusComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a positive operator `P` on a nontrivial complex Hilbert space, `minimumModulus P` coincides
with its Rayleigh infimum `P.rayleighInf`. -/
theorem IsPositive.minimumModulus_eq_rayleighInf [Nontrivial H] {P : H →L[ℂ] H}
    (hP : P.IsPositive) : minimumModulus P = P.rayleighInf := by
  have hPsa : IsSelfAdjoint P := hP.isSelfAdjoint
  have hleast := isLeast_realSpectrum_rayleighInf hPsa
  have hray_nonneg : 0 ≤ P.rayleighInf :=
    le_rayleighInf_of_forall_re_inner_le P fun x _ ↦ by
      simpa [RCLike.re_eq_complex_re] using hP.re_inner_nonneg_left x
  refine le_antisymm ?_ ((le_minimumModulus_iff P).mpr fun x ↦ ?_)
  · set Q : H →L[ℂ] H := P - (P.rayleighInf : ℂ) • (1 : H →L[ℂ] H)
    have hnu : ¬ IsUnit Q := by
      have hmem : (P.rayleighInf : ℂ) ∈ spectrum ℂ P := mem_realSpectrum_iff.mp hleast.1
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
      intro hu; apply hmem
      rw [show (P.rayleighInf : ℂ) • (1 : H →L[ℂ] H) - P = -Q by dsimp [Q]; abel]
      exact hu.neg
    have hsa' : IsSelfAdjoint Q :=
      hPsa.sub (by rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one])
    have hm0 : minimumModulus Q = 0 :=
      le_antisymm (not_lt.mp ((minimumModulus_pos_iff_isUnit_of_isSelfAdjoint hsa').not.mpr hnu))
        (minimumModulus_nonneg Q)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnot : ¬ ε ≤ minimumModulus Q := by linarith
    rw [le_minimumModulus_iff] at hnot; push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hdiff : ‖P u - (P.rayleighInf : ℂ) • u‖ < ε := by
      have h1 : ‖Q u‖ = ‖v‖⁻¹ * ‖Q v‖ := by simp [u, norm_smul]
      have h2 : ‖v‖⁻¹ * ‖Q v‖ < ε := by rw [inv_mul_lt_iff₀ hv_pos, mul_comm]; exact hv
      simpa [Q] using h1.trans_lt h2
    calc minimumModulus P ≤ ‖P u‖ := minimumModulus_le_norm_apply_of_norm_eq_one P hu1
      _ = ‖(P.rayleighInf : ℂ) • u + (P u - (P.rayleighInf : ℂ) • u)‖ := by abel_nf
      _ ≤ ‖(P.rayleighInf : ℂ) • u‖ + ‖P u - (P.rayleighInf : ℂ) • u‖ := norm_add_le _ _
      _ ≤ P.rayleighInf + ε := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hray_nonneg, hu1, mul_one]; linarith
  · by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 := P.rayleighInf_mul_norm_sq_le_re_inner x
      have h2 : (⟪P x, x⟫_ℂ).re ≤ ‖P x‖ * ‖x‖ := by
        simpa [RCLike.re_eq_complex_re] using re_inner_le_norm (𝕜 := ℂ) (P x) x
      nlinarith

/-- For a positive operator `P` on a nontrivial complex Hilbert space, `minimumModulus P` is the
least element of `realSpectrum P`. -/
theorem IsPositive.isLeast_realSpectrum_minimumModulus [Nontrivial H] {P : H →L[ℂ] H}
    (hP : P.IsPositive) : IsLeast (realSpectrum P) (minimumModulus P) := by
  rw [IsPositive.minimumModulus_eq_rayleighInf hP]
  exact isLeast_realSpectrum_rayleighInf hP.isSelfAdjoint

/-- For a positive operator `P` on a nontrivial complex Hilbert space, `(minimumModulus P : ℂ)`
belongs to `spectrum ℂ P`. -/
theorem IsPositive.minimumModulus_mem_spectrum [Nontrivial H] {P : H →L[ℂ] H}
    (hP : P.IsPositive) : (minimumModulus P : ℂ) ∈ spectrum ℂ P :=
  mem_realSpectrum_iff.mp (IsPositive.isLeast_realSpectrum_minimumModulus hP).1

end MinimumModulusComplex

section IsMinimumAttaining

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A bounded linear operator `T : E →L[𝕜] F` is **minimum-attaining** if there exists a unit
vector `x` with `‖T x‖ = minimumModulus T`. -/
def IsMinimumAttaining (T : E →L[𝕜] F) : Prop :=
  ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = minimumModulus T

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsMinimumAttaining`. -/
theorem isMinimumAttaining_def (T : E →L[𝕜] F) :
    IsMinimumAttaining T ↔ ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = minimumModulus T := Iff.rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsMinimumAttaining`. -/
@[grind =] theorem isMinimumAttaining_iff (T : E →L[𝕜] F) :
    IsMinimumAttaining T ↔ ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = minimumModulus T := Iff.rfl

/-- If `T` has a nontrivial kernel, then `minimumModulus T = 0` and `T` is minimum-attaining. -/
theorem isMinimumAttaining_of_ker_ne_bot {T : E →L[𝕜] F} (hker : T.ker ≠ ⊥) :
    minimumModulus T = 0 ∧ IsMinimumAttaining T := by
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hTu : T u = 0 := by simp [u, show T v = 0 from hv_ker]
  have hm0 : minimumModulus T = 0 :=
    le_antisymm ((minimumModulus_le_norm_apply_of_norm_eq_one T hu1).trans (by simp [hTu]))
      (minimumModulus_nonneg T)
  exact ⟨hm0, ⟨u, hu1, by rw [hTu, norm_zero, hm0]⟩⟩

end IsMinimumAttaining

section IsMinimumAttainingHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A bounded operator between Hilbert spaces is minimum-attaining iff its modulus is
minimum-attaining. -/
theorem isMinimumAttaining_modulus_iff (T : E →L[𝕜] F) :
    IsMinimumAttaining T.modulus ↔ IsMinimumAttaining T := by
  simp only [isMinimumAttaining_iff, norm_modulus_apply, minimumModulus_modulus]

/-- A positive operator `P` on a nontrivial complex Hilbert space is minimum-attaining iff
`minimumModulus P` is an eigenvalue of `P`. -/
theorem IsPositive.isMinimumAttaining_iff_ker_sub_minimumModulus_ne_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsMinimumAttaining P ↔
      (P - (minimumModulus P : ℂ) • (1 : H →L[ℂ] H)).ker ≠ ⊥ := by
  rw [isMinimumAttaining_iff]
  constructor
  · rintro ⟨x, hx1, hPx⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; norm_num at hx1
    have hre_ge : minimumModulus P ≤ (⟪P x, x⟫_ℂ).re := by
      rw [IsPositive.minimumModulus_eq_rayleighInf hP]; exact P.rayleighInf_le_re_inner hx1
    have hre_le : (⟪P x, x⟫_ℂ).re ≤ minimumModulus P := by
      calc (⟪P x, x⟫_ℂ).re ≤ ‖P x‖ * ‖x‖ := by
            simpa [RCLike.re_eq_complex_re] using re_inner_le_norm (𝕜 := ℂ) (P x) x
        _ = minimumModulus P := by rw [hPx, hx1, mul_one]
    have hre_eq : (⟪P x, x⟫_ℂ).re = minimumModulus P := le_antisymm hre_le hre_ge
    have hnsq : ‖(P - (minimumModulus P : ℂ) • (1 : H →L[ℂ] H)) x‖ ^ 2 = 0 := by
      change ‖P x - (minimumModulus P : ℂ) • x‖ ^ 2 = 0
      rw [norm_sub_sq (𝕜 := ℂ), hPx, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (minimumModulus_nonneg P), hx1, mul_one,
        inner_smul_right, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, hre_eq]
      ring
    have hker : (P - (minimumModulus P : ℂ) • (1 : H →L[ℂ] H)) x = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
    exact fun hbot ↦ hx_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hker))
  · intro hne
    obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv_eq : P v = (minimumModulus P : ℂ) • v := sub_eq_zero.mp hv_ker
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne'], ?_⟩
    rw [map_smul, hv_eq, smul_comm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (minimumModulus_nonneg P), norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hv_pos.ne', mul_one]

end IsMinimumAttainingHilbert

section EssentialMinimumModulus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **essential minimum modulus** `m_e(T) := inf σ_ess(|T|)` of a bounded operator
`T : H →L[ℂ] H` on a complex Hilbert space. -/
noncomputable def essentialMinimumModulus (T : H →L[ℂ] H) : ℝ :=
  T.modulus.essentialInf

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.essentialMinimumModulus`. -/
theorem essentialMinimumModulus_def (T : H →L[ℂ] H) :
    essentialMinimumModulus T = T.modulus.essentialInf := (rfl)

/-- For a positive operator `P`, `essentialMinimumModulus P = P.essentialInf`. -/
theorem IsPositive.essentialMinimumModulus_eq_essentialInf {P : H →L[ℂ] H} (hP : P.IsPositive) :
    essentialMinimumModulus P = P.essentialInf := by
  rw [essentialMinimumModulus_def, hP.modulus_eq]

/-- On an infinite-dimensional complex Hilbert space,
`minimumModulus T ≤ essentialMinimumModulus T`. -/
theorem minimumModulus_le_essentialMinimumModulus (hH : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) : minimumModulus T ≤ essentialMinimumModulus T := by
  have : Nontrivial H := by
    by_contra h; exact hH (have := not_nontrivial_iff_subsingleton.mp h; inferInstance)
  rw [← minimumModulus_modulus T, IsPositive.minimumModulus_eq_rayleighInf T.isPositive_modulus,
    essentialMinimumModulus_def]
  exact rayleighInf_le_essentialInf hH T.isSelfAdjoint_modulus

/-- On an infinite-dimensional complex Hilbert space, `0 ≤ essentialMinimumModulus T`. -/
theorem essentialMinimumModulus_nonneg (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    0 ≤ essentialMinimumModulus T :=
  (minimumModulus_nonneg T).trans (minimumModulus_le_essentialMinimumModulus hH T)

/-- On an infinite-dimensional complex Hilbert space, `essentialMinimumModulus T` belongs to
`realEssentialSpectrum T.modulus`. -/
theorem mem_realEssentialSpectrum_modulus_essentialMinimumModulus (hH : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) : essentialMinimumModulus T ∈ realEssentialSpectrum T.modulus :=
  (isLeast_realEssentialSpectrum_essentialInf hH T.isSelfAdjoint_modulus).1

/-- Every compact operator on an infinite-dimensional complex Hilbert space has
`essentialMinimumModulus = 0`. -/
theorem essentialMinimumModulus_eq_zero_of_isCompactOperator (hH : ¬ FiniteDimensional ℂ H)
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) : essentialMinimumModulus K = 0 := by
  have hKmod : IsCompactOperator K.modulus := by
    rw [isCompactOperator_iff_tendsto_singularValue] at hK ⊢
    simpa only [funext K.singularValue_modulus] using hK
  rw [essentialMinimumModulus_def,
    show K.modulus = 0 + K.modulus from (zero_add _).symm,
    essentialInf_add_of_isCompactOperator 0 hKmod, essentialInf_def]
  have h0 : realEssentialSpectrum (0 : H →L[ℂ] H) = {0} := by
    ext x; rw [mem_realEssentialSpectrum_iff, essentialSpectrum_zero_of_not_finiteDimensional hH]
    simp
  rw [h0, csInf_singleton]

end EssentialMinimumModulus

/-! ### Section 3: Absolutely norm- and minimum-attaining operators (`𝒜𝒩`, `𝒜ℳ`) -/

section AbsolutelyAttainingDefs

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A bounded operator `T : E →L[𝕜] F` is **absolutely norm-attaining** if its restriction
`T ∘L M.subtypeL` to every nonzero closed subspace `M` of `E` is norm-attaining. -/
def IsAbsolutelyNormAttaining (T : E →L[𝕜] F) : Prop :=
  ∀ (M : Submodule 𝕜 E), IsClosed (M : Set E) → M ≠ ⊥ →
    IsNormAttaining (T ∘L M.subtypeL)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsAbsolutelyNormAttaining`. -/
theorem isAbsolutelyNormAttaining_def (T : E →L[𝕜] F) :
    IsAbsolutelyNormAttaining T ↔
      ∀ (M : Submodule 𝕜 E), IsClosed (M : Set E) → M ≠ ⊥ →
        IsNormAttaining (T ∘L M.subtypeL) := Iff.rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsAbsolutelyNormAttaining`. -/
@[grind =] theorem isAbsolutelyNormAttaining_iff (T : E →L[𝕜] F) :
    IsAbsolutelyNormAttaining T ↔
      ∀ (M : Submodule 𝕜 E), IsClosed (M : Set E) → M ≠ ⊥ →
        IsNormAttaining (T ∘L M.subtypeL) := Iff.rfl

/-- A bounded operator `T : E →L[𝕜] F` is **absolutely minimum-attaining** if its restriction
`T ∘L M.subtypeL` to every nonzero closed subspace `M` of `E` is minimum-attaining. -/
def IsAbsolutelyMinimumAttaining (T : E →L[𝕜] F) : Prop :=
  ∀ (M : Submodule 𝕜 E), IsClosed (M : Set E) → M ≠ ⊥ →
    IsMinimumAttaining (T ∘L M.subtypeL)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsAbsolutelyMinimumAttaining`. -/
theorem isAbsolutelyMinimumAttaining_def (T : E →L[𝕜] F) :
    IsAbsolutelyMinimumAttaining T ↔
      ∀ (M : Submodule 𝕜 E), IsClosed (M : Set E) → M ≠ ⊥ →
        IsMinimumAttaining (T ∘L M.subtypeL) := Iff.rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsAbsolutelyMinimumAttaining`. -/
@[grind =] theorem isAbsolutelyMinimumAttaining_iff (T : E →L[𝕜] F) :
    IsAbsolutelyMinimumAttaining T ↔
      ∀ (M : Submodule 𝕜 E), IsClosed (M : Set E) → M ≠ ⊥ →
        IsMinimumAttaining (T ∘L M.subtypeL) := Iff.rfl

/-- On a nontrivial Hilbert space, every absolutely norm-attaining operator is norm-attaining. -/
theorem IsAbsolutelyNormAttaining.isNormAttaining [Nontrivial E] {T : E →L[𝕜] F}
    (hT : IsAbsolutelyNormAttaining T) : IsNormAttaining T := by
  have htop := hT ⊤ isClosed_univ top_ne_bot
  have hnorm : ‖T ∘L (⊤ : Submodule 𝕜 E).subtypeL‖ = ‖T‖ :=
    le_antisymm (opNorm_le_bound _ (norm_nonneg T) fun x ↦ T.le_opNorm (x : E))
      (opNorm_le_bound _ (norm_nonneg _) fun x ↦
        (T ∘L (⊤ : Submodule 𝕜 E).subtypeL).le_opNorm ⟨x, Submodule.mem_top⟩)
  rw [isNormAttaining_iff] at htop ⊢
  obtain ⟨x, hx, hTx⟩ := htop; exact ⟨(x : E), hx, hTx.trans hnorm⟩

/-- On a nontrivial Hilbert space, every absolutely minimum-attaining operator is
minimum-attaining. -/
theorem IsAbsolutelyMinimumAttaining.isMinimumAttaining [Nontrivial E] {T : E →L[𝕜] F}
    (hT : IsAbsolutelyMinimumAttaining T) : IsMinimumAttaining T := by
  have htop := hT ⊤ isClosed_univ top_ne_bot
  have : Nontrivial (⊤ : Submodule 𝕜 E) := Submodule.nontrivial_iff_ne_bot.mpr top_ne_bot
  have hm : minimumModulus (T ∘L (⊤ : Submodule 𝕜 E).subtypeL) = minimumModulus T := by
    simp only [minimumModulus_def]
    congr 1; ext r; simp only [mem_image, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨(x : E), hx, hr⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨⟨x, Submodule.mem_top⟩, hx, hr⟩⟩
  rw [isMinimumAttaining_iff] at htop ⊢
  obtain ⟨x, hx, hTx⟩ := htop; exact ⟨(x : E), hx, hTx.trans hm⟩

private lemma isClosed_map_subtype {N : Submodule 𝕜 E} (hN : IsClosed (N : Set E))
    (W : Submodule 𝕜 N) (hW : IsClosed (W : Set N)) :
    IsClosed ((W.map N.subtype : Submodule 𝕜 E) : Set E) := by
  have heq : ((W.map N.subtype : Submodule 𝕜 E) : Set E) = ((↑) : N → E) '' (W : Set N) := by
    ext x; simp [SetLike.mem_coe]
  rw [heq]; exact hN.isClosedEmbedding_subtypeVal.isClosedMap _ hW

/-- Restriction of an absolutely norm-attaining operator to a closed subspace is absolutely
norm-attaining. -/
theorem IsAbsolutelyNormAttaining.comp_subtypeL {T : E →L[𝕜] F}
    (hT : IsAbsolutelyNormAttaining T) {N : Submodule 𝕜 E} (hN : IsClosed (N : Set E)) :
    IsAbsolutelyNormAttaining (T ∘L N.subtypeL) := fun W hW hWne ↦ by
  let M : Submodule 𝕜 E := W.map N.subtype
  have hMcl : IsClosed (M : Set E) := isClosed_map_subtype hN W hW
  have hMne : M ≠ ⊥ := by
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    exact fun hbot ↦ hw0 (Subtype.ext ((Submodule.mem_bot 𝕜).mp (hbot ▸ ⟨w, hwW, rfl⟩)))
  have hTM := hT M hMcl hMne
  have hnorm : ‖(T ∘L N.subtypeL) ∘L W.subtypeL‖ = ‖T ∘L M.subtypeL‖ := by
    refine le_antisymm
      (opNorm_le_bound _ (norm_nonneg _) fun w ↦
        (T ∘L M.subtypeL).le_opNorm ⟨(w.val : E), ⟨w.val, w.property, rfl⟩⟩)
      (opNorm_le_bound _ (norm_nonneg _) fun m ↦ ?_)
    obtain ⟨w, hwW, hwm⟩ := m.property
    have hwm' : (w : E) = (m : E) := hwm
    have h1 := ((T ∘L N.subtypeL) ∘L W.subtypeL).le_opNorm ⟨w, hwW⟩
    have hnm : ‖(⟨w, hwW⟩ : W)‖ = ‖m‖ := by
      change ‖(w : E)‖ = ‖(m : E)‖; rw [hwm']
    have htm : ((T ∘L N.subtypeL) ∘L W.subtypeL) ⟨w, hwW⟩ = T (m : E) := by
      change T (w : E) = T (m : E); rw [hwm']
    rwa [hnm, htm] at h1
  rw [isNormAttaining_iff] at hTM ⊢
  obtain ⟨m, hm_le, hTm⟩ := hTM; obtain ⟨w, hwW, hwm⟩ := m.property
  have hwm' : (w : E) = (m : E) := hwm
  refine ⟨⟨w, hwW⟩, ?_, ?_⟩
  · change ‖(w : E)‖ ≤ 1
    rw [hwm']
    exact hm_le
  · change ‖T (w : E)‖ = ‖(T ∘L N.subtypeL) ∘L W.subtypeL‖
    rw [hwm', hnorm]
    exact hTm

/-- Restriction of an absolutely norm-attaining endomorphism to a closed invariant subspace is
absolutely norm-attaining. -/
theorem IsAbsolutelyNormAttaining.restrict {T : E →L[𝕜] E}
    (hT : IsAbsolutelyNormAttaining T) {N : Submodule 𝕜 E} (hN : IsClosed (N : Set E))
    (hinv : ∀ x ∈ N, T x ∈ N) : IsAbsolutelyNormAttaining (T.restrict hinv) := by
  have hsub := hT.comp_subtypeL hN
  intro W hW hWne
  have h1 := hsub W hW hWne
  have hpt : ∀ w : W, ‖((T.restrict hinv) ∘L W.subtypeL) w‖ =
      ‖((T ∘L N.subtypeL) ∘L W.subtypeL) w‖ := fun _ ↦ rfl
  have hnorm : ‖(T.restrict hinv) ∘L W.subtypeL‖ = ‖(T ∘L N.subtypeL) ∘L W.subtypeL‖ :=
    opNorm_ext _ _ hpt
  rw [isNormAttaining_iff] at h1 ⊢
  obtain ⟨w, hw, hTw⟩ := h1; exact ⟨w, hw, by rw [hpt, hnorm]; exact hTw⟩

/-- Restriction of an absolutely minimum-attaining operator to a closed subspace is absolutely
minimum-attaining. -/
theorem IsAbsolutelyMinimumAttaining.comp_subtypeL {T : E →L[𝕜] F}
    (hT : IsAbsolutelyMinimumAttaining T) {N : Submodule 𝕜 E} (hN : IsClosed (N : Set E)) :
    IsAbsolutelyMinimumAttaining (T ∘L N.subtypeL) := fun W hW hWne ↦ by
  let M : Submodule 𝕜 E := W.map N.subtype
  have hMcl : IsClosed (M : Set E) := isClosed_map_subtype hN W hW
  have hMne : M ≠ ⊥ := by
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    exact fun hbot ↦ hw0 (Subtype.ext ((Submodule.mem_bot 𝕜).mp (hbot ▸ ⟨w, hwW, rfl⟩)))
  have hntW : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
  have hntM : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  have hTM := hT M hMcl hMne
  have hm : minimumModulus ((T ∘L N.subtypeL) ∘L W.subtypeL) =
      minimumModulus (T ∘L M.subtypeL) := by
    refine le_antisymm ?_ ?_
    · rw [le_minimumModulus_iff]; intro m; obtain ⟨w, hwW, hwm⟩ := m.property
      have hwm' : (w : E) = (m : E) := hwm
      have h1 := minimumModulus_mul_norm_le_norm_apply ((T ∘L N.subtypeL) ∘L W.subtypeL)
        ⟨w, hwW⟩
      have hnm : ‖(⟨w, hwW⟩ : W)‖ = ‖m‖ := by
        change ‖(w : E)‖ = ‖(m : E)‖; rw [hwm']
      have htm : ((T ∘L N.subtypeL) ∘L W.subtypeL) ⟨w, hwW⟩ = T (m : E) := by
        change T (w : E) = T (m : E); rw [hwm']
      rwa [hnm, htm] at h1
    · rw [le_minimumModulus_iff]; intro w
      exact minimumModulus_mul_norm_le_norm_apply (T ∘L M.subtypeL)
        ⟨(w.val : E), ⟨w.val, w.property, rfl⟩⟩
  rw [isMinimumAttaining_iff] at hTM ⊢
  obtain ⟨m, hm1, hTm⟩ := hTM; obtain ⟨w, hwW, hwm⟩ := m.property
  have hwm' : (w : E) = (m : E) := hwm
  refine ⟨⟨w, hwW⟩, ?_, ?_⟩
  · change ‖(w : E)‖ = 1
    rw [hwm']
    exact hm1
  · change ‖T (w : E)‖ = minimumModulus ((T ∘L N.subtypeL) ∘L W.subtypeL)
    rw [hwm', hm]
    exact hTm

/-- Restriction of an absolutely minimum-attaining endomorphism to a closed invariant subspace is
absolutely minimum-attaining. -/
theorem IsAbsolutelyMinimumAttaining.restrict {T : E →L[𝕜] E}
    (hT : IsAbsolutelyMinimumAttaining T) {N : Submodule 𝕜 E} (hN : IsClosed (N : Set E))
    (hinv : ∀ x ∈ N, T x ∈ N) : IsAbsolutelyMinimumAttaining (T.restrict hinv) := by
  have hsub := hT.comp_subtypeL hN
  intro W hW hWne
  have h1 := hsub W hW hWne
  have hpt : ∀ w : W, ‖((T.restrict hinv) ∘L W.subtypeL) w‖ =
      ‖((T ∘L N.subtypeL) ∘L W.subtypeL) w‖ := fun _ ↦ rfl
  have hm : minimumModulus ((T.restrict hinv) ∘L W.subtypeL) =
      minimumModulus ((T ∘L N.subtypeL) ∘L W.subtypeL) := by simp only [minimumModulus_def, hpt]
  rw [isMinimumAttaining_iff] at h1 ⊢
  obtain ⟨w, hw, hTw⟩ := h1; exact ⟨w, hw, by rw [hpt, hm]; exact hTw⟩

/-- Every bounded operator on a finite-dimensional Hilbert space is absolutely norm-attaining. -/
theorem isAbsolutelyNormAttaining_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (T : E →L[𝕜] F) : IsAbsolutelyNormAttaining T := fun M _ hMne ↦ by
  have hnt : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  have : ProperSpace M := FiniteDimensional.proper 𝕜 M
  obtain ⟨u, huS, humax⟩ := (isCompact_sphere (0 : M) 1).exists_isMaxOn
    (nonempty_sphere_zero_one (𝕜 := 𝕜) M)
    (continuous_norm.comp (T ∘L M.subtypeL).continuous).continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at huS
  rw [isNormAttaining_iff_exists_norm_eq_one]
  refine ⟨u, huS, le_antisymm
    (((T ∘L M.subtypeL).le_opNorm u).trans_eq (by rw [huS, mul_one]))
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : M := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hyS : y ∈ Metric.sphere (0 : M) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, show y = ((‖x‖⁻¹ : ℝ) : 𝕜) • x from rfl, norm_smul,
        RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx_pos.ne']
    have hle : ‖(T ∘L M.subtypeL) y‖ ≤ ‖(T ∘L M.subtypeL) u‖ := isMaxOn_iff.mp humax y hyS
    rw [show ‖(T ∘L M.subtypeL) y‖ = ‖x‖⁻¹ * ‖(T ∘L M.subtypeL) x‖ by
      simp [y, norm_smul]] at hle
    rwa [inv_mul_le_iff₀ hx_pos, mul_comm] at hle

/-- Every bounded operator on a finite-dimensional Hilbert space is absolutely minimum-attaining. -/
theorem isAbsolutelyMinimumAttaining_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (T : E →L[𝕜] F) : IsAbsolutelyMinimumAttaining T := fun M _ hMne ↦ by
  have hnt : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  have : ProperSpace M := FiniteDimensional.proper 𝕜 M
  obtain ⟨u, huS, humin⟩ := (isCompact_sphere (0 : M) 1).exists_isMinOn
    (nonempty_sphere_zero_one (𝕜 := 𝕜) M)
    (continuous_norm.comp (T ∘L M.subtypeL).continuous).continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at huS
  refine ⟨u, huS, le_antisymm ?_
    (minimumModulus_le_norm_apply_of_norm_eq_one (T ∘L M.subtypeL) huS)⟩
  rw [le_minimumModulus_iff]; intro x
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : M := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hyS : y ∈ Metric.sphere (0 : M) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, show y = ((‖x‖⁻¹ : ℝ) : 𝕜) • x from rfl, norm_smul,
        RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx_pos.ne']
    have hle : ‖(T ∘L M.subtypeL) u‖ ≤ ‖(T ∘L M.subtypeL) y‖ := isMinOn_iff.mp humin y hyS
    rw [show ‖(T ∘L M.subtypeL) y‖ = ‖x‖⁻¹ * ‖(T ∘L M.subtypeL) x‖ by
      simp [y, norm_smul]] at hle
    exact (mul_le_mul_of_nonneg_right hle hx_pos.le).trans_eq (by field_simp [hx_pos.ne'])

end AbsolutelyAttainingDefs

end ContinuousLinearMap

section IsometryAbsolutelyAttaining

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every continuous linear isometry is absolutely norm-attaining. -/
theorem Isometry.isAbsolutelyNormAttaining {T : E →L[𝕜] F} (hT : Isometry T) :
    ContinuousLinearMap.IsAbsolutelyNormAttaining T :=
  fun _ _ _ ↦ Isometry.isNormAttaining (hT.comp isometry_subtypeVal)

/-- Every continuous linear isometry is absolutely minimum-attaining. -/
theorem Isometry.isAbsolutelyMinimumAttaining {T : E →L[𝕜] F} (hT : Isometry T) :
    ContinuousLinearMap.IsAbsolutelyMinimumAttaining T := fun M _ hMne ↦ by
  have hnt : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  have hmap : ∀ x : M, ‖(T ∘L M.subtypeL) x‖ = ‖x‖ := fun x ↦ by
    simpa [Submodule.norm_coe] using hT.norm_map_of_map_zero (map_zero T) (x : E)
  have hm : ContinuousLinearMap.minimumModulus (T ∘L M.subtypeL) = 1 := by
    refine le_antisymm ?_
      ((ContinuousLinearMap.le_minimumModulus_iff _).mpr fun x ↦ by rw [one_mul, hmap])
    obtain ⟨u, hu⟩ := ContinuousLinearMap.nonempty_sphere_zero_one (𝕜 := 𝕜) M
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact (ContinuousLinearMap.minimumModulus_le_norm_apply_of_norm_eq_one (T ∘L M.subtypeL)
      hu).trans_eq (by rw [hmap, hu])
  obtain ⟨u, hu⟩ := ContinuousLinearMap.nonempty_sphere_zero_one (𝕜 := 𝕜) M
  rw [Metric.mem_sphere, dist_zero_right] at hu; exact ⟨u, hu, by rw [hmap, hu, hm]⟩

end IsometryAbsolutelyAttaining

namespace ContinuousLinearMap

section AbsolutelyAttainingHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A bounded operator between Hilbert spaces is absolutely norm-attaining iff its modulus is
absolutely norm-attaining. -/
theorem isAbsolutelyNormAttaining_modulus_iff (T : E →L[𝕜] F) :
    IsAbsolutelyNormAttaining T.modulus ↔ IsAbsolutelyNormAttaining T := by
  refine forall₃_congr fun M _ _ ↦ ?_
  have hpt : ∀ x : M, ‖(T.modulus ∘L M.subtypeL) x‖ = ‖(T ∘L M.subtypeL) x‖ :=
    fun x ↦ T.norm_modulus_apply (x : E)
  have hnorm : ‖T.modulus ∘L M.subtypeL‖ = ‖T ∘L M.subtypeL‖ := opNorm_ext _ _ hpt
  simp only [isNormAttaining_iff, hpt, hnorm]

/-- A bounded operator between Hilbert spaces is absolutely minimum-attaining iff its modulus is
absolutely minimum-attaining. -/
theorem isAbsolutelyMinimumAttaining_modulus_iff (T : E →L[𝕜] F) :
    IsAbsolutelyMinimumAttaining T.modulus ↔ IsAbsolutelyMinimumAttaining T := by
  refine forall₃_congr fun M _ _ ↦ ?_
  have hpt : ∀ x : M, ‖(T.modulus ∘L M.subtypeL) x‖ = ‖(T ∘L M.subtypeL) x‖ :=
    fun x ↦ T.norm_modulus_apply (x : E)
  have hm : minimumModulus (T.modulus ∘L M.subtypeL) = minimumModulus (T ∘L M.subtypeL) := by
    simp only [minimumModulus_def, hpt]
  simp only [isMinimumAttaining_iff, hpt, hm]

end AbsolutelyAttainingHilbert

end ContinuousLinearMap

/-- Every compact bounded operator between complex Hilbert spaces is absolutely norm-attaining. -/
theorem IsCompactOperator.isAbsolutelyNormAttaining {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsCompactOperator T) :
    ContinuousLinearMap.IsAbsolutelyNormAttaining T :=
  fun M hM _ ↦ have : CompleteSpace M := hM.completeSpace_coe
    IsCompactOperator.isNormAttaining (hT.comp_clm M.subtypeL)

end PaperLib
