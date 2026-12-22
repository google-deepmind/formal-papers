module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Reverse-Order Law, Loewner Antitonicity, and Polar Identities for Moore–Penrose Pseudoinverses

This module develops the algebraic and order-theoretic properties of the bounded Moore–Penrose
pseudoinverse `ContinuousLinearMap.moorePenrose` on complete Hilbert spaces over `𝕜`
(`[RCLike 𝕜]`), under standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.moorePenrose_eq_rightFactorThru_starProjection`,
  `ContinuousLinearMap.eq_moorePenrose_iff_proj_eqs`,
  `ContinuousLinearMap.eq_moorePenrose_iff_proj_eqs_ker_orthogonal`: identification of
  `T.moorePenrose hT` with the Douglas reduced factor `T.range.starProjection.rightFactorThru T`
  and characterization by the four explicit orthogonal-projection equations.
* `ContinuousLinearMap.moorePenrose_comp_eq_iff`,
  `ContinuousLinearMap.moorePenrose_comp_of_commute_isSelfAdjoint`: the
  Greville–Bouldin–Izumino reverse-order law `(S ∘L T)⁺ = T⁺ ∘L S⁺` characterized by the dual
  range inclusions `ran(S† S T) ≤ ran(T)` and `ran(T T† S†) ≤ ran(S†)`, together with its
  specialization to commuting self-adjoint closed-range operators.
* `ContinuousLinearMap.isSelfAdjoint_moorePenrose`,
  `ContinuousLinearMap.isPositive_moorePenrose`,
  `ContinuousLinearMap.moorePenrose_nonneg`,
  `ContinuousLinearMap.moorePenrose_antitone_of_disjoint`,
  `ContinuousLinearMap.le_of_moorePenrose_le_of_disjoint`,
  `ContinuousLinearMap.disjoint_range_ker_of_le_of_moorePenrose_le`: self-adjointness and
  positivity preservation, and all three two-imply-third implications of the Fongi–Gonzalez
  Loewner-order antitonicity equivalence relating `S ≤ T`, `T⁺ ≤ S⁺`, and range-kernel
  disjointness for closed-range positive operators.
* `ContinuousLinearMap.isClosed_range_sqrt_of_isClosed_range`,
  `ContinuousLinearMap.moorePenrose_sqrt_eq_sqrt_moorePenrose`,
  `ContinuousLinearMap.le_iff_spectralRadius_sqrt_moorePenrose_le_one`,
  `ContinuousLinearMap.le_iff_toReal_spectralRadius_sqrt_moorePenrose_le_one`: commutation of
  `CFC.sqrt` with `moorePenrose` and the Baksalary–Liski–Trenkler spectral-radius characterization
  of the Loewner order `S ≤ T` on complex Hilbert spaces.
* `ContinuousLinearMap.range_modulus_eq_orthogonal_ker_of_isClosed_range`,
  `ContinuousLinearMap.isClosed_range_modulus_of_isClosed_range`,
  `ContinuousLinearMap.moorePenrose_eq_modulus_moorePenrose_comp_adjoint_polarFactor`,
  `ContinuousLinearMap.le_modulus_of_isSelfAdjoint`: closedness of `T.modulus.range`, the polar
  factorization `T⁺ = |T|⁺ ∘L U_T†`, and the operator inequality `T ≤ |T|` for self-adjoint `T`.
* `ContinuousLinearMap.exists_moorePenrose_comp_ne_complex_fin_two`,
  `ContinuousLinearMap.exists_le_not_moorePenrose_le_complex_fin_two`: sharpness witnesses on
  `EuclideanSpace ℂ (Fin 2)` refuting the unrestricted reverse-order law and unrestricted
  Loewner antitonicity without range-kernel disjointness.

## References

* Guillermina Fongi, María Celeste Gonzalez, *Proper splittings of Hilbert space operators*,
  arXiv:2403.10247 (2024) (source licensed under CC BY 4.0).
-/

public section
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

section Helpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma starProjection_congr {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h
  rfl

private lemma starProjection_adjoint [CompleteSpace E] (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] :
    U.starProjection.adjoint = U.starProjection :=
  ((eq_adjoint_iff U.starProjection U.starProjection).mpr fun x y ↦
    U.starProjection_isSymmetric x y).symm

private lemma comp_assoc_of_eq {F₁ F₂ F₃ F₄ : Type*}
    [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    [SeminormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
    [SeminormedAddCommGroup F₄] [NormedSpace 𝕜 F₄]
    {A : F₃ →L[𝕜] F₄} {B : F₂ →L[𝕜] F₃} {C : F₂ →L[𝕜] F₄}
    (h : A ∘L B = C) (Z : F₁ →L[𝕜] F₂) :
    A ∘L B ∘L Z = C ∘L Z := by
  rw [← comp_assoc, h]

private lemma comp_assoc_of_eq₂ {F₁ F₂ F₃ F₄ : Type*}
    [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    [SeminormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
    [SeminormedAddCommGroup F₄] [NormedSpace 𝕜 F₄]
    {A : F₃ →L[𝕜] F₄} {B : F₂ →L[𝕜] F₃} {C : F₃ →L[𝕜] F₄} {D : F₂ →L[𝕜] F₃}
    (h : A ∘L B = C ∘L D) (Z : F₁ →L[𝕜] F₂) :
    A ∘L B ∘L Z = C ∘L D ∘L Z := by
  rw [← comp_assoc, h, comp_assoc]

end Helpers

section DouglasAndProjections

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The bounded Moore–Penrose pseudoinverse of a closed-range operator `T : H₁ →L[𝕜] H₂`
coincides with the Douglas minimal-norm right factor `T.range.starProjection.rightFactorThru T`
solving `T ∘L D = T.range.starProjection` with range in `T.kerᗮ`. -/
theorem moorePenrose_eq_rightFactorThru_starProjection (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (T.range : Set H₂)) [T.range.HasOrthogonalProjection] :
    T.moorePenrose hT = T.range.starProjection.rightFactorThru T := by
  have hle : (T.range.starProjection).range ≤ T.range := by
    rintro _ ⟨y, rfl⟩
    exact T.range.starProjection_apply_mem y
  exact (eq_rightFactorThru_iff hle).mpr
    ⟨T.comp_moorePenrose_eq_starProjection_range hT, (T.range_moorePenrose hT).le⟩

/-- Characterization of `T.moorePenrose hT` by the two reflexive equations `T X T = T` and
`X T X = X` together with the explicit orthogonal-projection identities `T X = P_{ran T}` and
`X T = P_{(ker T)ᗮ}`. -/
theorem eq_moorePenrose_iff_proj_eqs_ker_orthogonal (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (T.range : Set H₂)) [T.range.HasOrthogonalProjection] (X : H₂ →L[𝕜] H₁) :
    X = T.moorePenrose hT ↔
      T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧
        T ∘L X = T.range.starProjection ∧ X ∘L T = T.kerᗮ.starProjection := by
  constructor
  · rintro rfl
    have hmp := T.isMoorePenroseInverse_moorePenrose hT
    exact ⟨coe_injective hmp.comp_comp_self, coe_injective hmp.comp_comp_self',
      T.comp_moorePenrose_eq_starProjection_range hT,
      T.moorePenrose_comp_eq_starProjection_ker_orthogonal hT⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine (T.eq_moorePenrose_iff_isMoorePenroseInverse hT X).mp ?_
    refine
      { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap h1
        comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap h2
        isSymmetric_comp := ?_
        isSymmetric_comp' := ?_ }
    · rw [show (T : H₁ →ₗ[𝕜] H₂) ∘ₗ (X : H₂ →ₗ[𝕜] H₁) =
          (T.range.starProjection : H₂ →ₗ[𝕜] H₂) from congrArg ContinuousLinearMap.toLinearMap h3]
      exact T.range.starProjection_isSymmetric
    · rw [show (X : H₂ →ₗ[𝕜] H₁) ∘ₗ (T : H₁ →ₗ[𝕜] H₂) =
          (T.kerᗮ.starProjection : H₁ →ₗ[𝕜] H₁) from congrArg ContinuousLinearMap.toLinearMap h4]
      exact T.kerᗮ.starProjection_isSymmetric

/-- Characterization of `T.moorePenrose hT` by the two reflexive equations `T X T = T` and
`X T X = X` together with the explicit range-projection identities `T X = P_{ran T}` and
`X T = P_{ran T†}`. -/
theorem eq_moorePenrose_iff_proj_eqs (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (T.range : Set H₂)) [T.range.HasOrthogonalProjection]
    [T.adjoint.range.HasOrthogonalProjection] (X : H₂ →L[𝕜] H₁) :
    X = T.moorePenrose hT ↔
      T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧
        T ∘L X = T.range.starProjection ∧ X ∘L T = T.adjoint.range.starProjection := by
  rw [T.eq_moorePenrose_iff_proj_eqs_ker_orthogonal hT X,
    starProjection_congr (T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT)]

end DouglasAndProjections

section ReverseOrderLaw

variable {𝕜 H H₁ H₂ H₃ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₃]

/-- Every contractive idempotent bounded linear operator on a complete Hilbert space has range
orthogonal to its kernel and is therefore self-adjoint. -/
private lemma adjoint_eq_self_of_comp_self_eq_of_norm_le_one {E : H₂ →L[𝕜] H₂}
    (hE : E ∘L E = E) (hnorm : ‖E‖ ≤ 1) : E.adjoint = E := by
  have horth : ∀ u ∈ E.range, ∀ v ∈ E.ker, ⟪u, v⟫_𝕜 = 0 := by
    rintro _ ⟨w, rfl⟩ v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · change ⟪E w, v⟫_𝕜 = 0
      have hEEw : E (E w) = E w := DFunLike.congr_fun hE w
      have hEv : E v = 0 := hv
      let c : 𝕜 := -⟪v, E w⟫_𝕜 / ((‖v‖ ^ 2 : ℝ) : 𝕜)
      have hvnz : ((‖v‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
      have hEadd : E (E w + c • v) = E w := by
        rw [map_add, map_smul, hEEw, hEv, smul_zero, add_zero]
      have hle : ‖E w‖ ≤ ‖E w + c • v‖ := by
        calc ‖E w‖ = ‖E (E w + c • v)‖ := by rw [hEadd]
          _ ≤ ‖E‖ * ‖E w + c • v‖ := E.le_opNorm (E w + c • v)
          _ ≤ 1 * ‖E w + c • v‖ :=
            mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
          _ = ‖E w + c • v‖ := one_mul _
      have hperp : ⟪E w + c • v, -(c • v)⟫_𝕜 = 0 := by
        have h1 : ⟪v, E w + c • v⟫_𝕜 = 0 := by
          rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
          have hpow : (‖v‖ : 𝕜) ^ 2 = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by push_cast; rfl
          rw [hpow]
          dsimp [c]
          rw [div_mul_cancel₀ _ hvnz]
          ring
        have h2 : ⟪E w + c • v, v⟫_𝕜 = 0 := by
          rw [← inner_conj_symm, h1, map_zero]
        rw [inner_neg_right, inner_smul_right, h2, mul_zero, neg_zero]
      have hpyth : ‖E w‖ ^ 2 = ‖E w + c • v‖ ^ 2 + ‖-(c • v)‖ ^ 2 := by
        have hsum : (E w + c • v) + -(c • v) = E w := add_neg_cancel_right (E w) (c • v)
        have hp :=
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (E w + c • v) (-(c • v)) hperp
        rw [hsum] at hp
        linarith
      have hle_sq : ‖E w‖ ^ 2 ≤ ‖E w + c • v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hcv0 : ‖c • v‖ = 0 := by
        rw [norm_neg] at hpyth
        have hsq0 : ‖c • v‖ ^ 2 ≤ 0 := by linarith
        exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      have hc0 : c = 0 := by
        rcases smul_eq_zero.mp (norm_eq_zero.mp hcv0) with hc0 | hv0'
        · exact hc0
        · exact False.elim (hv0 hv0')
      have hvu : ⟪v, E w⟫_𝕜 = 0 := by
        dsimp [c] at hc0
        rcases div_eq_zero_iff.mp hc0 with hneg | hfalse
        · exact neg_eq_zero.mp hneg
        · exact False.elim (hvnz hfalse)
      rw [← inner_conj_symm, hvu, map_zero]
  refine ((eq_adjoint_iff E E).mpr fun x y ↦ ?_).symm
  have hx : x - E x ∈ E.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, ← comp_apply, hE, sub_self]
  have hy : y - E y ∈ E.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, ← comp_apply, hE, sub_self]
  have h1 : ⟪E x, y - E y⟫_𝕜 = 0 := horth (E x) ⟨x, rfl⟩ (y - E y) hy
  have h2 : ⟪x - E x, E y⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, horth (E y) ⟨y, rfl⟩ (x - E x) hx, map_zero]
  have hleft : ⟪E x, y⟫_𝕜 = ⟪E x, E y⟫_𝕜 := by
    have := congrArg (⟪E x, E y⟫_𝕜 + ·) h1
    rw [← inner_add_right, add_sub_cancel, add_zero] at this
    exact this
  have hright : ⟪x, E y⟫_𝕜 = ⟪E x, E y⟫_𝕜 := by
    have := congrArg (⟪E x, E y⟫_𝕜 + ·) h2
    rw [← inner_add_left, add_sub_cancel, add_zero] at this
    exact this
  exact hleft.trans hright.symm

/-- Forward implication of the reverse-order law for a single side: `(S ∘L T)⁺ = T⁺ ∘L S⁺`
implies `(S† ∘L S ∘L T).range ≤ T.range`. -/
private lemma range_adjoint_comp_self_comp_le_of_moorePenrose_comp_eq
    {T : H₁ →L[𝕜] H₂} {S : H₂ →L[𝕜] H₃}
    (hT : IsClosed (T.range : Set H₂)) (hS : IsClosed (S.range : Set H₃))
    (hST : IsClosed ((S ∘L T).range : Set H₃))
    (hEq : (S ∘L T).moorePenrose hST = T.moorePenrose hT ∘L S.moorePenrose hS) :
    (S.adjoint ∘L S ∘L T).range ≤ T.range := by
  have : CompleteSpace T.range := hT.completeSpace_coe
  have : CompleteSpace (S ∘L T).range := hST.completeSpace_coe
  let PT : H₂ →L[𝕜] H₂ := T.range.starProjection
  let QS : H₂ →L[𝕜] H₂ := S.kerᗮ.starProjection
  have hT_MP := T.isMoorePenroseInverse_moorePenrose hT
  have hS_MP := S.isMoorePenroseInverse_moorePenrose hS
  have hST_MP := (S ∘L T).isMoorePenroseInverse_moorePenrose hST
  have hPT : T ∘L T.moorePenrose hT = PT := T.comp_moorePenrose_eq_starProjection_range hT
  have hQS : S.moorePenrose hS ∘L S = QS := S.moorePenrose_comp_eq_starProjection_ker_orthogonal hS
  have hPT_adj : PT.adjoint = PT := starProjection_adjoint T.range
  have hQS_adj : QS.adjoint = QS := starProjection_adjoint S.kerᗮ
  have hPen1 : S ∘L PT ∘L QS ∘L T = S ∘L T := by
    have h : (S ∘L T) ∘L (S ∘L T).moorePenrose hST ∘L (S ∘L T) = S ∘L T :=
      coe_injective hST_MP.comp_comp_self
    rw [hEq] at h
    simpa only [comp_assoc, comp_assoc_of_eq hPT, comp_assoc_of_eq hQS] using h
  have hPen2 : T.moorePenrose hT ∘L QS ∘L PT ∘L S.moorePenrose hS =
      T.moorePenrose hT ∘L S.moorePenrose hS := by
    have h : (S ∘L T).moorePenrose hST ∘L (S ∘L T) ∘L (S ∘L T).moorePenrose hST =
        (S ∘L T).moorePenrose hST :=
      coe_injective hST_MP.comp_comp_self'
    rw [hEq] at h
    simpa only [comp_assoc, comp_assoc_of_eq hPT, comp_assoc_of_eq hQS] using h
  have hPen3_adj :
      (S ∘L PT ∘L S.moorePenrose hS).adjoint = S ∘L PT ∘L S.moorePenrose hS := by
    have hcomp : (S ∘L T) ∘L (S ∘L T).moorePenrose hST = S ∘L PT ∘L S.moorePenrose hS := by
      rw [hEq]
      simp only [comp_assoc, comp_assoc_of_eq hPT]
    rw [← hcomp, (S ∘L T).comp_moorePenrose_eq_starProjection_range hST]
    exact starProjection_adjoint (S ∘L T).range
  have hIdem : (PT ∘L QS) ∘L (PT ∘L QS) = PT ∘L QS := by
    have h := congrArg (fun L ↦ T ∘L L ∘L S) hPen2
    simpa only [comp_assoc, comp_assoc_of_eq hPT, hQS] using h
  have hNorm : ‖PT ∘L QS‖ ≤ 1 := by
    calc ‖PT ∘L QS‖ ≤ ‖PT‖ * ‖QS‖ := opNorm_comp_le PT QS
      _ ≤ 1 * 1 := mul_le_mul T.range.starProjection_norm_le S.kerᗮ.starProjection_norm_le
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hComm : QS ∘L PT = PT ∘L QS := by
    have hadj := adjoint_eq_self_of_comp_self_eq_of_norm_le_one hIdem hNorm
    rwa [adjoint_comp, hQS_adj, hPT_adj] at hadj
  have hSPQ : S ∘L PT ∘L QS ∘L PT = S ∘L PT := by
    have h := congrArg (· ∘L T.moorePenrose hT) hPen1
    simpa only [comp_assoc, hPT] using h
  have hQS_Sadj : QS ∘L S.adjoint = S.adjoint := by
    have hSSS : S ∘L S.moorePenrose hS ∘L S = S := coe_injective hS_MP.comp_comp_self
    have hadj := congrArg ContinuousLinearMap.adjoint hSSS
    rwa [adjoint_comp S (S.moorePenrose hS ∘L S), hQS, hQS_adj] at hadj
  have hSPT_eq : S ∘L PT = (S.moorePenrose hS).adjoint ∘L PT ∘L S.adjoint ∘L S ∘L PT := by
    have h1 : (S ∘L PT ∘L S.moorePenrose hS) ∘L (S ∘L PT) = S ∘L PT := by
      simpa only [comp_assoc, comp_assoc_of_eq hQS] using hSPQ
    rw [← hPen3_adj] at h1
    simpa only [adjoint_comp, hPT_adj, comp_assoc] using h1.symm
  have hSadj_Spadj : S.adjoint ∘L (S.moorePenrose hS).adjoint = QS := by
    rw [← adjoint_comp, hQS, hQS_adj]
  have hGramPT : S.adjoint ∘L S ∘L PT = PT ∘L S.adjoint ∘L S ∘L PT := by
    have h := congrArg (S.adjoint ∘L ·) hSPT_eq
    simpa only [comp_assoc, comp_assoc_of_eq hSadj_Spadj, comp_assoc_of_eq₂ hComm,
      comp_assoc_of_eq hQS_Sadj] using h
  have hTTT : T ∘L T.moorePenrose hT ∘L T = T := coe_injective hT_MP.comp_comp_self
  have hPTT : PT ∘L T = T := by
    simpa only [← comp_assoc, hPT] using hTTT
  have hFactor : S.adjoint ∘L S ∘L T = PT ∘L (S.adjoint ∘L S ∘L T) := by
    have h := congrArg (· ∘L T) hGramPT
    simpa only [comp_assoc, hPTT] using h
  rintro _ ⟨x, rfl⟩
  change (S.adjoint ∘L S ∘L T) x ∈ T.range
  rw [hFactor, comp_apply]
  exact T.range.starProjection_apply_mem _

/-- **Greville–Bouldin–Izumino Reverse-Order Law**: for closed-range bounded operators
`T : H₁ →L[𝕜] H₂` and `S : H₂ →L[𝕜] H₃` whose composition `S ∘L T` also has closed range,
`(S ∘L T)⁺ = T⁺ ∘L S⁺` holds if and only if `(S† ∘L S ∘L T).range ≤ T.range` and
`(T ∘L T† ∘L S†).range ≤ S†.range`. -/
theorem moorePenrose_comp_eq_iff {T : H₁ →L[𝕜] H₂} {S : H₂ →L[𝕜] H₃}
    (hT : IsClosed (T.range : Set H₂)) (hS : IsClosed (S.range : Set H₃))
    (hST : IsClosed ((S ∘L T).range : Set H₃)) :
    (S ∘L T).moorePenrose hST = T.moorePenrose hT ∘L S.moorePenrose hS ↔
      (S.adjoint ∘L S ∘L T).range ≤ T.range ∧
        (T ∘L T.adjoint ∘L S.adjoint).range ≤ S.adjoint.range := by
  constructor
  · intro hEq
    refine ⟨range_adjoint_comp_self_comp_le_of_moorePenrose_comp_eq hT hS hST hEq, ?_⟩
    have hSadj : IsClosed (S.adjoint.range : Set H₂) :=
      S.isClosed_range_adjoint_of_isClosed_range hS
    have hTadj : IsClosed (T.adjoint.range : Set H₁) :=
      T.isClosed_range_adjoint_of_isClosed_range hT
    have hSTadj : IsClosed ((T.adjoint ∘L S.adjoint).range : Set H₁) := by
      rw [← adjoint_comp S T]
      exact (S ∘L T).isClosed_range_adjoint_of_isClosed_range hST
    have hEqAdj :
        (T.adjoint ∘L S.adjoint).moorePenrose hSTadj =
          S.adjoint.moorePenrose hSadj ∘L T.adjoint.moorePenrose hTadj := by
      have h1 : (T.adjoint ∘L S.adjoint).moorePenrose hSTadj =
          ((S ∘L T).adjoint).moorePenrose
            ((S ∘L T).isClosed_range_adjoint_of_isClosed_range hST) := by
        have hadj_eq : T.adjoint ∘L S.adjoint = (S ∘L T).adjoint := (adjoint_comp S T).symm
        congr!
      rw [h1, (S ∘L T).moorePenrose_adjoint hST, hEq, adjoint_comp,
        ← S.moorePenrose_adjoint hS, ← T.moorePenrose_adjoint hT]
    have hDual :=
      range_adjoint_comp_self_comp_le_of_moorePenrose_comp_eq hSadj hTadj hSTadj hEqAdj
    rwa [adjoint_adjoint] at hDual
  · rintro ⟨h1, h2⟩
    have : CompleteSpace T.range := hT.completeSpace_coe
    have : CompleteSpace S.range := hS.completeSpace_coe
    let PT : H₂ →L[𝕜] H₂ := T.range.starProjection
    let QS : H₂ →L[𝕜] H₂ := S.kerᗮ.starProjection
    let PS : H₃ →L[𝕜] H₃ := S.range.starProjection
    let QT : H₁ →L[𝕜] H₁ := T.kerᗮ.starProjection
    have hT_MP := T.isMoorePenroseInverse_moorePenrose hT
    have hS_MP := S.isMoorePenroseInverse_moorePenrose hS
    have hPT : T ∘L T.moorePenrose hT = PT := T.comp_moorePenrose_eq_starProjection_range hT
    have hPS : S ∘L S.moorePenrose hS = PS := S.comp_moorePenrose_eq_starProjection_range hS
    have hQS : S.moorePenrose hS ∘L S = QS :=
      S.moorePenrose_comp_eq_starProjection_ker_orthogonal hS
    have hQT : T.moorePenrose hT ∘L T = QT :=
      T.moorePenrose_comp_eq_starProjection_ker_orthogonal hT
    have hPT_adj : PT.adjoint = PT := starProjection_adjoint T.range
    have hPS_adj : PS.adjoint = PS := starProjection_adjoint S.range
    have hQS_adj : QS.adjoint = QS := starProjection_adjoint S.kerᗮ
    have hQT_adj : QT.adjoint = QT := starProjection_adjoint T.kerᗮ
    have hTTT : T ∘L T.moorePenrose hT ∘L T = T := coe_injective hT_MP.comp_comp_self
    have hTpTTp : T.moorePenrose hT ∘L T ∘L T.moorePenrose hT = T.moorePenrose hT :=
      coe_injective hT_MP.comp_comp_self'
    have hSSS : S ∘L S.moorePenrose hS ∘L S = S := coe_injective hS_MP.comp_comp_self
    have hSpSSp : S.moorePenrose hS ∘L S ∘L S.moorePenrose hS = S.moorePenrose hS :=
      coe_injective hS_MP.comp_comp_self'
    have hPTT : PT ∘L T = T := by simpa only [← comp_assoc, hPT] using hTTT
    have hTpPT : T.moorePenrose hT ∘L PT = T.moorePenrose hT := by
      simpa only [comp_assoc, hPT] using hTpTTp
    have hSQS : S ∘L QS = S := by simpa only [comp_assoc, hQS] using hSSS
    have hQSSp : QS ∘L S.moorePenrose hS = S.moorePenrose hS := by
      simpa only [← comp_assoc, hQS] using hSpSSp
    have hPSS : PS ∘L S = S := by simpa only [← comp_assoc, hPS] using hSSS
    have hTQTT : T ∘L QT = T := by simpa only [comp_assoc, hQT] using hTTT
    have hComm1 : PT ∘L S.adjoint ∘L S = S.adjoint ∘L S ∘L PT := by
      have hfixT : PT ∘L (S.adjoint ∘L S ∘L T) = S.adjoint ∘L S ∘L T := by
        ext x
        exact T.range.starProjection_eq_self_iff.mpr (h1 ⟨x, rfl⟩)
      have hfixPT : PT ∘L S.adjoint ∘L S ∘L PT = S.adjoint ∘L S ∘L PT := by
        have h := congrArg (· ∘L T.moorePenrose hT) hfixT
        simpa only [comp_assoc, hPT] using h
      calc PT ∘L S.adjoint ∘L S
          = (S.adjoint ∘L S ∘L PT).adjoint := by
              simp only [adjoint_comp, adjoint_adjoint, hPT_adj, comp_assoc]
        _ = (PT ∘L S.adjoint ∘L S ∘L PT).adjoint := by rw [hfixPT]
        _ = PT ∘L S.adjoint ∘L S ∘L PT := by
              simp only [adjoint_comp, adjoint_adjoint, hPT_adj, comp_assoc]
        _ = S.adjoint ∘L S ∘L PT := hfixPT
    have hComm2 : QS ∘L T ∘L T.adjoint = T ∘L T.adjoint ∘L QS := by
      have hSrange : S.adjoint.range = S.kerᗮ :=
        S.range_adjoint_eq_orthogonal_ker_of_isClosed_range hS
      have hfixS : QS ∘L (T ∘L T.adjoint ∘L S.adjoint) = T ∘L T.adjoint ∘L S.adjoint := by
        ext y
        exact S.kerᗮ.starProjection_eq_self_iff.mpr (hSrange ▸ h2 ⟨y, rfl⟩)
      have hSadjSp : S.adjoint ∘L (S.moorePenrose hS).adjoint = QS := by
        rw [← adjoint_comp, hQS, hQS_adj]
      have hfixQS : QS ∘L T ∘L T.adjoint ∘L QS = T ∘L T.adjoint ∘L QS := by
        have h := congrArg (· ∘L (S.moorePenrose hS).adjoint) hfixS
        simpa only [comp_assoc, hSadjSp] using h
      calc QS ∘L T ∘L T.adjoint
          = (T ∘L T.adjoint ∘L QS).adjoint := by
              simp only [adjoint_comp, adjoint_adjoint, hQS_adj, comp_assoc]
        _ = (QS ∘L T ∘L T.adjoint ∘L QS).adjoint := by rw [hfixQS]
        _ = QS ∘L T ∘L T.adjoint ∘L QS := by
              simp only [adjoint_comp, adjoint_adjoint, hQS_adj, comp_assoc]
        _ = T ∘L T.adjoint ∘L QS := hfixQS
    have hCommPQ : QS ∘L PT = PT ∘L QS := by
      have hkerPres : ∀ v ∈ S.ker, PT v ∈ S.ker := by
        intro v hv
        have hv0 : S v = 0 := hv
        have hSSPTv : (S.adjoint ∘L S) (PT v) = 0 := by
          have := DFunLike.congr_fun hComm1.symm v
          simp only [comp_apply, hv0, map_zero] at this
          exact this
        have h0 : ⟪S (PT v), S (PT v)⟫_𝕜 = 0 := by
          rw [← adjoint_inner_left, ← comp_apply, hSSPTv, inner_zero_left]
        exact inner_self_eq_zero.mp h0
      have horthPres : ∀ u ∈ S.kerᗮ, PT u ∈ S.kerᗮ := by
        intro u hu v hv
        rw [← adjoint_inner_left, hPT_adj]
        exact hu (PT v) (hkerPres v hv)
      ext x
      have hx_sub : x - QS x ∈ S.ker := by
        change S (x - QS x) = 0
        rw [map_sub, ← comp_apply, hSQS, sub_self]
      have h1x : QS (PT (QS x)) = PT (QS x) :=
        S.kerᗮ.starProjection_eq_self_iff.mpr
          (horthPres (QS x) (S.kerᗮ.starProjection_apply_mem x))
      have h2x : QS (PT (x - QS x)) = 0 := by
        have hmem : S (PT (x - QS x)) = 0 := hkerPres (x - QS x) hx_sub
        calc QS (PT (x - QS x))
            = S.moorePenrose hS (S (PT (x - QS x))) :=
                DFunLike.congr_fun hQS.symm (PT (x - QS x))
          _ = 0 := by rw [hmem, map_zero]
      calc (QS ∘L PT) x
          = QS (PT (QS x + (x - QS x))) := by rw [comp_apply, add_sub_cancel]
        _ = QS (PT (QS x)) + QS (PT (x - QS x)) := by rw [map_add, map_add]
        _ = PT (QS x) := by rw [h1x, h2x, add_zero]
        _ = (PT ∘L QS) x := rfl
    let X : H₃ →L[𝕜] H₁ := T.moorePenrose hT ∘L S.moorePenrose hS
    have hPen1 : (S ∘L T) ∘L X ∘L (S ∘L T) = S ∘L T := by
      simp only [X, comp_assoc, comp_assoc_of_eq hPT, comp_assoc_of_eq hQS,
        comp_assoc_of_eq₂ hCommPQ.symm, hPTT, comp_assoc_of_eq hSQS]
    have hPen2 : X ∘L (S ∘L T) ∘L X = X := by
      simp only [X, comp_assoc, comp_assoc_of_eq hPT, comp_assoc_of_eq hQS,
        comp_assoc_of_eq₂ hCommPQ, comp_assoc_of_eq hTpPT, hQSSp]
    have hPen3 : ((S ∘L T) ∘L X).adjoint = (S ∘L T) ∘L X := by
      have hSTX : (S ∘L T) ∘L X = S ∘L PT ∘L S.moorePenrose hS := by
        simp only [X, comp_assoc, comp_assoc_of_eq hPT]
      have hSadj_eq : S.adjoint = S.adjoint ∘L S ∘L S.moorePenrose hS := by
        have h := congrArg ContinuousLinearMap.adjoint hPSS
        rw [adjoint_comp, hPS_adj, ← hPS] at h
        exact h.symm
      have hComm1_c (Z : H₃ →L[𝕜] H₂) :
          PT ∘L S.adjoint ∘L S ∘L Z = S.adjoint ∘L S ∘L PT ∘L Z := by
        simpa only [comp_assoc] using congrArg (· ∘L Z) hComm1
      have hSpadj_Sadj : (S.moorePenrose hS).adjoint ∘L S.adjoint = PS := by
        rw [← adjoint_comp, hPS, hPS_adj]
      rw [hSTX]
      calc (S ∘L PT ∘L S.moorePenrose hS).adjoint
          = (S.moorePenrose hS).adjoint ∘L PT ∘L S.adjoint := by
              simp only [adjoint_comp, hPT_adj, comp_assoc]
        _ = (S.moorePenrose hS).adjoint ∘L PT ∘L S.adjoint ∘L S ∘L S.moorePenrose hS := by
              conv_lhs => rw [hSadj_eq]
        _ = S ∘L PT ∘L S.moorePenrose hS := by
              simp only [hComm1_c, comp_assoc_of_eq hSpadj_Sadj, comp_assoc_of_eq hPSS]
    have hPen4 : (X ∘L (S ∘L T)).adjoint = X ∘L (S ∘L T) := by
      have hXST : X ∘L (S ∘L T) = T.moorePenrose hT ∘L QS ∘L T := by
        simp only [X, comp_assoc, comp_assoc_of_eq hQS]
      have hTadj_eq : T.adjoint = T.moorePenrose hT ∘L T ∘L T.adjoint := by
        have h := congrArg ContinuousLinearMap.adjoint hTQTT
        rw [adjoint_comp, hQT_adj, ← hQT, comp_assoc] at h
        exact h.symm
      have hComm2_c (Z : H₁ →L[𝕜] H₂) :
          T ∘L T.adjoint ∘L QS ∘L Z = QS ∘L T ∘L T.adjoint ∘L Z := by
        simpa only [comp_assoc] using congrArg (· ∘L Z) hComm2.symm
      have hTadj_Tpadj : T.adjoint ∘L (T.moorePenrose hT).adjoint = QT := by
        rw [← adjoint_comp, hQT, hQT_adj]
      rw [hXST]
      calc (T.moorePenrose hT ∘L QS ∘L T).adjoint
          = T.adjoint ∘L QS ∘L (T.moorePenrose hT).adjoint := by
              simp only [adjoint_comp, hQS_adj, comp_assoc]
        _ = T.moorePenrose hT ∘L T ∘L T.adjoint ∘L QS ∘L (T.moorePenrose hT).adjoint := by
              conv_lhs => rw [hTadj_eq]
              simp only [comp_assoc]
        _ = T.moorePenrose hT ∘L QS ∘L T := by
              simp only [hComm2_c, hTadj_Tpadj, hTQTT]
    refine (((S ∘L T).eq_moorePenrose_iff_isMoorePenroseInverse hST X).mp ?_).symm
    exact
      { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap hPen1
        comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap hPen2
        isSymmetric_comp := fun u v ↦ by
          change ⟪((S ∘L T) ∘L X) u, v⟫_𝕜 = ⟪u, ((S ∘L T) ∘L X) v⟫_𝕜
          rw [← adjoint_inner_left, hPen3]
        isSymmetric_comp' := fun u v ↦ by
          change ⟪(X ∘L (S ∘L T)) u, v⟫_𝕜 = ⟪u, (X ∘L (S ∘L T)) v⟫_𝕜
          rw [← adjoint_inner_left, hPen4] }

/-- Reverse-order law for commuting self-adjoint closed-range operators `S, T : H →L[𝕜] H` whose
composition `S ∘L T` also has closed range. -/
theorem moorePenrose_comp_of_commute_isSelfAdjoint {S T : H →L[𝕜] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hScl : IsClosed (S.range : Set H)) (hTcl : IsClosed (T.range : Set H))
    (hcomm : Commute S T) (hSTcl : IsClosed ((S ∘L T).range : Set H)) :
    (S ∘L T).moorePenrose hSTcl = T.moorePenrose hTcl ∘L S.moorePenrose hScl := by
  have hSadj : S.adjoint = S := hS.adjoint_eq
  have hTadj : T.adjoint = T := hT.adjoint_eq
  have hST : S ∘L T = T ∘L S := hcomm.eq
  refine (moorePenrose_comp_eq_iff hTcl hScl hSTcl).mpr ⟨?_, ?_⟩
  · have h1 : S.adjoint ∘L S ∘L T = T ∘L (S ∘L S) := by
      rw [hSadj, hST, ← comp_assoc, hST, comp_assoc]
    rw [h1]
    rintro _ ⟨x, rfl⟩
    exact ⟨(S ∘L S) x, rfl⟩
  · have h2 : T ∘L T.adjoint ∘L S.adjoint = S.adjoint ∘L (T ∘L T) := by
      rw [hTadj, hSadj, ← hST, ← comp_assoc, ← hST, comp_assoc]
    rw [h2]
    rintro _ ⟨x, rfl⟩
    exact ⟨(T ∘L T) x, rfl⟩

end ReverseOrderLaw

section LoewnerAntitonicity

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Moore–Penrose pseudoinverse of a self-adjoint closed-range operator is self-adjoint. -/
theorem isSelfAdjoint_moorePenrose {S : H →L[𝕜] H} (hS : IsClosed (S.range : Set H))
    (hsa : IsSelfAdjoint S) : IsSelfAdjoint (S.moorePenrose hS) := by
  rw [isSelfAdjoint_iff, star_eq_adjoint, ← S.moorePenrose_adjoint hS]
  have hSadj : S.adjoint = S := hsa.adjoint_eq
  congr!

/-- The Moore–Penrose pseudoinverse of a positive closed-range operator is positive. -/
theorem isPositive_moorePenrose {S : H →L[𝕜] H} (hS : IsClosed (S.range : Set H))
    (hpos : S.IsPositive) : (S.moorePenrose hS).IsPositive := by
  have hsa : (S.moorePenrose hS).adjoint = S.moorePenrose hS :=
    (isSelfAdjoint_moorePenrose hS hpos.isSelfAdjoint).adjoint_eq
  have h2 : S.moorePenrose hS = (S.moorePenrose hS).adjoint ∘L S ∘L S.moorePenrose hS := by
    rw [hsa]
    exact (coe_injective (S.isMoorePenroseInverse_moorePenrose hS).comp_comp_self').symm
  rw [h2]
  exact hpos.adjoint_conj (S.moorePenrose hS)

/-- Nonnegativity in the Loewner order is preserved by `ContinuousLinearMap.moorePenrose`. -/
theorem moorePenrose_nonneg {S : H →L[𝕜] H} (hS : IsClosed (S.range : Set H))
    (hpos : 0 ≤ S) : 0 ≤ S.moorePenrose hS :=
  nonneg_iff_isPositive.mpr (isPositive_moorePenrose hS (nonneg_iff_isPositive.mp hpos))

private lemma range_eq_orthogonal_ker_of_isSelfAdjoint {A : H →L[𝕜] H}
    (hA : IsClosed (A.range : Set H)) (hsa : IsSelfAdjoint A) :
    A.range = A.kerᗮ := by
  have hadj := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  rwa [hsa.adjoint_eq] at hadj

private lemma orthogonal_range_eq_ker_of_isSelfAdjoint {A : H →L[𝕜] H} (hsa : IsSelfAdjoint A) :
    A.rangeᗮ = A.ker := by
  ext y
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker, coe_coe]
  constructor
  · intro hy
    have h0 : ⟪A y, A y⟫_𝕜 = 0 := by
      have := hy (A (A y)) ⟨A y, rfl⟩
      rwa [← adjoint_inner_right, hsa.adjoint_eq] at this
    exact inner_self_eq_zero.mp h0
  · rintro hy _ ⟨x, rfl⟩
    change ⟪A x, y⟫_𝕜 = 0
    rw [← adjoint_inner_right, hsa.adjoint_eq, hy, inner_zero_right]

section SqrtHelpers

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private lemma norm_sqrt_sq_eq_re_inner {A : H →L[𝕜] H} (hA : 0 ≤ A) (x : H) :
    ‖CFC.sqrt A x‖ ^ 2 = RCLike.re ⟪A x, x⟫_𝕜 := by
  have hsqrt0 : 0 ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hsa : (CFC.sqrt A).adjoint = CFC.sqrt A :=
    (nonneg_iff_isPositive.mp hsqrt0).isSelfAdjoint.adjoint_eq
  have hsq : CFC.sqrt A ∘L CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
  calc ‖CFC.sqrt A x‖ ^ 2
      = RCLike.re ⟪CFC.sqrt A x, CFC.sqrt A x⟫_𝕜 := (inner_self_eq_norm_sq (CFC.sqrt A x)).symm
    _ = RCLike.re ⟪(CFC.sqrt A).adjoint (CFC.sqrt A x), x⟫_𝕜 := by rw [adjoint_inner_left]
    _ = RCLike.re ⟪(CFC.sqrt A ∘L CFC.sqrt A) x, x⟫_𝕜 := by rw [hsa, comp_apply]
    _ = RCLike.re ⟪A x, x⟫_𝕜 := by rw [hsq]

private lemma norm_sqrt_le_of_le {S T : H →L[𝕜] H} (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (x : H) : ‖CFC.sqrt S x‖ ≤ ‖CFC.sqrt T x‖ := by
  have hsq : ‖CFC.sqrt S x‖ ^ 2 ≤ ‖CFC.sqrt T x‖ ^ 2 := by
    rw [norm_sqrt_sq_eq_re_inner hS x, norm_sqrt_sq_eq_re_inner hT x]
    exact re_inner_le_of_le hST x
  nlinarith [norm_nonneg (CFC.sqrt S x), norm_nonneg (CFC.sqrt T x)]

private lemma range_sqrt_eq_range_of_isClosed_range {A : H →L[𝕜] H} (hA0 : 0 ≤ A)
    (hAcl : IsClosed (A.range : Set H)) :
    (CFC.sqrt A).range = A.range := by
  have hsq : CFC.sqrt A ∘L CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA0
  have hsaA : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA0).isSelfAdjoint
  have hsaR : IsSelfAdjoint (CFC.sqrt A) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
  refine le_antisymm ?_ ?_
  · calc (CFC.sqrt A).range
        ≤ (CFC.sqrt A).rangeᗮᗮ := Submodule.le_orthogonal_orthogonal _
      _ = (CFC.sqrt A).kerᗮ := by rw [orthogonal_range_eq_ker_of_isSelfAdjoint hsaR]
      _ ≤ A.kerᗮ := Submodule.orthogonal_le fun x hx ↦ by
          have hxA : A x = 0 := hx
          have hx0 : ‖CFC.sqrt A x‖ ^ 2 = 0 := by
            rw [norm_sqrt_sq_eq_re_inner hA0 x, hxA, inner_zero_left, map_zero]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
      _ = A.range := (range_eq_orthogonal_ker_of_isSelfAdjoint hAcl hsaA).symm
  · rintro _ ⟨x, rfl⟩
    exact ⟨CFC.sqrt A x, DFunLike.congr_fun hsq x⟩

/-- If a positive operator `T : H →L[𝕜] H` has closed range, then its positive square root
`CFC.sqrt T` also has closed range (equal to `T.range`). -/
theorem isClosed_range_sqrt_of_isClosed_range {T : H →L[𝕜] H} (hT0 : 0 ≤ T)
    (hTcl : IsClosed (T.range : Set H)) :
    IsClosed ((CFC.sqrt T).range : Set H) := by
  rwa [range_sqrt_eq_range_of_isClosed_range hT0 hTcl]

/-- For a closed-range positive operator `T : H →L[𝕜] H`, the Moore–Penrose pseudoinverse
commutes with the positive square root: `(CFC.sqrt T)⁺ = CFC.sqrt (T⁺)`. -/
theorem moorePenrose_sqrt_eq_sqrt_moorePenrose {T : H →L[𝕜] H} (hT0 : 0 ≤ T)
    (hTcl : IsClosed (T.range : Set H)) :
    (CFC.sqrt T).moorePenrose (isClosed_range_sqrt_of_isClosed_range hT0 hTcl) =
      CFC.sqrt (T.moorePenrose hTcl) := by
  let hRcl := isClosed_range_sqrt_of_isClosed_range hT0 hTcl
  have hR0 : 0 ≤ CFC.sqrt T := CFC.sqrt_nonneg T
  have hsaR : IsSelfAdjoint (CFC.sqrt T) := (nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hsq : CFC.sqrt T ∘L CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT0
  have hsqcl : IsClosed ((CFC.sqrt T ∘L CFC.sqrt T).range : Set H) := by rwa [hsq]
  have hcomp :=
    moorePenrose_comp_of_commute_isSelfAdjoint hsaR hsaR hRcl hRcl (Commute.refl _) hsqcl
  have hT_eq : (CFC.sqrt T ∘L CFC.sqrt T).moorePenrose hsqcl = T.moorePenrose hTcl := by
    congr!
  rw [hT_eq] at hcomp
  have hX0 : 0 ≤ (CFC.sqrt T).moorePenrose hRcl := moorePenrose_nonneg hRcl hR0
  have hMP0 : 0 ≤ T.moorePenrose hTcl := moorePenrose_nonneg hTcl hT0
  exact ((CFC.sqrt_eq_iff (T.moorePenrose hTcl) ((CFC.sqrt T).moorePenrose hRcl)
    hMP0 hX0).mpr hcomp.symm).symm

private lemma range_le_of_nonneg_le_of_isClosed_range {S T : H →L[𝕜] H}
    (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) (hTcl : IsClosed (T.range : Set H)) (hST : S ≤ T) :
    S.range ≤ T.range := by
  have hsaS : (CFC.sqrt S).adjoint = CFC.sqrt S :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)).isSelfAdjoint.adjoint_eq
  have hsaT : (CFC.sqrt T).adjoint = CFC.sqrt T :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint.adjoint_eq
  have hRle : (CFC.sqrt S).range ≤ (CFC.sqrt T).range := by
    refine (range_le_iff_exists_adjoint_norm_le (CFC.sqrt S) (CFC.sqrt T)).mpr ⟨1, zero_le_one, ?_⟩
    intro z
    rw [hsaS, hsaT, one_mul]
    exact norm_sqrt_le_of_le hS0 hT0 hST z
  have hSsq : CFC.sqrt S ∘L CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS0
  have hS_le_RS : S.range ≤ (CFC.sqrt S).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨CFC.sqrt S x, DFunLike.congr_fun hSsq x⟩
  exact hS_le_RS.trans (hRle.trans (range_sqrt_eq_range_of_isClosed_range hT0 hTcl).le)

private lemma moorePenrose_le_of_nonneg_le_of_range_eq {S T : H →L[𝕜] H}
    (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) (hS : IsClosed (S.range : Set H))
    (hT : IsClosed (T.range : Set H)) (hST : S ≤ T) (hrange : S.range = T.range) :
    T.moorePenrose hT ≤ S.moorePenrose hS := by
  have : CompleteSpace S.range := hS.completeSpace_coe
  have : CompleteSpace T.range := hT.completeSpace_coe
  let RS := CFC.sqrt S
  let RT := CFC.sqrt T
  let hRS := isClosed_range_sqrt_of_isClosed_range hS0 hS
  let hRT := isClosed_range_sqrt_of_isClosed_range hT0 hT
  have : CompleteSpace RS.range := hRS.completeSpace_coe
  have : CompleteSpace RT.range := hRT.completeSpace_coe
  let GS := RS.moorePenrose hRS
  let GT := RT.moorePenrose hRT
  have hGS_eq : GS = CFC.sqrt (S.moorePenrose hS) :=
    moorePenrose_sqrt_eq_sqrt_moorePenrose hS0 hS
  have hGT_eq : GT = CFC.sqrt (T.moorePenrose hT) :=
    moorePenrose_sqrt_eq_sqrt_moorePenrose hT0 hT
  have hRS_adj : RS.adjoint = RS :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)).isSelfAdjoint.adjoint_eq
  have hGT_adj : GT.adjoint = GT :=
    (isSelfAdjoint_moorePenrose hRT
      (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint).adjoint_eq
  have hRT_GT : RT ∘L GT = T.range.starProjection := by
    rw [RT.comp_moorePenrose_eq_starProjection_range hRT]
    exact starProjection_congr (range_sqrt_eq_range_of_isClosed_range hT0 hT)
  have hRS_GS : RS ∘L GS = S.range.starProjection := by
    rw [RS.comp_moorePenrose_eq_starProjection_range hRS]
    exact starProjection_congr (range_sqrt_eq_range_of_isClosed_range hS0 hS)
  have hNorm1 : ‖RS ∘L GT‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
    calc ‖(RS ∘L GT) y‖
        = ‖RS (GT y)‖ := rfl
      _ ≤ ‖RT (GT y)‖ := norm_sqrt_le_of_le hS0 hT0 hST (GT y)
      _ = ‖(RT ∘L GT) y‖ := rfl
      _ = ‖T.range.starProjection y‖ := by rw [hRT_GT]
      _ ≤ ‖T.range.starProjection‖ * ‖y‖ := T.range.starProjection.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right T.range.starProjection_norm_le (norm_nonneg y)
  have hNormAdj : ‖GT ∘L RS‖ ≤ 1 := by
    have hadj : (RS ∘L GT).adjoint = GT ∘L RS := by rw [adjoint_comp, hGT_adj, hRS_adj]
    rw [← hadj, adjoint.norm_map]
    exact hNorm1
  have hGT_RS_GS : (GT ∘L RS) ∘L GS = GT := by
    calc (GT ∘L RS) ∘L GS
        = GT ∘L (RS ∘L GS) := by rw [comp_assoc]
      _ = GT ∘L S.range.starProjection := by rw [hRS_GS]
      _ = GT ∘L T.range.starProjection := by rw [starProjection_congr hrange]
      _ = GT ∘L RT ∘L GT := by rw [← hRT_GT]
      _ = GT := coe_injective (RT.isMoorePenroseInverse_moorePenrose hRT).comp_comp_self'
  have hMP_S0 : 0 ≤ S.moorePenrose hS := moorePenrose_nonneg hS hS0
  have hMP_T0 : 0 ≤ T.moorePenrose hT := moorePenrose_nonneg hT hT0
  have hsaDiff : IsSelfAdjoint (S.moorePenrose hS - T.moorePenrose hT) :=
    (isSelfAdjoint_moorePenrose hS (nonneg_iff_isPositive.mp hS0).isSelfAdjoint).sub
      (isSelfAdjoint_moorePenrose hT (nonneg_iff_isPositive.mp hT0).isSelfAdjoint)
  rw [le_def]
  refine ⟨fun u v ↦ ?_, fun z ↦ ?_⟩
  · change ⟪(S.moorePenrose hS - T.moorePenrose hT) u, v⟫_𝕜 =
      ⟪u, (S.moorePenrose hS - T.moorePenrose hT) v⟫_𝕜
    rw [← adjoint_inner_left, hsaDiff.adjoint_eq]
  · have hle_norm : ‖GT z‖ ≤ ‖GS z‖ := by
      calc ‖GT z‖
          = ‖((GT ∘L RS) ∘L GS) z‖ := by rw [hGT_RS_GS]
        _ = ‖(GT ∘L RS) (GS z)‖ := rfl
        _ ≤ ‖GT ∘L RS‖ * ‖GS z‖ := (GT ∘L RS).le_opNorm (GS z)
        _ ≤ 1 * ‖GS z‖ := mul_le_mul_of_nonneg_right hNormAdj (norm_nonneg _)
        _ = ‖GS z‖ := one_mul _
    have hle_sq : ‖GT z‖ ^ 2 ≤ ‖GS z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
    rw [hGT_eq, hGS_eq, norm_sqrt_sq_eq_re_inner hMP_T0 z, norm_sqrt_sq_eq_re_inner hMP_S0 z]
      at hle_sq
    rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg]
    exact hle_sq

end SqrtHelpers

/-- **Fongi–Gonzalez Loewner Antitonicity (1 of 3)**: if `0 ≤ S ≤ T` are closed-range positive
operators with `Disjoint S.range T.ker` and `Disjoint T.range S.ker`, then
`T.moorePenrose hT ≤ S.moorePenrose hS`. -/
theorem moorePenrose_antitone_of_disjoint {S T : H →L[𝕜] H} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hST : S ≤ T) (hd : Disjoint S.range T.ker ∧ Disjoint T.range S.ker) :
    T.moorePenrose hT ≤ S.moorePenrose hS := by
  let _ : Algebra ℝ (H →L[𝕜] H) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := realIsScalarTower
  have hsub : S.range ≤ T.range := range_le_of_nonneg_le_of_isClosed_range hS0 hT0 hT hST
  have hrange : S.range = T.range := by
    refine le_antisymm hsub fun y hy ↦ ?_
    have : CompleteSpace S.range := hS.completeSpace_coe
    let u := S.range.starProjection y
    have huS : u ∈ S.range := S.range.starProjection_apply_mem y
    have huT : u ∈ T.range := hsub huS
    have hdiff_orth : y - u ∈ S.rangeᗮ := S.range.sub_starProjection_mem_orthogonal y
    have hsaS : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS0).isSelfAdjoint
    have hdiff_ker : y - u ∈ S.ker :=
      (orthogonal_range_eq_ker_of_isSelfAdjoint hsaS) ▸ hdiff_orth
    have hdiff_T : y - u ∈ T.range := T.range.sub_mem hy huT
    have hdiff0 : y - u = 0 :=
      (Submodule.mem_bot 𝕜).mp (hd.2.le_bot ⟨hdiff_T, hdiff_ker⟩)
    exact sub_eq_zero.mp hdiff0 ▸ huS
  exact moorePenrose_le_of_nonneg_le_of_range_eq hS0 hT0 hS hT hST hrange

/-- **Fongi–Gonzalez Loewner Antitonicity (2 of 3)**: if `0 ≤ S, T` are closed-range positive
operators with `T.moorePenrose hT ≤ S.moorePenrose hS`, `Disjoint S.range T.ker`, and
`Disjoint T.range S.ker`, then `S ≤ T`. -/
theorem le_of_moorePenrose_le_of_disjoint {S T : H →L[𝕜] H} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hinv : T.moorePenrose hT ≤ S.moorePenrose hS)
    (hd : Disjoint S.range T.ker ∧ Disjoint T.range S.ker) :
    S ≤ T := by
  have hsaS : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS0).isSelfAdjoint
  have hsaT : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have hS'cl := T.isClosed_range_moorePenrose hT
  have hT'cl := S.isClosed_range_moorePenrose hS
  have hd' :
      Disjoint (T.moorePenrose hT).range (S.moorePenrose hS).ker ∧
        Disjoint (S.moorePenrose hS).range (T.moorePenrose hT).ker := by
    rw [T.range_moorePenrose hT, S.ker_moorePenrose hS,
      S.range_moorePenrose hS, T.ker_moorePenrose hT,
      ← range_eq_orthogonal_ker_of_isSelfAdjoint hT hsaT,
      ← range_eq_orthogonal_ker_of_isSelfAdjoint hS hsaS,
      orthogonal_range_eq_ker_of_isSelfAdjoint hsaS,
      orthogonal_range_eq_ker_of_isSelfAdjoint hsaT]
    exact ⟨hd.2, hd.1⟩
  have h := moorePenrose_antitone_of_disjoint
    (moorePenrose_nonneg hT hT0) (moorePenrose_nonneg hS hS0) hS'cl hT'cl hinv hd'
  rwa [S.moorePenrose_moorePenrose hS, T.moorePenrose_moorePenrose hT] at h

/-- **Fongi–Gonzalez Loewner Antitonicity (3 of 3)**: if `0 ≤ S ≤ T` are closed-range positive
operators satisfying `T.moorePenrose hT ≤ S.moorePenrose hS`, then `Disjoint S.range T.ker` and
`Disjoint T.range S.ker`. -/
theorem disjoint_range_ker_of_le_of_moorePenrose_le {S T : H →L[𝕜] H}
    (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) (hS : IsClosed (S.range : Set H))
    (hT : IsClosed (T.range : Set H)) (hST : S ≤ T)
    (hinv : T.moorePenrose hT ≤ S.moorePenrose hS) :
    Disjoint S.range T.ker ∧ Disjoint T.range S.ker := by
  let _ : Algebra ℝ (H →L[𝕜] H) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := realIsScalarTower
  have hsaS : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS0).isSelfAdjoint
  have hsaT : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have h1 : S.range ≤ T.range := range_le_of_nonneg_le_of_isClosed_range hS0 hT0 hT hST
  have h2 : T.range ≤ S.range := by
    have hMP := range_le_of_nonneg_le_of_isClosed_range
      (moorePenrose_nonneg hT hT0) (moorePenrose_nonneg hS hS0)
      (S.isClosed_range_moorePenrose hS) hinv
    rwa [T.range_moorePenrose hT, S.range_moorePenrose hS,
      ← range_eq_orthogonal_ker_of_isSelfAdjoint hT hsaT,
      ← range_eq_orthogonal_ker_of_isSelfAdjoint hS hsaS] at hMP
  have hEq : S.range = T.range := le_antisymm h1 h2
  have hDisj : ∀ A : H →L[𝕜] H, IsClosed (A.range : Set H) → IsSelfAdjoint A →
      Disjoint A.range A.ker := by
    intro A hAcl hsaA
    rw [range_eq_orthogonal_ker_of_isSelfAdjoint hAcl hsaA, disjoint_iff]
    refine le_antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) bot_le
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (hx1 x hx2)
  exact ⟨hEq ▸ hDisj T hT hsaT, hEq.symm ▸ hDisj S hS hsaS⟩

end LoewnerAntitonicity

section BaksalaryLiskiTrenkler

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Baksalary–Liski–Trenkler Characterization**: for positive operators `S, T : H →L[ℂ] H` on a
complex Hilbert space with `T` of closed range, `S ≤ T` holds if and only if
`spectralRadius ℂ (CFC.sqrt S ∘L T⁺ ∘L CFC.sqrt S) ≤ 1` and `(CFC.sqrt S).range ≤ T.range`. -/
theorem le_iff_spectralRadius_sqrt_moorePenrose_le_one {S T : H →L[ℂ] H}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hTcl : IsClosed (T.range : Set H)) :
    S ≤ T ↔
      spectralRadius ℂ (CFC.sqrt S ∘L T.moorePenrose hTcl ∘L CFC.sqrt S) ≤ 1 ∧
        (CFC.sqrt S).range ≤ T.range := by
  have : CompleteSpace T.range := hTcl.completeSpace_coe
  let RS := CFC.sqrt S
  let RT := CFC.sqrt T
  let hRTcl := isClosed_range_sqrt_of_isClosed_range hT hTcl
  have : CompleteSpace RT.range := hRTcl.completeSpace_coe
  let GT := RT.moorePenrose hRTcl
  have hGT_eq : GT = CFC.sqrt (T.moorePenrose hTcl) :=
    moorePenrose_sqrt_eq_sqrt_moorePenrose hT hTcl
  have hMP0 : 0 ≤ T.moorePenrose hTcl := moorePenrose_nonneg hTcl hT
  have hGT_sq : GT ∘L GT = T.moorePenrose hTcl := by
    rw [hGT_eq]
    exact CFC.sqrt_mul_sqrt_self (T.moorePenrose hTcl) hMP0
  have hRS_adj : RS.adjoint = RS :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)).isSelfAdjoint.adjoint_eq
  have hRT_adj : RT.adjoint = RT :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint.adjoint_eq
  have hGT_adj : GT.adjoint = GT :=
    (isSelfAdjoint_moorePenrose hRTcl
      (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint).adjoint_eq
  let A : H →L[ℂ] H := GT ∘L RS
  have hGram : A.adjoint ∘L A = RS ∘L T.moorePenrose hTcl ∘L RS := by
    calc A.adjoint ∘L A
        = (RS.adjoint ∘L GT.adjoint) ∘L (GT ∘L RS) := by rw [adjoint_comp]
      _ = RS ∘L (GT ∘L GT) ∘L RS := by simp only [hRS_adj, hGT_adj, comp_assoc]
      _ = RS ∘L T.moorePenrose hTcl ∘L RS := by rw [hGT_sq]
  have hsaGram : IsSelfAdjoint (RS ∘L T.moorePenrose hTcl ∘L RS) := by
    rw [← hGram]
    exact (isPositive_adjoint_comp_self A).isSelfAdjoint
  have hSpecEq :
      spectralRadius ℂ (RS ∘L T.moorePenrose hTcl ∘L RS) = (‖A.adjoint ∘L A‖₊ : ℝ≥0∞) := by
    rw [hsaGram.spectralRadius_eq_nnNorm, ← hGram]
  have hSpecIff :
      spectralRadius ℂ (RS ∘L T.moorePenrose hTcl ∘L RS) ≤ 1 ↔ ‖A‖ ≤ 1 := by
    rw [hSpecEq]
    have h1 : ((‖A.adjoint ∘L A‖₊ : ℝ≥0∞) ≤ 1) ↔ ‖A.adjoint ∘L A‖ ≤ 1 := by
      exact_mod_cast Iff.rfl
    rw [h1, norm_adjoint_comp_self]
    constructor
    · intro hmul
      nlinarith [norm_nonneg A]
    · intro hle
      calc ‖A‖ * ‖A‖ ≤ 1 * 1 := mul_le_mul hle hle (norm_nonneg A) zero_le_one
        _ = 1 := one_mul 1
  rw [hSpecIff]
  have hRT_range : RT.range = T.range := range_sqrt_eq_range_of_isClosed_range hT hTcl
  have hRT_GT : RT ∘L GT = T.range.starProjection := by
    rw [RT.comp_moorePenrose_eq_starProjection_range hRTcl]
    exact starProjection_congr hRT_range
  constructor
  · intro hST
    have hRle : RS.range ≤ T.range := by
      rw [← hRT_range]
      refine (range_le_iff_exists_adjoint_norm_le RS RT).mpr ⟨1, zero_le_one, ?_⟩
      intro z
      rw [hRS_adj, hRT_adj, one_mul]
      exact norm_sqrt_le_of_le hS hT hST z
    have hNormAdj : ‖RS ∘L GT‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
      calc ‖(RS ∘L GT) y‖
          = ‖RS (GT y)‖ := rfl
        _ ≤ ‖RT (GT y)‖ := norm_sqrt_le_of_le hS hT hST (GT y)
        _ = ‖T.range.starProjection y‖ := by rw [← comp_apply RT GT y, hRT_GT]
        _ ≤ ‖T.range.starProjection‖ * ‖y‖ := T.range.starProjection.le_opNorm y
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right T.range.starProjection_norm_le (norm_nonneg y)
    have hNormA : ‖A‖ ≤ 1 := by
      have hadj : (RS ∘L GT).adjoint = A := by rw [adjoint_comp, hGT_adj, hRS_adj]
      rw [← hadj, adjoint.norm_map]
      exact hNormAdj
    exact ⟨hNormA, hRle⟩
  · rintro ⟨hNormA, hRle⟩
    have hFactor : RT ∘L GT ∘L RS = RS := by
      ext x
      change (RT ∘L GT) (RS x) = RS x
      rw [hRT_GT]
      exact T.range.starProjection_eq_self_iff.mpr (hRle ⟨x, rfl⟩)
    have hFactorAdj : (RS ∘L GT) ∘L RT = RS := by
      have hadj := congrArg ContinuousLinearMap.adjoint hFactor
      simpa only [adjoint_comp, hRS_adj, hGT_adj, hRT_adj, comp_assoc] using hadj
    have hNormAdj : ‖RS ∘L GT‖ ≤ 1 := by
      have hadj : A.adjoint = RS ∘L GT := by rw [adjoint_comp, hRS_adj, hGT_adj]
      rw [← hadj, adjoint.norm_map]
      exact hNormA
    have hsaDiff : IsSelfAdjoint (T - S) :=
      (nonneg_iff_isPositive.mp hT).isSelfAdjoint.sub
        (nonneg_iff_isPositive.mp hS).isSelfAdjoint
    rw [le_def]
    refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
    · change ⟪(T - S) u, v⟫_ℂ = ⟪u, (T - S) v⟫_ℂ
      rw [← adjoint_inner_left, hsaDiff.adjoint_eq]
    · have hle_norm : ‖RS x‖ ≤ ‖RT x‖ := by
        calc ‖RS x‖
            = ‖((RS ∘L GT) ∘L RT) x‖ := by rw [hFactorAdj]
          _ = ‖(RS ∘L GT) (RT x)‖ := rfl
          _ ≤ ‖RS ∘L GT‖ * ‖RT x‖ := (RS ∘L GT).le_opNorm (RT x)
          _ ≤ 1 * ‖RT x‖ := mul_le_mul_of_nonneg_right hNormAdj (norm_nonneg _)
          _ = ‖RT x‖ := one_mul _
      have hle_sq : ‖RS x‖ ^ 2 ≤ ‖RT x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
      rw [norm_sqrt_sq_eq_re_inner hS x, norm_sqrt_sq_eq_re_inner hT x] at hle_sq
      rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg]
      exact hle_sq

/-- Real-valued spectral-radius formulation of the Baksalary–Liski–Trenkler Loewner-order
characterization on a complex Hilbert space. -/
theorem le_iff_toReal_spectralRadius_sqrt_moorePenrose_le_one {S T : H →L[ℂ] H}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hTcl : IsClosed (T.range : Set H)) :
    S ≤ T ↔
      (spectralRadius ℂ (CFC.sqrt S ∘L T.moorePenrose hTcl ∘L CFC.sqrt S)).toReal ≤ 1 ∧
        (CFC.sqrt S).range ≤ T.range := by
  let M := CFC.sqrt S ∘L T.moorePenrose hTcl ∘L CFC.sqrt S
  have hsaS : (CFC.sqrt S).adjoint = CFC.sqrt S :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)).isSelfAdjoint.adjoint_eq
  have hsaMP : (T.moorePenrose hTcl).adjoint = T.moorePenrose hTcl :=
    (isSelfAdjoint_moorePenrose hTcl (nonneg_iff_isPositive.mp hT).isSelfAdjoint).adjoint_eq
  have hsaM : IsSelfAdjoint M := by
    rw [isSelfAdjoint_iff, star_eq_adjoint]
    simp only [M, adjoint_comp, hsaS, hsaMP, comp_assoc]
  have hne_top : spectralRadius ℂ M ≠ ⊤ := by
    rw [hsaM.spectralRadius_eq_nnNorm]
    exact ENNReal.coe_ne_top
  rw [le_iff_spectralRadius_sqrt_moorePenrose_le_one hS hT hTcl]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  · exact (ENNReal.toReal_le_toReal hne_top ENNReal.one_ne_top).mp (by simpa using h)

end BaksalaryLiskiTrenkler

section PolarAndModulus

variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- When a bounded Hilbert-space operator `T : H₁ →L[𝕜] H₂` has closed range, the range of its
modulus `T.modulus` equals `T.kerᗮ`. -/
theorem range_modulus_eq_orthogonal_ker_of_isClosed_range (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (T.range : Set H₂)) :
    T.modulus.range = T.kerᗮ := by
  refine le_antisymm ?_ ?_
  · calc T.modulus.range
        ≤ T.modulus.range.topologicalClosure := Submodule.le_topologicalClosure _
      _ = T.kerᗮ := T.topologicalClosure_range_modulus
  · rw [← T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT,
      ← T.modulus_comp_adjoint_polarFactor]
    rintro _ ⟨y, rfl⟩
    exact ⟨T.polarFactor.adjoint y, rfl⟩

/-- When `T : H₁ →L[𝕜] H₂` has closed range, its modulus `T.modulus` also has closed range. -/
theorem isClosed_range_modulus_of_isClosed_range (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (T.range : Set H₂)) :
    IsClosed (T.modulus.range : Set H₁) := by
  rw [T.range_modulus_eq_orthogonal_ker_of_isClosed_range hT]
  exact T.ker.isClosed_orthogonal

/-- Polar-decomposition formula for the Moore–Penrose pseudoinverse: for any closed-range
operator `T : H₁ →L[𝕜] H₂`, `T⁺ = |T|⁺ ∘L U_T†`, where `U_T = T.polarFactor`. -/
theorem moorePenrose_eq_modulus_moorePenrose_comp_adjoint_polarFactor (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (T.range : Set H₂)) :
    T.moorePenrose hT =
      T.modulus.moorePenrose (T.isClosed_range_modulus_of_isClosed_range hT) ∘L
        T.polarFactor.adjoint := by
  have : CompleteSpace T.range := hT.completeSpace_coe
  let hM := T.isClosed_range_modulus_of_isClosed_range hT
  have : CompleteSpace T.modulus.range := hM.completeSpace_coe
  let M := T.modulus
  let Mp := M.moorePenrose hM
  let U := T.polarFactor
  let X : H₂ →L[𝕜] H₁ := Mp ∘L U.adjoint
  have hMrange : M.range = T.kerᗮ := T.range_modulus_eq_orthogonal_ker_of_isClosed_range hT
  have hMker : M.kerᗮ = T.kerᗮ := by rw [T.ker_modulus]
  have hMMp : M ∘L Mp = T.kerᗮ.starProjection := by
    rw [M.comp_moorePenrose_eq_starProjection_range hM]
    exact starProjection_congr hMrange
  have hMpM : Mp ∘L M = T.kerᗮ.starProjection := by
    rw [M.moorePenrose_comp_eq_starProjection_ker_orthogonal hM]
    exact starProjection_congr hMker
  have hUproj : U ∘L T.kerᗮ.starProjection = U := by
    ext x
    have hsub_orth : x - T.kerᗮ.starProjection x ∈ T.kerᗮᗮ :=
      T.kerᗮ.sub_starProjection_mem_orthogonal x
    have hkerClosed : IsClosed (T.ker : Set H₁) := isClosed_singleton.preimage T.continuous
    have : CompleteSpace T.ker := hkerClosed.completeSpace_coe
    have hsub_ker : x - T.kerᗮ.starProjection x ∈ T.ker := by
      rwa [Submodule.orthogonal_orthogonal] at hsub_orth
    have hU0 : U (x - T.kerᗮ.starProjection x) = 0 := T.polarFactor_apply_of_mem_ker hsub_ker
    rw [map_sub, sub_eq_zero] at hU0
    exact hU0.symm
  have hUUadj : U ∘L U.adjoint = T.range.starProjection := by
    rw [T.polarFactor_comp_adjoint_polarFactor]
    exact starProjection_congr hT.submodule_topologicalClosure_eq
  have hTX : T ∘L X = T.range.starProjection := by
    have hMMp_c : M ∘L Mp ∘L U.adjoint = T.kerᗮ.starProjection ∘L U.adjoint := by
      rw [← comp_assoc, hMMp]
    calc T ∘L X
        = (U ∘L M) ∘L X := by rw [T.polarFactor_comp_modulus]
      _ = U ∘L M ∘L Mp ∘L U.adjoint := by simp only [X, comp_assoc]
      _ = (U ∘L T.kerᗮ.starProjection) ∘L U.adjoint := by rw [hMMp_c, comp_assoc]
      _ = T.range.starProjection := by rw [hUproj, hUUadj]
  have hXT : X ∘L T = T.kerᗮ.starProjection := by
    calc X ∘L T
        = Mp ∘L (U.adjoint ∘L T) := by rw [comp_assoc]
      _ = Mp ∘L M := by rw [T.adjoint_polarFactor_comp]
      _ = T.kerᗮ.starProjection := hMpM
  have hTXT : T ∘L X ∘L T = T := by
    rw [← comp_assoc, hTX]
    ext x
    exact T.range.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have hXTX : X ∘L T ∘L X = X := by
    rw [← comp_assoc, hXT]
    have hprojMp : T.kerᗮ.starProjection ∘L Mp = Mp := by
      ext y
      exact T.kerᗮ.starProjection_eq_self_iff.mpr
        (hMker ▸ M.moorePenrose_apply_mem_ker_orthogonal hM y)
    rw [← comp_assoc, hprojMp]
  exact ((T.eq_moorePenrose_iff_proj_eqs_ker_orthogonal hT X).mpr
    ⟨hTXT, hXTX, hTX, hXT⟩).symm

section LeModulus

attribute [local instance] realAlgebra realIsScalarTower

/-- Every self-adjoint bounded operator `T : H →L[𝕜] H` on a complete Hilbert space is bounded
above in the Loewner order by its modulus: `T ≤ T.modulus`. -/
theorem le_modulus_of_isSelfAdjoint {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    T ≤ T.modulus := by
  rw [T.modulus_eq_abs, ← sub_nonneg, CFC.abs_sub_self T hT]
  exact nsmul_nonneg (CFC.negPart_nonneg T) 2

end LeModulus

end PolarAndModulus

section Witnesses

private lemma moorePenrose_eq_self_of_isSelfAdjoint_idempotent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsClosed (P.range : Set H)) (hsa : P.adjoint = P)
    (hidem : P ∘L P = P) :
    P.moorePenrose hP = P := by
  refine ((P.eq_moorePenrose_iff_isMoorePenroseInverse hP P).mp ?_).symm
  have h3 : P ∘L P ∘L P = P := by rw [hidem, hidem]
  exact
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap h3
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap h3
      isSymmetric_comp := fun u v ↦ by
        change ⟪(P ∘L P) u, v⟫_ℂ = ⟪u, (P ∘L P) v⟫_ℂ
        rw [hidem, ← adjoint_inner_left, hsa]
      isSymmetric_comp' := fun u v ↦ by
        change ⟪(P ∘L P) u, v⟫_ℂ = ⟪u, (P ∘L P) v⟫_ℂ
        rw [hidem, ← adjoint_inner_left, hsa] }

/-- Non-commuting orthogonal projections on `EuclideanSpace ℂ (Fin 2)` whose composition violates
the reverse-order law `(S ∘L T)⁺ = T⁺ ∘L S⁺`. -/
theorem exists_moorePenrose_comp_ne_complex_fin_two :
    ∃ (S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hS : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 2))))
      (hT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))))
      (hST : IsClosed ((S ∘L T).range : Set (EuclideanSpace ℂ (Fin 2)))),
      IsStarProjection S ∧ IsStarProjection T ∧
        (S ∘L T).moorePenrose hST ≠ T.moorePenrose hT ∘L S.moorePenrose hS := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (2⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ v v
  have hScl : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    S.range.isClosed_of_finiteDimensional
  have hTcl : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    T.range.isClosed_of_finiteDimensional
  have hSTcl : IsClosed ((S ∘L T).range : Set (EuclideanSpace ℂ (Fin 2))) :=
    (S ∘L T).range.isClosed_of_finiteDimensional
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hvv : ⟪v, v⟫_ℂ = 2 := by
    simp only [v, inner_add_left, inner_add_right, he₀₀, he₁₁, he₀₁, he₁₀]
    norm_num
  have hT_adj : T.adjoint = T :=
    (InnerProductSpace.isPositive_rankOne_self e₀).isSelfAdjoint.adjoint_eq
  have hS_adj : S.adjoint = S := by
    refine ((eq_adjoint_iff S S).mpr fun x y ↦ ?_).symm
    have hv_symm : ⟪InnerProductSpace.rankOne ℂ v v x, y⟫_ℂ =
        ⟪x, InnerProductSpace.rankOne ℂ v v y⟫_ℂ := by
      rw [← adjoint_inner_left,
        (InnerProductSpace.isPositive_rankOne_self v).isSelfAdjoint.adjoint_eq]
    simp only [S, smul_apply, inner_smul_left, inner_smul_right, hv_symm, map_inv₀, map_ofNat]
  have hT_idem : T ∘L T = T := by
    ext x
    simp only [T, comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀, mul_one]
  have hS_idem : S ∘L S = S := by
    ext x i
    simp only [S, comp_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, hvv,
      PiLp.smul_apply]
    ring
  have hS_proj : IsStarProjection S :=
    ⟨hS_idem, by rw [isSelfAdjoint_iff, star_eq_adjoint, hS_adj]⟩
  have hT_proj : IsStarProjection T :=
    ⟨hT_idem, by rw [isSelfAdjoint_iff, star_eq_adjoint, hT_adj]⟩
  refine ⟨S, T, hScl, hTcl, hSTcl, hS_proj, hT_proj, fun hEq ↦ ?_⟩
  rw [moorePenrose_eq_self_of_isSelfAdjoint_idempotent hTcl hT_adj hT_idem,
    moorePenrose_eq_self_of_isSelfAdjoint_idempotent hScl hS_adj hS_idem] at hEq
  have hPen2 : (T ∘L S) ∘L (S ∘L T) ∘L (T ∘L S) = T ∘L S := by
    rw [← hEq]
    exact coe_injective ((S ∘L T).isMoorePenroseInverse_moorePenrose hSTcl).comp_comp_self'
  have h4 : (T ∘L S ∘L T ∘L S) e₁ = (T ∘L S) e₁ := by
    have hsimp : T ∘L S ∘L T ∘L S = T ∘L S := by
      simpa only [comp_assoc, comp_assoc_of_eq hS_idem, comp_assoc_of_eq hT_idem] using hPen2
    exact DFunLike.congr_fun hsimp e₁
  have hve₁ : ⟪v, e₁⟫_ℂ = 1 := by simp only [v, inner_add_left, he₀₁, he₁₁, zero_add]
  have hve₀ : ⟪v, e₀⟫_ℂ = 1 := by simp only [v, inner_add_left, he₀₀, he₁₀, add_zero]
  have he₀v : ⟪e₀, v⟫_ℂ = 1 := by simp only [v, inner_add_right, he₀₀, he₀₁, add_zero]
  have hTSe₁ : (T ∘L S) e₁ = (2⁻¹ : ℂ) • e₀ := by
    simp only [T, S, comp_apply, smul_apply, InnerProductSpace.rankOne_apply, hve₁, one_smul,
      inner_smul_right, he₀v, mul_one]
  have hTSTSe₁ : (T ∘L S ∘L T ∘L S) e₁ = (4⁻¹ : ℂ) • e₀ := by
    change (T ∘L S) ((T ∘L S) e₁) = (4⁻¹ : ℂ) • e₀
    rw [hTSe₁, map_smul]
    simp only [T, S, comp_apply, smul_apply, InnerProductSpace.rankOne_apply, hve₀, one_smul,
      inner_smul_right, he₀v, mul_one, smul_smul]
    norm_num
  rw [hTSTSe₁, hTSe₁] at h4
  have hcoord := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h4
  simp [e₀] at hcoord

/-- Closed-range positive operators `0 ≤ S ≤ T` on `EuclideanSpace ℂ (Fin 2)` violating
`Disjoint T.range S.ker` and consequently failing `T.moorePenrose hT ≤ S.moorePenrose hS`. -/
theorem exists_le_not_moorePenrose_le_complex_fin_two :
    ∃ (S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hS : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 2))))
      (hT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2)))),
      0 ≤ S ∧ 0 ≤ T ∧ S ≤ T ∧ ¬ Disjoint T.range S.ker ∧
        ¬ (T.moorePenrose hT ≤ S.moorePenrose hS) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  have hScl : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    S.range.isClosed_of_finiteDimensional
  have hTcl : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    T.range.isClosed_of_finiteDimensional
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hS0 : 0 ≤ S := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hT0 : 0 ≤ T := zero_le_one
  have hS_adj : S.adjoint = S :=
    (InnerProductSpace.isPositive_rankOne_self e₀).isSelfAdjoint.adjoint_eq
  have hS_idem : S ∘L S = S := by
    ext x
    simp only [S, comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀, mul_one]
  have hST : S ≤ T := by
    have hnorm : ‖S‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      calc ‖S x‖ = ‖⟪e₀, x⟫_ℂ • e₀‖ := rfl
        _ = ‖⟪e₀, x⟫_ℂ‖ * ‖e₀‖ := norm_smul _ _
        _ ≤ (‖e₀‖ * ‖x‖) * ‖e₀‖ :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm e₀ x) (norm_nonneg e₀)
        _ = ‖x‖ := by
            have hn0 : ‖e₀‖ = 1 := by simp [e₀]
            rw [hn0, one_mul, mul_one]
    have hSS : S ∘L S.adjoint ≤ 1 := S.self_comp_adjoint_le_one_iff.mpr hnorm
    rwa [hS_adj, hS_idem] at hSS
  have hSe₁ : S e₁ = 0 := by
    simp only [S, InnerProductSpace.rankOne_apply, he₀₁, zero_smul]
  have hNotDisj : ¬ Disjoint T.range S.ker := by
    intro hd
    have he₁_T : e₁ ∈ T.range := ⟨e₁, rfl⟩
    have he₁_S : e₁ ∈ S.ker := hSe₁
    have he₁0 : e₁ = 0 := (Submodule.mem_bot ℂ).mp (hd.le_bot ⟨he₁_T, he₁_S⟩)
    have h1 : (1 : ℂ) = 0 := by
      simpa [e₁] using congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) he₁0
    exact one_ne_zero h1
  have hNotMP : ¬ (T.moorePenrose hTcl ≤ S.moorePenrose hScl) := by
    rw [moorePenrose_eq_self_of_isSelfAdjoint_idempotent hTcl adjoint_id rfl,
      moorePenrose_eq_self_of_isSelfAdjoint_idempotent hScl hS_adj hS_idem]
    intro hle
    have h : RCLike.re ⟪e₁, e₁⟫_ℂ ≤ RCLike.re ⟪S e₁, e₁⟫_ℂ := re_inner_le_of_le hle e₁
    rw [hSe₁, inner_zero_left, he₁₁] at h
    norm_num at h
  exact ⟨S, T, hScl, hTcl, hS0, hT0, hST, hNotDisj, hNotMP⟩

end Witnesses

end ContinuousLinearMap
