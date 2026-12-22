module

public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Backward
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Global Backward Parabolic Terminal-Value Isomorphism and Inverse Stability

Building on `PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward` and
`PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate`, this module establishes global
well-posedness, Banach space isomorphisms, time-reversal conjugation, and quantitative inverse
stability for second-order variable-coefficient backward parabolic terminal-value problems on
closed slabs `ℝⁿ × [t₀, t₁]`:

1. **Global backward terminal-value Banach space isomorphism**: involutive time reversal about
   `t₀ + t₁` transports `bijective_euclideanCauchyDataL` to `bijective_euclideanTerminalDataL`,
   yielding `isInvertible_euclideanTerminalDataL`, `euclideanSlabTerminalDataCLE`, unique
   terminal-value solvability, and explicit time-reversal conjugation
   `euclideanSlabTerminalDataCLE_symm_eq_timeReverseLIE`.
2. **Uniform inverse bounds and coefficient stability**: uniform inverse bounds
   (`≤ C_par (‖f‖ + ‖h‖)` and operator norm `≤ 2 C_par`), explicit `4 C_par²` Lipschitz dependence
   on `(a, b, c)`, and operator-norm continuity across the open domain of uniformly elliptic Hölder
   coefficient tuples and along continuous parameter families.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.bijective_euclideanTerminalDataL`,
  `TauCeti.ParabolicC2HolderSpace.surjective_euclideanTerminalDataL`,
  `TauCeti.ParabolicC2HolderSpace.isInvertible_euclideanTerminalDataL`,
  `TauCeti.ParabolicC2HolderSpace.euclideanSlabTerminalDataCLE`,
  `existsUnique_euclideanBackwardParabolicOperatorL_and_spatialTrace`,
  `TauCeti.ParabolicC2HolderSpace.euclideanSlabTerminalDataCLE_symm_eq_timeReverseLIE`.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanSlabTerminalDataCLE_symm_le`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanSlabTerminalDataCLE_symm_le_of_norm_le`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanSlabTerminalDataCLE_symm_le_single`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanSlabTerminalDataCLE_symm_sub_le`,
  `TauCeti.ParabolicC2HolderSpace.continuousOn_inverse_euclideanTerminalDataL`,
  `TauCeti.ParabolicC2HolderSpace.continuousOn_inverse_euclideanTerminalDataL_coeff`.
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction Topology

/-! ### Backward Variable-Coefficient Terminal-Value Isomorphism and Stability -/

section BackwardTerminalIsomorphism

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

section FixedSlabBackward

variable {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
  (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
  (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
  (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
  {lam : ℝ} (hlam : 0 < lam)
  (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
include hα hlam ha_low

/-- **Bijectivity of the variable-coefficient backward terminal-data operator**, deduced by
reversing time about `t₀ + t₁` via `bijective_backwardParabolicOperatorL_prod_spatialTraceL_iff`
and applying `bijective_euclideanCauchyDataL`. -/
theorem bijective_euclideanTerminalDataL :
    Function.Bijective (euclideanTerminalDataL (ht := ht) hα1.le a b c) := by
  have ha_eq : t₀ = t₀ + t₁ - t₁ := by ring
  have hb_eq : t₁ = t₀ + t₁ - t₀ := by ring
  let R := slabTimeReverse (E := EuclideanSpace ℝ ι) (t₀ + t₁) ha_eq hb_eq
  have hR_lip := R.isometry.lipschitzWith
  let aR : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    fun i j ↦ HolderSpace.compLipschitzL _ hR_lip (a i j)
  let bR : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    fun i ↦ HolderSpace.compLipschitzL _ hR_lip (b i)
  let cR : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    HolderSpace.compLipschitzL _ hR_lip c
  have hAR : HolderSpace.compLipschitzL _ hR_lip (euclideanSecondOrderCoeff a) =
      euclideanSecondOrderCoeff aR :=
    HolderSpace.ext fun p ↦ ContinuousLinearMap.ext fun H ↦ by simp [aR]
  have hBR : HolderSpace.compLipschitzL _ hR_lip (euclideanFirstOrderCoeff b) =
      euclideanFirstOrderCoeff bR :=
    HolderSpace.ext fun p ↦ ContinuousLinearMap.ext fun v ↦ by simp [bR]
  have hCR : HolderSpace.compLipschitzL _ hR_lip (euclideanZerothOrderCoeff c) =
      euclideanZerothOrderCoeff cR :=
    HolderSpace.ext fun p ↦ ContinuousLinearMap.ext fun y ↦ by simp [cR]
  rw [euclideanTerminalDataL_def, terminalDataL_def,
    bijective_backwardParabolicOperatorL_prod_spatialTraceL_iff (T := t₀ + t₁)
      (ha := ha_eq) (hb := hb_eq),
    initialDataL_def, hAR, hBR, hCR, ← cauchyDataL_def, ← euclideanCauchyDataL_def]
  exact bijective_euclideanCauchyDataL _ hα hα1 aR bR cR hlam fun p ξ ↦ by
    simpa [aR] using ha_low (R p) ξ

/-- **Surjectivity of the variable-coefficient backward terminal-data operator.** -/
theorem surjective_euclideanTerminalDataL :
    Function.Surjective (euclideanTerminalDataL (ht := ht) hα1.le a b c) :=
  (bijective_euclideanTerminalDataL ht hα hα1 a b c hlam ha_low).surjective

/-- **Invertibility of the variable-coefficient backward terminal-data operator** as a continuous
linear map between Banach spaces (`ContinuousLinearMap.IsInvertible`). -/
theorem isInvertible_euclideanTerminalDataL :
    (euclideanTerminalDataL (ht := ht) hα1.le a b c).IsInvertible := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_le_of_euclideanBackwardParabolicOperatorL ht hα hα1 hlam ha_low
  refine ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    (surjective_euclideanTerminalDataL ht hα hα1 a b c hlam ha_low) (C := 2 * C_par) fun u ↦ ?_
  rw [euclideanTerminalDataL_apply, Prod.norm_def]
  set m := max ‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖
    ‖spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u‖
  have hsum : ‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖ +
      ‖spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u‖ ≤ 2 * m := by
    linarith [le_max_left ‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖
        ‖spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u‖,
      le_max_right ‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖
        ‖spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u‖]
  exact (hC u).trans ((mul_le_mul_of_nonneg_left hsum hC_pos.le).trans_eq (by ring))

/-- **Global Banach space isomorphism for the backward terminal-value problem** on an arbitrary
closed slab `ℝⁿ × [t₀, t₁]`. -/
def euclideanSlabTerminalDataCLE :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht ≃L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ :=
  let hinv := isInvertible_euclideanTerminalDataL ht hα hα1 a b c hlam ha_low
  ContinuousLinearEquiv.ofContinuousLinearMap (euclideanTerminalDataL hα1.le a b c)
    (euclideanTerminalDataL hα1.le a b c).inverse hinv.self_comp_inverse hinv.inverse_comp_self

/-- The underlying continuous linear map of `euclideanSlabTerminalDataCLE` is
`euclideanTerminalDataL`. -/
theorem euclideanSlabTerminalDataCLE_def :
    (euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).toContinuousLinearMap =
      euclideanTerminalDataL hα1.le a b c := by
  rw [euclideanSlabTerminalDataCLE,
    ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]

/-- Applying `euclideanSlabTerminalDataCLE` evaluates `euclideanTerminalDataL`. -/
@[simp, grind =] theorem euclideanSlabTerminalDataCLE_apply
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low u =
      euclideanTerminalDataL hα1.le a b c u :=
  DFunLike.congr_fun (euclideanSlabTerminalDataCLE_def ht hα hα1 a b c hlam ha_low) u

/-- The underlying continuous linear map of `(euclideanSlabTerminalDataCLE ...).symm` is
`(euclideanTerminalDataL ...).inverse`. -/
theorem euclideanSlabTerminalDataCLE_symm_toContinuousLinearMap :
    (euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap =
      (euclideanTerminalDataL hα1.le a b c).inverse := by
  rw [← ContinuousLinearMap.inverse_equiv, euclideanSlabTerminalDataCLE_def]

/-- Applying `(euclideanSlabTerminalDataCLE ...).symm` evaluates
`(euclideanTerminalDataL ...).inverse`. -/
@[simp, grind =] theorem euclideanSlabTerminalDataCLE_symm_apply
    (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
      CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm d =
      (euclideanTerminalDataL hα1.le a b c).inverse d :=
  DFunLike.congr_fun
    (euclideanSlabTerminalDataCLE_symm_toContinuousLinearMap ht hα hα1 a b c hlam ha_low) d

/-- Characterization of the inverse terminal-value solution operator:
`(euclideanSlabTerminalDataCLE ...).symm (f, h) = u` if and only if `u` solves
`euclideanBackwardParabolicOperatorL hα1.le a b c u = f` with terminal spatial trace
`spatialTraceL t₁ u = h`. -/
theorem euclideanSlabTerminalDataCLE_symm_eq_iff
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (h : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    (euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm (f, h) = u ↔
      euclideanBackwardParabolicOperatorL hα1.le a b c u = f ∧
        spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u = h := by
  rw [(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm_apply_eq, eq_comm,
    euclideanSlabTerminalDataCLE_apply, euclideanTerminalDataL_apply, Prod.mk.injEq]

/-- **Unique global solvability of the backward terminal-value problem.** -/
theorem existsUnique_euclideanBackwardParabolicOperatorL_and_spatialTrace
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (h : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    ∃! u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
      euclideanBackwardParabolicOperatorL hα1.le a b c u = f ∧
        spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u = h :=
  ⟨(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm (f, h),
    (euclideanSlabTerminalDataCLE_symm_eq_iff ht hα hα1 a b c hlam ha_low f h _).mp rfl,
    fun _ hu ↦ ((euclideanSlabTerminalDataCLE_symm_eq_iff ht hα hα1 a b c hlam ha_low f h _).mpr
      hu).symm⟩

end FixedSlabBackward

/-- Explicit time-reversal conjugation of the backward terminal-value inverse: for any time
reversal `R(x, s) = (x, T - s)` mapping `ℝⁿ × [a', b']` onto `ℝⁿ × [t₀, t₁]` (`ha : a' = T - t₁`,
`hb : b' = T - t₀`), `(euclideanSlabTerminalDataCLE ...).symm (f, h)` equals
`(timeReverseLIE T ha hb).symm ((euclideanCauchyDataCLE ... a_R b_R c_R ...).symm (-f ∘ R, h))`. -/
theorem euclideanSlabTerminalDataCLE_symm_eq_timeReverseLIE
    {t₀ t₁ a' b' T : ℝ} (ht : t₀ < t₁) (ha : a' = T - t₁) (hb : b' = T - t₀)
    (hα : 0 < α) (hα1 : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (h : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    let R := slabTimeReverse (E := EuclideanSpace ℝ ι) T ha hb
    let hR_lip := R.isometry.lipschitzWith
    let aR : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a' b') ℝ :=
      fun i j ↦ HolderSpace.compLipschitzL _ hR_lip (a i j)
    let bR : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a' b') ℝ :=
      fun i ↦ HolderSpace.compLipschitzL _ hR_lip (b i)
    let cR : HolderSpace α (slab (E := EuclideanSpace ℝ ι) a' b') ℝ :=
      HolderSpace.compLipschitzL _ hR_lip c
    (euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm (f, h) =
      (timeReverseLIE (hab := ht) T ha hb).symm
        ((euclideanCauchyDataCLE (ha ▸ hb ▸ sub_lt_sub_left ht T) hα hα1
            aR bR cR hlam (fun p ξ ↦ by simpa [aR] using ha_low (R p) ξ)).symm
          (-HolderSpace.compLipschitzL _ hR_lip f, h)) := by
  intro R hR_lip aR bR cR
  let v := (euclideanCauchyDataCLE (ha ▸ hb ▸ sub_lt_sub_left ht T) hα hα1 aR bR cR hlam
    (fun p ξ ↦ by simpa [aR] using ha_low (R p) ξ)).symm
    (-HolderSpace.compLipschitzL _ hR_lip f, h)
  let u := (timeReverseLIE (hab := ht) T ha hb).symm v
  have hv_rev : timeReverseLIE (hab := ht) T ha hb u = v :=
    (timeReverseLIE (hab := ht) T ha hb).apply_symm_apply v
  have hv_spec := (euclideanCauchyDataCLE_symm_eq_iff
    (ha ▸ hb ▸ sub_lt_sub_left ht T) hα hα1 aR bR cR hlam
    (fun p ξ ↦ by simpa [aR] using ha_low (R p) ξ)
    (-HolderSpace.compLipschitzL _ hR_lip f) h v).mp rfl
  refine (euclideanSlabTerminalDataCLE_symm_eq_iff ht hα hα1 a b c hlam ha_low f h u).mpr ⟨?_, ?_⟩
  · have hrev := euclideanParabolicOperatorL_timeReverseLIE (T := T) (ha := ha)
      (hb := hb) (A := a) (B := b) (C := c) hα1.le u
    have hv_P := hv_spec.1
    dsimp only [aR, bR, cR, hR_lip, R] at hv_P
    rw [hv_rev] at hrev
    have hinj : HolderSpace.compLipschitzL _ hR_lip
        (euclideanBackwardParabolicOperatorL hα1.le a b c u) =
        HolderSpace.compLipschitzL _ hR_lip f := neg_inj.mp (hrev.symm.trans hv_P)
    ext q
    have hq := congrArg (fun w : HolderSpace α (slab (E := EuclideanSpace ℝ ι) a' b') ℝ ↦
      w (R.symm q)) hinj
    simpa only [HolderSpace.compLipschitzL_apply, R.apply_symm_apply] using hq
  · have htr := spatialTraceL_timeReverseLIE_left (T := T) (ha := ha) (hb := hb) u
    rw [hv_rev] at htr; exact htr.symm.trans hv_spec.2

/-- **Uniform inverse norm bound for the variable-coefficient backward terminal-value problem.** -/
theorem exists_norm_euclideanSlabTerminalDataCLE_symm_le (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par > 0, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) → (∀ i, ‖b i‖ ≤ M_coeff) → ‖c‖ ≤ M_coeff →
        (∀ f h, ‖(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm (f, h)‖ ≤
          C_par * (‖f‖ + ‖h‖)) ∧
        ‖(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap‖ ≤
          2 * C_par := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_le_euclideanBackwardParabolicOperatorL (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨C_par, hC_pos, fun {t₀ t₁} ht hT a b c ha_low ha_high ha_n hb_n hc_n ↦
    symm_bounds_of_parabolic_le _ hC_pos.le fun u ↦ ?_⟩
  rw [euclideanSlabTerminalDataCLE_apply, euclideanTerminalDataL_apply]
  exact hC ht hT a b c ha_low ha_high ha_n hb_n hc_n u

/-- Convenience form of `exists_norm_euclideanSlabTerminalDataCLE_symm_le` deriving `Lam`. -/
theorem exists_norm_euclideanSlabTerminalDataCLE_symm_le_of_norm_le (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par > 0, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ M_coeff) → (∀ i, ‖b i‖ ≤ M_coeff) → ‖c‖ ≤ M_coeff →
        (∀ f h, ‖(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm (f, h)‖ ≤
          C_par * (‖f‖ + ‖h‖)) ∧
        ‖(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap‖ ≤
          2 * C_par := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_euclideanSlabTerminalDataCLE_symm_le (ι := ι) hα hα1 hlam
      ((Fintype.card ι : ℝ) ^ 2 * M_coeff) hM hT_max
  exact ⟨C_par, hC_pos, fun {t₀ t₁} ht hT a b c ha_low ha_n hb_n hc_n ↦
    hC ht hT a b c ha_low (quadraticForm'_le_card_sq_mul ha_n) ha_n hb_n hc_n⟩

/-- Single-operator inverse norm bound for `euclideanSlabTerminalDataCLE` requiring only `0 < lam`
and `ha_low` (computing `Lam = max 1 (∑ i, ∑ j, ‖a i j‖)` and `M_coeff` automatically). -/
theorem exists_norm_euclideanSlabTerminalDataCLE_symm_le_single {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hα : 0 < α) (hα1 : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ∃ C_par > 0,
      (∀ f h, ‖(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm (f, h)‖ ≤
        C_par * (‖f‖ + ‖h‖)) ∧
      ‖(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap‖ ≤
        2 * C_par := by
  obtain ⟨M_coeff, Lam, hM1, -, ha_up, ha_n, hb_n, hc_n⟩ := coeff_bounds_of_tuple a b c
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_euclideanSlabTerminalDataCLE_symm_le (ι := ι) hα hα1 hlam
      Lam (zero_le_one.trans hM1) (sub_nonneg.2 ht.le)
  exact ⟨C_par, hC_pos, hC ht le_rfl a b c ha_low ha_up ha_n hb_n hc_n⟩

/-- **Lipschitz dependence of the backward terminal-value inverse on Hölder coefficients.** -/
theorem exists_norm_euclideanSlabTerminalDataCLE_symm_sub_le (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par > 0, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
        (ha'_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) → (∀ i, ‖b i‖ ≤ M_coeff) → ‖c‖ ≤ M_coeff →
        (∀ i j, ‖a' i j‖ ≤ M_coeff) → (∀ i, ‖b' i‖ ≤ M_coeff) → ‖c'‖ ≤ M_coeff →
        ‖(euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap -
          (euclideanSlabTerminalDataCLE ht hα hα1 a' b' c'
            hlam ha'_low).symm.toContinuousLinearMap‖ ≤
          4 * C_par ^ 2 *
            (∑ i, ∑ j, ‖a i j - a' i j‖ + 24 * ∑ i, ‖b i - b' i‖ + 24 * ‖c - c'‖) := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_euclideanSlabTerminalDataCLE_symm_le (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨C_par, hC_pos, fun {t₀ t₁} ht hT a a' b b' c c' ha_low ha'_low ha_up ha'_up
      ha_n hb_n hc_n ha'_n hb'_n hc'_n ↦
    symm_sub_le_of_parabolic_opNorm _ _ hC_pos.le
      (hC ht hT a b c ha_low ha_up ha_n hb_n hc_n).2
      (hC ht hT a' b' c' ha'_low ha'_up ha'_n hb'_n hc'_n).2 ?_⟩
  rw [euclideanSlabTerminalDataCLE_def, euclideanSlabTerminalDataCLE_def]
  exact norm_euclideanTerminalDataL_sub_le hα1.le

/-- Continuous dependence in operator norm of `θ ↦ (euclideanTerminalDataL hα1.le (a θ) (b θ)
(c θ)).inverse` along any continuous family of pointwise uniformly elliptic Hölder coefficients on
a subset `S` of a topological space `Θ`. -/
theorem continuousOn_inverse_euclideanTerminalDataL {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
    {a : Θ → ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : Θ → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : Θ → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : ∀ i j, ContinuousOn (fun θ ↦ a θ i j) S)
    (hb : ∀ i, ContinuousOn (fun θ ↦ b θ i) S)
    (hc : ContinuousOn c S)
    (hell : ∀ θ ∈ S, ∃ lam > 0, ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a θ i j p).toQuadraticForm' ξ) :
    ContinuousOn
      (fun θ ↦ (euclideanTerminalDataL (ht := ht) hα1.le (a θ) (b θ) (c θ)).inverse) S :=
  continuousOn_inverse_of_coeff_lipschitz (fun _ _ ↦ norm_euclideanTerminalDataL_sub_le hα1.le)
    ha hb hc fun θ hθ ↦ by
      obtain ⟨lam, hlam, ha_low⟩ := hell θ hθ
      exact isInvertible_euclideanTerminalDataL ht hα hα1 (a θ) (b θ) (c θ) hlam ha_low

/-- **Operator-norm continuity of the backward terminal-value inverse across the open domain of
uniformly elliptic Hölder coefficient tuples `(a, b, c)`.** -/
theorem continuousOn_inverse_euclideanTerminalDataL_coeff
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1) :
    ContinuousOn
      (fun abc :
          (ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) ×
            (ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) ×
              HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ↦
        (euclideanTerminalDataL (ht := ht) hα1.le abc.1 abc.2.1 abc.2.2).inverse)
      {abc | ∃ lam > 0, ∀ p (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ abc.1 i j p).toQuadraticForm' ξ} :=
  continuousOn_inverse_euclideanTerminalDataL ht hα hα1
    (fun i j ↦ ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).continuousOn)
    (fun i ↦ ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousOn)
    (continuous_snd.comp continuous_snd).continuousOn (fun _ h ↦ h)

end BackwardTerminalIsomorphism

end TauCeti.ParabolicC2HolderSpace

end
