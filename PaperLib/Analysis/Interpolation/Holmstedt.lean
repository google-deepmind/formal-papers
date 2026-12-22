module

public import PaperLib.Analysis.Interpolation.JMethod
public import TauCeti.Analysis.Normed.Interpolation.WeightedSequence

import TauCeti.Analysis.Normed.Interpolation.Exponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Lions–Peetre Classes `𝒞_K(θ)`, `𝒞_J(θ)`, and Holmstedt's Formula

For a compatible couple `(X₀, X₁)` of normed spaces over `𝕜`, we establish Lions–Peetre
intermediate classes `𝒞_K(θ)`, `𝒞_J(θ)`, and `𝒞(θ)` together with their multiplicative convexity
and extremal `(X₀, X₁)_{θ, 1}` / `(X₀, X₁)_{θ, ∞}` characterizations, and prove Holmstedt's
two-sided formula for the `K`-functional and sum-space membership of
`((X₀, X₁)_{θ₀, q₀}, (X₀, X₁)_{θ₁, q₁})`.

## Main declarations

- `IsIntermediateSpace`, `IsClassCK`, `IsClassCJ`, `IsClassC`,
  `isClassCK_iff_exists_toKMethodSpaceTop`, `isClassCJ_iff_exists_ofKMethodSpaceOne`,
  `KMethodSpace.isClassC`
- `kMethodCouple`, `holmstedtFunctional`, `ofReal_holmstedtLowerConst_mul_le_kFunctional`,
  `kFunctional_kMethodCouple_le_holmstedtFunctional`, `mem_range_kMethodCouple_sumSpaceEmbed_iff`
-/
public noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal
namespace TauCeti.CompatibleCouple
/-! ### 1. Intermediate Spaces and Lions–Peetre Classes `𝒞_K(θ)`, `𝒞_J(θ)`, and `𝒞(θ)` -/
section Classes
variable {𝕜 X₀ X₁ V X : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (C : CompatibleCouple 𝕜 X₀ X₁ V)
/-- `(X, ι)` is an intermediate space if `ι : X →L[𝕜] X₀ + X₁` is injective and lifts `ι_∩`. -/
def IsIntermediateSpace (ι : X →L[𝕜] C.SumSpace) : Prop :=
  Function.Injective ι ∧ ∃ j : C.inter →L[𝕜] X, ∀ x : C.inter, ι (j x) = C.fstToSum (C.interFst x)

/-- Definitional unfolding of `IsIntermediateSpace`. -/
theorem isIntermediateSpace_def (ι : X →L[𝕜] C.SumSpace) : C.IsIntermediateSpace ι =
    (Function.Injective ι ∧ ∃ j : C.inter →L[𝕜] X, ∀ x, ι (j x) = C.fstToSum (C.interFst x)) :=
  (rfl)

@[simp, grind =] theorem isIntermediateSpace_iff {ι : X →L[𝕜] C.SumSpace} :
    C.IsIntermediateSpace ι ↔
      Function.Injective ι ∧ ∃ j : C.inter →L[𝕜] X, ∀ x, ι (j x) = C.fstToSum (C.interFst x) :=
  Iff.rfl

/-- Lions–Peetre class `𝒞_K(θ)`: `ι` is injective and `t ^ (-θ) K(t, ι x) ≤ M ‖x‖` (`t > 0`). -/
def IsClassCK (θ : ℝ) (ι : X →L[𝕜] C.SumSpace) : Prop := Function.Injective ι ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t > 0, ∀ x : X, t ^ (-θ) * C.kFunctional t (ι x) ≤ M * ‖x‖

/-- Definitional unfolding of `IsClassCK`. -/
theorem isClassCK_def (θ : ℝ) (ι : X →L[𝕜] C.SumSpace) : C.IsClassCK θ ι = (Function.Injective ι ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t > 0, ∀ x : X, t ^ (-θ) * C.kFunctional t (ι x) ≤ M * ‖x‖) := (rfl)

@[simp, grind =] theorem isClassCK_iff {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} : C.IsClassCK θ ι ↔
    Function.Injective ι ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ t > 0, ∀ x, t ^ (-θ) * C.kFunctional t (ι x) ≤ M * ‖x‖ := Iff.rfl

/-- Lions–Peetre class `𝒞_J(θ)`: `ι` is injective and lifts `ι_∩` via `j` with
`‖j u‖ ≤ M t ^ (-θ) J(t, u)` (`t > 0`). -/
def IsClassCJ (θ : ℝ) (ι : X →L[𝕜] C.SumSpace) : Prop :=
  Function.Injective ι ∧ ∃ (j : C.inter →ₗ[𝕜] X) (M : ℝ),
    (∀ u : C.inter, ι (j u) = C.fstToSum (C.interFst u)) ∧ 0 ≤ M ∧
      ∀ t > 0, ∀ u : C.inter, ‖j u‖ ≤ M * (t ^ (-θ) * C.jFunctional t u)

/-- Definitional unfolding of `IsClassCJ`. -/
theorem isClassCJ_def (θ : ℝ) (ι : X →L[𝕜] C.SumSpace) : C.IsClassCJ θ ι =
    (Function.Injective ι ∧ ∃ (j : C.inter →ₗ[𝕜] X) (M : ℝ),
      (∀ u, ι (j u) = C.fstToSum (C.interFst u)) ∧ 0 ≤ M ∧
        ∀ t > 0, ∀ u, ‖j u‖ ≤ M * (t ^ (-θ) * C.jFunctional t u)) := (rfl)

@[simp, grind =] theorem isClassCJ_iff {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} : C.IsClassCJ θ ι ↔
    Function.Injective ι ∧ ∃ (j : C.inter →ₗ[𝕜] X) (M : ℝ),
      (∀ u, ι (j u) = C.fstToSum (C.interFst u)) ∧ 0 ≤ M ∧
        ∀ t > 0, ∀ u, ‖j u‖ ≤ M * (t ^ (-θ) * C.jFunctional t u) := Iff.rfl

/-- Lions–Peetre class `𝒞(θ) = 𝒞_K(θ) ∩ 𝒞_J(θ)`. -/
def IsClassC (θ : ℝ) (ι : X →L[𝕜] C.SumSpace) : Prop := C.IsClassCK θ ι ∧ C.IsClassCJ θ ι

/-- Definitional unfolding of `IsClassC`. -/
theorem isClassC_def (θ : ℝ) (ι : X →L[𝕜] C.SumSpace) :
    C.IsClassC θ ι = (C.IsClassCK θ ι ∧ C.IsClassCJ θ ι) := (rfl)

@[simp, grind =] theorem isClassC_iff {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} :
    C.IsClassC θ ι ↔ C.IsClassCK θ ι ∧ C.IsClassCJ θ ι := Iff.rfl
variable {C}
/-- Every space of class `𝒞_J(θ)` is an intermediate space (`t = 1` gives continuity of `j`). -/
theorem IsClassCJ.isIntermediateSpace {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} (h : C.IsClassCJ θ ι) :
    C.IsIntermediateSpace ι := let ⟨hinj, j, M, hj, _, hb⟩ := h
  ⟨hinj, ⟨LinearMap.mkContinuous j M fun u ↦ by simpa using hb 1 one_pos u, hj⟩⟩

/-- Projection from `𝒞(θ)` to `𝒞_K(θ)`. -/
theorem IsClassC.isClassCK {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} (h : C.IsClassC θ ι) :
    C.IsClassCK θ ι := h.1

/-- Projection from `𝒞(θ)` to `𝒞_J(θ)`. -/
theorem IsClassC.isClassCJ {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} (h : C.IsClassC θ ι) :
    C.IsClassCJ θ ι := h.2

/-- Every space of class `𝒞(θ)` is an intermediate space. -/
theorem IsClassC.isIntermediateSpace {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} (h : C.IsClassC θ ι) :
    C.IsIntermediateSpace ι := h.2.isIntermediateSpace

/-- Uniqueness of the intersection inclusion `j : X₀ ∩ X₁ → X` by injectivity of `ι`. -/
theorem IsIntermediateSpace.eq_of_apply_eq {ι : X →L[𝕜] C.SumSpace} (h : C.IsIntermediateSpace ι)
    {j₁ j₂ : C.inter → X} (hj₁ : ∀ u, ι (j₁ u) = C.fstToSum (C.interFst u))
    (hj₂ : ∀ u, ι (j₂ u) = C.fstToSum (C.interFst u)) : j₁ = j₂ :=
  funext fun u ↦ h.1 ((hj₁ u).trans (hj₂ u).symm)

/-- The first endpoint `(X₀, fstToSum)` belongs to `𝒞(0)`. -/
theorem isClassC_fstToSum : C.IsClassC 0 C.fstToSum :=
  ⟨⟨C.fstToSum_injective, 1, zero_le_one, fun _ ht x ↦ by
      simpa using C.kFunctional_fstToSum_le ht.le x⟩,
    ⟨C.fstToSum_injective, C.interFst.toLinearMap, 1, fun _ ↦ rfl, zero_le_one, fun _ _ _ ↦ by
      simp [jFunctional_def]⟩⟩

/-- The second endpoint `(X₁, sndToSum)` belongs to `𝒞(1)`. -/
theorem isClassC_sndToSum : C.IsClassC 1 C.sndToSum :=
  ⟨⟨C.sndToSum_injective, 1, zero_le_one, fun _ ht x ↦ by
      rw [Real.rpow_neg_one, one_mul]
      exact (inv_mul_le_iff₀ ht).2 (C.kFunctional_sndToSum_le ht.le x)⟩,
    ⟨C.sndToSum_injective, C.interSnd.toLinearMap, 1, fun u ↦ (C.fstToSum_interFst u).symm,
      zero_le_one, fun _ ht _ ↦ by
        rw [Real.rpow_neg_one, one_mul, le_inv_mul_iff₀ ht, jFunctional_def]
        exact le_max_right _ _⟩⟩

omit [ContinuousAdd V] [NormedSpace 𝕜 X] in
/-- **Multiplicative convexity equivalence.** For `θ ∈ (0, 1)` and `M ≥ 0`, the uniform `J`-bound
is equivalent to `‖j u‖ ≤ M ‖u‖_{X₀} ^ (1 - θ) ‖u‖_{X₁} ^ θ`. -/
theorem forall_norm_le_rpow_neg_mul_jFunctional_iff {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {M : ℝ}
    (hM : 0 ≤ M) (j : C.inter → X) :
    (∀ t > 0, ∀ u : C.inter, ‖j u‖ ≤ M * (t ^ (-θ) * C.jFunctional t u)) ↔
      ∀ u : C.inter, ‖j u‖ ≤ M * (‖C.interFst u‖ ^ (1 - θ) * ‖C.interSnd u‖ ^ θ) := by
  refine ⟨fun h u ↦ ?_, fun h t ht u ↦ (h u).trans (mul_le_mul_of_nonneg_left
    (norm_interFst_rpow_mul_norm_interSnd_rpow_le (Ioo_subset_Icc_self hθ) ht u) hM)⟩
  rw [← csInf_rpow_neg_mul_jFunctional hθ u]; rcases eq_or_lt_of_le hM with rfl | hMp
  · simpa using h 1 one_pos u
  · rw [← div_le_iff₀' hMp]
    exact le_csInf ⟨_, ⟨1, one_pos, rfl⟩⟩ fun _ ⟨t, ht, heq⟩ ↦ heq ▸ (div_le_iff₀' hMp).2 (h t ht u)

/-- **Multiplicative convexity characterization of `𝒞_J(θ)`** for `θ ∈ (0, 1)`. -/
theorem isClassCJ_iff_norm_le_rpow_mul_rpow {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {ι : X →L[𝕜] C.SumSpace} :
    C.IsClassCJ θ ι ↔ Function.Injective ι ∧ ∃ (j : C.inter →L[𝕜] X) (M : ℝ),
      (∀ u : C.inter, ι (j u) = C.fstToSum (C.interFst u)) ∧ 0 ≤ M ∧
        ∀ u : C.inter, ‖j u‖ ≤ M * (‖C.interFst u‖ ^ (1 - θ) * ‖C.interSnd u‖ ^ θ) :=
  ⟨fun ⟨hinj, j, M, hj, hM, hb⟩ ↦ ⟨hinj, LinearMap.mkContinuous j M fun u ↦ by
      simpa using hb 1 one_pos u, M, hj, hM,
      (forall_norm_le_rpow_neg_mul_jFunctional_iff hθ hM j).1 hb⟩,
    fun ⟨hinj, j, M, hj, hM, hb⟩ ↦
      ⟨hinj, j.toLinearMap, M, hj, hM, (forall_norm_le_rpow_neg_mul_jFunctional_iff hθ hM j).2 hb⟩⟩

/-- Dilation estimate `‖ι_∩ u‖_{θ, q} ≤ c_{θ, q} * (s ^ (-θ) * J(s, u))` for `s > 0`. -/
theorem kMethodENorm_fstToSum_interFst_le_jFunctional {θ : ℝ} {q : ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    (u : C.inter) : C.kMethodENorm θ q (C.fstToSum (C.interFst u)) ≤
      kMethodConst θ q * ENNReal.ofReal (s ^ (-θ) * C.jFunctional s u) := by
  have hmp : MeasurePreserving (s * ·) multHaar multHaar :=
    ⟨measurable_const_mul s, map_multHaar_mul_left hs⟩
  rw [kMethodENorm_def, ← eLpNorm_comp_measurePreserving
    (aestronglyMeasurable_rpow_neg_mul_kFunctional θ _) hmp, kMethodConst_def, mul_comm,
    ← Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (jFunctional_nonneg u)),
    ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae_real
    ((aestronglyMeasurable_rpow_neg_mul_kFunctional θ _).comp_measurePreserving hmp) ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Real.mul_rpow hs.le ht.le,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (kFunctional_nonneg (mul_pos hs ht).le))]
  exact (mul_le_mul_of_nonneg_left
    (kFunctional_fstToSum_interFst_le_jFunctional hs (mul_pos hs ht).le u) (by positivity)).trans_eq
    (by rw [mul_div_cancel_left₀ t hs.ne']; ring)
namespace KMethodSpace
section RealClasses
variable [T1Space V] {θ : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
/-- Injectivity of `KMethodSpace.toSum` into `X₀ + X₁`. -/
theorem toSum_injective : Function.Injective (toSum : C.KMethodSpace θ q → C.SumSpace) :=
  fun _ _ h ↦ toSumₗ_injective (by simpa using h)

/-- For any `θ ∈ ℝ` and `q ∈ [1, ∞]`, `(X₀, X₁)_{θ, q}` belongs to `𝒞_K(θ)`. -/
theorem isClassCK : C.IsClassCK θ (toSum : C.KMethodSpace θ q →L[𝕜] C.SumSpace) :=
  ⟨fun _ _ h ↦ toSumₗ_injective (by simpa using h), (kMethodConst θ q).toReal⁻¹,
    inv_nonneg.2 ENNReal.toReal_nonneg,
    fun _ ht u ↦ toSum_apply u ▸ rpow_mul_kFunctional_le_norm u ht⟩

/-- Scaled `J`-functional bound `‖ofInter θ q hθ u‖ ≤ c_{θ, q} * (s ^ (-θ) * J(s, u))`. -/
theorem norm_ofInter_le_jFunctional (hθ : θ ∈ Ioo 0 1) {s : ℝ} (hs : 0 < s) (u : C.inter) :
    ‖ofInter (C := C) θ q hθ u‖ ≤ (kMethodConst θ q).toReal * (s ^ (-θ) * C.jFunctional s u) := by
  rw [norm_def, toSumₗ_ofInter,
    ← ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hs.le _) (jFunctional_nonneg u)),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (kMethodConst_lt_top hθ q).ne ENNReal.ofReal_ne_top)
    (kMethodENorm_fstToSum_interFst_le_jFunctional hs u)

/-- For `θ ∈ (0, 1)` and `q ∈ [1, ∞]`, `(X₀, X₁)_{θ, q}` belongs to `𝒞_J(θ)`. -/
theorem isClassCJ (hθ : θ ∈ Ioo 0 1) :
    C.IsClassCJ θ (toSum : C.KMethodSpace θ q →L[𝕜] C.SumSpace) :=
  ⟨fun _ _ h ↦ toSumₗ_injective (by simpa using h), (ofInter θ q hθ).toLinearMap,
    (kMethodConst θ q).toReal, fun u ↦ by simp, ENNReal.toReal_nonneg,
    fun _ ht u ↦ norm_ofInter_le_jFunctional hθ ht u⟩

/-- For `θ ∈ (0, 1)` and `q ∈ [1, ∞]`, `(X₀, X₁)_{θ, q}` belongs to `𝒞(θ)`. -/
theorem isClassC (hθ : θ ∈ Ioo 0 1) : C.IsClassC θ (toSum : C.KMethodSpace θ q →L[𝕜] C.SumSpace) :=
  ⟨isClassCK, isClassCJ hθ⟩
end RealClasses
end KMethodSpace
end Classes
section ExtremalCharacterizations
variable {𝕜 X₀ X₁ V X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X₀]
  [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] [ContinuousAdd V] [T1Space V] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {C : CompatibleCouple 𝕜 X₀ X₁ V}
/-- **Extremal characterization of `𝒞_K(θ)` via `(X₀, X₁)_{θ, ∞}`** for any `θ ∈ ℝ`. -/
theorem isClassCK_iff_exists_toKMethodSpaceTop {θ : ℝ} {ι : X →L[𝕜] C.SumSpace} :
    C.IsClassCK θ ι ↔ Function.Injective ι ∧
      ∃ Φ : X →L[𝕜] C.KMethodSpace θ ∞, ∀ x : X, KMethodSpace.toSum (Φ x) = ι x := by
  have heq (y : C.SumSpace) :
      C.kMethodENorm θ ∞ y = ⨆ s : ℝ, ‖Real.exp s ^ (-θ) * C.kFunctional (Real.exp s) y‖ₑ := by
    have hg : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-θ) * C.kFunctional t y)
        (volume.map Real.exp) := map_volume_exp ▸ aestronglyMeasurable_rpow_neg_mul_kFunctional θ y
    have hcont : Continuous fun s : ℝ ↦ ‖Real.exp s ^ (-θ) * C.kFunctional (Real.exp s) y‖ₑ :=
      ((Real.continuous_exp.rpow_const fun s ↦ Or.inl (Real.exp_pos s).ne').mul
        ((continuousOn_kFunctional y).comp_continuous Real.continuous_exp Real.exp_pos)).eNorm
    rw [kMethodENorm_def, ← map_volume_exp, eLpNorm_map_measure hg Real.measurable_exp.aemeasurable,
      eLpNorm_exponent_top (hg.comp_aemeasurable Real.measurable_exp.aemeasurable), eLpNormEssSup,
      Function.comp_def, ← iSup_eq_essSup fun s _ hs ↦
        (isOpen_lt continuous_const hcont).measure_ne_zero volume ⟨s, hs⟩]
  refine ⟨fun ⟨hinj, M, hM, hb⟩ ↦ ?_, fun ⟨hinj, Φ, hΦ⟩ ↦ ⟨hinj, (kMethodConst θ ∞).toReal⁻¹ * ‖Φ‖,
    by positivity, fun t ht x ↦ ?_⟩⟩
  · have hle (x : X) : C.kMethodENorm θ ∞ (ι x) ≤ ENNReal.ofReal (M * ‖x‖) := by
      rw [heq]; refine iSup_le fun s ↦ ?_; have ht := Real.exp_pos s
      rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le))]
      exact ENNReal.ofReal_le_ofReal (hb _ ht x)
    refine ⟨hinj, LinearMap.mkContinuous
      { toFun x := KMethodSpace.mk (ι x)
          (mem_kMethod_iff.2 ((hle x).trans_lt ENNReal.ofReal_lt_top))
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp } M (fun x ↦ ?_), fun _ ↦ by simp⟩
    rw [LinearMap.coe_mk, AddHom.coe_mk, KMethodSpace.norm_mk]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM (norm_nonneg x)) (hle x)
  · rw [← hΦ x, KMethodSpace.toSum_apply, mul_assoc]
    exact (KMethodSpace.rpow_mul_kFunctional_le_norm (Φ x) ht).trans
      (mul_le_mul_of_nonneg_left (Φ.le_opNorm x) (inv_nonneg.2 ENNReal.toReal_nonneg))

/-- **Extremal characterization of `𝒞_J(θ)` via `(X₀, X₁)_{θ, 1}`** for Banach `X`, `θ ∈ (0, 1)`. -/
theorem isClassCJ_iff_exists_ofKMethodSpaceOne [CompleteSpace X] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {ι : X →L[𝕜] C.SumSpace} :
    C.IsClassCJ θ ι ↔ Function.Injective ι ∧ ∃ Φ : C.KMethodSpace θ 1 →L[𝕜] X,
      ∀ u : C.KMethodSpace θ 1, ι (Φ u) = KMethodSpace.toSum u := by
  refine ⟨fun ⟨hinj, j, M, hj, hM, hb⟩ ↦ ?_, fun ⟨hinj, Φ, hΦ⟩ ↦ ?_⟩
  · have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    set K := 4 * (Real.log 2)⁻¹ * (2 : ℝ) ^ |θ| * M
    have hex (u : C.KMethodSpace θ 1) : ∃ x : X, ι x = KMethodSpace.toSum u ∧ ‖x‖ ≤ K * ‖u‖ := by
      obtain ⟨v, hv_rep, hv_le⟩ := exists_isJRep_jFunctional_le hθ one_ne_zero
        (KMethodSpace.toSumₗ_mem u)
      set a : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
        C.kFunctional ((2 : ℝ) ^ (m : ℝ)) (KMethodSpace.toSumₗ u)
      have ha0 (m : ℤ) : 0 ≤ a m := mul_nonneg (by positivity) (kFunctional_nonneg (by positivity))
      have ha_sum : Summable a := ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1
          ((memℓp_iff_eLpNorm_count_lt_top one_ne_zero).2
            ((mem_kMethod_iff_eLpNorm_dyadic_lt_top one_ne_zero).1
              (KMethodSpace.toSumₗ_mem u)))).congr fun m ↦ by
          rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (ha0 m)]
      have ha_le : ∑' m : ℤ, a m ≤ (Real.log 2)⁻¹ * (2 : ℝ) ^ |θ| * ‖u‖ := by
        have hdy := ofReal_mul_eLpNorm_dyadic_le_kMethodENorm θ (q := 1) one_ne_zero
          (KMethodSpace.toSumₗ u)
        rw [← KMethodSpace.ofReal_norm u, eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top,
          ENNReal.toReal_one, div_one, ENNReal.rpow_one, inv_one, Real.rpow_one,
          show (∑' m : ℤ, ‖a m‖ₑ ^ (1 : ℝ)) = ENNReal.ofReal (∑' m : ℤ, a m) by
            rw [ENNReal.ofReal_tsum_of_nonneg ha0 ha_sum]
            exact tsum_congr fun m ↦ by rw [ENNReal.rpow_one, Real.eNorm_of_nonneg (ha0 m)],
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)] at hdy
        exact ((le_inv_mul_iff₀ (by positivity)).2 hdy).trans_eq
          (by rw [mul_inv, ← Real.rpow_neg two_pos.le, neg_neg, mul_assoc])
      have hjv (m : ℤ) : ‖j (v m)‖ ≤ 4 * M * a m := by
        refine (hb ((2 : ℝ) ^ (m : ℝ)) (by positivity) (v m)).trans ?_
        rw [← Real.rpow_mul two_pos.le, mul_comm (m : ℝ) (-θ)]; exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hv_le m) (by positivity)) hM).trans_eq (by ring)
      have hsn := (ha_sum.mul_left (4 * M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hjv
      refine ⟨∑' m : ℤ, j (v m), ?_, (norm_tsum_le_tsum_norm hsn).trans <|
        (hsn.tsum_le_tsum hjv (ha_sum.mul_left (4 * M))).trans <| tsum_mul_left.le.trans <|
          (mul_le_mul_of_nonneg_left ha_le (by positivity)).trans_eq (by simp only [K]; ring)⟩
      have hmap := hsn.of_norm.hasSum.mapL ι; simp_rw [hj] at hmap; rw [KMethodSpace.toSum_apply]
      exact hmap.unique ((isJRep_iff C).1 hv_rep)
    choose f hf_eq hf_norm using hex
    exact ⟨hinj, LinearMap.mkContinuous
      { toFun := f
        map_add' _ _ := hinj (by rw [map_add, hf_eq, hf_eq, hf_eq, map_add])
        map_smul' _ _ := hinj (by rw [map_smul, hf_eq, hf_eq, map_smul, RingHom.id_apply]) }
      K hf_norm, hf_eq⟩
  · set j : C.inter →L[𝕜] X := Φ.comp (KMethodSpace.ofInter θ 1 hθ)
    refine ⟨hinj, j.toLinearMap, ‖Φ‖ * (kMethodConst θ 1).toReal, fun u ↦ by simp [j, hΦ],
      mul_nonneg (norm_nonneg Φ) ENNReal.toReal_nonneg, fun _ ht u ↦
        (Φ.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left
          (KMethodSpace.norm_ofInter_le_jFunctional hθ ht u) (norm_nonneg Φ)).trans_eq (by ring)⟩
end ExtremalCharacterizations
section ClassWitnesses
/-- Non-tautology witness for `IsIntermediateSpace` on `refl ℝ (ℝ × ℝ)`. -/
theorem not_isIntermediateSpace_inl_refl : ¬ (refl ℝ (ℝ × ℝ)).IsIntermediateSpace
      ((refl ℝ (ℝ × ℝ)).fstToSum.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) := fun ⟨_, j, hj⟩ ↦ by
  have heq := congrArg (refl ℝ (ℝ × ℝ)).sumSpaceEmbed (hj ⟨((0, 1), (0, 1)), by simp⟩)
  simp only [ContinuousLinearMap.comp_apply, sumSpaceEmbed_fstToSum, refl_embed₀,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, interFst_apply] at heq
  exact zero_ne_one (congrArg Prod.snd heq)

/-- Non-tautology witness for `IsClassCK` on `weightedLp ℝ ℝ 2 2 0 1` at `θ = 1 / 2`. -/
theorem not_isClassCK_fstToSum_weightedLp :
    ¬ (weightedLp ℝ ℝ 2 2 0 1).IsClassCK (1 / 2) (weightedLp ℝ ℝ 2 2 0 1).fstToSum := by
  rw [isClassCK_iff_exists_toKMethodSpaceTop]; rintro ⟨_, Φ, hΦ⟩
  set e := weightedLpKMethodEquiv (𝕜 := ℝ) (A := ℝ) (q₀ := 2) (q₁ := 2) (q := ∞) zero_ne_one
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  set f := e.toContinuousLinearMap.comp Φ; set m : ℕ := ⌊‖f‖⌋₊ + 1
  set ek : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (2 * m) (1 : ℝ)
  have hcoord : f ek (2 * m) = (2 : ℝ) ^ m := by
    have h0 : (weightedLp ℝ ℝ 2 2 0 1).sumSpaceEmbed ((weightedLp ℝ ℝ 2 2 0 1).fstToSum ek)
        (2 * m) = 1 := by simp [ek]
    change e (Φ ek) (2 * m) = _
    rw [weightedLpKMethodEquiv_apply zero_ne_one _ (Φ ek) (2 * m), ← KMethodSpace.toSum_apply, hΦ,
      h0, smul_eq_mul, mul_one, RCLike.ofReal_real_eq_id, id_eq,
      show ((1 - 1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1) * (2 * m : ℕ) = (m : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hle : (2 : ℝ) ^ m ≤ ‖f‖ := by
    have h1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero (f ek) (2 * m)).trans (f.le_opNorm ek)
    rwa [hcoord, Real.norm_of_nonneg (by positivity), show ‖ek‖ = 1 by simp [ek], mul_one] at h1
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := mod_cast Nat.lt_two_pow_self
  have hfm : ‖f‖ < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one ‖f‖
  linarith

/-- Non-tautology witness for `IsClassCJ` on `weightedLp ℝ ℝ 2 2 0 1` at `θ = 1 / 2`. -/
theorem not_isClassCJ_sndToSum_weightedLp :
    ¬ (weightedLp ℝ ℝ 2 2 0 1).IsClassCJ (1 / 2) (weightedLp ℝ ℝ 2 2 0 1).sndToSum := by
  rw [isClassCJ_iff_exists_ofKMethodSpaceOne (by norm_num)]; rintro ⟨_, Φ, hΦ⟩
  set e := weightedLpKMethodEquiv (𝕜 := ℝ) (A := ℝ) (q₀ := 2) (q₁ := 2) (q := 1) zero_ne_one
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  set f := Φ.comp e.symm.toContinuousLinearMap; set m : ℕ := ⌊‖f‖⌋₊ + 1
  set ek : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 (2 * m) (1 : ℝ)
  have hcoord : f ek (2 * m) = (2 : ℝ) ^ m := by
    have hs := congr_fun (congrArg (weightedLp ℝ ℝ 2 2 0 1).sumSpaceEmbed (hΦ (e.symm ek))) (2 * m)
    have h1 (x : lp (fun _ : ℕ ↦ ℝ) 2) : (weightedLp ℝ ℝ 2 2 0 1).embed₁ x (2 * m) =
          ((2 : ℝ) ^ ((2 * m : ℕ) : ℝ))⁻¹ * x (2 * m) := by
      simp [one_mul]
    rw [sumSpaceEmbed_sndToSum, h1, KMethodSpace.toSum_apply,
      sumSpaceEmbed_toSumₗ_weightedLpKMethodEquiv_symm_apply zero_ne_one _ ek (2 * m)] at hs
    have hek : ek (2 * m) = 1 := by simp [ek]
    rw [hek, smul_eq_mul, mul_one, RCLike.ofReal_real_eq_id, id_eq] at hs
    have hmul := congrArg ((2 : ℝ) ^ ((2 * m : ℕ) : ℝ) * ·) hs
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos, show ((2 * m : ℕ) : ℝ) +
        -(((1 - 1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1) * (2 * m : ℕ)) = (m : ℝ) by push_cast; ring,
      Real.rpow_natCast] at hmul
    exact hmul
  have hle : (2 : ℝ) ^ m ≤ ‖f‖ := by
    have h1 := (lp.norm_apply_le_norm (by norm_num) (f ek) (2 * m)).trans (f.le_opNorm ek)
    rwa [hcoord, Real.norm_of_nonneg (by positivity), show ‖ek‖ = 1 by simp [ek], mul_one] at h1
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := mod_cast Nat.lt_two_pow_self
  have hfm : ‖f‖ < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one ‖f‖
  linarith

/-- Combined non-vacuity and non-tautology witness on `weightedLp ℝ ℝ 2 2 0 1` at `θ = 1 / 2`. -/
theorem exists_nontrivial_classC_witness : (weightedLp ℝ ℝ 2 2 0 1).IsClassC (1 / 2)
      (KMethodSpace.toSum : (weightedLp ℝ ℝ 2 2 0 1).KMethodSpace (1 / 2) 2 →L[ℝ]
        (weightedLp ℝ ℝ 2 2 0 1).SumSpace) ∧
    ¬ (weightedLp ℝ ℝ 2 2 0 1).IsClassC (1 / 2) (weightedLp ℝ ℝ 2 2 0 1).fstToSum ∧
    ¬ (weightedLp ℝ ℝ 2 2 0 1).IsClassC (1 / 2) (weightedLp ℝ ℝ 2 2 0 1).sndToSum :=
  ⟨KMethodSpace.isClassC (by norm_num),
    fun h ↦ not_isClassCK_fstToSum_weightedLp h.1, fun h ↦ not_isClassCJ_sndToSum_weightedLp h.2⟩
end ClassWitnesses
/-! ### 2. Holmstedt's Formula for the `K`-Functional of Real Interpolation Couples -/
section Holmstedt
/-- Explicit positive constant in the lower Holmstedt bound. -/
def holmstedtLowerConst (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) : ℝ :=
  (max (1 + (kMethodConst θ₀ q₀).toReal⁻¹ * ((θ₁ - θ₀) * q₁.toReal) ^ (-q₁.toReal⁻¹))
    (1 + (kMethodConst θ₁ q₁).toReal⁻¹ * ((θ₁ - θ₀) * q₀.toReal) ^ (-q₀.toReal⁻¹)))⁻¹

/-- Definitional unfolding of `holmstedtLowerConst`. -/
theorem holmstedtLowerConst_def (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) : holmstedtLowerConst θ₀ θ₁ q₀ q₁ =
    (max (1 + (kMethodConst θ₀ q₀).toReal⁻¹ * ((θ₁ - θ₀) * q₁.toReal) ^ (-q₁.toReal⁻¹))
      (1 + (kMethodConst θ₁ q₁).toReal⁻¹ * ((θ₁ - θ₀) * q₀.toReal) ^ (-q₀.toReal⁻¹)))⁻¹ := (rfl)

/-- Positivity of `holmstedtLowerConst` for `θ₀ < θ₁`. -/
theorem holmstedtLowerConst_pos {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁) (q₀ q₁ : ℝ≥0∞) :
    0 < holmstedtLowerConst θ₀ θ₁ q₀ q₁ := by
  have : 0 ≤ (θ₁ - θ₀) * q₁.toReal := mul_nonneg (sub_pos.2 hθ).le ENNReal.toReal_nonneg
  rw [holmstedtLowerConst_def]; exact inv_pos.2 (lt_of_lt_of_le (by positivity) (le_max_left _ _))

/-- Explicit positive constant in the upper Holmstedt bound. -/
def holmstedtUpperConst (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) : ℝ :=
  max (8 * (Real.log 2) ^ q₀.toReal⁻¹ * (2 : ℝ) ^ |θ₀| * jKernelSum θ₀ *
      ((Real.log 2) ^ q₀.toReal⁻¹ * ((2 : ℝ) ^ (-|θ₀|) * 2⁻¹))⁻¹)
    (8 * (Real.log 2) ^ q₁.toReal⁻¹ * (2 : ℝ) ^ |θ₁| * jKernelSum θ₁ *
      ((Real.log 2) ^ q₁.toReal⁻¹ * (2 : ℝ) ^ (-|θ₁|))⁻¹)

/-- Definitional unfolding of `holmstedtUpperConst`. -/
theorem holmstedtUpperConst_def (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) : holmstedtUpperConst θ₀ θ₁ q₀ q₁ =
    max (8 * (Real.log 2) ^ q₀.toReal⁻¹ * (2 : ℝ) ^ |θ₀| * jKernelSum θ₀ *
        ((Real.log 2) ^ q₀.toReal⁻¹ * ((2 : ℝ) ^ (-|θ₀|) * 2⁻¹))⁻¹)
      (8 * (Real.log 2) ^ q₁.toReal⁻¹ * (2 : ℝ) ^ |θ₁| * jKernelSum θ₁ *
        ((Real.log 2) ^ q₁.toReal⁻¹ * (2 : ℝ) ^ (-|θ₁|))⁻¹) := (rfl)

/-- Positivity of `holmstedtUpperConst` for `θ₀ ∈ (0, 1)`. -/
theorem holmstedtUpperConst_pos {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) :
    0 < holmstedtUpperConst θ₀ θ₁ q₀ q₁ := by
  have := Real.log_pos one_lt_two; have := jKernelSum_pos hθ₀
  rw [holmstedtUpperConst_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] (C : CompatibleCouple 𝕜 X₀ X₁ V)
/-- Compatible couple `((X₀, X₁)_{θ₀, q₀}, (X₀, X₁)_{θ₁, q₁})` inside `X₀ + X₁`. -/
def kMethodCouple (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) [T1Space V] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    CompatibleCouple 𝕜 (C.KMethodSpace θ₀ q₀) (C.KMethodSpace θ₁ q₁) C.SumSpace :=
  ⟨KMethodSpace.toSum, KMethodSpace.toSum, KMethodSpace.toSum_injective,
    KMethodSpace.toSum_injective⟩

/-- Definitional unfolding of `kMethodCouple`. -/
theorem kMethodCouple_def (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) [T1Space V] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    C.kMethodCouple θ₀ θ₁ q₀ q₁ = ⟨KMethodSpace.toSum, KMethodSpace.toSum,
      KMethodSpace.toSum_injective, KMethodSpace.toSum_injective⟩ := (rfl)

@[simp, grind =] theorem kMethodCouple_embed₀ (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) [T1Space V]
    [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    (C.kMethodCouple θ₀ θ₁ q₀ q₁).embed₀ = KMethodSpace.toSum := (rfl)

@[simp, grind =] theorem kMethodCouple_embed₁ (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) [T1Space V]
    [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    (C.kMethodCouple θ₀ θ₁ q₀ q₁).embed₁ = KMethodSpace.toSum := (rfl)

/-- Split Holmstedt functional `H(t, u)` on `X₀ + X₁`. -/
def holmstedtFunctional (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) (t : ℝ) (u : C.SumSpace) : ℝ≥0∞ :=
  eLpNorm (fun s : ℝ ↦ s ^ (-θ₀) * C.kFunctional s u) q₀ (multHaar.restrict (Ioc 0 t)) +
    ENNReal.ofReal (t ^ (θ₁ - θ₀)) *
      eLpNorm (fun s : ℝ ↦ s ^ (-θ₁) * C.kFunctional s u) q₁ (multHaar.restrict (Ici t))

/-- Definitional unfolding of `holmstedtFunctional`. -/
theorem holmstedtFunctional_def (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) (t : ℝ) (u : C.SumSpace) :
    C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t u =
      eLpNorm (fun s : ℝ ↦ s ^ (-θ₀) * C.kFunctional s u) q₀ (multHaar.restrict (Ioc 0 t)) +
        ENNReal.ofReal (t ^ (θ₁ - θ₀)) *
          eLpNorm (fun s : ℝ ↦ s ^ (-θ₁) * C.kFunctional s u) q₁ (multHaar.restrict (Ici t)) :=
  (rfl)

@[simp, grind =] theorem holmstedtFunctional_zero (θ₀ θ₁ : ℝ) (q₀ q₁ : ℝ≥0∞) (t : ℝ) :
    C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t 0 = 0 := by
  have h0 (θ : ℝ) (s : Set ℝ) :
      (fun r : ℝ ↦ r ^ (-θ) * C.kFunctional r 0) =ᵐ[multHaar.restrict s] 0 := by
    filter_upwards [ae_restrict_of_ae ae_pos_multHaar] with r hr; simp [kFunctional_zero hr.le]
  rw [holmstedtFunctional_def, eLpNorm_congr_ae (h0 θ₀ _), eLpNorm_congr_ae (h0 θ₁ _)]; simp
variable {C}
private theorem eLpNorm_rpow_Ioc_le {μ : ℝ} (hμ : 0 < μ) {q : ℝ≥0∞} (hq0 : q ≠ 0) {t : ℝ}
    (ht : 0 < t) : eLpNorm (fun s : ℝ ↦ s ^ μ) q (multHaar.restrict (Ioc 0 t)) ≤
      ENNReal.ofReal ((μ * q.toReal) ^ (-q.toReal⁻¹) * t ^ μ) := by
  have h1 : eLpNorm ((Ioc (0 : ℝ) 1).indicator (fun s : ℝ ↦ s ^ μ)) q multHaar ≤
      ENNReal.ofReal ((μ * q.toReal) ^ (-q.toReal⁻¹)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    have hpre : Real.exp ⁻¹' Ioc 0 1 = Iic 0 := by ext x; simp [Real.exp_pos]
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ s ^ μ)
        (Measure.map Real.exp (volume.restrict (Iic 0))) := by
      rw [← hpre, ← Measure.restrict_map Real.measurable_exp measurableSet_Ioc, map_volume_exp]
      exact ((continuousOn_id.rpow_const fun _ hs ↦
        Or.inl (ne_of_gt hs)).aestronglyMeasurable_multHaar).restrict
    rw [← map_volume_exp, Measure.restrict_map Real.measurable_exp measurableSet_Ioc, hpre,
      eLpNorm_map_measure hm Real.measurable_exp.aemeasurable]
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [ENNReal.toReal_top, mul_zero, inv_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
        eLpNorm_exponent_top (hm.comp_aemeasurable Real.measurable_exp.aemeasurable)]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Function.comp_apply, Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
      exact Real.rpow_le_one (Real.exp_pos x).le (Real.exp_le_one_iff.2 hx) hμ.le
    · have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (hm.comp_aemeasurable Real.measurable_exp.aemeasurable),
        show (fun x : ℝ ↦ ‖((fun s : ℝ ↦ s ^ μ) ∘ Real.exp) x‖ₑ ^ q.toReal) =
          fun x ↦ ENNReal.ofReal (Real.exp ((μ * q.toReal) * x)) by
            ext x; rw [Function.comp_apply, Real.eNorm_of_nonneg (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← Real.exp_mul, ← Real.exp_mul]
            congr 2; ring,
        lintegral_Iic_ofReal_exp_mul (mul_pos hμ hr),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), one_div]
  have hmp : MeasurePreserving (t⁻¹ * ·) multHaar multHaar :=
    ⟨measurable_const_mul t⁻¹, map_multHaar_mul_left (inv_pos.2 ht)⟩
  have hind : (Ioc 0 t).indicator (fun s : ℝ ↦ s ^ μ) =
      (t ^ μ) • (((Ioc (0 : ℝ) 1).indicator (fun s : ℝ ↦ s ^ μ)) ∘ (t⁻¹ * ·)) := by
    ext s; rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    by_cases hs : s ∈ Ioc 0 t
    · have hs1 : t⁻¹ * s ∈ Ioc 0 1 :=
        ⟨mul_pos (inv_pos.2 ht) hs.1, (inv_mul_le_iff₀ ht).2 (by simpa using hs.2)⟩
      rw [indicator_of_mem hs, indicator_of_mem hs1, Real.mul_rpow (inv_nonneg.2 ht.le) hs.1.le,
        Real.inv_rpow ht.le, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    · have hs1 : t⁻¹ * s ∉ Ioc 0 1 := fun h ↦ hs ⟨pos_of_mul_pos_right h.1 (inv_nonneg.2 ht.le),
        ((inv_mul_le_iff₀ ht).1 h.2).trans_eq (mul_one t)⟩
      rw [indicator_of_notMem hs, indicator_of_notMem hs1, mul_zero]
  have hm1 : AEStronglyMeasurable ((Ioc (0 : ℝ) 1).indicator (fun s : ℝ ↦ s ^ μ)) multHaar :=
    ((continuousOn_id.rpow_const fun _ hs ↦
      Or.inl (ne_of_gt hs)).aestronglyMeasurable_multHaar).indicator measurableSet_Ioc
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet, hind,
    eLpNorm_const_smul, eLpNorm_comp_measurePreserving hm1 hmp,
    Real.eNorm_of_nonneg (by positivity)]
  exact (mul_le_mul_right h1 _).trans_eq (by rw [mul_comm, ENNReal.ofReal_mul (by positivity)])

private theorem eLpNorm_rpow_neg_Ici_le {μ : ℝ} (hμ : 0 < μ) {q : ℝ≥0∞} (hq0 : q ≠ 0) {t : ℝ}
    (ht : 0 < t) : eLpNorm (fun s : ℝ ↦ s ^ (-μ)) q (multHaar.restrict (Ici t)) ≤
      ENNReal.ofReal ((μ * q.toReal) ^ (-q.toReal⁻¹) * t ^ (-μ)) := by
  have hmp : MeasurePreserving Inv.inv multHaar multHaar := ⟨measurable_inv, map_multHaar_inv⟩
  have hind : (Ici t).indicator (fun s : ℝ ↦ s ^ (-μ)) =
      ((Ioc 0 t⁻¹).indicator (fun s : ℝ ↦ s ^ μ)) ∘ Inv.inv := by
    ext s; rw [Function.comp_apply]
    by_cases hs : s ∈ Ici t
    · have hs1 : s⁻¹ ∈ Ioc 0 t⁻¹ := ⟨inv_pos.2 (ht.trans_le hs), inv_anti₀ ht hs⟩
      rw [indicator_of_mem hs, indicator_of_mem hs1, Real.inv_rpow (ht.trans_le hs).le,
        Real.rpow_neg (ht.trans_le hs).le]
    · have hs1 : s⁻¹ ∉ Ioc 0 t⁻¹ := fun h ↦ hs (mem_Ici.2 ((inv_le_inv₀ (inv_pos.1 h.1) ht).1 h.2))
      rw [indicator_of_notMem hs, indicator_of_notMem hs1]
  have hm1 : AEStronglyMeasurable ((Ioc 0 t⁻¹).indicator (fun s : ℝ ↦ s ^ μ)) multHaar :=
    ((continuousOn_id.rpow_const fun _ hs ↦
      Or.inl (ne_of_gt hs)).aestronglyMeasurable_multHaar).indicator measurableSet_Ioc
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet, hind,
    eLpNorm_comp_measurePreserving hm1 hmp,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
  exact (eLpNorm_rpow_Ioc_le hμ hq0 (inv_pos.2 ht)).trans_eq
    (by rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le])

private theorem eLpNorm_restrict_kFunctional_sum_le [T1Space V] {θ θ' : ℝ} {q q' : ℝ≥0∞}
    [hq : Fact (1 ≤ q)] [Fact (1 ≤ q')] {S : Set ℝ} (hSm : MeasurableSet S)
    (hSp : ∀ s ∈ S, 0 < s) (y : C.KMethodSpace θ q) (y' : C.KMethodSpace θ' q') {u : C.SumSpace}
    (hu : KMethodSpace.toSumₗ y + KMethodSpace.toSumₗ y' = u) :
    eLpNorm (fun s : ℝ ↦ s ^ (-θ) * C.kFunctional s u) q (multHaar.restrict S) ≤
      ENNReal.ofReal ‖y‖ + ENNReal.ofReal ((kMethodConst θ' q').toReal⁻¹ * ‖y'‖) *
        eLpNorm (fun s : ℝ ↦ s ^ (θ' - θ)) q (multHaar.restrict S) := by
  refine ((eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u).restrict
    (by filter_upwards [ae_restrict_mem hSm] with s hs
        have hs0 := hSp s hs; rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _)
          (kFunctional_nonneg hs0.le)), Pi.add_apply, ← mul_add, ← hu]
        exact mul_le_mul_of_nonneg_left (kFunctional_add_le hs0.le _ _)
          (Real.rpow_nonneg hs0.le _))).trans
    (eLpNorm_add_le (f := fun s ↦ s ^ (-θ) * C.kFunctional s (KMethodSpace.toSumₗ y))
      (g := fun s ↦ s ^ (-θ) * C.kFunctional s (KMethodSpace.toSumₗ y')) hq.out)).trans
    (add_le_add ((eLpNorm_restrict_le _ _ _ _).trans_eq
      ((kMethodENorm_def C θ q _).symm.trans (KMethodSpace.ofReal_norm y).symm)) ?_)
  refine (eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_neg_mul_kFunctional θ _).restrict
    (g := ((kMethodConst θ' q').toReal⁻¹ * ‖y'‖) • fun s : ℝ ↦ s ^ (θ' - θ)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hSm] with s hs
    have hs0 := hSp s hs; rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg hs0.le _) (kFunctional_nonneg hs0.le)),
      show s ^ (-θ) = s ^ (θ' - θ) * s ^ (-θ') by
        rw [← Real.rpow_add hs0]; congr 1; ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (KMethodSpace.rpow_mul_kFunctional_le_norm y' hs0)
      (Real.rpow_nonneg hs0.le _)).trans_eq (by ring)
  · rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]

/-- **Holmstedt's Formula (lower bound).** -/
theorem ofReal_holmstedtLowerConst_mul_le_kFunctional [T1Space V] {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁)
    {q₀ q₁ : ℝ≥0∞} [hq₀ : Fact (1 ≤ q₀)] [hq₁ : Fact (1 ≤ q₁)] {t : ℝ} (ht : 0 < t)
    (w : (C.kMethodCouple θ₀ θ₁ q₀ q₁).SumSpace) :
    ENNReal.ofReal (holmstedtLowerConst θ₀ θ₁ q₀ q₁) *
      C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t ((C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed w) ≤
      ENNReal.ofReal ((C.kMethodCouple θ₀ θ₁ q₀ q₁).kFunctional (t ^ (θ₁ - θ₀)) w) := by
  set μ := θ₁ - θ₀; have hμ : 0 < μ := sub_pos.2 hθ
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀.out).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁.out).ne'
  set A := max (1 + (kMethodConst θ₀ q₀).toReal⁻¹ * (μ * q₁.toReal) ^ (-q₁.toReal⁻¹))
    (1 + (kMethodConst θ₁ q₁).toReal⁻¹ * (μ * q₀.toReal) ^ (-q₀.toReal⁻¹))
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set u := (C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed w
  have hdecomp (y₀ : C.KMethodSpace θ₀ q₀) (y₁ : C.KMethodSpace θ₁ q₁)
      (hy : (C.kMethodCouple θ₀ θ₁ q₀ q₁).fstToSum y₀ +
        (C.kMethodCouple θ₀ θ₁ q₀ q₁).sndToSum y₁ = w) :
      C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t u ≤ ENNReal.ofReal (A * (‖y₀‖ + t ^ μ * ‖y₁‖)) := by
    have hu_eq : KMethodSpace.toSumₗ y₀ + KMethodSpace.toSumₗ y₁ = u := by
      simpa [u, map_add] using congrArg (C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed hy
    have htri₀ : eLpNorm (fun s : ℝ ↦ s ^ (-θ₀) * C.kFunctional s u) q₀
        (multHaar.restrict (Ioc 0 t)) ≤ ENNReal.ofReal ‖y₀‖ +
          ENNReal.ofReal ((kMethodConst θ₁ q₁).toReal⁻¹ * (μ * q₀.toReal) ^ (-q₀.toReal⁻¹) *
            (t ^ μ * ‖y₁‖)) :=
      (eLpNorm_restrict_kFunctional_sum_le measurableSet_Ioc (fun _ hs ↦ hs.1) y₀ y₁ hu_eq).trans
        (add_le_add_right ((mul_le_mul_right (eLpNorm_rpow_Ioc_le hμ hq₀0 ht) _).trans_eq
          (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)) _)
    have hb₁ := (eLpNorm_restrict_kFunctional_sum_le measurableSet_Ici (fun _ hs ↦ ht.trans_le hs)
      y₁ y₀ (add_comm (KMethodSpace.toSumₗ y₁) _ ▸ hu_eq)).trans (add_le_add_right
        ((mul_le_mul_right (by simpa only [show θ₀ - θ₁ = -μ by simp [μ]] using
          eLpNorm_rpow_neg_Ici_le hμ hq₁0 ht) _).trans_eq
          (by rw [← ENNReal.ofReal_mul (by positivity)])) _)
    have htri₁ : ENNReal.ofReal (t ^ μ) *
        eLpNorm (fun s : ℝ ↦ s ^ (-θ₁) * C.kFunctional s u) q₁ (multHaar.restrict (Ici t)) ≤
        ENNReal.ofReal ((kMethodConst θ₀ q₀).toReal⁻¹ * (μ * q₁.toReal) ^ (-q₁.toReal⁻¹) * ‖y₀‖) +
          ENNReal.ofReal (t ^ μ * ‖y₁‖) := by
      refine (mul_le_mul_right hb₁ _).trans_eq ?_
      rw [mul_add, add_comm, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 2
      have htμ : t ^ μ * t ^ (-μ) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
      linear_combination ((kMethodConst θ₀ q₀).toReal⁻¹ * (μ * q₁.toReal) ^ (-q₁.toReal⁻¹) *
        ‖y₀‖) * htμ
    rw [holmstedtFunctional_def]; refine (add_le_add htri₀ htri₁).trans ?_
    rw [← ENNReal.ofReal_add (norm_nonneg y₀) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right (le_max_left _ _ : _ ≤ A) (norm_nonneg y₀)
    have := mul_le_mul_of_nonneg_right (le_max_right _ _ : _ ≤ A)
      (mul_nonneg (Real.rpow_nonneg ht.le μ) (norm_nonneg y₁))
    linarith
  have hH_le : C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t u ≤
      ENNReal.ofReal (A * (C.kMethodCouple θ₀ θ₁ q₀ q₁).kFunctional (t ^ μ) w) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; have hε_pos : (0 : ℝ) < ε := mod_cast hε
    obtain ⟨y₀, y₁, hy, hlt⟩ := (kFunctional_lt_iff (by positivity)).1 (lt_add_of_pos_right
      ((C.kMethodCouple θ₀ θ₁ q₀ q₁).kFunctional (t ^ μ) w) (div_pos hε_pos hA_pos))
    have hle_real : A * (‖y₀‖ + t ^ μ * ‖y₁‖) ≤
        A * (C.kMethodCouple θ₀ θ₁ q₀ q₁).kFunctional (t ^ μ) w + (ε : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hlt hA_pos
      have heq : A * ((C.kMethodCouple θ₀ θ₁ q₀ q₁).kFunctional (t ^ μ) w + (ε : ℝ) / A) =
          A * (C.kMethodCouple θ₀ θ₁ q₀ q₁).kFunctional (t ^ μ) w + (ε : ℝ) := by
        rw [mul_add, mul_div_cancel₀ _ hA_pos.ne']
      linarith
    exact (hdecomp y₀ y₁ hy).trans ((ENNReal.ofReal_le_ofReal hle_real).trans_eq
      (by rw [ENNReal.ofReal_add (mul_nonneg hA_pos.le (kFunctional_nonneg (by positivity)))
        hε_pos.le, ENNReal.ofReal_coe_nnreal]))
  rw [holmstedtLowerConst_def]; exact (mul_le_mul_right hH_le _).trans_eq
    (by rw [← ENNReal.ofReal_mul (inv_nonneg.2 hA_pos.le), inv_mul_cancel_left₀ hA_pos.ne'])

private theorem ofReal_mul_eLpNorm_dyadic_restrict_le {θ δ c : ℝ} (hc : 0 < c) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) {T : Set ℝ} {P : ℤ → Prop} [DecidablePred P]
    (hsub : ∀ m, P m → Ico ((2 : ℝ) ^ ((m : ℝ) + δ)) ((2 : ℝ) ^ ((m : ℝ) + δ + 1)) ⊆ T)
    (hlo : ∀ m, P m → ∀ s ∈ Ico ((2 : ℝ) ^ ((m : ℝ) + δ)) ((2 : ℝ) ^ ((m : ℝ) + δ + 1)),
      2⁻¹ ≤ s / (2 : ℝ) ^ (m : ℝ) ∧ s / (2 : ℝ) ^ (m : ℝ) ≤ 2 ∧
        ∀ u : C.SumSpace, c * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u ≤ C.kFunctional s u)
    (u : C.SumSpace) :
    ENNReal.ofReal ((Real.log 2) ^ q.toReal⁻¹ * ((2 : ℝ) ^ (-|θ|) * c)) *
      eLpNorm (fun m : ℤ ↦ if P m then
        (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0)
        q Measure.count ≤
      eLpNorm (fun s : ℝ ↦ s ^ (-θ) * C.kFunctional s u) q (multHaar.restrict T) := by
  set S : ℤ → Set ℝ := fun m ↦ Ico ((2 : ℝ) ^ ((m : ℝ) + δ)) ((2 : ℝ) ^ ((m : ℝ) + δ + 1))
  set κ : ℝ := (2 : ℝ) ^ (-|θ|) * c
  set b : ℤ → ℝ := fun m ↦ if P m then
    (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0
  have hS_meas (m : ℤ) (hm : P m) : (multHaar.restrict T) (S m) = ENNReal.ofReal (Real.log 2) := by
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 (hsub m hm)]
    simpa only [S, one_mul, abs_one] using multHaar_Ico_mul_rpow one_le_two one_pos ((m : ℝ) + δ) 1
  have hbds (m : ℤ) (hm : P m) (s : ℝ) (hs : s ∈ S m) :
      ‖(κ • b) m‖ₑ ≤ ‖s ^ (-θ) * C.kFunctional s u‖ₑ := by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ (m : ℝ) := by positivity
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    obtain ⟨hr1, hr2, hk⟩ := hlo m hm s hs
    set r := s / (2 : ℝ) ^ (m : ℝ)
    have hr_pow : (2 : ℝ) ^ (-|θ|) ≤ r ^ (-θ) := by
      rcases le_total 0 θ with hθ | hθ
      · rw [abs_of_nonneg hθ]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hr2 (neg_nonpos.2 hθ)
      · rw [abs_of_nonpos hθ, neg_neg, show (2 : ℝ) ^ θ = (2⁻¹ : ℝ) ^ (-θ) by
          rw [Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg]]
        exact Real.rpow_le_rpow (by positivity) hr1 (neg_nonneg.2 hθ)
    simp only [Pi.smul_apply, smul_eq_mul, b, hm, ↓reduceIte]
    rw [Real.eNorm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (kFunctional_nonneg h2m.le))),
      Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (kFunctional_nonneg hs0.le)),
      show s ^ (-θ) = r ^ (-θ) * (2 : ℝ) ^ (-θ * (m : ℝ)) by
        rw [(div_mul_cancel₀ s h2m.ne').symm, Real.mul_rpow (by positivity) h2m.le,
          ← Real.rpow_mul two_pos.le, mul_comm (m : ℝ)]]
    exact ENNReal.ofReal_le_ofReal ((by simp only [κ]; ring :
      κ * ((2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) =
      ((2 : ℝ) ^ (-|θ|) * (2 : ℝ) ^ (-θ * (m : ℝ))) *
        (c * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)).le.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hr_pow (by positivity)) (hk u)
        (mul_nonneg hc.le (kFunctional_nonneg h2m.le)) (by positivity)))
  have hmain : ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ * eLpNorm (κ • b) q Measure.count ≤
      eLpNorm (fun s : ℝ ↦ s ^ (-θ) * C.kFunctional s u) q (multHaar.restrict T) := by
    have hf := (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u).restrict (s := T)
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, eLpNorm_count_top,
        eLpNorm_exponent_top hf]; refine iSup_le fun m ↦ ?_
      by_cases hm : P m
      · by_contra! hlt; exact (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
          ((hS_meas m hm) ▸ measure_mono_null (fun s hs ↦ not_lt.2 (hbds m hm s hs))
            (ae_iff.1 (ae_lt_of_essSup_lt hlt)))
      · simp [b, hm]
    · have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      have hdisj : Pairwise (Function.onFun Disjoint S) := fun m n hmn ↦ by
        simp only [Function.onFun, S, Set.Ico_disjoint_Ico]; rcases lt_or_gt_of_ne hmn with h | h
        · exact (min_le_left _ _).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
            (by have : (m : ℝ) + 1 ≤ n := mod_cast Int.add_one_le_iff.2 h; linarith)).trans
            (le_max_right _ _))
        · exact (min_le_right _ _).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
            (by have : (n : ℝ) + 1 ≤ m := mod_cast Int.add_one_le_iff.2 h; linarith)).trans
            (le_max_left _ _))
      rw [eLpNorm_count_eq_tsum hq0 hq_top, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf,
        one_div, ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ← ENNReal.tsum_mul_left]
      refine ENNReal.rpow_le_rpow
        ((tsum_le_tsum fun m ↦ ?_).trans ((lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj
          _).symm.le.trans (setLIntegral_le_lintegral _ _))) (inv_nonneg.2 hr.le)
      by_cases hm : P m
      · rw [mul_comm (ENNReal.ofReal _), ← hS_meas m hm, ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ico fun s hs ↦
          ENNReal.rpow_le_rpow (hbds m hm s hs) hr.le
      · simp [b, hm, ENNReal.zero_rpow_of_pos hr]
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity : 0 ≤ κ), ← mul_assoc,
    ENNReal.ofReal_rpow_of_nonneg (Real.log_pos one_lt_two).le (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hmain

private theorem eLpNorm_dyadic_le_int_le_Ioc {θ : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) {N : ℤ} {t : ℝ}
    (hNt : (2 : ℝ) ^ (N : ℝ) ≤ t) (u : C.SumSpace) :
    ENNReal.ofReal ((Real.log 2) ^ q.toReal⁻¹ * ((2 : ℝ) ^ (-|θ|) * 2⁻¹)) *
      eLpNorm (fun m : ℤ ↦ if m ≤ N then
        (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0) q Measure.count ≤
      eLpNorm (fun s : ℝ ↦ s ^ (-θ) * C.kFunctional s u) q (multHaar.restrict (Ioc 0 t)) :=
  ofReal_mul_eLpNorm_dyadic_restrict_le (T := Ioc 0 t) (P := (· ≤ N)) (δ := -1) (by positivity) hq0
    (fun m hm s hs ↦ ⟨lt_of_lt_of_le (by positivity) hs.1,
      (hs.2.le.trans_eq (by rw [neg_add_cancel_right])).trans
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hm)).trans hNt)⟩)
    (fun m _ s hs ↦ by
      have h2m : (0 : ℝ) < (2 : ℝ) ^ (m : ℝ) := by positivity
      have hr_lo : 2⁻¹ ≤ s / (2 : ℝ) ^ (m : ℝ) := (le_div_iff₀ h2m).2
        (by simpa [Real.rpow_add two_pos, Real.rpow_neg_one, mul_comm] using hs.1)
      exact ⟨hr_lo, ((div_le_one h2m).2 (hs.2.le.trans_eq (by rw [neg_add_cancel_right]))).trans
        one_le_two, fun v ↦ (mul_le_mul_of_nonneg_right (le_min (by norm_num) hr_lo)
          (kFunctional_nonneg h2m.le)).trans
            (min_mul_kFunctional_le h2m (lt_of_lt_of_le (by positivity) hs.1).le v)⟩) u

private theorem eLpNorm_dyadic_gt_int_le_Ici {θ : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) {N : ℤ} {t : ℝ}
    (htN : t < (2 : ℝ) ^ ((N : ℝ) + 1)) (u : C.SumSpace) :
    ENNReal.ofReal ((Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ (-|θ|)) *
      eLpNorm (fun m : ℤ ↦ if N < m then
        (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0) q Measure.count ≤
      eLpNorm (fun s : ℝ ↦ s ^ (-θ) * C.kFunctional s u) q (multHaar.restrict (Ici t)) := by
  simpa only [mul_one] using ofReal_mul_eLpNorm_dyadic_restrict_le (θ := θ) (δ := 0) (c := 1)
    (T := Ici t) (P := (N < ·)) one_pos hq0
    (fun m hm s hs ↦ mem_Ici.2 (htN.le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (show (N : ℝ) + 1 ≤ (m : ℝ) from mod_cast Int.add_one_le_iff.2 hm)).trans
        (by simpa using hs.1))))
    (fun m _ s hs ↦ by
      have h2m : (0 : ℝ) < (2 : ℝ) ^ (m : ℝ) := by positivity
      have hs1 : (2 : ℝ) ^ (m : ℝ) ≤ s := by simpa using hs.1
      exact ⟨(by norm_num : (2⁻¹ : ℝ) ≤ 1).trans ((one_le_div h2m).2 hs1),
        (div_le_iff₀ h2m).2
          (by rw [mul_comm, ← Real.rpow_add_one two_pos.ne']; simpa using hs.2.le),
        fun v ↦ by simpa only [one_mul] using kFunctional_mono h2m.le hs1 v⟩) u

private theorem tendsto_kFunctional_nhdsGT_zero_of_eLpNorm_Ioc_lt_top {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {q₀ : ℝ≥0∞} (hq₀ : q₀ ≠ 0) {t : ℝ} (ht : 0 < t) {u : C.SumSpace}
    (hfin : eLpNorm (fun s : ℝ ↦ s ^ (-θ₀) * C.kFunctional s u) q₀
      (multHaar.restrict (Ioc 0 t)) < ∞) : Tendsto (fun r ↦ C.kFunctional r u) (𝓝[>] 0) (𝓝 0) := by
  set N : ℤ := ⌊Real.log t / Real.log 2⌋; have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNt : (2 : ℝ) ^ (N : ℝ) ≤ t := by
    rw [← Real.exp_log ht, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_le_exp]
    exact (le_div_iff₀ hlog).1 (Int.floor_le _)
  set E := eLpNorm (fun m : ℤ ↦ if m ≤ N then
    (2 : ℝ) ^ (-θ₀ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0) q₀ Measure.count
  have hE : E < ∞ := lt_top_iff_ne_top.2 fun htop ↦ hfin.ne <| top_le_iff.1 <| by
    have hle := eLpNorm_dyadic_le_int_le_Ioc (θ := θ₀) hq₀ hNt u
    rwa [show eLpNorm _ q₀ _ = E from rfl, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hle
  have h1 := (Real.continuousAt_rpow_const 0 θ₀ (Or.inr hθ₀.le)).tendsto.const_mul
    ((2 : ℝ) ^ θ₀ * E.toReal)
  rw [Real.zero_rpow hθ₀.ne', mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds h1)
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ kFunctional_nonneg hr.le) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) - 1))]
    with r ⟨hr, hN⟩
  set m : ℤ := ⌊Real.log r / Real.log 2⌋ + 1
  have hmN : m ≤ N := by
    have hlt : Real.log r / Real.log 2 < (N : ℝ) - 1 := (div_lt_iff₀ hlog).2 <| by
      have h := Real.log_lt_log hr hN; rw [Real.log_rpow two_pos] at h; exact h
    have : ⌊Real.log r / Real.log 2⌋ < N - 1 := by exact_mod_cast (Int.floor_le _).trans_lt hlt
    omega
  have hr_lt : r < (2 : ℝ) ^ (m : ℝ) := by
    rw [← Real.exp_log hr, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_lt_exp, Int.cast_add,
      Int.cast_one]
    exact (div_lt_iff₀ hlog).1 (Int.lt_floor_add_one _)
  have h2m_le : (2 : ℝ) ^ (m : ℝ) ≤ 2 * r := by
    have hm1 := (le_div_iff₀ hlog).1 (show (m : ℝ) - 1 ≤ Real.log r / Real.log 2 by
      simp [m, Int.floor_le])
    rw [show 2 * r = Real.exp (Real.log 2 + Real.log r) by
        rw [Real.exp_add, Real.exp_log two_pos, Real.exp_log hr],
      Real.rpow_def_of_pos two_pos, Real.exp_le_exp]; linarith
  have hc0 : 0 ≤ (2 : ℝ) ^ (-θ₀ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u :=
    mul_nonneg (by positivity) (kFunctional_nonneg (by positivity))
  have hterm : (2 : ℝ) ^ (-θ₀ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u ≤ E.toReal := by
    have he := eNorm_le_eLpNorm_count (fun k : ℤ ↦ if k ≤ N then
      (2 : ℝ) ^ (-θ₀ * (k : ℝ)) * C.kFunctional ((2 : ℝ) ^ (k : ℝ)) u else 0) m hq₀
    simp only [hmN, ↓reduceIte, Real.eNorm_of_nonneg hc0] at he
    exact (ENNReal.toReal_ofReal hc0).symm.trans_le (ENNReal.toReal_mono hE.ne he)
  calc C.kFunctional r u ≤ (2 : ℝ) ^ (θ₀ * (m : ℝ)) *
        ((2 : ℝ) ^ (-θ₀ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) :=
        (kFunctional_mono hr.le hr_lt.le u).trans_eq (by
          rw [← mul_assoc, ← Real.rpow_add two_pos, neg_mul, add_neg_cancel, Real.rpow_zero,
            one_mul])
    _ ≤ ((2 : ℝ) ^ θ₀ * E.toReal) * r ^ θ₀ := (mul_le_mul
        ((by rw [mul_comm θ₀, Real.rpow_mul two_pos.le] :
          (2 : ℝ) ^ (θ₀ * (m : ℝ)) = ((2 : ℝ) ^ (m : ℝ)) ^ θ₀).le.trans
          (Real.rpow_le_rpow (by positivity) h2m_le hθ₀.le))
        hterm hc0 (by positivity)).trans_eq (by rw [Real.mul_rpow zero_le_two hr.le]; ring)

private theorem tendsto_inv_mul_kFunctional_atTop_of_eLpNorm_Ici_lt_top {θ₁ : ℝ} (hθ₁ : θ₁ < 1)
    {q₁ : ℝ≥0∞} (hq₁ : q₁ ≠ 0) {t : ℝ} (ht : 0 < t) {u : C.SumSpace}
    (hfin : eLpNorm (fun s : ℝ ↦ s ^ (-θ₁) * C.kFunctional s u) q₁
      (multHaar.restrict (Ici t)) < ∞) :
    Tendsto (fun R ↦ R⁻¹ * C.kFunctional R u) atTop (𝓝 0) := by
  set N : ℤ := ⌊Real.log t / Real.log 2⌋; have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htN : t < (2 : ℝ) ^ ((N : ℝ) + 1) := by
    rw [← Real.exp_log ht, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_lt_exp]
    exact (div_lt_iff₀ hlog).1 (Int.lt_floor_add_one _)
  set E := eLpNorm (fun m : ℤ ↦ if N < m then
    (2 : ℝ) ^ (-θ₁ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0) q₁ Measure.count
  have hE : E < ∞ := lt_top_iff_ne_top.2 fun htop ↦ hfin.ne <| top_le_iff.1 <| by
    have hle := eLpNorm_dyadic_gt_int_le_Ici (θ := θ₁) hq₁ htN u
    rwa [show eLpNorm _ q₁ _ = E from rfl, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hle
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.2 hθ₁)).const_mul ((2 : ℝ) ^ (1 - θ₁) * E.toReal))
    ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
      mul_nonneg (inv_nonneg.2 hR.le) (kFunctional_nonneg hR.le)) ?_
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ ((N : ℝ) + 1))] with R hRN
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hRN; set m : ℤ := ⌊Real.log R / Real.log 2⌋
  have hNm : N < m := by
    have hle : (N : ℝ) + 1 ≤ Real.log R / Real.log 2 := (le_div_iff₀ hlog).2 <| by
      have h := Real.log_le_log (by positivity) hRN; rw [Real.log_rpow two_pos] at h; exact h
    exact Int.lt_of_add_one_le (Int.le_floor.2 (by exact_mod_cast hle))
  have h2m_le : (2 : ℝ) ^ (m : ℝ) ≤ R := by
    rw [← Real.exp_log hR, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_le_exp]
    exact (le_div_iff₀ hlog).1 (Int.floor_le _)
  have hR_lt : R / 2 < (2 : ℝ) ^ (m : ℝ) := (div_lt_iff₀ two_pos).2 <| by
    have hlt := (div_lt_iff₀ hlog).1 (Int.lt_floor_add_one (Real.log R / Real.log 2))
    have hexp : Real.exp (Real.log R) < Real.exp (Real.log 2 * ((m : ℝ) + 1)) :=
      Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_log hR, ← Real.rpow_def_of_pos two_pos, Real.rpow_add_one two_pos.ne'] at hexp
  have hc0 : 0 ≤ (2 : ℝ) ^ (-θ₁ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u :=
    mul_nonneg (by positivity) (kFunctional_nonneg (by positivity))
  have hterm : (2 : ℝ) ^ (-θ₁ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u ≤ E.toReal := by
    have he := eNorm_le_eLpNorm_count (fun k : ℤ ↦ if N < k then
      (2 : ℝ) ^ (-θ₁ * (k : ℝ)) * C.kFunctional ((2 : ℝ) ^ (k : ℝ)) u else 0) m hq₁
    simp only [hNm, ↓reduceIte, Real.eNorm_of_nonneg hc0] at he
    exact (ENNReal.toReal_ofReal hc0).symm.trans_le (ENNReal.toReal_mono hE.ne he)
  have hmin : (2 : ℝ) ^ (m : ℝ) * R⁻¹ * C.kFunctional R u ≤
      C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u := by
    have hm := min_mul_kFunctional_le hR (show (0 : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) by positivity) u
    rwa [min_eq_right ((div_le_one hR).2 h2m_le), div_eq_mul_inv] at hm
  have hmnonneg : 0 ≤ (2 : ℝ) ^ (-θ₁ * (m : ℝ)) * ((2 : ℝ) ^ (m : ℝ) * R⁻¹ * C.kFunctional R u) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hR.le))
      (kFunctional_nonneg hR.le))
  calc R⁻¹ * C.kFunctional R u = ((2 : ℝ) ^ (m : ℝ)) ^ (-(1 - θ₁)) * ((2 : ℝ) ^ (-θ₁ * (m : ℝ)) *
        ((2 : ℝ) ^ (m : ℝ) * R⁻¹ * C.kFunctional R u)) := by
        have hp : ((2 : ℝ) ^ (m : ℝ)) ^ (-(1 - θ₁)) * (2 : ℝ) ^ (-θ₁ * (m : ℝ)) *
            (2 : ℝ) ^ (m : ℝ) = 1 := by
          rw [← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
            show (m : ℝ) * -(1 - θ₁) + -θ₁ * (m : ℝ) + (m : ℝ) = 0 by ring, Real.rpow_zero]
        linear_combination (R⁻¹ * C.kFunctional R u) * hp.symm
    _ ≤ ((2 : ℝ) ^ (1 - θ₁) * E.toReal) * R ^ (-(1 - θ₁)) := (mul_le_mul
        (Real.rpow_le_rpow_of_nonpos (half_pos hR) hR_lt.le (neg_nonpos.2 (sub_pos.2 hθ₁).le))
        ((mul_le_mul_of_nonneg_left hmin (by positivity)).trans hterm) hmnonneg
        (by positivity)).trans_eq (by
          rw [div_eq_mul_inv, Real.mul_rpow hR.le (by norm_num), Real.inv_rpow two_pos.le,
            ← Real.rpow_neg two_pos.le, neg_neg]; ring)

private theorem kMethodENorm_tsum_ite_le [CompleteSpace X₀] [CompleteSpace X₁]
    {θ θ₀ θ₁ L : ℝ} (hθ : θ ∈ Ioo 0 1) (hL : 0 < L) {q q₀ q₁ : ℝ≥0∞} [hq : Fact (1 ≤ q)]
    {u : C.SumSpace} {v : ℤ → C.inter}
    (hJ4 : ∀ m : ℤ, C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m) ≤
      4 * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) (P : ℤ → Prop) [DecidablePred P]
    {E : ℝ≥0∞} (hE : E < ∞)
    (hdy : ENNReal.ofReal L * eLpNorm (fun m : ℤ ↦ if P m then
      (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0) q Measure.count ≤ E)
    (hconst : 8 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| * jKernelSum θ * L⁻¹ ≤
      holmstedtUpperConst θ₀ θ₁ q₀ q₁) :
    Summable (fun m : ℤ ↦ C.fstToSum (C.interFst (if P m then v m else 0))) ∧
      C.kMethodENorm θ q (∑' m : ℤ, C.fstToSum (C.interFst (if P m then v m else 0))) ≤
        ENNReal.ofReal (holmstedtUpperConst θ₀ θ₁ q₀ q₁) * E := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq.out).ne'
  have hj : C.jSeqENorm θ q (fun m ↦ if P m then v m else 0) ≤ ENNReal.ofReal (4 * L⁻¹) * E := by
    have hj0 : C.jSeqENorm θ q (fun m ↦ if P m then v m else 0) ≤ ENNReal.ofReal 4 *
        eLpNorm (fun m : ℤ ↦ if P m then
          (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u else 0)
            q Measure.count := by
      rw [jSeqENorm_def, ← Real.eNorm_of_nonneg (by positivity : (0 : ℝ) ≤ 4), ← eLpNorm_const_smul]
      refine eLpNorm_mono_ae_real .of_discrete (Eventually.of_forall fun m ↦ ?_)
      by_cases hm : P m
      · simp only [hm, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (jFunctional_nonneg _))]
        exact (mul_le_mul_of_nonneg_left (hJ4 m) (by positivity)).trans_eq (by ring)
      · simp [hm]
    calc C.jSeqENorm θ q (fun m ↦ if P m then v m else 0)
        ≤ (ENNReal.ofReal 4 * (ENNReal.ofReal L)⁻¹) * (ENNReal.ofReal L * eLpNorm _ q _) := by
          rw [mul_assoc, ← mul_assoc (ENNReal.ofReal L)⁻¹,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top, one_mul]
          exact hj0
      _ ≤ ENNReal.ofReal (4 * L⁻¹) * E := by
          rw [← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right hdy _
  have hsum := (summable_norm_fstToSum_of_jSeqENorm_lt_top hθ hq0
    (hj.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE))).1.of_norm
  refine ⟨hsum, ?_⟩; have := Real.log_pos one_lt_two; have := jKernelSum_pos hθ
  refine ((kMethodENorm_le_mul_jMethodENorm hθ hq.out _).trans
    (mul_le_mul_right ((jMethodENorm_le_of_isJRep ((isJRep_iff C).2 hsum.hasSum)).trans hj)
      _)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; gcongr
  exact (by ring : 2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| * jKernelSum θ * (4 * L⁻¹) =
    8 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| * jKernelSum θ * L⁻¹).le.trans hconst

private theorem exists_kMethodCouple_decomp_of_holmstedtFunctional_lt_top
    [T1Space V] [CompleteSpace X₀] [CompleteSpace X₁]
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    {q₀ q₁ : ℝ≥0∞} [hq₀ : Fact (1 ≤ q₀)] [hq₁ : Fact (1 ≤ q₁)]
    {t : ℝ} (ht : 0 < t) {u : C.SumSpace} (hfin : C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t u < ∞) :
    ∃ (w₀ : C.KMethodSpace θ₀ q₀) (w₁ : C.KMethodSpace θ₁ q₁),
      KMethodSpace.toSum w₀ + KMethodSpace.toSum w₁ = u ∧
      ENNReal.ofReal (‖w₀‖ + t ^ (θ₁ - θ₀) * ‖w₁‖) ≤
        ENNReal.ofReal (holmstedtUpperConst θ₀ θ₁ q₀ q₁) *
          C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t u := by
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀.out).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁.out).ne'
  rw [holmstedtFunctional_def, ENNReal.add_lt_top] at hfin; have hfin₀ := hfin.1
  have hfin₁ : eLpNorm (fun s : ℝ ↦ s ^ (-θ₁) * C.kFunctional s u) q₁
      (multHaar.restrict (Ici t)) < ∞ := lt_top_iff_ne_top.2 fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)).ne'] at hfin
    exact lt_irrefl ∞ hfin.2
  obtain ⟨v, htend, hJ⟩ := exists_jFunctional_le_of_tendsto_zero
    (tendsto_kFunctional_nhdsGT_zero_of_eLpNorm_Ioc_lt_top hθ₀ hq₀0 ht hfin₀)
    (tendsto_inv_mul_kFunctional_atTop_of_eLpNorm_Ici_lt_top hθ₁ hq₁0 ht hfin₁) one_pos
  have hJ4 (m : ℤ) : C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m) ≤
      4 * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u := by
    simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using hJ m
  set N : ℤ := ⌊Real.log t / Real.log 2⌋
  have hNt : (2 : ℝ) ^ (N : ℝ) ≤ t := by
    rw [← Real.exp_log ht, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_le_exp]
    exact (le_div_iff₀ (Real.log_pos one_lt_two)).1 (Int.floor_le _)
  have htN : t < (2 : ℝ) ^ ((N : ℝ) + 1) := by
    rw [← Real.exp_log ht, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_lt_exp]
    exact (div_lt_iff₀ (Real.log_pos one_lt_two)).1 (Int.lt_floor_add_one _)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hsum₀, hk₀_le⟩ := kMethodENorm_tsum_ite_le (θ₀ := θ₀) (θ₁ := θ₁) (q₀ := q₀) (q₁ := q₁)
    ⟨hθ₀, hθ.trans hθ₁⟩ (by positivity) hJ4 (· ≤ N) hfin₀
    (eLpNorm_dyadic_le_int_le_Ioc (θ := θ₀) hq₀0 hNt u)
    (holmstedtUpperConst_def θ₀ θ₁ q₀ q₁ ▸ le_max_left _ _)
  obtain ⟨hsum₁, hk₁_le⟩ := kMethodENorm_tsum_ite_le (θ₀ := θ₀) (θ₁ := θ₁) (q₀ := q₀) (q₁ := q₁)
    ⟨hθ₀.trans hθ, hθ₁⟩ (by positivity) hJ4 (N < ·) hfin₁
    (eLpNorm_dyadic_gt_int_le_Ici (θ := θ₁) hq₁0 htN u)
    (holmstedtUpperConst_def θ₀ θ₁ q₀ q₁ ▸ le_max_right _ _)
  have hadd := hsum₀.hasSum.add hsum₁.hasSum
  rw [show (fun m : ℤ ↦ C.fstToSum (C.interFst (if m ≤ N then v m else 0)) +
    C.fstToSum (C.interFst (if N < m then v m else 0))) =
      fun m ↦ C.fstToSum (C.interFst (v m)) by
        ext m; by_cases hm : m ≤ N <;> simp [hm, not_lt.2, not_le.1]] at hadd
  have hu_sum := tendsto_nhds_unique (hadd.comp (tendsto_atTop_finset_of_monotone
    (fun m n hmn k hk ↦ Finset.mem_Icc.2
      ⟨(neg_le_neg (Int.ofNat_le.2 hmn)).trans (Finset.mem_Icc.1 hk).1,
        (Finset.mem_Icc.1 hk).2.trans (Int.ofNat_le.2 hmn)⟩)
    fun x ↦ ⟨x.natAbs, Finset.mem_Icc.2 (abs_le.1 (Int.natCast_natAbs x).symm.le)⟩)) htend
  refine ⟨KMethodSpace.mk _ (mem_kMethod_iff.2
      (hk₀_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₀))),
    KMethodSpace.mk _ (mem_kMethod_iff.2
      (hk₁_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₁))), by simpa using hu_sum,
    ?_⟩
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), KMethodSpace.ofReal_norm,
    KMethodSpace.ofReal_norm, KMethodSpace.toSumₗ_mk, KMethodSpace.toSumₗ_mk,
    holmstedtFunctional_def, mul_add]
  exact add_le_add hk₀_le ((mul_le_mul_right hk₁_le _).trans_eq (mul_left_comm _ _ _))

/-- **Holmstedt's Formula (upper bound).** -/
theorem kFunctional_kMethodCouple_le_holmstedtFunctional [T1Space V]
    [CompleteSpace X₀] [CompleteSpace X₁] {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {t : ℝ} (ht : 0 < t)
    (w : (C.kMethodCouple θ₀ θ₁ q₀ q₁).SumSpace) :
    ENNReal.ofReal ((C.kMethodCouple θ₀ θ₁ q₀ q₁).kFunctional (t ^ (θ₁ - θ₀)) w) ≤
      ENNReal.ofReal (holmstedtUpperConst θ₀ θ₁ q₀ q₁) *
        C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t ((C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed w) := by
  set u := (C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed w
  rcases eq_or_ne (C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t u) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (holmstedtUpperConst_pos ⟨hθ₀, hθ.trans hθ₁⟩ θ₁ q₀ q₁)).ne']; exact le_top
  obtain ⟨w₀, w₁, hw_eq, hw_bound⟩ := exists_kMethodCouple_decomp_of_holmstedtFunctional_lt_top
    hθ₀ hθ hθ₁ ht (lt_top_iff_ne_top.2 hfin)
  exact (ENNReal.ofReal_le_ofReal (kFunctional_le (by positivity)
    ((C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpace_ext (by simpa [u, map_add] using hw_eq)))).trans
    hw_bound

/-- **Sum-space characterization via Holmstedt's functional (`t = 1`).** -/
theorem mem_range_kMethodCouple_sumSpaceEmbed_iff [T1Space V]
    [CompleteSpace X₀] [CompleteSpace X₁] {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {u : C.SumSpace} :
    u ∈ range (C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed ↔
      C.holmstedtFunctional θ₀ θ₁ q₀ q₁ 1 u < ∞ := by
  refine ⟨fun ⟨w, hw⟩ ↦ lt_top_iff_ne_top.2 fun htop ↦ ?_, fun hfin ↦ ?_⟩
  · subst hw; have hle := ofReal_holmstedtLowerConst_mul_le_kFunctional hθ one_pos w
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (holmstedtLowerConst_pos hθ q₀ q₁)).ne'] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
  · obtain ⟨w₀, w₁, hw_eq, _⟩ := exists_kMethodCouple_decomp_of_holmstedtFunctional_lt_top
      hθ₀ hθ hθ₁ one_pos hfin
    exact ⟨(C.kMethodCouple θ₀ θ₁ q₀ q₁).fstToSum w₀ +
      (C.kMethodCouple θ₀ θ₁ q₀ q₁).sndToSum w₁, by simpa [map_add] using hw_eq⟩

/-- **Sum-space characterization via Holmstedt's functional (all `t > 0`).** -/
theorem mem_range_kMethodCouple_sumSpaceEmbed_iff_forall [T1Space V]
    [CompleteSpace X₀] [CompleteSpace X₁] {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {u : C.SumSpace} :
    u ∈ range (C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed ↔
      ∀ t > 0, C.holmstedtFunctional θ₀ θ₁ q₀ q₁ t u < ∞ := by
  refine ⟨fun ⟨w, hw⟩ t ht ↦ lt_top_iff_ne_top.2 fun htop ↦ ?_,
    fun h ↦ (mem_range_kMethodCouple_sumSpaceEmbed_iff hθ₀ hθ hθ₁).2 (h 1 one_pos)⟩
  subst hw; have hle := ofReal_holmstedtLowerConst_mul_le_kFunctional hθ ht w
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (holmstedtLowerConst_pos hθ q₀ q₁)).ne'] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
end Holmstedt
/-- Non-vacuity witness on `(ℝ, ℝ)`: `holmstedtFunctional` is strictly positive and finite at
nonzero elements of `kMethodCouple`. -/
theorem exists_holmstedtFunctional_pos_lt_top :
    ∃ u : (refl ℝ ℝ).SumSpace,
      0 < (refl ℝ ℝ).holmstedtFunctional (1 / 4) (3 / 4) 2 2 1 u ∧
      (refl ℝ ℝ).holmstedtFunctional (1 / 4) (3 / 4) 2 2 1 u < ∞ := by
  have hmem : (refl ℝ ℝ).fstToSum 1 ∈ (refl ℝ ℝ).kMethod (1 / 4) 2 := by
    rw [kMethod_refl_eq_top (by norm_num)]; exact Submodule.mem_top
  let y₀ : (refl ℝ ℝ).KMethodSpace (1 / 4) 2 := KMethodSpace.mk _ hmem
  let w := ((refl ℝ ℝ).kMethodCouple (1 / 4) (3 / 4) 2 2).fstToSum y₀
  let u := ((refl ℝ ℝ).kMethodCouple (1 / 4) (3 / 4) 2 2).sumSpaceEmbed w
  have hw0 : w ≠ 0 := fun h ↦ one_ne_zero <| (refl ℝ ℝ).fstToSum_injective <| by
    have hs : u = 0 := by simp [u, h]
    have hu1 : u = (refl ℝ ℝ).fstToSum 1 := by simp [u, w, y₀]
    exact hu1.symm.trans (hs.trans (map_zero (refl ℝ ℝ).fstToSum).symm)
  refine ⟨u, ?_, (mem_range_kMethodCouple_sumSpaceEmbed_iff (by norm_num) (by norm_num)
    (by norm_num)).1 ⟨w, rfl⟩⟩
  by_contra! hle
  have hk_le := kFunctional_kMethodCouple_le_holmstedtFunctional (C := refl ℝ ℝ)
    (q₀ := 2) (q₁ := 2) (by norm_num) (by norm_num) (by norm_num) one_pos w
  rw [nonpos_iff_eq_zero.1 hle, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hk_le
  exact hw0 ((kFunctional_eq_zero_iff (by positivity)).1
    (le_antisymm hk_le (kFunctional_nonneg (by positivity))))
end TauCeti.CompatibleCouple
