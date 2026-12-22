module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Kernel Mean Embeddings, Maximum Mean Discrepancy, and Support Functions in RKHS

This module develops the Bochner-integral kernel mean embedding, the maximum mean discrepancy
($\mathrm{MMD}$), and closed-ball support functions for real reproducing kernel Hilbert spaces
(`RKHS ℝ H X ℝ`).

## Main declarations

* `RKHS.featureMap`, `RKHS.featureMap_def`, `RKHS.featureMap_inner`, `RKHS.inner_featureMap`,
  `RKHS.norm_featureMap_sq`, `RKHS.norm_featureMap_le_sqrt`.
* `RKHS.meanEmbedding`, `RKHS.meanEmbedding_def`, `RKHS.meanEmbedding_zero`,
  `RKHS.meanEmbedding_dirac`, `RKHS.meanEmbedding_smul_measure`,
  `RKHS.meanEmbedding_add_measure`, `RKHS.inner_meanEmbedding`,
  `RKHS.integrable_featureMap_of_bounded`, `RKHS.meanEmbedding_empirical`.
* `RKHS.mmd`, `RKHS.mmd_def`, `RKHS.mmd_self`, `RKHS.mmd_comm`, `RKHS.mmd_nonneg`,
  `RKHS.mmd_triangle`, `RKHS.abs_integral_sub_le_norm_mul_mmd`,
  `RKHS.integral_sub_le_norm_mul_mmd`, `RKHS.mmd_eq_sSup_unitBall`,
  `RKHS.mmd_sq_eq_double_integral`, `RKHS.empiricalMMDSq`.
* `RKHS.supportFun`, `RKHS.supportFun_def`, `RKHS.inner_le_supportFun`,
  `RKHS.supportFun_le_iff`, `RKHS.supportFun_nonneg_of_zero_mem`, `RKHS.supportFun_add_le`,
  `RKHS.supportFun_smul_of_nonneg`, `RKHS.supportFun_closedBall`.

## References

* Yassine Nemmour, Bernhard Schölkopf, Jia-Jie Zhu, *Distributional Robustness Regularized
  Scenario Optimization with Application to Model Predictive Control*, arXiv:2110.13588 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace RKHS

section FeatureMap

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Canonical feature map `ϕ(x) = kerFun H x 1` in a real reproducing kernel Hilbert space `H`. -/
@[expose]
def featureMap (x : X) : H :=
  RKHS.kerFun H x 1

/-- Definitional equation for `RKHS.featureMap`. -/
theorem featureMap_def (x : X) : featureMap H x = RKHS.kerFun H x 1 :=
  rfl

variable {H}

/-- Reproducing property on the left: `⟪featureMap H x, h⟫_ℝ = h x`. -/
@[simp]
theorem featureMap_inner (x : X) (h : H) : ⟪featureMap H x, h⟫_ℝ = h x := by
  simp [featureMap]

/-- Reproducing property on the right: `⟪h, featureMap H x⟫_ℝ = h x`. -/
@[simp]
theorem inner_featureMap (h : H) (x : X) : ⟪h, featureMap H x⟫_ℝ = h x := by
  simp [featureMap]

/-- The inner product of two canonical feature vectors equals the scalar kernel evaluation
`RKHS.kernel H x y 1`. -/
theorem featureMap_inner_featureMap (x y : X) :
    ⟪featureMap H x, featureMap H y⟫_ℝ = RKHS.kernel H x y 1 := by
  rw [featureMap_inner, featureMap, RKHS.kerFun_apply]

/-- Squared Hilbert norm of `featureMap H x` equals the diagonal kernel value `kernel H x x 1`. -/
theorem norm_featureMap_sq (x : X) : ‖featureMap H x‖ ^ 2 = RKHS.kernel H x x 1 := by
  rw [← real_inner_self_eq_norm_sq, featureMap_inner_featureMap]

/-- If `kernel H x x 1 ≤ C`, then `‖featureMap H x‖ ≤ √C`. -/
theorem norm_featureMap_le_sqrt {x : X} {C : ℝ} (hk : RKHS.kernel H x x 1 ≤ C) :
    ‖featureMap H x‖ ≤ Real.sqrt C := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_featureMap_sq]
  exact Real.sqrt_le_sqrt hk

end FeatureMap

section MeanEmbedding

variable {X : Type*} [MeasurableSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- The Bochner-integral kernel mean embedding `μ_P = ∫ x, featureMap H x ∂P` in `H`. -/
@[expose]
def meanEmbedding (P : Measure X) : H :=
  ∫ x, featureMap H x ∂P

/-- Definitional equation for `RKHS.meanEmbedding`. -/
theorem meanEmbedding_def (P : Measure X) : meanEmbedding H P = ∫ x, featureMap H x ∂P :=
  rfl

variable {H}

/-- The kernel mean embedding of the zero measure is `0`. -/
@[simp]
theorem meanEmbedding_zero : meanEmbedding H (0 : Measure X) = 0 := by
  simp [meanEmbedding]

/-- The kernel mean embedding of a Dirac mass `δ_x` is `featureMap H x`. -/
@[simp]
theorem meanEmbedding_dirac [MeasurableSingletonClass X] (x : X) :
    meanEmbedding H (Measure.dirac x) = featureMap H x := by
  simp [meanEmbedding]

/-- Scaling a measure scales its kernel mean embedding by `c.toReal`. -/
@[simp]
theorem meanEmbedding_smul_measure (c : ℝ≥0∞) (P : Measure X) :
    meanEmbedding H (c • P) = c.toReal • meanEmbedding H P := by
  simp [meanEmbedding, integral_smul_measure]

/-- Additivity of the kernel mean embedding on integrable measures. -/
theorem meanEmbedding_add_measure {P Q : Measure X} (hP : Integrable (featureMap H) P)
    (hQ : Integrable (featureMap H) Q) :
    meanEmbedding H (P + Q) = meanEmbedding H P + meanEmbedding H Q :=
  integral_add_measure hP hQ

/-- Reproducing expectation formula: `⟪h, meanEmbedding H P⟫_ℝ = ∫ x, h x ∂P`. -/
theorem inner_meanEmbedding (h : H) {P : Measure X} (hP : Integrable (featureMap H) P) :
    ⟪h, meanEmbedding H P⟫_ℝ = ∫ x, h x ∂P := by
  have hcomm := (innerSL ℝ h).integral_comp_comm hP
  simp only [innerSL_apply_apply, inner_featureMap] at hcomm
  exact hcomm.symm

/-- Every element `h ∈ H` is `P`-integrable whenever `featureMap H` is `P`-integrable. -/
theorem integrable_coe_of_integrable_featureMap (h : H) {P : Measure X}
    (hP : Integrable (featureMap H) P) : Integrable (fun x ↦ h x) P := by
  have hinner := (innerSL ℝ h).integrable_comp hP
  simpa only [Function.comp_def, innerSL_apply_apply, inner_featureMap] using hinner

/-- If `featureMap H` is strongly measurable and the diagonal `RKHS.kernel H x x 1` is bounded
above by `C`, then `featureMap H` is Bochner integrable against any finite measure `P`. -/
theorem integrable_featureMap_of_bounded (hsm : StronglyMeasurable (featureMap H))
    {C : ℝ} (hbdd : ∀ x : X, RKHS.kernel H x x 1 ≤ C) (P : Measure X) [IsFiniteMeasure P] :
    Integrable (featureMap H) P := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨_⟩⟩
  · have hP : P = 0 := Subsingleton.elim _ _
    rw [hP]
    exact integrable_zero_measure
  · refine Integrable.of_bound hsm.aestronglyMeasurable (Real.sqrt C) ?_
    filter_upwards with x
    have hsq : ‖featureMap H x‖ ^ 2 ≤ C := by
      rw [norm_featureMap_sq]
      exact hbdd x
    exact Real.le_sqrt_of_sq_le hsq

/-- Empirical kernel mean embedding formula: for `ξ : Fin N → X`,
`meanEmbedding H (empiricalFiniteMeasure ξ) = (N : ℝ)⁻¹ • ∑ i, featureMap H (ξ i)`. -/
theorem meanEmbedding_empirical [MeasurableSingletonClass X] {N : ℕ} (ξ : Fin N → X) :
    meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) =
      ((N : ℝ)⁻¹) • ∑ i : Fin N, featureMap H (ξ i) := by
  rw [meanEmbedding_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp

end MeanEmbedding

section MMD

variable {X : Type*} [MeasurableSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- The maximum mean discrepancy `MMD(H, P, Q) = ‖meanEmbedding H P - meanEmbedding H Q‖`. -/
@[expose]
def mmd (P Q : Measure X) : ℝ :=
  ‖meanEmbedding H P - meanEmbedding H Q‖

/-- Definitional equation for `RKHS.mmd`. -/
theorem mmd_def (P Q : Measure X) : mmd H P Q = ‖meanEmbedding H P - meanEmbedding H Q‖ :=
  rfl

variable {H}

/-- `MMD(H, P, P) = 0`. -/
@[simp]
theorem mmd_self (P : Measure X) : mmd H P P = 0 := by
  simp [mmd]

/-- Symmetry of maximum mean discrepancy: `MMD(H, P, Q) = MMD(H, Q, P)`. -/
theorem mmd_comm (P Q : Measure X) : mmd H P Q = mmd H Q P := by
  simp [mmd, norm_sub_rev]

/-- Nonnegativity of maximum mean discrepancy. -/
theorem mmd_nonneg (P Q : Measure X) : 0 ≤ mmd H P Q :=
  norm_nonneg _

/-- Triangle inequality for maximum mean discrepancy. -/
theorem mmd_triangle (P Q R : Measure X) : mmd H P R ≤ mmd H P Q + mmd H Q R :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Fundamental IPM bound in an RKHS: `|∫ f dP - ∫ f dQ| ≤ ‖f‖ * MMD(H, P, Q)`. -/
theorem abs_integral_sub_le_norm_mul_mmd (f : H) {P Q : Measure X}
    (hP : Integrable (featureMap H) P) (hQ : Integrable (featureMap H) Q) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ ‖f‖ * mmd H P Q := by
  rw [← inner_meanEmbedding f hP, ← inner_meanEmbedding f hQ, ← inner_sub_right, mmd_def]
  exact abs_real_inner_le_norm f (meanEmbedding H P - meanEmbedding H Q)

/-- One-sided expectation deviation bound in an RKHS:
`∫ f dP - ∫ f dQ ≤ ‖f‖ * MMD(H, P, Q)`. -/
theorem integral_sub_le_norm_mul_mmd (f : H) {P Q : Measure X}
    (hP : Integrable (featureMap H) P) (hQ : Integrable (featureMap H) Q) :
    ∫ x, f x ∂P - ∫ x, f x ∂Q ≤ ‖f‖ * mmd H P Q :=
  (le_abs_self _).trans (abs_integral_sub_le_norm_mul_mmd f hP hQ)

/-- Variational IPM representation of MMD over the closed unit ball of `H`:
`MMD(H, P, Q) = sSup ((fun f : H ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' Metric.closedBall 0 1)`. -/
theorem mmd_eq_sSup_unitBall {P Q : Measure X} (hP : Integrable (featureMap H) P)
    (hQ : Integrable (featureMap H) Q) :
    mmd H P Q = sSup ((fun f : H ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' Metric.closedBall 0 1) := by
  have hne : ((fun f : H ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' Metric.closedBall 0 1).Nonempty :=
    ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩⟩
  have hbdd : BddAbove ((fun f : H ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' Metric.closedBall 0 1) := by
    refine ⟨mmd H P Q, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    calc |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ ‖f‖ * mmd H P Q :=
          abs_integral_sub_le_norm_mul_mmd f hP hQ
      _ ≤ 1 * mmd H P Q := mul_le_mul_of_nonneg_right hf (mmd_nonneg P Q)
      _ = mmd H P Q := one_mul _
  refine le_antisymm ?_ (csSup_le hne ?_)
  · set Δ : H := meanEmbedding H P - meanEmbedding H Q
    by_cases hΔ : Δ = 0
    · have hmmd0 : mmd H P Q = 0 := by simp [mmd_def, Δ, hΔ]
      rw [hmmd0]
      exact le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    · set u : H := ‖Δ‖⁻¹ • Δ
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΔ)]
      have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
      have hu_val : |∫ x, u x ∂P - ∫ x, u x ∂Q| = mmd H P Q := by
        rw [← inner_meanEmbedding u hP, ← inner_meanEmbedding u hQ, ← inner_sub_right]
        change |⟪u, Δ⟫_ℝ| = ‖Δ‖
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΔ), one_mul, abs_norm]
      rw [← hu_val]
      exact le_csSup hbdd ⟨u, hu_mem, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    calc |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ ‖f‖ * mmd H P Q :=
          abs_integral_sub_le_norm_mul_mmd f hP hQ
      _ ≤ 1 * mmd H P Q := mul_le_mul_of_nonneg_right hf (mmd_nonneg P Q)
      _ = mmd H P Q := one_mul _

/-- Inner product of two kernel mean embeddings as a double kernel integral:
`⟪meanEmbedding H P, meanEmbedding H Q⟫_ℝ = ∫ y, ∫ x, RKHS.kernel H x y 1 ∂P ∂Q`. -/
theorem inner_meanEmbedding_eq_double_integral {P Q : Measure X}
    (hP : Integrable (featureMap H) P) (hQ : Integrable (featureMap H) Q) :
    ⟪meanEmbedding H P, meanEmbedding H Q⟫_ℝ = ∫ y, ∫ x, RKHS.kernel H x y 1 ∂P ∂Q := by
  have hcomm := (innerSL ℝ (meanEmbedding H P)).integral_comp_comm hQ
  simp only [innerSL_apply_apply] at hcomm
  rw [meanEmbedding_def H Q, ← hcomm]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [real_inner_comm, inner_meanEmbedding (featureMap H y) hP]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [featureMap]

/-- Kernel energy identity: `MMD(H, P, Q) ^ 2` equals the double integral of the kernel against
`(P - Q) ⊗ (P - Q)`. -/
theorem mmd_sq_eq_double_integral {P Q : Measure X} (hP : Integrable (featureMap H) P)
    (hQ : Integrable (featureMap H) Q) :
    mmd H P Q ^ 2 =
      (∫ y, ∫ x, RKHS.kernel H x y 1 ∂P ∂P) - 2 * (∫ y, ∫ x, RKHS.kernel H x y 1 ∂P ∂Q) +
        ∫ y, ∫ x, RKHS.kernel H x y 1 ∂Q ∂Q := by
  rw [mmd_def, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_meanEmbedding_eq_double_integral hP hP, inner_meanEmbedding_eq_double_integral hP hQ,
    inner_meanEmbedding_eq_double_integral hQ hQ]

omit [MeasurableSpace X] in
variable (H) in
/-- Two-sample U-statistic estimator of squared MMD on `N` paired samples `ξ, η : Fin N → X`. -/
@[expose]
def empiricalMMDSq {N : ℕ} (ξ η : Fin N → X) : ℝ :=
  ((N * (N - 1) : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    (RKHS.kernel H (ξ i) (ξ j) 1 + RKHS.kernel H (η i) (η j) 1 -
      RKHS.kernel H (ξ i) (η j) 1 - RKHS.kernel H (ξ j) (η i) 1)

omit [MeasurableSpace X] in
/-- Definitional equation for `RKHS.empiricalMMDSq`. -/
theorem empiricalMMDSq_def {N : ℕ} (ξ η : Fin N → X) :
    empiricalMMDSq H ξ η =
      ((N * (N - 1) : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (RKHS.kernel H (ξ i) (ξ j) 1 + RKHS.kernel H (η i) (η j) 1 -
          RKHS.kernel H (ξ i) (η j) 1 - RKHS.kernel H (ξ j) (η i) 1) :=
  rfl

end MMD

section SupportFun

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (H) in
/-- Support function `δ*_C(h) = sSup ((fun μ ↦ ⟪h, μ⟫_ℝ) '' C)` of a subset `C ⊆ H`. -/
@[expose]
def supportFun (C : Set H) (h : H) : ℝ :=
  sSup ((fun μ ↦ ⟪h, μ⟫_ℝ) '' C)

/-- Definitional equation for `RKHS.supportFun`. -/
theorem supportFun_def (C : Set H) (h : H) :
    supportFun H C h = sSup ((fun μ ↦ ⟪h, μ⟫_ℝ) '' C) :=
  rfl

/-- Every `μ ∈ C` satisfies `⟪h, μ⟫_ℝ ≤ supportFun H C h` when the image is bounded above. -/
theorem inner_le_supportFun {C : Set H} {h : H}
    (hbdd : BddAbove ((fun μ ↦ ⟪h, μ⟫_ℝ) '' C)) {μ : H} (hμ : μ ∈ C) :
    ⟪h, μ⟫_ℝ ≤ supportFun H C h :=
  le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- On a nonempty bounded-above set `C`, `supportFun H C h ≤ c` iff `∀ μ ∈ C, ⟪h, μ⟫_ℝ ≤ c`. -/
theorem supportFun_le_iff {C : Set H} (hne : C.Nonempty) {h : H}
    (hbdd : BddAbove ((fun μ ↦ ⟪h, μ⟫_ℝ) '' C)) {c : ℝ} :
    supportFun H C h ≤ c ↔ ∀ μ ∈ C, ⟪h, μ⟫_ℝ ≤ c := by
  refine ⟨fun hle μ hμ ↦ (inner_le_supportFun hbdd hμ).trans hle, fun hall ↦ ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hall μ hμ

/-- If `0 ∈ C` and the linear image of `C` is bounded above, then `0 ≤ supportFun H C h`. -/
theorem supportFun_nonneg_of_zero_mem {C : Set H} (h0 : (0 : H) ∈ C) {h : H}
    (hbdd : BddAbove ((fun μ ↦ ⟪h, μ⟫_ℝ) '' C)) :
    0 ≤ supportFun H C h := by
  simpa using inner_le_supportFun hbdd h0

/-- Subadditivity of `supportFun` in `h`:
`supportFun H C (h₁ + h₂) ≤ supportFun H C h₁ + supportFun H C h₂`. -/
theorem supportFun_add_le {C : Set H} (hne : C.Nonempty) (h₁ h₂ : H)
    (hbdd₁ : BddAbove ((fun μ ↦ ⟪h₁, μ⟫_ℝ) '' C))
    (hbdd₂ : BddAbove ((fun μ ↦ ⟪h₂, μ⟫_ℝ) '' C)) :
    supportFun H C (h₁ + h₂) ≤ supportFun H C h₁ + supportFun H C h₂ := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [inner_add_left]
  exact add_le_add (inner_le_supportFun hbdd₁ hμ) (inner_le_supportFun hbdd₂ hμ)

/-- Positive homogeneity of `supportFun`:
for `0 ≤ t`, `supportFun H C (t • h) = t * supportFun H C h`. -/
theorem supportFun_smul_of_nonneg {C : Set H} (hne : C.Nonempty) {t : ℝ} (ht : 0 ≤ t) (h : H)
    (hbdd : BddAbove ((fun μ ↦ ⟪h, μ⟫_ℝ) '' C)) :
    supportFun H C (t • h) = t * supportFun H C h := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [supportFun_def, hne]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      dsimp only
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left (inner_le_supportFun hbdd hμ) ht
    · rw [← le_div_iff₀' ht_pos]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      dsimp only
      rw [le_div_iff₀' ht_pos, ← real_inner_smul_left]
      have hbdd_t : BddAbove ((fun μ ↦ ⟪t • h, μ⟫_ℝ) '' C) := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨t * M, ?_⟩
        rintro _ ⟨ν, hν, rfl⟩
        dsimp only
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_le_mul_of_nonneg_left (hM ⟨ν, hν, rfl⟩) ht
      exact inner_le_supportFun hbdd_t hμ

/-- Exact evaluation of the support function on a closed Hilbert ball `Metric.closedBall μ₀ ε`
for `0 ≤ ε`: `supportFun H (Metric.closedBall μ₀ ε) h = ⟪h, μ₀⟫_ℝ + ε * ‖h‖`. -/
theorem supportFun_closedBall (μ₀ h : H) {ε : ℝ} (hε : 0 ≤ ε) :
    supportFun H (Metric.closedBall μ₀ ε) h = ⟪h, μ₀⟫_ℝ + ε * ‖h‖ := by
  have hne : (Metric.closedBall μ₀ ε).Nonempty := ⟨μ₀, Metric.mem_closedBall_self hε⟩
  have hbdd : BddAbove ((fun μ ↦ ⟪h, μ⟫_ℝ) '' Metric.closedBall μ₀ ε) := by
    refine ⟨⟪h, μ₀⟫_ℝ + ε * ‖h‖, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [Metric.mem_closedBall, dist_eq_norm] at hμ
    have hsplit : ⟪h, μ⟫_ℝ = ⟪h, μ₀⟫_ℝ + ⟪h, μ - μ₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit]
    have hcs : ⟪h, μ - μ₀⟫_ℝ ≤ ε * ‖h‖ := by
      calc ⟪h, μ - μ₀⟫_ℝ ≤ ‖h‖ * ‖μ - μ₀‖ := real_inner_le_norm _ _
        _ ≤ ‖h‖ * ε := mul_le_mul_of_nonneg_left hμ (norm_nonneg _)
        _ = ε * ‖h‖ := mul_comm _ _
    linarith
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [Metric.mem_closedBall, dist_eq_norm] at hμ
    have hsplit : ⟪h, μ⟫_ℝ = ⟪h, μ₀⟫_ℝ + ⟪h, μ - μ₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit]
    have hcs : ⟪h, μ - μ₀⟫_ℝ ≤ ε * ‖h‖ := by
      calc ⟪h, μ - μ₀⟫_ℝ ≤ ‖h‖ * ‖μ - μ₀‖ := real_inner_le_norm _ _
        _ ≤ ‖h‖ * ε := mul_le_mul_of_nonneg_left hμ (norm_nonneg _)
        _ = ε * ‖h‖ := mul_comm _ _
    linarith
  · by_cases hh : h = 0
    · subst hh
      simpa using inner_le_supportFun hbdd (Metric.mem_closedBall_self hε)
    · set μ₁ : H := μ₀ + (ε * ‖h‖⁻¹) • h
      have hμ₁_mem : μ₁ ∈ Metric.closedBall μ₀ ε := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hε (inv_nonneg.mpr (norm_nonneg _))), mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh), mul_one]
      have hμ₁_val : ⟪h, μ₁⟫_ℝ = ⟪h, μ₀⟫_ℝ + ε * ‖h‖ := by
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          mul_assoc ε, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh), mul_one]
      rw [← hμ₁_val]
      exact inner_le_supportFun hbdd hμ₁_mem

end SupportFun

end RKHS
