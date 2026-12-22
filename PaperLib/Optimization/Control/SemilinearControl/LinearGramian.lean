module

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Optimization.Control.SemilinearControl.MildSolution
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.Compression

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm

/-!
# Linear Controllability Gramians, Reachability Adjoints, and Minimum-Energy Steering

Hilbert-space Gramian theory for linear evolution control systems $y'(t) = A y(t) + B u(t)$
($0 < t \le T$, $y(0) = x_0$) with bounded observation $L : X \to H$, strongly continuous semigroup
$S$ on a real Hilbert space $X$, bounded input $B : U \to X$, and controls in $L^2(0, T; U)$.
Because $S$ is only strongly continuous, $Q(t) = \int_0^t S(s) B B^* S^*(s) \, ds$ is constructed
strongly via Bochner integration of $s \mapsto S(s) B B^* S^*(s) x$, yielding
$Q_L(t) = L Q(t) L^*$.

## Main declarations

* `PaperLib.SemilinearControl.controllabilityGramian`, `PaperLib.SemilinearControl.partialGramian`,
  `PaperLib.SemilinearControl.partialGramian_eq_compression`,
  `PaperLib.SemilinearControl.inner_partialGramian_self`,
  `PaperLib.SemilinearControl.isSelfAdjoint_partialGramian`,
  `PaperLib.SemilinearControl.inner_partialGramian_mono`,
  `PaperLib.SemilinearControl.isUnit_partialGramian_iff_coercive`,
  `PaperLib.SemilinearControl.norm_ringInverse_partialGramian_le_of_coercive`,
  `PaperLib.SemilinearControl.inv_norm_ringInverse_partialGramian_le`.
* `PaperLib.SemilinearControl.linearReachMap`, `PaperLib.SemilinearControl.norm_linearReachMap_le`,
  `PaperLib.SemilinearControl.adjoint_linearReachMap_coeFn`,
  `PaperLib.SemilinearControl.linearReachMap_comp_adjoint`,
  `PaperLib.SemilinearControl.norm_adjoint_linearReachMap_sq`.
* `PaperLib.SemilinearControl.isLinearlyPartiallyExactlyControllable_tfae`,
  `PaperLib.SemilinearControl.isLinearlyPartiallyExactlyControllable_iff_coercive`,
  `PaperLib.SemilinearControl.isLinearlyPartiallyExactlyControllable_iff_isUnit`.
* `PaperLib.SemilinearControl.gramianSteeringControl`,
  `PaperLib.SemilinearControl.linearMildSolution_gramianSteeringControl`,
  `PaperLib.SemilinearControl.linearMildSolution_shifted_gramianSteeringControl`,
  `PaperLib.SemilinearControl.integral_norm_sq_gramianSteeringControl`,
  `PaperLib.SemilinearControl.integral_norm_sq_gramianSteeringControl_le`,
  `PaperLib.SemilinearControl.norm_gramianSteeringControl_le`,
  `PaperLib.SemilinearControl.gramianSteeringControl_min_energy`.
* `PaperLib.SemilinearControl.exists_coercive_partialGramian_withLp`,
  `PaperLib.SemilinearControl.exists_strictlyPositive_partialGramian_not_isUnit`.

## References

* Javad A. Asadzade, Nazim I. Mahmudov, *Approximate controllability of impulsive semilinear
  evolution equations in Hilbert spaces*, arXiv:2411.02766 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology

namespace PaperLib.SemilinearControl

/-! ### Strong-continuity, operator-chain, and positive Cauchy–Schwarz helpers -/

section Helpers

private lemma continuous_realOperator_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) {g : ℝ → X} (hg : Continuous g) :
    Continuous (fun s ↦ S.realOperator s (g s)) :=
  continuous_iff_continuousAt.mpr fun s₀ ↦ by
    obtain ⟨M, hM1, hM⟩ := exists_norm_realOperator_le_on_Icc S (max s₀ 0 + 1)
    refine ContinuousLinearMap.tendsto_apply_of_eventually_norm_le (C := M) ?_
      (S.continuous_realOperator_apply (g s₀)).continuousAt hg.continuousAt
    filter_upwards [Iio_mem_nhds (show s₀ < max s₀ 0 + 1 by linarith [le_max_left s₀ 0])] with s hs
    rcases le_total s 0 with hle | hge
    · rw [S.realOperator_of_nonpos hle]; exact ContinuousLinearMap.norm_id_le.trans hM1
    · exact hM s ⟨hge, hs.le⟩

private lemma norm_comp4_apply_le {E₁ E₂ E₃ E₄ E₅ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup E₅] [NormedSpace ℝ E₅]
    (f₁ : E₄ →L[ℝ] E₅) (f₂ : E₃ →L[ℝ] E₄) (f₃ : E₂ →L[ℝ] E₃) (f₄ : E₁ →L[ℝ] E₂) (x : E₁) :
    ‖f₁ (f₂ (f₃ (f₄ x)))‖ ≤ ‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖ * ‖x‖ := by
  have h : ‖(f₁ ∘L f₂ ∘L f₃ ∘L f₄) x‖ ≤ (‖f₁‖ * (‖f₂‖ * (‖f₃‖ * ‖f₄‖))) * ‖x‖ :=
    ((f₁ ∘L f₂ ∘L f₃ ∘L f₄).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg x)
  exact h.trans_eq (by ring)

private lemma inner_selfAdjoint_nonneg_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H} (hsa : IsSelfAdjoint Q)
    (hpos : ∀ x : H, 0 ≤ ⟪Q x, x⟫_ℝ) (x y : H) :
    ⟪Q x, y⟫_ℝ ^ 2 ≤ ⟪Q x, x⟫_ℝ * ⟪Q y, y⟫_ℝ := by
  have hsym : ⟪Q y, x⟫_ℝ = ⟪Q x, y⟫_ℝ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
  have hquad : ∀ r : ℝ, 0 ≤ ⟪Q x, x⟫_ℝ + 2 * r * ⟪Q x, y⟫_ℝ + r ^ 2 * ⟪Q y, y⟫_ℝ := fun r ↦ by
    have hr := hpos (x + r • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hsym] at hr
    linarith
  by_cases hy : ⟪Q y, y⟫_ℝ = 0
  · have hxy : ⟪Q x, y⟫_ℝ = 0 := by
      by_contra hne
      have h1 := hquad (-(⟪Q x, x⟫_ℝ + 1) / (2 * ⟪Q x, y⟫_ℝ))
      have h2 : 2 * (-(⟪Q x, x⟫_ℝ + 1) / (2 * ⟪Q x, y⟫_ℝ)) * ⟪Q x, y⟫_ℝ = -(⟪Q x, x⟫_ℝ + 1) := by
        field_simp
      rw [hy, mul_zero, add_zero, h2] at h1; linarith
    rw [hy, hxy]; simp
  · have hypos : 0 < ⟪Q y, y⟫_ℝ := lt_of_le_of_ne (hpos y) (Ne.symm hy)
    have h1 := hquad (-(⟪Q x, y⟫_ℝ / ⟪Q y, y⟫_ℝ))
    have h2 : 0 ≤ (⟪Q x, x⟫_ℝ + 2 * (-(⟪Q x, y⟫_ℝ / ⟪Q y, y⟫_ℝ)) * ⟪Q x, y⟫_ℝ +
        (-(⟪Q x, y⟫_ℝ / ⟪Q y, y⟫_ℝ)) ^ 2 * ⟪Q y, y⟫_ℝ) * ⟪Q y, y⟫_ℝ :=
      mul_nonneg h1 hypos.le
    have h3 : (⟪Q x, x⟫_ℝ + 2 * (-(⟪Q x, y⟫_ℝ / ⟪Q y, y⟫_ℝ)) * ⟪Q x, y⟫_ℝ +
        (-(⟪Q x, y⟫_ℝ / ⟪Q y, y⟫_ℝ)) ^ 2 * ⟪Q y, y⟫_ℝ) * ⟪Q y, y⟫_ℝ =
        ⟪Q x, x⟫_ℝ * ⟪Q y, y⟫_ℝ - ⟪Q x, y⟫_ℝ ^ 2 := by
      field_simp; ring
    linarith

private lemma norm_toLp_sq_eq_setIntegral {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {T : ℝ} {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ‖hu.toLp u‖ ^ 2 = ∫ s in Ioc 0 T, ‖u s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hs ↦ by
    dsimp only; rw [hs, real_inner_self_eq_norm_sq])

end Helpers

/-! ### Controllability Gramian and $L$-partial controllability Gramian -/

section Gramian

variable {X U H : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (L : X →L[ℝ] H)

private lemma integrableOn_gramianIntegrand (t : ℝ) (x : X) :
    IntegrableOn (fun s ↦ S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s x))))
      (Ioc 0 t) volume :=
  (continuous_realOperator_comp S (B.continuous.comp ((adjoint B).continuous.comp
    (S.hilbertAdjoint.continuous_realOperator_apply x)))).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

private lemma norm_gramianIntegrand_integral_le {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ M) (x : X) :
    ‖∫ s in Ioc 0 t, S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s x)))‖ ≤
      (t * M ^ 2 * ‖B‖ ^ 2) * ‖x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  calc _ ≤ ∫ s in Ioc 0 t,
          ‖S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s x)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc 0 t, (M ^ 2 * ‖B‖ ^ 2 * ‖x‖) :=
        setIntegral_mono_on (integrableOn_gramianIntegrand S B t x).norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦ by
          have hS := hM s (Ioc_subset_Icc_self hs)
          have hSadj : ‖S.hilbertAdjoint.realOperator s‖ ≤ M := by
            rw [S.hilbertAdjoint_realOperator s, LinearIsometryEquiv.norm_map]; exact hS
          have h1 := norm_comp4_apply_le (S.realOperator s) B (adjoint B)
            (S.hilbertAdjoint.realOperator s) x
          rw [LinearIsometryEquiv.norm_map] at h1
          exact h1.trans <| (by gcongr : _ ≤ M * ‖B‖ * ‖B‖ * M * ‖x‖).trans_eq (by ring)
    _ = (t * M ^ 2 * ‖B‖ ^ 2) * ‖x‖ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht]; ring

/-- The **controllability Gramian** $Q(t) \in \mathcal{L}(X)$ of `(S, B)` at time `t : ℝ`,
constructed strongly as `x ↦ ∫ s in Ioc 0 t, S(s) B B† S†(s) x` (vanishing for `t ≤ 0`). -/
def controllabilityGramian (t : ℝ) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ∫ s in Ioc 0 t, S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s x)))
      map_add' := fun x y ↦ by
        rw [← integral_add (integrableOn_gramianIntegrand S B t x)
          (integrableOn_gramianIntegrand S B t y)]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp only [map_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp only [map_smul] }
    (max t 0 * (exists_norm_realOperator_le_on_Icc S (max t 0)).choose ^ 2 * ‖B‖ ^ 2)
    (fun x ↦ by
      change ‖∫ s in Ioc 0 t,
          S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s x)))‖ ≤ _
      rcases le_total t 0 with hle | hge
      · rw [Ioc_eq_empty (not_lt.mpr hle), setIntegral_empty, norm_zero, max_eq_right hle]; simp
      · rw [max_eq_left hge]
        exact norm_gramianIntegrand_integral_le S B hge
          (exists_norm_realOperator_le_on_Icc S t).choose_spec.2 x)

/-- Set-integral defining formula for `controllabilityGramian` valid for all `t : ℝ`. -/
theorem controllabilityGramian_def (t : ℝ) (x : X) :
    controllabilityGramian S B t x =
      ∫ s in Ioc 0 t, S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s x))) := by rfl

/-- Interval-integral evaluation formula for `controllabilityGramian` at `0 ≤ t`. -/
theorem controllabilityGramian_apply {t : ℝ} (ht : 0 ≤ t) (x : X) :
    controllabilityGramian S B t x =
      ∫ s in (0 : ℝ)..t, S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s x))) := by
  rw [controllabilityGramian_def, intervalIntegral.integral_of_le ht]

/-- `controllabilityGramian` vanishes for every nonpositive time `t ≤ 0`. -/
theorem controllabilityGramian_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    controllabilityGramian S B t = 0 := by
  ext x
  rw [controllabilityGramian_def, Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty, zero_apply]

@[simp]
theorem controllabilityGramian_zero : controllabilityGramian S B 0 = 0 :=
  controllabilityGramian_of_nonpos S B le_rfl

/-- Operator norm bound for `controllabilityGramian` on `[0, t]`. -/
theorem norm_controllabilityGramian_le {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ M) :
    ‖controllabilityGramian S B t‖ ≤ t * M ^ 2 * ‖B‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    norm_gramianIntegrand_integral_le S B ht hM x

private lemma inner_controllabilityGramian_eq_setIntegral (t : ℝ) (x y : X) :
    ⟪controllabilityGramian S B t x, y⟫_ℝ = ∫ s in Ioc 0 t,
      ⟪adjoint B (S.hilbertAdjoint.realOperator s x),
        adjoint B (S.hilbertAdjoint.realOperator s y)⟫_ℝ := by
  rw [controllabilityGramian_def, real_inner_comm,
    ← integral_inner (integrableOn_gramianIntegrand S B t x)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right (S.realOperator s),
    ← S.hilbertAdjoint_realOperator s, ← ContinuousLinearMap.adjoint_inner_right B]

/-- Bilinear form identity for `controllabilityGramian` at `0 ≤ t`. -/
theorem inner_controllabilityGramian {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    ⟪controllabilityGramian S B t x, y⟫_ℝ = ∫ s in (0 : ℝ)..t,
      ⟪adjoint B (S.hilbertAdjoint.realOperator s x),
        adjoint B (S.hilbertAdjoint.realOperator s y)⟫_ℝ := by
  rw [inner_controllabilityGramian_eq_setIntegral, intervalIntegral.integral_of_le ht]

/-- Quadratic form identity for `controllabilityGramian` at `0 ≤ t`. -/
theorem inner_controllabilityGramian_self {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ⟪controllabilityGramian S B t x, x⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ‖adjoint B (S.hilbertAdjoint.realOperator s x)‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_controllabilityGramian S B ht x x

/-- `controllabilityGramian S B t` is self-adjoint for every `t : ℝ`. -/
theorem isSelfAdjoint_controllabilityGramian (t : ℝ) :
    IsSelfAdjoint (controllabilityGramian S B t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_controllabilityGramian_eq_setIntegral, real_inner_comm _ x,
      inner_controllabilityGramian_eq_setIntegral]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ real_inner_comm _ _

/-- `controllabilityGramian S B t` is positive semidefinite for every `t : ℝ`. -/
theorem inner_controllabilityGramian_nonneg (t : ℝ) (x : X) :
    0 ≤ ⟪controllabilityGramian S B t x, x⟫_ℝ := by
  rw [inner_controllabilityGramian_eq_setIntegral]
  exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ real_inner_self_nonneg

/-- Monotonicity of the controllability Gramian quadratic form in `t`. -/
theorem inner_controllabilityGramian_mono {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (x : X) :
    ⟪controllabilityGramian S B t₁ x, x⟫_ℝ ≤ ⟪controllabilityGramian S B t₂ x, x⟫_ℝ := by
  rw [inner_controllabilityGramian_eq_setIntegral, inner_controllabilityGramian_eq_setIntegral]
  have hcont : Continuous (fun s ↦ ⟪adjoint B (S.hilbertAdjoint.realOperator s x),
      adjoint B (S.hilbertAdjoint.realOperator s x)⟫_ℝ) :=
    ((adjoint B).continuous.comp (S.hilbertAdjoint.continuous_realOperator_apply x)).inner
      ((adjoint B).continuous.comp (S.hilbertAdjoint.continuous_realOperator_apply x))
  exact setIntegral_mono_set (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun _ ↦ real_inner_self_nonneg) (Ioc_subset_Ioc_right h).eventuallySubset

/-- The **$L$-partial controllability Gramian** `Q_L(t) = L ∘ Q(t) ∘ L† ∈ ℒ(H)`. -/
def partialGramian (t : ℝ) : H →L[ℝ] H := L ∘L controllabilityGramian S B t ∘L adjoint L

/-- Equational unfolding of `partialGramian`. -/
theorem partialGramian_def (t : ℝ) :
    partialGramian S B L t = L ∘L controllabilityGramian S B t ∘L adjoint L := by rfl

@[simp, grind =]
theorem partialGramian_apply (t : ℝ) (h : H) :
    partialGramian S B L t h = L (controllabilityGramian S B t (adjoint L h)) := by rfl

/-- `partialGramian` is the operator compression of `controllabilityGramian` along `L†`. -/
theorem partialGramian_eq_compression (t : ℝ) :
    partialGramian S B L t = (controllabilityGramian S B t).compression (adjoint L) := by
  rw [partialGramian_def, ContinuousLinearMap.compression_def, ContinuousLinearMap.adjoint_adjoint]

/-- `partialGramian` vanishes for nonpositive time `t ≤ 0`. -/
theorem partialGramian_of_nonpos {t : ℝ} (ht : t ≤ 0) : partialGramian S B L t = 0 := by
  rw [partialGramian_def, controllabilityGramian_of_nonpos S B ht,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

@[simp]
theorem partialGramian_zero : partialGramian S B L 0 = 0 := partialGramian_of_nonpos S B L le_rfl

@[simp]
theorem partialGramian_id (t : ℝ) :
    partialGramian S B (ContinuousLinearMap.id ℝ X) t = controllabilityGramian S B t := by
  rw [partialGramian_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]

/-- Bilinear form identity for `partialGramian` at `0 ≤ t`. -/
theorem inner_partialGramian {t : ℝ} (ht : 0 ≤ t) (h₁ h₂ : H) :
    ⟪partialGramian S B L t h₁, h₂⟫_ℝ = ∫ s in (0 : ℝ)..t,
      ⟪adjoint B (S.hilbertAdjoint.realOperator s (adjoint L h₁)),
        adjoint B (S.hilbertAdjoint.realOperator s (adjoint L h₂))⟫_ℝ := by
  rw [partialGramian_apply, ← ContinuousLinearMap.adjoint_inner_right L,
    inner_controllabilityGramian S B ht]

/-- Quadratic form identity for `partialGramian` at `0 ≤ t`. -/
theorem inner_partialGramian_self {t : ℝ} (ht : 0 ≤ t) (h : H) :
    ⟪partialGramian S B L t h, h⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ‖adjoint B (S.hilbertAdjoint.realOperator s (adjoint L h))‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_partialGramian S B L ht h h

/-- `partialGramian S B L t` is self-adjoint for every `t : ℝ`. -/
theorem isSelfAdjoint_partialGramian (t : ℝ) : IsSelfAdjoint (partialGramian S B L t) := by
  rw [partialGramian_eq_compression]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (ContinuousLinearMap.isSymmetric_compression _
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_controllabilityGramian S B t)))

/-- `partialGramian S B L t` is positive semidefinite for every `t : ℝ`. -/
theorem inner_partialGramian_nonneg (t : ℝ) (h : H) : 0 ≤ ⟪partialGramian S B L t h, h⟫_ℝ := by
  rw [partialGramian_apply, ← ContinuousLinearMap.adjoint_inner_right L]
  exact inner_controllabilityGramian_nonneg S B t _

/-- Monotonicity of the $L$-partial controllability Gramian quadratic form in `t`. -/
theorem inner_partialGramian_mono {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (v : H) :
    ⟪partialGramian S B L t₁ v, v⟫_ℝ ≤ ⟪partialGramian S B L t₂ v, v⟫_ℝ := by
  rw [partialGramian_apply, partialGramian_apply,
    ← ContinuousLinearMap.adjoint_inner_right L, ← ContinuousLinearMap.adjoint_inner_right L]
  exact inner_controllabilityGramian_mono S B h _

/-! ### Coercivity and invertibility of `partialGramian` -/

/-- A uniformly coercive $L$-partial controllability Gramian is invertible. -/
theorem isUnit_partialGramian_of_coercive {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {L : X →L[ℝ] H} {t γ : ℝ} (hγ : 0 < γ)
    (hcoer : ∀ h : H, γ * ‖h‖ ^ 2 ≤ ⟪partialGramian S B L t h, h⟫_ℝ) :
    IsUnit (partialGramian S B L t) :=
  ContinuousLinearMap.isUnit_of_coercive (partialGramian S B L t) hγ fun h ↦ by
    simpa only [RCLike.re_to_real] using hcoer h

/-- A coercivity constant `γ > 0` for `partialGramian S B L t` yields `‖Q_L(t)⁻¹‖ ≤ γ⁻¹`. -/
theorem norm_ringInverse_partialGramian_le_of_coercive {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {L : X →L[ℝ] H} {t γ : ℝ} (hγ : 0 < γ)
    (hcoer : ∀ h : H, γ * ‖h‖ ^ 2 ≤ ⟪partialGramian S B L t h, h⟫_ℝ) :
    ‖Ring.inverse (partialGramian S B L t)‖ ≤ γ⁻¹ :=
  ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hγ.le) fun h ↦
    (le_inv_mul_iff₀ hγ).mpr <| ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive
      (partialGramian S B L t) (fun z ↦ by simpa only [RCLike.re_to_real] using hcoer z) h

/-- The inverse of `partialGramian S B L t` is self-adjoint. -/
theorem isSelfAdjoint_ringInverse_partialGramian (t : ℝ) :
    IsSelfAdjoint (Ring.inverse (partialGramian S B L t)) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.ringInverse_adjoint,
    (isSelfAdjoint_partialGramian S B L t).adjoint_eq]

/-- When `partialGramian S B L t` is invertible, its inverse is positive semidefinite. -/
theorem inner_ringInverse_partialGramian_nonneg {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {L : X →L[ℝ] H} {t : ℝ} (hQ : IsUnit (partialGramian S B L t)) (h : H) :
    0 ≤ ⟪Ring.inverse (partialGramian S B L t) h, h⟫_ℝ := by
  set y := Ring.inverse (partialGramian S B L t) h
  have hy : partialGramian S B L t y = h := ContinuousLinearMap.apply_ringInverse_apply hQ h
  rw [← hy, real_inner_comm]; exact inner_partialGramian_nonneg S B L t y

/-- Sharp division-free coercivity bound for an invertible `partialGramian`. -/
theorem norm_sq_le_norm_ringInverse_mul_inner_partialGramian {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {L : X →L[ℝ] H} {t : ℝ} (hQ : IsUnit (partialGramian S B L t)) (h : H) :
    ‖h‖ ^ 2 ≤ ‖Ring.inverse (partialGramian S B L t)‖ * ⟪partialGramian S B L t h, h⟫_ℝ := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  set Q := partialGramian S B L t
  have hcs := inner_selfAdjoint_nonneg_sq_le (isSelfAdjoint_partialGramian S B L t)
    (inner_partialGramian_nonneg S B L t) (Ring.inverse Q h) h
  rw [ContinuousLinearMap.apply_ringInverse_apply hQ h, real_inner_self_eq_norm_sq] at hcs
  have hQy : ⟪h, Ring.inverse Q h⟫_ℝ ≤ ‖Ring.inverse Q‖ * ‖h‖ ^ 2 := by
    rw [real_inner_comm]
    exact (le_abs_self _).trans ((Ring.inverse Q).abs_re_inner_map_self_le_opNorm h)
  have hsq : (‖h‖ ^ 2) ^ 2 ≤ (‖Ring.inverse Q‖ * ‖h‖ ^ 2) * ⟪Q h, h⟫_ℝ :=
    hcs.trans (mul_le_mul_of_nonneg_right hQy (inner_partialGramian_nonneg S B L t h))
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hh)]

/-- On a nontrivial Hilbert space `H`, an invertible `partialGramian S B L t` satisfies
`0 < ‖Q_L(t)⁻¹‖` and sharp coercivity `‖Q_L(t)⁻¹‖⁻¹ * ‖h‖ ^ 2 ≤ ⟪Q_L(t) h, h⟫_ℝ`. -/
theorem inv_norm_ringInverse_partialGramian_le [Nontrivial H] {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {L : X →L[ℝ] H} {t : ℝ} (hQ : IsUnit (partialGramian S B L t)) :
    0 < ‖Ring.inverse (partialGramian S B L t)‖ ∧
      ∀ h : H, ‖Ring.inverse (partialGramian S B L t)‖⁻¹ * ‖h‖ ^ 2 ≤
        ⟪partialGramian S B L t h, h⟫_ℝ := by
  have hpos : 0 < ‖Ring.inverse (partialGramian S B L t)‖ := norm_pos_iff.mpr fun h0 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h1 := ContinuousLinearMap.apply_ringInverse_apply hQ x
    rw [h0, zero_apply, map_zero] at h1; exact hx h1.symm
  exact ⟨hpos, fun h ↦ (inv_mul_le_iff₀ hpos).mpr
    (norm_sq_le_norm_ringInverse_mul_inner_partialGramian hQ h)⟩

/-- Invertibility of `partialGramian S B L t` is equivalent to uniform coercivity. -/
theorem isUnit_partialGramian_iff_coercive (t : ℝ) :
    IsUnit (partialGramian S B L t) ↔
      ∃ γ > 0, ∀ h : H, γ * ‖h‖ ^ 2 ≤ ⟪partialGramian S B L t h, h⟫_ℝ := by
  refine ⟨fun hQ ↦ ?_, fun ⟨γ, hγ, hcoer⟩ ↦ isUnit_partialGramian_of_coercive hγ hcoer⟩
  by_cases h0 : ‖Ring.inverse (partialGramian S B L t)‖ = 0
  · refine ⟨1, one_pos, fun h ↦ ?_⟩
    have h1 := ContinuousLinearMap.apply_ringInverse_apply hQ h
    rw [norm_eq_zero.mp h0, zero_apply, map_zero] at h1; simp [← h1]
  · have hpos : 0 < ‖Ring.inverse (partialGramian S B L t)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact ⟨‖Ring.inverse (partialGramian S B L t)‖⁻¹, inv_pos.mpr hpos, fun h ↦
      (inv_mul_le_iff₀ hpos).mpr (norm_sq_le_norm_ringInverse_mul_inner_partialGramian hQ h)⟩

end Gramian

/-! ### Linear reachability map and its Hilbert-space adjoint -/

section ReachabilityMap

variable {X U H : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (L : X →L[ℝ] H)

private lemma integrableOn_reachIntegrand (T : ℝ) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    IntegrableOn (fun s ↦ S.realOperator (T - s) (B (u s))) (Ioc 0 T) volume := by
  rcases le_total T 0 with hle | hge
  · exact integrableOn_empty.mono_set (by rw [Ioc_eq_empty (not_lt.mpr hle)])
  · have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
    exact integrableOn_semigroup_apply S (B.integrable_comp ((Lp.memLp u).integrable one_le_two))
      ⟨hge, le_rfl⟩

private lemma setIntegral_norm_le_sqrt_mul_norm {T : ℝ} (hT : 0 ≤ T)
    (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    ∫ s in Ioc 0 T, ‖u s‖ ≤ Real.sqrt T * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 T)) := memLp_const 1
  have hu : MemLp (fun s ↦ ‖u s‖) 2 (volume.restrict (Ioc 0 T)) := (Lp.memLp u).norm
  have hinner : ∫ s in Ioc 0 T, ‖u s‖ = ⟪h1.toLp (fun _ ↦ (1 : ℝ)), hu.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((h1.coeFn_toLp.and hu.coeFn_toLp).mono fun _ ⟨h₁, h₂⟩ ↦ by
      dsimp only; rw [h₁, h₂]; dsimp only
      rw [real_inner_comm, RCLike.inner_apply, conj_trivial, one_mul])
  have hnorm1 : ‖h1.toLp (fun _ ↦ (1 : ℝ))‖ = Real.sqrt T := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_eq_setIntegral h1]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT]
  have hnorm2 : ‖hu.toLp (fun s ↦ ‖u s‖)‖ = ‖u‖ := by
    have hsq : ‖hu.toLp (fun s ↦ ‖u s‖)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_toLp_sq_eq_setIntegral hu, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (hu.toLp (fun s ↦ ‖u s‖)), norm_nonneg u]
  rw [hinner, ← hnorm1, ← hnorm2]; exact real_inner_le_norm _ _

private lemma norm_reachMap_integral_le {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ s ∈ Icc 0 T, ‖S.realOperator s‖ ≤ M) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    ‖L (∫ s in Ioc 0 T, S.realOperator (T - s) (B (u s)))‖ ≤
      (‖L‖ * M * ‖B‖ * Real.sqrt T) * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hint_bound : ‖∫ s in Ioc 0 T, S.realOperator (T - s) (B (u s))‖ ≤
      M * ‖B‖ * (Real.sqrt T * ‖u‖) :=
    calc _ ≤ ∫ s in Ioc 0 T, ‖S.realOperator (T - s) (B (u s))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 T, (M * ‖B‖) * ‖u s‖ :=
          setIntegral_mono_on (integrableOn_reachIntegrand S B T u).norm
            (((Lp.memLp u).integrable one_le_two).norm.const_mul (M * ‖B‖))
            measurableSet_Ioc fun s hs ↦ by
            have h1 := ((S.realOperator (T - s) ∘L B).le_opNorm (u s)).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (hM (T - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩) (norm_nonneg B))
              (norm_nonneg _))
      _ = (M * ‖B‖) * ∫ s in Ioc 0 T, ‖u s‖ := integral_const_mul _ _
      _ ≤ (M * ‖B‖) * (Real.sqrt T * ‖u‖) :=
          mul_le_mul_of_nonneg_left (setIntegral_norm_le_sqrt_mul_norm hT u) (by positivity)
  exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hint_bound (norm_nonneg L))).trans_eq
    (by ring)

omit [CompleteSpace X] in
private lemma setIntegral_reachIntegrand_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0)
    (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    ∫ s in Ioc 0 T, S.realOperator (T - s) (B (u s)) = 0 := by
  have hae : Ioc 0 T =ᵐ[volume] (∅ : Set ℝ) := by rw [Ioc_eq_empty (not_lt.mpr hT)]
  rw [setIntegral_congr_set hae, setIntegral_empty]

/-- The **linear reachability map** $\Phi_{L, T} : L^2(0, T; U) \to H$ sending $u$ to
$L \int_{(0, T]} S_{\mathbb{R}}(T - s) B u(s) \, ds$. -/
def linearReachMap (T : ℝ) : Lp U 2 (volume.restrict (Ioc 0 T)) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ L (∫ s in Ioc 0 T, S.realOperator (T - s) (B (u s)))
      map_add' := fun u v ↦ by
        rw [← map_add, ← integral_add (integrableOn_reachIntegrand S B T u)
          (integrableOn_reachIntegrand S B T v)]
        congr 1; exact integral_congr_ae ((Lp.coeFn_add u v).mono fun _ hs ↦ by
          dsimp only; simp only [hs, Pi.add_apply, map_add])
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← map_smul, ← integral_smul]
        congr 1; exact integral_congr_ae ((Lp.coeFn_smul r u).mono fun _ hs ↦ by
          dsimp only; simp only [hs, Pi.smul_apply, map_smul]) }
    (‖L‖ * (exists_norm_realOperator_le_on_Icc S (max T 0)).choose * ‖B‖ * Real.sqrt (max T 0))
    (fun u ↦ by
      change ‖L (∫ s in Ioc 0 T, S.realOperator (T - s) (B (u s)))‖ ≤ _
      rcases le_total T 0 with hle | hge
      · rw [setIntegral_reachIntegrand_eq_zero_of_nonpos S B hle u, map_zero, norm_zero,
          max_eq_right hle]; simp
      · rw [max_eq_left hge]
        exact norm_reachMap_integral_le S B L hge
          (exists_norm_realOperator_le_on_Icc S T).choose_spec.2 u)

/-- Set-integral defining formula for `linearReachMap` valid for all `T : ℝ`. -/
theorem linearReachMap_def (T : ℝ) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    linearReachMap S B L T u = L (∫ s in Ioc 0 T, S.realOperator (T - s) (B (u s))) := by rfl

/-- Interval-integral evaluation formula for `linearReachMap` at `0 ≤ T`. -/
theorem linearReachMap_apply {T : ℝ} (hT : 0 ≤ T) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    linearReachMap S B L T u = L (∫ s in (0 : ℝ)..T, S.realOperator (T - s) (B (u s))) := by
  rw [linearReachMap_def, intervalIntegral.integral_of_le hT]

/-- `linearReachMap` vanishes for nonpositive time `T ≤ 0`. -/
theorem linearReachMap_of_nonpos {T : ℝ} (hT : T ≤ 0) : linearReachMap S B L T = 0 := by
  ext u
  rw [linearReachMap_def, setIntegral_reachIntegrand_eq_zero_of_nonpos S B hT u,
    map_zero, zero_apply]

@[simp]
theorem linearReachMap_zero : linearReachMap S B L 0 = 0 := linearReachMap_of_nonpos S B L le_rfl

/-- Operator norm bound for `linearReachMap` on `[0, T]`. -/
theorem norm_linearReachMap_le {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ s ∈ Icc 0 T, ‖S.realOperator s‖ ≤ M) :
    ‖linearReachMap S B L T‖ ≤ ‖L‖ * M * ‖B‖ * Real.sqrt T := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    norm_reachMap_integral_le S B L hT hM u

/-- Evaluating `linearReachMap` on an `L²(0, T; U)` representative `hu.toLp u` for `0 ≤ T`. -/
theorem linearReachMap_toLp {T : ℝ} (hT : 0 ≤ T) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    linearReachMap S B L T (hu.toLp u) =
      L (∫ s in (0 : ℝ)..T, S.realOperator (T - s) (B (u s))) := by
  rw [linearReachMap_apply S B L hT, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  congr 1; exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs])

/-- Decomposition of the observed linear mild solution at `T ≥ 0` via `linearReachMap`. -/
theorem map_linearMildSolution_eq_add_linearReachMap {T : ℝ} (hT : 0 ≤ T) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    L (linearMildSolution S B x₀ u T) =
      L (S.realOperator T x₀) + linearReachMap S B L T (hu.toLp u) := by
  rw [linearMildSolution_apply, map_add, linearReachMap_toLp S B L hT hu]

variable [CompleteSpace U] [CompleteSpace H]

private lemma memLp_adjointKernel (T : ℝ) (h : H) :
    MemLp (fun s ↦ adjoint B (S.hilbertAdjoint.realOperator (T - s) (adjoint L h)))
      2 (volume.restrict (Ioc 0 T)) := by
  have hcont : Continuous
      (fun s ↦ adjoint B (S.hilbertAdjoint.realOperator (T - s) (adjoint L h))) :=
    (adjoint B).continuous.comp ((S.hilbertAdjoint.continuous_realOperator_apply (adjoint L h)).comp
      (continuous_const.sub continuous_id))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s (Ioc_subset_Icc_self hs))

private lemma adjoint_linearReachMap_eq_toLp (T : ℝ) (h : H) :
    adjoint (linearReachMap S B L T) h = (memLp_adjointKernel S B L T h).toLp _ := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, linearReachMap_def,
    ← L.integral_comp_comm (integrableOn_reachIntegrand S B T u), real_inner_comm h,
    ← integral_inner (L.integrable_comp (integrableOn_reachIntegrand S B T u)), L2.inner_def]
  refine integral_congr_ae ((memLp_adjointKernel S B L T h).coeFn_toLp.mono fun s hs ↦ ?_)
  dsimp only; rw [hs, real_inner_comm _ h]; dsimp only
  rw [← ContinuousLinearMap.adjoint_inner_right L,
    ← ContinuousLinearMap.adjoint_inner_right (S.realOperator (T - s)),
    ← S.hilbertAdjoint_realOperator (T - s), ← ContinuousLinearMap.adjoint_inner_right B]

/-- Explicit a.e. formula for the Hilbert-space adjoint of `linearReachMap S B L T`. -/
theorem adjoint_linearReachMap_coeFn (T : ℝ) (h : H) :
    (adjoint (linearReachMap S B L T) h : ℝ → U) =ᵐ[volume.restrict (Ioc 0 T)]
      fun s ↦ adjoint B (S.hilbertAdjoint.realOperator (T - s) (adjoint L h)) := by
  rw [adjoint_linearReachMap_eq_toLp S B L T h]; exact (memLp_adjointKernel S B L T h).coeFn_toLp

/-- Gramian factorization identity: `Φ_{L, T} ∘ Φ_{L, T}† = Q_L(T)` for every `T : ℝ`. -/
theorem linearReachMap_comp_adjoint (T : ℝ) :
    linearReachMap S B L T ∘L adjoint (linearReachMap S B L T) = partialGramian S B L T := by
  rcases le_total T 0 with hle | hge
  · rw [linearReachMap_of_nonpos S B L hle, partialGramian_of_nonpos S B L hle,
      ContinuousLinearMap.zero_comp]
  · ext h
    rw [ContinuousLinearMap.comp_apply, linearReachMap_apply S B L hge, partialGramian_apply,
      controllabilityGramian_apply S B hge]
    congr 1
    have hcongr : (∫ s in (0 : ℝ)..T,
          S.realOperator (T - s) (B (adjoint (linearReachMap S B L T) h s))) =
        ∫ s in (0 : ℝ)..T, S.realOperator (T - s)
          (B (adjoint B (S.hilbertAdjoint.realOperator (T - s) (adjoint L h)))) := by
      rw [intervalIntegral.integral_of_le hge, intervalIntegral.integral_of_le hge]
      exact integral_congr_ae ((adjoint_linearReachMap_coeFn S B L T h).mono fun _ hs ↦ by
        dsimp only; rw [hs])
    rw [hcongr]
    simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun r ↦ S.realOperator r (B (adjoint B (S.hilbertAdjoint.realOperator r (adjoint L h)))))
      T (a := 0) (b := T)

/-- Squared adjoint norm equals the $L$-partial Gramian quadratic form. -/
theorem norm_adjoint_linearReachMap_sq (T : ℝ) (h : H) :
    ‖adjoint (linearReachMap S B L T) h‖ ^ 2 = ⟪partialGramian S B L T h, h⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply, linearReachMap_comp_adjoint, real_inner_comm]

end ReachabilityMap

/-! ### Exact characterization of linear $L$-partial controllability and minimum-energy steering -/

section ControllabilityCharacterization

variable {X U H : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (L : X →L[ℝ] H)

/-- **Gramian Characterization of Linear $L$-Partial Exact Controllability.** For `0 ≤ T`, linear
$L$-partial exact controllability, surjectivity of `linearReachMap S B L T`, coercivity of
`partialGramian S B L T`, and bounded invertibility of `partialGramian S B L T` are equivalent. -/
theorem isLinearlyPartiallyExactlyControllable_tfae {T : ℝ} (hT : 0 ≤ T) :
    [IsLinearlyPartiallyExactlyControllable S B L T,
      Function.Surjective (linearReachMap S B L T),
      ∃ γ > 0, ∀ h : H, γ * ‖h‖ ^ 2 ≤ ⟪partialGramian S B L T h, h⟫_ℝ,
      IsUnit (partialGramian S B L T)].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [isLinearlyPartiallyExactlyControllable_iff]
    exact ⟨fun hctrl h ↦ let ⟨u, hu, hL⟩ := hctrl 0 h; ⟨hu.toLp u, by
        simpa only [map_zero, zero_add] using
          (map_linearMildSolution_eq_add_linearReachMap S B L hT 0 hu).symm.trans hL⟩,
      fun hsurj x₀ h ↦ let ⟨u, hu⟩ := hsurj (h - L (S.realOperator T x₀)); ⟨⇑u, Lp.memLp u, by
        rw [map_linearMildSolution_eq_add_linearReachMap S B L hT x₀ (Lp.memLp u),
          Lp.toLp_coeFn, hu, add_sub_cancel]⟩⟩
  tfae_have 2 ↔ 3 := by
    have hsurj_iff : Function.Surjective (linearReachMap S B L T) ↔
        (ContinuousLinearMap.id ℝ H).range ≤ (linearReachMap S B L T).range := by
      rw [LinearMap.range_eq_top.mpr Function.surjective_id, top_le_iff, LinearMap.range_eq_top]
      rfl
    rw [hsurj_iff, ContinuousLinearMap.range_le_iff_exists_adjoint_norm_le]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    refine ⟨fun ⟨c, hc, hle⟩ ↦ ?_, fun ⟨γ, hγ, hcoer⟩ ↦ ?_⟩
    · have hc1 : 0 < (c + 1) ^ 2 := sq_pos_of_pos (by linarith)
      refine ⟨((c + 1) ^ 2)⁻¹, inv_pos.mpr hc1, fun h ↦ (inv_mul_le_iff₀ hc1).mpr ?_⟩
      rw [← norm_adjoint_linearReachMap_sq S B L T h, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((hle h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) 2
    · refine ⟨(Real.sqrt γ)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _), fun h ↦ ?_⟩
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt hγ.le, norm_adjoint_linearReachMap_sq]
      exact (le_inv_mul_iff₀ hγ).mpr (hcoer h)
  tfae_have 3 ↔ 4 := (isUnit_partialGramian_iff_coercive S B L T).symm
  tfae_finish

/-- Linear $L$-partial exact controllability on `[0, T]` (`0 ≤ T`) iff `linearReachMap` is
surjective. -/
theorem isLinearlyPartiallyExactlyControllable_iff_surjective {T : ℝ} (hT : 0 ≤ T) :
    IsLinearlyPartiallyExactlyControllable S B L T ↔ Function.Surjective (linearReachMap S B L T) :=
  (isLinearlyPartiallyExactlyControllable_tfae S B L hT).out 1 2

/-- Linear $L$-partial exact controllability on `[0, T]` (`0 ≤ T`) iff `partialGramian` is
coercive. -/
theorem isLinearlyPartiallyExactlyControllable_iff_coercive {T : ℝ} (hT : 0 ≤ T) :
    IsLinearlyPartiallyExactlyControllable S B L T ↔
      ∃ γ > 0, ∀ h : H, γ * ‖h‖ ^ 2 ≤ ⟪partialGramian S B L T h, h⟫_ℝ :=
  (isLinearlyPartiallyExactlyControllable_tfae S B L hT).out 1 3

/-- Linear $L$-partial exact controllability on `[0, T]` (`0 ≤ T`) iff `partialGramian` is a
unit. -/
theorem isLinearlyPartiallyExactlyControllable_iff_isUnit {T : ℝ} (hT : 0 ≤ T) :
    IsLinearlyPartiallyExactlyControllable S B L T ↔ IsUnit (partialGramian S B L T) :=
  (isLinearlyPartiallyExactlyControllable_tfae S B L hT).out 1 4

/-- Explicit **minimum-energy Gramian steering control** on `[0, t]`:
`u(s) = B† S†(t - s) L† Q_L(t)⁻¹ (h - L (S(t) x₀))`. -/
def gramianSteeringControl (t : ℝ) (x₀ : X) (h : H) (s : ℝ) : U :=
  adjoint B (S.hilbertAdjoint.realOperator (t - s)
    (adjoint L (Ring.inverse (partialGramian S B L t) (h - L (S.realOperator t x₀)))))

/-- Function-level unfolding of `gramianSteeringControl`. -/
theorem gramianSteeringControl_def (t : ℝ) (x₀ : X) (h : H) :
    gramianSteeringControl S B L t x₀ h = fun s ↦ adjoint B (S.hilbertAdjoint.realOperator (t - s)
      (adjoint L (Ring.inverse (partialGramian S B L t) (h - L (S.realOperator t x₀))))) := by rfl

@[simp, grind =]
theorem gramianSteeringControl_apply (t : ℝ) (x₀ : X) (h : H) (s : ℝ) :
    gramianSteeringControl S B L t x₀ h s = adjoint B (S.hilbertAdjoint.realOperator (t - s)
      (adjoint L (Ring.inverse (partialGramian S B L t) (h - L (S.realOperator t x₀))))) := by rfl

/-- `gramianSteeringControl` is globally continuous on `ℝ`. -/
theorem continuous_gramianSteeringControl (t : ℝ) (x₀ : X) (h : H) :
    Continuous (gramianSteeringControl S B L t x₀ h) :=
  (adjoint B).continuous.comp
    ((S.hilbertAdjoint.continuous_realOperator_apply _).comp (continuous_const.sub continuous_id))

/-- `gramianSteeringControl` is continuous on `[0, t]`. -/
theorem continuousOn_gramianSteeringControl (t : ℝ) (x₀ : X) (h : H) :
    ContinuousOn (gramianSteeringControl S B L t x₀ h) (Icc 0 t) :=
  (continuous_gramianSteeringControl S B L t x₀ h).continuousOn

/-- `gramianSteeringControl` lies in `L²(0, t; U)`. -/
theorem memLp_gramianSteeringControl (t : ℝ) (x₀ : X) (h : H) :
    MemLp (gramianSteeringControl S B L t x₀ h) 2 (volume.restrict (Ioc 0 t)) :=
  memLp_adjointKernel S B L t _

private lemma gramianSteeringControl_toLp_eq_adjoint (t : ℝ) (x₀ : X) (h : H) :
    (memLp_gramianSteeringControl S B L t x₀ h).toLp (gramianSteeringControl S B L t x₀ h) =
      adjoint (linearReachMap S B L t)
        (Ring.inverse (partialGramian S B L t) (h - L (S.realOperator t x₀))) :=
  (adjoint_linearReachMap_eq_toLp S B L t _).symm

/-- **Exact steering identity on `[0, t]`.** Whenever `0 ≤ t` and `partialGramian S B L t` is
invertible, `gramianSteeringControl S B L t x₀ h` steers `x₀` to `L y(t) = h`. -/
theorem linearMildSolution_gramianSteeringControl {t : ℝ} (ht : 0 ≤ t)
    (hQ : IsUnit (partialGramian S B L t)) (x₀ : X) (h : H) :
    L (linearMildSolution S B x₀ (gramianSteeringControl S B L t x₀ h) t) = h := by
  rw [map_linearMildSolution_eq_add_linearReachMap S B L ht x₀
      (memLp_gramianSteeringControl S B L t x₀ h), gramianSteeringControl_toLp_eq_adjoint]
  change L (S.realOperator t x₀) + (linearReachMap S B L t ∘L adjoint (linearReachMap S B L t))
      (Ring.inverse (partialGramian S B L t) (h - L (S.realOperator t x₀))) = h
  rw [linearReachMap_comp_adjoint, ContinuousLinearMap.apply_ringInverse_apply hQ, add_sub_cancel]

/-- **Exact steering identity on a shifted interval `[τ, T]`.** Whenever `τ ≤ T` and
`partialGramian S B L (T - τ)` is invertible, the shifted Gramian control steers `y(τ) = x₀` to
`L y(T) = h`. -/
theorem linearMildSolution_shifted_gramianSteeringControl {τ T : ℝ} (hτT : τ ≤ T)
    (hQ : IsUnit (partialGramian S B L (T - τ))) (x₀ : X) (h : H) :
    L (S.realOperator (T - τ) x₀ + ∫ s in τ..T, S.realOperator (T - s)
        (B (adjoint B (S.hilbertAdjoint.realOperator (T - s)
          (adjoint L (Ring.inverse (partialGramian S B L (T - τ))
            (h - L (S.realOperator (T - τ) x₀)))))))) = h := by
  let w := Ring.inverse (partialGramian S B L (T - τ)) (h - L (S.realOperator (T - τ) x₀))
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun s ↦ S.realOperator (T - s) (B (adjoint B (S.hilbertAdjoint.realOperator (T - s)
      (adjoint L w))))) τ (a := 0) (b := T - τ)
  rw [zero_add, sub_add_cancel] at hcomp; rw [← hcomp]
  have hrew : (fun r ↦ S.realOperator (T - (r + τ)) (B (adjoint B
        (S.hilbertAdjoint.realOperator (T - (r + τ)) (adjoint L w))))) =
      fun r ↦ S.realOperator ((T - τ) - r) (B (gramianSteeringControl S B L (T - τ) x₀ h r)) := by
    ext r; rw [gramianSteeringControl_apply, show T - (r + τ) = (T - τ) - r by ring]
  rw [hrew, ← linearMildSolution_apply]
  exact linearMildSolution_gramianSteeringControl S B L (sub_nonneg.mpr hτT) hQ x₀ h

/-- **Exact $L^2$ energy identity for `gramianSteeringControl`.** -/
theorem integral_norm_sq_gramianSteeringControl {t : ℝ} (ht : 0 ≤ t)
    (hQ : IsUnit (partialGramian S B L t)) (x₀ : X) (h : H) :
    ∫ s in (0 : ℝ)..t, ‖gramianSteeringControl S B L t x₀ h s‖ ^ 2 =
      ⟪Ring.inverse (partialGramian S B L t) (h - L (S.realOperator t x₀)),
        h - L (S.realOperator t x₀)⟫_ℝ := by
  rw [intervalIntegral.integral_of_le ht,
    ← norm_toLp_sq_eq_setIntegral (memLp_gramianSteeringControl S B L t x₀ h),
    gramianSteeringControl_toLp_eq_adjoint, norm_adjoint_linearReachMap_sq,
    ContinuousLinearMap.apply_ringInverse_apply hQ, real_inner_comm]

/-- **$L^2$ energy upper bound for `gramianSteeringControl`.** -/
theorem integral_norm_sq_gramianSteeringControl_le {t : ℝ} (ht : 0 ≤ t)
    (hQ : IsUnit (partialGramian S B L t)) (x₀ : X) (h : H) :
    ∫ s in (0 : ℝ)..t, ‖gramianSteeringControl S B L t x₀ h s‖ ^ 2 ≤
      ‖Ring.inverse (partialGramian S B L t)‖ * ‖h - L (S.realOperator t x₀)‖ ^ 2 := by
  rw [integral_norm_sq_gramianSteeringControl S B L ht hQ x₀ h]
  exact (le_abs_self _).trans
    ((Ring.inverse (partialGramian S B L t)).abs_re_inner_map_self_le_opNorm _)

/-- **Pointwise ($L^\infty$) norm bound for `gramianSteeringControl` on `[0, t]`.** -/
theorem norm_gramianSteeringControl_le {t M : ℝ} (hM : ∀ r ∈ Icc 0 t, ‖S.realOperator r‖ ≤ M)
    (x₀ : X) (h : H) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖gramianSteeringControl S B L t x₀ h s‖ ≤
      ‖B‖ * M * ‖L‖ * ‖Ring.inverse (partialGramian S B L t)‖ *
        ‖h - L (S.realOperator t x₀)‖ := by
  have hS : ‖S.hilbertAdjoint.realOperator (t - s)‖ ≤ M := by
    rw [S.hilbertAdjoint_realOperator, LinearIsometryEquiv.norm_map]
    exact hM (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have h1 := norm_comp4_apply_le (adjoint B) (S.hilbertAdjoint.realOperator (t - s)) (adjoint L)
    (Ring.inverse (partialGramian S B L t)) (h - L (S.realOperator t x₀))
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h1
  exact h1.trans (by gcongr)

/-- **Minimum-energy optimality of `gramianSteeringControl`** among all steering controls in
`L²(0, t; U)`. -/
theorem gramianSteeringControl_min_energy {t : ℝ} (ht : 0 ≤ t)
    (hQ : IsUnit (partialGramian S B L t)) (x₀ : X) (h : H) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 t)))
    (hsteer : L (linearMildSolution S B x₀ u t) = h) :
    ∫ s in (0 : ℝ)..t, ‖gramianSteeringControl S B L t x₀ h s‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← norm_toLp_sq_eq_setIntegral (memLp_gramianSteeringControl S B L t x₀ h),
    ← norm_toLp_sq_eq_setIntegral hu]
  set uStar := (memLp_gramianSteeringControl S B L t x₀ h).toLp
    (gramianSteeringControl S B L t x₀ h)
  set uLp := hu.toLp u
  set w := Ring.inverse (partialGramian S B L t) (h - L (S.realOperator t x₀))
  have huStar : uStar = adjoint (linearReachMap S B L t) w :=
    gramianSteeringControl_toLp_eq_adjoint S B L t x₀ h
  have hPhi_uLp : linearReachMap S B L t uLp = h - L (S.realOperator t x₀) :=
    eq_sub_of_add_eq' ((map_linearMildSolution_eq_add_linearReachMap S B L ht x₀ hu).symm.trans
      hsteer)
  have hPhi_uStar : linearReachMap S B L t uStar = h - L (S.realOperator t x₀) := by
    rw [huStar, ← ContinuousLinearMap.comp_apply, linearReachMap_comp_adjoint,
      ContinuousLinearMap.apply_ringInverse_apply hQ]
  have horth : ⟪uStar, uLp - uStar⟫_ℝ = 0 := by
    have h1 : ⟪uStar, uLp - uStar⟫_ℝ = ⟪adjoint (linearReachMap S B L t) w, uLp - uStar⟫_ℝ := by
      rw [huStar]
    rw [h1, ContinuousLinearMap.adjoint_inner_left, map_sub, hPhi_uLp, hPhi_uStar, sub_self,
      inner_zero_right]
  have hpyth : ‖uLp‖ ^ 2 = ‖uStar‖ ^ 2 + ‖uLp - uStar‖ ^ 2 := by
    conv_lhs => rw [show uLp = uStar + (uLp - uStar) by abel]
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  linarith [sq_nonneg ‖uLp - uStar‖]

end ControllabilityCharacterization

/-! ### Concrete witnesses and sharpness of coercivity -/

section Witnesses

private lemma id_realOperator_eq' (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    (StronglyContinuousSemigroup.id E).realOperator r = ContinuousLinearMap.id ℝ E := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]

private lemma id_hilbertAdjoint_realOperator_eq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (r : ℝ) :
    (StronglyContinuousSemigroup.id E).hilbertAdjoint.realOperator r =
      ContinuousLinearMap.id ℝ E := by
  rw [StronglyContinuousSemigroup.hilbertAdjoint_realOperator, id_realOperator_eq',
    ContinuousLinearMap.adjoint_id]

/-- Concrete positive witness on `WithLp 2 (ℝ × ℝ)` with `S = id`, `B u = (u, 0)`,
`L (x₁, x₂) = x₁`, and `t = 1`. -/
theorem exists_coercive_partialGramian_withLp :
    ∃ (S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)))
      (B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)) (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
      partialGramian S B L 1 = ContinuousLinearMap.id ℝ ℝ ∧
        IsUnit (partialGramian S B L 1) ∧
        IsLinearlyPartiallyExactlyControllable S B L 1 ∧
        ∀ x₀ h s, gramianSteeringControl S B L 1 x₀ h s = h - L x₀ := by
  let S := StronglyContinuousSemigroup.id (WithLp 2 (ℝ × ℝ))
  let B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  have hBadj : adjoint B = L := by
    ext x
    have h1 := ContinuousLinearMap.adjoint_inner_right B (1 : ℝ) x
    simp only [RCLike.inner_apply, conj_trivial, mul_one] at h1
    rw [h1]; change (WithLp.ofLp x).1 * 1 + (WithLp.ofLp x).2 * 0 = (WithLp.ofLp x).1; ring
  have hLadj : adjoint L = B := by rw [← hBadj, ContinuousLinearMap.adjoint_adjoint]
  have hLB : ∀ r : ℝ, L (B r) = r := fun _ ↦ rfl
  have hQ : partialGramian S B L 1 = ContinuousLinearMap.id ℝ ℝ := by
    ext; rw [partialGramian_apply, controllabilityGramian_apply S B zero_le_one]
    simp only [S, id_realOperator_eq', id_hilbertAdjoint_realOperator_eq,
      ContinuousLinearMap.id_apply, hBadj, hLadj, hLB, intervalIntegral.integral_const, sub_zero,
      one_smul]
  have hunit : IsUnit (partialGramian S B L 1) := by
    rw [hQ, ← ContinuousLinearMap.one_def]; exact isUnit_one
  refine ⟨S, B, L, hQ, hunit,
    (isLinearlyPartiallyExactlyControllable_iff_isUnit S B L zero_le_one).mpr hunit,
    fun x₀ h s ↦ ?_⟩
  rw [gramianSteeringControl_apply, hQ, ← ContinuousLinearMap.one_def, Ring.inverse_one,
    id_realOperator_eq', id_hilbertAdjoint_realOperator_eq]
  simp only [one_apply_eq_self, ContinuousLinearMap.id_apply, hBadj, hLadj, hLB]

/-- Infinite-dimensional sharpness witness on `ℓ²(ℕ, ℝ)`: with `S = id`, `B = invSuccDiagLp`,
`L = id`, and `t = 1`, `Q_L(1)` is strictly positive yet neither invertible nor coercive, and the
system is not linearly $L$-partially exactly controllable. -/
theorem exists_strictlyPositive_partialGramian_not_isUnit :
    ∃ (S : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2))
      (B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ h : lp (fun _ : ℕ ↦ ℝ) 2, h ≠ 0 → 0 < ⟪partialGramian S B L 1 h, h⟫_ℝ) ∧
        ¬ IsUnit (partialGramian S B L 1) ∧
        ¬ IsLinearlyPartiallyExactlyControllable S B L 1 := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let S := StronglyContinuousSemigroup.id E
  let B : E →L[ℝ] E := ContinuousLinearMap.invSuccDiagLp (𝕜 := ℝ)
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have hBadj : adjoint B = B := ContinuousLinearMap.isSelfAdjoint_invSuccDiagLp.adjoint_eq
  have hquad : ∀ h : E, ⟪partialGramian S B L 1 h, h⟫_ℝ = ‖B h‖ ^ 2 := fun h ↦ by
    rw [inner_partialGramian_self S B L zero_le_one h]
    simp only [S, L, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      id_hilbertAdjoint_realOperator_eq, hBadj, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul]
  have hpos : ∀ h : E, h ≠ 0 → 0 < ⟪partialGramian S B L 1 h, h⟫_ℝ := fun h hh ↦ by
    rw [hquad]; refine sq_pos_of_pos (norm_pos_iff.mpr fun hBh ↦ hh ?_); ext n
    have hn : B h n = 0 := by rw [hBh]; rfl
    rw [ContinuousLinearMap.invSuccDiagLp_apply, mul_eq_zero] at hn
    exact hn.resolve_left (inv_ne_zero (by positivity))
  have hnotunit : ¬ IsUnit (partialGramian S B L 1) := by
    rw [isUnit_partialGramian_iff_coercive]; rintro ⟨γ, hγ, hcoer⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / γ)
    let e : E := lp.single 2 n (1 : ℝ)
    have hne : ‖e‖ = 1 := by rw [lp.norm_single zero_lt_two]; simp
    have hBe : ‖B e‖ = ((n : ℝ) + 1)⁻¹ := by
      change ‖ContinuousLinearMap.invSuccDiagLp (lp.single 2 n (1 : ℝ))‖ = _
      rw [ContinuousLinearMap.invSuccDiagLp_single, mul_one, lp.norm_single zero_lt_two,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 := hcoer e; rw [hquad, hne, hBe, one_pow, mul_one] at h1
    have hinv_le : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hlt : ((n : ℝ) + 1)⁻¹ < γ := by
      rw [inv_lt_comm₀ (by positivity) hγ]; rw [one_div] at hn; linarith
    linarith
  exact ⟨S, B, L, hpos, hnotunit,
    mt (isLinearlyPartiallyExactlyControllable_iff_isUnit S B L zero_le_one).mp hnotunit⟩

end Witnesses

end PaperLib.SemilinearControl

end
