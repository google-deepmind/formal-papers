module

public import PaperLib.Dynamics.Circle.ConjugacyRegularity
public import PaperLib.Dynamics.Circle.ExpandingConjugacyMME
public import PaperLib.Dynamics.Circle.ExpandingTransferOperator
public import PaperLib.Dynamics.Circle.SmoothExpandingMap
public import PaperLib.Dynamics.Circle.CircleC1Complex
public import PaperLib.Dynamics.Circle.VectorField

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Coboundary Splitting, Asymptotic Variance, and Log-Derivative Rigidity on the Circle

Normalized transfer-operator coboundary splitting, Green--Kubo asymptotic variance with
exponential partial-sum convergence and $O(1/n)$ Birkhoff variance convergence, and
log-derivative rigidity characterizing $C^r$ ($r \ge 2$) smooth conjugacy to linear multiplication
maps `circleMulMap` for $C^2$ expanding circle maps $f : \mathbb{S} \to \mathbb{S}$.

## Main declarations

- `Dynamics.circleCoboundaryPotential`, `Dynamics.circleCoboundaryRemainder`,
  `Dynamics.expandingTransferOp_circleCoboundaryPotential`,
  `Dynamics.expandingTransferOp_circleCoboundaryRemainder`,
  `Dynamics.integral_circleCoboundaryRemainder_mul_comp`: normalized Ruelle coboundary potential
  $w = \sum_{n = 0}^\infty K^{-(n + 1)} Q_f^{n + 1} \varphi$, exact remainder
  $\psi = (\varphi - \Pi_f \varphi) + w - w \circ f \in \ker(L_f)$, and future-orbit
  orthogonality.
- `Dynamics.circleAsymptoticVariance`, `Dynamics.circleAsymptoticVariance_eq_integral_sq`,
  `Dynamics.circleAsymptoticVariance_nonneg`, `Dynamics.circleAsymptoticVariance_eq_zero_iff`,
  `Dynamics.abs_partial_correlation_sum_sub_circleAsymptoticVariance_le`,
  `Dynamics.abs_birkhoff_variance_sub_circleAsymptoticVariance_le`,
  `Dynamics.tendsto_birkhoff_variance_circleAsymptoticVariance`: Green--Kubo asymptotic variance
  $\sigma_f^2(\varphi) = \int_{\mathbb{S}} \bar{\psi}^2\, d\mu_f \ge 0$, coboundary vanishing
  criterion, and exponential correlation-sum and $O(1/n)$ Birkhoff variance convergence.
- `Dynamics.circleLogDeriv`,
  `Dynamics.isSmoothlyConjugateCircleMap_two_of_circleLogDeriv_coboundary`,
  `Dynamics.circleAsymptoticVariance_circleLogDeriv_eq_zero_of_isSmoothlyConjugate`,
  `Dynamics.circleAsymptoticVariance_circleLogDeriv_eq_zero_iff`,
  `Dynamics.circleAsymptoticVariance_circleLogDeriv_pos`: log-derivative potential
  $\log \tilde{f}' \in C^1(\mathbb{S}^1)$ and full characterization
  $\sigma_f^2(\log f') = 0 \iff f \sim_{C^r} E_K$ for $2 \le r \le \omega$.
- `Dynamics.circleAsymptoticVariance_circleMulMap_circleLogDeriv`,
  `Dynamics.circleAsymptoticVariance_sinCosExpandingMap_pos`: linear zero-variance and analytic
  positive-variance witnesses.

## References

* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

section Helpers

private lemma circle_funext_coe {E : Type*} {g h : UnitAddCircle → E}
    (hcoe : ∀ x : ℝ, g (x : UnitAddCircle) = h (x : UnitAddCircle)) : g = h :=
  funext fun p ↦ by induction p using QuotientAddGroup.induction_on with | H x => exact hcoe x

private lemma toCircle_zero : (0 : CircleC1VectorField).toCircle = 0 :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_add (φ ψ : CircleC1VectorField) :
    (φ + ψ).toCircle = fun p ↦ φ.toCircle p + ψ.toCircle p :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_sub (φ ψ : CircleC1VectorField) :
    (φ - ψ).toCircle = fun p ↦ φ.toCircle p - ψ.toCircle p :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_smul (c : ℝ) (φ : CircleC1VectorField) :
    (c • φ).toCircle = fun p ↦ c * φ.toCircle p :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_const (c : ℝ) : (CircleC1VectorField.const c).toCircle = fun _ ↦ c :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_mul (φ ψ : CircleC1VectorField) :
    (φ.mul ψ).toCircle = fun p ↦ φ.toCircle p * ψ.toCircle p :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_circleFieldComp (ψ : CircleC1VectorField)
    {f : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) :
    (circleFieldComp ψ hf).toCircle = fun p ↦ ψ.toCircle (f p) :=
  circle_funext_coe fun x ↦ by simp

private lemma const_one_mul (ψ : CircleC1VectorField) :
    (CircleC1VectorField.const 1).mul ψ = ψ :=
  DFunLike.ext _ _ fun x ↦ by simp

private lemma const_mul_eq_smul (c : ℝ) (ψ : CircleC1VectorField) :
    (CircleC1VectorField.const c).mul ψ = c • ψ :=
  DFunLike.ext _ _ fun x ↦ by simp

private lemma integrable_circle_of_continuous (f : UnitAddCircle → UnitAddCircle)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) : Integrable g (expandingCircleMME f) :=
  have : IsProbabilityMeasure (expandingCircleMME f) := isProbabilityMeasure_expandingCircleMME f
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma integral_circle_const (f : UnitAddCircle → UnitAddCircle) (c : ℝ) :
    ∫ _ : UnitAddCircle, c ∂(expandingCircleMME f) = c := by
  have : IsProbabilityMeasure (expandingCircleMME f) := isProbabilityMeasure_expandingCircleMME f
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma abs_integral_circle_le (f : UnitAddCircle → UnitAddCircle)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ p : UnitAddCircle, |g p| ≤ C) :
    |∫ p : UnitAddCircle, g p ∂(expandingCircleMME f)| ≤ C :=
  (abs_integral_le_integral_abs (f := g)).trans
    ((integral_mono (integrable_circle_of_continuous f hg).abs
      (integrable_circle_of_continuous f (continuous_const : Continuous fun _ ↦ C))
      hbound).trans_eq (integral_circle_const f C))

private lemma integral_comp_mme {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    ∫ p : UnitAddCircle, g (f p) ∂(expandingCircleMME f) =
      ∫ p : UnitAddCircle, g p ∂(expandingCircleMME f) := by
  have hmp := measurePreserving_expandingCircleMME hf
  have hmap := MeasureTheory.integral_map (μ := expandingCircleMME f)
    hf.continuous.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  exact hmap.symm

private lemma integral_comp_iterate_mme {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k : ℕ) {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    ∫ p : UnitAddCircle, g (f^[k] p) ∂(expandingCircleMME f) =
      ∫ p : UnitAddCircle, g p ∂(expandingCircleMME f) := by
  have hmp := (measurePreserving_expandingCircleMME hf).iterate k
  have hmap := MeasureTheory.integral_map (μ := expandingCircleMME f)
    (hf.continuous.iterate k).measurable.aemeasurable hg.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  exact hmap.symm

private noncomputable def evalCLM (x : ℝ) : CircleC1VectorField →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun φ ↦ by simpa [Real.norm_eq_abs, one_mul] using φ.abs_apply_le_norm x

private noncomputable def mulIntegralCLM (f : UnitAddCircle → UnitAddCircle)
    (ψ : CircleC1VectorField) : CircleC1VectorField →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ∫ p : UnitAddCircle, η.toCircle p * ψ.toCircle p ∂(expandingCircleMME f)
      map_add' := fun η₁ η₂ ↦ by
        simp_rw [toCircle_add, add_mul]
        exact integral_add
          (integrable_circle_of_continuous f (η₁.continuous_toCircle.mul ψ.continuous_toCircle))
          (integrable_circle_of_continuous f (η₂.continuous_toCircle.mul ψ.continuous_toCircle))
      map_smul' := fun c η ↦ by
        simp_rw [toCircle_smul, mul_assoc, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul _ _ }
    ‖ψ‖ fun η ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact abs_integral_circle_le f (η.continuous_toCircle.mul ψ.continuous_toCircle) fun p ↦ by
        rw [Pi.mul_apply, abs_mul, mul_comm ‖ψ‖ ‖η‖]
        exact mul_le_mul (η.abs_toCircle_le_norm p) (ψ.abs_toCircle_le_norm p)
          (abs_nonneg _) (norm_nonneg η)

end Helpers

section CoboundarySplitting

/-- Exponential summability of the normalized spectral remainder series
$\sum_{n = 0}^{\infty} K^{-(n + 1)} Q_f^{n + 1} \varphi$ in $C^1(\mathbb{S}^1)$ for a $C^2$
expanding circle map $f$. -/
theorem summable_inv_deg_pow_smul_expandingSpectralRem {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    Summable (fun n : ℕ ↦
      ((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ) := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hinv_lt : (expandingDeg f : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let C : ℝ := 2 * Real.exp (expandingDistortionConst f) * (expandingDeg f : ℝ)⁻¹ * ‖φ‖
  refine Summable.of_norm ((summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left C
    |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  exact (norm_inv_deg_pow_smul_expandingSpectralRem_iterate_le f (n + 1) φ).trans_eq
    (by dsimp only [C]; rw [pow_succ']; ring)

/-- Normalized Ruelle coboundary potential
$w = \sum_{n = 0}^\infty K^{-(n + 1)} Q_f^{n + 1} \varphi$ in $C^1(\mathbb{S}^1)$ when $f$ is
$C^2$ expanding, and $0$ otherwise. -/
noncomputable def circleCoboundaryPotential (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : CircleC1VectorField :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦ ∑' n : ℕ,
      ((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ)
    (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.circleCoboundaryPotential`. -/
lemma circleCoboundaryPotential_def (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    circleCoboundaryPotential f φ =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun _ ↦ ∑' n : ℕ,
          ((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ)
        (fun _ ↦ 0) := by
  rw [circleCoboundaryPotential]

/-- On any map that is not $C^2$ expanding, `circleCoboundaryPotential f φ = 0`. -/
theorem circleCoboundaryPotential_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    circleCoboundaryPotential f φ = 0 := by
  rw [circleCoboundaryPotential_def, dite_eq_right_of_eq_false (eq_false hf)]

/-- Series representation of `circleCoboundaryPotential f φ` for a $C^2$ expanding circle map. -/
theorem circleCoboundaryPotential_eq_tsum {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    circleCoboundaryPotential f φ = ∑' n : ℕ,
      ((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ := by
  rw [circleCoboundaryPotential_def, dite_eq_left_of_eq_true (eq_true hf)]

/-- The coboundary potential of the zero observable vanishes identically. -/
@[simp] theorem circleCoboundaryPotential_zero (f : UnitAddCircle → UnitAddCircle) :
    circleCoboundaryPotential f 0 = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hrem (n : ℕ) : (expandingSpectralRem f)^[n + 1] 0 = 0 := by
      induction n with
      | zero => exact map_zero (expandingSpectralRem f)
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [circleCoboundaryPotential_eq_tsum hf]
    simp_rw [hrem, smul_zero, tsum_zero]
  · exact circleCoboundaryPotential_of_not_isExpandingCircleMap hf 0

/-- Pointwise series representation of `circleCoboundaryPotential f φ x` for a $C^2$ expanding
circle map. -/
theorem circleCoboundaryPotential_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) (x : ℝ) :
    circleCoboundaryPotential f φ x = ∑' n : ℕ,
      ((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) * ((expandingSpectralRem f)^[n + 1] φ x) := by
  rw [circleCoboundaryPotential_eq_tsum hf φ]
  change evalCLM x (∑' n : ℕ,
      ((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ) = _
  rw [(evalCLM x).map_tsum (summable_inv_deg_pow_smul_expandingSpectralRem hf φ)]
  exact tsum_congr fun n ↦ rfl

/-- Sharp $C^1$-norm bound $\|w\|_1 \le \frac{2 e^{D(f)}}{K - 1} \|\varphi\|_1$ for a $C^2$
expanding circle map $f$. -/
theorem norm_circleCoboundaryPotential_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    ‖circleCoboundaryPotential f φ‖ ≤
      2 * Real.exp (expandingDistortionConst f) / ((expandingDeg f : ℝ) - 1) * ‖φ‖ := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hK1 : (1 : ℝ) < expandingDeg f := by linarith
  have hinv_lt : (expandingDeg f : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK1
  let C : ℝ := 2 * Real.exp (expandingDistortionConst f) * (expandingDeg f : ℝ)⁻¹ * ‖φ‖
  have hmaj : Summable (fun n : ℕ ↦ C * (expandingDeg f : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left C
  have hterm (n : ℕ) :
      ‖((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ‖ ≤
        C * (expandingDeg f : ℝ)⁻¹ ^ n :=
    (norm_inv_deg_pow_smul_expandingSpectralRem_iterate_le f (n + 1) φ).trans_eq
      (by dsimp only [C]; rw [pow_succ']; ring)
  have hu_norm : Summable (fun n : ℕ ↦
      ‖((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ‖) :=
    hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [circleCoboundaryPotential_eq_tsum hf φ]
  refine (norm_tsum_le_tsum_norm hu_norm).trans
    ((hu_norm.tsum_le_tsum hterm hmaj).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
  dsimp only [C]
  field_simp [show (expandingDeg f : ℝ) ≠ 0 by linarith,
    show (expandingDeg f : ℝ) - 1 ≠ 0 by linarith]

/-- Uniform $C^1$-norm bound $\|w\|_1 \le 2 e^{D(f)} \|\varphi\|_1$ valid for every circle map $f$
and $\varphi \in C^1(\mathbb{S}^1)$. -/
theorem norm_circleCoboundaryPotential_le_two_exp (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    ‖circleCoboundaryPotential f φ‖ ≤ 2 * Real.exp (expandingDistortionConst f) * ‖φ‖ := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    refine (norm_circleCoboundaryPotential_le hf φ).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (by linarith)) (norm_nonneg φ)
  · rw [circleCoboundaryPotential_of_not_isExpandingCircleMap hf, norm_zero]
    positivity

/-- Zero-mean property $\int_{\mathbb{S}} \bar{w}\, d\mu_f = 0$ for the coboundary potential $w$
with respect to `expandingCircleMME f`. -/
theorem integral_circleCoboundaryPotential_eq_zero (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    ∫ p : UnitAddCircle, (circleCoboundaryPotential f φ).toCircle p ∂(expandingCircleMME f) =
      0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hterm (n : ℕ) : expandingSpectralProj f
        (((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ) = 0 := by
      rw [map_smul, Function.iterate_succ_apply',
        expandingSpectralProj_comp_expandingSpectralRem, smul_zero]
    have hproj : expandingSpectralProj f (circleCoboundaryPotential f φ) = 0 := by
      rw [circleCoboundaryPotential_eq_tsum hf φ,
        (expandingSpectralProj f).map_tsum (summable_inv_deg_pow_smul_expandingSpectralRem hf φ)]
      simp_rw [hterm, tsum_zero]
    have h0 := congrArg (fun ψ : CircleC1VectorField ↦ ψ 0) hproj
    simpa [expandingSpectralProj_apply hf] using h0
  · rw [circleCoboundaryPotential_of_not_isExpandingCircleMap hf, toCircle_zero, Pi.zero_def,
      integral_zero]

/-- Transfer equation $L_f w = K \cdot w - Q_f \varphi$ satisfied by the coboundary potential
$w = \mathrm{circleCoboundaryPotential}\, f\, \varphi$. -/
theorem expandingTransferOp_circleCoboundaryPotential (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    expandingTransferOp f (circleCoboundaryPotential f φ) =
      (expandingDeg f : ℝ) • circleCoboundaryPotential f φ - expandingSpectralRem f φ := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    have hK0 : (expandingDeg f : ℝ) ≠ 0 := by linarith
    let u : ℕ → CircleC1VectorField := fun n ↦
      ((expandingDeg f : ℝ)⁻¹ ^ (n + 1)) • (expandingSpectralRem f)^[n + 1] φ
    have hu : Summable u := summable_inv_deg_pow_smul_expandingSpectralRem hf φ
    let v : ℕ → CircleC1VectorField := fun n ↦
      ((expandingDeg f : ℝ)⁻¹ ^ n) • (expandingSpectralRem f)^[n + 1] φ
    have hv_eq (n : ℕ) : (expandingDeg f : ℝ) • u n = v n := by
      dsimp only [u, v]
      rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hK0, one_mul]
    have hv : Summable v := by
      simpa only [← funext hv_eq] using hu.const_smul (expandingDeg f : ℝ)
    have hL (n : ℕ) : expandingTransferOp f (u n) = v (n + 1) := by
      dsimp only [u, v]
      rw [map_smul, expandingTransferOp_comp_expandingSpectralRem_iterate f (Nat.succ_pos n) φ]
    have hsplit : ∑' n : ℕ, v n = expandingSpectralRem f φ + ∑' n : ℕ, v (n + 1) := by
      simpa [v] using hv.tsum_eq_zero_add
    rw [circleCoboundaryPotential_eq_tsum hf φ, (expandingTransferOp f).map_tsum hu,
      tsum_congr hL, ← hu.tsum_const_smul (expandingDeg f : ℝ), tsum_congr hv_eq, hsplit]
    exact (add_sub_cancel_left _ _).symm
  · simp [expandingTransferOp_of_not_isExpandingCircleMap hf,
      circleCoboundaryPotential_of_not_isExpandingCircleMap hf,
      expandingSpectralProj_of_not_isExpandingCircleMap hf]

/-- Coboundary remainder $\psi = (\varphi - \Pi_f \varphi) + w - w \circ f$ in
$C^1(\mathbb{S}^1)$ when $f$ is $C^2$ expanding, and $0$ otherwise. -/
noncomputable def circleCoboundaryRemainder (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : CircleC1VectorField :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun hf ↦ (φ - expandingSpectralProj f φ) + circleCoboundaryPotential f φ -
      circleFieldComp (circleCoboundaryPotential f φ) hf.contMDiff_one)
    (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.circleCoboundaryRemainder`. -/
lemma circleCoboundaryRemainder_def (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    circleCoboundaryRemainder f φ =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun hf ↦ (φ - expandingSpectralProj f φ) + circleCoboundaryPotential f φ -
          circleFieldComp (circleCoboundaryPotential f φ) hf.contMDiff_one)
        (fun _ ↦ 0) := by
  rw [circleCoboundaryRemainder]

/-- On any map that is not $C^2$ expanding, `circleCoboundaryRemainder f φ = 0`. -/
theorem circleCoboundaryRemainder_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    circleCoboundaryRemainder f φ = 0 := by
  rw [circleCoboundaryRemainder_def, dite_eq_right_of_eq_false (eq_false hf)]

/-- Unfolded identity for `circleCoboundaryRemainder f φ` when $f$ is $C^2$ expanding. -/
theorem circleCoboundaryRemainder_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    circleCoboundaryRemainder f φ =
      (φ - expandingSpectralProj f φ) + circleCoboundaryPotential f φ -
        circleFieldComp (circleCoboundaryPotential f φ) hf.contMDiff_one := by
  rw [circleCoboundaryRemainder_def, dite_eq_left_of_eq_true (eq_true hf)]

/-- The coboundary remainder of the zero observable vanishes identically. -/
@[simp] theorem circleCoboundaryRemainder_zero (f : UnitAddCircle → UnitAddCircle) :
    circleCoboundaryRemainder f 0 = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hcomp : circleFieldComp 0 hf.contMDiff_one = 0 :=
      DFunLike.ext _ _ fun _ ↦ by simp [toCircle_zero]
    rw [circleCoboundaryRemainder_eq hf, map_zero, sub_zero,
      circleCoboundaryPotential_zero, add_zero, hcomp, sub_zero]
  · exact circleCoboundaryRemainder_of_not_isExpandingCircleMap hf 0

/-- Pointwise formula for `circleCoboundaryRemainder f φ x` when $f$ is $C^2$ expanding. -/
lemma circleCoboundaryRemainder_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) (x : ℝ) :
    circleCoboundaryRemainder f φ x =
      φ x - expandingSpectralProj f φ x + circleCoboundaryPotential f φ x -
        (circleCoboundaryPotential f φ).toCircle (f (x : UnitAddCircle)) := by
  rw [circleCoboundaryRemainder_eq hf φ]
  simp only [CircleC1VectorField.sub_apply, CircleC1VectorField.add_apply, circleFieldComp_apply]

/-- Kernel membership $L_f(\mathrm{circleCoboundaryRemainder}\, f\, \varphi) = 0$. -/
theorem expandingTransferOp_circleCoboundaryRemainder (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    expandingTransferOp f (circleCoboundaryRemainder f φ) = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [circleCoboundaryRemainder_eq hf φ, map_sub, map_add, map_sub]
    have hcomp : expandingTransferOp f
        (circleFieldComp (circleCoboundaryPotential f φ) hf.contMDiff_one) =
        (expandingDeg f : ℝ) • circleCoboundaryPotential f φ := by
      have h1 := expandingTransferOp_mul_comp hf (CircleC1VectorField.const 1)
        (circleCoboundaryPotential f φ)
      rw [const_one_mul, expandingTransferOp_one hf, const_mul_eq_smul] at h1
      exact h1
    rw [expandingTransferOp_comp_expandingSpectralProj f φ,
      ← expandingSpectralRem_apply f φ,
      expandingTransferOp_circleCoboundaryPotential f φ, hcomp]
    abel
  · simp [expandingTransferOp_of_not_isExpandingCircleMap hf,
      circleCoboundaryRemainder_of_not_isExpandingCircleMap hf]

/-- Iterated kernel membership $L_f^j(\mathrm{circleCoboundaryRemainder}\, f\, \varphi) = 0$ for
all $j \ge 1$. -/
theorem expandingTransferOp_iterate_circleCoboundaryRemainder (f : UnitAddCircle → UnitAddCircle)
    {j : ℕ} (hj : 1 ≤ j) (φ : CircleC1VectorField) :
    (expandingTransferOp f)^[j] (circleCoboundaryRemainder f φ) = 0 := by
  have hzero (m : ℕ) : (expandingTransferOp f)^[m] 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Function.iterate_succ_apply, expandingTransferOp_circleCoboundaryRemainder, hzero k]

/-- Iterated MME integral scaling $\int_{\mathbb{S}} \overline{L_f^n \varphi}\, d\mu_f =
K^n \int_{\mathbb{S}} \bar{\varphi}\, d\mu_f$. -/
theorem integral_expandingTransferOp_iterate {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ : CircleC1VectorField) :
    ∫ p : UnitAddCircle, ((expandingTransferOp f)^[n] φ).toCircle p ∂(expandingCircleMME f) =
      (expandingDeg f : ℝ) ^ n *
        ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', integral_expandingTransferOp hf, ih, pow_succ', mul_assoc]

/-- Zero-mean property $\int_{\mathbb{S}} \overline{\psi}\, d\mu_f = 0$ for the coboundary
remainder $\psi = \mathrm{circleCoboundaryRemainder}\, f\, \varphi$. -/
theorem integral_circleCoboundaryRemainder (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    ∫ p : UnitAddCircle, (circleCoboundaryRemainder f φ).toCircle p ∂(expandingCircleMME f) =
      0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    have h0 := integral_expandingTransferOp hf (circleCoboundaryRemainder f φ)
    rw [expandingTransferOp_circleCoboundaryRemainder f φ, toCircle_zero, Pi.zero_def,
      integral_zero, eq_comm, mul_eq_zero] at h0
    exact h0.resolve_left (by linarith)
  · rw [circleCoboundaryRemainder_of_not_isExpandingCircleMap hf, toCircle_zero, Pi.zero_def,
      integral_zero]

/-- Future-orbit orthogonality $\int_{\mathbb{S}} \bar{\psi}(p)\,\bar{\eta}(f^j(p))\, d\mu_f(p) =
0$ for $j \ge 1$ and any $\eta \in C^1(\mathbb{S}^1)$. -/
theorem integral_circleCoboundaryRemainder_mul_comp {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {j : ℕ} (hj : 1 ≤ j) (φ η : CircleC1VectorField) :
    ∫ p : UnitAddCircle,
        (circleCoboundaryRemainder f φ).toCircle p * η.toCircle (f^[j] p)
      ∂(expandingCircleMME f) = 0 := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hKpow : (expandingDeg f : ℝ) ^ j ≠ 0 := pow_ne_zero j (by linarith)
  let χ := (circleCoboundaryRemainder f φ).mul (circleFieldComp η (hf.contMDiff_one.iterate j))
  have hχ_toCircle : χ.toCircle = fun p ↦
      (circleCoboundaryRemainder f φ).toCircle p * η.toCircle (f^[j] p) := by
    simp only [χ, toCircle_mul, toCircle_circleFieldComp]
  have hLχ : (expandingTransferOp f)^[j] χ = 0 := by
    dsimp only [χ]
    rw [expandingTransferOp_iterate_mul_comp hf j (circleCoboundaryRemainder f φ) η,
      expandingTransferOp_iterate_circleCoboundaryRemainder f hj φ]
    exact DFunLike.ext _ _ fun _ ↦ by simp
  have hint := integral_expandingTransferOp_iterate hf j χ
  rw [hLχ, toCircle_zero, Pi.zero_def, integral_zero, eq_comm, mul_eq_zero] at hint
  rw [← hχ_toCircle]
  exact hint.resolve_left hKpow

end CoboundarySplitting

section AsymptoticVariance

/-- Green--Kubo asymptotic variance $\sigma_f^2(\varphi) = \int \bar{\varphi}_0^2\, d\mu_f +
2 \sum_{j = 1}^\infty \int \bar{\varphi}_0 \cdot (\bar{\varphi}_0 \circ f^j)\, d\mu_f$ where
$\varphi_0 = \varphi - \Pi_f \varphi$, and $0$ when $f$ is not $C^2$ expanding. -/
noncomputable def circleAsymptoticVariance (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : ℝ :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦
      let φ₀ := φ - expandingSpectralProj f φ
      ∫ p : UnitAddCircle, (φ₀.toCircle p) ^ 2 ∂(expandingCircleMME f) +
        2 * ∑' j : ℕ,
          ∫ p : UnitAddCircle, φ₀.toCircle p * φ₀.toCircle (f^[j + 1] p) ∂(expandingCircleMME f))
    (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.circleAsymptoticVariance`. -/
lemma circleAsymptoticVariance_def (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    circleAsymptoticVariance f φ =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun _ ↦
          let φ₀ := φ - expandingSpectralProj f φ
          ∫ p : UnitAddCircle, (φ₀.toCircle p) ^ 2 ∂(expandingCircleMME f) +
            2 * ∑' j : ℕ,
              ∫ p : UnitAddCircle,
                φ₀.toCircle p * φ₀.toCircle (f^[j + 1] p) ∂(expandingCircleMME f))
        (fun _ ↦ 0) := by
  rw [circleAsymptoticVariance]

/-- On any map that is not $C^2$ expanding, `circleAsymptoticVariance f φ = 0`. -/
theorem circleAsymptoticVariance_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    circleAsymptoticVariance f φ = 0 := by
  rw [circleAsymptoticVariance_def, dite_eq_right_of_eq_false (eq_false hf)]

private lemma expandingTransferOp_iterate_sub_proj {f : UnitAddCircle → UnitAddCircle}
    {j : ℕ} (hj : 1 ≤ j) (φ : CircleC1VectorField) :
    (expandingTransferOp f)^[j] (φ - expandingSpectralProj f φ) =
      (expandingSpectralRem f)^[j] φ := by
  have hproj (k : ℕ) : (expandingTransferOp f)^[k] (expandingSpectralProj f φ) =
      ((expandingDeg f : ℝ) ^ k) • expandingSpectralProj f φ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul,
        expandingTransferOp_comp_expandingSpectralProj, smul_smul, ← pow_succ]
  have hsub (k : ℕ) (ψ₁ ψ₂ : CircleC1VectorField) :
      (expandingTransferOp f)^[k] (ψ₁ - ψ₂) =
        (expandingTransferOp f)^[k] ψ₁ - (expandingTransferOp f)^[k] ψ₂ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sub]
  rw [hsub j φ (expandingSpectralProj f φ), hproj j, ← expandingSpectralRem_iterate_eq f hj φ]

/-- Exact transfer-operator representation of the $j$-step autocorrelation ($j \ge 1$) of
$\varphi_0 = \varphi - \Pi_f \varphi$:
$\int \bar{\varphi}_0 (\bar{\varphi}_0 \circ f^j)\, d\mu_f =
K^{-j} \int \overline{Q_f^j \varphi}\, \bar{\varphi}_0\, d\mu_f$. -/
theorem integral_sub_proj_mul_comp_iterate_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {j : ℕ} (hj : 1 ≤ j) (φ : CircleC1VectorField) :
    ∫ p : UnitAddCircle,
        (φ - expandingSpectralProj f φ).toCircle p *
          (φ - expandingSpectralProj f φ).toCircle (f^[j] p) ∂(expandingCircleMME f) =
      (expandingDeg f : ℝ)⁻¹ ^ j * ∫ p : UnitAddCircle,
        ((expandingSpectralRem f)^[j] φ).toCircle p *
          (φ - expandingSpectralProj f φ).toCircle p ∂(expandingCircleMME f) := by
  let φ₀ := φ - expandingSpectralProj f φ
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hKpow : (expandingDeg f : ℝ) ^ j ≠ 0 := pow_ne_zero j (by linarith)
  let χ := φ₀.mul (circleFieldComp φ₀ (hf.contMDiff_one.iterate j))
  have hχ_toCircle : χ.toCircle = fun p ↦ φ₀.toCircle p * φ₀.toCircle (f^[j] p) := by
    simp only [χ, toCircle_mul, toCircle_circleFieldComp]
  have hint := integral_expandingTransferOp_iterate hf j χ
  rw [show (expandingTransferOp f)^[j] χ = ((expandingSpectralRem f)^[j] φ).mul φ₀ from by
    dsimp only [χ]
    rw [expandingTransferOp_iterate_mul_comp hf j φ₀ φ₀,
      expandingTransferOp_iterate_sub_proj hj φ]] at hint
  simp_rw [toCircle_mul] at hint
  calc
    ∫ p : UnitAddCircle, φ₀.toCircle p * φ₀.toCircle (f^[j] p) ∂(expandingCircleMME f)
        = (expandingDeg f : ℝ)⁻¹ ^ j *
            ((expandingDeg f : ℝ) ^ j *
              ∫ p : UnitAddCircle, χ.toCircle p ∂(expandingCircleMME f)) := by
          rw [← mul_assoc, inv_pow, inv_mul_cancel₀ hKpow, one_mul, hχ_toCircle]
    _ = (expandingDeg f : ℝ)⁻¹ ^ j * ∫ p : UnitAddCircle,
            ((expandingSpectralRem f)^[j] φ).toCircle p * φ₀.toCircle p
          ∂(expandingCircleMME f) := by
          rw [← hint]

/-- Exponential autocorrelation decay bound ($j \ge 1$):
$\bigl|\int \bar{\varphi}_0 (\bar{\varphi}_0 \circ f^j)\, d\mu_f\bigr| \le
2 e^{D(f)} K^{-j} \|\varphi\|_1 \|\varphi_0\|_1$. -/
theorem abs_integral_sub_proj_mul_comp_iterate_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {j : ℕ} (hj : 1 ≤ j) (φ : CircleC1VectorField) :
    |∫ p : UnitAddCircle,
        (φ - expandingSpectralProj f φ).toCircle p *
          (φ - expandingSpectralProj f φ).toCircle (f^[j] p) ∂(expandingCircleMME f)| ≤
      2 * Real.exp (expandingDistortionConst f) * ((expandingDeg f : ℝ)⁻¹ ^ j) *
        ‖φ‖ * ‖φ - expandingSpectralProj f φ‖ := by
  let φ₀ := φ - expandingSpectralProj f φ
  rw [integral_sub_proj_mul_comp_iterate_eq hf hj φ, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (expandingDeg f : ℝ)⁻¹ ^ j)]
  have hbd := abs_integral_circle_le f
    (((expandingSpectralRem f)^[j] φ).continuous_toCircle.mul φ₀.continuous_toCircle)
    (C := 2 * Real.exp (expandingDistortionConst f) * ‖φ‖ * ‖φ₀‖) fun p ↦ by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul ((CircleC1VectorField.abs_toCircle_le_norm _ p).trans
        (norm_expandingSpectralRem_iterate_le f j φ)) (φ₀.abs_toCircle_le_norm p)
        (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)

/-- Summability of the correlation series for $\varphi_0 = \varphi - \Pi_f \varphi$ when $f$ is
$C^2$ expanding. -/
theorem summable_correlation_circle {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    Summable (fun j : ℕ ↦ ∫ p : UnitAddCircle,
      (φ - expandingSpectralProj f φ).toCircle p *
        (φ - expandingSpectralProj f φ).toCircle (f^[j + 1] p) ∂(expandingCircleMME f)) := by
  let φ₀ := φ - expandingSpectralProj f φ
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hinv_lt : (expandingDeg f : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let C : ℝ := 2 * Real.exp (expandingDistortionConst f) * (expandingDeg f : ℝ)⁻¹ * ‖φ‖ * ‖φ₀‖
  refine Summable.of_norm ((summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left C
    |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_integral_sub_proj_mul_comp_iterate_le hf (Nat.succ_pos j) φ).trans_eq
    (by dsimp only [C]; rw [pow_succ']; ring)

/-- Exact Green--Kubo variance identity
$\sigma_f^2(\varphi) = \int_{\mathbb{S}} \bar{\psi}^2\, d\mu_f$ where
$\psi = \mathrm{circleCoboundaryRemainder}\, f\, \varphi$. -/
theorem circleAsymptoticVariance_eq_integral_sq (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    circleAsymptoticVariance f φ =
      ∫ p : UnitAddCircle,
        ((circleCoboundaryRemainder f φ).toCircle p) ^ 2 ∂(expandingCircleMME f) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · let φ₀ := φ - expandingSpectralProj f φ
    let w := circleCoboundaryPotential f φ
    let ψ := circleCoboundaryRemainder f φ
    have htsum : ∑' j : ℕ, ∫ p : UnitAddCircle,
        φ₀.toCircle p * φ₀.toCircle (f^[j + 1] p) ∂(expandingCircleMME f) =
        ∫ p : UnitAddCircle, w.toCircle p * φ₀.toCircle p ∂(expandingCircleMME f) := by
      have hterm (j : ℕ) : ∫ p : UnitAddCircle,
          φ₀.toCircle p * φ₀.toCircle (f^[j + 1] p) ∂(expandingCircleMME f) =
          mulIntegralCLM f φ₀
            (((expandingDeg f : ℝ)⁻¹ ^ (j + 1)) • (expandingSpectralRem f)^[j + 1] φ) := by
        rw [integral_sub_proj_mul_comp_iterate_eq hf (Nat.succ_pos j) φ]
        change _ = ∫ p : UnitAddCircle,
          (((expandingDeg f : ℝ)⁻¹ ^ (j + 1)) • (expandingSpectralRem f)^[j + 1] φ).toCircle p *
            φ₀.toCircle p ∂(expandingCircleMME f)
        simp_rw [toCircle_smul, mul_assoc]
        exact (integral_const_mul _ _).symm
      rw [tsum_congr hterm,
        ← (mulIntegralCLM f φ₀).map_tsum (summable_inv_deg_pow_smul_expandingSpectralRem hf φ),
        ← circleCoboundaryPotential_eq_tsum hf φ]
      rfl
    have hψ_rel (p : UnitAddCircle) :
        φ₀.toCircle p = ψ.toCircle p + w.toCircle (f p) - w.toCircle p := by
      have h1 : ψ = φ₀ + w - circleFieldComp w hf.contMDiff_one :=
        circleCoboundaryRemainder_eq hf φ
      have hp := congrArg (fun g : CircleC1VectorField ↦ g.toCircle p) h1
      rw [toCircle_sub, toCircle_add, toCircle_circleFieldComp w hf.contMDiff_one] at hp
      linarith
    have halg (p : UnitAddCircle) :
        φ₀.toCircle p ^ 2 + 2 * (w.toCircle p * φ₀.toCircle p) =
          ψ.toCircle p ^ 2 + 2 * (ψ.toCircle p * w.toCircle (f p)) +
            (w.toCircle (f p) ^ 2 - w.toCircle p ^ 2) := by
      rw [hψ_rel p]; ring
    have h_int_w_sq :
        ∫ p : UnitAddCircle, w.toCircle (f p) ^ 2 ∂(expandingCircleMME f) =
          ∫ p : UnitAddCircle, w.toCircle p ^ 2 ∂(expandingCircleMME f) :=
      integral_comp_mme hf (w.continuous_toCircle.pow 2)
    have h_int_orth :
        ∫ p : UnitAddCircle, ψ.toCircle p * w.toCircle (f p) ∂(expandingCircleMME f) = 0 := by
      simpa only [Function.iterate_one] using
        integral_circleCoboundaryRemainder_mul_comp hf le_rfl φ w
    have hint_φ₀ : Integrable (fun p : UnitAddCircle ↦ φ₀.toCircle p ^ 2)
        (expandingCircleMME f) := integrable_circle_of_continuous f (φ₀.continuous_toCircle.pow 2)
    have hint_wφ₀ : Integrable (fun p : UnitAddCircle ↦ 2 * (w.toCircle p * φ₀.toCircle p))
        (expandingCircleMME f) :=
      integrable_circle_of_continuous f
        (continuous_const.mul (w.continuous_toCircle.mul φ₀.continuous_toCircle))
    have hint_ψ : Integrable (fun p : UnitAddCircle ↦ ψ.toCircle p ^ 2)
        (expandingCircleMME f) := integrable_circle_of_continuous f (ψ.continuous_toCircle.pow 2)
    have hint_ψw : Integrable (fun p : UnitAddCircle ↦ 2 * (ψ.toCircle p * w.toCircle (f p)))
        (expandingCircleMME f) :=
      integrable_circle_of_continuous f
        (continuous_const.mul
          (ψ.continuous_toCircle.mul (w.continuous_toCircle.comp hf.continuous)))
    have hint_ψ_sum : Integrable
        (fun p : UnitAddCircle ↦ ψ.toCircle p ^ 2 + 2 * (ψ.toCircle p * w.toCircle (f p)))
        (expandingCircleMME f) := hint_ψ.add hint_ψw
    have hint_wf_sq : Integrable (fun p : UnitAddCircle ↦ w.toCircle (f p) ^ 2)
        (expandingCircleMME f) :=
      integrable_circle_of_continuous f ((w.continuous_toCircle.comp hf.continuous).pow 2)
    have hint_w_sq : Integrable (fun p : UnitAddCircle ↦ w.toCircle p ^ 2)
        (expandingCircleMME f) := integrable_circle_of_continuous f (w.continuous_toCircle.pow 2)
    have hint_wdiff : Integrable
        (fun p : UnitAddCircle ↦ w.toCircle (f p) ^ 2 - w.toCircle p ^ 2)
        (expandingCircleMME f) := hint_wf_sq.sub hint_w_sq
    rw [circleAsymptoticVariance_def, dite_eq_left_of_eq_true (eq_true hf)]
    dsimp only
    rw [htsum, ← integral_const_mul, ← integral_add hint_φ₀ hint_wφ₀]
    simp_rw [halg]
    rw [integral_add hint_ψ_sum hint_wdiff, integral_add hint_ψ hint_ψw,
      integral_const_mul, h_int_orth, mul_zero, add_zero,
      integral_sub hint_wf_sq hint_w_sq, h_int_w_sq, sub_self, add_zero]
  · rw [circleAsymptoticVariance_of_not_isExpandingCircleMap hf,
      circleCoboundaryRemainder_of_not_isExpandingCircleMap hf, toCircle_zero, Pi.zero_def]
    simp

/-- Nonnegativity $0 \le \sigma_f^2(\varphi)$ for every circle map $f$ and every
$\varphi \in C^1(\mathbb{S}^1)$. -/
theorem circleAsymptoticVariance_nonneg (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : 0 ≤ circleAsymptoticVariance f φ := by
  rw [circleAsymptoticVariance_eq_integral_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The asymptotic variance of the zero observable vanishes identically. -/
@[simp] theorem circleAsymptoticVariance_zero (f : UnitAddCircle → UnitAddCircle) :
    circleAsymptoticVariance f 0 = 0 := by
  rw [circleAsymptoticVariance_eq_integral_sq, circleCoboundaryRemainder_zero, toCircle_zero,
    Pi.zero_def]
  simp

/-- Coboundary vanishing characterization: for a $C^2$ expanding circle map $f$,
$\sigma_f^2(\varphi) = 0$ if and only if
$\varphi - \Pi_f \varphi = w \circ f - w$ where $w = \mathrm{circleCoboundaryPotential}\, f\,
\varphi$. -/
theorem circleAsymptoticVariance_eq_zero_iff {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    circleAsymptoticVariance f φ = 0 ↔
      φ - expandingSpectralProj f φ =
        circleFieldComp (circleCoboundaryPotential f φ) hf.contMDiff_one -
          circleCoboundaryPotential f φ := by
  let ψ := circleCoboundaryRemainder f φ
  have hpos : (expandingCircleMME f).IsOpenPosMeasure := isOpenPosMeasure_expandingCircleMME f
  have hcont_ψ2 : Continuous (fun p : UnitAddCircle ↦ ψ.toCircle p ^ 2) :=
    ψ.continuous_toCircle.pow 2
  have hsq : circleAsymptoticVariance f φ = 0 ↔ ψ = 0 := by
    rw [circleAsymptoticVariance_eq_integral_sq,
      MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_circle_of_continuous f hcont_ψ2),
      hcont_ψ2.ae_eq_iff_eq (μ := expandingCircleMME f) continuous_zero]
    refine ⟨fun h ↦ DFunLike.ext _ _ fun x ↦ ?_, fun h ↦ funext fun p ↦ ?_⟩
    · have hp := congr_fun h (x : UnitAddCircle)
      rw [Pi.zero_apply, sq_eq_zero_iff, CircleC1VectorField.toCircle_coe] at hp
      exact hp
    · rw [Pi.zero_apply, sq_eq_zero_iff, h, toCircle_zero, Pi.zero_apply]
  rw [hsq]
  dsimp only [ψ]
  rw [circleCoboundaryRemainder_eq hf φ, sub_eq_zero]
  exact eq_sub_iff_add_eq.symm

/-- Exponential convergence of finite correlation sums to `circleAsymptoticVariance f φ` for a
$C^2$ expanding circle map $f$. -/
theorem abs_partial_correlation_sum_sub_circleAsymptoticVariance_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    (φ : CircleC1VectorField) :
    ∃ C > 0, ∀ n : ℕ,
      |(∫ p : UnitAddCircle, ((φ - expandingSpectralProj f φ).toCircle p ^ 2 +
          2 * ∑ j ∈ Finset.Ico 1 n, (φ - expandingSpectralProj f φ).toCircle p *
            (φ - expandingSpectralProj f φ).toCircle (f^[j] p)) ∂(expandingCircleMME f)) -
          circleAsymptoticVariance f φ| ≤
        C * (expandingDeg f : ℝ)⁻¹ ^ n := by
  let φ₀ := φ - expandingSpectralProj f φ
  let c : ℕ → ℝ := fun j ↦
    ∫ p : UnitAddCircle, φ₀.toCircle p * φ₀.toCircle (f^[j + 1] p) ∂(expandingCircleMME f)
  have hc_sum : Summable c := summable_correlation_circle hf φ
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hK1 : (1 : ℝ) < expandingDeg f := by linarith
  have hinv_lt : (expandingDeg f : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK1
  have hinv_nn : (0 : ℝ) ≤ (expandingDeg f : ℝ)⁻¹ := by positivity
  let M : ℝ := 2 * Real.exp (expandingDistortionConst f) * ‖φ‖ * ‖φ₀‖
  have hM : 0 ≤ M := by positivity
  refine ⟨2 * M / (1 - (expandingDeg f : ℝ)⁻¹) + 1,
    add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg zero_le_two hM)
      (sub_pos.mpr hinv_lt).le) zero_lt_one, fun n ↦ ?_⟩
  have hint_prod (j : ℕ) : Integrable
      (fun p : UnitAddCircle ↦ φ₀.toCircle p * φ₀.toCircle (f^[j] p)) (expandingCircleMME f) :=
    integrable_circle_of_continuous f
      (φ₀.continuous_toCircle.mul (φ₀.continuous_toCircle.comp (hf.continuous.iterate j)))
  have hint_sum : Integrable (fun p : UnitAddCircle ↦
      2 * ∑ j ∈ Finset.Ico 1 n, φ₀.toCircle p * φ₀.toCircle (f^[j] p)) (expandingCircleMME f) :=
    (integrable_finsetSum _ fun j _ ↦ hint_prod j).const_mul 2
  have hint_sq : Integrable (fun p : UnitAddCircle ↦ φ₀.toCircle p ^ 2)
      (expandingCircleMME f) := integrable_circle_of_continuous f (φ₀.continuous_toCircle.pow 2)
  have hint_eq : ∫ p : UnitAddCircle, (φ₀.toCircle p ^ 2 +
      2 * ∑ j ∈ Finset.Ico 1 n, φ₀.toCircle p * φ₀.toCircle (f^[j] p)) ∂(expandingCircleMME f) =
      ∫ p : UnitAddCircle, φ₀.toCircle p ^ 2 ∂(expandingCircleMME f) +
        2 * ∑ j ∈ Finset.Ico 1 n,
          ∫ p : UnitAddCircle, φ₀.toCircle p * φ₀.toCircle (f^[j] p) ∂(expandingCircleMME f) := by
    rw [integral_add hint_sq hint_sum, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_prod j]
  have hvar : circleAsymptoticVariance f φ =
      ∫ p : UnitAddCircle, φ₀.toCircle p ^ 2 ∂(expandingCircleMME f) + 2 * ∑' j : ℕ, c j := by
    rw [circleAsymptoticVariance_def, dite_eq_left_of_eq_true (eq_true hf)]
  rw [hint_eq, hvar]
  have htail (m : ℕ) : |∑ k ∈ Finset.range m, c k - ∑' k : ℕ, c k| ≤
      M * (expandingDeg f : ℝ)⁻¹ ^ (m + 1) / (1 - (expandingDeg f : ℝ)⁻¹) := by
    have hsplit := hc_sum.sum_add_tsum_nat_add m
    rw [show ∑ k ∈ Finset.range m, c k - ∑' k : ℕ, c k = -∑' k : ℕ, c (k + m) by linarith,
      abs_neg]
    have hmaj : Summable (fun k : ℕ ↦ (M * (expandingDeg f : ℝ)⁻¹ ^ (m + 1)) *
        (expandingDeg f : ℝ)⁻¹ ^ k) :=
      (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _
    have hterm (k : ℕ) : ‖c (k + m)‖ ≤
        (M * (expandingDeg f : ℝ)⁻¹ ^ (m + 1)) * (expandingDeg f : ℝ)⁻¹ ^ k := by
      rw [Real.norm_eq_abs]
      exact (abs_integral_sub_proj_mul_comp_iterate_le hf (by omega : 1 ≤ k + m + 1) φ).trans_eq
        (by dsimp only [M]; rw [show k + m + 1 = m + 1 + k by omega, pow_add]; ring)
    have hshift_norm : Summable (fun k : ℕ ↦ ‖c (k + m)‖) :=
      hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    refine (norm_tsum_le_tsum_norm hshift_norm).trans
      ((hshift_norm.tsum_le_tsum hterm hmaj).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt, div_eq_mul_inv]
  rcases n with _ | m
  · simp only [Finset.Ico_eq_empty_of_le (by omega : 1 ≥ 0), Finset.sum_empty, mul_zero,
      add_zero, pow_zero, mul_one]
    rw [show (∫ p, φ₀.toCircle p ^ 2 ∂expandingCircleMME f) -
        ((∫ p, φ₀.toCircle p ^ 2 ∂expandingCircleMME f) + 2 * ∑' j, c j) =
        2 * (∑ k ∈ Finset.range 0, c k - ∑' k, c k) by simp,
      abs_mul, abs_of_nonneg zero_le_two]
    have ht0 := mul_le_mul_of_nonneg_left (htail 0) zero_le_two
    have hpow1 : 2 * (M * (expandingDeg f : ℝ)⁻¹ ^ (0 + 1)) ≤ 2 * M := by
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM hinv_lt.le) zero_le_two
    have hdiv1 : 2 * (M * (expandingDeg f : ℝ)⁻¹ ^ (0 + 1) / (1 - (expandingDeg f : ℝ)⁻¹)) ≤
        2 * M / (1 - (expandingDeg f : ℝ)⁻¹) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hpow1 (sub_pos.mpr hinv_lt).le
    linarith [ht0, hdiv1]
  · have hsum_ico : ∑ j ∈ Finset.Ico 1 (m + 1),
        ∫ p : UnitAddCircle, φ₀.toCircle p * φ₀.toCircle (f^[j] p) ∂(expandingCircleMME f) =
        ∑ k ∈ Finset.range m, c k := by
      rw [← Finset.sum_Ico_add' (fun j ↦
        ∫ p : UnitAddCircle, φ₀.toCircle p * φ₀.toCircle (f^[j] p) ∂(expandingCircleMME f))
        0 m 1, Nat.Ico_zero_eq_range]
    rw [hsum_ico, show ((∫ p, φ₀.toCircle p ^ 2 ∂expandingCircleMME f) +
          2 * ∑ k ∈ Finset.range m, c k) -
        ((∫ p, φ₀.toCircle p ^ 2 ∂expandingCircleMME f) + 2 * ∑' j, c j) =
        2 * (∑ k ∈ Finset.range m, c k - ∑' k, c k) by ring,
      abs_mul, abs_of_nonneg zero_le_two]
    have htm := mul_le_mul_of_nonneg_left (htail m) zero_le_two
    have hlin : 2 * (M * (expandingDeg f : ℝ)⁻¹ ^ (m + 1) / (1 - (expandingDeg f : ℝ)⁻¹)) =
        (2 * M / (1 - (expandingDeg f : ℝ)⁻¹)) * (expandingDeg f : ℝ)⁻¹ ^ (m + 1) := by ring
    rw [hlin] at htm
    exact htm.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- Quantitative $O(1 / n)$ convergence rate of the normalized Birkhoff variance
$n^{-1} \int_{\mathbb{S}} (S_n \bar{\varphi}_0)^2\, d\mu_f$ to `circleAsymptoticVariance f φ`
for $n \ge 1$. -/
theorem abs_birkhoff_variance_sub_circleAsymptoticVariance_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    (φ : CircleC1VectorField) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ)⁻¹ * ∫ p : UnitAddCircle,
            (∑ k ∈ Finset.range n,
              (φ - expandingSpectralProj f φ).toCircle (f^[k] p)) ^ 2 ∂(expandingCircleMME f) -
          circleAsymptoticVariance f φ| ≤ C / (n : ℝ) := by
  let φ₀ := φ - expandingSpectralProj f φ
  let w := circleCoboundaryPotential f φ
  let ψ := circleCoboundaryRemainder f φ
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hinv_lt : (expandingDeg f : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_nn : (0 : ℝ) ≤ (expandingDeg f : ℝ)⁻¹ := by positivity
  let M_w : ℝ := 2 * Real.exp (expandingDistortionConst f) * ‖w‖ * ‖ψ‖
  let C : ℝ := 2 * (M_w / (1 - (expandingDeg f : ℝ)⁻¹)) + (2 * ‖w‖) ^ 2 + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ M_w := by positivity
    have h2 : 0 ≤ 2 * (M_w / (1 - (expandingDeg f : ℝ)⁻¹)) :=
      mul_nonneg zero_le_two (div_nonneg h1 (sub_pos.mpr hinv_lt).le)
    linarith [sq_nonneg (2 * ‖w‖)]
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let S : (UnitAddCircle → ℝ) → ℕ → UnitAddCircle → ℝ := fun g m p ↦
    ∑ k ∈ Finset.range m, g (f^[k] p)
  have hS_cont (g : CircleC1VectorField) (m : ℕ) : Continuous (S g.toCircle m) :=
    continuous_finsetSum _ fun k _ ↦ g.continuous_toCircle.comp (hf.continuous.iterate k)
  have hψ_rel (p : UnitAddCircle) :
      φ₀.toCircle p = ψ.toCircle p + (w.toCircle (f p) - w.toCircle p) := by
    have h1 : ψ = φ₀ + w - circleFieldComp w hf.contMDiff_one :=
      circleCoboundaryRemainder_eq hf φ
    have hp := congrArg (fun g : CircleC1VectorField ↦ g.toCircle p) h1
    rw [toCircle_sub, toCircle_add, toCircle_circleFieldComp w hf.contMDiff_one] at hp
    linarith
  have hS_split (p : UnitAddCircle) :
      S φ₀.toCircle n p = S ψ.toCircle n p + (w.toCircle (f^[n] p) - w.toCircle p) := by
    dsimp only [S]
    simp_rw [hψ_rel, Finset.sum_add_distrib]
    congr 1
    have htele := Finset.sum_range_sub (fun k ↦ w.toCircle (f^[k] p)) n
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using htele
  have hψ_orth_pair (i j : ℕ) (hij : i < j) :
      ∫ p : UnitAddCircle,
        ψ.toCircle (f^[i] p) * ψ.toCircle (f^[j] p) ∂(expandingCircleMME f) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    have hrew : ∀ p : UnitAddCircle, ψ.toCircle (f^[i] p) * ψ.toCircle (f^[j] p) =
        ψ.toCircle (f^[i] p) * ψ.toCircle (f^[d + 1] (f^[i] p)) := fun p ↦ by
      rw [← Function.iterate_add_apply, show d + 1 + i = j by omega]
    simp_rw [hrew]
    have hcont : Continuous
        (fun p : UnitAddCircle ↦ ψ.toCircle p * ψ.toCircle (f^[d + 1] p)) :=
      ψ.continuous_toCircle.mul (ψ.continuous_toCircle.comp (hf.continuous.iterate (d + 1)))
    rw [integral_comp_iterate_mme hf i hcont]
    exact integral_circleCoboundaryRemainder_mul_comp hf (Nat.succ_pos d) φ ψ
  have hψ_sq_int :
      ∫ p : UnitAddCircle, (S ψ.toCircle n p) ^ 2 ∂(expandingCircleMME f) =
        (n : ℝ) * circleAsymptoticVariance f φ := by
    have hsum_sq (p : UnitAddCircle) : (S ψ.toCircle n p) ^ 2 =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ψ.toCircle (f^[i] p) * ψ.toCircle (f^[j] p) := by
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hint_ij (i j : ℕ) : Integrable
        (fun p : UnitAddCircle ↦ ψ.toCircle (f^[i] p) * ψ.toCircle (f^[j] p))
        (expandingCircleMME f) :=
      integrable_circle_of_continuous f
        ((ψ.continuous_toCircle.comp (hf.continuous.iterate i)).mul
          (ψ.continuous_toCircle.comp (hf.continuous.iterate j)))
    have hint_row (i : ℕ) : Integrable
        (fun p : UnitAddCircle ↦
          ∑ j ∈ Finset.range n, ψ.toCircle (f^[i] p) * ψ.toCircle (f^[j] p))
        (expandingCircleMME f) :=
      integrable_finsetSum _ fun j _ ↦ hint_ij i j
    simp_rw [hsum_sq]
    rw [integral_finsetSum _ fun i _ ↦ hint_row i]
    have hrow (i : ℕ) (hi : i ∈ Finset.range n) :
        ∫ p : UnitAddCircle,
            ∑ j ∈ Finset.range n, ψ.toCircle (f^[i] p) * ψ.toCircle (f^[j] p)
          ∂(expandingCircleMME f) = circleAsymptoticVariance f φ := by
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j,
        Finset.sum_eq_single i (fun j _ hji ↦ by
          rcases lt_or_gt_of_ne hji with hij | hij
          · simp_rw [mul_comm (ψ.toCircle (f^[i] _)) (ψ.toCircle (f^[j] _))]
            exact hψ_orth_pair j i hij
          · exact hψ_orth_pair i j hij)
          fun hi_nmem ↦ absurd hi hi_nmem]
      simp_rw [← sq]
      have hcont_ψ2 : Continuous (fun p : UnitAddCircle ↦ ψ.toCircle p ^ 2) :=
        ψ.continuous_toCircle.pow 2
      rw [integral_comp_iterate_mme hf i hcont_ψ2,
        ← circleAsymptoticVariance_eq_integral_sq f φ]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcross_fn (k : ℕ) (hk : k ∈ Finset.range n) :
      ∫ p : UnitAddCircle, ψ.toCircle (f^[k] p) * w.toCircle (f^[n] p) ∂(expandingCircleMME f) =
        0 := by
    have hk_lt : k < n := Finset.mem_range.mp hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hk_lt
    have hrew (p : UnitAddCircle) :
        ψ.toCircle (f^[k] p) * w.toCircle (f^[n] p) =
          ψ.toCircle (f^[k] p) * w.toCircle (f^[d + 1] (f^[k] p)) := by
      rw [← Function.iterate_add_apply, show d + 1 + k = n by omega]
    simp_rw [hrew]
    have hcont : Continuous
        (fun p : UnitAddCircle ↦ ψ.toCircle p * w.toCircle (f^[d + 1] p)) :=
      ψ.continuous_toCircle.mul (w.continuous_toCircle.comp (hf.continuous.iterate (d + 1)))
    rw [integral_comp_iterate_mme hf k hcont]
    exact integral_circleCoboundaryRemainder_mul_comp hf (Nat.succ_pos d) φ w
  have hcross_w (k : ℕ) :
      |∫ p : UnitAddCircle, ψ.toCircle (f^[k] p) * w.toCircle p ∂(expandingCircleMME f)| ≤
        M_w * (expandingDeg f : ℝ)⁻¹ ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Function.iterate_zero_apply, pow_zero, mul_one]
      refine (abs_integral_circle_le f (ψ.continuous_toCircle.mul w.continuous_toCircle)
        (C := ‖w‖ * ‖ψ‖) fun p ↦ by
          rw [Pi.mul_apply, abs_mul, mul_comm |ψ.toCircle p| |w.toCircle p|]
          exact mul_le_mul (w.abs_toCircle_le_norm p) (ψ.abs_toCircle_le_norm p)
            (abs_nonneg _) (norm_nonneg w)).trans ?_
      have hexp1 : 1 ≤ 2 * Real.exp (expandingDistortionConst f) := by
        linarith [Real.one_le_exp (expandingDistortionConst_nonneg f)]
      have hmul := mul_le_mul_of_nonneg_right hexp1 (mul_nonneg (norm_nonneg w) (norm_nonneg ψ))
      simpa only [one_mul, M_w, mul_assoc] using hmul
    · have hKpow : (expandingDeg f : ℝ) ^ k ≠ 0 := pow_ne_zero k (by linarith)
      let χ := w.mul (circleFieldComp ψ (hf.contMDiff_one.iterate k))
      have hχ_toCircle : χ.toCircle = fun p ↦ w.toCircle p * ψ.toCircle (f^[k] p) := by
        simp only [χ, toCircle_mul, toCircle_circleFieldComp]
      have hLχ : (expandingTransferOp f)^[k] χ = ((expandingSpectralRem f)^[k] w).mul ψ := by
        have hLw : (expandingTransferOp f)^[k] w = (expandingSpectralRem f)^[k] w := by
          rw [expandingTransferOp_iterate_eq f hk_pos w]
          have hProj : expandingSpectralProj f w = 0 := by
            rw [expandingSpectralProj_apply hf, integral_circleCoboundaryPotential_eq_zero]
            exact DFunLike.ext _ _ fun _ ↦ by simp
          rw [hProj, smul_zero, zero_add]
        dsimp only [χ]
        rw [expandingTransferOp_iterate_mul_comp hf k w ψ, hLw]
      have hint := integral_expandingTransferOp_iterate hf k χ
      rw [hLχ] at hint
      simp_rw [toCircle_mul] at hint
      have hint_eq : ∫ p : UnitAddCircle,
          ψ.toCircle (f^[k] p) * w.toCircle p ∂(expandingCircleMME f) =
          (expandingDeg f : ℝ)⁻¹ ^ k * ∫ p : UnitAddCircle,
            ((expandingSpectralRem f)^[k] w).toCircle p * ψ.toCircle p
          ∂(expandingCircleMME f) := by
        simp_rw [mul_comm (ψ.toCircle (f^[k] _)) (w.toCircle _)]
        calc
          ∫ p : UnitAddCircle, w.toCircle p * ψ.toCircle (f^[k] p) ∂(expandingCircleMME f)
              = (expandingDeg f : ℝ)⁻¹ ^ k *
                  ((expandingDeg f : ℝ) ^ k *
                    ∫ p : UnitAddCircle, χ.toCircle p ∂(expandingCircleMME f)) := by
                rw [← mul_assoc, inv_pow, inv_mul_cancel₀ hKpow, one_mul, hχ_toCircle]
          _ = (expandingDeg f : ℝ)⁻¹ ^ k * ∫ p : UnitAddCircle,
                  ((expandingSpectralRem f)^[k] w).toCircle p * ψ.toCircle p
                ∂(expandingCircleMME f) := by
                rw [← hint]
      rw [hint_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (expandingDeg f : ℝ)⁻¹ ^ k)]
      have hbd := abs_integral_circle_le f
        (((expandingSpectralRem f)^[k] w).continuous_toCircle.mul ψ.continuous_toCircle)
        (C := M_w) fun p ↦ by
          rw [Pi.mul_apply, abs_mul]
          exact (mul_le_mul ((CircleC1VectorField.abs_toCircle_le_norm _ p).trans
            (norm_expandingSpectralRem_iterate_le f k w)) (ψ.abs_toCircle_le_norm p)
            (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [M_w])
      exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)
  let Δ : UnitAddCircle → ℝ := fun p ↦ w.toCircle (f^[n] p) - w.toCircle p
  have hΔ_cont : Continuous Δ :=
    (w.continuous_toCircle.comp (hf.continuous.iterate n)).sub w.continuous_toCircle
  have hΔ_bd (p : UnitAddCircle) : |Δ p| ≤ 2 * ‖w‖ := by
    dsimp only [Δ]
    exact (abs_sub _ _).trans
      ((add_le_add (w.abs_toCircle_le_norm (f^[n] p))
        (w.abs_toCircle_le_norm p)).trans_eq (two_mul _).symm)
  have hS_sq_expand (p : UnitAddCircle) :
      (S φ₀.toCircle n p) ^ 2 =
        (S ψ.toCircle n p) ^ 2 + 2 * (S ψ.toCircle n p * Δ p) + (Δ p) ^ 2 := by
    rw [hS_split p]; ring
  have hint_Sψ_sq : Integrable (fun p : UnitAddCircle ↦ (S ψ.toCircle n p) ^ 2)
      (expandingCircleMME f) := integrable_circle_of_continuous f ((hS_cont ψ n).pow 2)
  have hint_cross : Integrable (fun p : UnitAddCircle ↦ 2 * (S ψ.toCircle n p * Δ p))
      (expandingCircleMME f) :=
    integrable_circle_of_continuous f (continuous_const.mul ((hS_cont ψ n).mul hΔ_cont))
  have hint_Sψ_add : Integrable
      (fun p : UnitAddCircle ↦ (S ψ.toCircle n p) ^ 2 + 2 * (S ψ.toCircle n p * Δ p))
      (expandingCircleMME f) := hint_Sψ_sq.add hint_cross
  have hint_Δ_sq : Integrable (fun p : UnitAddCircle ↦ (Δ p) ^ 2) (expandingCircleMME f) :=
    integrable_circle_of_continuous f (hΔ_cont.pow 2)
  have hcross_eq : ∫ p : UnitAddCircle, S ψ.toCircle n p * Δ p ∂(expandingCircleMME f) =
      -∑ k ∈ Finset.range n,
        ∫ p : UnitAddCircle, ψ.toCircle (f^[k] p) * w.toCircle p ∂(expandingCircleMME f) := by
    have hrew (p : UnitAddCircle) : S ψ.toCircle n p * Δ p =
        ∑ k ∈ Finset.range n, ψ.toCircle (f^[k] p) * w.toCircle (f^[n] p) -
          ∑ k ∈ Finset.range n, ψ.toCircle (f^[k] p) * w.toCircle p := by
      dsimp only [S, Δ]
      simp_rw [mul_sub, Finset.sum_mul]
    have hint_k_fn (k : ℕ) : Integrable
        (fun p : UnitAddCircle ↦ ψ.toCircle (f^[k] p) * w.toCircle (f^[n] p))
        (expandingCircleMME f) :=
      integrable_circle_of_continuous f
        ((ψ.continuous_toCircle.comp (hf.continuous.iterate k)).mul
          (w.continuous_toCircle.comp (hf.continuous.iterate n)))
    have hint_k_w (k : ℕ) : Integrable
        (fun p : UnitAddCircle ↦ ψ.toCircle (f^[k] p) * w.toCircle p)
        (expandingCircleMME f) :=
      integrable_circle_of_continuous f
        ((ψ.continuous_toCircle.comp (hf.continuous.iterate k)).mul w.continuous_toCircle)
    have hint_prod_fn : Integrable (fun p : UnitAddCircle ↦
        ∑ k ∈ Finset.range n, ψ.toCircle (f^[k] p) * w.toCircle (f^[n] p))
        (expandingCircleMME f) :=
      integrable_finsetSum _ fun k _ ↦ hint_k_fn k
    have hint_prod_w : Integrable (fun p : UnitAddCircle ↦
        ∑ k ∈ Finset.range n, ψ.toCircle (f^[k] p) * w.toCircle p)
        (expandingCircleMME f) :=
      integrable_finsetSum _ fun k _ ↦ hint_k_w k
    simp_rw [hrew]
    rw [integral_sub hint_prod_fn hint_prod_w,
      integral_finsetSum _ fun k _ ↦ hint_k_fn k,
      integral_finsetSum _ fun k _ ↦ hint_k_w k,
      Finset.sum_eq_zero hcross_fn, zero_sub]
  have hcross_bd :
      |∫ p : UnitAddCircle, S ψ.toCircle n p * Δ p ∂(expandingCircleMME f)| ≤
        M_w / (1 - (expandingDeg f : ℝ)⁻¹) := by
    rw [hcross_eq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hcross_w k).trans
      ?_)
    rw [← Finset.mul_sum]
    have hgeom : ∑ k ∈ Finset.range n, (expandingDeg f : ℝ)⁻¹ ^ k ≤
        (1 - (expandingDeg f : ℝ)⁻¹)⁻¹ :=
      ((summable_geometric_of_lt_one hinv_nn hinv_lt).sum_le_tsum (Finset.range n)
        fun _ _ ↦ pow_nonneg hinv_nn _).trans_eq (tsum_geometric_of_lt_one hinv_nn hinv_lt)
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
  have hΔ_sq_bd : |∫ p : UnitAddCircle, (Δ p) ^ 2 ∂(expandingCircleMME f)| ≤ (2 * ‖w‖) ^ 2 :=
    abs_integral_circle_le f (hΔ_cont.pow 2) fun p ↦ by
      rw [Pi.pow_apply, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd p) 2
  have hdiff_eq :
      (n : ℝ)⁻¹ * ∫ p : UnitAddCircle, (S φ₀.toCircle n p) ^ 2 ∂(expandingCircleMME f) -
          circleAsymptoticVariance f φ =
        (n : ℝ)⁻¹ * (2 * ∫ p : UnitAddCircle, S ψ.toCircle n p * Δ p ∂(expandingCircleMME f) +
          ∫ p : UnitAddCircle, (Δ p) ^ 2 ∂(expandingCircleMME f)) := by
    simp_rw [hS_sq_expand]
    rw [integral_add hint_Sψ_add hint_Δ_sq, integral_add hint_Sψ_sq hint_cross,
      integral_const_mul, hψ_sq_int]
    field_simp [hn_pos.ne']
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hn_pos.le
  rw [abs_mul, abs_of_nonneg zero_le_two]
  linarith [hcross_bd, hΔ_sq_bd]

/-- Convergence of the normalized Birkhoff variance
$n^{-1} \int_{\mathbb{S}} (S_n \bar{\varphi}_0)^2\, d\mu_f \to \sigma_f^2(\varphi)$ as
$n \to \infty$ for every $C^2$ expanding circle map $f$ and $\varphi \in C^1(\mathbb{S}^1)$. -/
theorem tendsto_birkhoff_variance_circleAsymptoticVariance
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    (φ : CircleC1VectorField) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ p : UnitAddCircle,
      (∑ k ∈ Finset.range n,
        (φ - expandingSpectralProj f φ).toCircle (f^[k] p)) ^ 2 ∂(expandingCircleMME f))
      atTop (𝓝 (circleAsymptoticVariance f φ)) := by
  obtain ⟨C, _, hbd⟩ := abs_birkhoff_variance_sub_circleAsymptoticVariance_le hf φ
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  simpa only [Real.norm_eq_abs] using hbd n hn

/-- Any coboundary $\varphi - \Pi_f \varphi = w \circ f - w$ ($w \in C^1(\mathbb{S}^1)$) has
vanishing asymptotic variance $\sigma_f^2(\varphi) = 0$. -/
theorem circleAsymptoticVariance_eq_zero_of_coboundary {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {φ w : CircleC1VectorField}
    (hw : φ - expandingSpectralProj f φ = circleFieldComp w hf.contMDiff_one - w) :
    circleAsymptoticVariance f φ = 0 := by
  let φ₀ := φ - expandingSpectralProj f φ
  have hrel (p : UnitAddCircle) : φ₀.toCircle p = w.toCircle (f p) - w.toCircle p := by
    have hp := congrArg (fun g : CircleC1VectorField ↦ g.toCircle p) hw
    dsimp only [φ₀]
    simp only [toCircle_sub]
    simp only [toCircle_sub, toCircle_circleFieldComp] at hp
    exact hp
  have htele (n : ℕ) (p : UnitAddCircle) :
      ∑ k ∈ Finset.range n, φ₀.toCircle (f^[k] p) = w.toCircle (f^[n] p) - w.toCircle p := by
    simp_rw [hrel]
    have h := Finset.sum_range_sub (fun k ↦ w.toCircle (f^[k] p)) n
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h
  have hcont_sub (n : ℕ) : Continuous
      (fun p : UnitAddCircle ↦ (w.toCircle (f^[n] p) - w.toCircle p) ^ 2) :=
    ((w.continuous_toCircle.comp (hf.continuous.iterate n)).sub w.continuous_toCircle).pow 2
  have hbd (n : ℕ) :
      |(n : ℝ)⁻¹ * ∫ p : UnitAddCircle,
          (∑ k ∈ Finset.range n, φ₀.toCircle (f^[k] p)) ^ 2 ∂(expandingCircleMME f)| ≤
        (n : ℝ)⁻¹ * (2 * ‖w‖) ^ 2 := by
    simp_rw [htele]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_mul_of_nonneg_left (abs_integral_circle_le f (hcont_sub n) fun p ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans
        ((add_le_add (w.abs_toCircle_le_norm (f^[n] p))
          (w.abs_toCircle_le_norm p)).trans_eq (two_mul _).symm)) 2
  have hzero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ p : UnitAddCircle,
      (∑ k ∈ Finset.range n, φ₀.toCircle (f^[k] p)) ^ 2 ∂(expandingCircleMME f))
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by simpa only [Real.norm_eq_abs] using hbd n)
      (((tendsto_const_nhds (x := (2 * ‖w‖) ^ 2)).div_atTop
        tendsto_natCast_atTop_atTop).congr fun n ↦ by ring)
  exact tendsto_nhds_unique (tendsto_birkhoff_variance_circleAsymptoticVariance hf φ) hzero

end AsymptoticVariance

section LogDerivRigidity

private noncomputable def circleLogDerivAux {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : CircleC1VectorField where
  toFun x := Real.log (deriv (circleMapLift f) x)
  periodic x := by
    dsimp only
    rw [periodic_deriv_circleMapLift f x]
  contDiff := by
    have hd : ContDiff ℝ 1 (deriv (circleMapLift f)) :=
      (contDiff_succ_iff_deriv.mp (hf.contDiff_circleMapLift :
        ContDiff ℝ (1 + 1) (circleMapLift f))).2.2
    exact hd.log fun x ↦ (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift x)).ne'

/-- Log-derivative observable $x \mapsto \log(\tilde{f}'(x))$ in $C^1(\mathbb{S}^1)$ for a $C^2$
expanding circle map $f$, and $0$ otherwise. -/
noncomputable def circleLogDeriv (f : UnitAddCircle → UnitAddCircle) : CircleC1VectorField :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun hf ↦ circleLogDerivAux hf) (fun _ ↦ 0)

/-- Definitional pointwise characterization of `Dynamics.circleLogDeriv`. -/
lemma circleLogDeriv_def (f : UnitAddCircle → UnitAddCircle) (x : ℝ) :
    circleLogDeriv f x = @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
      (fun _ ↦ Real.log (deriv (circleMapLift f) x)) (fun _ ↦ 0) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [circleLogDeriv, dite_eq_left_of_eq_true (eq_true hf),
      dite_eq_left_of_eq_true (eq_true hf)]
    rfl
  · rw [circleLogDeriv, dite_eq_right_of_eq_false (eq_false hf),
      dite_eq_right_of_eq_false (eq_false hf), CircleC1VectorField.zero_apply]

/-- On any map that is not $C^2$ expanding, `circleLogDeriv f = 0`. -/
theorem circleLogDeriv_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) : circleLogDeriv f = 0 := by
  rw [circleLogDeriv, dite_eq_right_of_eq_false (eq_false hf)]

/-- The log-derivative of the identity circle map vanishes identically. -/
@[simp] theorem circleLogDeriv_id : circleLogDeriv id = 0 := by
  refine circleLogDeriv_of_not_isExpandingCircleMap fun hid ↦ ?_
  have h1 := hid.one_lt_deriv_circleMapLift 0
  have h2 : deriv (circleMapLift id) 0 = 1 := by
    rw [← circleDeriv_coe, show ((0 : ℝ) : UnitAddCircle) = 0 by rfl, circleDeriv_id]
  linarith

/-- Pointwise evaluation of `Dynamics.circleLogDeriv f` when $f$ is $C^2$ expanding. -/
theorem circleLogDeriv_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (x : ℝ) :
    circleLogDeriv f x = Real.log (deriv (circleMapLift f) x) := by
  rw [circleLogDeriv_def, dite_eq_left_of_eq_true (eq_true hf)]

/-- Quotient evaluation of `Dynamics.circleLogDeriv f` on `UnitAddCircle`:
`(circleLogDeriv f).toCircle p = Real.log (circleDeriv f p)`. -/
theorem toCircle_circleLogDeriv {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (p : UnitAddCircle) :
    (circleLogDeriv f).toCircle p = Real.log (circleDeriv f p) := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [CircleC1VectorField.toCircle_coe, circleLogDeriv_apply hf x, circleDeriv_coe]

/-- Derivative formula $(\log \tilde{f}')'(x) = \tilde{f}''(x) / \tilde{f}'(x)$ for
`circleLogDeriv f`. -/
theorem deriv_circleLogDeriv_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (x : ℝ) :
    deriv (circleLogDeriv f) x =
      deriv (deriv (circleMapLift f)) x / deriv (circleMapLift f) x := by
  have hd : DifferentiableAt ℝ (deriv (circleMapLift f)) x :=
    (hf.contDiff_circleMapLift.differentiable_deriv_two x)
  have hfun : ⇑(circleLogDeriv f) = fun t ↦ Real.log (deriv (circleMapLift f) t) :=
    funext (circleLogDeriv_apply hf)
  rw [hfun]
  exact (hd.hasDerivAt.log (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift x)).ne').deriv

private lemma lift_add_nat_coe {Ψ : ℝ → ℝ} (hper : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) (x : ℝ) :
    ∀ k : ℕ, Ψ (x + k) = Ψ x + k
  | 0 => by simp
  | k + 1 => by push_cast; rw [← add_assoc, hper, lift_add_nat_coe hper]; ring

/-- If the log-derivative `circleLogDeriv f` of a $C^2$ expanding circle map $f$ is cohomologous
to a constant $c$ via a $C^1$ potential $w$, i.e.
$\log \tilde{f}' - c = w \circ f - w$, then $f$ is $C^2$-conjugate to
`circleMulMap (expandingDeg f)`. -/
theorem isSmoothlyConjugateCircleMap_two_of_circleLogDeriv_coboundary
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {c : ℝ}
    {w : CircleC1VectorField}
    (hw : circleLogDeriv f - CircleC1VectorField.const c =
      circleFieldComp w hf.contMDiff_one - w) :
    IsSmoothlyConjugateCircleMap 2 f (circleMulMap (expandingDeg f)) := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  let ρ₀ : ℝ → ℝ := fun t ↦ Real.exp (-w t)
  have hρ₀_cd : ContDiff ℝ 1 ρ₀ := w.contDiff.neg.exp
  have hρ₀_per : Periodic ρ₀ 1 := fun t ↦ by dsimp only [ρ₀]; rw [w.map_add_one t]
  let I₀ : ℝ := ∫ t in (0 : ℝ)..1, ρ₀ t
  have hI₀_pos : 0 < I₀ :=
    intervalIntegral.integral_pos zero_lt_one hρ₀_cd.continuous.continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩
  let c₀ : ℝ := I₀⁻¹
  let ρ : ℝ → ℝ := fun t ↦ c₀ * ρ₀ t
  have hρ_cd : ContDiff ℝ 1 ρ := contDiff_const.mul hρ₀_cd
  have hρ_per : Periodic ρ 1 := fun t ↦ by dsimp only [ρ]; rw [hρ₀_per t]
  have hρ_pos : ∀ t : ℝ, 0 < ρ t := fun t ↦ mul_pos (inv_pos.mpr hI₀_pos) (Real.exp_pos _)
  have hρ_int : ∫ t in (0 : ℝ)..1, ρ t = 1 := by
    dsimp only [ρ, c₀]
    rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hI₀_pos.ne']
  let Ψ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ρ t
  have hΨ_hd (x : ℝ) : HasDerivAt Ψ (ρ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hρ_cd.continuous.intervalIntegrable 0 x)
      (hρ_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hρ_cd.continuous.continuousAt
  have hΨ_deriv : deriv Ψ = ρ := funext fun x ↦ (hΨ_hd x).deriv
  have hΨ_diff : Differentiable ℝ Ψ := fun x ↦ (hΨ_hd x).differentiableAt
  have hΨ_cd2 : ContDiff ℝ 2 Ψ := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨hΨ_diff, fun h ↦ absurd h (by simp), hΨ_deriv ▸ hρ_cd⟩
  have hΨ_per (x : ℝ) : Ψ (x + 1) = Ψ x + 1 := by
    dsimp only [Ψ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hρ_cd.continuous.intervalIntegrable 0 x) (hρ_cd.continuous.intervalIntegrable x (x + 1)),
      hρ_per.intervalIntegral_add_eq x 0, zero_add, hρ_int]
  have hΨ_pos (x : ℝ) : 0 < deriv Ψ x := by rw [hΨ_deriv]; exact hρ_pos x
  have hlog (x : ℝ) : Real.log (deriv (circleMapLift f) x) = c + w (circleMapLift f x) - w x := by
    have hx := DFunLike.congr_fun hw x
    rw [CircleC1VectorField.sub_apply, CircleC1VectorField.sub_apply, circleLogDeriv_apply hf x,
      CircleC1VectorField.const_apply, circleFieldComp_apply, ← hF.semiconj x,
      w.toCircle_coe] at hx
    linarith
  have hF_deriv_eq (x : ℝ) :
      deriv (circleMapLift f) x =
        Real.exp c * Real.exp (w (circleMapLift f x)) * Real.exp (-w x) := by
    rw [← Real.exp_log (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift x)), hlog x,
      show c + w (circleMapLift f x) - w x = c + w (circleMapLift f x) + (-w x) by ring,
      Real.exp_add, Real.exp_add]
  have hode (x : ℝ) : ρ (circleMapLift f x) * deriv (circleMapLift f) x = Real.exp c * ρ x := by
    calc
      ρ (circleMapLift f x) * deriv (circleMapLift f) x
          = c₀ * Real.exp c *
              ((Real.exp (-w (circleMapLift f x)) * Real.exp (w (circleMapLift f x))) *
                Real.exp (-w x)) := by
            rw [hF_deriv_eq x]
            dsimp only [ρ, ρ₀]
            ring
      _ = Real.exp c * ρ x := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            dsimp only [ρ, ρ₀]
            ring
  have hF_diff : Differentiable ℝ (circleMapLift f) :=
    hf.contDiff_circleMapLift.differentiable (by decide)
  let G : ℝ → ℝ := fun x ↦ Ψ (circleMapLift f x) - Real.exp c * Ψ x
  have hG_hd (x : ℝ) : HasDerivAt G 0 x := by
    have hcomp := (hΨ_hd (circleMapLift f x)).comp x (hF_diff x).hasDerivAt
    have hsub := hcomp.sub ((hΨ_hd x).const_mul (Real.exp c))
    exact hsub.congr_deriv (by rw [hode x, sub_self])
  have hG_const (x : ℝ) : G x = G 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hG_hd t).differentiableAt) (fun t ↦ (hG_hd t).deriv) x 0
  let d : ℝ := G 0
  have hΨ_semi (x : ℝ) : Ψ (circleMapLift f x) = Real.exp c * Ψ x + d := by
    have := hG_const x; dsimp only [G, d] at this; linarith
  have hF_per (x : ℝ) : circleMapLift f (x + 1) = circleMapLift f x + (expandingDeg f : ℕ) := by
    rw [hF.map_add_one_eq_add_degree, ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg]
    norm_cast
  have hexp_c : Real.exp c = (expandingDeg f : ℝ) := by
    have h1 := hΨ_semi (0 + 1)
    rw [hF_per 0, lift_add_nat_coe hΨ_per, hΨ_per 0, hΨ_semi 0] at h1
    linarith
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hK1_ne : (expandingDeg f : ℝ) - 1 ≠ 0 := by linarith
  let Ψ₁ : ℝ → ℝ := fun x ↦ Ψ x + d / ((expandingDeg f : ℝ) - 1)
  refine (isSmoothlyConjugateCircleMap_circleMulMap_iff_exact (by decide) hf).mpr
    ⟨Ψ₁, hΨ_cd2.add contDiff_const, fun x ↦ by dsimp only [Ψ₁]; rw [hΨ_per x]; ring,
      fun x ↦ by dsimp only [Ψ₁]; rw [deriv_add_const]; exact hΨ_pos x, fun x ↦ ?_⟩
  dsimp only [Ψ₁]
  rw [hΨ_semi x, hexp_c]
  field_simp [hK1_ne]
  ring

/-- If a $C^2$ expanding circle map $f$ is $C^2$-conjugate to `circleMulMap (expandingDeg f)`,
then the asymptotic variance of its log-derivative vanishes:
$\sigma_f^2(\log \tilde{f}') = 0$. -/
theorem circleAsymptoticVariance_circleLogDeriv_eq_zero_of_isSmoothlyConjugate
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    (hconj : IsSmoothlyConjugateCircleMap 2 f (circleMulMap (expandingDeg f))) :
    circleAsymptoticVariance f (circleLogDeriv f) = 0 := by
  obtain ⟨Ψ, hΨ_cd, hΨ_per, hΨ_pos, hΨ_eq⟩ :=
    (isSmoothlyConjugateCircleMap_circleMulMap_iff_exact (by decide) hf).mp hconj
  have hg_per : Periodic (deriv Ψ) 1 := fun x ↦ by
    rw [← deriv_comp_add_const Ψ 1 x, show (fun u ↦ Ψ (u + 1)) = fun u ↦ Ψ u + 1 from
      funext hΨ_per, deriv_add_const]
  have hg_cd : ContDiff ℝ 1 (deriv Ψ) :=
    (contDiff_succ_iff_deriv.mp (hΨ_cd : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞ω) Ψ)).2.2
  let w : CircleC1VectorField :=
    { toFun := fun x ↦ -Real.log (deriv Ψ x)
      periodic := fun x ↦ by dsimp only; rw [hg_per x]
      contDiff := (hg_cd.log fun x ↦ (hΨ_pos x).ne').neg }
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hF_diff : Differentiable ℝ (circleMapLift f) :=
    hf.contDiff_circleMapLift.differentiable (by decide)
  have hΨ_diff : Differentiable ℝ Ψ := hΨ_cd.differentiable (by decide)
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hK0 : (0 : ℝ) < expandingDeg f := by linarith
  have hderiv_chain (x : ℝ) :
      deriv Ψ (circleMapLift f x) * deriv (circleMapLift f) x =
        (expandingDeg f : ℝ) * deriv Ψ x := by
    have hL := (hΨ_diff (circleMapLift f x)).hasDerivAt.comp x (hF_diff x).hasDerivAt
    have hR := (hΨ_diff x).hasDerivAt.const_mul (expandingDeg f : ℝ)
    rw [show Ψ ∘ circleMapLift f = fun t ↦ (expandingDeg f : ℝ) * Ψ t from funext hΨ_eq] at hL
    exact hL.unique hR
  have hcob_const :
      circleLogDeriv f - CircleC1VectorField.const (Real.log (expandingDeg f : ℝ)) =
        circleFieldComp w hf.contMDiff_one - w := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [CircleC1VectorField.sub_apply, CircleC1VectorField.sub_apply, circleLogDeriv_apply hf x,
      CircleC1VectorField.const_apply, circleFieldComp_apply, ← hF.semiconj x, w.toCircle_coe]
    have hlog := congrArg Real.log (hderiv_chain x)
    rw [Real.log_mul (hΨ_pos _).ne' (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift x)).ne',
      Real.log_mul hK0.ne' (hΨ_pos x).ne'] at hlog
    change Real.log (deriv (circleMapLift f) x) - Real.log (expandingDeg f : ℝ) =
      (-Real.log (deriv Ψ (circleMapLift f x))) - (-Real.log (deriv Ψ x))
    linarith
  have hmean_cob :
      ∫ p : UnitAddCircle,
          (circleFieldComp w hf.contMDiff_one - w).toCircle p ∂(expandingCircleMME f) = 0 := by
    simp_rw [toCircle_sub, toCircle_circleFieldComp w hf.contMDiff_one]
    have hint_wf : Integrable (fun p : UnitAddCircle ↦ w.toCircle (f p))
        (expandingCircleMME f) :=
      integrable_circle_of_continuous f (w.continuous_toCircle.comp hf.continuous)
    have hint_w : Integrable (fun p : UnitAddCircle ↦ w.toCircle p) (expandingCircleMME f) :=
      integrable_circle_of_continuous f w.continuous_toCircle
    rw [integral_sub hint_wf hint_w, integral_comp_mme hf w.continuous_toCircle, sub_self]
  have hproj : expandingSpectralProj f (circleLogDeriv f) =
      CircleC1VectorField.const (Real.log (expandingDeg f : ℝ)) := by
    have hmean_eq :
        ∫ p : UnitAddCircle, (circleLogDeriv f).toCircle p ∂(expandingCircleMME f) =
          Real.log (expandingDeg f : ℝ) := by
      have h0 := congrArg (fun g : CircleC1VectorField ↦
        ∫ p : UnitAddCircle, g.toCircle p ∂(expandingCircleMME f)) hcob_const
      have hint_ld : Integrable (fun p : UnitAddCircle ↦ (circleLogDeriv f).toCircle p)
          (expandingCircleMME f) :=
        integrable_circle_of_continuous f (circleLogDeriv f).continuous_toCircle
      have hint_c : Integrable (fun _ : UnitAddCircle ↦ Real.log (expandingDeg f : ℝ))
          (expandingCircleMME f) :=
        integrable_circle_of_continuous f continuous_const
      rw [hmean_cob, toCircle_sub, toCircle_const, integral_sub hint_ld hint_c,
        integral_circle_const] at h0
      linarith
    rw [expandingSpectralProj_apply hf, hmean_eq]
  exact circleAsymptoticVariance_eq_zero_of_coboundary hf (hproj.symm ▸ hcob_const)

/-- Complete log-derivative rigidity equivalence ($2 \le r \le \omega$): a $C^r$ expanding circle
map $f$ satisfies $\sigma_f^2(\log \tilde{f}') = 0$ if and only if $f$ is $C^r$-conjugate to
`circleMulMap (expandingDeg f)`. -/
theorem circleAsymptoticVariance_circleLogDeriv_eq_zero_iff {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    circleAsymptoticVariance f (circleLogDeriv f) = 0 ↔
      IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f)) := by
  have hf2 : IsExpandingCircleMap 2 f := hf.mono_regularity (by decide) hr
  refine ⟨fun h0 ↦ ?_, fun hconj ↦ ?_⟩
  · have hcob := (circleAsymptoticVariance_eq_zero_iff hf2 (circleLogDeriv f)).mp h0
    rw [expandingSpectralProj_apply hf2] at hcob
    exact isSmoothlyConjugateCircleMap_of_two hr hf
      (isSmoothlyConjugateCircleMap_two_of_circleLogDeriv_coboundary hf2 hcob)
  · exact circleAsymptoticVariance_circleLogDeriv_eq_zero_of_isSmoothlyConjugate hf2
      (hconj.mono_regularity hr)

/-- Strict positivity of the log-derivative asymptotic variance: every $C^r$
($2 \le r \le \omega$) expanding circle map not $C^r$-conjugate to
`circleMulMap (expandingDeg f)` has $0 < \sigma_f^2(\log \tilde{f}')$. -/
theorem circleAsymptoticVariance_circleLogDeriv_pos {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    0 < circleAsymptoticVariance f (circleLogDeriv f) :=
  lt_of_le_of_ne (circleAsymptoticVariance_nonneg f (circleLogDeriv f))
    (fun h0 ↦ hnc ((circleAsymptoticVariance_circleLogDeriv_eq_zero_iff hr hf).mp h0.symm))

end LogDerivRigidity

section Witnesses

/-- Linear witness: every linear multiplication map `circleMulMap m` ($m \ge 2$) has zero
log-derivative asymptotic variance. -/
theorem circleAsymptoticVariance_circleMulMap_circleLogDeriv {m : ℕ} (hm : 2 ≤ m) :
    circleAsymptoticVariance (circleMulMap m) (circleLogDeriv (circleMulMap m)) = 0 := by
  have hf := isExpandingCircleMap_two_circleMulMap hm
  rw [circleAsymptoticVariance_circleLogDeriv_eq_zero_iff le_rfl hf]
  exact isSmoothlyConjugateCircleMap_of_two_circleMulMap 2 le_rfl hm

/-- Non-linearizable analytic witness: `sinCosExpandingMap` has strictly positive log-derivative
asymptotic variance. -/
theorem circleAsymptoticVariance_sinCosExpandingMap_pos :
    0 < circleAsymptoticVariance sinCosExpandingMap (circleLogDeriv sinCosExpandingMap) :=
  circleAsymptoticVariance_circleLogDeriv_pos le_rfl isExpandingCircleMap_two_sinCosExpandingMap
    not_isSmoothlyConjugateCircleMap_two_sinCosExpandingMap.1

end Witnesses

end Dynamics

end
