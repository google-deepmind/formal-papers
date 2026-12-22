/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.TwistedTransferOperator

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Twisted Spectral Projections and Perturbed Spectral Gap on the Circle

Perturbed dual eigenfunctionals $\ell_{f, \eta, t}$, rank-one spectral projections
$\hat{\Pi}_{f, \eta, t}$, perturbed remainders $\hat{Q}_{f, \eta, t} =
\hat{\mathcal{L}}_{t, \eta} - \kappa(t) \hat{\Pi}_{f, \eta, t}$, iterated spectral decomposition
$\hat{\mathcal{L}}_{t, \eta}^n = \kappa(t)^n \hat{\Pi}_{t, \eta} + \hat{Q}_{t, \eta}^n$,
operator-norm perturbation bounds, uniform geometric spectral-gap decay
$\|\hat{Q}_{t, \eta}^n \varphi\|_1 \le 2 (2 e^{D(f)} + 1)^m \xi^n \|\varphi\|_1$, and concrete
linear and real-analytic examples, proved unconditionally under standard Lean axioms.

## Main definitions

- `Dynamics.twistedEigenDual`: perturbed dual eigenfunctional $\ell_{f, \eta, t}$ on
  $|t| \le \delta(f, \eta)$.
- `Dynamics.twistedSpectralProj`: perturbed rank-one spectral projection
  $\hat{\Pi}_{f, \eta, t}(\varphi) = (\ell_t(\varphi) / \ell_t(v_t)) v_t$.
- `Dynamics.twistedSpectralRem`: perturbed spectral remainder
  $\hat{Q}_{f, \eta, t} = \hat{\mathcal{L}}_{t, \eta} - \kappa(t) \hat{\Pi}_{f, \eta, t}$.

## Main results

- `Dynamics.twistedEigenDual_one`, `Dynamics.twistedEigenDual_zero`,
  `Dynamics.norm_twistedEigenDual_sub_integral_le`, `Dynamics.norm_twistedEigenDual_le`,
  `Dynamics.norm_twistedEigenDual_eigenfunction_sub_one_le`,
  `Dynamics.norm_twistedEigenDual_eigenfunction_sub_one_le_half`,
  `Dynamics.twistedEigenDual_comp_twistedTransferOp`: normalization, perturbation bounds,
  quadratic pairing bound, and dual eigenfunctional identity for $\ell_t$.
- `Dynamics.twistedSpectralProj_apply`, `Dynamics.twistedSpectralProj_zero`,
  `Dynamics.twistedSpectralProj_eigenfunction`, `Dynamics.twistedSpectralProj_idem`,
  `Dynamics.twistedTransferOp_comp_twistedSpectralProj`,
  `Dynamics.twistedSpectralProj_comp_twistedTransferOp`: rank-one evaluation, unperturbed
  specialization, idempotence, and commutation identities.
- `Dynamics.twistedSpectralRem_def`, `Dynamics.twistedSpectralRem_apply`,
  `Dynamics.twistedSpectralRem_zero`, `Dynamics.twistedSpectralProj_comp_twistedSpectralRem`,
  `Dynamics.twistedSpectralRem_comp_twistedSpectralProj`, `Dynamics.twistedTransferOp_iterate_eq`:
  remainder orthogonality and iterated spectral decomposition.
- `Dynamics.norm_twistedSpectralProj_sub_le`, `Dynamics.norm_twistedSpectralProj_sub_const_le`,
  `Dynamics.norm_twistedSpectralProj_one_sub_one_le`, `Dynamics.opNorm_twistedSpectralRem_sub_le`,
  `Dynamics.norm_twistedSpectralRem_iterate_le`: perturbation estimates and geometric spectral-gap
  decay.
- `Dynamics.norm_twistedSpectralRem_circleMulMap_sinTwoPi_iterate_le`,
  `Dynamics.norm_twistedSpectralProj_sinCos_one_sub_one_le`,
  `Dynamics.norm_twistedSpectralRem_sinCos_iterate_le`: concrete linear and real-analytic
  examples.

## References

- V. Baladi, *Positive Transfer Operators and Decay of Correlations*, World Scientific,
  Singapore, 2000, ISBN `978-981-02-3328-0`, `doi:10.1142/3657`.
- M. Pollicott, *A complex Ruelle-Perron-Frobenius theorem and two counterexamples*, Ergodic Theory
  and Dynamical Systems (1984), `doi:10.1017/s0143385700002327`.
- Y. Guivarc'h and J. Hardy, *Théorèmes limites pour une classe de chaînes de Markov et
  applications aux difféomorphismes d'Anosov*, Ann. Inst. Henri Poincaré Probab. Statist. (1988).
- G. Keller and C. Liverani, *Stability of the spectrum for transfer operators*, Ann. Sc. Norm.
  Super. Pisa (1999).
- S. Gouëzel, *Characterization of weak convergence of Birkhoff sums for Gibbs-Markov maps*,
  Israel J. Math. (2010), `doi:10.1007/s11856-010-0092-z`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, ISBN `978-0-521-34187-5`, `doi:10.1017/cbo9780511809187`.
- P. Walters, *An Introduction to Ergodic Theory*, Springer, New York, 1982,
  ISBN `978-0-387-95152-2`, `doi:10.1007/978-1-4612-5775-2`.
* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).

## Tags

transfer operator, spectral projection, spectral gap, expanding circle map, twisted operator
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section Helpers

private lemma circle_funext_coe {E : Type*} {g h : UnitAddCircle → E}
    (hc : ∀ x : ℝ, g (x : UnitAddCircle) = h (x : UnitAddCircle)) : g = h :=
  funext fun p ↦ by induction p using QuotientAddGroup.induction_on with | H x => exact hc x

private lemma integrable_circle {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddCircle → UnitAddCircle) {g : UnitAddCircle → E} (hg : Continuous g) :
    Integrable g (expandingCircleMME f) :=
  have := isProbabilityMeasure_expandingCircleMME f
  hg.integrable_of_hasCompactSupport (.of_compactSpace g)

private lemma integral_circle_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : UnitAddCircle → UnitAddCircle) (c : E) :
    ∫ _ : UnitAddCircle, c ∂(expandingCircleMME f) = c := by
  have := isProbabilityMeasure_expandingCircleMME f
  simp

private lemma expandingDeg_ne_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : (expandingDeg f : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by have := hf.two_le_expandingDeg; omega)

private lemma exp_dist_ge_one (f : UnitAddCircle → UnitAddCircle) :
    1 ≤ Real.exp (expandingDistortionConst f) :=
  Real.one_le_exp (expandingDistortionConst_nonneg f)

private lemma const_eq_smul_one (c : ℂ) :
    CircleC1ComplexMap.const c = c • (1 : CircleC1ComplexMap) :=
  CircleC1ComplexMap.ext_apply fun _ ↦ by simp

private lemma contraction_ball_bound {E : Type*} [NormedAddCommGroup E] (F : E → E) {x : E}
    {C : ℝ} (hF : dist (F x) (F 0) ≤ (1 / 2 : ℝ) * dist x 0) (h0 : ‖F 0‖ ≤ C) :
    ‖F x‖ ≤ (1 / 2 : ℝ) * ‖x‖ + C := by
  rw [dist_eq_norm, dist_zero_right] at hF
  have h := norm_add_le (F x - F 0) (F 0)
  rw [sub_add_cancel] at h
  linarith

private noncomputable def halfContractionPt {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {S : Set E} (hS : IsClosed S) (h0 : (0 : E) ∈ S) (F : E → E)
    (hmap : Set.MapsTo F S S)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ (1 / 2 : ℝ) * dist x y) :
    {w : E // w ∈ S ∧ F w = w ∧ ‖w‖ ≤ 2 * ‖F 0‖} := by
  let K : ContractingWith (1 / 2 : NNReal) (hmap.restrict F S S) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦
      (show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num) ▸ hdist a.val a.property b.val b.property⟩
  let w := ContractingWith.efixedPoint' F hS.isComplete hmap K 0 h0 (edist_ne_top _ _)
  have hm := ContractingWith.efixedPoint_mem' hS.isComplete hmap K h0 (edist_ne_top _ _)
  have hfp := ContractingWith.efixedPoint_isFixedPt' hS.isComplete hmap K h0 (edist_ne_top _ _)
  have hbd := contraction_ball_bound F (hdist _ hm _ h0) le_rfl
  rw [hfp] at hbd
  exact ⟨w, hm, hfp, by dsimp only [w]; linarith⟩

private noncomputable def phaseCExp (η : CircleC1VectorField) (t : ℝ) : CircleC1ComplexMap :=
  CircleC1ComplexMap.cexp ((Complex.I * t) • CircleC1ComplexMap.ofReal η)

private noncomputable def idSubProj (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  ContinuousLinearMap.id ℂ CircleC1ComplexMap - expandingSpectralProjComplex f

private noncomputable def mmeFunctionalCLM (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] ℂ := LinearMap.mkContinuous
  { toFun := fun φ ↦ ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f)
    map_add' := fun φ ψ ↦ by
      rw [show (φ + ψ).toCircle = fun p ↦ φ.toCircle p + ψ.toCircle p from circle_funext_coe
        fun _ ↦ by simp, integral_add (integrable_circle f φ.continuous_toCircle)
        (integrable_circle f ψ.continuous_toCircle)]
    map_smul' := fun c φ ↦ by
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [show (c • φ).toCircle = fun p ↦ c * φ.toCircle p from circle_funext_coe fun _ ↦ by
        simp, integral_const_mul] }
  1 fun φ ↦ (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_circle f φ.continuous_toCircle).norm (integrable_circle f continuous_const)
    φ.norm_toCircle_le_norm).trans_eq ((integral_circle_const f ‖φ‖).trans (one_mul _).symm))

private lemma mmeFunctionalCLM_apply_le (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : ‖mmeFunctionalCLM f φ‖ ≤ ‖φ‖ :=
  ((mmeFunctionalCLM f).le_opNorm φ).trans
    (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private lemma mmeFunctionalCLM_one (f : UnitAddCircle → UnitAddCircle) :
    mmeFunctionalCLM f 1 = 1 := by
  change ∫ p, (1 : CircleC1ComplexMap).toCircle p ∂(expandingCircleMME f) = 1
  rw [show (1 : CircleC1ComplexMap).toCircle = fun _ ↦ (1 : ℂ) from circle_funext_coe fun _ ↦ by
    simp, integral_circle_const]

private lemma mmeFunctionalCLM_expandingTransferOpComplex {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) : mmeFunctionalCLM f
      (((expandingDeg f : ℂ)⁻¹) • expandingTransferOpComplex f φ) = mmeFunctionalCLM f φ := by
  change ∫ p, (((expandingDeg f : ℂ)⁻¹) • expandingTransferOpComplex f φ).toCircle p
    ∂(expandingCircleMME f) = ∫ p, φ.toCircle p ∂(expandingCircleMME f)
  rw [show (((expandingDeg f : ℂ)⁻¹) • expandingTransferOpComplex f φ).toCircle = fun p ↦
    (expandingDeg f : ℂ)⁻¹ * (expandingTransferOpComplex f φ).toCircle p from circle_funext_coe
      fun _ ↦ by simp, integral_const_mul, integral_expandingTransferOpComplex hf, ← mul_assoc,
    inv_mul_cancel₀ (expandingDeg_ne_zero hf), one_mul]

private lemma expandingSpectralProjComplex_eq_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {φ : CircleC1ComplexMap} (hφ : mmeFunctionalCLM f φ = 0) :
    expandingSpectralProjComplex f φ = 0 := by
  rw [expandingSpectralProjComplex_apply hf]
  change CircleC1ComplexMap.const (mmeFunctionalCLM f φ) = 0
  rw [hφ, ← CircleC1ComplexMap.zero_eq_const]

private lemma norm_idSubProj_apply_le (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : ‖idSubProj f φ‖ ≤ 2 * ‖φ‖ := by
  rw [idSubProj, sub_apply, ContinuousLinearMap.coe_id', id_eq]
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingSpectralProjComplex_apply hf]
    change ‖φ - CircleC1ComplexMap.const (mmeFunctionalCLM f φ)‖ ≤ 2 * ‖φ‖
    linarith [(CircleC1ComplexMap.norm_const (mmeFunctionalCLM f φ)).trans_le
      (mmeFunctionalCLM_apply_le f φ),
      norm_sub_le φ (CircleC1ComplexMap.const (mmeFunctionalCLM f φ))]
  · rw [expandingSpectralProjComplex_of_not_isExpandingCircleMap hf, zero_apply, sub_zero]
    linarith [norm_nonneg φ]

private lemma radius_scaled_norm_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : 1024 * (twistedDecayStep f : ℝ) *
      (2 * Real.exp (expandingDistortionConst f) + 1) ^ twistedDecayStep f *
      Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| ≤ 1 := by
  rw [twistedPerturbRadius_apply hf] at ht
  let E := Real.exp (expandingDistortionConst f)
  let m := twistedDecayStep f
  have hm : (0 : ℝ) < m := by exact_mod_cast one_le_twistedDecayStep f
  let d := 1024 * (m : ℝ) * (2 * E + 1) ^ m * E ^ 2 * (‖η‖ + 1)
  have hd : 0 < d := by positivity
  exact (by nlinarith [abs_nonneg t, (by positivity : 0 ≤ (m : ℝ) * (2 * E + 1) ^ m * E ^ 2)] :
    1024 * (m : ℝ) * (2 * E + 1) ^ m * E ^ 2 * ‖η‖ * |t| ≤ d * |t|).trans
    ((mul_le_mul_of_nonneg_left ht hd.le).trans_eq (mul_inv_cancel₀ hd.ne'))

private lemma radius_quad_norm_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    1024 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| ≤ 1 := by
  let E := Real.exp (expandingDistortionConst f)
  have hE := exp_dist_ge_one f
  have hmul : 1 ≤ (twistedDecayStep f : ℝ) * (2 * E + 1) ^ twistedDecayStep f :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast one_le_twistedDecayStep f)
      (one_le_pow₀ (by linarith))
  exact (le_mul_of_one_le_right (by positivity) hmul).trans
    (by linarith [radius_scaled_norm_le hf ht])

private lemma radius_half_le {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {η : CircleC1VectorField} {t c : ℝ} (ht : |t| ≤ twistedPerturbRadius f η)
    (hc : c ≤ 512 * Real.exp (expandingDistortionConst f) ^ 2) : c * ‖η‖ * |t| ≤ 1 / 2 := by
  have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ‖η‖ * |t|)
  linarith [radius_quad_norm_le hf ht]

private lemma norm_twistedEigenfunction_sub_one_sq_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ‖twistedEigenfunction f η t - 1‖ ≤
      32 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| := by
  have hE := exp_dist_ge_one f
  exact (norm_twistedEigenfunction_sub_one_le hf ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg η)) (abs_nonneg t))

private lemma norm_twistedEigenfunction_sub_one_le_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : ‖twistedEigenfunction f η t - 1‖ ≤ 1 := by
  have hhalf := radius_half_le hf ht (by
    nlinarith : 32 * Real.exp (expandingDistortionConst f) ^ 2 ≤
      512 * Real.exp (expandingDistortionConst f) ^ 2)
  exact (norm_twistedEigenfunction_sub_one_sq_le hf ht).trans (by linarith)

end Helpers

section DualAndSpectralProjection

private noncomputable def dualZeroOneBall : Set (CircleC1ComplexMap →L[ℂ] ℂ) :=
  Metric.closedBall 0 1 ∩ (ContinuousLinearMap.apply ℂ ℂ (1 : CircleC1ComplexMap)) ⁻¹' {0}

private noncomputable def dualPsiMap (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (α : CircleC1ComplexMap →L[ℂ] ℂ) :
    CircleC1ComplexMap →L[ℂ] ℂ :=
  ((mmeFunctionalCLM f).comp ((ContinuousLinearMap.mul ℂ CircleC1ComplexMap
    (phaseCExp η t - 1)).comp (normalizedTransferRemResolvent f))) +
    (1 - twistedEigenvalue f η t) • (α.comp (normalizedTransferRemResolvent f)) +
    α.comp ((idSubProj f).comp ((twistedTransferOp f η t - twistedTransferOp f η 0).comp
      (normalizedTransferRemResolvent f)))

private lemma norm_dualPsiMap_zero_le (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) :
    ‖dualPsiMap f η t 0‖ ≤ 4 * Real.exp (expandingDistortionConst f) * ‖η‖ * |t| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  simp only [dualPsiMap, ContinuousLinearMap.zero_comp, smul_zero, add_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', phaseCExp]
  exact (((mmeFunctionalCLM_apply_le f _).trans (norm_mul_le _ _)).trans (mul_le_mul
    (CircleC1ComplexMap.cexp_taylor_zero_bound t η) (norm_normalizedTransferRemResolvent_apply_le
      f ψ) (norm_nonneg _) (by positivity))).trans_eq (by ring)

private lemma dualPsiMap_dist_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) (α₁ α₂ : CircleC1ComplexMap →L[ℂ] ℂ) :
    dist (dualPsiMap f η t α₁) (dualPsiMap f η t α₂) ≤ (1 / 2 : ℝ) * dist α₁ α₂ := by
  let E := Real.exp (expandingDistortionConst f)
  let R := normalizedTransferRemResolvent f
  let Δ := twistedTransferOp f η t - twistedTransferOp f η 0
  have hdiff : dualPsiMap f η t α₁ - dualPsiMap f η t α₂ = (1 - twistedEigenvalue f η t) •
      ((α₁ - α₂).comp R) + (α₁ - α₂).comp ((idSubProj f).comp (Δ.comp R)) := by
    ext ψ
    simp [dualPsiMap, R, Δ, sub_mul, mul_sub]
    ring
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  have hR := norm_normalizedTransferRemResolvent_apply_le f ψ
  have h1 : ‖(1 - twistedEigenvalue f η t) * (α₁ - α₂) (R ψ)‖ ≤
      8 * E * ‖η‖ * |t| * ‖α₁ - α₂‖ * ‖ψ‖ := by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_mul (norm_twistedEigenvalue_sub_one_le hf ht)
      (((α₁ - α₂).le_opNorm (R ψ)).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _)))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖(α₁ - α₂) (idSubProj f (Δ (R ψ)))‖ ≤ 8 * E * (1 + E) * ‖η‖ * |t| * ‖α₁ - α₂‖ *
      ‖ψ‖ := (((α₁ - α₂).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_idSubProj_apply_le f _).trans (mul_le_mul_of_nonneg_left ((Δ.le_opNorm (R ψ)).trans
      (mul_le_mul (norm_twistedTransferOp_sub_zero_le f η t) hR (norm_nonneg _) (by positivity)))
      (by norm_num))) (norm_nonneg _))).trans_eq (by ring)
  have hE : 1 ≤ E := exp_dist_ge_one f
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (radius_half_le hf ht (by nlinarith : 8 * E + 8 * E * (1 + E) ≤ 512 * E ^ 2))
    (norm_nonneg (α₁ - α₂))) (norm_nonneg ψ)
  linarith [norm_add_le ((1 - twistedEigenvalue f η t) * (α₁ - α₂) (R ψ))
    ((α₁ - α₂) (idSubProj f (Δ (R ψ))))]

private lemma dualPsiMap_mapsTo {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    Set.MapsTo (dualPsiMap f η t) dualZeroOneBall dualZeroOneBall := fun α hα ↦ by
  refine ⟨?_, by simp [dualPsiMap, ContinuousLinearMap.apply_apply]⟩
  have hE : 1 ≤ Real.exp (expandingDistortionConst f) := exp_dist_ge_one f
  have hhalf := radius_half_le hf ht (by nlinarith :
    4 * Real.exp (expandingDistortionConst f) ≤ 512 * Real.exp (expandingDistortionConst f) ^ 2)
  have hbd := contraction_ball_bound (dualPsiMap f η t) (dualPsiMap_dist_le hf η ht α 0)
    (norm_dualPsiMap_zero_le f η t)
  have hα1 : ‖α‖ ≤ 1 := by simpa [dualZeroOneBall, dist_zero_right] using hα.1
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

private noncomputable def dualFixedPt {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : CircleC1ComplexMap →L[ℂ] ℂ :=
  (halfContractionPt (Metric.isClosed_closedBall.inter (isClosed_singleton.preimage
    (ContinuousLinearMap.apply ℂ ℂ (1 : CircleC1ComplexMap)).continuous))
    ⟨Metric.mem_closedBall_self zero_le_one, by simp⟩ (dualPsiMap f η t)
    (dualPsiMap_mapsTo hf η ht) fun _ _ _ _ ↦ dualPsiMap_dist_le hf η ht _ _).val

private lemma dualFixedPt_spec {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : dualFixedPt hf η ht ∈ dualZeroOneBall ∧
      dualPsiMap f η t (dualFixedPt hf η ht) = dualFixedPt hf η ht ∧
      ‖dualFixedPt hf η ht‖ ≤ 8 * Real.exp (expandingDistortionConst f) * ‖η‖ * |t| := by
  have hclosed : IsClosed (Metric.closedBall (0 : CircleC1ComplexMap →L[ℂ] ℂ) 1 ∩
      (ContinuousLinearMap.apply ℂ ℂ (1 : CircleC1ComplexMap)) ⁻¹' {0}) :=
    Metric.isClosed_closedBall.inter (isClosed_singleton.preimage
      (ContinuousLinearMap.apply ℂ ℂ (1 : CircleC1ComplexMap)).continuous)
  obtain ⟨hm, hfp, hle⟩ := (halfContractionPt hclosed
    ⟨Metric.mem_closedBall_self zero_le_one, by simp⟩ (dualPsiMap f η t)
    (dualPsiMap_mapsTo hf η ht) fun _ _ _ _ ↦ dualPsiMap_dist_le hf η ht _ _).property
  exact ⟨hm, hfp, hle.trans (by linarith [norm_dualPsiMap_zero_le f η t])⟩

/-- Left/dual eigenfunctional $\ell_{f, \eta, t} : C^1(\mathbb{S}^1; \mathbb{C}) \to \mathbb{C}$
satisfying $\ell_t \circ \hat{\mathcal{L}}_{t, \eta} = \kappa(t) \ell_t$ and $\ell_t(1) = 1$ on
$|t| \le \delta(f, \eta)$, and $0$ otherwise. -/
noncomputable def twistedEigenDual (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : CircleC1ComplexMap →L[ℂ] ℂ :=
  @dite _ (IsExpandingCircleMap 2 f ∧ |t| ≤ twistedPerturbRadius f η)
    (Classical.propDecidable _) (fun h ↦ mmeFunctionalCLM f + dualFixedPt h.1 η h.2) (fun _ ↦ 0)

private lemma twistedEigenDual_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    twistedEigenDual f η t = mmeFunctionalCLM f + dualFixedPt hf η ht := dite_eq_left ⟨hf, ht⟩

private lemma twistedEigenDual_eigenfunction_sub_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : twistedEigenDual f η t (twistedEigenfunction f η t) -
      1 = dualFixedPt hf η ht (twistedEigenfunction f η t - 1) := by
  have h1 : dualFixedPt hf η ht 1 = 0 := by
    simpa [dualZeroOneBall] using (dualFixedPt_spec hf η ht).1.2
  have hv_split : twistedEigenfunction f η t = 1 + (twistedEigenfunction f η t - 1) := by abel
  have hw_mean : mmeFunctionalCLM f (twistedEigenfunction f η t - 1) = 0 :=
    integral_twistedEigenfunction_sub_one hf ht
  rw [twistedEigenDual_eq hf η ht]
  conv_lhs => rw [hv_split]
  rw [add_apply, map_add, mmeFunctionalCLM_one, hw_mean, add_zero, map_add, h1, zero_add,
    add_sub_cancel_left]

/-- Normalization $\ell_t(1) = 1$ on $|t| \le \delta(f, \eta)$. -/
theorem twistedEigenDual_one {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {η : CircleC1VectorField} {t : ℝ} (ht : |t| ≤ twistedPerturbRadius f η) :
    twistedEigenDual f η t 1 = 1 := by
  have h1 : dualFixedPt hf η ht 1 = 0 := by
    simpa [dualZeroOneBall] using (dualFixedPt_spec hf η ht).1.2
  rw [twistedEigenDual_eq hf η ht, add_apply, mmeFunctionalCLM_one, h1, add_zero]

/-- At $t = 0$, $\ell_0(\varphi) = \int_{\mathbb{S}} \varphi\, d\mu_f$. -/
theorem twistedEigenDual_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (φ : CircleC1ComplexMap) :
    twistedEigenDual f η 0 φ = ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f) := by
  have ht : |(0 : ℝ)| ≤ twistedPerturbRadius f η := by
    rw [abs_zero]
    exact twistedPerturbRadius_nonneg f η
  have h0 : dualFixedPt hf η ht = 0 :=
    norm_le_zero_iff.mp (by simpa using (dualFixedPt_spec hf η ht).2.2)
  rw [twistedEigenDual_eq hf η ht, add_apply, h0, zero_apply, add_zero]
  rfl

/-- Perturbation bound $\|\ell_t \varphi - \int_{\mathbb{S}} \varphi\, d\mu_f\| \le
8 e^{D(f)} \|\eta\| |t| \|\varphi\|_1$. -/
theorem norm_twistedEigenDual_sub_integral_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) (φ : CircleC1ComplexMap) :
    ‖twistedEigenDual f η t φ - ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f)‖ ≤
      8 * Real.exp (expandingDistortionConst f) * ‖η‖ * |t| * ‖φ‖ := by
  rw [twistedEigenDual_eq hf η ht, add_apply]
  change ‖mmeFunctionalCLM f φ + dualFixedPt hf η ht φ - mmeFunctionalCLM f φ‖ ≤ _
  rw [add_sub_cancel_left]
  exact ((dualFixedPt hf η ht).le_opNorm φ).trans
    (mul_le_mul_of_nonneg_right (dualFixedPt_spec hf η ht).2.2 (norm_nonneg φ))

/-- Operator-norm bound $\|\ell_t\| \le 1 + 8 e^{D(f)} \|\eta\| |t|$. -/
theorem norm_twistedEigenDual_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ‖twistedEigenDual f η t‖ ≤ 1 + 8 * Real.exp (expandingDistortionConst f) * ‖η‖ * |t| := by
  rw [twistedEigenDual_eq hf η ht]
  exact (norm_add_le _ _).trans
    (add_le_add (LinearMap.mkContinuous_norm_le _ zero_le_one _) (dualFixedPt_spec hf η ht).2.2)

/-- Quadratic pairing estimate $\|\ell_t(v_t) - 1\| \le 256 e^{3 D(f)} \|\eta\|^2 t^2$. -/
theorem norm_twistedEigenDual_eigenfunction_sub_one_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ‖twistedEigenDual f η t (twistedEigenfunction f η t) - 1‖ ≤
      256 * Real.exp (expandingDistortionConst f) ^ 3 * ‖η‖ ^ 2 * t ^ 2 := by
  rw [twistedEigenDual_eigenfunction_sub_one hf η ht]
  exact ((dualFixedPt hf η ht).le_opNorm _).trans ((mul_le_mul (dualFixedPt_spec hf η ht).2.2
    (norm_twistedEigenfunction_sub_one_sq_le hf ht) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← sq_abs t]; ring))

/-- Uniform lower-half bound $\|\ell_t(v_t) - 1\| \le 1 / 2$ on $|t| \le \delta(f, \eta)$. -/
theorem norm_twistedEigenDual_eigenfunction_sub_one_le_half {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ‖twistedEigenDual f η t (twistedEigenfunction f η t) - 1‖ ≤ 1 / 2 := by
  rw [twistedEigenDual_eigenfunction_sub_one hf η ht]
  have h1 := norm_twistedEigenfunction_sub_one_le_one hf ht
  have hE := exp_dist_ge_one f
  have hhalf := radius_half_le hf ht (by nlinarith :
    8 * Real.exp (expandingDistortionConst f) ≤ 512 * Real.exp (expandingDistortionConst f) ^ 2)
  exact ((dualFixedPt hf η ht).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    h1).trans (by linarith [(dualFixedPt_spec hf η ht).2.2]))

/-- Dual eigenfunctional relation $\ell_t(\hat{\mathcal{L}}_{t, \eta} \varphi) =
\kappa(t) \ell_t(\varphi)$. -/
theorem twistedEigenDual_comp_twistedTransferOp {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) (φ : CircleC1ComplexMap) :
    twistedEigenDual f η t (twistedTransferOp f η t φ) =
      twistedEigenvalue f η t * twistedEigenDual f η t φ := by
  let ℓ := twistedEigenDual f η t
  let α := dualFixedPt hf η ht
  let κ := twistedEigenvalue f η t
  let v := twistedEigenfunction f η t
  have hα1 : α 1 = 0 := by simpa [dualZeroOneBall] using (dualFixedPt_spec hf η ht).1.2
  have hα_proj : ∀ z, α (expandingSpectralProjComplex f z) = 0 := fun z ↦ by
    rw [expandingSpectralProjComplex_apply hf, const_eq_smul_one, map_smul, smul_eq_mul, hα1,
      mul_zero]
  have hker : ∀ u, mmeFunctionalCLM f u = 0 → ℓ (twistedTransferOp f η t u) = κ * ℓ u := by
    intro u hu
    have hpi_u := expandingSpectralProjComplex_eq_zero hf hu
    let ψ := (ContinuousLinearMap.id ℂ CircleC1ComplexMap - normalizedTransferRem f) u
    have hfp := congrArg (· ψ) (dualFixedPt_spec hf η ht).2.1
    simp only [dualPsiMap, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', show normalizedTransferRemResolvent f ψ = u by
        rw [resolvent_comp_id_sub_normalizedTransferRem hf u, hpi_u, sub_zero]] at hfp
    rw [show α ψ = α u - α (normalizedTransferRem f u) by
        simp only [ψ, sub_apply, ContinuousLinearMap.coe_id', id_eq, map_sub],
      show α (idSubProj f ((twistedTransferOp f η t - twistedTransferOp f η 0) u)) =
        α (twistedTransferOp f η t u) - α (normalizedTransferRem f u) by
        rw [idSubProj, sub_apply, ContinuousLinearMap.coe_id', id_eq, map_sub, hα_proj, sub_zero,
          sub_apply, map_sub, twistedTransferOp_zero_eq_proj_add_rem f η u, hpi_u, zero_add],
      show mmeFunctionalCLM f ((phaseCExp η t - 1) * u) =
        mmeFunctionalCLM f (twistedTransferOp f η t u) by
        rw [sub_mul, one_mul, map_sub, hu, sub_zero, twistedTransferOp_apply_map hf,
          mmeFunctionalCLM_expandingTransferOpComplex hf]
        rfl] at hfp
    have hκ : κ * α u = mmeFunctionalCLM f (twistedTransferOp f η t u) +
        α (twistedTransferOp f η t u) := by linear_combination -hfp
    simpa [ℓ, twistedEigenDual_eq hf η ht, hu] using hκ.symm
  let c := mmeFunctionalCLM f φ
  let u := φ - c • v
  have hv : mmeFunctionalCLM f v = 1 := integral_twistedEigenfunction hf ht
  have hu : mmeFunctionalCLM f u = 0 := by simp [u, map_sub, map_smul, smul_eq_mul, hv, c]
  rw [show φ = u + c • v by simp [u], map_add, map_smul, map_add, map_smul, smul_eq_mul,
    hker u hu, twistedTransferOp_twistedEigenfunction hf ht, map_smul, smul_eq_mul, map_add,
    map_smul, smul_eq_mul]
  ring

/-- Perturbed rank-one spectral projection
$\hat{\Pi}_{f, \eta, t}(\varphi) = \frac{\ell_t(\varphi)}{\ell_t(v_t)} v_t$ on
$|t| \le \delta(f, \eta)$, and $0$ otherwise. -/
noncomputable def twistedSpectralProj (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  @dite _ (IsExpandingCircleMap 2 f ∧ |t| ≤ twistedPerturbRadius f η)
    (Classical.propDecidable _) (fun _ ↦
      ((twistedEigenDual f η t (twistedEigenfunction f η t))⁻¹ • twistedEigenDual f η t).smulRight
        (twistedEigenfunction f η t)) (fun _ ↦ 0)

private lemma twistedEigenDual_eigenfunction_ne_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    twistedEigenDual f η t (twistedEigenfunction f η t) ≠ 0 := fun hz ↦ by
  have h := norm_twistedEigenDual_eigenfunction_sub_one_le_half hf ht
  rw [hz, zero_sub, norm_neg, norm_one] at h
  norm_num at h

/-- Rank-one evaluation $\hat{\Pi}_{t, \eta}(\varphi) = (\ell_t(\varphi) / \ell_t(v_t)) v_t$. -/
theorem twistedSpectralProj_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) (φ : CircleC1ComplexMap) :
    twistedSpectralProj f η t φ =
      (twistedEigenDual f η t φ / twistedEigenDual f η t (twistedEigenfunction f η t)) •
        twistedEigenfunction f η t := by
  rw [twistedSpectralProj, dite_eq_left ⟨hf, ht⟩, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- At $t = 0$, `twistedSpectralProj f η 0` equals `expandingSpectralProjComplex f`. -/
@[simp] theorem twistedSpectralProj_zero (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) : twistedSpectralProj f η 0 = expandingSpectralProjComplex f := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have ht : |(0 : ℝ)| ≤ twistedPerturbRadius f η := by
      rw [abs_zero]
      exact twistedPerturbRadius_nonneg f η
    ext1 φ
    rw [twistedSpectralProj_apply hf ht, expandingSpectralProjComplex_apply hf,
      twistedEigenfunction_zero hf, twistedEigenDual_zero hf, twistedEigenDual_zero hf,
      show ∫ p, (1 : CircleC1ComplexMap).toCircle p ∂(expandingCircleMME f) = 1 from
        mmeFunctionalCLM_one f, div_one]
    exact CircleC1ComplexMap.ext_apply fun _ ↦ by simp
  · rw [twistedSpectralProj, dite_eq_right (fun h ↦ hf h.1),
      expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Fixing property $\hat{\Pi}_{t, \eta}(v_t) = v_t$. -/
theorem twistedSpectralProj_eigenfunction {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    twistedSpectralProj f η t (twistedEigenfunction f η t) = twistedEigenfunction f η t := by
  rw [twistedSpectralProj_apply hf ht, div_self (twistedEigenDual_eigenfunction_ne_zero hf ht),
    one_smul]

/-- Idempotence $\hat{\Pi}_{t, \eta}^2 = \hat{\Pi}_{t, \eta}$. -/
theorem twistedSpectralProj_idem (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (φ : CircleC1ComplexMap) :
    twistedSpectralProj f η t (twistedSpectralProj f η t φ) = twistedSpectralProj f η t φ := by
  by_cases h : IsExpandingCircleMap 2 f ∧ |t| ≤ twistedPerturbRadius f η
  · rw [twistedSpectralProj_apply h.1 h.2 φ, map_smul, twistedSpectralProj_eigenfunction h.1 h.2]
  · simp [twistedSpectralProj, dite_eq_right h]

/-- Right commutation $\hat{\mathcal{L}}_{t, \eta} \circ \hat{\Pi}_{t, \eta} =
\kappa(t) \hat{\Pi}_{t, \eta}$. -/
theorem twistedTransferOp_comp_twistedSpectralProj (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (φ : CircleC1ComplexMap) :
    twistedTransferOp f η t (twistedSpectralProj f η t φ) =
      twistedEigenvalue f η t • twistedSpectralProj f η t φ := by
  by_cases h : IsExpandingCircleMap 2 f ∧ |t| ≤ twistedPerturbRadius f η
  · rw [twistedSpectralProj_apply h.1 h.2 φ, map_smul,
      twistedTransferOp_twistedEigenfunction h.1 h.2, smul_comm]
  · simp [twistedSpectralProj, dite_eq_right h]

/-- Left commutation $\hat{\Pi}_{t, \eta} \circ \hat{\mathcal{L}}_{t, \eta} =
\kappa(t) \hat{\Pi}_{t, \eta}$. -/
theorem twistedSpectralProj_comp_twistedTransferOp (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (φ : CircleC1ComplexMap) :
    twistedSpectralProj f η t (twistedTransferOp f η t φ) =
      twistedEigenvalue f η t • twistedSpectralProj f η t φ := by
  by_cases h : IsExpandingCircleMap 2 f ∧ |t| ≤ twistedPerturbRadius f η
  · rw [twistedSpectralProj_apply h.1 h.2, twistedSpectralProj_apply h.1 h.2,
      twistedEigenDual_comp_twistedTransferOp h.1 h.2, mul_div_assoc, mul_smul]
  · simp [twistedSpectralProj, dite_eq_right h]

/-- Perturbed spectral remainder $\hat{Q}_{f, \eta, t} = \hat{\mathcal{L}}_{t, \eta} -
\kappa(t) \hat{\Pi}_{t, \eta}$. -/
noncomputable def twistedSpectralRem (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  twistedTransferOp f η t - twistedEigenvalue f η t • twistedSpectralProj f η t

/-- Definitional equality for `Dynamics.twistedSpectralRem`. -/
lemma twistedSpectralRem_def (f : UnitAddCircle → UnitAddCircle) (η : CircleC1VectorField)
    (t : ℝ) : twistedSpectralRem f η t =
      twistedTransferOp f η t - twistedEigenvalue f η t • twistedSpectralProj f η t := by
  rw [twistedSpectralRem]

/-- Evaluation of `Dynamics.twistedSpectralRem f η t`. -/
@[simp, grind =] theorem twistedSpectralRem_apply (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (φ : CircleC1ComplexMap) : twistedSpectralRem f η t φ =
      twistedTransferOp f η t φ - twistedEigenvalue f η t • twistedSpectralProj f η t φ := by
  rw [twistedSpectralRem_def, sub_apply, smul_apply]

/-- At $t = 0$, `twistedSpectralRem f η 0 = normalizedTransferRem f`. -/
@[simp] theorem twistedSpectralRem_zero (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) : twistedSpectralRem f η 0 = normalizedTransferRem f := by
  by_cases hf : IsExpandingCircleMap 2 f
  · ext1 φ
    rw [twistedSpectralRem_apply, twistedEigenvalue_zero hf, one_smul,
      twistedSpectralProj_zero, twistedTransferOp_zero_eq_proj_add_rem, add_sub_cancel_left]
  · rw [twistedSpectralRem_def, twistedTransferOp_of_not_isExpandingCircleMap hf,
      twistedSpectralProj_zero, expandingSpectralProjComplex_of_not_isExpandingCircleMap hf,
      smul_zero, sub_zero, normalizedTransferRem_of_not_isExpandingCircleMap hf]

/-- Orthogonality $\hat{\Pi}_{t, \eta}(\hat{Q}_{t, \eta} \varphi) = 0$. -/
theorem twistedSpectralProj_comp_twistedSpectralRem (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (φ : CircleC1ComplexMap) :
    twistedSpectralProj f η t (twistedSpectralRem f η t φ) = 0 := by
  rw [twistedSpectralRem_apply, map_sub, map_smul, twistedSpectralProj_comp_twistedTransferOp,
    twistedSpectralProj_idem, sub_self]

/-- Orthogonality $\hat{Q}_{t, \eta}(\hat{\Pi}_{t, \eta} \varphi) = 0$. -/
theorem twistedSpectralRem_comp_twistedSpectralProj (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (φ : CircleC1ComplexMap) :
    twistedSpectralRem f η t (twistedSpectralProj f η t φ) = 0 := by
  rw [twistedSpectralRem_apply, twistedTransferOp_comp_twistedSpectralProj,
    twistedSpectralProj_idem, sub_self]

/-- Iterated spectral decomposition $\hat{\mathcal{L}}_{t, \eta}^n \varphi = \kappa(t)^n
\hat{\Pi}_{t, \eta} \varphi + \hat{Q}_{t, \eta}^n \varphi$ for all $n \ge 1$. -/
theorem twistedTransferOp_iterate_eq (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (φ : CircleC1ComplexMap) :
    (twistedTransferOp f η t)^[n] φ =
      (twistedEigenvalue f η t ^ n) • twistedSpectralProj f η t φ +
        (twistedSpectralRem f η t)^[n] φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp [twistedSpectralRem_apply]
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Function.iterate_succ_apply', ih (by omega),
      map_add, map_smul, twistedTransferOp_comp_twistedSpectralProj, smul_smul, ← pow_succ,
      show twistedTransferOp f η t ((twistedSpectralRem f η t)^[1 + k] φ) =
        (twistedSpectralRem f η t)^[1 + k + 1] φ by
      rw [Function.iterate_succ_apply', twistedSpectralRem_apply, show twistedSpectralProj f η t
          ((twistedSpectralRem f η t)^[1 + k] φ) = 0 by
        rw [add_comm 1 k, Function.iterate_succ_apply']
        exact twistedSpectralProj_comp_twistedSpectralRem f η t _, smul_zero, sub_zero],
      show 1 + k + 1 = (1 + k).succ by omega]

/-- Perturbation bound $\|\hat{\Pi}_{t, \eta} \varphi - \Pi_{f, \mathbb{C}} \varphi\|_1 \le
128 e^{2 D(f)} \|\eta\| |t| \|\varphi\|_1$. -/
theorem norm_twistedSpectralProj_sub_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) (φ : CircleC1ComplexMap) :
    ‖twistedSpectralProj f η t φ - expandingSpectralProjComplex f φ‖ ≤
      128 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| * ‖φ‖ := by
  -- Step 1: Bound `‖v_t‖`, `‖ℓ_t‖`, `‖(ℓ_t v_t)⁻¹‖`, and `‖(ℓ_t v_t)⁻¹ - 1‖`.
  let E := Real.exp (expandingDistortionConst f)
  let ℓ := twistedEigenDual f η t
  let v := twistedEigenfunction f η t
  let α := dualFixedPt hf η ht
  let w := v - 1
  have hE : 1 ≤ E := exp_dist_ge_one f
  have hv_norm : ‖v‖ ≤ 2 := by
    have := norm_add_le (v - 1) 1
    rw [sub_add_cancel, CircleC1ComplexMap.norm_one] at this
    linarith [norm_twistedEigenfunction_sub_one_le hf ht,
      radius_half_le hf ht (by nlinarith : 16 * E * (1 + E) ≤ 512 * E ^ 2)]
  have hℓ_norm : ‖ℓ‖ ≤ 2 := by
    linarith [norm_twistedEigenDual_le hf ht,
      radius_half_le hf ht (by nlinarith : 8 * E ≤ 512 * E ^ 2)]
  have hinv_le : ‖(ℓ v)⁻¹‖ ≤ 2 := by
    have := norm_add_le (1 - ℓ v) (ℓ v)
    rw [sub_add_cancel, norm_one] at this
    have hlv : 1 / 2 ≤ ‖ℓ v‖ := by
      linarith [norm_twistedEigenDual_eigenfunction_sub_one_le_half hf ht,
        norm_sub_rev (1 : ℂ) (ℓ v)]
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) hlv).trans_eq (by norm_num)
  have hinv_sub : ‖(ℓ v)⁻¹ - 1‖ ≤ 16 * E * ‖η‖ * |t| := by
    have hw1 : ‖w‖ ≤ 1 := norm_twistedEigenfunction_sub_one_le_one hf ht
    have hlv : ‖ℓ v - 1‖ ≤ 8 * E * ‖η‖ * |t| := by
      rw [twistedEigenDual_eigenfunction_sub_one hf η ht]
      exact (α.le_opNorm w).trans (by nlinarith [(dualFixedPt_spec hf η ht).2.2, norm_nonneg α])
    rw [← show (1 - ℓ v) * (ℓ v)⁻¹ = (ℓ v)⁻¹ - 1 from by
      rw [sub_mul, one_mul, mul_inv_cancel₀ (twistedEigenDual_eigenfunction_ne_zero hf ht)],
      norm_mul, norm_sub_rev]
    exact (mul_le_mul hlv hinv_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  -- Step 2: Decompose `Π_{t,η} φ - Π_{f,ℂ} φ` into three $O(|t|)$ terms and sum the bounds.
  have hid : twistedSpectralProj f η t φ - expandingSpectralProjComplex f φ =
      (((ℓ v)⁻¹ - 1) * ℓ φ) • v + (α φ) • v + (mmeFunctionalCLM f φ) • w := by
    rw [twistedSpectralProj_apply hf ht, expandingSpectralProjComplex_apply hf]
    change (ℓ φ / ℓ v) • v - CircleC1ComplexMap.const (mmeFunctionalCLM f φ) = _
    rw [const_eq_smul_one, show ℓ φ / ℓ v = ((ℓ v)⁻¹ - 1) * ℓ φ + ℓ φ by
        rw [div_eq_inv_mul]; ring, add_smul, show ℓ φ = mmeFunctionalCLM f φ + α φ by
        dsimp only [ℓ]; rw [twistedEigenDual_eq hf η ht, add_apply], add_smul,
      show (mmeFunctionalCLM f φ) • v = (mmeFunctionalCLM f φ) • (1 + w) from
        congrArg ((mmeFunctionalCLM f φ) • ·) (by dsimp only [w]; abel), smul_add]
    abel
  have hn1 : ‖(((ℓ v)⁻¹ - 1) * ℓ φ) • v‖ ≤ 64 * E * ‖η‖ * |t| * ‖φ‖ := by
    rw [norm_smul, norm_mul]
    exact (mul_le_mul (mul_le_mul hinv_sub ((ℓ.le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg φ))) (norm_nonneg _) (by positivity))
      hv_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hn2 : ‖(α φ) • v‖ ≤ 16 * E * ‖η‖ * |t| * ‖φ‖ := by
    rw [norm_smul]
    exact (mul_le_mul ((α.le_opNorm φ).trans (mul_le_mul_of_nonneg_right
      (dualFixedPt_spec hf η ht).2.2 (norm_nonneg φ))) hv_norm (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hn3 : ‖(mmeFunctionalCLM f φ) • w‖ ≤ 32 * E ^ 2 * ‖η‖ * |t| * ‖φ‖ := by
    rw [norm_smul]
    exact (mul_le_mul (mmeFunctionalCLM_apply_le f φ)
      (norm_twistedEigenfunction_sub_one_sq_le hf ht) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hcoef : (64 * E + 16 * E + 32 * E ^ 2) * ‖η‖ * |t| * ‖φ‖ ≤
      128 * E ^ 2 * ‖η‖ * |t| * ‖φ‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith) (norm_nonneg η)) (abs_nonneg t)) (norm_nonneg φ)
  rw [hid]
  linarith [norm_add₃_le (a := (((ℓ v)⁻¹ - 1) * ℓ φ) • v) (b := (α φ) • v)
    (c := (mmeFunctionalCLM f φ) • w)]

/-- Approximation of the unperturbed constant projection
`CircleC1ComplexMap.const (∫ p, φ.toCircle p ∂(expandingCircleMME f))`. -/
theorem norm_twistedSpectralProj_sub_const_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) (φ : CircleC1ComplexMap) :
    ‖twistedSpectralProj f η t φ -
        CircleC1ComplexMap.const (∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f))‖ ≤
      128 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| * ‖φ‖ := by
  simpa [expandingSpectralProjComplex_apply hf] using norm_twistedSpectralProj_sub_le hf ht φ

/-- Perturbation bound at $\varphi = 1$: $\|\hat{\Pi}_{t, \eta}(1) - 1\|_1 \le
128 e^{2 D(f)} \|\eta\| |t|$. -/
theorem norm_twistedSpectralProj_one_sub_one_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : ‖twistedSpectralProj f η t 1 - 1‖ ≤
      128 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| := by
  simpa [CircleC1ComplexMap.norm_one, CircleC1ComplexMap.one_eq_const,
    expandingSpectralProjComplex_const hf] using norm_twistedSpectralProj_sub_le hf ht 1

/-- Operator-norm perturbation bound $\|\hat{Q}_{t, \eta} - Q_0\| \le
256 e^{2 D(f)} \|\eta\| |t|$. -/
theorem opNorm_twistedSpectralRem_sub_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ‖twistedSpectralRem f η t - normalizedTransferRem f‖ ≤
      256 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| := by
  let E := Real.exp (expandingDistortionConst f)
  have hE : 1 ≤ E := exp_dist_ge_one f
  have hP : ‖twistedSpectralProj f η t - expandingSpectralProjComplex f‖ ≤
      128 * E ^ 2 * ‖η‖ * |t| := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦
    (norm_twistedSpectralProj_sub_le hf ht φ).trans_eq (by ring)
  have hP0 : ‖expandingSpectralProjComplex f‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
      rw [expandingSpectralProjComplex_apply hf, one_mul, CircleC1ComplexMap.norm_const]
      exact mmeFunctionalCLM_apply_le f φ
  have hPt : ‖twistedSpectralProj f η t‖ ≤ 2 := by
    have := norm_add_le (twistedSpectralProj f η t - expandingSpectralProjComplex f)
      (expandingSpectralProjComplex f)
    rw [sub_add_cancel] at this
    linarith [radius_quad_norm_le hf ht]
  have hid : twistedSpectralRem f η t - normalizedTransferRem f = (twistedTransferOp f η t -
      twistedTransferOp f η 0) - (twistedEigenvalue f η t - 1) • twistedSpectralProj f η t -
      (twistedSpectralProj f η t - expandingSpectralProjComplex f) := by
    ext1 φ
    simp only [sub_apply, smul_apply, twistedSpectralRem_apply,
      twistedTransferOp_zero_eq_proj_add_rem f η φ, sub_smul, one_smul]
    abel
  have hn2 : ‖(twistedEigenvalue f η t - 1) • twistedSpectralProj f η t‖ ≤ 4 * ‖η‖ * |t| := by
    rw [norm_smul]
    exact (mul_le_mul (norm_twistedEigenvalue_sub_one_le hf ht) hPt
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hid]
  have htri : ‖(twistedTransferOp f η t - twistedTransferOp f η 0) -
      (twistedEigenvalue f η t - 1) • twistedSpectralProj f η t -
      (twistedSpectralProj f η t - expandingSpectralProjComplex f)‖ ≤
      ((1 + E) + 4 + 128 * E ^ 2) * ‖η‖ * |t| := by
    linarith [norm_sub_le (twistedTransferOp f η t - twistedTransferOp f η 0)
      ((twistedEigenvalue f η t - 1) • twistedSpectralProj f η t), norm_sub_le
      ((twistedTransferOp f η t - twistedTransferOp f η 0) - (twistedEigenvalue f η t - 1) •
        twistedSpectralProj f η t) (twistedSpectralProj f η t - expandingSpectralProjComplex f),
      norm_twistedTransferOp_sub_zero_le f η t]
  exact htri.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith : (1 + E) + 4 + 128 * E ^ 2 ≤ 256 * E ^ 2) (norm_nonneg η)) (abs_nonneg t))

private lemma opNorm_pow_sub_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] (A B : E →L[ℂ] E) (k : ℕ) {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M)
    (hB : ‖B‖ ≤ M) : ‖A ^ k - B ^ k‖ ≤ (k : ℝ) * M ^ k * ‖A - B‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show A ^ (k + 1) - B ^ (k + 1) = A ^ k * (A - B) + (A ^ k - B ^ k) * B by
      simp only [pow_succ]; noncomm_ring]
    have h1 : ‖A ^ k * (A - B)‖ ≤ M ^ (k + 1) * ‖A - B‖ := (ContinuousLinearMap.opNorm_comp_le
      _ _).trans (mul_le_mul_of_nonneg_right ((norm_pow_le A k).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hA k).trans (pow_le_pow_right₀ hM (Nat.le_succ k))))
      (norm_nonneg _))
    have h2 : ‖(A ^ k - B ^ k) * B‖ ≤ (k : ℝ) * M ^ (k + 1) * ‖A - B‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul ih hB (norm_nonneg _)
        (by positivity)).trans_eq (by rw [pow_succ]; ring))
    exact (norm_add_le _ _).trans (by push_cast; linarith)

/-- Uniform geometric spectral-gap decay of the twisted remainder iterates:
$\|\hat{Q}_{t, \eta}^n \varphi\|_1 \le 2 (2 e^{D(f)} + 1)^m \xi^n \|\varphi\|_1$. -/
theorem norm_twistedSpectralRem_iterate_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) (n : ℕ) (φ : CircleC1ComplexMap) :
    ‖(twistedSpectralRem f η t)^[n] φ‖ ≤ 2 * (2 * Real.exp (expandingDistortionConst f) + 1) ^
      twistedDecayStep f * twistedDecayRate f ^ n * ‖φ‖ := by
  -- Step 1: Bound `‖Q₀‖`, `‖Q‖`, and `‖Q ^ m‖ ≤ 1 / 2` via `opNorm_pow_sub_pow_le`.
  let Q := twistedSpectralRem f η t
  let Q₀ := normalizedTransferRem f
  let m := twistedDecayStep f
  let ξ := twistedDecayRate f
  let E := Real.exp (expandingDistortionConst f)
  let M := 2 * E + 1
  have hm : 0 < m := one_le_twistedDecayStep f
  have hE : 1 ≤ E := exp_dist_ge_one f
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have hQ₀E : ‖Q₀‖ ≤ E := by
    have h1 := opNorm_normalizedTransferRem_pow_le f 1
    rw [pow_one, pow_one] at h1
    have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    have hinv : (expandingDeg f : ℝ)⁻¹ ≤ 1 / 2 := by linarith [inv_anti₀ (by norm_num) hK]
    nlinarith [Real.exp_pos (expandingDistortionConst f)]
  have hQ₀ : ‖Q₀‖ ≤ M := by dsimp only [M]; linarith
  have hdiff : ‖Q - Q₀‖ ≤ 256 * E ^ 2 * ‖η‖ * |t| := opNorm_twistedSpectralRem_sub_le hf ht
  have hQ : ‖Q‖ ≤ M := by
    have := norm_add_le (Q - Q₀) Q₀
    rw [sub_add_cancel] at this
    dsimp only [M]
    linarith [radius_quad_norm_le hf ht]
  have hQm : ‖Q ^ m‖ ≤ 1 / 2 := by
    have hp := (opNorm_pow_sub_pow_le Q Q₀ m hM hQ hQ₀).trans
      (mul_le_mul_of_nonneg_left hdiff (by positivity))
    have hQ₀m := (opNorm_normalizedTransferRem_pow_le f m).trans (twistedDecayStep_bound hf)
    have := norm_add_le (Q ^ m - Q₀ ^ m) (Q₀ ^ m)
    rw [sub_add_cancel] at this
    linarith [radius_scaled_norm_le hf ht]
  -- Step 2: Divide `n = m * q + r` and convert `(1 / 2) ^ q` to geometric decay in `ξ ^ n`.
  let q := n / m
  let r := n % m
  have hn_eq : n = m * q + r := (Nat.div_add_mod n m).symm
  have hr : r ≤ m := (Nat.mod_lt n hm).le
  have hpow : ‖Q ^ n‖ ≤ M ^ m * (1 / 2 : ℝ) ^ q := by
    rw [hn_eq, pow_add, pow_mul]
    have h2 := (norm_pow_le (Q ^ m) q).trans (pow_le_pow_left₀ (norm_nonneg _) hQm q)
    have h3 : ‖Q ^ r‖ ≤ M ^ m := (norm_pow_le Q r).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hQ r).trans (pow_le_pow_right₀ hM hr))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
  have hξ := twistedDecayRate_mem_Ioo f
  have hrξ : 1 ≤ 2 * ξ ^ r := by
    have := pow_le_pow_of_le_one hξ.1.le hξ.2.le hr
    linarith [twistedDecayRate_pow_decayStep f]
  have hMn : ‖Q ^ n‖ ≤ 2 * M ^ m * ξ ^ n := calc
    ‖Q ^ n‖ ≤ M ^ m * (1 / 2 : ℝ) ^ q := hpow
    _ = M ^ m * 1 * ξ ^ (m * q) := by rw [← twistedDecayRate_pow_decayStep f, ← pow_mul, mul_one]
    _ ≤ M ^ m * (2 * ξ ^ r) * ξ ^ (m * q) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrξ (by positivity)) (pow_nonneg hξ.1.le _)
    _ = 2 * M ^ m * ξ ^ n := by rw [hn_eq, pow_add]; ring
  rw [← pow_apply_eq_iterate]
  exact ((Q ^ n).le_opNorm φ).trans (mul_le_mul_of_nonneg_right hMn (norm_nonneg φ))

end DualAndSpectralProjection

section Examples

/-- Geometric spectral-gap decay of `twistedSpectralRem` on `circleMulMap 2` and `sinTwoPi`. -/
theorem norm_twistedSpectralRem_circleMulMap_sinTwoPi_iterate_le {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius (circleMulMap 2) CircleC1VectorField.sinTwoPi) (n : ℕ)
    (φ : CircleC1ComplexMap) :
    ‖(twistedSpectralRem (circleMulMap 2) CircleC1VectorField.sinTwoPi t)^[n] φ‖ ≤
      2 * (2 * Real.exp (expandingDistortionConst (circleMulMap 2)) + 1) ^
        twistedDecayStep (circleMulMap 2) * twistedDecayRate (circleMulMap 2) ^ n * ‖φ‖ :=
  norm_twistedSpectralRem_iterate_le (isExpandingCircleMap_two_circleMulMap le_rfl) ht n φ

/-- Perturbed projection bound at $\varphi = 1$ on `sinCosExpandingMap`. -/
theorem norm_twistedSpectralProj_sinCos_one_sub_one_le {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius sinCosExpandingMap sinCosCenteredSinTwoPi) :
    ‖twistedSpectralProj sinCosExpandingMap sinCosCenteredSinTwoPi t 1 - 1‖ ≤
      128 * Real.exp (expandingDistortionConst sinCosExpandingMap) ^ 2 *
        ‖sinCosCenteredSinTwoPi‖ * |t| :=
  norm_twistedSpectralProj_one_sub_one_le isExpandingCircleMap_two_sinCosExpandingMap ht

/-- Geometric spectral-gap decay of `twistedSpectralRem` on `sinCosExpandingMap`. -/
theorem norm_twistedSpectralRem_sinCos_iterate_le {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius sinCosExpandingMap sinCosCenteredSinTwoPi) (n : ℕ)
    (φ : CircleC1ComplexMap) :
    ‖(twistedSpectralRem sinCosExpandingMap sinCosCenteredSinTwoPi t)^[n] φ‖ ≤
      2 * (2 * Real.exp (expandingDistortionConst sinCosExpandingMap) + 1) ^
        twistedDecayStep sinCosExpandingMap * twistedDecayRate sinCosExpandingMap ^ n * ‖φ‖ :=
  norm_twistedSpectralRem_iterate_le isExpandingCircleMap_two_sinCosExpandingMap ht n φ

end Examples

end Dynamics

end
