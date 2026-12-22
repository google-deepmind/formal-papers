module

public import PaperLib.Dynamics.Circle.ExpandingTransferOperator
public import PaperLib.Dynamics.Circle.CircleC1Complex
public import PaperLib.Dynamics.Circle.ExpandingConjugacyMME
public import PaperLib.Dynamics.Circle.SmoothExpandingMap
public import PaperLib.Dynamics.Circle.VectorField

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Twisted Ruelle Transfer Operators and Spectral Perturbation on the Circle

Perturbed complex Ruelle transfer operators
$\hat{\mathcal{L}}_{t, \eta}(\varphi) = K^{-1} L_{f, \mathbb{C}}(e^{i t \eta} \cdot \varphi)$
for $C^2$ expanding circle maps $f : \mathbb{S} \to \mathbb{S}$ of degree $K \ge 2$ and real
observables $\eta \in C^1(\mathbb{S}^1)$, Taylor expansions in operator norm, the resolvent $R_0$
of $Q_0 = K^{-1} Q_{f, \mathbb{C}}$, Banach fixed-point perturbation of the leading eigenpair
$(v_t, \kappa(t))$ on $|t| \le \delta$, Green--Kubo quadratic expansion of $\kappa(t)$ for
centered observables, and linear and analytic witnesses.

## Main declarations

- `twistedTransferOp`, `twistedTransferOp_zero`, `twistedTransferOp_iterate_apply`,
  `twistedTransferOp_iterate_toCircle`, `twistedTransferOp_iterate_one_toCircle`,
  `norm_twistedTransferOp_sub_zero_le`, `norm_twistedTransferOp_taylor_one_le`,
  `norm_twistedTransferOp_taylor_two_le`, `normalizedTransferRem`,
  `normalizedTransferRemResolvent`, `twistedDecayStep`, `twistedDecayRate`,
  `twistedPerturbRadius`, `twistedEigenfunction`, `twistedEigenvalue`,
  `twistedTransferOp_twistedEigenfunction`, `summable_correlation_of_integral_eq_zero`,
  `norm_twistedEigenvalue_sub_quadratic_le`,
  `norm_twistedEigenvalue_circleMulMap_sinTwoPi_quadratic_le`,
  `norm_twistedEigenvalue_sinCos_quadratic_le`.

## References

* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).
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
  have := isProbabilityMeasure_expandingCircleMME f; simp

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
  have h := norm_add_le (F x - F 0) (F 0); rw [sub_add_cancel] at h; linarith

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
  have hbd := contraction_ball_bound F (hdist _ hm _ h0) le_rfl; rw [hfp] at hbd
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

private lemma clm_pow_apply {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (n : ℕ) (x : E) : (T ^ n) x = T^[n] x := by
  induction n with | zero => rfl | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      Function.iterate_succ_apply']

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

private lemma expandingSpectralRemComplex_iterate_sub_proj {f : UnitAddCircle → UnitAddCircle}
    {n : ℕ} (hn : 1 ≤ n) (φ : CircleC1ComplexMap) :
    (expandingSpectralRemComplex f)^[n] (φ - expandingSpectralProjComplex f φ) =
      (expandingSpectralRemComplex f)^[n] φ := by
  rw [← clm_pow_apply, map_sub, clm_pow_apply, clm_pow_apply]
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingSpectralProjComplex_apply hf]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hc : ∀ c : ℂ, (expandingSpectralRemComplex f)^[k + 1] (CircleC1ComplexMap.const c) = 0 :=
      fun c ↦ by rw [const_eq_smul_one, Function.iterate_succ_apply, map_smul,
        expandingSpectralRemComplex_one, smul_zero, Function.iterate_fixed (map_zero _) k]
    rw [hc, sub_zero]
  · rw [expandingSpectralProjComplex_of_not_isExpandingCircleMap hf, zero_apply,
      Function.iterate_fixed (map_zero _) n, sub_zero]

end Helpers

section TwistedTransferOp

private noncomputable def normalizedTransferOp (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  ((expandingDeg f : ℂ)⁻¹) • expandingTransferOpComplex f

private lemma normalizedTransferOp_iterate_eq (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (φ : CircleC1ComplexMap) : (normalizedTransferOp f)^[n] φ =
      ((expandingDeg f : ℂ)⁻¹ ^ n) • (expandingTransferOpComplex f)^[n] φ := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', ih, normalizedTransferOp, smul_apply, map_smul, smul_smul,
      Function.iterate_succ_apply', ← pow_succ']

private lemma opNorm_normalizedTransferOp_le (f : UnitAddCircle → UnitAddCircle) :
    ‖normalizedTransferOp f‖ ≤ 1 + Real.exp (expandingDistortionConst f) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  by_cases hf : IsExpandingCircleMap 2 f
  · have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    have h1 := norm_expandingTransferOpComplex_iterate_le f 1 φ
    rw [Function.iterate_one, pow_one] at h1
    rw [normalizedTransferOp, smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
    have hinv : (expandingDeg f : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← mul_assoc, mul_add, inv_mul_cancel₀ (by linarith)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos (expandingDistortionConst f)])
      (norm_nonneg φ)
  · rw [normalizedTransferOp, expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
      smul_zero, zero_apply, norm_zero]; positivity

/-- Twisted Ruelle transfer operator $\hat{\mathcal{L}}_{t, \eta}(\varphi) = K^{-1}
L_{f, \mathbb{C}}(e^{i t \eta} \cdot \varphi)$ for $C^2$ expanding $f$, and $0$ otherwise. -/
noncomputable def twistedTransferOp (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦ ((expandingDeg f : ℂ)⁻¹) • (expandingTransferOpComplex f).comp
      (ContinuousLinearMap.mul ℂ CircleC1ComplexMap (phaseCExp η t))) (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.twistedTransferOp`. -/
lemma twistedTransferOp_def (f : UnitAddCircle → UnitAddCircle) (η : CircleC1VectorField)
    (t : ℝ) : twistedTransferOp f η t = @dite _ (IsExpandingCircleMap 2 f)
      (Classical.propDecidable _) (fun _ ↦ ((expandingDeg f : ℂ)⁻¹) •
        (expandingTransferOpComplex f).comp (ContinuousLinearMap.mul ℂ CircleC1ComplexMap
          (CircleC1ComplexMap.cexp ((Complex.I * t) • CircleC1ComplexMap.ofReal η))))
      (fun _ ↦ 0) := by rw [twistedTransferOp]; rfl

/-- On any map that is not $C^2$ expanding, `twistedTransferOp f η t = 0`. -/
theorem twistedTransferOp_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (t : ℝ) :
    twistedTransferOp f η t = 0 := by rw [twistedTransferOp_def, dite_eq_right hf]

/-- Map-level evaluation of `twistedTransferOp f η t` on `CircleC1ComplexMap`. -/
theorem twistedTransferOp_apply_map {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (t : ℝ) (φ : CircleC1ComplexMap) :
    twistedTransferOp f η t φ = ((expandingDeg f : ℂ)⁻¹) • expandingTransferOpComplex f
      (CircleC1ComplexMap.cexp ((Complex.I * t) • CircleC1ComplexMap.ofReal η) * φ) := by
  rw [twistedTransferOp_def, dite_eq_left hf]; rfl

/-- Pointwise evaluation of `Dynamics.twistedTransferOp f η t`. -/
theorem twistedTransferOp_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (t : ℝ)
    (φ : CircleC1ComplexMap) (x : ℝ) : twistedTransferOp f η t φ x = (expandingDeg f : ℂ)⁻¹ *
      ∑ j : Fin (expandingDeg f), Complex.exp (Complex.I * (t : ℂ) *
        (η (expandingBranch (circleMapLift f) 1 j.val x) : ℂ)) *
        φ (expandingBranch (circleMapLift f) 1 j.val x) := by
  rw [twistedTransferOp_apply_map hf, CircleC1ComplexMap.smul_apply,
    expandingTransferOpComplex_apply hf]
  exact congrArg _ <| Finset.sum_congr rfl fun j _ ↦ by
    simp [CircleC1ComplexMap.mul_apply, CircleC1ComplexMap.cexp_apply, mul_assoc]

/-- At $t = 0$, `twistedTransferOp f η 0` equals `K⁻¹ • expandingTransferOpComplex f`. -/
@[simp] theorem twistedTransferOp_zero (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) :
    twistedTransferOp f η 0 = ((expandingDeg f : ℂ)⁻¹) • expandingTransferOpComplex f := by
  by_cases hf : IsExpandingCircleMap 2 f
  · ext φ x; rw [twistedTransferOp_apply_map hf]; simp [CircleC1ComplexMap.cexp_zero]
  · rw [twistedTransferOp_of_not_isExpandingCircleMap hf,
      expandingTransferOpComplex_of_not_isExpandingCircleMap hf, smul_zero]

/-- Iterated pointwise formula for `(twistedTransferOp f η t)^[n] φ`. -/
theorem twistedTransferOp_iterate_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (t : ℝ) (n : ℕ)
    (φ : CircleC1ComplexMap) (x : ℝ) :
    (twistedTransferOp f η t)^[n] φ x = ((expandingDeg f : ℂ) ^ n)⁻¹ *
      ∑ j : Fin (expandingDeg f ^ n), Complex.exp (Complex.I * (t : ℂ) * ((∑ k ∈ Finset.range n,
        η.toCircle (f^[k] ((expandingBranch (circleMapLift f) n j.val x : ℝ) :
          UnitAddCircle)) : ℝ) : ℂ)) * φ (expandingBranch (circleMapLift f) n j.val x) := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, pow_zero, Fin.sum_univ_one]
    simp only [Fin.val_zero, Finset.range_zero, Finset.sum_empty, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, inv_one, expandingBranch_apply, Function.iterate_zero,
      Nat.cast_zero, add_zero, expandingCircleLiftInv_def]
    exact congrArg φ (Function.leftInverse_invFun Function.injective_id x).symm
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, twistedTransferOp_apply hf,
      Finset.sum_congr rfl fun i _ ↦ by rw [ih, mul_left_comm], ← Finset.mul_sum, ← mul_assoc,
      pow_succ', mul_inv, mul_comm ((expandingDeg f : ℂ)⁻¹)]
    congr 1; simp_rw [Finset.mul_sum]
    set F := circleMapLift f; have hF := isCircleMapLift_circleMapLift hf.continuous
    have hd := hf.one_lt_deriv_circleMapLift
    have hb (i : Fin (expandingDeg f)) (k : Fin (expandingDeg f ^ n)) :
        expandingBranch F n k.val (expandingBranch F 1 i.val x) =
          expandingBranch F (n + 1) (i.val + expandingDeg f * k.val) x :=
      ((bijective_of_one_lt_deriv hd).iterate (n + 1)).1 <| by
        rw [iterate_expandingBranch hd (n + 1), Function.iterate_succ_apply',
          iterate_expandingBranch hd n k.val _, show (k.val : ℝ) = ((k.val : ℤ) : ℝ) by norm_cast,
          hF.map_add_int_eq_add_mul_degree _ (k.val : ℤ), ← hF.circleMapDegree_eq,
          ← hf.coe_expandingDeg, show circleMapLift f (expandingBranch F 1 i.val x) = x + i.val from
            by simpa using iterate_expandingBranch hd 1 i.val x]
        push_cast; ring
    trans ∑ p : Fin (expandingDeg f) × Fin (expandingDeg f ^ n), Complex.exp (Complex.I *
        (t : ℂ) * ((∑ m ∈ Finset.range (n + 1), η.toCircle (f^[m] ((expandingBranch F (n + 1)
          (p.1.val + expandingDeg f * p.2.val) x : ℝ) : UnitAddCircle)) : ℝ) : ℂ)) *
        φ (expandingBranch F (n + 1) (p.1.val + expandingDeg f * p.2.val) x)
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add, ← hb i k, Finset.sum_range_succ,
        coe_iterate_expandingBranch hf hF n k.val _, CircleC1VectorField.toCircle_coe]
      congr 2; push_cast; ring
    · exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans
        (finCongr (pow_succ (expandingDeg f) n).symm))) _ _ fun _ ↦ rfl

/-- Iterated circle-fiber representation of `((twistedTransferOp f η t)^[n] φ).toCircle p`. -/
theorem twistedTransferOp_iterate_toCircle {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (t : ℝ) (n : ℕ)
    (φ : CircleC1ComplexMap) (p : UnitAddCircle) :
    ((twistedTransferOp f η t)^[n] φ).toCircle p = ((expandingDeg f : ℂ) ^ n)⁻¹ *
      ∑ y ∈ (finite_preimage_iterate_singleton hf n p).toFinset, Complex.exp (Complex.I *
        (t : ℂ) * ((∑ k ∈ Finset.range n, η.toCircle (f^[k] y) : ℝ) : ℂ)) * φ.toCircle y := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [CircleC1ComplexMap.toCircle_coe, twistedTransferOp_iterate_apply hf,
    sum_preimage_iterate_singleton_eq hf (isCircleMapLift_circleMapLift hf.continuous) n x]
  exact congrArg _ <| Finset.sum_congr rfl fun j _ ↦ by rw [CircleC1ComplexMap.toCircle_coe]

/-- Specialized circle-fiber representation for `((twistedTransferOp f η t)^[n] 1).toCircle p`. -/
theorem twistedTransferOp_iterate_one_toCircle {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (t : ℝ) (n : ℕ)
    (p : UnitAddCircle) : ((twistedTransferOp f η t)^[n] 1).toCircle p =
      ((expandingDeg f : ℂ) ^ n)⁻¹ * ∑ y ∈ (finite_preimage_iterate_singleton hf n p).toFinset,
        Complex.exp (Complex.I * (t : ℂ) *
          ((∑ k ∈ Finset.range n, η.toCircle (f^[k] y) : ℝ) : ℂ)) := by
  have h1 : ∀ y : UnitAddCircle, (1 : CircleC1ComplexMap).toCircle y = 1 := fun y ↦
    QuotientAddGroup.induction_on y fun _ ↦ by simp
  simpa [h1] using twistedTransferOp_iterate_toCircle hf η t n 1 p

/-- First-order perturbation coefficient $L_0(\eta \cdot \varphi)$ in operator norm. -/
noncomputable def twistedTransferOpDeriv (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  (normalizedTransferOp f).comp
    (ContinuousLinearMap.mul ℂ CircleC1ComplexMap (CircleC1ComplexMap.ofReal η))

/-- Evaluation of `Dynamics.twistedTransferOpDeriv`. -/
theorem twistedTransferOpDeriv_apply (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (φ : CircleC1ComplexMap) : twistedTransferOpDeriv f η φ =
      twistedTransferOp f η 0 (CircleC1ComplexMap.ofReal η * φ) := by
  rw [twistedTransferOpDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    twistedTransferOp_zero]; rfl

/-- Second-order perturbation coefficient $L_0(\eta^2 \cdot \varphi)$ in operator norm. -/
noncomputable def twistedTransferOpSecondDeriv (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  (normalizedTransferOp f).comp
    (ContinuousLinearMap.mul ℂ CircleC1ComplexMap (CircleC1ComplexMap.ofReal η ^ 2))

/-- Evaluation of `Dynamics.twistedTransferOpSecondDeriv`. -/
theorem twistedTransferOpSecondDeriv_apply (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (φ : CircleC1ComplexMap) : twistedTransferOpSecondDeriv f η φ =
      twistedTransferOp f η 0 (CircleC1ComplexMap.ofReal η ^ 2 * φ) := by
  rw [twistedTransferOpSecondDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', twistedTransferOp_zero]; rfl

private lemma opNorm_twistedTransferOp_sub_comp_mul_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) (t : ℝ)
    (A : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap) (ψ : CircleC1ComplexMap)
    (hA : ∀ φ, A φ = normalizedTransferOp f (ψ * φ)) : ‖twistedTransferOp f η t - A‖ ≤
      (1 + Real.exp (expandingDistortionConst f)) * ‖phaseCExp η t - ψ‖ := by
  have hcomp : twistedTransferOp f η t - A = (normalizedTransferOp f).comp
      (ContinuousLinearMap.mul ℂ CircleC1ComplexMap (phaseCExp η t - ψ)) :=
    ContinuousLinearMap.ext fun φ ↦ by
      simp only [sub_apply, twistedTransferOp_apply_map hf, hA φ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply']
      change normalizedTransferOp f (phaseCExp η t * φ) - normalizedTransferOp f (ψ * φ) = _
      rw [← map_sub, sub_mul]
  rw [hcomp, ContinuousLinearMap.opNorm_le_iff (by positivity)]; intro φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  linarith [((normalizedTransferOp f).le_opNorm ((phaseCExp η t - ψ) * φ)).trans ((mul_le_mul
    (opNorm_normalizedTransferOp_le f) (norm_mul_le _ φ) (norm_nonneg _) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)]

private lemma twistedTransferOp_taylor_not_exp {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) (η : CircleC1VectorField) : twistedTransferOp f η 0 = 0 ∧
      twistedTransferOpDeriv f η = 0 ∧ twistedTransferOpSecondDeriv f η = 0 := by
  have h0 := expandingTransferOpComplex_of_not_isExpandingCircleMap hf
  refine ⟨by rw [twistedTransferOp_zero, h0, smul_zero], ?_, ?_⟩ <;>
    · ext φ; simp [twistedTransferOpDeriv_apply, twistedTransferOpSecondDeriv_apply, h0]

/-- Uniform operator-norm bound on `twistedTransferOp f η t`. -/
theorem norm_twistedTransferOp_le (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : ‖twistedTransferOp f η t‖ ≤
      (1 + Real.exp (expandingDistortionConst f)) * (1 + |t| * ‖η‖) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hcomp : twistedTransferOp f η t = (normalizedTransferOp f).comp
        (ContinuousLinearMap.mul ℂ CircleC1ComplexMap (phaseCExp η t)) := by
      ext φ x; rw [twistedTransferOp_apply_map hf, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', normalizedTransferOp, smul_apply, phaseCExp]
    rw [hcomp]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [ContinuousLinearMap.opNorm_mul_apply]; exact mul_le_mul
        (opNorm_normalizedTransferOp_le f) (CircleC1ComplexMap.cexp_ofReal_norm_le t η)
        (norm_nonneg _) (by positivity))
  · rw [twistedTransferOp_of_not_isExpandingCircleMap hf, norm_zero]; positivity

/-- Lipschitz-in-$t$ bound $\|\hat{\mathcal{L}}_{t, \eta} - \hat{\mathcal{L}}_{0, \eta}\| \le
(1 + e^{D(f)})\|\eta\||t|$. -/
theorem norm_twistedTransferOp_sub_zero_le (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : ‖twistedTransferOp f η t - twistedTransferOp f η 0‖ ≤
      (1 + Real.exp (expandingDistortionConst f)) * ‖η‖ * |t| := by
  by_cases hf : IsExpandingCircleMap 2 f
  · linarith [(opNorm_twistedTransferOp_sub_comp_mul_le hf η t (twistedTransferOp f η 0) 1
      fun φ ↦ by rw [one_mul, twistedTransferOp_zero]; rfl).trans (mul_le_mul_of_nonneg_left
        (CircleC1ComplexMap.cexp_taylor_zero_bound t η) (by positivity))]
  · rw [twistedTransferOp_of_not_isExpandingCircleMap hf,
      (twistedTransferOp_taylor_not_exp hf η).1, sub_self, norm_zero]; positivity

/-- First-order Taylor remainder bound for `twistedTransferOp` in operator norm. -/
theorem norm_twistedTransferOp_taylor_one_le (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) :
    ‖twistedTransferOp f η t -
        (twistedTransferOp f η 0 + (Complex.I * t) • twistedTransferOpDeriv f η)‖ ≤
      (1 + Real.exp (expandingDistortionConst f)) * (t ^ 2 * ‖η‖ ^ 2 / 2) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · refine (opNorm_twistedTransferOp_sub_comp_mul_le hf η t _
      (1 + (Complex.I * t) • CircleC1ComplexMap.ofReal η) fun φ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (CircleC1ComplexMap.cexp_taylor_one_bound t η) (by positivity))
    rw [add_apply, smul_apply, twistedTransferOpDeriv_apply, twistedTransferOp_zero, smul_apply,
      add_mul, one_mul, smul_mul_assoc, map_add, map_smul]; rfl
  · obtain ⟨h0, h1, _⟩ := twistedTransferOp_taylor_not_exp hf η
    rw [twistedTransferOp_of_not_isExpandingCircleMap hf, h0, h1, smul_zero, add_zero, sub_self,
      norm_zero]
    positivity

/-- Second-order Taylor remainder bound for `twistedTransferOp` in operator norm. -/
theorem norm_twistedTransferOp_taylor_two_le (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) :
    ‖twistedTransferOp f η t - (twistedTransferOp f η 0 +
        (Complex.I * t) • twistedTransferOpDeriv f η -
        ((t ^ 2 / 2 : ℂ)) • twistedTransferOpSecondDeriv f η)‖ ≤
      (1 + Real.exp (expandingDistortionConst f)) * (|t| ^ 3 * ‖η‖ ^ 3 / 6) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · refine (opNorm_twistedTransferOp_sub_comp_mul_le hf η t _
      (1 + (Complex.I * t) • CircleC1ComplexMap.ofReal η -
        ((t ^ 2 / 2 : ℂ)) • CircleC1ComplexMap.ofReal η ^ 2) fun φ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (CircleC1ComplexMap.cexp_taylor_two_bound t η) (by positivity))
    rw [sub_apply, add_apply, smul_apply, smul_apply, twistedTransferOpDeriv_apply,
      twistedTransferOpSecondDeriv_apply, twistedTransferOp_zero, smul_apply, sub_mul, add_mul,
      one_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_add, map_smul, map_smul]; rfl
  · obtain ⟨h0, h1, h2⟩ := twistedTransferOp_taylor_not_exp hf η
    rw [twistedTransferOp_of_not_isExpandingCircleMap hf, h0, h1, h2, smul_zero, smul_zero,
      add_zero, sub_zero, sub_self, norm_zero]
    positivity

end TwistedTransferOp

section NormalizedResolvent

/-- Normalized complex spectral remainder $Q_0 = K^{-1} Q_{f, \mathbb{C}}$. -/
noncomputable def normalizedTransferRem (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  ((expandingDeg f : ℂ)⁻¹) • expandingSpectralRemComplex f

/-- Definitional equality for `Dynamics.normalizedTransferRem`. -/
lemma normalizedTransferRem_def (f : UnitAddCircle → UnitAddCircle) :
    normalizedTransferRem f = ((expandingDeg f : ℂ)⁻¹) • expandingSpectralRemComplex f := by
  rw [normalizedTransferRem]

/-- Evaluation of `Dynamics.normalizedTransferRem f`. -/
theorem normalizedTransferRem_apply (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : normalizedTransferRem f φ =
      ((expandingDeg f : ℂ)⁻¹) • expandingSpectralRemComplex f φ := by
  rw [normalizedTransferRem_def, smul_apply]

/-- On any map that is not $C^2$ expanding, `normalizedTransferRem f = 0`. -/
theorem normalizedTransferRem_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) : normalizedTransferRem f = 0 := by
  ext φ; simp [normalizedTransferRem_apply, expandingSpectralRemComplex_apply,
    expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
    expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Iterates of `normalizedTransferRem f` equal $K^{-n} Q_{f, \mathbb{C}}^n$. -/
theorem normalizedTransferRem_iterate_eq (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (φ : CircleC1ComplexMap) : (normalizedTransferRem f)^[n] φ =
      ((expandingDeg f : ℂ)⁻¹ ^ n) • (expandingSpectralRemComplex f)^[n] φ := by
  induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih,
    normalizedTransferRem_apply, map_smul, smul_smul, Function.iterate_succ_apply', ← pow_succ']

/-- Annihilation of $1$ by `normalizedTransferRem f`. -/
theorem normalizedTransferRem_one (f : UnitAddCircle → UnitAddCircle) :
    normalizedTransferRem f 1 = 0 := by
  rw [normalizedTransferRem_apply, expandingSpectralRemComplex_one, smul_zero]

/-- Orthogonality $\Pi_{f, \mathbb{C}}(Q_0 \varphi) = 0$. -/
theorem expandingSpectralProjComplex_comp_normalizedTransferRem
    (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1ComplexMap) :
    expandingSpectralProjComplex f (normalizedTransferRem f φ) = 0 := by
  rw [normalizedTransferRem_apply, map_smul,
    expandingSpectralProjComplex_comp_expandingSpectralRemComplex, smul_zero]

/-- Spectral decomposition $L_0 = \Pi_{f, \mathbb{C}} + Q_0$ on `CircleC1ComplexMap`. -/
theorem twistedTransferOp_zero_eq_proj_add_rem (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (φ : CircleC1ComplexMap) :
    twistedTransferOp f η 0 φ = expandingSpectralProjComplex f φ + normalizedTransferRem f φ := by
  rw [twistedTransferOp_zero, smul_apply, normalizedTransferRem_apply]
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingTransferOpComplex_eq_proj_add_rem, smul_add, smul_smul,
      inv_mul_cancel₀ (expandingDeg_ne_zero hf), one_smul]
  · simp [expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
      expandingSpectralRemComplex_apply,
      expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Exponential decay $\|Q_0^n \varphi\|_1 \le 2 e^{D(f)} K^{-n} \|\varphi\|_1$. -/
theorem norm_normalizedTransferRem_iterate_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (φ : CircleC1ComplexMap) : ‖(normalizedTransferRem f)^[n] φ‖ ≤
      2 * Real.exp (expandingDistortionConst f) * ((expandingDeg f : ℝ)⁻¹ ^ n) * ‖φ‖ := by
  rw [normalizedTransferRem_iterate_eq, norm_smul, norm_pow, norm_inv, Complex.norm_natCast]
  have h := norm_inv_deg_pow_smul_expandingSpectralRemComplex_iterate_le f n φ
  rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at h

/-- Operator-norm exponential decay $\|Q_0^n\| \le 2 e^{D(f)} K^{-n}$. -/
theorem opNorm_normalizedTransferRem_pow_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    ‖(normalizedTransferRem f) ^ n‖ ≤
      2 * Real.exp (expandingDistortionConst f) * ((expandingDeg f : ℝ)⁻¹ ^ n) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦
    (clm_pow_apply (normalizedTransferRem f) n φ).symm ▸ norm_normalizedTransferRem_iterate_le f n φ

private lemma summable_normalizedTransferRem_norm_succ {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) :
    Summable (fun k : ℕ ↦ ‖(normalizedTransferRem f)^[k + 1] φ‖) :=
  have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  (((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left
    (2 * Real.exp (expandingDistortionConst f) * (expandingDeg f : ℝ)⁻¹)).mul_right
    ‖φ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      simpa [pow_succ', mul_assoc] using norm_normalizedTransferRem_iterate_le f (k + 1) φ

private lemma tsum_norm_normalizedTransferRem_succ_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) :
    ∑' k : ℕ, ‖(normalizedTransferRem f)^[k + 1] φ‖ ≤
      2 * Real.exp (expandingDistortionConst f) * ‖φ‖ := by
  have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hinv : (expandingDeg f : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ((summable_normalizedTransferRem_norm_succ hf φ).tsum_le_tsum (fun k ↦ by
      simpa [pow_succ', mul_assoc] using norm_normalizedTransferRem_iterate_le f (k + 1) φ)
    (((summable_geometric_of_lt_one (by positivity) hinv).mul_left (2 * Real.exp
      (expandingDistortionConst f) * (expandingDeg f : ℝ)⁻¹)).mul_right ‖φ‖)).trans ?_
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv,
    mul_assoc (2 * Real.exp (expandingDistortionConst f))]
  have hgeom : (expandingDeg f : ℝ)⁻¹ * (1 - (expandingDeg f : ℝ)⁻¹)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (sub_pos.mpr hinv)]; linarith [inv_anti₀ (by norm_num) hK]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity))
    (norm_nonneg φ)).trans_eq (by ring)

private lemma normalizedTransferRem_iterate_sub_proj (f : UnitAddCircle → UnitAddCircle)
    {k : ℕ} (hk : 1 ≤ k) (φ : CircleC1ComplexMap) :
    (normalizedTransferRem f)^[k] (φ - expandingSpectralProjComplex f φ) =
      (normalizedTransferRem f)^[k] φ := by
  rw [normalizedTransferRem_iterate_eq, expandingSpectralRemComplex_iterate_sub_proj hk,
    ← normalizedTransferRem_iterate_eq]

private lemma summable_normalizedTransferRem_sub_proj {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) : Summable (fun n : ℕ ↦
      (normalizedTransferRem f)^[n] (φ - expandingSpectralProjComplex f φ)) := by
  refine (summable_nat_add_iff 1).mp ?_
  simp_rw [fun k ↦ normalizedTransferRem_iterate_sub_proj f (Nat.succ_pos k) φ]
  exact (summable_normalizedTransferRem_norm_succ hf φ).of_norm

/-- Resolvent $R_0 = (I - Q_0)^{-1}(I - \Pi_{f, \mathbb{C}})$ for $C^2$ expanding $f$. -/
noncomputable def normalizedTransferRemResolvent (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _) (fun hf ↦
    LinearMap.mkContinuous
      { toFun := fun φ ↦
          ∑' n : ℕ, (normalizedTransferRem f)^[n] (φ - expandingSpectralProjComplex f φ)
        map_add' := fun φ ψ ↦ by
          rw [map_add, add_sub_add_comm]; simp_rw [← clm_pow_apply, map_add, clm_pow_apply]
          exact (summable_normalizedTransferRem_sub_proj hf φ).tsum_add
            (summable_normalizedTransferRem_sub_proj hf ψ)
        map_smul' := fun c φ ↦ by
          simp only [RingHom.id_apply, map_smul, ← smul_sub]
          simp_rw [← clm_pow_apply, map_smul, clm_pow_apply]
          exact (summable_normalizedTransferRem_sub_proj hf φ).tsum_const_smul c }
      (4 * Real.exp (expandingDistortionConst f)) fun φ ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk,
          (summable_normalizedTransferRem_sub_proj hf φ).tsum_eq_zero_add,
          Function.iterate_zero_apply]
        have htail : ‖∑' k : ℕ, (normalizedTransferRem f)^[k + 1]
            (φ - expandingSpectralProjComplex f φ)‖ ≤
            2 * Real.exp (expandingDistortionConst f) * ‖φ‖ := by
          simp_rw [fun k ↦ normalizedTransferRem_iterate_sub_proj f (Nat.succ_pos k) φ]
          exact (norm_tsum_le_tsum_norm (summable_normalizedTransferRem_norm_succ hf φ)).trans
            (tsum_norm_normalizedTransferRem_succ_le hf φ)
        have hexp := exp_dist_ge_one f
        nlinarith [norm_nonneg φ, (norm_add_le (φ - expandingSpectralProjComplex f φ) _).trans
          (add_le_add (norm_idSubProj_apply_le f φ) htail)]) (fun _ ↦ 0)

/-- On any map that is not $C^2$ expanding, `normalizedTransferRemResolvent f = 0`. -/
theorem normalizedTransferRemResolvent_of_not_isExpandingCircleMap
    {f : UnitAddCircle → UnitAddCircle} (hf : ¬ IsExpandingCircleMap 2 f) :
    normalizedTransferRemResolvent f = 0 := by
  rw [normalizedTransferRemResolvent, dite_eq_right hf]

/-- Series evaluation of `Dynamics.normalizedTransferRemResolvent f` for $C^2$ expanding $f$. -/
theorem normalizedTransferRemResolvent_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) :
    normalizedTransferRemResolvent f φ = ∑' n : ℕ, ((expandingDeg f : ℂ)⁻¹ ^ n) •
      (expandingSpectralRemComplex f)^[n] (φ - expandingSpectralProjComplex f φ) := by
  rw [normalizedTransferRemResolvent, dite_eq_left hf]
  change ∑' n : ℕ, (normalizedTransferRem f)^[n] (φ - expandingSpectralProjComplex f φ) = _
  simp_rw [normalizedTransferRem_iterate_eq]

/-- Definitional characterization of `Dynamics.normalizedTransferRemResolvent`. -/
lemma normalizedTransferRemResolvent_def (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : normalizedTransferRemResolvent f φ =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun _ ↦ ∑' n : ℕ, ((expandingDeg f : ℂ)⁻¹ ^ n) •
          (expandingSpectralRemComplex f)^[n] (φ - expandingSpectralProjComplex f φ))
        (fun _ ↦ 0) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [dite_eq_left hf, normalizedTransferRemResolvent_apply hf]
  · rw [dite_eq_right hf, normalizedTransferRemResolvent_of_not_isExpandingCircleMap hf,
      zero_apply]

/-- Annihilation of $1$ by `normalizedTransferRemResolvent f`. -/
@[simp] theorem normalizedTransferRemResolvent_one (f : UnitAddCircle → UnitAddCircle) :
    normalizedTransferRemResolvent f 1 = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [normalizedTransferRemResolvent_apply hf, CircleC1ComplexMap.one_eq_const,
      expandingSpectralProjComplex_const hf, sub_self]; simp
  · rw [normalizedTransferRemResolvent_of_not_isExpandingCircleMap hf, zero_apply]

/-- Orthogonality $\Pi_{f, \mathbb{C}}(R_0 \varphi) = 0$. -/
theorem expandingSpectralProjComplex_comp_normalizedTransferRemResolvent
    (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1ComplexMap) :
    expandingSpectralProjComplex f (normalizedTransferRemResolvent f φ) = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [normalizedTransferRemResolvent_apply hf, (expandingSpectralProjComplex f).map_tsum (by
      simpa only [← normalizedTransferRem_iterate_eq] using
        summable_normalizedTransferRem_sub_proj hf φ), tsum_congr fun n ↦ ?_, tsum_zero]
    rw [map_smul]; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [expandingSpectralProjComplex_idem]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [expandingSpectralRemComplex_iterate_sub_proj hn, Function.iterate_succ_apply',
        expandingSpectralProjComplex_comp_expandingSpectralRemComplex, smul_zero]
  · rw [normalizedTransferRemResolvent_of_not_isExpandingCircleMap hf, zero_apply, map_zero]

/-- Zero-mean property $\int_{\mathbb{S}} \overline{R_0 \varphi}\, d\mu_f = 0$. -/
theorem integral_normalizedTransferRemResolvent (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : ∫ p : UnitAddCircle,
      (normalizedTransferRemResolvent f φ).toCircle p ∂(expandingCircleMME f) = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · simpa [expandingSpectralProjComplex_apply hf] using congrArg
      (fun ψ : CircleC1ComplexMap ↦ ψ 0)
      (expandingSpectralProjComplex_comp_normalizedTransferRemResolvent f φ)
  · rw [normalizedTransferRemResolvent_of_not_isExpandingCircleMap hf, zero_apply, show
      (0 : CircleC1ComplexMap).toCircle = fun _ ↦ (0 : ℂ) from circle_funext_coe fun _ ↦ by simp,
      integral_zero]

/-- Operator-norm bound $\|R_0\| \le 4 e^{D(f)}$. -/
theorem opNorm_normalizedTransferRemResolvent_le (f : UnitAddCircle → UnitAddCircle) :
    ‖normalizedTransferRemResolvent f‖ ≤ 4 * Real.exp (expandingDistortionConst f) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [normalizedTransferRemResolvent, dite_eq_left hf]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  · rw [normalizedTransferRemResolvent_of_not_isExpandingCircleMap hf, norm_zero]; positivity

/-- Pointwise norm bound $\|R_0 \varphi\|_1 \le 4 e^{D(f)} \|\varphi\|_1$. -/
theorem norm_normalizedTransferRemResolvent_apply_le (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) :
    ‖normalizedTransferRemResolvent f φ‖ ≤ 4 * Real.exp (expandingDistortionConst f) * ‖φ‖ :=
  ((normalizedTransferRemResolvent f).le_opNorm φ).trans
    (mul_le_mul_of_nonneg_right (opNorm_normalizedTransferRemResolvent_le f) (norm_nonneg φ))

/-- Right-resolvent identity $(I - Q_0)(R_0 \varphi) = \varphi - \Pi_{f, \mathbb{C}} \varphi$. -/
theorem id_sub_normalizedTransferRem_comp_resolvent {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) :
    (ContinuousLinearMap.id ℂ CircleC1ComplexMap - normalizedTransferRem f)
        (normalizedTransferRemResolvent f φ) = φ - expandingSpectralProjComplex f φ := by
  have hs := summable_normalizedTransferRem_sub_proj hf φ
  rw [sub_apply, ContinuousLinearMap.coe_id', id_eq, show normalizedTransferRem f
      (normalizedTransferRemResolvent f φ) = normalizedTransferRemResolvent f φ -
        (φ - expandingSpectralProjComplex f φ) by
    rw [normalizedTransferRemResolvent_apply hf]; simp_rw [← normalizedTransferRem_iterate_eq]
    rw [(normalizedTransferRem f).map_tsum hs]
    simp_rw [← Function.iterate_succ_apply' (normalizedTransferRem f)]
    have hsplit := hs.tsum_eq_zero_add
    rw [Function.iterate_zero_apply] at hsplit; rw [hsplit, add_sub_cancel_left], sub_sub_cancel]

/-- Commutation $R_0(Q_0 \varphi) = Q_0(R_0 \varphi)$ on `CircleC1ComplexMap`. -/
theorem normalizedTransferRemResolvent_comp_rem (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : normalizedTransferRemResolvent f (normalizedTransferRem f φ) =
      normalizedTransferRem f (normalizedTransferRemResolvent f φ) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · have hsub : normalizedTransferRem f (φ - expandingSpectralProjComplex f φ) =
        normalizedTransferRem f φ := by
      simpa only [Function.iterate_one] using normalizedTransferRem_iterate_sub_proj f le_rfl φ
    rw [normalizedTransferRemResolvent_apply hf, normalizedTransferRemResolvent_apply hf]
    simp_rw [← normalizedTransferRem_iterate_eq,
      expandingSpectralProjComplex_comp_normalizedTransferRem, sub_zero]
    rw [(normalizedTransferRem f).map_tsum (summable_normalizedTransferRem_sub_proj hf φ)]
    exact tsum_congr fun n ↦ by
      rw [← hsub, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  · simp [normalizedTransferRemResolvent_of_not_isExpandingCircleMap hf]

/-- Left-resolvent identity $R_0((I - Q_0)\varphi) = \varphi - \Pi_{f, \mathbb{C}} \varphi$. -/
theorem resolvent_comp_id_sub_normalizedTransferRem {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) :
    normalizedTransferRemResolvent f
        ((ContinuousLinearMap.id ℂ CircleC1ComplexMap - normalizedTransferRem f) φ) =
      φ - expandingSpectralProjComplex f φ := by
  rw [sub_apply, ContinuousLinearMap.coe_id', id_eq, map_sub,
    normalizedTransferRemResolvent_comp_rem]
  simpa only [sub_apply, ContinuousLinearMap.coe_id', id_eq] using
    id_sub_normalizedTransferRem_comp_resolvent hf φ

end NormalizedResolvent

section DecayRadius

/-- Explicit step index $m = \lfloor \log_{\max(K, 2)} \lceil 8 e^{D(f)} \rceil_+ \rfloor + 1$
guaranteeing $2 e^{D(f)} K^{-m} \le 1 / 4$. -/
noncomputable def twistedDecayStep (f : UnitAddCircle → UnitAddCircle) : ℕ :=
  Nat.log (max (expandingDeg f) 2) ⌈8 * Real.exp (expandingDistortionConst f)⌉₊ + 1

/-- Lower bound `1 ≤ twistedDecayStep f`. -/
theorem one_le_twistedDecayStep (f : UnitAddCircle → UnitAddCircle) : 1 ≤ twistedDecayStep f :=
  Nat.le_add_left 1 _

/-- At step $m = \mathrm{twistedDecayStep}\ f$, $2 e^{D(f)} K^{-m} \le 1 / 4$. -/
theorem twistedDecayStep_bound {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : 2 * Real.exp (expandingDistortionConst f) *
      ((expandingDeg f : ℝ)⁻¹ ^ twistedDecayStep f) ≤ 1 / 4 := by
  have hK := hf.two_le_expandingDeg
  have hlt : (⌈8 * Real.exp (expandingDistortionConst f)⌉₊ : ℝ) <
      (expandingDeg f : ℝ) ^ twistedDecayStep f := by
    exact_mod_cast (by rw [twistedDecayStep, max_eq_left hK]
                       exact Nat.lt_pow_succ_log_self (by omega) _)
  rw [inv_pow]
  exact (mul_inv_le_iff₀ (pow_pos (by exact_mod_cast (by omega : 0 < expandingDeg f)) _)).mpr
    (by linarith [(Nat.le_ceil _).trans hlt.le])

/-- Geometric decay rate $\xi = 2^{-1 / m} \in (0, 1)$ per step of `twistedSpectralRem`. -/
noncomputable def twistedDecayRate (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  (2 : ℝ) ^ (-(twistedDecayStep f : ℝ)⁻¹)

/-- The decay rate `twistedDecayRate f` lies strictly inside $(0, 1)$. -/
theorem twistedDecayRate_mem_Ioo (f : UnitAddCircle → UnitAddCircle) :
    twistedDecayRate f ∈ Set.Ioo 0 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_lt_zero.mpr (inv_pos.mpr (by exact_mod_cast one_le_twistedDecayStep f)))⟩

/-- Raising `twistedDecayRate f` to `twistedDecayStep f` equals $1 / 2$. -/
theorem twistedDecayRate_pow_decayStep (f : UnitAddCircle → UnitAddCircle) :
    twistedDecayRate f ^ twistedDecayStep f = 1 / 2 := by
  have hm : (twistedDecayStep f : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := one_le_twistedDecayStep f; omega)
  rw [twistedDecayRate, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show -(twistedDecayStep f : ℝ)⁻¹ * (twistedDecayStep f : ℝ) = -1 by field_simp,
    Real.rpow_neg_one, one_div]

/-- Explicit closed-form perturbation radius $\delta(f, \eta) > 0$ on $|t| \le \delta(f, \eta)$,
and $0$ if $f$ is not $C^2$ expanding. -/
noncomputable def twistedPerturbRadius (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) : ℝ :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦ (1024 * (twistedDecayStep f : ℝ) * (2 * Real.exp (expandingDistortionConst f) + 1) ^
      twistedDecayStep f * Real.exp (expandingDistortionConst f) ^ 2 * (‖η‖ + 1))⁻¹) (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.twistedPerturbRadius`. -/
lemma twistedPerturbRadius_def (f : UnitAddCircle → UnitAddCircle) (η : CircleC1VectorField) :
    twistedPerturbRadius f η = @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
      (fun _ ↦ (1024 * (twistedDecayStep f : ℝ) *
        (2 * Real.exp (expandingDistortionConst f) + 1) ^ twistedDecayStep f *
        Real.exp (expandingDistortionConst f) ^ 2 * (‖η‖ + 1))⁻¹) (fun _ ↦ 0) := by
  rw [twistedPerturbRadius]

/-- Evaluation of `Dynamics.twistedPerturbRadius` for a $C^2$ expanding circle map. -/
theorem twistedPerturbRadius_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) :
    twistedPerturbRadius f η = (1024 * (twistedDecayStep f : ℝ) *
      (2 * Real.exp (expandingDistortionConst f) + 1) ^ twistedDecayStep f *
      Real.exp (expandingDistortionConst f) ^ 2 * (‖η‖ + 1))⁻¹ := by
  rw [twistedPerturbRadius_def, dite_eq_left hf]

/-- On any map that is not $C^2$ expanding, `twistedPerturbRadius f η = 0`. -/
theorem twistedPerturbRadius_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) (η : CircleC1VectorField) :
    twistedPerturbRadius f η = 0 := by rw [twistedPerturbRadius_def, dite_eq_right hf]

/-- Positivity of `twistedPerturbRadius f η` for any $C^2$ expanding circle map $f$. -/
theorem twistedPerturbRadius_pos {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) : 0 < twistedPerturbRadius f η := by
  rw [twistedPerturbRadius_apply hf]
  have hm : (0 : ℝ) < twistedDecayStep f := by exact_mod_cast one_le_twistedDecayStep f
  have hnorm : 0 < ‖η‖ + 1 := by linarith [norm_nonneg η]
  positivity

/-- Nonnegativity of `twistedPerturbRadius f η`. -/
theorem twistedPerturbRadius_nonneg (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) : 0 ≤ twistedPerturbRadius f η := by
  by_cases hf : IsExpandingCircleMap 2 f
  · exact (twistedPerturbRadius_pos hf η).le
  · rw [twistedPerturbRadius_of_not_isExpandingCircleMap hf]

private lemma radius_scaled_norm_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : 1024 * (twistedDecayStep f : ℝ) *
      (2 * Real.exp (expandingDistortionConst f) + 1) ^ twistedDecayStep f *
      Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| ≤ 1 := by
  rw [twistedPerturbRadius_apply hf] at ht
  let E := Real.exp (expandingDistortionConst f); let m := twistedDecayStep f
  have hm : (0 : ℝ) < m := by exact_mod_cast one_le_twistedDecayStep f
  let d := 1024 * (m : ℝ) * (2 * E + 1) ^ m * E ^ 2 * (‖η‖ + 1); have hd : 0 < d := by positivity
  exact (by nlinarith [abs_nonneg t, (by positivity : 0 ≤ (m : ℝ) * (2 * E + 1) ^ m * E ^ 2)] :
    1024 * (m : ℝ) * (2 * E + 1) ^ m * E ^ 2 * ‖η‖ * |t| ≤ d * |t|).trans
    ((mul_le_mul_of_nonneg_left ht hd.le).trans_eq (mul_inv_cancel₀ hd.ne'))

private lemma radius_quad_norm_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    1024 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| ≤ 1 := by
  let E := Real.exp (expandingDistortionConst f); have hE := exp_dist_ge_one f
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

end DecayRadius

section PerturbedEigenpair

private noncomputable def zeroMeanBall (f : UnitAddCircle → UnitAddCircle) :
    Set CircleC1ComplexMap := Metric.closedBall 0 1 ∩ (mmeFunctionalCLM f) ⁻¹' {0}

private lemma isClosed_zeroMeanBall (f : UnitAddCircle → UnitAddCircle) :
    IsClosed (zeroMeanBall f) :=
  Metric.isClosed_closedBall.inter (isClosed_singleton.preimage (mmeFunctionalCLM f).continuous)

private lemma zero_mem_zeroMeanBall (f : UnitAddCircle → UnitAddCircle) :
    (0 : CircleC1ComplexMap) ∈ zeroMeanBall f := ⟨Metric.mem_closedBall_self zero_le_one, by simp⟩

private noncomputable def kappaMap (f : UnitAddCircle → UnitAddCircle) (η : CircleC1VectorField)
    (t : ℝ) (w : CircleC1ComplexMap) : ℂ := mmeFunctionalCLM f (phaseCExp η t * (1 + w))

private noncomputable def eigenPhiMap (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) (w : CircleC1ComplexMap) : CircleC1ComplexMap :=
  normalizedTransferRemResolvent f ((1 - kappaMap f η t w) • w +
    idSubProj f ((twistedTransferOp f η t - twistedTransferOp f η 0) (1 + w)))

private lemma norm_one_sub_kappaMap_le (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) {w : CircleC1ComplexMap} (hw : w ∈ zeroMeanBall f) :
    ‖1 - kappaMap f η t w‖ ≤ 2 * ‖η‖ * |t| := by
  have hw1 : ‖w‖ ≤ 1 := by simpa [zeroMeanBall, dist_zero_right] using hw.1
  have h1 : mmeFunctionalCLM f (1 + w) = 1 := by rw [map_add, mmeFunctionalCLM_one, hw.2, add_zero]
  have h2 : ‖(1 : CircleC1ComplexMap) + w‖ ≤ 2 :=
    (norm_add_le 1 w).trans (by rw [CircleC1ComplexMap.norm_one]; linarith)
  rw [show 1 - kappaMap f η t w = -mmeFunctionalCLM f ((phaseCExp η t - 1) * (1 + w)) by
    rw [kappaMap, ← h1, sub_mul, one_mul, map_sub, neg_sub], norm_neg]; dsimp [phaseCExp]
  exact ((mmeFunctionalCLM_apply_le f _).trans (norm_mul_le _ _)).trans ((mul_le_mul
    (CircleC1ComplexMap.cexp_taylor_zero_bound t η) h2 (norm_nonneg _) (by positivity)).trans_eq
    (by ring))

private lemma norm_eigenPhiMap_zero_le (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : ‖eigenPhiMap f η t 0‖ ≤
      8 * Real.exp (expandingDistortionConst f) * (1 + Real.exp (expandingDistortionConst f)) *
        ‖η‖ * |t| := by
  rw [eigenPhiMap, smul_zero, zero_add, add_zero]
  have hD := (twistedTransferOp f η t - twistedTransferOp f η 0).le_opNorm 1
  rw [CircleC1ComplexMap.norm_one, mul_one] at hD
  nlinarith [Real.exp_pos (expandingDistortionConst f),
    norm_normalizedTransferRemResolvent_apply_le f
      (idSubProj f ((twistedTransferOp f η t - twistedTransferOp f η 0) 1)),
    norm_idSubProj_apply_le f ((twistedTransferOp f η t - twistedTransferOp f η 0) 1),
    hD.trans (norm_twistedTransferOp_sub_zero_le f η t)]

private lemma eigenPhiMap_dist_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) {w₁ w₂ : CircleC1ComplexMap} (hw₁ : w₁ ∈ zeroMeanBall f)
    (hw₂ : w₂ ∈ zeroMeanBall f) :
    dist (eigenPhiMap f η t w₁) (eigenPhiMap f η t w₂) ≤ (1 / 2 : ℝ) * dist w₁ w₂ := by
  let E := Real.exp (expandingDistortionConst f)
  let Δ := twistedTransferOp f η t - twistedTransferOp f η 0
  have hdiff : eigenPhiMap f η t w₁ - eigenPhiMap f η t w₂ = normalizedTransferRemResolvent f
      ((1 - kappaMap f η t w₁) • (w₁ - w₂) + (kappaMap f η t w₂ - kappaMap f η t w₁) • w₂ +
        idSubProj f (Δ (w₁ - w₂))) := by
    rw [eigenPhiMap, eigenPhiMap, ← map_sub]; congr 1
    rw [add_sub_add_comm, ← map_sub (idSubProj f), ← map_sub Δ,
      show 1 + w₁ - (1 + w₂) = w₁ - w₂ by abel]; simp only [sub_smul, one_smul, smul_sub]; abel
  have h1 : ‖(1 - kappaMap f η t w₁) • (w₁ - w₂)‖ ≤ 2 * ‖η‖ * |t| * ‖w₁ - w₂‖ :=
    (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right
      (norm_one_sub_kappaMap_le f η t hw₁) (norm_nonneg _))
  have h2 : ‖(kappaMap f η t w₂ - kappaMap f η t w₁) • w₂‖ ≤ ‖η‖ * |t| * ‖w₁ - w₂‖ := by
    rw [norm_smul, norm_sub_rev, show kappaMap f η t w₁ - kappaMap f η t w₂ =
        mmeFunctionalCLM f ((phaseCExp η t - 1) * (w₁ - w₂)) by
      rw [kappaMap, kappaMap, ← map_sub, show phaseCExp η t * (1 + w₁) -
        phaseCExp η t * (1 + w₂) = (phaseCExp η t - 1) * (w₁ - w₂) + (w₁ - w₂) by ring,
        map_add, map_sub, show mmeFunctionalCLM f w₁ = 0 from hw₁.2,
        show mmeFunctionalCLM f w₂ = 0 from hw₂.2, sub_zero, add_zero]]; dsimp [phaseCExp]
    have hw₂' : ‖w₂‖ ≤ 1 := by simpa [zeroMeanBall, dist_zero_right] using hw₂.1
    have h2a := (mmeFunctionalCLM_apply_le f ((CircleC1ComplexMap.cexp ((Complex.I * t) •
      CircleC1ComplexMap.ofReal η) - 1) * (w₁ - w₂))).trans (norm_mul_le _ _)
    exact (mul_le_mul h2a hw₂' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_right (CircleC1ComplexMap.cexp_taylor_zero_bound t η)
        (norm_nonneg _)).trans_eq (by ring))
  have h3 : ‖idSubProj f (Δ (w₁ - w₂))‖ ≤ 2 * (1 + E) * ‖η‖ * |t| * ‖w₁ - w₂‖ := by
    linarith [norm_idSubProj_apply_le f (Δ (w₁ - w₂)), (Δ.le_opNorm (w₁ - w₂)).trans
      (mul_le_mul_of_nonneg_right (norm_twistedTransferOp_sub_zero_le f η t) (norm_nonneg _))]
  have htri : ‖(1 - kappaMap f η t w₁) • (w₁ - w₂) +
      (kappaMap f η t w₂ - kappaMap f η t w₁) • w₂ + idSubProj f (Δ (w₁ - w₂))‖ ≤
      (5 + 2 * E) * ‖η‖ * |t| * ‖w₁ - w₂‖ := norm_add₃_le.trans (by linarith)
  have hE : 1 ≤ E := exp_dist_ge_one f
  have hcoef := radius_half_le hf ht (by nlinarith : 4 * E * (5 + 2 * E) ≤ 512 * E ^ 2)
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  nlinarith [norm_nonneg (w₁ - w₂), (norm_normalizedTransferRemResolvent_apply_le f _).trans
    (mul_le_mul_of_nonneg_left htri (by positivity))]

private lemma eigenPhiMap_mapsTo {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    Set.MapsTo (eigenPhiMap f η t) (zeroMeanBall f) (zeroMeanBall f) := fun w hw ↦ by
  refine ⟨?_, integral_normalizedTransferRemResolvent f _⟩
  let E := Real.exp (expandingDistortionConst f); have hE : 1 ≤ E := exp_dist_ge_one f
  have hhalf := radius_half_le hf ht (by nlinarith : 8 * E * (1 + E) ≤ 512 * E ^ 2)
  have hbd := contraction_ball_bound (eigenPhiMap f η t) (eigenPhiMap_dist_le hf η ht hw
    (zero_mem_zeroMeanBall f)) (norm_eigenPhiMap_zero_le f η t)
  have hw1 : ‖w‖ ≤ 1 := by simpa [zeroMeanBall, dist_zero_right] using hw.1
  rw [Metric.mem_closedBall, dist_zero_right]; linarith

private noncomputable def eigenFixedPt {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : CircleC1ComplexMap :=
  (halfContractionPt (isClosed_zeroMeanBall f) (zero_mem_zeroMeanBall f) (eigenPhiMap f η t)
    (eigenPhiMap_mapsTo hf η ht) fun _ hw₁ _ hw₂ ↦ eigenPhiMap_dist_le hf η ht hw₁ hw₂).val

private lemma eigenFixedPt_spec {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : eigenFixedPt hf η ht ∈ zeroMeanBall f ∧
      eigenPhiMap f η t (eigenFixedPt hf η ht) = eigenFixedPt hf η ht ∧
      ‖eigenFixedPt hf η ht‖ ≤ 16 * Real.exp (expandingDistortionConst f) *
        (1 + Real.exp (expandingDistortionConst f)) * ‖η‖ * |t| := by
  obtain ⟨hm, hfp, hle⟩ := (halfContractionPt (isClosed_zeroMeanBall f) (zero_mem_zeroMeanBall f)
    (eigenPhiMap f η t) (eigenPhiMap_mapsTo hf η ht) fun _ hw₁ _ hw₂ ↦
      eigenPhiMap_dist_le hf η ht hw₁ hw₂).property
  exact ⟨hm, hfp, hle.trans (by linarith [norm_eigenPhiMap_zero_le f η t])⟩

private lemma norm_eigenFixedPt_sq_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ‖eigenFixedPt hf η ht‖ ≤ 32 * Real.exp (expandingDistortionConst f) ^ 2 * ‖η‖ * |t| := by
  have hE := exp_dist_ge_one f
  exact (eigenFixedPt_spec hf η ht).2.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg η)) (abs_nonneg t))

/-- Leading eigenfunction $v_{f, \eta, t} \in C^1(\mathbb{S}^1; \mathbb{C})$ on
$|t| \le \delta(f, \eta)$, and $0$ otherwise. -/
noncomputable def twistedEigenfunction (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : CircleC1ComplexMap :=
  @dite _ (IsExpandingCircleMap 2 f ∧ |t| ≤ twistedPerturbRadius f η)
    (Classical.propDecidable _) (fun h ↦ 1 + eigenFixedPt h.1 η h.2) (fun _ ↦ 0)

/-- Leading eigenvalue $\kappa_{f, \eta}(t) \in \mathbb{C}$ on $|t| \le \delta(f, \eta)$, and $0$
otherwise. -/
noncomputable def twistedEigenvalue (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (t : ℝ) : ℂ :=
  @dite _ (IsExpandingCircleMap 2 f ∧ |t| ≤ twistedPerturbRadius f η)
    (Classical.propDecidable _) (fun h ↦ kappaMap f η t (eigenFixedPt h.1 η h.2)) (fun _ ↦ 0)

private lemma twistedEigenfunction_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    twistedEigenfunction f η t = 1 + eigenFixedPt hf η ht := dite_eq_left ⟨hf, ht⟩

private lemma twistedEigenvalue_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    twistedEigenvalue f η t = kappaMap f η t (eigenFixedPt hf η ht) := dite_eq_left ⟨hf, ht⟩

/-- Integral representation $\kappa(t) = \int_{\mathbb{S}} e^{i t \eta} v_t\, d\mu_f$. -/
theorem twistedEigenvalue_eq_integral {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : twistedEigenvalue f η t = ∫ p : UnitAddCircle,
      (CircleC1ComplexMap.cexp ((Complex.I * t) • CircleC1ComplexMap.ofReal η) *
        twistedEigenfunction f η t).toCircle p ∂(expandingCircleMME f) := by
  rw [twistedEigenvalue_eq hf η ht, twistedEigenfunction_eq hf η ht]; rfl

/-- Mean zero normalization $\int_{\mathbb{S}} (v_t - 1)\, d\mu_f = 0$. -/
theorem integral_twistedEigenfunction_sub_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ∫ p : UnitAddCircle, (twistedEigenfunction f η t - 1).toCircle p ∂(expandingCircleMME f) =
      0 := by
  rw [twistedEigenfunction_eq hf η ht, add_sub_cancel_left]; exact (eigenFixedPt_spec hf η ht).1.2

/-- Normalization $\int_{\mathbb{S}} v_t\, d\mu_f = 1$. -/
theorem integral_twistedEigenfunction {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ∫ p : UnitAddCircle, (twistedEigenfunction f η t).toCircle p ∂(expandingCircleMME f) = 1 := by
  rw [twistedEigenfunction_eq hf η ht]; change mmeFunctionalCLM f (1 + eigenFixedPt hf η ht) = 1
  rw [map_add, mmeFunctionalCLM_one, (eigenFixedPt_spec hf η ht).1.2, add_zero]

/-- Eigenvalue equation $\hat{\mathcal{L}}_{t, \eta}(v_t) = \kappa(t) \cdot v_t$. -/
theorem twistedTransferOp_twistedEigenfunction {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    twistedTransferOp f η t (twistedEigenfunction f η t) =
      twistedEigenvalue f η t • twistedEigenfunction f η t := by
  rw [twistedEigenfunction_eq hf η ht, twistedEigenvalue_eq hf η ht]
  let w := eigenFixedPt hf η ht; let v := (1 : CircleC1ComplexMap) + w; let κ := kappaMap f η t w
  have hpi_w : expandingSpectralProjComplex f w = 0 :=
    expandingSpectralProjComplex_eq_zero hf (eigenFixedPt_spec hf η ht).1.2
  have hpi_Lv : expandingSpectralProjComplex f (twistedTransferOp f η t v) = κ • 1 := by
    rw [expandingSpectralProjComplex_apply hf, twistedTransferOp_apply_map hf]
    change CircleC1ComplexMap.const (mmeFunctionalCLM f _) = _
    rw [mmeFunctionalCLM_expandingTransferOpComplex hf]
    exact CircleC1ComplexMap.ext_apply fun _ ↦ by simp [κ, kappaMap, phaseCExp, v]
  have hpi_L0v : expandingSpectralProjComplex f (twistedTransferOp f η 0 v) = 1 := by
    rw [twistedTransferOp_zero_eq_proj_add_rem f η v, map_add, expandingSpectralProjComplex_idem,
      expandingSpectralProjComplex_comp_normalizedTransferRem, add_zero, map_add,
      CircleC1ComplexMap.one_eq_const, expandingSpectralProjComplex_const hf, hpi_w, add_zero,
      ← CircleC1ComplexMap.one_eq_const]
  dsimp only [v] at hpi_Lv hpi_L0v
  have hres := congrArg (ContinuousLinearMap.id ℂ CircleC1ComplexMap - normalizedTransferRem f)
    (eigenFixedPt_spec hf η ht).2.1
  rw [eigenPhiMap, id_sub_normalizedTransferRem_comp_resolvent hf,
    show expandingSpectralProjComplex f ((1 - κ) • w + idSubProj f ((twistedTransferOp f η t -
      twistedTransferOp f η 0) (1 + w))) = 0 by simp [idSubProj, hpi_w,
        expandingSpectralProjComplex_idem], sub_zero, idSubProj, sub_apply, sub_apply,
    ContinuousLinearMap.coe_id', id_eq, sub_apply, map_sub, hpi_Lv, hpi_L0v] at hres
  have hL0v : twistedTransferOp f η 0 v = 1 + normalizedTransferRem f w := by
    rw [map_add, twistedTransferOp_zero_eq_proj_add_rem f η 1, CircleC1ComplexMap.one_eq_const,
      expandingSpectralProjComplex_const hf, ← CircleC1ComplexMap.one_eq_const,
      normalizedTransferRem_one, add_zero, twistedTransferOp_zero_eq_proj_add_rem f η w, hpi_w,
      zero_add]
  have hdiff : twistedTransferOp f η t v - twistedTransferOp f η 0 v =
      w - normalizedTransferRem f w - (1 - κ) • w + (κ • 1 - 1) := by
    dsimp only [v, w, κ] at hres ⊢
    rw [ContinuousLinearMap.coe_id', id_eq] at hres
    linear_combination hres
  rw [show twistedTransferOp f η t v = twistedTransferOp f η 0 v +
      (twistedTransferOp f η t v - twistedTransferOp f η 0 v) by abel, hdiff, hL0v]
  simp only [sub_smul, one_smul, smul_add]; abel

/-- At $t = 0$, `twistedEigenfunction f η 0 = 1`. -/
theorem twistedEigenfunction_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) :
    twistedEigenfunction f η 0 = 1 := by
  have ht : |(0 : ℝ)| ≤ twistedPerturbRadius f η := by
    rw [abs_zero]; exact twistedPerturbRadius_nonneg f η
  rw [twistedEigenfunction_eq hf η ht, show eigenFixedPt hf η ht = 0 from
    norm_le_zero_iff.mp (by simpa using (eigenFixedPt_spec hf η ht).2.2), add_zero]

/-- At $t = 0$, `twistedEigenvalue f η 0 = 1`. -/
theorem twistedEigenvalue_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) :
    twistedEigenvalue f η 0 = 1 := by
  have ht : |(0 : ℝ)| ≤ twistedPerturbRadius f η := by
    rw [abs_zero]; exact twistedPerturbRadius_nonneg f η
  have h0 := congrArg (mmeFunctionalCLM f) (twistedTransferOp_twistedEigenfunction hf ht)
  rw [twistedEigenfunction_zero hf, twistedTransferOp_zero, smul_apply,
    mmeFunctionalCLM_expandingTransferOpComplex hf, map_smul, mmeFunctionalCLM_one, smul_eq_mul,
    mul_one] at h0; exact h0.symm

/-- First-order eigenfunction bound $\|v_t - 1\|_1 \le 16 e^{D}(1 + e^{D})\|\eta\||t|$. -/
theorem norm_twistedEigenfunction_sub_one_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) :
    ‖twistedEigenfunction f η t - 1‖ ≤ 16 * Real.exp (expandingDistortionConst f) *
      (1 + Real.exp (expandingDistortionConst f)) * ‖η‖ * |t| := by
  rw [twistedEigenfunction_eq hf η ht, add_sub_cancel_left]; exact (eigenFixedPt_spec hf η ht).2.2

/-- Eigenvalue perturbation bound $\|\kappa(t) - 1\| \le 2 \|\eta\| |t|$. -/
theorem norm_twistedEigenvalue_sub_one_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : ‖twistedEigenvalue f η t - 1‖ ≤ 2 * ‖η‖ * |t| := by
  rw [twistedEigenvalue_eq hf η ht, norm_sub_rev]
  exact norm_one_sub_kappaMap_le f η t (eigenFixedPt_spec hf η ht).1

/-- Upper bound $\|\kappa(t)\| \le 1 + 2 \|\eta\| |t|$. -/
theorem norm_twistedEigenvalue_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField} {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : ‖twistedEigenvalue f η t‖ ≤ 1 + 2 * ‖η‖ * |t| := by
  have h := norm_add_le (twistedEigenvalue f η t - 1) 1
  rw [sub_add_cancel, norm_one] at h; linarith [norm_twistedEigenvalue_sub_one_le hf ht]

end PerturbedEigenpair

section GreenKubo

private lemma mmeFunctionalCLM_ofReal_pow (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) (k : ℕ) : mmeFunctionalCLM f (CircleC1ComplexMap.ofReal η ^ k) =
      ((∫ p : UnitAddCircle, η.toCircle p ^ k ∂(expandingCircleMME f) : ℝ) : ℂ) := by
  change ∫ p, (CircleC1ComplexMap.ofReal η ^ k).toCircle p ∂(expandingCircleMME f) = _
  rw [show (CircleC1ComplexMap.ofReal η ^ k).toCircle = fun p ↦ ((η.toCircle p ^ k : ℝ) : ℂ)
    from circle_funext_coe fun _ ↦ by simp [CircleC1ComplexMap.toCircle_coe]]
  exact integral_ofReal

private lemma integral_mul_iterate_eq_mmeFunctionalCLM {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField}
    (hη : ∫ p : UnitAddCircle, η.toCircle p ∂(expandingCircleMME f) = 0) (j : ℕ) :
    ((∫ p : UnitAddCircle, η.toCircle p * η.toCircle (f^[j + 1] p)
        ∂(expandingCircleMME f) : ℝ) : ℂ) = mmeFunctionalCLM f
      ((normalizedTransferRem f)^[j + 1] (CircleC1ComplexMap.ofReal η) *
        CircleC1ComplexMap.ofReal η) := by
  set φ := CircleC1ComplexMap.ofReal η
  set ψ := φ * circleComplexComp φ (hf.contMDiff_one.iterate (j + 1))
  have hψ : ψ.toCircle =
      fun p : UnitAddCircle ↦ ((η.toCircle p * η.toCircle (f^[j + 1] p) : ℝ) : ℂ) :=
    circle_funext_coe fun x ↦ by
      have hof : ∀ q : UnitAddCircle, φ.toCircle q = (η.toCircle q : ℂ) := fun q ↦
        QuotientAddGroup.induction_on q fun _ ↦ by simp [φ]
      rw [CircleC1ComplexMap.toCircle_coe, show ψ = φ * circleComplexComp φ _ from rfl,
        CircleC1ComplexMap.mul_apply, circleComplexComp_apply, hof,
        CircleC1ComplexMap.ofReal_apply η x, CircleC1VectorField.toCircle_coe]; push_cast; rfl
  have hmme : ∀ k, mmeFunctionalCLM f ((normalizedTransferOp f)^[k] ψ) = mmeFunctionalCLM f ψ :=
    fun k ↦ by induction k with | zero => rfl | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (mmeFunctionalCLM_expandingTransferOpComplex hf _).trans ih
  have hpi := expandingSpectralProjComplex_eq_zero hf
    (by simpa [pow_one, hη] using mmeFunctionalCLM_ofReal_pow f η 1)
  rw [show ((∫ p, η.toCircle p * η.toCircle (f^[j + 1] p) ∂(expandingCircleMME f) : ℝ) : ℂ) =
      mmeFunctionalCLM f ψ from by
    change _ = ∫ p, ψ.toCircle p ∂_; rw [hψ]; exact integral_ofReal.symm, ← hmme (j + 1),
    normalizedTransferOp_iterate_eq, expandingTransferOpComplex_iterate_mul_comp hf (j + 1) φ φ,
    ← smul_mul_assoc, ← normalizedTransferOp_iterate_eq, normalizedTransferRem_iterate_eq,
    expandingSpectralRemComplex_iterate_eq f (Nat.succ_pos j), hpi, smul_zero, sub_zero,
    normalizedTransferOp_iterate_eq]

/-- Exponential summability of autocorrelations for zero-mean $C^1$ observables. -/
theorem summable_correlation_of_integral_eq_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField}
    (hη : ∫ p : UnitAddCircle, η.toCircle p ∂(expandingCircleMME f) = 0) :
    Summable (fun j : ℕ ↦
      ∫ p : UnitAddCircle, η.toCircle p * η.toCircle (f^[j + 1] p) ∂(expandingCircleMME f)) := by
  refine ((summable_normalizedTransferRem_norm_succ hf (CircleC1ComplexMap.ofReal η)).mul_right
    ‖η‖).of_norm_bounded fun j ↦ ?_
  rw [← Complex.norm_real, integral_mul_iterate_eq_mmeFunctionalCLM hf hη j]
  exact (mmeFunctionalCLM_apply_le f _).trans
    ((norm_mul_le _ _).trans_eq (by rw [CircleC1ComplexMap.norm_ofReal]))

private noncomputable def wEta (f : UnitAddCircle → UnitAddCircle)
    (η : CircleC1VectorField) : CircleC1ComplexMap :=
  normalizedTransferRemResolvent f (normalizedTransferRem f (CircleC1ComplexMap.ofReal η))

private lemma wEta_eq_tsum {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    (η : CircleC1VectorField) :
    wEta f η = ∑' j : ℕ, (normalizedTransferRem f)^[j + 1] (CircleC1ComplexMap.ofReal η) := by
  rw [wEta, normalizedTransferRemResolvent_apply hf,
    expandingSpectralProjComplex_comp_normalizedTransferRem, sub_zero]
  simp_rw [← normalizedTransferRem_iterate_eq]; rfl

private lemma norm_eigenFixedPt_sub_smul_wEta_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (η : CircleC1VectorField) {t : ℝ}
    (ht : |t| ≤ twistedPerturbRadius f η) : ‖eigenFixedPt hf η ht - (Complex.I * t) • wEta f η‖ ≤
      1024 * Real.exp (expandingDistortionConst f) ^ 4 * ‖η‖ ^ 2 * t ^ 2 := by
  let E := Real.exp (expandingDistortionConst f); let w := eigenFixedPt hf η ht
  let Δ := twistedTransferOp f η t - twistedTransferOp f η 0; let κ := kappaMap f η t w
  have hwEta : (Complex.I * t) • wEta f η = normalizedTransferRemResolvent f
      (idSubProj f (((Complex.I * t) • twistedTransferOpDeriv f η) 1)) := by
    rw [smul_apply, map_smul, twistedTransferOpDeriv_apply, mul_one,
      twistedTransferOp_zero_eq_proj_add_rem f η, idSubProj, sub_apply,
      ContinuousLinearMap.coe_id', id_eq, map_add, expandingSpectralProjComplex_idem,
      expandingSpectralProjComplex_comp_normalizedTransferRem, add_zero, add_sub_cancel_left,
      wEta, map_smul]
  have hdiff : w - (Complex.I * t) • wEta f η = normalizedTransferRemResolvent f ((1 - κ) • w +
      idSubProj f ((Δ - (Complex.I * t) • twistedTransferOpDeriv f η) 1) +
        idSubProj f (Δ w)) := by
    conv_lhs => rw [show w = eigenPhiMap f η t w from (eigenFixedPt_spec hf η ht).2.1.symm]
    rw [eigenPhiMap, hwEta, ← map_sub]; congr 1
    simp only [idSubProj, Δ, map_add, map_sub, sub_apply, smul_apply, ContinuousLinearMap.coe_id',
      id_eq]; abel
  have hE : 1 ≤ E := exp_dist_ge_one f; have hwle := norm_eigenFixedPt_sq_le hf η ht
  have h1 : ‖(1 - κ) • w‖ ≤ 64 * E ^ 2 * ‖η‖ ^ 2 * t ^ 2 := by
    rw [norm_smul]
    exact (mul_le_mul (norm_one_sub_kappaMap_le f η t (eigenFixedPt_spec hf η ht).1) hwle
      (norm_nonneg _) (by positivity)).trans_eq (by rw [← sq_abs t]; ring)
  have h2 : ‖idSubProj f ((Δ - (Complex.I * t) • twistedTransferOpDeriv f η) 1)‖ ≤
      (1 + E) * ‖η‖ ^ 2 * t ^ 2 := by
    have hD1 : ‖(Δ - (Complex.I * t) • twistedTransferOpDeriv f η) 1‖ ≤
        (1 + E) * (t ^ 2 * ‖η‖ ^ 2 / 2) :=
      ((Δ - (Complex.I * t) • twistedTransferOpDeriv f η).le_opNorm 1).trans (by
        rw [CircleC1ComplexMap.norm_one, mul_one, sub_sub]
        exact norm_twistedTransferOp_taylor_one_le f η t)
    nlinarith [norm_idSubProj_apply_le f ((Δ - (Complex.I * t) • twistedTransferOpDeriv f η) 1)]
  have h3 : ‖idSubProj f (Δ w)‖ ≤ 128 * E ^ 3 * ‖η‖ ^ 2 * t ^ 2 := by
    have hΔ := (Δ.le_opNorm w).trans (mul_le_mul (norm_twistedTransferOp_sub_zero_le f η t)
      hwle (norm_nonneg w) (by positivity))
    have h64_coef : 64 * (1 + E) * E ^ 2 ≤ 128 * E ^ 3 := by nlinarith [hE, sq_nonneg E]
    have h64 : 2 * ((1 + E) * ‖η‖ * |t| * (32 * E ^ 2 * ‖η‖ * |t|)) ≤
        128 * E ^ 3 * ‖η‖ ^ 2 * t ^ 2 := by
      rw [show 2 * ((1 + E) * ‖η‖ * |t| * (32 * E ^ 2 * ‖η‖ * |t|)) =
        (64 * (1 + E) * E ^ 2) * (‖η‖ ^ 2 * t ^ 2) by ring_nf; rw [sq_abs]]
      exact (mul_le_mul_of_nonneg_right h64_coef
        (mul_nonneg (sq_nonneg ‖η‖) (sq_nonneg t))).trans_eq (by ring)
    exact (norm_idSubProj_apply_le f (Δ w)).trans (by linarith)
  have hsum := mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg E] : 64 * E ^ 2 + (1 + E) + 128 * E ^ 3 ≤ 256 * E ^ 3)
    (mul_nonneg (sq_nonneg ‖η‖) (sq_nonneg t))
  have htri : ‖(1 - κ) • w + idSubProj f ((Δ - (Complex.I * t) • twistedTransferOpDeriv f η) 1) +
      idSubProj f (Δ w)‖ ≤ 256 * E ^ 3 * ‖η‖ ^ 2 * t ^ 2 := norm_add₃_le.trans (by linarith)
  rw [hdiff]; exact (norm_normalizedTransferRemResolvent_apply_le f _).trans
    ((mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring))

/-- Green--Kubo quadratic asymptotic expansion of `twistedEigenvalue f η t` for a centered $C^1$
observable $\eta$ with $\int_{\mathbb{S}} \eta\, d\mu_f = 0$. -/
theorem norm_twistedEigenvalue_sub_quadratic_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {η : CircleC1VectorField}
    (hη : ∫ p : UnitAddCircle, η.toCircle p ∂(expandingCircleMME f) = 0) :
    ∃ C > 0, ∀ t : ℝ, |t| ≤ twistedPerturbRadius f η →
      ‖twistedEigenvalue f η t - (1 - (((∫ p : UnitAddCircle, (η.toCircle p) ^ 2
        ∂(expandingCircleMME f) + 2 * ∑' j : ℕ, ∫ p : UnitAddCircle,
          η.toCircle p * η.toCircle (f^[j + 1] p) ∂(expandingCircleMME f) : ℝ) : ℂ) *
        (t : ℂ) ^ 2 / 2))‖ ≤ C * |t| ^ 3 := by
  let E := Real.exp (expandingDistortionConst f)
  refine ⟨1 + (1 / 6 + E + 1024 * E ^ 4) * ‖η‖ ^ 3, by positivity, fun t ht ↦ ?_⟩
  let w := eigenFixedPt hf η ht; let φη := CircleC1ComplexMap.ofReal η
  let u1 := (1 : CircleC1ComplexMap) + (Complex.I * t) • φη
  let u2 := u1 - ((t ^ 2 / 2 : ℂ)) • φη ^ 2; let rem := w - (Complex.I * t) • wEta f η
  have hL : twistedEigenvalue f η t =
      mmeFunctionalCLM f (phaseCExp η t + (phaseCExp η t - 1) * w) := by
    rw [twistedEigenvalue_eq hf η ht, kappaMap,
      show phaseCExp η t * (1 + w) = phaseCExp η t + (phaseCExp η t - 1) * w + w by ring,
      map_add, (eigenFixedPt_spec hf η ht).1.2, add_zero]
  have hquad : 1 - (((∫ p : UnitAddCircle, (η.toCircle p) ^ 2 ∂(expandingCircleMME f) +
        2 * ∑' j : ℕ, ∫ p : UnitAddCircle, η.toCircle p * η.toCircle (f^[j + 1] p)
          ∂(expandingCircleMME f) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) =
      mmeFunctionalCLM f (u2 + (u1 - 1) * ((Complex.I * t) • wEta f η)) := by
    let T : CircleC1ComplexMap →L[ℂ] ℂ := (mmeFunctionalCLM f).comp
      (ContinuousLinearMap.mul ℂ CircleC1ComplexMap (CircleC1ComplexMap.ofReal η))
    have hmw : mmeFunctionalCLM f (φη * wEta f η) = ((∑' j : ℕ, ∫ p, η.toCircle p *
        η.toCircle (f^[j + 1] p) ∂(expandingCircleMME f) : ℝ) : ℂ) := by
      rw [wEta_eq_tsum hf]; change T (∑' j, (normalizedTransferRem f)^[j + 1] _) = _
      rw [T.map_tsum ((summable_normalizedTransferRem_norm_succ hf _).of_norm)]
      simp_rw [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        mul_comm (CircleC1ComplexMap.ofReal η), ← integral_mul_iterate_eq_mmeFunctionalCLM hf hη]
      exact (Complex.ofRealCLM.map_tsum (summable_correlation_of_integral_eq_zero hf hη)).symm
    have hmul : (u1 - 1) * ((Complex.I * t) • wEta f η) = (-(t : ℂ) ^ 2) • (φη * wEta f η) := by
      rw [show u1 - 1 = (Complex.I * t) • φη by dsimp only [u1]; abel, smul_mul_smul_comm,
        mul_comm, show (Complex.I * (t : ℂ)) * (Complex.I * (t : ℂ)) = -(t : ℂ) ^ 2 by
          ring_nf; rw [Complex.I_sq]; ring]
    have h1 := mmeFunctionalCLM_ofReal_pow f η 1
    simp only [pow_one, hη, Complex.ofReal_zero] at h1
    rw [map_add, show u2 = 1 + (Complex.I * t) • φη - ((t ^ 2 / 2 : ℂ)) • φη ^ 2 by rfl,
      map_sub, map_add, mmeFunctionalCLM_one, map_smul, h1, smul_zero, add_zero, map_smul,
      mmeFunctionalCLM_ofReal_pow f η 2, hmul, map_smul, hmw, smul_eq_mul, smul_eq_mul]; push_cast
    ring
  have hid : (phaseCExp η t + (phaseCExp η t - 1) * w) -
      (u2 + (u1 - 1) * ((Complex.I * t) • wEta f η)) = (phaseCExp η t - u2) +
      (phaseCExp η t - u1) * ((Complex.I * t) • wEta f η) + (phaseCExp η t - 1) * rem := by
    rw [show w = (Complex.I * t) • wEta f η + rem by dsimp only [rem]; abel]; ring
  rw [hL, hquad, ← map_sub, hid]
  have hwEta : ‖wEta f η‖ ≤ 2 * E * ‖η‖ := by
    rw [wEta_eq_tsum hf]; exact (norm_tsum_le_tsum_norm (summable_normalizedTransferRem_norm_succ
      hf _)).trans ((tsum_norm_normalizedTransferRem_succ_le hf _).trans_eq
      (by rw [CircleC1ComplexMap.norm_ofReal]))
  have hn1 : ‖phaseCExp η t - u2‖ ≤ |t| ^ 3 * ‖η‖ ^ 3 / 6 := by
    simpa [phaseCExp, u2, u1] using CircleC1ComplexMap.cexp_taylor_two_bound t η
  have hn2 : ‖(phaseCExp η t - u1) * ((Complex.I * t) • wEta f η)‖ ≤ E * |t| ^ 3 * ‖η‖ ^ 3 := by
    have h2a : ‖phaseCExp η t - u1‖ ≤ t ^ 2 * ‖η‖ ^ 2 / 2 := by
      simpa [phaseCExp, u1] using CircleC1ComplexMap.cexp_taylor_one_bound t η
    have h2b : ‖(Complex.I * (t : ℂ)) • wEta f η‖ ≤ |t| * (2 * E * ‖η‖) := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hwEta (abs_nonneg t)
    exact (norm_mul_le _ _).trans ((mul_le_mul h2a h2b (norm_nonneg _)
      (by positivity)).trans_eq (by rw [← sq_abs t]; ring))
  have hn3 : ‖(phaseCExp η t - 1) * rem‖ ≤ 1024 * E ^ 4 * |t| ^ 3 * ‖η‖ ^ 3 :=
    (norm_mul_le _ _).trans ((mul_le_mul (CircleC1ComplexMap.cexp_taylor_zero_bound t η)
      (norm_eigenFixedPt_sub_smul_wEta_le hf η ht) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [← sq_abs t]; ring))
  let err := (phaseCExp η t - u2) + (phaseCExp η t - u1) * ((Complex.I * t) • wEta f η) +
    (phaseCExp η t - 1) * rem
  have htri : ‖err‖ ≤ (1 / 6 + E + 1024 * E ^ 4) * ‖η‖ ^ 3 * |t| ^ 3 := by
    linarith [norm_add₃_le (a := phaseCExp η t - u2)
      (b := (phaseCExp η t - u1) * ((Complex.I * t) • wEta f η)) (c := (phaseCExp η t - 1) * rem)]
  exact (mmeFunctionalCLM_apply_le f err).trans (htri.trans (mul_le_mul_of_nonneg_right
    (by linarith [pow_nonneg (norm_nonneg η) 3]) (pow_nonneg (abs_nonneg t) 3)))

end GreenKubo

section Witnesses

private lemma integral_circleMulMap_two_eq {g : UnitAddCircle → ℝ} (F h : ℝ → ℝ)
    (hc : ∀ a : ℝ, g (a : UnitAddCircle) = h a) (hi : IntervalIntegrable h MeasureTheory.volume 0 1)
    (hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (h x) x) :
    ∫ p : UnitAddCircle, g p ∂(expandingCircleMME (circleMulMap 2)) = F 1 - F 0 := by
  rw [expandingCircleMME_circleMulMap (by decide : 2 ≤ 2), ← UnitAddCircle.intervalIntegral_preimage
    0, zero_add, intervalIntegral.integral_congr fun a _ ↦ hc a,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]

/-- Zero-mean witness for $\sin(2\pi x)$ under `expandingCircleMME (circleMulMap 2)`. -/
theorem integral_sinTwoPi_circleMulMap_two :
    ∫ p : UnitAddCircle, CircleC1VectorField.sinTwoPi.toCircle p
      ∂(expandingCircleMME (circleMulMap 2)) = 0 := by
  rw [integral_circleMulMap_two_eq (fun u ↦ -Real.cos (2 * Real.pi * u) / (2 * Real.pi))
    (fun a ↦ Real.sin (2 * Real.pi * a)) (fun a ↦ by
      simp [CircleC1VectorField.toCircle_coe, CircleC1VectorField.sinTwoPi_apply])
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    fun x _ ↦ (((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x (by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi))).neg.div_const
      (2 * Real.pi)).congr_deriv (by field_simp [Real.pi_ne_zero])]
  simp [Real.cos_two_pi]

/-- Variance witness $\int_{\mathbb{S}} \sin^2(2\pi x)\, d\mu = 1 / 2$ for `circleMulMap 2`. -/
theorem integral_sinTwoPi_sq_circleMulMap_two :
    ∫ p : UnitAddCircle, (CircleC1VectorField.sinTwoPi.toCircle p) ^ 2
      ∂(expandingCircleMME (circleMulMap 2)) = 1 / 2 := by
  rw [integral_circleMulMap_two_eq (fun u ↦ u / 2 - Real.sin (4 * Real.pi * u) / (8 * Real.pi))
    (fun a ↦ 1 / 2 - Real.cos (4 * Real.pi * a) / 2) (fun a ↦ by
      rw [CircleC1VectorField.toCircle_coe, CircleC1VectorField.sinTwoPi_apply,
        Real.sin_sq_eq_half_sub, show 2 * (2 * Real.pi * a) = 4 * Real.pi * a by ring])
    ((continuous_const.sub ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).div_const 2)).intervalIntegrable 0 1)
    fun x _ ↦ (((hasDerivAt_id x).div_const 2).sub (((Real.hasDerivAt_sin (4 * Real.pi * x)).comp
      x (by simpa using (hasDerivAt_id x).const_mul (4 * Real.pi))).div_const
      (8 * Real.pi))).congr_deriv (by field_simp [Real.pi_ne_zero]; ring)]
  simp [show Real.sin (4 * Real.pi) = 0 by
    rw [show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num]; exact Real.sin_nat_mul_pi 4]

/-- Vanishing autocorrelations of `CircleC1VectorField.sinTwoPi` under `circleMulMap 2`. -/
theorem integral_sinTwoPi_mul_iterate_circleMulMap_two (j : ℕ) :
    ∫ p : UnitAddCircle, CircleC1VectorField.sinTwoPi.toCircle p *
        CircleC1VectorField.sinTwoPi.toCircle ((circleMulMap 2)^[j + 1] p)
      ∂(expandingCircleMME (circleMulMap 2)) = 0 := by
  have hf := isExpandingCircleMap_two_circleMulMap le_rfl
  have hq : normalizedTransferRem (circleMulMap 2)
      (CircleC1ComplexMap.ofReal CircleC1VectorField.sinTwoPi) = 0 := by
    rw [normalizedTransferRem_apply, expandingSpectralRemComplex_apply,
      ← CircleC1ComplexMap.sinTwoPiC_def, expandingTransferOpComplex_circleMulMap_sinTwoPiC,
      CircleC1ComplexMap.sinTwoPiC_def, expandingSpectralProjComplex_eq_zero hf (by
        simpa [pow_one, integral_sinTwoPi_circleMulMap_two] using
          mmeFunctionalCLM_ofReal_pow (circleMulMap 2) CircleC1VectorField.sinTwoPi 1),
      smul_zero, sub_self, smul_zero]
  have h := integral_mul_iterate_eq_mmeFunctionalCLM hf integral_sinTwoPi_circleMulMap_two j
  rwa [Function.iterate_succ_apply, hq, Function.iterate_fixed (map_zero _) j, zero_mul,
    map_zero, Complex.ofReal_eq_zero] at h

/-- Strictly positive perturbation radius for `circleMulMap 2` and `sinTwoPi`. -/
theorem twistedPerturbRadius_circleMulMap_sinTwoPi_pos :
    0 < twistedPerturbRadius (circleMulMap 2) CircleC1VectorField.sinTwoPi :=
  twistedPerturbRadius_pos (isExpandingCircleMap_two_circleMulMap le_rfl) _

/-- Explicit Green--Kubo quadratic asymptotic $\kappa(t) = 1 - t^2 / 4 + O(|t|^3)$ for
`circleMulMap 2` and `sinTwoPi`. -/
theorem norm_twistedEigenvalue_circleMulMap_sinTwoPi_quadratic_le :
    ∃ C > 0, ∀ t : ℝ, |t| ≤ twistedPerturbRadius (circleMulMap 2) CircleC1VectorField.sinTwoPi →
      ‖twistedEigenvalue (circleMulMap 2) CircleC1VectorField.sinTwoPi t -
        (1 - (t : ℂ) ^ 2 / 4)‖ ≤ C * |t| ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := norm_twistedEigenvalue_sub_quadratic_le
    (isExpandingCircleMap_two_circleMulMap le_rfl) integral_sinTwoPi_circleMulMap_two
  exact ⟨C, hC, fun t ht ↦ by
    have h1 := hbd t ht
    simp_rw [integral_sinTwoPi_mul_iterate_circleMulMap_two, tsum_zero,
      integral_sinTwoPi_sq_circleMulMap_two] at h1
    rwa [show (1 - (((1 / 2 + 2 * 0 : ℝ) : ℂ)) * (t : ℂ) ^ 2 / 2) = 1 - (t : ℂ) ^ 2 / 4 by
      push_cast; ring] at h1⟩

/-- Centered $C^1$ observable on `sinCosExpandingMap` obtained by subtracting its $\mu$-mean
from `CircleC1VectorField.sinTwoPi`. -/
noncomputable def sinCosCenteredSinTwoPi : CircleC1VectorField :=
  CircleC1VectorField.sinTwoPi - CircleC1VectorField.const
    (∫ p : UnitAddCircle, CircleC1VectorField.sinTwoPi.toCircle p
      ∂(expandingCircleMME sinCosExpandingMap))

/-- Non-vanishing of `Dynamics.sinCosCenteredSinTwoPi`. -/
theorem sinCosCenteredSinTwoPi_ne_zero : sinCosCenteredSinTwoPi ≠ 0 := fun hz ↦
  CircleC1VectorField.sinTwoPi_ne_const _ (sub_eq_zero.mp hz)

/-- Zero-mean normalization $\int_{\mathbb{S}} \mathrm{sinCosCenteredSinTwoPi}\,
d\mu_{f_{\mathrm{sc}}} = 0$. -/
theorem integral_sinCosCenteredSinTwoPi :
    ∫ p : UnitAddCircle, sinCosCenteredSinTwoPi.toCircle p
      ∂(expandingCircleMME sinCosExpandingMap) = 0 := by
  rw [show sinCosCenteredSinTwoPi.toCircle = fun p ↦ CircleC1VectorField.sinTwoPi.toCircle p -
    (∫ q : UnitAddCircle, CircleC1VectorField.sinTwoPi.toCircle q
      ∂(expandingCircleMME sinCosExpandingMap)) from circle_funext_coe fun x ↦ by
      simp [sinCosCenteredSinTwoPi, CircleC1VectorField.toCircle_coe,
        CircleC1VectorField.sub_apply, CircleC1VectorField.const_apply],
    integral_sub (integrable_circle _ CircleC1VectorField.sinTwoPi.continuous_toCircle)
      (integrable_circle _ continuous_const), integral_circle_const, sub_self]

/-- Perturbation radius positivity for `sinCosExpandingMap` and `sinCosCenteredSinTwoPi`. -/
theorem twistedPerturbRadius_sinCosCenteredSinTwoPi_pos :
    0 < twistedPerturbRadius sinCosExpandingMap sinCosCenteredSinTwoPi :=
  twistedPerturbRadius_pos isExpandingCircleMap_two_sinCosExpandingMap _

/-- Green--Kubo quadratic expansion of `twistedEigenvalue` on the real-analytic map
`sinCosExpandingMap`. -/
theorem norm_twistedEigenvalue_sinCos_quadratic_le :
    ∃ C > 0, ∀ t : ℝ, |t| ≤ twistedPerturbRadius sinCosExpandingMap sinCosCenteredSinTwoPi →
      ‖twistedEigenvalue sinCosExpandingMap sinCosCenteredSinTwoPi t - (1 - (((∫ p :
        UnitAddCircle, (sinCosCenteredSinTwoPi.toCircle p) ^ 2
          ∂(expandingCircleMME sinCosExpandingMap) +
        2 * ∑' j : ℕ, ∫ p : UnitAddCircle, sinCosCenteredSinTwoPi.toCircle p *
          sinCosCenteredSinTwoPi.toCircle (sinCosExpandingMap^[j + 1] p)
            ∂(expandingCircleMME sinCosExpandingMap) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))‖ ≤
        C * |t| ^ 3 :=
  norm_twistedEigenvalue_sub_quadratic_le isExpandingCircleMap_two_sinCosExpandingMap
    integral_sinCosCenteredSinTwoPi

end Witnesses

end Dynamics

end
