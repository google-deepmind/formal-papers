module

public import PaperLib.Analysis.Analytic.GermRing
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.Analytic.ConvergenceRadius
public import TauCeti.Analysis.Analytic.Hadamard

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor Series Calculus, Higher-Order Hadamard Remainders, and Root-of-Unity Decompositions

Extending `PaperLib.Analysis.Analytic.GermRing` and
`TauCeti.Analysis.Analytic.{TaylorSeries,IntervalIntegral,Hadamard}`, this module proves:
1. **Formal Taylor series calculus**: linearity, finite sums/products, germ-injectivity,
   divided-difference shift, unit/reciprocal laws, and formal-vs-analytic derivative comparison for
   `TauCeti.taylorSeries f a` in `PowerSeries A`.
2. **Weighted parametric integrals and higher-order Hadamard remainders**: analyticity of bounded
   scalar-weighted segment integrals, order-`k` multivariate Taylor--Hadamard remainder
   factorizations over `ℝ` or `ℂ`, and the `k`-th power maximal-ideal jet criterion in
   `TauCeti.analyticGerms 𝕜 c`.
3. **Root-of-unity and reflection factorizations**: `List.TFAE` equivalence between cyclic
   equivariance, arithmetic-progression vanishing of Taylor coefficients, and lacunary monomial
   factorizations `f z = (z - a) ^ r • g ((z - a) ^ N)`, with parity `iff`s and `ℝ` examples.

## Main declarations

* `TauCeti.taylorSeries_one`, `TauCeti.taylorSeries_smul`
* `AnalyticAt.taylorSeries_eq_zero_iff`, `TauCeti.isUnit_taylorSeries_iff`,
  `AnalyticAt.isUnit_taylorSeries_iff_exists_analyticAt_mul_eq_one`,
  `AnalyticAt.taylorSeries_inv_mul`, `AnalyticAt.mul_taylorSeries_inv`
* `TauCeti.nsmul_coeff_succ_taylorSeries_eq_coeff_deriv_of_eventually`,
  `AnalyticAt.nsmul_coeff_succ_taylorSeries_eq_coeff_deriv`,
  `TauCeti.derivative_taylorSeries_of_eventually`, `AnalyticAt.derivative_taylorSeries`
* `HasFPowerSeriesOnBall.intervalIntegral_smul_comp`, `AnalyticAt.intervalIntegral_smul_comp`,
  `HasFPowerSeriesAt.exists_analyticAt_sub_partialSum_eq`,
  `AnalyticAt.ofAnalyticAt_mem_span_coord_pow_iff`,
  `AnalyticAt.ofAnalyticAt_mem_maximalIdeal_pow_iff`
* `AnalyticAt.tfae_rootOfUnity_equivariant`, `AnalyticAt.eventually_comp_two_mul_sub_eq_iff`,
  `AnalyticAt.eventually_comp_two_mul_sub_eq_neg_iff`

## References

* Christopher Alexander, Mahir Hadžić, Matthew Schrecker, *Supersonic Gravitational Collapse for
  Non-Isentropic Gaseous Stars*, arXiv:2311.18795 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 1. Operational Calculus of One-Variable Formal Taylor Series -/
namespace TauCeti
section Ring

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  {f : 𝕜 → A} {a : 𝕜}

/-- The formal Taylor series of the constant function `1` at `a` is `1`. -/
@[simp] theorem taylorSeries_one : taylorSeries (1 : 𝕜 → A) a = 1 := by
  rw [Pi.one_def, taylorSeries_const, map_one]

/-- Divided-difference Taylor expansion commutes with `𝕜`-scalar multiplication. -/
@[simp]
theorem taylorSeries_smul (c : 𝕜) (f : 𝕜 → A) (a : 𝕜) :
    taylorSeries (c • f) a = c • taylorSeries f a := by
  have hsmul (n : ℕ) : (swap dslope a)^[n] (c • f) = c • (swap dslope a)^[n] f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iterate_succ_apply']; rw [ih]; ext b
      change dslope (c • (swap dslope a)^[n] f) a b = c • dslope ((swap dslope a)^[n] f) a b
      rcases eq_or_ne b a with rfl | hb
      · simp only [dslope_same]; exact deriv_const_smul_field c _
      · rw [dslope_of_ne _ hb, dslope_of_ne _ hb, slope_def_module, slope_def_module,
          Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_comm c]
  ext n; rw [PowerSeries.coeff_smul, coeff_taylorSeries, coeff_taylorSeries, hsmul n, Pi.smul_apply]

/-- For `f : 𝕜 → A` analytic near `a`, `(n + 1)` times the `(n + 1)`-st Taylor coefficient of `f`
equals the `n`-th Taylor coefficient of `deriv f` without requiring completeness of `A`. -/
theorem nsmul_coeff_succ_taylorSeries_eq_coeff_deriv_of_eventually
    (hf : ∀ᶠ z in 𝓝 a, AnalyticAt 𝕜 f z) (n : ℕ) :
    (n + 1) • PowerSeries.coeff (n + 1) (taylorSeries f a) =
      PowerSeries.coeff n (taylorSeries (deriv f) a) := by
  obtain ⟨s, hs_mem, hs_open, ha_mem⟩ := eventually_nhds_iff.mp hf
  obtain ⟨p, r, hp⟩ := hs_mem a ha_mem
  obtain ⟨q, _, hq⟩ := AnalyticOnNhd.deriv_of_isOpen (fun z hz ↦ hs_mem z hz) hs_open a ha_mem
  let F' := UniformSpace.Completion A
  let ι : A →L[𝕜] F' := UniformSpace.Completion.toComplL
  have hball : HasFPowerSeriesOnBall (deriv (ι ∘ f))
      ((ContinuousLinearMap.apply 𝕜 F' (1 : 𝕜)).compFormalMultilinearSeries
        (ι.compFormalMultilinearSeries p).derivSeries) a r := by
    simpa [Function.comp_def] using (ContinuousLinearMap.apply 𝕜 F' (1 : 𝕜))
      |>.comp_hasFPowerSeriesOnBall (ι.comp_hasFPowerSeriesOnBall hp).fderiv
  have hcongr : deriv (ι ∘ f) =ᶠ[𝓝 a] ι ∘ deriv f := by
    filter_upwards [hs_open.mem_nhds ha_mem] with z hz
    exact (ι.hasFDerivAt.comp_hasDerivAt z (hs_mem z hz).differentiableAt.hasDerivAt).deriv
  have heq := congrArg (fun u ↦ FormalMultilinearSeries.coeff u n)
    (hball.hasFPowerSeriesAt.eq_formalMultilinearSeries
      ((ι.comp_hasFPowerSeriesOnBall hq).hasFPowerSeriesAt.congr hcongr.symm))
  rw [hp.hasFPowerSeriesAt.coeff_taylorSeries, hq.hasFPowerSeriesAt.coeff_taylorSeries]
  apply UniformSpace.Completion.coe_injective A
  change ι ((n + 1) • p.coeff (n + 1)) = ι (q.coeff n); rw [map_nsmul]
  have hlhs : FormalMultilinearSeries.coeff
      ((ContinuousLinearMap.apply 𝕜 F' (1 : 𝕜)).compFormalMultilinearSeries
        (ι.compFormalMultilinearSeries p).derivSeries) n = (n + 1) • ι (p.coeff (n + 1)) := by
    change ((ι.compFormalMultilinearSeries p).derivSeries.coeff n) 1 = _
    rw [(ι.compFormalMultilinearSeries p).derivSeries_coeff_one]; rfl
  exact hlhs.symm.trans heq

end Ring
section CommRing

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  {f : 𝕜 → A} {a : 𝕜}

/-- Over a commutative normed `𝕜`-algebra, `taylorSeries f a` is a unit iff `f a` is a unit. -/
@[simp]
theorem isUnit_taylorSeries_iff : IsUnit (taylorSeries f a) ↔ IsUnit (f a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorSeries]

/-- Over a commutative normed `𝕜`-algebra, for `f : 𝕜 → A` analytic near `a`, formal power-series
differentiation commutes with Taylor expansion. -/
theorem derivative_taylorSeries_of_eventually (hf : ∀ᶠ z in 𝓝 a, AnalyticAt 𝕜 f z) :
    PowerSeries.derivative (taylorSeries f a) = taylorSeries (deriv f) a := by
  ext n
  rw [PowerSeries.coeff_derivative, ← nsmul_coeff_succ_taylorSeries_eq_coeff_deriv_of_eventually hf,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]

end CommRing
end TauCeti

namespace AnalyticAt
section Ring

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  {f : 𝕜 → A} {a : 𝕜}

/-- For `f : 𝕜 → A` analytic at `a`, `taylorSeries f a = 0` iff `f` vanishes near `a`. -/
theorem taylorSeries_eq_zero_iff (hf : AnalyticAt 𝕜 f a) :
    TauCeti.taylorSeries f a = 0 ↔ f =ᶠ[𝓝 a] 0 := by
  simpa only [← Pi.zero_def, TauCeti.taylorSeries_zero] using
    TauCeti.taylorSeries_inj hf (analyticAt_const (v := (0 : A)))

/-- For `f : 𝕜 → A` analytic at `a` into a Banach `𝕜`-algebra `A`, `(n + 1)` times the `(n + 1)`-st
coefficient of `taylorSeries f a` equals the `n`-th coefficient of `taylorSeries (deriv f) a`. -/
theorem nsmul_coeff_succ_taylorSeries_eq_coeff_deriv [CompleteSpace A]
    (hf : AnalyticAt 𝕜 f a) (n : ℕ) :
    (n + 1) • PowerSeries.coeff (n + 1) (TauCeti.taylorSeries f a) =
      PowerSeries.coeff n (TauCeti.taylorSeries (deriv f) a) :=
  TauCeti.nsmul_coeff_succ_taylorSeries_eq_coeff_deriv_of_eventually hf.eventually_analyticAt n

end Ring
section CommRing

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  {f : 𝕜 → A} {a : 𝕜}

/-- In a commutative Banach `𝕜`-algebra `A`, `taylorSeries f a` is a unit in `PowerSeries A` iff
`f` admits a local multiplicative inverse `g` analytic at `a`. -/
theorem isUnit_taylorSeries_iff_exists_analyticAt_mul_eq_one [CompleteSpace A]
    (hf : AnalyticAt 𝕜 f a) :
    IsUnit (TauCeti.taylorSeries f a) ↔
      ∃ g : 𝕜 → A, AnalyticAt 𝕜 g a ∧ f * g =ᶠ[𝓝 a] 1 := by
  rw [TauCeti.isUnit_taylorSeries_iff]
  refine ⟨fun hfa ↦ ?_, fun ⟨g, _, hfg⟩ ↦ .of_mul_eq_one (g a) hfg.self_of_nhds⟩
  have hmem : {x : A | IsUnit x} ∈ 𝓝 (f a) := Units.isOpen.mem_nhds hfa
  obtain ⟨u, hu⟩ := hfa
  refine ⟨Ring.inverse ∘ f, (analyticAt_inverse (𝕜 := 𝕜) u).comp_of_eq hf hu.symm, ?_⟩
  filter_upwards [hf.continuousAt.eventually hmem] with z hz using Ring.mul_inverse_cancel (f z) hz

/-- In a commutative Banach `𝕜`-algebra `A`, formal differentiation commutes with Taylor series. -/
theorem derivative_taylorSeries [CompleteSpace A] (hf : AnalyticAt 𝕜 f a) :
    PowerSeries.derivative (TauCeti.taylorSeries f a) = TauCeti.taylorSeries (deriv f) a :=
  TauCeti.derivative_taylorSeries hf

end CommRing
section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {a : 𝕜}

/-- For `f : 𝕜 → 𝕜` analytic at `a` with `f a ≠ 0`, `taylorSeries f⁻¹ a` is a left inverse to
`taylorSeries f a`. -/
theorem taylorSeries_inv_mul (hf : AnalyticAt 𝕜 f a) (hfa : f a ≠ 0) :
    TauCeti.taylorSeries f⁻¹ a * TauCeti.taylorSeries f a = 1 := by
  rw [← TauCeti.taylorSeries_mul (hf.inv hfa) hf]
  have heq : f⁻¹ * f =ᶠ[𝓝 a] 1 := by
    filter_upwards [hf.continuousAt.eventually_ne hfa] with z hz using inv_mul_cancel₀ hz
  rw [TauCeti.taylorSeries_congr heq, TauCeti.taylorSeries_one]

/-- For `f : 𝕜 → 𝕜` analytic at `a` with `f a ≠ 0`, `taylorSeries f⁻¹ a` is a right inverse to
`taylorSeries f a`. -/
theorem mul_taylorSeries_inv (hf : AnalyticAt 𝕜 f a) (hfa : f a ≠ 0) :
    TauCeti.taylorSeries f a * TauCeti.taylorSeries f⁻¹ a = 1 := by
  rw [mul_comm, hf.taylorSeries_inv_mul hfa]

end Field
end AnalyticAt
/-! ### 2. Scalar-Weighted Parametric Integrals and Higher-Order Hadamard Remainders -/
section WeightedIntervalIntegral
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [SMulCommClass 𝕜 ℝ F] [CompleteSpace F]

/-- If `f` has formal multilinear power series `p` on `eball c r`, `w : ℝ → ℝ` is a.e.-strongly
measurable and bounded on `Ι a b`, and `L t : E →L[𝕜] E` is a.e.-strongly measurable with
`‖L t‖ ≤ 1` a.e. on `Ι a b`, then `z ↦ ∫ t in a..b, w t • f (c + L t (z - c))` has a convergent
power series on `eball c r`. -/
theorem HasFPowerSeriesOnBall.intervalIntegral_smul_comp {f : E → F}
    {p : FormalMultilinearSeries 𝕜 E F} {c : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p c r)
    {w : ℝ → ℝ} {L : ℝ → E →L[𝕜] E} {a b : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (Ι a b)))
    {M : ℝ} (hwM : ∀ᵐ t, t ∈ Ι a b → ‖w t‖ ≤ M)
    (hL : AEStronglyMeasurable L (volume.restrict (Ι a b)))
    (hL1 : ∀ᵐ t, t ∈ Ι a b → ‖L t‖ ≤ 1) :
    HasFPowerSeriesOnBall (fun z ↦ ∫ t in a..b, w t • f (c + L t (z - c)))
      (fun n ↦ ∫ t in a..b, w t • ((p n).compContinuousLinearMap fun _ ↦ L t)) c r := by
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hwM' : ∀ᵐ t, t ∈ Ι a b → ‖w t‖ ≤ max M 0 :=
    hwM.mono fun t ht hmem ↦ (ht hmem).trans (le_max_left M 0)
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun t ↦ w t • ((p n).compContinuousLinearMap fun _ ↦ L t)) (volume.restrict (Ι a b)) := by
    have := ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
      (fun _ : Fin n ↦ E) (fun _ ↦ E) F).cont.comp (continuous_pi fun _ ↦ continuous_id)).clm_apply
        (continuous_const (y := p n))
    exact hw.smul (by simpa using this.comp_aestronglyMeasurable hL)
  have hbound (n : ℕ) : ∀ᵐ t, t ∈ Ι a b →
      ‖w t • ((p n).compContinuousLinearMap fun _ ↦ L t)‖ ≤ max M 0 * ‖p n‖ :=
    (hwM'.and hL1).mono fun t ⟨hwt, hLt⟩ hmem ↦ by
      rw [norm_smul]
      exact mul_le_mul (hwt hmem) ((p.norm_compContinuousLinearMap_le (L t) n).trans <|
        mul_le_of_le_one_right (norm_nonneg _) <| pow_le_one₀ (norm_nonneg _) (hLt hmem))
        (norm_nonneg _) hM0
  have hint (n : ℕ) : IntervalIntegrable
      (fun t ↦ w t • ((p n).compContinuousLinearMap fun _ ↦ L t)) volume a b :=
    (intervalIntegrable_const (c := max M 0 * ‖p n‖)).mono_fun (hmeas n) <|
      (ae_restrict_iff' measurableSet_uIoc).2 <| (hbound n).mono fun t ht hmem ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _))]; exact ht hmem
  have hradius : p.radius ≤ FormalMultilinearSeries.radius
      fun n ↦ ∫ t in a..b, w t • ((p n).compContinuousLinearMap fun _ ↦ L t) := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hρ
    refine FormalMultilinearSeries.le_radius_of_bound _ (max M 0 * C * |b - a|) fun n ↦ ?_
    calc _ ≤ (max M 0 * ‖p n‖) * |b - a| * (ρ : ℝ) ^ n := by
          gcongr; exact norm_integral_le_of_norm_le_const_ae (hbound n)
      _ = max M 0 * (‖p n‖ * (ρ : ℝ) ^ n) * |b - a| := by ring
      _ ≤ max M 0 * C * |b - a| := by gcongr; exact hC n
  refine ⟨hf.r_le.trans hradius, hf.r_pos, fun {y} hy ↦ ?_⟩
  simp only [add_sub_cancel_left]
  have hy' : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    simpa [edist_zero_right, eNorm_eq_nnNorm] using lt_of_lt_of_le hy hf.r_le
  have happly (n : ℕ) : (∫ t in a..b, w t • ((p n).compContinuousLinearMap fun _ ↦ L t))
      (fun _ ↦ y) = ∫ t in a..b, w t • (p n fun _ ↦ L t y) := by
    let ev : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F →L[ℝ] F :=
      (ContinuousMultilinearMap.applyAddHom (fun _ ↦ y)).toRealLinearMap (continuous_eval_const _)
    simpa [ev, AddMonoidHom.coe_toRealLinearMap, ContinuousMultilinearMap.applyAddHom] using
      (ev.intervalIntegral_comp_comm (hint n)).symm
  simp only [happly]
  have hLy : ∀ᵐ t, t ∈ Ι a b → ‖L t y‖ ≤ ‖y‖ := hL1.mono fun t ht hmem ↦
    ((L t).le_of_opNorm_le (ht hmem) y).trans (by simp)
  refine hasSum_integral_of_dominated_convergence (F := fun n t ↦ w t • (p n fun _ ↦ L t y))
    (f := fun t ↦ w t • f (c + L t y)) (fun n _ ↦ max M 0 * (‖p n‖ * ‖y‖ ^ n)) (fun n ↦ ?_)
    (fun n ↦ (hwM'.and hLy).mono fun t ⟨hwt, hLyt⟩ hmem ↦ ?_)
    (Filter.Eventually.of_forall fun _ _ ↦ by simpa using (p.summable_norm_mul_pow hy').mul_left _)
    intervalIntegrable_const (hLy.mono fun t ht hmem ↦ ?_)
  · have hc_eval : Continuous fun g : E →L[𝕜] E ↦ p n fun _ ↦ g y :=
      (p n).cont.comp (continuous_pi fun _ ↦ continuous_id.clm_apply continuous_const)
    exact hw.smul (hc_eval.comp_aestronglyMeasurable hL)
  · rw [norm_smul]
    exact mul_le_mul (hwt hmem) ((p n).le_opNorm_mul_pow_of_le
      ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun _ ↦ hLyt hmem)) (norm_nonneg _) hM0
  · refine (hf.hasSum ?_).const_smul (w t)
    simp only [Metric.mem_eball, edist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using ht hmem) hy

/-- Integrating an analytic function `f` against an a.e.-strongly measurable bounded real weight
`w` along a family of contractions `L t` (`‖L t‖ ≤ 1` a.e. on `Ι a b`) preserves analyticity. -/
theorem AnalyticAt.intervalIntegral_smul_comp {f : E → F} {c : E} (hf : AnalyticAt 𝕜 f c)
    {w : ℝ → ℝ} {L : ℝ → E →L[𝕜] E} {a b : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (Ι a b)))
    {M : ℝ} (hwM : ∀ᵐ t, t ∈ Ι a b → ‖w t‖ ≤ M)
    (hL : AEStronglyMeasurable L (volume.restrict (Ι a b)))
    (hL1 : ∀ᵐ t, t ∈ Ι a b → ‖L t‖ ≤ 1) :
    AnalyticAt 𝕜 (fun z ↦ ∫ t in a..b, w t • f (c + L t (z - c))) c := by
  obtain ⟨p, r, hp⟩ := hf; exact (hp.intervalIntegral_smul_comp hw hwM hL hL1).analyticAt

end WeightedIntervalIntegral

section HigherHadamard
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Higher-order multivariate Hadamard Taylor remainder factorization**: if `f : E → F` into a
Banach space `F` over `ℝ` or `ℂ` has formal multilinear power series `p` at `c`, then for every
truncation order `k : ℕ` there exists `R : E → E [×k]→L[𝕜] F` analytic at `c` with
`k.factorial • R c = iteratedFDeriv 𝕜 k f c`, `R c (v, …, v) = p k (v, …, v)` for all `v : E`,
and `f z - p.partialSum k (z - c) = R z (z - c, …, z - c)` near `c`. -/
theorem HasFPowerSeriesAt.exists_analyticAt_sub_partialSum_eq
    {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {c : E}
    (hf : HasFPowerSeriesAt f p c) (k : ℕ) :
    ∃ R : E → E [×k]→L[𝕜] F, AnalyticAt 𝕜 R c ∧ k.factorial • R c = iteratedFDeriv 𝕜 k f c ∧
      (∀ v : E, R c (fun _ ↦ v) = p k (fun _ ↦ v)) ∧
      ∀ᶠ z in 𝓝 c, f z - p.partialSum k (z - c) = R z (fun _ ↦ z - c) := by
  rcases hf with ⟨r₀, hball₀⟩
  have hfa : AnalyticAt 𝕜 f c := hball₀.analyticAt
  rcases k with _ | n
  · refine ⟨fun z ↦ (continuousMultilinearCurryFin0 𝕜 E F).symm (f z),
      ((continuousMultilinearCurryFin0 𝕜 E F).symm : F →L[𝕜] E [×0]→L[𝕜] F).analyticAt _
        |>.comp hfa, by ext; simp, fun v ↦ by simpa using (hball₀.coeff_zero (fun _ ↦ v)).symm,
      .of_forall fun z ↦ by simp [FormalMultilinearSeries.partialSum]⟩
  · let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
    have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
    let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
    have : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
    let : NormedSpace ℝ (E [×n + 1]→L[𝕜] F) := .restrictScalars ℝ 𝕜 (E [×n + 1]→L[𝕜] F)
    have : IsScalarTower ℝ 𝕜 (E [×n + 1]→L[𝕜] F) := .restrictScalars ℝ 𝕜 (E [×n + 1]→L[𝕜] F)
    have : SMulCommClass 𝕜 ℝ (E [×n + 1]→L[𝕜] F) := ⟨fun a b M ↦ by
      ext v; change a • ((b : 𝕜) • M v) = (b : 𝕜) • (a • M v); rw [smul_smul, smul_smul, mul_comm]⟩
    set L : ℝ → E →L[𝕜] E := fun t ↦ (t : 𝕜) • ContinuousLinearMap.id 𝕜 E with hL
    have hLapply (t : ℝ) (v : E) : L t v = (t : 𝕜) • v := by simp [hL]
    have hLc : Continuous L := by rw [hL]; fun_prop
    have hsmul (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E) : ‖(t : 𝕜) • v‖ ≤ ‖v‖ := by
      simpa [norm_smul, abs_of_nonneg ht.1] using mul_le_of_le_one_left (norm_nonneg v) ht.2
    have hL1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖L t‖ ≤ 1 := fun t ht ↦
      (L t).opNorm_le_bound zero_le_one fun w ↦ by simpa [hLapply] using hsmul t ht w
    set w : ℝ → ℝ := fun t ↦ (1 - t) ^ n
    have hwc : Continuous w := by fun_prop
    have hw1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t‖ ≤ 1 := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)
    obtain ⟨ρ, hρ, hball⟩ := hfa.exists_ball_analyticOnNhd
    have hD_an : AnalyticAt 𝕜 (iteratedFDeriv 𝕜 (n + 1) f) c :=
      (hball.iteratedFDeriv (n + 1)) c (Metric.mem_ball_self hρ)
    set R : E → E [×n + 1]→L[𝕜] F := fun z ↦
      (n.factorial : 𝕜)⁻¹ • ∫ t in (0 : ℝ)..1, w t • iteratedFDeriv 𝕜 (n + 1) f (c + L t (z - c))
    have hIoc {P : ℝ → Prop} (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t) : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → P t :=
      .of_forall fun t ht ↦ hP t <| Ioc_subset_Icc_self <| by rwa [uIoc_of_le zero_le_one] at ht
    have hR_an : AnalyticAt 𝕜 R c :=
      (hD_an.intervalIntegral_smul_comp hwc.aestronglyMeasurable (hIoc hw1)
        hLc.aestronglyMeasurable (hIoc hL1)).const_smul (c := (n.factorial : 𝕜)⁻¹)
    have hRc : R c = ((n + 1).factorial : 𝕜)⁻¹ • iteratedFDeriv 𝕜 (n + 1) f c := by
      have hint_w : ∫ t in (0 : ℝ)..1, w t = ((n : ℝ) + 1)⁻¹ := by
        simp [w, intervalIntegral.integral_comp_sub_left fun t : ℝ ↦ t ^ n, integral_pow]
      simp only [R, hLapply, sub_self, smul_zero, add_zero]
      rw [intervalIntegral.integral_smul_const, hint_w]
      ext m; simp only [smul_apply]; rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]; congr 1
      rw [RCLike.ofReal_inv, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]; push_cast; rfl
    have hRc_fac : (n + 1).factorial • R c = iteratedFDeriv 𝕜 (n + 1) f c := by
      rw [hRc, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    have hRc_diag (v : E) : R c (fun _ ↦ v) = p (n + 1) (fun _ ↦ v) := by
      have hfac := hball₀.factorial_smul v (n + 1)
      rw [← hRc_fac, smul_apply, ← Nat.cast_smul_eq_nsmul 𝕜, ← Nat.cast_smul_eq_nsmul 𝕜] at hfac
      exact smul_right_injective F (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))) hfac.symm
    refine ⟨R, hR_an, hRc_fac, hRc_diag, ?_⟩
    filter_upwards [Metric.ball_mem_nhds c hρ] with z hz
    have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : c + t • (z - c) ∈ Metric.ball c ρ := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t (z - c)]
      simpa using (hsmul t ht (z - c)).trans_lt hz
    have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) (x := c) (y := z - c)
      fun t ht ↦ ((hball _ (hmem t ht)).restrictScalars (𝕜 := ℝ)).contDiffAt
    rw [add_sub_cancel] at hTaylor
    have hsum_eq : ∑ j ∈ Finset.range (n + 1),
        (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f c (fun _ ↦ z - c) =
        p.partialSum (n + 1) (z - c) := by
      rw [FormalMultilinearSeries.partialSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcd : ContDiffAt 𝕜 j f c := hfa.contDiffAt
      have hcR : iteratedFDeriv ℝ j f c (fun _ ↦ z - c) =
          iteratedFDeriv 𝕜 j f c (fun _ ↦ z - c) :=
        (congrArg (fun M ↦ M (fun _ ↦ z - c))
          (hcd.restrictScalars_iteratedFDeriv (𝕜 := ℝ))).symm
      rw [hcR, ← hball₀.factorial_smul (z - c) j, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]
    have hint_eq : (n.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (c + t • (z - c)) (fun _ ↦ z - c) =
        R z (fun _ ↦ z - c) := by
      have hcontD : ContinuousOn
          (fun t : ℝ ↦ w t • iteratedFDeriv 𝕜 (n + 1) f (c + L t (z - c))) (Set.Icc (0 : ℝ) 1) := by
        intro t ht; refine (hwc.continuousOn t ht).smul ?_
        have hmem' : c + L t (z - c) ∈ Metric.ball c ρ := by
          rw [hLapply, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact hmem t ht
        exact (((hball.iteratedFDeriv (n + 1)) _ hmem').continuousAt.comp
          (f := fun s : ℝ ↦ c + L s (z - c)) (by fun_prop)).continuousWithinAt
      let ev : (E [×n + 1]→L[𝕜] F) →L[ℝ] F :=
        (ContinuousMultilinearMap.applyAddHom (fun _ ↦ z - c)).toRealLinearMap
          (continuous_eval_const _)
      have hev := ev.intervalIntegral_comp_comm
        (μ := volume) (hcontD.intervalIntegrable_of_Icc zero_le_one)
      simp only [R, smul_apply]
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (n.factorial : ℝ)⁻¹,
        RCLike.ofReal_inv, RCLike.ofReal_natCast]
      congr 1
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
        (by simpa [ev, AddMonoidHom.coe_toRealLinearMap, ContinuousMultilinearMap.applyAddHom]
          using hev)
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hcd : ContDiffAt 𝕜 (n + 1) f (c + t • (z - c)) := (hball _ (hmem t ht)).contDiffAt
      have hcR : iteratedFDeriv ℝ (n + 1) f (c + t • (z - c)) (fun _ ↦ z - c) =
          iteratedFDeriv 𝕜 (n + 1) f (c + L t (z - c)) (fun _ ↦ z - c) := by
        rw [hLapply, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        exact (congrArg (fun M ↦ M (fun _ ↦ z - c))
          (hcd.restrictScalars_iteratedFDeriv (𝕜 := ℝ))).symm
      simp [w, hcR]
    rw [hTaylor, hsum_eq, hint_eq, add_sub_cancel_left]

end HigherHadamard
/-! ### 3. Maximal-Ideal Powers and Jet Characterization of Analytic Germs -/
section GermJetCriterion
open TauCeti TauCeti.analyticGerms
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem iteratedFDeriv_eq_zero_of_mem_maximalIdeal_pow {c : E} {k : ℕ}
    {u : analyticGerms 𝕜 c} (hu : u ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 c) ^ k) :
    ∀ (f : E → 𝕜) (hf : AnalyticAt 𝕜 f c), ofAnalyticAt f hf = u →
      ∀ j < k, iteratedFDeriv 𝕜 j f c = 0 := by
  refine Submodule.pow_induction_on_left' (IsLocalRing.maximalIdeal (analyticGerms 𝕜 c))
    (fun r f hf hrf j hj ↦ by omega)
    (fun x y i hx hy ihx ihy f hf hfxy j hj ↦ ?_)
    (fun m hm i x hx ih f hf hfmx j hj ↦ ?_) hu
  · obtain ⟨f₁, hf₁, rfl⟩ := exists_ofAnalyticAt x
    obtain ⟨f₂, hf₂, rfl⟩ := exists_ofAnalyticAt y
    have hcongr : f =ᶠ[𝓝 c] f₁ + f₂ :=
      ofAnalyticAt_eq_ofAnalyticAt_iff.1 (hfxy.trans (ofAnalyticAt_add f₁ f₂ hf₁ hf₂).symm)
    rw [(Filter.EventuallyEq.iteratedFDeriv 𝕜 hcongr j).eq_of_nhds,
      iteratedFDeriv_add_apply hf₁.contDiffAt hf₂.contDiffAt,
      ihx f₁ hf₁ rfl j hj, ihy f₂ hf₂ rfl j hj, add_zero]
  · obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt m
    have hgc : g c = 0 := by rwa [mem_maximalIdeal_iff, eval_ofAnalyticAt] at hm
    obtain ⟨h, hh, rfl⟩ := exists_ofAnalyticAt x
    have hcongr := ofAnalyticAt_eq_ofAnalyticAt_iff.1 (hfmx.trans (ofAnalyticAt_mul g h hg hh).symm)
    rw [(Filter.EventuallyEq.iteratedFDeriv 𝕜 hcongr j).eq_of_nhds]
    obtain ⟨ρ₁, hρ₁, hball₁⟩ := hg.exists_ball_analyticOnNhd
    obtain ⟨ρ₂, hρ₂, hball₂⟩ := hh.exists_ball_analyticOnNhd
    set U := Metric.ball c (min ρ₁ ρ₂)
    have hUo : IsOpen U := Metric.isOpen_ball
    have hcU : c ∈ U := Metric.mem_ball_self (lt_min hρ₁ hρ₂)
    have hg_cd : ContDiffOn 𝕜 j g U :=
      (hball₁.mono (Metric.ball_subset_ball (min_le_left _ _))).contDiffOn hUo.uniqueDiffOn
    have hh_cd : ContDiffOn 𝕜 j h U :=
      (hball₂.mono (Metric.ball_subset_ball (min_le_right _ _))).contDiffOn hUo.uniqueDiffOn
    rw [← iteratedFDerivWithin_of_isOpen j hUo hcU, ← norm_le_zero_iff]
    refine (norm_iteratedFDerivWithin_mul_le hg_cd hh_cd hUo.uniqueDiffOn hcU le_rfl).trans ?_
    refine Finset.sum_nonpos fun l hl ↦ ?_
    rw [iteratedFDerivWithin_of_isOpen l hUo hcU, iteratedFDerivWithin_of_isOpen (j - l) hUo hcU]
    rcases eq_or_ne l 0 with rfl | hl0
    · simp [hgc]
    · have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp hj
      simp [ih h hh rfl (j - l) (by omega)]

private theorem mem_maximalIdeal_pow_of_iteratedFDeriv_eq_zero {ι : Type*} [FiniteDimensional 𝕜 E]
    (c : E) (b : Module.Basis ι 𝕜 E) {k : ℕ} {f : E → 𝕜} (hf : AnalyticAt 𝕜 f c)
    (hderiv : ∀ j < k, iteratedFDeriv 𝕜 j f c = 0) :
    ofAnalyticAt f hf ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 c) ^ k := by
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hf' : AnalyticAt 𝕜 f c := hf
  rcases hf' with ⟨p, hp⟩
  obtain ⟨R, hR, -, -, hrem⟩ := HasFPowerSeriesAt.exists_analyticAt_sub_partialSum_eq hp k
  rcases hp with ⟨r₀, hball₀⟩
  have hpart_zero (z : E) : p.partialSum k (z - c) = 0 := by
    rw [FormalMultilinearSeries.partialSum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hfac := hball₀.factorial_smul (z - c) j
    rw [hderiv j (Finset.mem_range.1 hj), zero_apply, ← Nat.cast_smul_eq_nsmul 𝕜] at hfac
    exact (smul_eq_zero.1 hfac).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  have hcoord_an (i : ι) : AnalyticAt 𝕜
      (fun z ↦ (LinearMap.toContinuousLinearMap (b.coord i)) (z - c)) c :=
    ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp
      (analyticAt_id.sub analyticAt_const)
  have hR_eval_an (r : Fin k → ι) : AnalyticAt 𝕜 (fun z ↦ R z (fun m ↦ b (r m))) c :=
    ((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin k ↦ E) 𝕜 fun m ↦ b (r m)).analyticAt _).comp hR
  have hprod_coord_an (r : Fin k → ι) :=
    Finset.analyticAt_prod Finset.univ fun m _ ↦ hcoord_an (r m)
  have hterm_an (r : Fin k → ι) := (hprod_coord_an r).mul (hR_eval_an r)
  have hexpand : f =ᶠ[𝓝 c] ∑ r : Fin k → ι,
      (∏ m : Fin k, fun z ↦ (LinearMap.toContinuousLinearMap (b.coord (r m))) (z - c)) *
        fun z ↦ R z (fun m ↦ b (r m)) := by
    filter_upwards [hrem] with z hz
    rw [show f z = R z (fun _ ↦ z - c) by simpa [hpart_zero z] using hz]
    have hzc : z - c = ∑ i : ι, (b.coord i (z - c)) • b i := (b.sum_repr (z - c)).symm
    conv_lhs => rw [hzc]
    rw [(R z).map_sum (fun _ : Fin k ↦ fun i : ι ↦ (b.coord i (z - c)) • b i)]
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply,
      LinearMap.coe_toContinuousLinearMap']
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [(R z).map_smul_univ (fun m ↦ b.coord (r m) (z - c)) (fun m ↦ b (r m)), smul_eq_mul]
  rw [ofAnalyticAt_congr (hf := hf)
    (hg := Finset.analyticAt_sum Finset.univ fun r _ ↦ hterm_an r) hexpand]
  have hsum : ofAnalyticAt
      (∑ r : Fin k → ι,
        (∏ m : Fin k, fun z ↦ (LinearMap.toContinuousLinearMap (b.coord (r m))) (z - c)) *
          fun z ↦ R z (fun m ↦ b (r m)))
      (Finset.analyticAt_sum Finset.univ fun r _ ↦ hterm_an r) =
      ∑ r : Fin k → ι, ofAnalyticAt _ (hterm_an r) := Subtype.ext <| by
    rw [coe_ofAnalyticAt, AddSubmonoidClass.coe_finsetSum,
      ← Germ.coe_coeRingHom (l := 𝓝 c), map_sum]
    simp only [Germ.coe_coeRingHom, coe_ofAnalyticAt]
  rw [hsum]
  refine sum_mem fun r _ ↦ ?_
  rw [ofAnalyticAt_mul _ _ (hprod_coord_an r) (hR_eval_an r)]
  refine Ideal.mul_mem_right _ (IsLocalRing.maximalIdeal (analyticGerms 𝕜 c) ^ k) ?_
  have hprod : ofAnalyticAt
      (∏ m : Fin k, fun z ↦ (LinearMap.toContinuousLinearMap (b.coord (r m))) (z - c))
      (hprod_coord_an r) =
      ∏ m : Fin k, ofAnalyticAt _ (hcoord_an (r m)) := Subtype.ext <| by
    rw [coe_ofAnalyticAt, SubmonoidClass.coe_finsetProd,
      ← Germ.coe_coeRingHom (l := 𝓝 c), map_prod]
    simp only [Germ.coe_coeRingHom, coe_ofAnalyticAt]
  rw [hprod]
  simpa using Ideal.prod_mem_prod (s := Finset.univ)
    (I := fun _ : Fin k ↦ IsLocalRing.maximalIdeal (analyticGerms 𝕜 c))
    (x := fun m : Fin k ↦ ofAnalyticAt _ (hcoord_an (r m))) fun m _ ↦ by
      rw [mem_maximalIdeal_iff, eval_ofAnalyticAt, sub_self, map_zero]

/-- **Higher-order maximal-ideal jet characterization**: on a finite-dimensional normed space `E`
over `ℝ` or `ℂ`, the germ at `c` of `f : E → 𝕜` analytic at `c` belongs to the `k`-th power of the
maximal ideal `IsLocalRing.maximalIdeal (analyticGerms 𝕜 c)` iff `iteratedFDeriv 𝕜 j f c = 0` for
all `j < k`. -/
theorem AnalyticAt.ofAnalyticAt_mem_maximalIdeal_pow_iff [FiniteDimensional 𝕜 E]
    {c : E} {f : E → 𝕜} (hf : AnalyticAt 𝕜 f c) (k : ℕ) :
    ofAnalyticAt f hf ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 c) ^ k ↔
      ∀ j < k, iteratedFDeriv 𝕜 j f c = 0 :=
  ⟨fun h ↦ iteratedFDeriv_eq_zero_of_mem_maximalIdeal_pow h f hf rfl,
    mem_maximalIdeal_pow_of_iteratedFDeriv_eq_zero c (Module.finBasis 𝕜 E) hf⟩

/-- On a finite-dimensional normed space `E` over `ℝ` or `ℂ` with basis `b : Module.Basis ι 𝕜 E`,
the germ at `c` of `f : E → 𝕜` analytic at `c` belongs to the `k`-th power of the ideal generated
by the centered coordinate germs `coordGerm c (LinearMap.toContinuousLinearMap (b.coord i))` iff
`iteratedFDeriv 𝕜 j f c = 0` for all `j < k`. -/
theorem AnalyticAt.ofAnalyticAt_mem_span_coord_pow_iff {ι : Type*} [FiniteDimensional 𝕜 E]
    {c : E} (b : Module.Basis ι 𝕜 E) {f : E → 𝕜} (hf : AnalyticAt 𝕜 f c) (k : ℕ) :
    ofAnalyticAt f hf ∈
        Ideal.span (Set.range fun i : ι ↦
          coordGerm c (LinearMap.toContinuousLinearMap (b.coord i))) ^ k ↔
      ∀ j < k, iteratedFDeriv 𝕜 j f c = 0 := by
  rw [← maximalIdeal_eq_span_coordGerm b c]
  exact hf.ofAnalyticAt_mem_maximalIdeal_pow_iff k

end GermJetCriterion
/-! ### 4. Root-of-Unity Equivariance and Reflection Parity Factorizations -/
section SymmetryFactorization
private lemma reflection_iff_centered {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : 𝕜} (r : ℕ) :
    ((fun z ↦ f (2 * a - z)) =ᶠ[𝓝 a] fun z ↦ (-1 : 𝕜) ^ r • f z) ↔
      ((fun w ↦ f (a + (-1 : 𝕜) * w)) =ᶠ[𝓝 0] fun w ↦ (-1 : 𝕜) ^ r • f (a + w)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc : Continuous fun w : 𝕜 ↦ a + w := by fun_prop
    have htend : Tendsto (fun w : 𝕜 ↦ a + w) (𝓝 0) (𝓝 a) := by simpa using hc.tendsto 0
    filter_upwards [htend.eventually h] with w hw
    exact (show a + (-1 : 𝕜) * w = 2 * a - (a + w) by ring) ▸ hw
  · have hc : Continuous fun z : 𝕜 ↦ z - a := by fun_prop
    have htend : Tendsto (fun z : 𝕜 ↦ z - a) (𝓝 a) (𝓝 0) := by simpa using hc.tendsto a
    filter_upwards [htend.eventually h] with z hz
    change f (a + (-1 : 𝕜) * (z - a)) = (-1 : 𝕜) ^ r • f (a + (z - a)) at hz
    rwa [show a + (-1 : 𝕜) * (z - a) = 2 * a - z by ring, add_sub_cancel] at hz

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Cyclic root-of-unity equivariant factorization**: for `f : 𝕜 → E` analytic at `a` into a
Banach space `E`, `0 < N`, primitive `N`-th root of unity `ζ : 𝕜`, and `r < N`, equivalence of:
(1) `f (a + ζ * w) = ζ ^ r • f (a + w)` near `0`; (2) every power series `p` of `f` at `a` has
`p.coeff n = 0` for `n % N ≠ r`; (3) `f z = (z - a) ^ r • g ((z - a) ^ N)` near `a` with `g`
analytic at `0`. -/
theorem AnalyticAt.tfae_rootOfUnity_equivariant {f : 𝕜 → E} {a : 𝕜} (hf : AnalyticAt 𝕜 f a)
    {N : ℕ} (hN : 0 < N) {ζ : 𝕜} (hζ : IsPrimitiveRoot ζ N) {r : ℕ} (hr : r < N) :
    [ (fun w ↦ f (a + ζ * w)) =ᶠ[𝓝 0] fun w ↦ ζ ^ r • f (a + w),
      ∀ p : FormalMultilinearSeries 𝕜 𝕜 E, HasFPowerSeriesAt f p a →
        ∀ n : ℕ, n % N ≠ r → p.coeff n = 0,
      ∃ g : 𝕜 → E, AnalyticAt 𝕜 g 0 ∧
        ∀ᶠ z in 𝓝 a, f z = (z - a) ^ r • g ((z - a) ^ N) ].TFAE := by
  tfae_have 1 → 2
  | heq, p, hp, n, hn => by
    have hp0 : HasFPowerSeriesAt (fun w ↦ f (a + w)) p 0 := by
      rw [hasFPowerSeriesAt_iff]; simpa [zero_add] using hasFPowerSeriesAt_iff.1 hp
    let u : 𝕜 →L[𝕜] 𝕜 := ζ • ContinuousLinearMap.id 𝕜 𝕜
    have hcomp : HasFPowerSeriesAt (fun w ↦ f (a + ζ * w)) (p.compContinuousLinearMap u) 0 := by
      have hu0 : u 0 = 0 := map_zero u
      simpa [u, Function.comp_def] using (hu0.symm ▸ hp0).compContinuousLinearMap (u := u)
    have hcoeff := congrArg (fun s : FormalMultilinearSeries 𝕜 𝕜 E ↦ s.coeff n)
      (hcomp.eq_formalMultilinearSeries_of_eventually hp0.const_smul heq)
    have hlhs : (p.compContinuousLinearMap u).coeff n = ζ ^ n • p.coeff n := by
      change p n (u ∘ 1) = ζ ^ n • p.coeff n
      rw [p.apply_eq_prod_smul_coeff]; simp [u, Finset.prod_const]
    rw [hlhs, show (ζ ^ r • p).coeff n = ζ ^ r • p.coeff n from rfl] at hcoeff
    have hsub : (ζ ^ n - ζ ^ r) • p.coeff n = 0 := by rw [sub_smul, hcoeff, sub_self]
    have hne : ζ ^ n ≠ ζ ^ r := fun hpow ↦ hn <| by
      rw [← Nat.div_add_mod n N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul] at hpow
      exact hζ.pow_inj (Nat.mod_lt n hN) hr hpow
    exact (smul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
  tfae_have 2 → 3
  | hcoeff => by
    obtain ⟨p, R, hp⟩ := hf
    have hc := hcoeff p hp.hasFPowerSeriesAt
    let q : FormalMultilinearSeries 𝕜 𝕜 E :=
      fun k ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin k) (p.coeff (N * k + r))
    have hq_coeff (k : ℕ) : q.coeff k = p.coeff (N * k + r) := by
      change ContinuousMultilinearMap.mkPiRing 𝕜 (Fin k) (p.coeff (N * k + r)) 1 = _; simp
    have hq_norm (k : ℕ) : ‖q k‖ = ‖p (N * k + r)‖ := by
      rw [q.norm_apply_eq_norm_coef, hq_coeff, p.norm_apply_eq_norm_coef]
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min one_pos hp.r_pos)
    obtain ⟨s, hs_pos, hs_lt⟩ := NormedField.exists_norm_lt 𝕜 (mod_cast hρ₀_pos : 0 < (ρ₀ : ℝ))
    set ρ : ℝ≥0 := ‖s‖₊
    have hρ_pos : (0 : ℝ) < ρ := hs_pos
    have hρ_lt_R : (ρ : ℝ≥0∞) < R :=
      (ENNReal.coe_lt_coe.2 ((NNReal.coe_lt_coe (r₁ := ρ)).1 hs_lt)).trans
        (hρ₀_lt.trans_le (min_le_right _ _))
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρ_lt_R.trans_le hp.r_le)
    have hq_rad : ((ρ ^ N : ℝ≥0) : ℝ≥0∞) ≤ q.radius := by
      refine q.le_radius_of_bound (C * (ρ : ℝ)⁻¹ ^ r) fun k ↦ ?_
      have hk := hC (N * k + r)
      calc ‖q k‖ * ((ρ ^ N : ℝ≥0) : ℝ) ^ k
          = ‖p (N * k + r)‖ * (ρ : ℝ) ^ (N * k + r) * (ρ : ℝ)⁻¹ ^ r := by
            rw [hq_norm, NNReal.coe_pow, ← pow_mul, pow_add, mul_assoc, mul_assoc, ← mul_pow,
              mul_inv_cancel₀ hρ_pos.ne', one_pow, mul_one]
        _ ≤ C * (ρ : ℝ)⁻¹ ^ r := by gcongr
    have hρN_pos : (0 : ℝ≥0∞) < (ρ ^ N : ℝ≥0) := by exact_mod_cast pow_pos hρ_pos N
    have hq_pos : 0 < q.radius := hρN_pos.trans_le hq_rad
    refine ⟨q.sum, (q.hasFPowerSeriesOnBall hq_pos).analyticAt, ?_⟩
    filter_upwards [Metric.ball_mem_nhds a hρ_pos] with z hz
    have hza_lt_ρ : ‖z - a‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hza_lt_R : z ∈ Metric.eball a R := by
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, eNorm_eq_nnNorm]
      exact (ENNReal.coe_lt_coe.2 ((NNReal.coe_lt_coe (r₁ := ‖z - a‖₊)).1 hza_lt_ρ)).trans hρ_lt_R
    have hzaN_mem : (z - a) ^ N ∈ Metric.eball (0 : 𝕜) q.radius := by
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
      have hpow : ‖(z - a) ^ N‖ < ((ρ ^ N : ℝ≥0) : ℝ) := by
        rw [norm_pow, NNReal.coe_pow]; exact pow_lt_pow_left₀ hza_lt_ρ (norm_nonneg _) hN.ne'
      exact (ENNReal.coe_lt_coe.2 ((NNReal.coe_lt_coe (r₁ := ‖(z - a) ^ N‖₊)).1 hpow)).trans_le
        hq_rad
    have hq_sum := ((q.hasFPowerSeriesOnBall hq_pos).hasSum hzaN_mem).const_smul ((z - a) ^ r)
    rw [zero_add] at hq_sum
    have hinj : Function.Injective (fun k : ℕ ↦ N * k + r) := fun _ _ he ↦
      Nat.eq_of_mul_eq_mul_left hN (Nat.add_right_cancel he)
    refine (hp.hasSum_sub hza_lt_R).unique ((hinj.hasSum_iff fun n hn ↦ ?_).1
      (hq_sum.congr_fun fun k ↦ ?_))
    · rw [p.apply_eq_pow_smul_coeff, hc n ?_, smul_zero]
      exact fun hmod ↦ hn ⟨n / N, by rw [← hmod]; exact Nat.div_add_mod n N⟩
    · simp only [Function.comp_apply, q.apply_eq_pow_smul_coeff, p.apply_eq_pow_smul_coeff,
        hq_coeff, smul_smul, ← pow_mul, ← pow_add, add_comm r (N * k)]
  tfae_have 3 → 1
  | ⟨g, _, heq⟩ => by
    have hc1 : Continuous fun w : 𝕜 ↦ a + w := by fun_prop
    have hc2 : Continuous fun w : 𝕜 ↦ a + ζ * w := by fun_prop
    have htend1 : Tendsto (fun w : 𝕜 ↦ a + w) (𝓝 0) (𝓝 a) := by simpa using hc1.tendsto 0
    have htend2 : Tendsto (fun w : 𝕜 ↦ a + ζ * w) (𝓝 0) (𝓝 a) := by simpa using hc2.tendsto 0
    filter_upwards [htend1.eventually heq, htend2.eventually heq] with w hw1 hw2
    simp only [add_sub_cancel_left] at hw1 hw2
    rw [hw2, hw1, mul_pow, mul_pow, hζ.pow_eq_one, one_mul, mul_smul]
  tfae_finish

/-- **Even reflection decomposition**: assuming `(2 : 𝕜) ≠ 0`, an analytic map `f : 𝕜 → E` into a
Banach space `E` satisfies `f (2 * a - z) = f z` near `a` iff `f z = g ((z - a) ^ 2)` near `a`
for some `g : 𝕜 → E` analytic at `0`. -/
theorem AnalyticAt.eventually_comp_two_mul_sub_eq_iff {f : 𝕜 → E} {a : 𝕜}
    (hf : AnalyticAt 𝕜 f a) (h2 : (2 : 𝕜) ≠ 0) :
    ((fun z ↦ f (2 * a - z)) =ᶠ[𝓝 a] f) ↔
      ∃ g : 𝕜 → E, AnalyticAt 𝕜 g 0 ∧ ∀ᶠ z in 𝓝 a, f z = g ((z - a) ^ 2) := by
  have hneg1 : IsPrimitiveRoot (-1 : 𝕜) 2 := IsPrimitiveRoot.neg_one (ringChar 𝕜)
    (fun hchar ↦ h2 <| by simpa using (ringChar.spec 𝕜 2).mpr (by rw [hchar]))
  have htfae := hf.tfae_rootOfUnity_equivariant (by decide : 0 < 2) hneg1 (by decide : 0 < 2)
  have h13 := htfae _ List.mem_cons_self _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine Iff.trans ?_ (h13.trans <| exists_congr fun _ ↦ and_congr_right' <|
    eventually_congr <| .of_forall fun _ ↦ by rw [pow_zero, one_smul])
  simpa [pow_zero, one_smul] using reflection_iff_centered (f := f) (a := a) 0

/-- **Odd reflection decomposition**: assuming `(2 : 𝕜) ≠ 0`, an analytic map `f : 𝕜 → E` into a
Banach space `E` satisfies `f (2 * a - z) = -f z` near `a` iff `f z = (z - a) • g ((z - a) ^ 2)`
near `a` for some `g : 𝕜 → E` analytic at `0`. -/
theorem AnalyticAt.eventually_comp_two_mul_sub_eq_neg_iff {f : 𝕜 → E} {a : 𝕜}
    (hf : AnalyticAt 𝕜 f a) (h2 : (2 : 𝕜) ≠ 0) :
    ((fun z ↦ f (2 * a - z)) =ᶠ[𝓝 a] -f) ↔
      ∃ g : 𝕜 → E, AnalyticAt 𝕜 g 0 ∧ ∀ᶠ z in 𝓝 a, f z = (z - a) • g ((z - a) ^ 2) := by
  have hneg1 : IsPrimitiveRoot (-1 : 𝕜) 2 := IsPrimitiveRoot.neg_one (ringChar 𝕜)
    (fun hchar ↦ h2 <| by simpa using (ringChar.spec 𝕜 2).mpr (by rw [hchar]))
  have htfae := hf.tfae_rootOfUnity_equivariant (by decide : 0 < 2) hneg1 (by decide : 1 < 2)
  have h13 := htfae _ List.mem_cons_self _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine Iff.trans ?_ (h13.trans <| exists_congr fun _ ↦ and_congr_right' <|
    eventually_congr <| .of_forall fun _ ↦ by rw [pow_one])
  simpa [pow_one, neg_one_smul, Pi.neg_def] using reflection_iff_centered (f := f) (a := a) 1

end SymmetryFactorization
/-! ### 5. Concrete Trigonometric and Affine Examples on `ℝ` -/
namespace TauCeti

/-- `Real.cos` is analytic at `0` and factors near `0` as `cos x = g (x ^ 2)` for an analytic
germ `g` at `0`. -/
theorem exists_analyticAt_cos_eq_comp_sq :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x = g (x ^ 2) := by
  have heven : (fun x : ℝ ↦ Real.cos (2 * 0 - x)) =ᶠ[𝓝 0] Real.cos := .of_forall fun _ ↦ by simp
  simpa using (Real.analyticAt_cos.eventually_comp_two_mul_sub_eq_iff two_ne_zero).1 heven

/-- `Real.sin` is analytic at `0` and factors near `0` as `sin x = x * g (x ^ 2)` for an analytic
germ `g` at `0`. -/
theorem exists_analyticAt_sin_eq_mul_comp_sq :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), Real.sin x = x * g (x ^ 2) := by
  have hodd : (fun x : ℝ ↦ Real.sin (2 * 0 - x)) =ᶠ[𝓝 0] -Real.sin := .of_forall fun _ ↦ by simp
  simpa [smul_eq_mul] using
    (Real.analyticAt_sin.eventually_comp_two_mul_sub_eq_neg_iff two_ne_zero).1 hodd

/-- The affine map `x ↦ 1 + x` admits neither an even factorization `g (x ^ 2)` nor an odd
factorization `x * g (x ^ 2)` near `0`. -/
theorem not_exists_even_or_odd_factorization_one_add :
    (¬ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), 1 + x = g (x ^ 2)) ∧
      (¬ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), 1 + x = x * g (x ^ 2)) := by
  have han : AnalyticAt ℝ (fun x : ℝ ↦ 1 + x) 0 := analyticAt_const.add analyticAt_id
  refine ⟨fun ⟨g, hg, heq⟩ ↦ ?_, fun ⟨g, _, heq⟩ ↦ by have h0 := heq.self_of_nhds; norm_num at h0⟩
  have hsym : (fun x : ℝ ↦ 1 + (2 * 0 - x)) =ᶠ[𝓝 0] fun x : ℝ ↦ 1 + x :=
    (han.eventually_comp_two_mul_sub_eq_iff two_ne_zero).2 ⟨g, hg, by simpa using heq⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hsym
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
  have hval : 1 + (2 * 0 - δ / 2) = 1 + δ / 2 := hball hmem
  linarith

end TauCeti
end
