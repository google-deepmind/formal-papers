module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.Complex.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Multivariate Bergman Spaces, Reproducing Kernels, and Product Multiplicativity

Multivariate Bergman Hilbert spaces `Complex.bergmanSpace`, balanced-domain and solid-ball mean
value formulas, reproducing Bergman kernels `Complex.bergmanKernel`, Riesz uniqueness, automorphism
transformation laws, `PiLp 2` product Haar measures `Complex.piLpMeasure`, product Bergman kernel
multiplicativity, and the Bergman Kähler potential and Levi metric.

## Main declarations

* `Complex.bergmanSpace`, `Complex.BergmanSpace.representative`, `Complex.BergmanSpace.of`,
  `Complex.BergmanSpace.isClosed`, `Complex.bergmanEvalCLM`,
  `Complex.integral_balanced_eq_measureReal_smul`, `Complex.integral_ball_eq_measureReal_smul`.
* `Complex.bergmanKernel`, `Complex.bergmanKernel_conj_symm`,
  `Complex.differentiableOn_bergmanKernel_left`, `Complex.integral_bergmanKernel_mul_eq`,
  `Complex.eq_bergmanKernel_of_reproducing`, `Complex.re_bergmanKernel_self_pos`,
  `Complex.bergmanKernel_zero_right`, `Complex.bergmanKernel_of_automorphism`.
* `Complex.piLpMeasure`, `Complex.bergmanKernel_piLp`, `Complex.bergmanPotential`,
  `Complex.bergmanMetric`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace Complex

/-! ### Multivariate Bergman space and holomorphic representatives -/

section Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
/-- Multivariate Bergman submodule of `Lp ℂ 2 (μ.restrict U)` of `L²` classes admitting a
`ℂ`-differentiable representative on `U`. -/
noncomputable def bergmanSpace (μ : Measure E) (U : Set E) : Submodule ℂ (Lp ℂ 2 (μ.restrict U))
    where
  carrier := {u | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧ u =ᵐ[μ.restrict U] f}
  zero_mem' := ⟨0, differentiableOn_const 0, by simpa using Lp.coeFn_zero ℂ 2 (μ.restrict U)⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

lemma bergmanSpace_def (μ : Measure E) (U : Set E) : (bergmanSpace μ U : Set (Lp ℂ 2 (μ.restrict
    U))) = {u : Lp ℂ 2 (μ.restrict U) | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧ u =ᵐ[μ.restrict U] f}
    := by rfl

@[simp, grind =] theorem mem_bergmanSpace_iff {μ : Measure E} {U : Set E} {u : Lp ℂ 2 (μ.restrict
    U)} : u ∈ bergmanSpace μ U ↔ ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧ u =ᵐ[μ.restrict U] f :=
  by rfl
namespace BergmanSpace
variable {μ : Measure E} {U : Set E}
/-- Canonical ambient `ℂ`-differentiable representative on `U` of `u : bergmanSpace μ U`. -/
noncomputable def representative (u : bergmanSpace μ U) : E → ℂ := u.property.choose

/-- `BergmanSpace.representative u` is complex differentiable on `U`. -/
theorem differentiableOn_representative (u : bergmanSpace μ U) : DifferentiableOn ℂ (representative
    u) U := u.property.choose_spec.1

/-- `BergmanSpace.representative u` represents `u` almost everywhere wrt `μ.restrict U`. -/
theorem coeFn_ae_eq_representative (u : bergmanSpace μ U) : (u : Lp ℂ 2 (μ.restrict U))
    =ᵐ[μ.restrict U] representative u := u.property.choose_spec.2

/-- Construct an element of `bergmanSpace μ U` from a holomorphic `L²` function on `U`. -/
noncomputable def of (f : E → ℂ) (hf : DifferentiableOn ℂ f U) (hm : MemLp f 2 (μ.restrict U)) :
    bergmanSpace μ U := ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩

/-- `BergmanSpace.of f hf hm` agrees with `f` almost everywhere wrt `μ.restrict U`. -/
theorem coeFn_of (f : E → ℂ) (hf : DifferentiableOn ℂ f U) (hm : MemLp f 2 (μ.restrict U)) : (of f
    hf hm : Lp ℂ 2 (μ.restrict U)) =ᵐ[μ.restrict U] f := hm.coeFn_toLp

/-- The `L²` norm of `BergmanSpace.of f hf hm` equals `(eLpNorm f 2 (μ.restrict U)).toReal`. -/
theorem norm_of (f : E → ℂ) (hf : DifferentiableOn ℂ f U) (hm : MemLp f 2 (μ.restrict U)) : ‖of f
    hf hm‖ = (eLpNorm f 2 (μ.restrict U)).toReal := Lp.norm_toLp f hm

/-- Any holomorphic function a.e. equal to `u` on open `U` agrees with `representative u` on `U`. -/
theorem eqOn_representative (hU : IsOpen U) [μ.IsAddHaarMeasure] {u : bergmanSpace μ U} {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) (hu : (u : Lp ℂ 2 (μ.restrict U)) =ᵐ[μ.restrict U] f) : EqOn
    (representative u) f U := Measure.eqOn_open_of_ae_eq
  ((coeFn_ae_eq_representative u).symm.trans hu) hU
  (differentiableOn_representative u).continuousOn hf.continuousOn

/-- Elements of `bergmanSpace μ U` on open `U` are determined by their representatives on `U`. -/
@[ext] theorem ext [BorelSpace E] (hU : IsOpen U) {u v : bergmanSpace μ U} (h : ∀ x ∈ U,
    representative u x = representative v x) : u = v := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [coeFn_ae_eq_representative u, coeFn_ae_eq_representative v, ae_restrict_mem
    hU.measurableSet] with x h1 h2 hx using h1.trans ((h x hx).trans h2.symm)

@[simp, grind =] theorem representative_of (hU : IsOpen U) [μ.IsAddHaarMeasure] (f : E → ℂ) (hf :
    DifferentiableOn ℂ f U) (hm : MemLp f 2 (μ.restrict U)) {z : E} (hz : z ∈ U) : representative
    (of f hf hm) z = f z := eqOn_representative hU hf (coeFn_of f hf hm) hz

@[simp] theorem representative_zero (hU : IsOpen U) [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) :
    representative (0 : bergmanSpace μ U) z = 0 :=
  eqOn_representative hU (differentiableOn_const 0) (Lp.coeFn_zero ℂ 2 _) hz

@[simp] theorem representative_add (hU : IsOpen U) [μ.IsAddHaarMeasure] (u v : bergmanSpace μ U) {z
    : E} (hz : z ∈ U) : representative (u + v) z = representative u z + representative v z :=
  eqOn_representative hU ((differentiableOn_representative u).add (differentiableOn_representative
    v)) ((Lp.coeFn_add _ _).trans ((coeFn_ae_eq_representative u).add (coeFn_ae_eq_representative
    v))) hz

@[simp] theorem representative_smul (hU : IsOpen U) [μ.IsAddHaarMeasure] (c : ℂ) (u : bergmanSpace
    μ U) {z : E} (hz : z ∈ U) : representative (c • u) z = c • representative u z :=
  eqOn_representative hU ((differentiableOn_representative u).const_smul c)
    ((Lp.coeFn_smul c _).trans ((coeFn_ae_eq_representative u).const_smul c)) hz

@[simp] theorem representative_neg (hU : IsOpen U) [μ.IsAddHaarMeasure] (u : bergmanSpace μ U) {z :
    E} (hz : z ∈ U) : representative (-u) z = -representative u z :=
  eqOn_representative hU (differentiableOn_representative u).neg
    ((Lp.coeFn_neg _).trans (coeFn_ae_eq_representative u).neg) hz

@[simp] theorem representative_sub (hU : IsOpen U) [μ.IsAddHaarMeasure] (u v : bergmanSpace μ U) {z
    : E} (hz : z ∈ U) : representative (u - v) z = representative u z - representative v z :=
  eqOn_representative hU ((differentiableOn_representative u).sub (differentiableOn_representative
    v)) ((Lp.coeFn_sub _ _).trans ((coeFn_ae_eq_representative u).sub (coeFn_ae_eq_representative
    v))) hz
end BergmanSpace
end Submodule

/-! ### Mean value formula, local `L²` bounds, completeness, and point evaluation -/

private lemma measurePreserving_restrict_of_equiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (hmp : MeasurePreserving e μ
    ν) {s : Set α} {t : Set β} (ht : MeasurableSet t) (hst : e ⁻¹' t = s) : MeasurePreserving e
    (μ.restrict s) (ν.restrict t) := ⟨e.measurable, Measure.ext fun u hu ↦ by
  rw [e.map_apply, Measure.restrict_apply (e.measurable hu), Measure.restrict_apply hu, ← hst, ←
    preimage_inter, hmp.measure_preimage (hu.inter ht).nullMeasurableSet]⟩

private noncomputable def circleRotCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (θ : ℝ)
    : E ≃L[ℂ] E := ContinuousLinearEquiv.ofContinuousLinearMap
  (exp (θ * I) • ContinuousLinearMap.id ℂ E) (exp (-(θ : ℂ) * I) • ContinuousLinearMap.id ℂ E)
  (by ext x; simp [smul_smul, ← exp_add]) (by ext x; simp [smul_smul, ← exp_add])

private lemma circleRotCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (θ : ℝ) (x :
    E) : circleRotCLM θ x = exp (θ * I) • x := rfl
section CompletenessAndEval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma measurePreserving_circleRotCLM (μ : Measure E) [μ.IsAddHaarMeasure] (θ : ℝ) :
    MeasurePreserving (circleRotCLM θ) μ μ := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let Lc : E →ₗ[ℂ] E := exp (θ * I) • LinearMap.id
  have hdet : LinearMap.det (Lc.restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, normSq_eq_norm_sq]
    simp [Lc, LinearMap.det_smul, norm_exp_ofReal_mul_I]
  have hcoe : (circleRotCLM θ : E → E) = ⇑(Lc.restrictScalars ℝ) := rfl
  refine ⟨(circleRotCLM θ).continuous.measurable, ?_⟩
  rw [hcoe, Measure.map_linearMap_addHaar_eq_smul_addHaar μ (by rw [hdet]; exact one_ne_zero),
    hdet]; simp

private lemma measurePreserving_circleRotCLM_restrict (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set
    E} (hU : MeasurableSet U) (hbal : ∀ z ∈ U, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ U) (θ : ℝ) :
    MeasurePreserving (circleRotCLM θ) (μ.restrict U) (μ.restrict U) := by
  have hpre : circleRotCLM θ ⁻¹' U = U := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hbal x hx _ (norm_exp_ofReal_mul_I θ).le⟩
    simpa [circleRotCLM_apply, smul_smul, ← exp_add] using hbal _ hx (exp (-(θ : ℂ) * I))
      (by simpa using (norm_exp_ofReal_mul_I (-θ)).le)
  exact measurePreserving_restrict_of_equiv (e := (circleRotCLM θ).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_circleRotCLM μ θ) hU hpre

/-- **Balanced-domain mean value property**: for a bounded open balanced domain `U ⊆ E` and a
holomorphic integrable function `f : E → ℂ`, `∫ w in U, f w ∂μ = μ.real U • f 0`. -/
theorem integral_balanced_eq_measureReal_smul (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hU
    : IsOpen U) (hbdd : Bornology.IsBounded U) (hbal : ∀ z ∈ U, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ U) {f :
    E → ℂ} (hf : DifferentiableOn ℂ f U) (hf_int : IntegrableOn f U μ) : ∫ w in U, f w ∂μ = μ.real
    U • f 0 := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simp [hbdd.measure_lt_top]⟩
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi)); have : IsFiniteMeasure ν := ⟨by simp⟩
  let F : ℝ × E → ℂ := fun p ↦ f (circleRotCLM p.1 p.2)
  have hrot : Continuous (fun p : ℝ × E ↦ circleRotCLM p.1 p.2) := ((Complex.continuous_exp.comp
    (continuous_ofReal.comp continuous_fst |>.mul continuous_const)).smul continuous_snd)
  have hF_meas : AEStronglyMeasurable F (ν.prod (μ.restrict U)) := by
    rw [Measure.prod_restrict]; exact (hf.continuousOn.comp (s := Ioc 0 (2 * Real.pi) ×ˢ U)
      hrot.continuousOn fun p hp ↦ hbal p.2 hp.2 _ (norm_exp_ofReal_mul_I p.1).le)
      |>.aestronglyMeasurable (measurableSet_Ioc.prod hU.measurableSet)
  have hmp (θ : ℝ) := measurePreserving_circleRotCLM_restrict μ hU.measurableSet hbal θ
  have hnorm (θ : ℝ) : ∫ w, ‖F (θ, w)‖ ∂(μ.restrict U) = ∫ w in U, ‖f w‖ ∂μ :=
    (hmp θ).integral_comp (circleRotCLM θ).toHomeomorph.measurableEmbedding (fun w ↦ ‖f w‖)
  have hF_int : Integrable F (ν.prod (μ.restrict U)) := by
    rw [integrable_prod_iff hF_meas]; refine ⟨Eventually.of_forall fun θ ↦
      (hmp θ).integrable_comp_emb (circleRotCLM θ).toHomeomorph.measurableEmbedding |>.mpr
        hf_int, ?_⟩; simp_rw [hnorm]; exact integrable_const _
  have hfθ (θ : ℝ) : ∫ w, F (θ, w) ∂(μ.restrict U) = ∫ w in U, f w ∂μ :=
    (hmp θ).integral_comp (circleRotCLM θ).toHomeomorph.measurableEmbedding f
  have hlhs : ∫ θ, (∫ w, F (θ, w) ∂(μ.restrict U)) ∂ν = (2 * Real.pi) • ∫ w in U, f w ∂μ := by
    simp_rw [hfθ]; rw [integral_const]; simp [ν, Real.volume_real_Ioc_of_le Real.two_pi_pos.le]
  have hslice {w : E} (hw : w ∈ U) : (2 * Real.pi)⁻¹ • ∫ θ, F (θ, w) ∂ν = f 0 := by
    let g : ℂ → ℂ := fun ζ ↦ f (ζ • w)
    have hg_diff : DifferentiableOn ℂ g (closure (ball (0 : ℂ) |1|)) := fun ζ hζ ↦ by
      have hζ1 : ‖ζ‖ ≤ 1 := by
        simpa using mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hζ)
      exact ((hf.differentiableAt (hU.mem_nhds (hbal w hw ζ hζ1))).comp ζ
        (differentiableAt_id.smul_const w)).differentiableWithinAt
    have havg := hg_diff.diffContOnCl.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
    simpa [ν, F, g, circleMap, circleRotCLM_apply] using havg
  calc ∫ w in U, f w ∂μ = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ∫ w in U, f w ∂μ) := by
          rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    _ = (2 * Real.pi)⁻¹ • ∫ w, (∫ θ, F (θ, w) ∂ν) ∂(μ.restrict U) := by
          rw [← hlhs, ← integral_prod F hF_int, integral_prod_symm F hF_int]
    _ = μ.real U • f 0 := by
          have hae : (fun w ↦ (2 * Real.pi)⁻¹ • ∫ θ, F (θ, w) ∂ν) =ᵐ[μ.restrict U] fun _ ↦ f 0 := by
            filter_upwards [ae_restrict_mem hU.measurableSet] with w hw using hslice hw
          rw [← integral_smul, integral_congr_ae hae, setIntegral_const]

/-- **Solid-ball mean value property** for multivariate holomorphic functions: if `closedBall z
r ⊆ U` and `DifferentiableOn ℂ f U`, then `∫ w in ball z r, f w ∂μ = μ.real (ball z r) • f z`. -/
theorem integral_ball_eq_measureReal_smul (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} {f : E →
    ℂ} (hf : DifferentiableOn ℂ f U) {z : E} {r : ℝ} (hball : closedBall z r ⊆ U) : ∫ w in ball z
    r, f w ∂μ = μ.real (ball z r) • f z := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E; let g : E → ℂ := fun w ↦ f (w + z)
  have hg_cb : DifferentiableOn ℂ g (closedBall (0 : E) r) := hf.comp (differentiable_id.add_const
    z).differentiableOn fun w hw ↦ hball (by simpa [mem_closedBall, dist_eq_norm] using hw)
  have hbal : ∀ w ∈ ball (0 : E) r, ∀ c : ℂ, ‖c‖ ≤ 1 → c • w ∈ ball (0 : E) r := fun w hw c hc ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (norm_smul c w).trans_le (mul_le_mul_of_nonneg_right hc (norm_nonneg w)) |>.trans_lt
      (by linarith)
  rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add, integral_balanced_eq_measureReal_smul μ
    isOpen_ball isBounded_ball hbal (hg_cb.mono ball_subset_closedBall)
    ((hg_cb.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) r)).mono_set
      ball_subset_closedBall), Measure.addHaar_real_ball_center μ z r]; simp [g]

private lemma norm_le_ball_Lp_norm {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {u : Lp ℂ 2
    (μ.restrict U)} {f : E → ℂ} (hf : DifferentiableOn ℂ f U) (hu : u =ᵐ[μ.restrict U] f) {z : E}
    {r : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ U) : ‖f z‖ ≤ ((μ.real (ball (0 : E) r))⁻¹ * ((μ
    (ball (0 : E) r)) ^ (1 / 2 : ℝ)).toReal) * ‖u‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hpos : 0 < μ.real (ball z r) := Metric.measureReal_ball_pos μ z hr
  have hl1 : ‖f z‖ ≤ (μ.real (ball (0 : E) r))⁻¹ * ∫ w in ball z r, ‖f w‖ ∂μ := by
    rw [← Measure.addHaar_real_ball_center μ z r]
    calc ‖f z‖ = (μ.real (ball z r))⁻¹ * ‖∫ w in ball z r, f w ∂μ‖ := by
          rw [integral_ball_eq_measureReal_smul μ hf hball, norm_smul, Real.norm_eq_abs, abs_of_pos
            hpos, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (μ.real (ball z r))⁻¹ * ∫ w in ball z r, ‖f w‖ ∂μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hpos.le)
  have hle : μ.restrict (ball z r) ≤ μ.restrict U :=
    Measure.restrict_mono_set μ (ball_subset_closedBall.trans hball)
  have hfm : AEStronglyMeasurable f (μ.restrict (ball z r)) :=
    ((Lp.aestronglyMeasurable u).mono_measure hle).congr (hu.filter_mono (ae_mono hle))
  have htwo : eLpNorm f 2 (μ.restrict (ball z r)) ≤ eLpNorm u 2 (μ.restrict U) :=
    (eLpNorm_congr_ae (hu.filter_mono (ae_mono hle))).symm.trans_le (eLpNorm_mono_measure _ hle)
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hfm
  have hpow : ((μ.restrict (ball z r)) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      μ (ball (0 : E) r) ^ (1 / 2 : ℝ) := by simp [Measure.addHaar_ball_center]; norm_num
  rw [hpow] at hbound
  have hone := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne))
    (hbound.trans (mul_le_mul htwo le_rfl (by positivity) (by positivity)))
  rw [ENNReal.toReal_mul, ← Lp.norm_def] at hone
  refine hl1.trans ?_; rw [(integral_norm_eq_lintegral_eNorm hfm).trans (congrArg ENNReal.toReal
    (eLpNorm_one_eq_lintegral_eNorm hfm).symm), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hone) (by positivity)
namespace BergmanSpace
/-- On every compact subset `K ⊆ U` of an open set `U`, pointwise evaluation of holomorphic
representatives in `bergmanSpace μ U` is uniformly bounded by `C * ‖u‖`. -/
theorem exists_norm_representative_le {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u :
    bergmanSpace μ U, ∀ z ∈ K, ‖representative u z‖ ≤ C * ‖u‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨(μ.real (ball (0 : E) r))⁻¹ * ((μ (ball (0 : E) r)) ^ (1 / 2 : ℝ)).toReal, by positivity,
    fun u z hz ↦ norm_le_ball_Lp_norm (differentiableOn_representative u)
      (coeFn_ae_eq_representative u) hr ((closedBall_subset_cthickening hz r).trans hrU)⟩

private lemma uniformCauchySeqOn_of_cauchySeq {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {v : ℕ → Lp ℂ 2 (μ.restrict U)} {f : ℕ → E → ℂ} (hf : ∀ n,
    DifferentiableOn ℂ (f n) U) (hv : ∀ n, v n =ᵐ[μ.restrict U] f n) (hc : CauchySeq v) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) : UniformCauchySeqOn f atTop K := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  let C := (μ.real (ball (0 : E) r))⁻¹ * ((μ (ball (0 : E) r)) ^ (1 / 2 : ℝ)).toReal
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / (C + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
  have hbound := norm_le_ball_Lp_norm ((hf m).sub (hf n)) ((Lp.coeFn_sub _ _).trans ((hv m).sub (hv
    n))) hr ((closedBall_subset_cthickening hz r).trans hrU)
  rw [Pi.sub_apply, ← dist_eq_norm] at hbound
  calc dist (f m z) (f n z) ≤ C * ‖v m - v n‖ := hbound
    _ ≤ (C + 1) * dist (v m) (v n) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- For open `U ⊆ E` and `[μ.IsAddHaarMeasure]`, `bergmanSpace μ U` is closed in `L²`. -/
theorem isClosed {μ : Measure E} {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure] : IsClosed
    (bergmanSpace μ U : Set (Lp ℂ 2 (μ.restrict U))) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_; choose f hf hvf using hv
  let g : E → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ U, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((uniformCauchySeqOn_of_cauchySeq hU hf hvf hlim.cauchySeq isCompact_singleton
    (singleton_subset_iff.mpr hz)).cauchySeq (mem_singleton z)).tendsto_limUnder
  have hg_diff : DifferentiableOn ℂ g U := fun z hz ↦ by
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
    have hunif : TendstoUniformlyOn f g atTop (ball z r) := ((uniformCauchySeqOn_of_cauchySeq hU hf
      hvf hlim.cauchySeq (isCompact_closedBall z r) hcb).tendstoUniformlyOn_of_tendsto fun y hy ↦
      hpoint y (hcb hy)).mono ball_subset_closedBall
    exact ((hunif.differentiableOn (Eventually.of_forall fun n ↦ (hf n).mono
      (ball_subset_closedBall.trans hcb)) isOpen_ball).differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self hr))).differentiableWithinAt
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨g, hg_diff, ?_⟩
  filter_upwards [hns_lim, ae_all_iff.mpr hvf, ae_restrict_mem hU.measurableSet] with z hz hzu hzU
  exact tendsto_nhds_unique hz (((hpoint z hzU).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns
    n)).symm)

/-- `bergmanSpace μ U` is a complete Hilbert space when `IsOpen U` and `[μ.IsAddHaarMeasure]`. -/
theorem completeSpace {μ : Measure E} {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure] :
    CompleteSpace (bergmanSpace μ U) := (isClosed hU).completeSpace_coe

/-- `CompleteSpace` instance on `bergmanSpace μ U` when `[Fact (IsOpen U)]`. -/
instance instCompleteSpace {μ : Measure E} {U : Set E} [Fact (IsOpen U)] [μ.IsAddHaarMeasure] :
    CompleteSpace (bergmanSpace μ U) := completeSpace (Fact.out (p := IsOpen U))
end BergmanSpace
/-- Continuous `ℂ`-linear point evaluation functional on `bergmanSpace μ U`, evaluating
`BergmanSpace.representative u z` when `z ∈ U` and `0` when `z ∉ U`. -/
noncomputable def bergmanEvalCLM (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (z : E) : bergmanSpace μ U →L[ℂ] ℂ :=
  @dite _ (z ∈ U) (Classical.propDecidable _) (fun hz ↦ LinearMap.mkContinuous
    { toFun := fun u ↦ BergmanSpace.representative u z
      map_add' := fun u v ↦ BergmanSpace.representative_add hU u v hz
      map_smul' := fun c u ↦ by simpa using BergmanSpace.representative_smul hU c u hz }
    (BergmanSpace.exists_norm_representative_le hU isCompact_singleton
      (singleton_subset_iff.mpr hz)).choose
    (fun u ↦ (BergmanSpace.exists_norm_representative_le hU isCompact_singleton
      (singleton_subset_iff.mpr hz)).choose_spec.2 u z (mem_singleton z))) (fun _ ↦ 0)

lemma bergmanEvalCLM_def (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure] (z : E)
    (u : bergmanSpace μ U) : bergmanEvalCLM μ hU z u = @ite _ (z ∈ U) (Classical.propDecidable _)
    (BergmanSpace.representative u z) 0 := by unfold bergmanEvalCLM; split_ifs <;> rfl

@[simp, grind =] theorem bergmanEvalCLM_apply_of_mem (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) (u : bergmanSpace μ U) : bergmanEvalCLM μ hU z u =
    BergmanSpace.representative u z := by rw [bergmanEvalCLM_def]; split_ifs; rfl

@[simp, grind =] theorem bergmanEvalCLM_apply_of_notMem (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∉ U) (u : bergmanSpace μ U) : bergmanEvalCLM μ hU z u = 0
    := by rw [bergmanEvalCLM_def]; split_ifs; rfl

/-- Non-vacuity positive witness: on any nontrivial finite-dimensional complex Hilbert space `E`,
`ball (0 : E) 1` admits a nonzero element in `bergmanSpace μ (ball 0 1)`. -/
theorem exists_mem_bergmanSpace_witness [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] : ∃ u :
    Lp ℂ 2 (μ.restrict (ball (0 : E) 1)), u ≠ 0 ∧ u ∈ bergmanSpace μ (ball (0 : E) 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) 1)) := ⟨by simp [measure_ball_lt_top]⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let f : E → ℂ := fun z ↦ inner ℂ v z
  have hf_diff : Differentiable ℂ f := (innerSL ℂ v).differentiable
  have hfm : MemLp f 2 (μ.restrict (ball (0 : E) 1)) := MemLp.of_bound
    hf_diff.continuous.aestronglyMeasurable ‖v‖ (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact (norm_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le
        (norm_nonneg v) |>.trans_eq (mul_one _)))
  refine ⟨hfm.toLp f, fun h0 ↦ ?_, f, hf_diff.differentiableOn, hfm.coeFn_toLp⟩
  have heq := Measure.eqOn_open_of_ae_eq (hfm.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 _))
    isOpen_ball hf_diff.continuous.continuousOn continuousOn_const
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv; let z₀ : E := ((1 / (2 * ‖v‖) : ℝ) : ℂ) • v
  have hz₀ : z₀ ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc 1 / (2 * ‖v‖) * ‖v‖ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have eval₀ : f z₀ = 0 := heq hz₀
  simp only [f, z₀, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_eq_zero] at eval₀
  exact eval₀.elim (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)))

/-- Non-tautology negative witness: on any nontrivial finite-dimensional complex Hilbert space `E`,
there exists `u : Lp ℂ 2 (μ.restrict (ball 0 1))` outside `bergmanSpace μ (ball 0 1)`. -/
theorem exists_not_mem_bergmanSpace_witness [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] : ∃
    u : Lp ℂ 2 (μ.restrict (ball (0 : E) 1)), u ∉ bergmanSpace μ (ball (0 : E) 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) 1)) := ⟨by simp [measure_ball_lt_top]⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let f : E → ℂ := fun z ↦ conj (inner ℂ v z)
  have hf_cont : Continuous f := continuous_star.comp (innerSL ℂ v).continuous
  have hfm : MemLp f 2 (μ.restrict (ball (0 : E) 1)) := MemLp.of_bound
    hf_cont.aestronglyMeasurable ‖v‖ (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz; rw [RCLike.norm_conj]
      exact (norm_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le
        (norm_nonneg v) |>.trans_eq (mul_one _)))
  refine ⟨hfm.toLp f, fun ⟨g, hg, hfg⟩ ↦ ?_⟩
  have heq : EqOn f g (ball (0 : E) 1) := Measure.eqOn_open_of_ae_eq (hfm.coeFn_toLp.symm.trans
    hfg) isOpen_ball hf_cont.continuousOn hg.continuousOn
  have hdf : DifferentiableAt ℂ f 0 := (hg.congr heq).differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_self zero_lt_one))
  let w : E := (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • v; have hfw (t : ℂ) : f (t • w) = conj t := by
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    simp only [f, w, smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]; congr 1; push_cast; field_simp [hvn]
  have h0w : (0 : ℂ) • w = 0 := zero_smul ℂ w
  exact not_differentiableAt_conj 0 ((DifferentiableAt.comp (g := f) (0 : ℂ) (h0w.symm ▸ hdf)
    ((differentiableAt_id (x := (0 : ℂ))).smul_const w)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (hfw t).symm))
end CompletenessAndEval

/-! ### Reproducing Bergman kernel, Riesz uniqueness, positivity, and origin value -/

private lemma inner_bergmanSpace_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [MeasurableSpace E] {μ : Measure E} {U : Set E}
    {u v : bergmanSpace μ U} {g f : E → ℂ} (hu : (u : Lp ℂ 2 (μ.restrict U)) =ᵐ[μ.restrict U] g)
    (hv : (v : Lp ℂ 2 (μ.restrict U)) =ᵐ[μ.restrict U] f) :
    inner ℂ u v = ∫ x in U, conj (g x) * f x ∂μ := by
  rw [Submodule.coe_inner, L2.inner_def]; exact integral_congr_ae (hu.mp (hv.mono fun x hfx hgx ↦ by
    dsimp only; rw [hfx, hgx, RCLike.inner_apply, mul_comm]))
section BergmanKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Reproducing Bergman kernel `K_U(z, w)` on `(E, μ, U)`, defined via Fréchet–Riesz representation
of `bergmanEvalCLM μ hU w` when `IsOpen U`, `μ.IsAddHaarMeasure`, `z ∈ U`, `w ∈ U`, else `0`. -/
noncomputable def bergmanKernel (μ : Measure E) (U : Set E) (z w : E) : ℂ :=
  @dite _ (IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U) (Classical.propDecidable _)
    (fun h ↦ have : Fact (IsOpen U) := ⟨h.1⟩; have : μ.IsAddHaarMeasure := h.2.1
      BergmanSpace.representative
        ((InnerProductSpace.toDual ℂ (bergmanSpace μ U)).symm (bergmanEvalCLM μ h.1 w)) z)
    (fun _ ↦ 0)

lemma bergmanKernel_def (μ : Measure E) (U : Set E) (z w : E) : bergmanKernel μ U z w =
  @dite _ (IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U) (Classical.propDecidable _)
    (fun h ↦ have : Fact (IsOpen U) := ⟨h.1⟩; have : μ.IsAddHaarMeasure := h.2.1
      BergmanSpace.representative
        ((InnerProductSpace.toDual ℂ (bergmanSpace μ U)).symm (bergmanEvalCLM μ h.1 w)) z)
    (fun _ ↦ 0) := by rfl

private noncomputable def bergmanRepresenter (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (w : E) : bergmanSpace μ U :=
  have : Fact (IsOpen U) := ⟨hU⟩
  (InnerProductSpace.toDual ℂ (bergmanSpace μ U)).symm (bergmanEvalCLM μ hU w)

private lemma inner_bergmanRepresenter (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (w : E) (u : bergmanSpace μ U) : inner ℂ (bergmanRepresenter μ hU w) u =
    bergmanEvalCLM μ hU w u := by
  have : Fact (IsOpen U) := ⟨hU⟩; exact InnerProductSpace.toDual_symm_apply

private lemma bergmanKernel_eq_representer {μ : Measure E} {U : Set E} (hU : IsOpen U) [hm :
    μ.IsAddHaarMeasure] {z w : E} (hz : z ∈ U) (hw : w ∈ U) : bergmanKernel μ U z w =
    BergmanSpace.representative (bergmanRepresenter μ hU w) z := by
  have hc : IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U := ⟨hU, hm, hz, hw⟩
  rw [bergmanKernel_def]; split_ifs; rfl

private lemma bergmanKernel_eq_inner_representer {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z w : E} (hz : z ∈ U) (hw : w ∈ U) : bergmanKernel μ U z w = inner ℂ
    (bergmanRepresenter μ hU z) (bergmanRepresenter μ hU w) := by
  rw [bergmanKernel_eq_representer hU hz hw, ← bergmanEvalCLM_apply_of_mem μ hU hz,
    inner_bergmanRepresenter]

/-- When `z ∉ U`, `bergmanKernel μ U z w = 0`. -/
@[simp] theorem bergmanKernel_of_notMem_left (μ : Measure E) {U : Set E} {z : E} (hz : z ∉ U) (w :
    E) : bergmanKernel μ U z w = 0 := by
  have hc : ¬(IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U) := fun h ↦ hz h.2.2.1
  rw [bergmanKernel_def]; split_ifs; rfl

/-- When `w ∉ U`, `bergmanKernel μ U z w = 0`. -/
@[simp] theorem bergmanKernel_of_notMem_right (μ : Measure E) {U : Set E} (z : E) {w : E} (hw : w ∉
    U) : bergmanKernel μ U z w = 0 := by
  have hc : ¬(IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U) := fun h ↦ hw h.2.2.2
  rw [bergmanKernel_def]; split_ifs; rfl

/-- Hermitian conjugate symmetry `K_U(w, z) = conj (K_U(z, w))` of the Bergman kernel. -/
theorem bergmanKernel_conj_symm (μ : Measure E) (U : Set E) (z w : E) : bergmanKernel μ U w z =
    conj (bergmanKernel μ U z w) := by
  by_cases h : IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U
  · rcases h with ⟨hU, hm, hz, hw⟩
    rw [bergmanKernel_eq_inner_representer hU hw hz, bergmanKernel_eq_inner_representer hU hz hw,
      inner_conj_symm]
  · have h' : ¬(IsOpen U ∧ μ.IsAddHaarMeasure ∧ w ∈ U ∧ z ∈ U) :=
      fun ⟨h1, h2, hw, hz⟩ ↦ h ⟨h1, h2, hz, hw⟩
    rw [bergmanKernel_def, bergmanKernel_def]; split_ifs; simp

/-- For fixed `w ∈ U` on open `U`, `z ↦ bergmanKernel μ U z w` is complex differentiable on `U`. -/
theorem differentiableOn_bergmanKernel_left {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {w : E} (hw : w ∈ U) : DifferentiableOn ℂ (fun z ↦ bergmanKernel μ U z w)
    U := (BergmanSpace.differentiableOn_representative (bergmanRepresenter μ hU w)).congr
  fun _ hz ↦ bergmanKernel_eq_representer hU hz hw

/-- For fixed `w ∈ U` on open `U`, `z ↦ bergmanKernel μ U z w` belongs to `L²(μ.restrict U)`. -/
theorem memLp_bergmanKernel_left {μ : Measure E} {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    {w : E} (hw : w ∈ U) : MemLp (fun z ↦ bergmanKernel μ U z w) 2 (μ.restrict U) := by
  let k := bergmanRepresenter μ hU w; refine (Lp.memLp (k : Lp ℂ 2 (μ.restrict U))).ae_eq ?_
  filter_upwards [BergmanSpace.coeFn_ae_eq_representative k, ae_restrict_mem hU.measurableSet] with
    z hk hz using hk.trans (bergmanKernel_eq_representer hU hz hw).symm

/-- **Reproducing property of the Bergman kernel**: for every `z ∈ U` and holomorphic `f ∈
L²(μ.restrict U)`, `∫ w in U, bergmanKernel μ U z w * f w ∂μ = f z`. -/
theorem integral_bergmanKernel_mul_eq {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) {f : E → ℂ} (hf : DifferentiableOn ℂ f U) (hm : MemLp
    f 2 (μ.restrict U)) : ∫ w in U, bergmanKernel μ U z w * f w ∂μ = f z := by
  have hrep : f z = inner ℂ (bergmanRepresenter μ hU z) (BergmanSpace.of f hf hm) := by
    rw [inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem μ hU hz,
      BergmanSpace.representative_of hU f hf hm hz]
  rw [hrep, inner_bergmanSpace_eq_setIntegral (BergmanSpace.coeFn_ae_eq_representative _)
    (BergmanSpace.coeFn_of f hf hm)]; exact setIntegral_congr_fun hU.measurableSet fun w hw ↦ by
    rw [← bergmanKernel_eq_representer hU hw hz, ← bergmanKernel_conj_symm]

/-- **Riesz uniqueness of the Bergman kernel**: if `g` is holomorphic and `L²` on `U` and
reproduces evaluation at `w ∈ U`, then `bergmanKernel μ U z w = g z` for all `z ∈ U`. -/
theorem eq_bergmanKernel_of_reproducing {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {w : E} (hw : w ∈ U) {g : E → ℂ} (hg : DifferentiableOn ℂ g U) (hgm :
    MemLp g 2 (μ.restrict U)) (hrep : ∀ f : E → ℂ, DifferentiableOn ℂ f U → MemLp f 2 (μ.restrict
    U) → ∫ x in U, conj (g x) * f x ∂μ = f w) : ∀ z ∈ U, bergmanKernel μ U z w = g z := by
  have hv_eq : BergmanSpace.of g hg hgm = bergmanRepresenter μ hU w := ext_inner_right ℂ fun u ↦ by
    rw [inner_bergmanSpace_eq_setIntegral (BergmanSpace.coeFn_of g hg hgm)
      (BergmanSpace.coeFn_ae_eq_representative u), hrep _
      (BergmanSpace.differentiableOn_representative u) ((Lp.memLp (u : Lp ℂ 2
        (μ.restrict U))).ae_eq (BergmanSpace.coeFn_ae_eq_representative u)),
      inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem μ hU hw]
  intro z hz
  rw [bergmanKernel_eq_representer hU hz hw, ← hv_eq, BergmanSpace.representative_of hU g hg hgm hz]

/-- On the diagonal, `bergmanKernel μ U z z` has vanishing imaginary part. -/
@[simp] theorem im_bergmanKernel_self (μ : Measure E) (U : Set E) (z : E) : (bergmanKernel μ U z
    z).im = 0 := conj_eq_iff_im.mp (bergmanKernel_conj_symm μ U z z).symm

/-- On the diagonal, `0 ≤ (bergmanKernel μ U z z).re`. -/
theorem re_bergmanKernel_self_nonneg (μ : Measure E) (U : Set E) (z : E) : 0 ≤ (bergmanKernel μ U z
    z).re := by
  by_cases h : IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U
  · rcases h with ⟨hU, hm, hz⟩
    rw [bergmanKernel_eq_inner_representer hU hz hz, ← RCLike.re_eq_complex_re,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]; exact sq_nonneg _
  · have hc : ¬(IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ z ∈ U) := fun h' ↦
      h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [bergmanKernel_def]; split_ifs; simp

/-- For bounded open `U ⊆ E` with `[μ.IsAddHaarMeasure]` and `z ∈ U`,
`0 < (bergmanKernel μ U z z).re`. -/
theorem re_bergmanKernel_self_pos {μ : Measure E} {U : Set E} (hU : IsOpen U) (hbdd :
    Bornology.IsBounded U) [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) : 0 < (bergmanKernel μ U z
    z).re := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simp [hbdd.measure_lt_top]⟩
  let u₁ := BergmanSpace.of (μ := μ) (U := U) (fun _ ↦ (1 : ℂ)) (differentiableOn_const 1)
    (memLp_const 1)
  have hk_ne : bergmanRepresenter μ hU z ≠ 0 := fun h0 ↦ by
    have h1 : inner ℂ (bergmanRepresenter μ hU z) u₁ = 1 := by
      rw [inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem μ hU hz,
        BergmanSpace.representative_of hU _ (differentiableOn_const 1) (memLp_const 1) hz]
    rw [h0, inner_zero_left] at h1; exact zero_ne_one h1
  rw [bergmanKernel_eq_inner_representer hU hz hz, ← RCLike.re_eq_complex_re,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]; exact pow_pos (norm_pos_iff.mpr hk_ne) 2

/-- **Bergman kernel at the origin of a bounded open balanced domain**: if `0 ∈ U` and `U` is
balanced, then `bergmanKernel μ U z 0 = ((μ.real U)⁻¹ : ℂ)` for every `z ∈ U`. -/
theorem bergmanKernel_zero_right {μ : Measure E} {U : Set E} (hU : IsOpen U) (hbdd :
    Bornology.IsBounded U) [μ.IsAddHaarMeasure] (h0 : (0 : E) ∈ U) (hbal : ∀ z ∈ U, ∀ c : ℂ, ‖c‖ ≤
    1 → c • z ∈ U) {z : E} (hz : z ∈ U) : bergmanKernel μ U z 0 = ((μ.real U)⁻¹ : ℂ) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hU_fin : μ U < ⊤ := hbdd.measure_lt_top
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simp [hU_fin]⟩
  have hvol_pos : 0 < μ.real U := ENNReal.toReal_pos (hU.measure_pos μ ⟨0, h0⟩).ne' hU_fin.ne
  refine eq_bergmanKernel_of_reproducing hU h0 (differentiableOn_const _) (memLp_const (μ :=
    μ.restrict U) _) (fun f hf hfm ↦ ?_) z hz; simp only [map_inv₀, conj_ofReal]
  rw [integral_const_mul, integral_balanced_eq_measureReal_smul μ hU hbdd hbal hf (hfm.integrable
    one_le_two), real_smul, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hvol_pos.ne'), one_mul]

/-- Diagonal origin value `bergmanKernel μ U 0 0 = ((μ.real U)⁻¹ : ℂ)` on bounded open balanced
`U`. -/
theorem bergmanKernel_zero_zero {μ : Measure E} {U : Set E} (hU : IsOpen U) (hbdd :
    Bornology.IsBounded U) [μ.IsAddHaarMeasure] (h0 : (0 : E) ∈ U) (hbal : ∀ z ∈ U, ∀ c : ℂ, ‖c‖ ≤
    1 → c • z ∈ U) : bergmanKernel μ U 0 0 = ((μ.real U)⁻¹ : ℂ) :=
  bergmanKernel_zero_right hU hbdd h0 hbal h0
end BergmanKernel

/-! ### Biholomorphic automorphism transformation law -/

private lemma differentiableOn_det_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {φ : E → E} {U : Set E} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (fun x ↦ LinearMap.det (fderiv ℂ φ x).toLinearMap) U := fun x hx ↦ by
  have hc2 : ContDiffAt ℂ 2 φ x := (hφ.contDiffOn_of_finiteDimensional hU).contDiffAt
    (hU.mem_nhds hx)
  exact (((ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := E) (r := 1)).differentiable one_ne_zero
    (fderiv ℂ φ x)).comp x ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero)).differentiableWithinAt

private lemma abs_det_fderiv_real_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E → E} {x : E} (hd : DifferentiableAt ℂ φ x) :
    |(fderiv ℝ φ x).det| = ‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 := by
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars_eq_normSq, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
section Automorphism
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma memLp_pullback_of_biholomorphic {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU
    : IsOpen U) {φ : E → E} (hφ : IsBiholomorphicOn φ U U) {h : E → ℂ} (hh : DifferentiableOn ℂ h
    U) (hm : MemLp h 2 (μ.restrict U)) : MemLp (fun x ↦ h (φ x) * LinearMap.det (fderiv ℂ φ
    x).toLinearMap) 2 (μ.restrict U) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  let P : E → ℂ := fun x ↦ h (φ x) * LinearMap.det (fderiv ℂ φ x).toLinearMap
  have hPm : AEStronglyMeasurable P (μ.restrict U) := ((hh.comp hφd hbij.mapsTo).mul
    (differentiableOn_det_fderiv hU hφd)).continuousOn.aestronglyMeasurable hU.measurableSet
  rw [memLp_two_iff_integrable_sq_norm hPm]
  have hsq_h : IntegrableOn (fun y ↦ ‖h y‖ ^ 2) (φ '' U) μ := by
    rw [hbij.image_eq]; exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hjac := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hU.measurableSet (fun x
    hx ↦ ((hφd.differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
      |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ ‖h y‖ ^ 2)).mp hsq_h
  refine hjac.congr_fun (fun x hx ↦ ?_) hU.measurableSet; dsimp only
  rw [abs_det_fderiv_real_eq_norm_sq (hφd.differentiableAt (hU.mem_nhds hx)), smul_eq_mul]
  simp only [P, norm_mul, mul_pow, mul_comm]

/-- **Bergman kernel transformation law under biholomorphic automorphisms**: for open `U ⊆ E` and
`hφ : IsBiholomorphicOn φ U U`, `K_U(z, w) = K_U(φ z, φ w) * (det dφ_z * conj (det dφ_w))`. -/
theorem bergmanKernel_of_automorphism {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen
    U) {φ : E → E} (hφ : IsBiholomorphicOn φ U U) {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    bergmanKernel μ U z w = bergmanKernel μ U (φ z) (φ w) * (LinearMap.det (fderiv ℂ φ
    z).toLinearMap * conj (LinearMap.det (fderiv ℂ φ w).toLinearMap)) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨ψ, hψ_bihol, hleft, hright⟩ := hφ.exists_symm
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  obtain ⟨hψd, hψbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hψ_bihol
  let J : E → ℂ := fun x ↦ LinearMap.det (fderiv ℂ φ x).toLinearMap
  let Jψ : E → ℂ := fun y ↦ LinearMap.det (fderiv ℂ ψ y).toLinearMap
  have hJ_mul : ∀ x ∈ U, Jψ (φ x) * J x = 1 := fun x hx ↦ by
    let L := fderivEquivOfOpen hU hU hbij.mapsTo hψbij.mapsTo hleft hright hφd hψd hx
    have hcomp : (fderiv ℂ ψ (φ x)).toLinearMap.comp (fderiv ℂ φ x).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ by
        change fderiv ℂ ψ (φ x) (fderiv ℂ φ x v) = v
        rw [← fderivEquivOfOpen_apply hU hU hbij.mapsTo hψbij.mapsTo hleft hright hφd hψd hx, ←
          fderivEquivOfOpen_symm_apply hU hU hbij.mapsTo hψbij.mapsTo hleft hright hφd hψd hx]
        exact L.symm_apply_apply v
    simpa [J, Jψ, LinearMap.det_comp] using congrArg LinearMap.det hcomp
  have hJ_ne : ∀ x ∈ U, J x ≠ 0 := fun x hx h0 ↦ zero_ne_one ((mul_eq_zero_of_right (Jψ (φ x))
    h0).symm.trans (hJ_mul x hx))
  have hφw : φ w ∈ U := hbij.mapsTo hw; let kφw : E → ℂ := fun y ↦ bergmanKernel μ U y (φ w)
  let g : E → ℂ := fun x ↦ kφw (φ x) * (J x * conj (J w))
  have hg_eq : g = fun x ↦ (kφw (φ x) * J x) * conj (J w) := by ext x; ring
  have hgd : DifferentiableOn ℂ g U := hg_eq ▸ (((differentiableOn_bergmanKernel_left (μ := μ) hU
    hφw).comp hφd hbij.mapsTo |>.mul (differentiableOn_det_fderiv hU hφd)).mul_const _)
  have hgm : MemLp g 2 (μ.restrict U) := hg_eq ▸ (memLp_pullback_of_biholomorphic hU hφ
    (differentiableOn_bergmanKernel_left (μ := μ) hU hφw)
    (memLp_bergmanKernel_left (μ := μ) hU hφw)).mul_const _
  refine eq_bergmanKernel_of_reproducing hU hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
  let F : E → ℂ := fun y ↦ f (ψ y) * Jψ y
  have hFd : DifferentiableOn ℂ F U := (hfd.comp hψd hψbij.mapsTo).mul
    (differentiableOn_det_fderiv hU hψd)
  have hrep_F : ∫ y in U, bergmanKernel μ U (φ w) y * F y ∂μ = f w * (J w)⁻¹ := by
    rw [integral_bergmanKernel_mul_eq hU hφw hFd (memLp_pullback_of_biholomorphic hU hψ_bihol hfd
      hfm)]
    dsimp only [F]; rw [hleft hw, eq_inv_of_mul_eq_one_left (hJ_mul w hw)]
  have hchg : ∫ y in U, bergmanKernel μ U (φ w) y * F y ∂μ =
      ∫ x in U, conj (kφw (φ x) * J x) * f x ∂μ := by
    have himg := integral_image_eq_integral_abs_det_fderiv_smul μ hU.measurableSet (fun x hx ↦
      ((hφd.differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
        |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ bergmanKernel μ U (φ w) y * F y)
    rw [hbij.image_eq] at himg; rw [himg]; refine setIntegral_congr_fun hU.measurableSet fun x hx ↦
      ?_
    have hnormJ : ((‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 : ℝ) : ℂ) = conj (J x) * J x :=
      by dsimp only [J]; rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    rw [abs_det_fderiv_real_eq_norm_sq (hφd.differentiableAt (hU.mem_nhds hx)), real_smul, hnormJ,
      bergmanKernel_conj_symm μ U (φ x) (φ w)]
    dsimp only [F, kφw]; rw [hleft hx, eq_inv_of_mul_eq_one_left (hJ_mul x hx), map_mul]
    calc (conj (J x) * J x) * (conj (bergmanKernel μ U (φ x) (φ w)) * (f x * (J x)⁻¹))
        = (conj (bergmanKernel μ U (φ x) (φ w)) * conj (J x)) * f x * (J x * (J x)⁻¹) := by ring
      _ = (conj (bergmanKernel μ U (φ x) (φ w)) * conj (J x)) * f x := by
            rw [mul_inv_cancel₀ (hJ_ne x hx), mul_one]
  have hgoal : ∀ x ∈ U, conj (g x) * f x = J w * (conj (kφw (φ x) * J x) * f x) := fun x _ ↦ by
    simp only [g, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [setIntegral_congr_fun hU.measurableSet hgoal, integral_const_mul, ← hchg, hrep_F, mul_comm (f
    w), ← mul_assoc, mul_inv_cancel₀ (hJ_ne w hw), one_mul]
end Automorphism

/-! ### Product `PiLp 2` Haar measure, product Bergman kernel, potential, and metric -/

/-- Every finite-dimensional complex normed family has a Borel measurable `PiLp` product. -/
instance instBorelSpacePiLpOfFiniteDimensional {ι : Type*} [Countable ι] (p : ℝ≥0∞) {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] [∀
    i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] : BorelSpace (PiLp p E) := by
  have (i : ι) : ProperSpace (E i) := FiniteDimensional.proper ℂ (E i); infer_instance
section ProductBergman
/-- Product measure on `PiLp 2 E` pushing forward `Measure.pi μ` along `(WithLp.equiv 2 _).symm`. -/
noncomputable def piLpMeasure {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) : Measure (PiLp 2 E) :=
  (Measure.pi μ).map (WithLp.equiv 2 (∀ i, E i)).symm

lemma piLpMeasure_def {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] (μ : ∀
    i, Measure (E i)) : piLpMeasure μ = (Measure.pi μ).map (WithLp.equiv 2 (∀ i, E i)).symm :=
  by rfl

/-- When each factor measure `μ i` is an additive Haar measure, so is `piLpMeasure μ`. -/
instance instIsAddHaarMeasurePiLpMeasure {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i,
    NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] [∀
    i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, (μ
    i).IsAddHaarMeasure] : (piLpMeasure μ).IsAddHaarMeasure := by
  have (i : ι) : ProperSpace (E i) := FiniteDimensional.proper ℂ (E i)
  change ((Measure.pi μ).map (PiLp.continuousLinearEquiv 2 ℂ E).symm).IsAddHaarMeasure
  infer_instance

private lemma isOpen_piLp_setOf {ι : Type*} [Finite ι] {E : ι → Type*} [∀ i,
    SeminormedAddCommGroup (E i)] {U : ∀ i, Set (E i)} (hU : ∀ i, IsOpen (U i)) : IsOpen {x : PiLp
    2 E | ∀ i, x i ∈ U i} := by
  have h : {x : PiLp 2 E | ∀ i, x i ∈ U i} = ⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' U i := by ext; simp
  rw [h]; exact isOpen_iInter_of_finite fun i ↦ (hU i).preimage (PiLp.continuous_apply 2 E i)

private lemma bergmanKernel_comp_continuousLinearEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] [MeasurableSpace E₂]
    [BorelSpace E₂] {μ₁ : Measure E₁} {μ₂ : Measure E₂} [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
    (L : E₁ ≃L[ℂ] E₂) (hmp : MeasurePreserving L μ₁ μ₂) {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen
    U₁) (hU₂ : IsOpen U₂) (hmem : ∀ x, x ∈ U₁ ↔ L x ∈ U₂) {z w : E₁} (hz : z ∈ U₁) (hw : w ∈ U₁) :
    bergmanKernel μ₁ U₁ z w = bergmanKernel μ₂ U₂ (L z) (L w) := by
  let e : E₁ ≃ᵐ E₂ := L.toHomeomorph.toMeasurableEquiv
  have hmp_U : MeasurePreserving e (μ₁.restrict U₁) (μ₂.restrict U₂) :=
    measurePreserving_restrict_of_equiv (e := e) hmp hU₂.measurableSet (Set.ext fun x ↦ (hmem
    x).symm)
  have hLw : L w ∈ U₂ := (hmem w).mp hw; let g : E₁ → ℂ := fun x ↦ bergmanKernel μ₂ U₂ (L x) (L w)
  have hgd : DifferentiableOn ℂ g U₁ := (differentiableOn_bergmanKernel_left (μ := μ₂) hU₂
    hLw).comp L.differentiable.differentiableOn fun x hx ↦ (hmem x).mp hx
  have hgm : MemLp g 2 (μ₁.restrict U₁) := (memLp_bergmanKernel_left (μ := μ₂) hU₂
    hLw).comp_measurePreserving hmp_U
  refine eq_bergmanKernel_of_reproducing hU₁ hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
  let f₂ : E₂ → ℂ := fun y ↦ f (L.symm y)
  have hf₂d : DifferentiableOn ℂ f₂ U₂ := hfd.comp L.symm.differentiable.differentiableOn fun y hy
    ↦ (hmem (L.symm y)).mpr (by simpa using hy)
  have hint : ∫ x in U₁, conj (g x) * f x ∂μ₁ = ∫ y in U₂, bergmanKernel μ₂ U₂ (L w) y * f₂ y ∂μ₂ :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g, f₂, e]; rw [← bergmanKernel_conj_symm μ₂ U₂ (L x) (L w),
        Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
        L.symm_apply_apply])).trans
      (hmp_U.integral_comp e.measurableEmbedding (fun y ↦ bergmanKernel μ₂ U₂ (L w) y * f₂ y))
  rw [hint, integral_bergmanKernel_mul_eq hU₂ hLw hf₂d (hfm.comp_measurePreserving hmp_U.symm)]
  simp [f₂]

private lemma bergmanKernel_prodLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [FiniteDimensional ℂ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] [MeasurableSpace E₂] [BorelSpace E₂] (μ₁ :
    Measure E₁) (μ₂ : Measure E₂) [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] {U₁ : Set E₁} {U₂ :
    Set E₂} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {z w : WithLp 2 (E₁ × E₂)} (hz : z.ofLp.1 ∈ U₁ ∧
    z.ofLp.2 ∈ U₂) (hw : w.ofLp.1 ∈ U₁ ∧ w.ofLp.2 ∈ U₂) : bergmanKernel ((μ₁.prod μ₂).map
    (WithLp.equiv 2 (E₁ × E₂)).symm) {p : WithLp 2 (E₁ × E₂) | p.ofLp.1 ∈ U₁ ∧ p.ofLp.2 ∈ U₂} z w =
    bergmanKernel μ₁ U₁ z.ofLp.1 w.ofLp.1 * bergmanKernel μ₂ U₂ z.ofLp.2 w.ofLp.2 := by
  have : ProperSpace E₁ := FiniteDimensional.proper ℂ E₁
  have : ProperSpace E₂ := FiniteDimensional.proper ℂ E₂
  let P := WithLp 2 (E₁ × E₂); let eM : (E₁ × E₂) ≃ᵐ P := MeasurableEquiv.toLp 2 (E₁ × E₂)
  let eL : P ≃L[ℂ] E₁ × E₂ := (WithLp.linearEquiv 2 ℂ (E₁ × E₂)).toContinuousLinearEquiv
  let ν : Measure P := (μ₁.prod μ₂).map (WithLp.equiv 2 (E₁ × E₂)).symm
  have : ν.IsAddHaarMeasure := by change ((μ₁.prod μ₂).map eL.symm).IsAddHaarMeasure; infer_instance
  let W : Set P := {p : P | p.ofLp.1 ∈ U₁ ∧ p.ofLp.2 ∈ U₂}
  have hW : IsOpen W := (hU₁.prod hU₂).preimage eL.continuous
  have hmp_W : MeasurePreserving eM ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) (ν.restrict W) := by
    rw [Measure.prod_restrict]
    exact measurePreserving_restrict_of_equiv (e := eM) ⟨eM.measurable, rfl⟩ hW.measurableSet rfl
  let g₁ : E₁ → ℂ := fun x₁ ↦ bergmanKernel μ₁ U₁ x₁ w.ofLp.1
  let g₂ : E₂ → ℂ := fun x₂ ↦ bergmanKernel μ₂ U₂ x₂ w.ofLp.2
  let g : P → ℂ := fun p ↦ g₁ p.ofLp.1 * g₂ p.ofLp.2
  have hg₁d := differentiableOn_bergmanKernel_left (μ := μ₁) hU₁ hw.1
  have hg₂d := differentiableOn_bergmanKernel_left (μ := μ₂) hU₂ hw.2
  have hg₁m := memLp_bergmanKernel_left (μ := μ₁) hU₁ hw.1
  have hg₂m := memLp_bergmanKernel_left (μ := μ₂) hU₂ hw.2
  have hfst := ((ContinuousLinearMap.fst ℂ E₁ E₂).comp eL.toContinuousLinearMap).differentiable
  have hsnd := ((ContinuousLinearMap.snd ℂ E₁ E₂).comp eL.toContinuousLinearMap).differentiable
  have hgd : DifferentiableOn ℂ g W := (hg₁d.comp (s := W) hfst.differentiableOn fun p hp ↦
    hp.1).mul (hg₂d.comp (s := W) hsnd.differentiableOn fun p hp ↦ hp.2)
  have hgm_prod : MemLp (fun q : E₁ × E₂ ↦ g₁ q.1 * g₂ q.2) 2
      ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) := by
    have hmeas : AEStronglyMeasurable (fun q : E₁ × E₂ ↦ g₁ q.1 * g₂ q.2)
        ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) := by
      rw [Measure.prod_restrict]
      exact ((hg₁d.continuousOn.comp (s := U₁ ×ˢ U₂) continuous_fst.continuousOn fun q hq ↦
        hq.1).mul (hg₂d.continuousOn.comp (s := U₁ ×ˢ U₂) continuous_snd.continuousOn fun q hq ↦
        hq.2)).aestronglyMeasurable (hU₁.measurableSet.prod hU₂.measurableSet)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hsq : (fun q : E₁ × E₂ ↦ ‖g₁ q.1 * g₂ q.2‖ ^ 2) =
        fun q ↦ ‖g₁ q.1‖ ^ 2 * ‖g₂ q.2‖ ^ 2 := by ext q; rw [norm_mul, mul_pow]
    rw [hsq]; exact ((memLp_two_iff_integrable_sq_norm hg₁m.aestronglyMeasurable).mp hg₁m).mul_prod
      ((memLp_two_iff_integrable_sq_norm hg₂m.aestronglyMeasurable).mp hg₂m)
  refine eq_bergmanKernel_of_reproducing hW hw hgd (hgm_prod.comp_measurePreserving hmp_W.symm)
    (fun f hfd hfm ↦ ?_) z hz
  let F : E₁ × E₂ → ℂ := fun q ↦ f (WithLp.toLp 2 q); have hFd : DifferentiableOn ℂ F (U₁ ×ˢ U₂) :=
    hfd.comp (s := U₁ ×ˢ U₂) eL.symm.differentiable.differentiableOn fun q hq ↦ hq
  have hFm : MemLp F 2 ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) := hfm.comp_measurePreserving hmp_W
  have hF_sq : Integrable (fun q ↦ ‖F q‖ ^ 2) ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) :=
    (memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).mp hFm
  have hslice_d1 {x₁ : E₁} (hx₁ : x₁ ∈ U₁) : DifferentiableOn ℂ (fun x₂ ↦ F (x₁, x₂)) U₂ := fun x₂
    hx₂ ↦ (DifferentiableAt.comp (g := F) x₂ (hFd.differentiableAt ((hU₁.prod hU₂).mem_nhds ⟨hx₁,
    hx₂⟩)) ((differentiableAt_const x₁).prodMk differentiableAt_id)).differentiableWithinAt
  have hslice_d2 : DifferentiableOn ℂ (fun x₁ ↦ F (x₁, w.ofLp.2)) U₁ := fun x₁ hx₁ ↦
    (DifferentiableAt.comp (g := F) x₁ (hFd.differentiableAt ((hU₁.prod hU₂).mem_nhds ⟨hx₁, hw.2⟩))
    (differentiableAt_id.prodMk (differentiableAt_const w.ofLp.2))).differentiableWithinAt
  have hae_slice : ∀ᵐ x₁ ∂(μ₁.restrict U₁),
      x₁ ∈ U₁ ∧ MemLp (fun x₂ ↦ F (x₁, x₂)) 2 (μ₂.restrict U₂) := by
    filter_upwards [ae_restrict_mem hU₁.measurableSet, hF_sq.prod_right_ae] with x₁ hx₁ hsq₂
    exact ⟨hx₁, (memLp_two_iff_integrable_sq_norm ((hslice_d1
      hx₁).continuousOn.aestronglyMeasurable hU₂.measurableSet)).mpr hsq₂⟩
  have hslice_w₂_m : MemLp (fun x₁ ↦ F (x₁, w.ofLp.2)) 2 (μ₁.restrict U₁) := by
    have hm₁ : AEStronglyMeasurable (fun x₁ ↦ F (x₁, w.ofLp.2)) (μ₁.restrict U₁) :=
      hslice_d2.continuousOn.aestronglyMeasurable hU₁.measurableSet
    rw [memLp_two_iff_integrable_sq_norm hm₁]
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU₂.mem_nhds hw.2)
    let C : ℝ := (μ₂.real (ball (0 : E₂) r))⁻¹ * ((μ₂ (ball (0 : E₂) r)) ^ (1 / 2 : ℝ)).toReal
    refine ((hF_sq.integral_prod_left).const_mul (C ^ 2)).mono' (hm₁.norm.pow 2) ?_
    filter_upwards [hae_slice] with x₁ ⟨hx₁, hm₂⟩
    have hpt := norm_le_ball_Lp_norm (hslice_d1 hx₁) hm₂.coeFn_toLp hr hcb
    have hnorm_sq : ‖hm₂.toLp (fun x₂ ↦ F (x₁, x₂))‖ ^ 2 =
        ∫ x₂, ‖F (x₁, x₂)‖ ^ 2 ∂(μ₂.restrict U₂) := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (hm₂.coeFn_toLp.mono fun x₂ hx₂ ↦ by
        dsimp only; rw [hx₂, ← norm_sq_eq_re_inner (𝕜 := ℂ)])
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hnorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
  have hprod_int : Integrable (fun q : E₁ × E₂ ↦ conj (g₁ q.1 * g₂ q.2) * F q)
      ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) :=
    (L2.integrable_inner (hgm_prod.toLp _) (hFm.toLp F)).congr (by
      filter_upwards [hgm_prod.coeFn_toLp, hFm.coeFn_toLp] with q h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm])
  calc ∫ p in W, conj (g p) * f p ∂ν
      = ∫ q, conj (g₁ q.1 * g₂ q.2) * F q ∂((μ₁.restrict U₁).prod (μ₂.restrict U₂)) :=
          (hmp_W.integral_comp eM.measurableEmbedding (fun p ↦ conj (g p) * f p)).symm
    _ = ∫ x₁, (∫ x₂, conj (g₁ x₁) * (conj (g₂ x₂) * F (x₁, x₂))
          ∂(μ₂.restrict U₂)) ∂(μ₁.restrict U₁) := by
          rw [integral_prod _ hprod_int]; exact integral_congr_ae (Eventually.of_forall fun _ ↦
            integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [map_mul, mul_assoc]))
    _ = ∫ x₁ in U₁, conj (g₁ x₁) * F (x₁, w.ofLp.2) ∂μ₁ := by
          refine integral_congr_ae (hae_slice.mono fun x₁ ⟨hx₁, hm₂⟩ ↦ ?_)
          dsimp only; rw [integral_const_mul]; congr 1
          have hg₂ : ∀ x₂ ∈ U₂, conj (g₂ x₂) * F (x₁, x₂) =
              bergmanKernel μ₂ U₂ w.ofLp.2 x₂ * F (x₁, x₂) :=
            fun _ _ ↦ by dsimp only [g₂]; rw [← bergmanKernel_conj_symm]
          rw [setIntegral_congr_fun hU₂.measurableSet hg₂]
          exact integral_bergmanKernel_mul_eq hU₂ hw.2 (hslice_d1 hx₁) hm₂
    _ = f w := by
          have hg₁ : ∀ x₁ ∈ U₁, conj (g₁ x₁) * F (x₁, w.ofLp.2) =
              bergmanKernel μ₁ U₁ w.ofLp.1 x₁ * F (x₁, w.ofLp.2) :=
            fun _ _ ↦ by dsimp only [g₁]; rw [← bergmanKernel_conj_symm]
          rw [setIntegral_congr_fun hU₁.measurableSet hg₁]
          exact integral_bergmanKernel_mul_eq hU₁ hw.1 hslice_d2 hslice_w₂_m

private lemma bergmanKernel_piLp_fin :
    ∀ (n : ℕ) {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)]
      [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
      (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure] {U : ∀ i, Set (E i)},
      (∀ i, IsOpen (U i)) → ∀ {z w : PiLp 2 E}, (∀ i, z i ∈ U i) → (∀ i, w i ∈ U i) →
      bergmanKernel (piLpMeasure μ) {x : PiLp 2 E | ∀ i, x i ∈ U i} z w =
        ∏ i, bergmanKernel (μ i) (U i) (z i) (w i)
  | 0, E, _, _, _, _, _, μ, _, U, _, z, w, _, _ => by
      have hset : {x : PiLp 2 E | ∀ i : Fin 0, x i ∈ U i} = (univ : Set (PiLp 2 E)) := by ext; simp
      have huniv : (univ : Set (PiLp 2 E)) = ball (0 : PiLp 2 E) 1 := by
        ext x; simp [Subsingleton.elim x 0]
      have hvol : (piLpMeasure μ).real (univ : Set (PiLp 2 E)) = 1 := by
        rw [measureReal_def, piLpMeasure_def]
        change ((Measure.pi μ).map (MeasurableEquiv.toLp 2 (∀ i : Fin 0, E i)) univ).toReal = 1
        rw [(MeasurableEquiv.toLp 2 (∀ i : Fin 0, E i)).map_apply univ, preimage_univ,
          Measure.pi_of_empty]; simp
      rw [hset, Subsingleton.elim z 0, Subsingleton.elim w 0, bergmanKernel_zero_zero isOpen_univ
        (huniv ▸ isBounded_ball) (mem_univ 0) (fun _ _ _ _ ↦ mem_univ _), hvol]; simp
  | n + 1, E, _, _, _, _, _, μ, _, U, hU, z, w, hz, hw => by
      have (i : Fin (n + 1)) : ProperSpace (E i) := FiniteDimensional.proper ℂ (E i)
      let E' : Fin n → Type _ := fun j ↦ E (Fin.succ j)
      let μ' : ∀ j, Measure (E' j) := fun j ↦ μ (Fin.succ j)
      let U' : ∀ j, Set (E' j) := fun j ↦ U (Fin.succ j)
      have : ProperSpace (PiLp 2 E') := FiniteDimensional.proper ℂ (PiLp 2 E')
      let L : PiLp 2 E ≃L[ℂ] WithLp 2 (E 0 × PiLp 2 E') := (PiLp.continuousLinearEquiv 2 ℂ E).trans
        <| (Fin.consEquivL ℂ E).symm.trans <| ((ContinuousLinearEquiv.refl ℂ (E 0)).prodCongr
        (PiLp.continuousLinearEquiv 2 ℂ E').symm).trans (WithLp.linearEquiv 2 ℂ (E 0 × PiLp 2
        E')).toContinuousLinearEquiv.symm
      let νProd : Measure (WithLp 2 (E 0 × PiLp 2 E')) := ((μ 0).prod (piLpMeasure μ')).map
        (WithLp.equiv 2 (E 0 × PiLp 2 E')).symm
      have : νProd.IsAddHaarMeasure := by
        change (((μ 0).prod (piLpMeasure μ')).map (WithLp.linearEquiv 2 ℂ (E 0 × PiLp 2
          E')).toContinuousLinearEquiv.symm).IsAddHaarMeasure; infer_instance
      have hmp : MeasurePreserving L (piLpMeasure μ) νProd := by
        let eOut : (E 0 × (∀ j, E' j)) ≃ᵐ WithLp 2 (E 0 × PiLp 2 E') := ((MeasurableEquiv.refl (E
          0)).prodCongr (MeasurableEquiv.toLp 2 (∀ j, E' j))).trans (MeasurableEquiv.toLp 2 (E 0 ×
          PiLp 2 E'))
        have hmp_out : MeasurePreserving eOut ((μ 0).prod (Measure.pi μ')) νProd :=
          ((MeasurePreserving.id (μ 0)).prod ⟨WithLp.measurable_toLp 2 _, rfl⟩).trans
          ⟨WithLp.measurable_toLp 2 _, rfl⟩
        have hL_eq : (L : PiLp 2 E → WithLp 2 (E 0 × PiLp 2 E')) = eOut ∘
            MeasurableEquiv.piFinSuccAbove E 0 ∘ (MeasurableEquiv.toLp 2 (∀ i, E i)).symm := by
          ext x; apply (WithLp.equiv 2 _).injective; ext1 <;> [rfl; (ext j; rfl)]
        rw [hL_eq]; exact hmp_out.comp ((measurePreserving_piFinSuccAbove μ 0).comp
          (MeasurePreserving.symm (MeasurableEquiv.toLp 2 (∀ i, E i))
            ⟨WithLp.measurable_toLp 2 _, rfl⟩))
      have hU'_prod : IsOpen {y : PiLp 2 E' | ∀ j, y j ∈ U' j} := isOpen_piLp_setOf fun j ↦ hU
        (Fin.succ j)
      have hW_open : IsOpen {p : WithLp 2 (E 0 × PiLp 2 E') | p.ofLp.1 ∈ U 0 ∧ p.ofLp.2 ∈ {y : PiLp
        2 E' | ∀ j, y j ∈ U' j}} := ((hU 0).prod hU'_prod).preimage (WithLp.linearEquiv 2 ℂ (E 0 ×
        PiLp 2 E')).toContinuousLinearEquiv.continuous
      have hmem : ∀ x : PiLp 2 E, (x ∈ {x : PiLp 2 E | ∀ i, x i ∈ U i}) ↔
          L x ∈ {p : WithLp 2 (E 0 × PiLp 2 E') |
            p.ofLp.1 ∈ U 0 ∧ p.ofLp.2 ∈ {y : PiLp 2 E' | ∀ j, y j ∈ U' j}} := fun x ↦ by
        simp only [mem_ofPred_eq, Fin.forall_fin_succ]; rfl
      rw [bergmanKernel_comp_continuousLinearEquiv L hmp (isOpen_piLp_setOf hU) hW_open hmem hz hw,
        bergmanKernel_prodLp (μ 0) (piLpMeasure μ') (hU 0) hU'_prod
          ((hmem z).mp hz) ((hmem w).mp hw),
        bergmanKernel_piLp_fin n μ' (fun j ↦ hU (Fin.succ j))
          (fun j ↦ hz (Fin.succ j)) (fun j ↦ hw (Fin.succ j)), Fin.prod_univ_succ]; rfl

/-- **Multiplicativity of product Bergman kernels**: on a finite `L²` product `PiLp 2 E` of open
domains `U i ⊆ E i` equipped with `piLpMeasure μ`, the Bergman kernel factors as `∏ i,
bergmanKernel (μ i) (U i) (z i) (w i)` for all `z, w ∈ {x : PiLp 2 E | ∀ i, x i ∈ U i}`. -/
theorem bergmanKernel_piLp {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure] {U : ∀ i, Set (E
    i)} (hU : ∀ i, IsOpen (U i)) {z w : PiLp 2 E} (hz : ∀ i, z i ∈ U i) (hw : ∀ i, w i ∈ U i) :
    bergmanKernel (piLpMeasure μ) {x : PiLp 2 E | ∀ i, x i ∈ U i} z w = ∏ i, bergmanKernel (μ i) (U
    i) (z i) (w i) := by
  have (i : ι) : ProperSpace (E i) := FiniteDimensional.proper ℂ (E i)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E' : Fin (Fintype.card ι) → Type _ := fun j ↦ E (e j)
  let μ' : ∀ j, Measure (E' j) := fun j ↦ μ (e j); let U' : ∀ j, Set (E' j) := fun j ↦ U (e j)
  let L : PiLp 2 E' ≃L[ℂ] PiLp 2 E := (PiLp.continuousLinearEquiv 2 ℂ E').trans <|
    (ContinuousLinearEquiv.piCongrLeft (R := ℂ) E e).trans (PiLp.continuousLinearEquiv 2 ℂ E).symm
  have hmp_symm : MeasurePreserving L.symm (piLpMeasure μ) (piLpMeasure μ') := by
    have htoLp : MeasurePreserving (MeasurableEquiv.toLp 2 (∀ j, E' j)) (Measure.pi μ')
      (piLpMeasure μ') := ⟨WithLp.measurable_toLp 2 _, rfl⟩
    have hfromLp : MeasurePreserving (MeasurableEquiv.toLp 2 (∀ i, E i)).symm (piLpMeasure μ)
      (Measure.pi μ) := MeasurePreserving.symm (MeasurableEquiv.toLp 2 (∀ i, E i))
      ⟨WithLp.measurable_toLp 2 _, rfl⟩
    have hL_eq : (L.symm : PiLp 2 E → PiLp 2 E') = MeasurableEquiv.toLp 2 (∀ j, E' j) ∘
      (MeasurableEquiv.piCongrLeft E e).symm ∘ (MeasurableEquiv.toLp 2 (∀ i, E i)).symm := rfl
    rw [hL_eq]; exact htoLp.comp (((measurePreserving_piCongrLeft μ e).symm).comp hfromLp)
  have hmem : ∀ x : PiLp 2 E, x ∈ {x : PiLp 2 E | ∀ i, x i ∈ U i} ↔
      L.symm x ∈ {y : PiLp 2 E' | ∀ j, y j ∈ U' j} := fun x ↦
    ⟨fun hx j ↦ hx (e j), fun hx i ↦ by obtain ⟨j, rfl⟩ := e.surjective i; exact hx j⟩
  rw [bergmanKernel_comp_continuousLinearEquiv L.symm hmp_symm (isOpen_piLp_setOf hU)
    (isOpen_piLp_setOf fun j ↦ hU (e j)) hmem hz hw, bergmanKernel_piLp_fin (Fintype.card ι) μ'
    (fun j ↦ hU (e j)) (fun j ↦ hz (e j)) (fun j ↦ hw (e j))]
  exact e.prod_comp fun i ↦ bergmanKernel (μ i) (U i) (z i) (w i)
end ProductBergman
section PotentialAndMetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Real Kähler potential `log Re K_U(z, z)` of the Bergman metric on `(E, μ, U)`. -/
noncomputable def bergmanPotential (μ : Measure E) (U : Set E) (z : E) : ℝ :=
  Real.log (bergmanKernel μ U z z).re

lemma bergmanPotential_def (μ : Measure E) (U : Set E) (z : E) : bergmanPotential μ U z = Real.log
    (bergmanKernel μ U z z).re := by rfl

/-- Hermitian Bergman metric `L(log Re K_U(·, ·))` on `(E, μ, U)` defined via `TauCeti.leviForm`. -/
noncomputable def bergmanMetric (μ : Measure E) (U : Set E) : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  TauCeti.leviForm (bergmanPotential μ U)

lemma bergmanMetric_def (μ : Measure E) (U : Set E) : bergmanMetric μ U = TauCeti.leviForm
    (bergmanPotential μ U) := by rfl

@[simp, grind =] theorem bergmanMetric_apply (μ : Measure E) (U : Set E) (z : E) : bergmanMetric μ
    U z = TauCeti.leviForm (bergmanPotential μ U) z := by rfl
end PotentialAndMetric
end Complex
