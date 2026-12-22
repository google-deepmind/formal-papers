module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Friedrichs Commutator Lemma for $W^{1, 1}_{\mathrm{loc}}$ Vector Fields

Spatial mollifiers, $L^1_{\mathrm{loc}}$ difference-quotient estimates, and the Friedrichs
commutator convergence lemma in $L^1_{\mathrm{loc}}$ for $W^{1, 1}_{\mathrm{loc}}$ vector fields
and $L^\infty$ scalar functions over a finite-dimensional real inner product space $E$ with
additive Haar measure $\mu$ (DiPerna–Lions 1989).

## Main declarations

- `MeasureTheory.mollifierBump`: standard radial smooth bump of inner radius $\varepsilon / 2$ and
  outer radius $\varepsilon$ centred at $0$.
- `MeasureTheory.mollifierBump_normed_apply_eq`, `MeasureTheory.mollifierBump_normed_neg`,
  `MeasureTheory.gradient_mollifierBump_normed_apply_eq`,
  `MeasureTheory.gradient_mollifierBump_normed_neg`: scaling and symmetry identities for the
  normalized mollifier kernel and its gradient.
- `MeasureTheory.integral_inner_clm_gradient_mollifier`: integration by parts
  $\int_E \langle A y, \nabla \rho(y) \rangle\, d\mu(y) = -\mathrm{tr}(A)$ for linear maps $A$.
- `MeasureTheory.friedrichsCommutator`, `MeasureTheory.friedrichsCommutator_eq_rescaled`:
  the Friedrichs commutator $R_\varepsilon(b, Db, u)$ and its unit-ball rescaling.
- `MeasureTheory.setLIntegral_norm_diffQuot_le_of_hasWeakFDerivOn`: uniform $L^1(K)$
  difference-quotient bound for $W^{1, 1}_{\mathrm{loc}}$ vector fields.
- `MeasureTheory.commutatorConst`, `MeasureTheory.setLIntegral_enorm_friedrichsCommutator_le`:
  uniform $L^1(K)$ commutator bound controlled by $\|u\|_\infty \|Db\|_{L^1(K_1)}$.
- `MeasureTheory.mollifierScale`, `MeasureTheory.tendsto_setLIntegral_friedrichsCommutator`:
  spatial $L^1(K)$ convergence $R_{\varepsilon_n}(b, Db, u) \to 0$ as
  $\varepsilon_n = (n + 1)^{-1} \to 0^+$.
- `MeasureTheory.aestronglyMeasurable_friedrichsCommutator_spacetime`,
  `MeasureTheory.integrableOn_friedrichsCommutator_spacetime`,
  `MeasureTheory.tendsto_integral_norm_friedrichsCommutator_spacetime`: spacetime
  $L^1((0, T) \times K)$ measurability, integrability, and convergence of the commutator to $0$.
-/

@[expose] public section

open Filter Set TopologicalSpace Metric
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace Topology

namespace MeasureTheory

section MollifierDef

variable {E : Type*} [Zero E]

/-- Standard smooth radial bump centred at `0` with inner radius `ε / 2` and outer radius `ε`. -/
noncomputable def mollifierBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Inner radius of `mollifierBump ε hε` is `ε / 2`. -/
@[simp]
theorem mollifierBump_rIn (ε : ℝ) (hε : 0 < ε) :
    (mollifierBump (E := E) ε hε).rIn = ε / 2 := rfl

/-- Outer radius of `mollifierBump ε hε` is `ε`. -/
@[simp]
theorem mollifierBump_rOut (ε : ℝ) (hε : 0 < ε) :
    (mollifierBump (E := E) ε hε).rOut = ε := rfl

end MollifierDef

section MollifierInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaling identity `mollifierBump ε hε x = mollifierBump 1 _ (ε⁻¹ • x)`. -/
theorem mollifierBump_apply_eq (ε : ℝ) (hε : 0 < ε) (x : E) :
    (mollifierBump (E := E) ε hε) x =
      (mollifierBump (E := E) 1 zero_lt_one) (ε⁻¹ • x) := by
  have hratio : ε / (ε / 2) = (1 : ℝ) / ((1 : ℝ) / 2) := by field_simp
  have hscale : (ε / 2)⁻¹ • x = ((1 : ℝ) / 2)⁻¹ • (ε⁻¹ • x) := by
    rw [smul_smul]; congr 1; field_simp
  simp only [ContDiffBump.apply, sub_zero, mollifierBump_rIn, mollifierBump_rOut, hratio, hscale]

/-- Evenness of the normalized radial mollifier `(mollifierBump ε hε).normed μ`. -/
theorem mollifierBump_normed_neg [MeasurableSpace E] {μ : Measure E}
    (ε : ℝ) (hε : 0 < ε) (x : E) :
    (mollifierBump ε hε).normed μ (-x) = (mollifierBump ε hε).normed μ x := by
  simp only [ContDiffBump.normed_def, ContDiffBump.neg]

end MollifierInnerProduct

section MollifierSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Scaling identity for the Haar-normalized mollifier `(mollifierBump ε hε).normed μ`. -/
theorem mollifierBump_normed_apply_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) (x : E) :
    (mollifierBump ε hε).normed μ x =
      (ε ^ Module.finrank ℝ E)⁻¹ * (mollifierBump 1 zero_lt_one).normed μ (ε⁻¹ • x) := by
  set d := Module.finrank ℝ E
  have hI : ∫ t, (mollifierBump (E := E) ε hε) t ∂μ =
      ε ^ d * ∫ s, (mollifierBump (E := E) 1 zero_lt_one) s ∂μ := by
    simp_rw [mollifierBump_apply_eq ε hε]
    rw [Measure.integral_comp_smul_of_nonneg μ _ ε⁻¹ (hR := inv_nonneg.mpr hε.le), smul_eq_mul,
      inv_pow, inv_inv]
  have hI0 : ∫ s, (mollifierBump (E := E) 1 zero_lt_one) s ∂μ ≠ 0 :=
    (ContDiffBump.integral_pos _).ne'
  have hεd : ε ^ d ≠ 0 := pow_ne_zero d hε.ne'
  simp only [ContDiffBump.normed_def]; rw [hI, mollifierBump_apply_eq ε hε]; field_simp

/-- Scaling identity for the gradient of `(mollifierBump ε hε).normed μ`. -/
theorem gradient_mollifierBump_normed_apply_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) (x : E) :
    ∇ ((mollifierBump ε hε).normed μ) x =
      (ε ^ (Module.finrank ℝ E + 1))⁻¹ •
        ∇ ((mollifierBump 1 zero_lt_one).normed μ) (ε⁻¹ • x) := by
  set ρ₁ := (mollifierBump (E := E) 1 zero_lt_one).normed μ; set d := Module.finrank ℝ E
  have hfun : (mollifierBump ε hε).normed μ = fun y ↦ (ε ^ d)⁻¹ * ρ₁ (ε⁻¹ • y) :=
    funext (mollifierBump_normed_apply_eq ε hε)
  have hdiff : HasFDerivAt ρ₁ (fderiv ℝ ρ₁ (ε⁻¹ • x)) (ε⁻¹ • x) :=
    (((mollifierBump 1 zero_lt_one).contDiff_normed (n := 1)).differentiable one_ne_zero
      _).hasFDerivAt
  have hsmul : HasFDerivAt (fun y : E ↦ ε⁻¹ • y) (ε⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul ε⁻¹
  have hcomp : HasFDerivAt (fun y : E ↦ (ε ^ d)⁻¹ * ρ₁ (ε⁻¹ • y))
      ((ε ^ d)⁻¹ • ((fderiv ℝ ρ₁ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E))) x :=
    (hdiff.comp x hsmul).const_mul (ε ^ d)⁻¹
  rw [hfun, gradient, hcomp.fderiv]
  have hclm : ((ε ^ d)⁻¹ • ((fderiv ℝ ρ₁ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E))) =
      (ε ^ (d + 1))⁻¹ • fderiv ℝ ρ₁ (ε⁻¹ • x) := by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, pow_succ, mul_inv]; ring
  rw [hclm, map_smul, gradient]

omit [BorelSpace E] in
/-- Oddness of the gradient of the normalized radial mollifier `(mollifierBump ε hε).normed μ`. -/
theorem gradient_mollifierBump_normed_neg {μ : Measure E}
    (ε : ℝ) (hε : 0 < ε) (x : E) :
    ∇ ((mollifierBump ε hε).normed μ) (-x) = -∇ ((mollifierBump ε hε).normed μ) x := by
  set ρ := (mollifierBump (E := E) ε hε).normed μ
  have hfun : (fun y ↦ ρ (-y)) = ρ := funext (mollifierBump_normed_neg ε hε)
  have hdiff : HasFDerivAt ρ (fderiv ℝ ρ (-x)) (-x) :=
    (((mollifierBump ε hε).contDiff_normed (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : E ↦ ρ (-y))
      ((fderiv ℝ ρ (-x)).comp (-ContinuousLinearMap.id ℝ E)) x :=
    hdiff.comp x (hasFDerivAt_id x).neg
  have hfd : fderiv ℝ ρ x = -(fderiv ℝ ρ (-x)) := by
    have h1 := hcomp.fderiv; rw [hfun] at h1
    ext v; simpa [ContinuousLinearMap.comp_apply] using congrArg (· v) h1
  have hfd' : fderiv ℝ ρ (-x) = -(fderiv ℝ ρ x) := by rw [hfd, neg_neg]
  rw [gradient, hfd', map_neg, gradient]

omit [BorelSpace E] in
/-- Continuity of the gradient of `(mollifierBump ε hε).normed μ`. -/
theorem continuous_gradient_mollifierBump_normed {μ : Measure E}
    (ε : ℝ) (hε : 0 < ε) : Continuous (∇ ((mollifierBump ε hε).normed μ)) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (((mollifierBump ε hε).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero)

/-- The topological support of `∇ ((mollifierBump ε hε).normed μ)` lies in `closedBall 0 ε`. -/
theorem tsupport_gradient_mollifierBump_normed_subset {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) :
    tsupport (∇ ((mollifierBump ε hε).normed μ)) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  have hts := (mollifierBump (E := E) ε hε).tsupport_normed_eq (μ := μ)
  rw [mollifierBump_rOut] at hts; rw [← hts]
  exact tsupport_fderiv_subset ℝ (subset_tsupport _ fun h0 ↦ hx (by simp [gradient, h0]))

/-- Compact support of `∇ ((mollifierBump ε hε).normed μ)`. -/
theorem hasCompactSupport_gradient_mollifierBump_normed {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (∇ ((mollifierBump ε hε).normed μ)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    ((subset_tsupport _).trans (tsupport_gradient_mollifierBump_normed_subset ε hε))

private lemma mollifierBump_normed_eq_zero_of_notMem_closedBall {μ : Measure E} [μ.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ∉ closedBall (0 : E) ε) :
    (mollifierBump ε hε).normed μ w = 0 ∧ ∇ ((mollifierBump ε hε).normed μ) w = 0 := by
  have hts : tsupport ((mollifierBump (E := E) ε hε).normed μ) = closedBall 0 ε := by
    simpa using (mollifierBump (E := E) ε hε).tsupport_normed_eq (μ := μ)
  exact ⟨image_eq_zero_of_notMem_tsupport (hts ▸ hw),
    image_eq_zero_of_notMem_tsupport fun h ↦
      hw (tsupport_gradient_mollifierBump_normed_subset ε hε h)⟩

/-- Integration by parts for a linear map `A : E →L[ℝ] E` against a normalized smooth bump:
`∫ ⟪A y, ∇ (φ.normed μ) y⟫ dμ = -tr(A)`. -/
theorem integral_inner_clm_gradient_mollifier {μ : Measure E} [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : E)) (A : E →L[ℝ] E) :
    ∫ y, ⟪A y, ∇ (φ.normed μ) y⟫_ℝ ∂μ = -LinearMap.trace ℝ E A := by
  have hwf : TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun y ↦ A y) (fun _ ↦ A) := by
    have hfd : EqOn (fderiv ℝ (fun z ↦ A z)) (fun _ ↦ A) ((⊤ : Opens E) : Set E) :=
      fun _ _ ↦ A.fderiv
    have hloc : LocallyIntegrableOn (fderiv ℝ (fun z ↦ A z)) ((⊤ : Opens E) : Set E) μ :=
      (locallyIntegrableOn_congr (ae_of_all _ fun y ↦ hfd trivial)).mpr
        ((locallyIntegrable_const A).locallyIntegrableOn _)
    exact (TauCeti.hasWeakFDerivOn_of_differentiableOn hloc
      (fun y _ ↦ A.differentiableAt)).congr_ae_deriv (ae_of_all _ fun y ↦ hfd trivial)
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨φ.normed μ, φ.contDiff_normed, φ.hasCompactSupport_normed, fun _ _ ↦ trivial⟩
  have hdiv := hwf.integral_inner_gradient_eq_neg_integral_smul_trace ψ
  have hval : ∫ x, (ψ : E → ℝ) x • LinearMap.trace ℝ E A ∂μ = LinearMap.trace ℝ E A := by
    change ∫ x, φ.normed μ x • LinearMap.trace ℝ E A ∂μ = _
    rw [integral_smul_const, φ.integral_normed, one_smul]
  rw [hval] at hdiv; convert hdiv using 1; congr 1; ext y; exact real_inner_comm _ _

end MollifierSetup

section CommutatorDefinition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Friedrichs commutator
`R_ε(b, Db, u)(x) = ∫ u(y) (⟪b(x) - b(y), ∇ρ_ε(x - y)⟫ + tr(Db(y)) ρ_ε(x - y)) dμ(y)`. -/
noncomputable def friedrichsCommutator (μ : Measure E) (ε : ℝ) (hε : 0 < ε)
    (b : E → E) (Db : E → E →L[ℝ] E) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, u y * (⟪b x - b y, ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ +
    LinearMap.trace ℝ E (Db y) * (mollifierBump ε hε).normed μ (x - y)) ∂μ

/-- Rescaled unit-ball representation of `friedrichsCommutator` obtained via `y = x - ε • w`. -/
theorem friedrichsCommutator_eq_rescaled {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) (b : E → E) (Db : E → E →L[ℝ] E) (u : E → ℝ) (x : E) :
    friedrichsCommutator μ ε hε b Db u x =
      ∫ w, u (x - ε • w) *
        (⟪ε⁻¹ • (b x - b (x - ε • w)),
            ∇ ((mollifierBump 1 zero_lt_one).normed μ) w⟫_ℝ +
          LinearMap.trace ℝ E (Db (x - ε • w)) *
            (mollifierBump 1 zero_lt_one).normed μ w) ∂μ := by
  set d := Module.finrank ℝ E
  have hεd : ε ^ d ≠ 0 := pow_ne_zero d hε.ne'
  rw [friedrichsCommutator, ← integral_sub_left_eq_self _ μ x]
  simp_rw [sub_sub_cancel]
  set F : E → ℝ := fun w ↦
    u (x - ε • w) *
      (⟪ε⁻¹ • (b x - b (x - ε • w)),
          ∇ ((mollifierBump 1 zero_lt_one).normed μ) w⟫_ℝ +
        LinearMap.trace ℝ E (Db (x - ε • w)) *
          (mollifierBump 1 zero_lt_one).normed μ w)
  have hpt : ∀ z : E,
      u (x - z) * (⟪b x - b (x - z), ∇ ((mollifierBump ε hε).normed μ) z⟫_ℝ +
        LinearMap.trace ℝ E (Db (x - z)) * (mollifierBump ε hε).normed μ z) =
        (ε ^ d)⁻¹ * F (ε⁻¹ • z) := fun z ↦ by
    have hpow : (ε ^ (d + 1))⁻¹ = (ε ^ d)⁻¹ * ε⁻¹ := by rw [pow_succ, mul_inv]
    simp only [F, smul_inv_smul₀ hε.ne', gradient_mollifierBump_normed_apply_eq ε hε,
      mollifierBump_normed_apply_eq ε hε, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    rw [hpow]; ring
  simp_rw [hpt, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg μ F ε⁻¹ (hR := inv_nonneg.mpr hε.le), smul_eq_mul,
    inv_pow, inv_inv, inv_mul_cancel_left₀ hεd]

private lemma measurePreserving_sub_smul {μ : Measure E} [μ.IsAddHaarMeasure] (ε : ℝ) :
    MeasurePreserving (fun p : E × E ↦ (p.1 - ε • p.2, p.2)) (μ.prod μ) (μ.prod μ) := by
  have h := MeasurePreserving.skew_product (MeasurePreserving.id μ)
    (measurable_snd.add (measurable_fst.const_smul ε).neg)
    (Eventually.of_forall fun w ↦ map_add_right_eq_self μ (-(ε • w)))
  have hswap := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  simpa [Function.comp_def, sub_eq_add_neg] using (hswap.comp h).comp hswap

omit [BorelSpace E] in
private lemma quasiMeasurePreserving_fst_restrict {μ : Measure E} [μ.IsAddHaarMeasure]
    (K : Set E) : QuasiMeasurePreserving (Prod.fst : E × E → E) ((μ.restrict K).prod μ) μ :=
  (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).mono_left
    (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous

private lemma quasiMeasurePreserving_fst_sub_smul {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (K : Set E) :
    QuasiMeasurePreserving (fun p : E × E ↦ p.1 - ε • p.2) ((μ.restrict K).prod μ) μ :=
  ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).comp
    (measurePreserving_sub_smul ε).quasiMeasurePreserving).mono_left
      (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma quasiMeasurePreserving_sub_right_restrict {μ : Measure E} [μ.IsAddHaarMeasure]
    (v : E) (K : Set E) :
    QuasiMeasurePreserving (fun x : E ↦ x - v) (μ.restrict K) μ := by
  have hmp : MeasurePreserving (fun x : E ↦ x - v) μ μ := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right μ (-v)
  exact hmp.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous

private lemma quasiMeasurePreserving_sub_smul_left {μ : Measure E} [μ.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    QuasiMeasurePreserving (fun w : E ↦ x - ε • w) μ μ := by
  have hmp1 := Measure.measurePreserving_sub_left μ x
  have hqmp2 : QuasiMeasurePreserving (fun w : E ↦ ε • w) μ μ := by
    refine ⟨(measurable_const_smul ε).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul μ hε.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  exact hmp1.quasiMeasurePreserving.comp hqmp2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma setLIntegral_sub_le_cthickening {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : Set E} (hK : IsCompact K) {v : E} (hv : ‖v‖ ≤ 1) (f : E → ℝ≥0∞) :
    ∫⁻ x in K, f (x - v) ∂μ ≤ ∫⁻ y in cthickening 1 K, f y ∂μ := by
  have hsub : (fun x : E ↦ x - v) '' K ⊆ cthickening 1 K := by
    rintro y ⟨x, hx, rfl⟩
    exact mem_cthickening_of_dist_le _ x 1 _ hx (by simpa [dist_eq_norm, norm_neg] using hv)
  have hmp : MeasurePreserving (fun x : E ↦ x - v) μ μ := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right μ (-v)
  calc ∫⁻ x in K, f (x - v) ∂μ
      = ∫⁻ x, K.indicator (fun z ↦ f (z - v)) x ∂μ :=
        (lintegral_indicator hK.measurableSet _).symm
    _ ≤ ∫⁻ x, (cthickening 1 K).indicator f (x - v) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub ⟨x, hx, rfl⟩)]
        · rw [Set.indicator_of_notMem hx]; exact zero_le
    _ = ∫⁻ y, (cthickening 1 K).indicator f y ∂μ :=
        hmp.lintegral_comp_emb (Homeomorph.subRight v).measurableEmbedding _
    _ = ∫⁻ y in cthickening 1 K, f y ∂μ :=
        lintegral_indicator isClosed_cthickening.measurableSet _

end CommutatorDefinition

section DifferenceQuotientL1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `L¹(K)` difference-quotient bound for a `C¹` vector field `b : E → E`: for `0 < ε ≤ 1` and
`‖w‖ ≤ 1`, `∫⁻_{x ∈ K} ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ≤ ‖w‖ₑ * ∫⁻_{K₁} ‖Db‖ₑ`. -/
private lemma setLIntegral_norm_diffQuot_le_of_contDiff {μ : Measure E} [μ.IsAddHaarMeasure]
    {b : E → E} (hb : ContDiff ℝ 1 b) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {w : E} (hw : ‖w‖ ≤ 1) :
    ∫⁻ x in K, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ∂μ ≤
      ‖w‖ₑ * ∫⁻ y in cthickening 1 K, ‖fderiv ℝ b y‖ₑ ∂μ := by
  have hfd_cont : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  have hpt : ∀ x : E,
      ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ≤
        ‖w‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ := fun x ↦ by
    set γ : ℝ → E := fun s ↦ x - (1 - s) • (ε • w)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (ε • w) s := fun s ↦ by
      simpa [γ] using (((hasDerivAt_id s).const_sub 1).smul_const (ε • w)).const_sub x
    have hcomp_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (b ∘ γ) (fderiv ℝ b (γ s) (ε • w)) s := fun s _ ↦
      (hb.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have hcont_int : Continuous (fun s : ℝ ↦ fderiv ℝ b (γ s) (ε • w)) :=
      (ContinuousLinearMap.apply ℝ E (ε • w)).continuous.comp
        (hfd_cont.comp (continuous_const.sub ((continuous_const.sub continuous_id).smul
          continuous_const)))
    have hftc : ∫ s in (0 : ℝ)..1, fderiv ℝ b (γ s) (ε • w) = b x - b (x - ε • w) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
        (hcont_int.intervalIntegrable 0 1)]; simp [γ]
    have hquot : ε⁻¹ • (b x - b (x - ε • w)) = ∫ s in Icc (0 : ℝ) 1, fderiv ℝ b (γ s) w := by
      rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ by
        dsimp only; rw [← map_smul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul])
    rw [hquot]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' ‖w‖ₑ _ eNorm_ne_top]
    exact lintegral_mono fun s ↦ by
      simpa [eNorm_eq_nnNorm, mul_comm] using
        ENNReal.coe_le_coe.mpr (ContinuousLinearMap.le_opNNNorm (fderiv ℝ b (γ s)) w)
  have hmeas : Measurable (fun p : E × ℝ ↦ ‖fderiv ℝ b (p.1 - (1 - p.2) • (ε • w))‖ₑ) :=
    (hfd_cont.comp (continuous_fst.sub ((continuous_const.sub continuous_snd).smul
      continuous_const))).measurable.eNorm
  calc ∫⁻ x in K, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ∂μ
      ≤ ∫⁻ x in K, (‖w‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1,
          ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ ∂volume) ∂μ := lintegral_mono hpt
    _ = ‖w‖ₑ * ∫⁻ x in K, (∫⁻ s in Icc (0 : ℝ) 1,
          ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ ∂volume) ∂μ :=
        lintegral_const_mul' ‖w‖ₑ _ eNorm_ne_top
    _ = ‖w‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, (∫⁻ x in K,
          ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ ∂μ) ∂volume := by
        rw [lintegral_lintegral_swap hmeas.aemeasurable]
    _ ≤ ‖w‖ₑ * ∫⁻ _ in Icc (0 : ℝ) 1,
          (∫⁻ y in cthickening 1 K, ‖fderiv ℝ b y‖ₑ ∂μ) ∂volume := by
        refine mul_le_mul' le_rfl
          (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s hs ↦ ?_))
        have hv_norm : ‖(1 - s) • (ε • w)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2),
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.le]
          nlinarith [hs.1, hs.2, norm_nonneg w, show ε * ‖w‖ ≤ 1 by nlinarith [norm_nonneg w]]
        exact setLIntegral_sub_le_cthickening hK hv_norm fun y ↦ ‖fderiv ℝ b y‖ₑ
    _ = ‖w‖ₑ * ∫⁻ y in cthickening 1 K, ‖fderiv ℝ b y‖ₑ ∂μ := by simp [Real.volume_Icc]

/-- Uniform `L¹(K)` difference-quotient bound for any `W^{1,1}_loc` vector field on `E`: for
`0 < ε ≤ 1` and `‖w‖ ≤ 1`,
`∫⁻_{x ∈ K} ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ≤ ‖w‖ₑ * ∫⁻_{K₁} ‖Db‖ₑ`. -/
theorem setLIntegral_norm_diffQuot_le_of_hasWeakFDerivOn {μ : Measure E} [μ.IsAddHaarMeasure]
    {b : E → E} {Db : E → E →L[ℝ] E} (hb : TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) b Db)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {w : E} (hw : ‖w‖ ≤ 1) :
    ∫⁻ x in K, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ∂μ ≤
      ‖w‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := by
  have hb_loc : LocallyIntegrable b μ := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn
  have hDb_loc : LocallyIntegrable Db μ := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv
  set φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  set b_n : ℕ → E → E := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] b
  set Db_n : ℕ → E → E →L[ℝ] E := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Db
  have hbn_eq : ∀ n, b_n n = b ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] (φ n).normed μ :=
    fun n ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)).symm
  have hDbn_eq : ∀ n, Db_n n = Db ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] (φ n).normed μ :=
    fun n ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)).symm
  have hbn_cd : ∀ n, ContDiff ℝ 1 (b_n n) := fun n ↦
    hbn_eq n ▸ (φ n).hasCompactSupport_normed.contDiff_convolution_right _ hb_loc
      ((φ n).contDiff_normed (n := 1))
  have hbn_fd : ∀ n, fderiv ℝ (b_n n) = Db_n n := fun n ↦ funext fun x ↦ by
    rw [hbn_eq n, hDbn_eq n]
    exact hb.fderiv_convolution_right hb_loc hDb_loc _ (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed x fun _ _ ↦ trivial
  have hεw : ‖ε • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.le]; nlinarith [norm_nonneg w]
  have hle_n : ∀ n : ℕ,
      ∫⁻ x in K, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ∂μ ≤
        ‖w‖ₑ * (∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ +
            ∫⁻ y in cthickening 1 K, ‖Db_n n y - Db y‖ₑ ∂μ) +
          ‖ε⁻¹‖ₑ * (∫⁻ x in K, ‖b_n n x - b x‖ₑ ∂μ +
            ∫⁻ y in cthickening 1 K, ‖b_n n y - b y‖ₑ ∂μ) := fun n ↦ by
    have hpt : ∀ x : E,
        ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ≤
          ‖ε⁻¹ • (b_n n x - b_n n (x - ε • w))‖ₑ +
            (‖ε⁻¹‖ₑ * ‖b_n n x - b x‖ₑ + ‖ε⁻¹‖ₑ * ‖b_n n (x - ε • w) - b (x - ε • w)‖ₑ) :=
      fun x ↦ by
        have hdecomp : ε⁻¹ • (b x - b (x - ε • w)) =
            ε⁻¹ • (b_n n x - b_n n (x - ε • w)) +
              (ε⁻¹ • (b x - b_n n x) + ε⁻¹ • (b_n n (x - ε • w) - b (x - ε • w))) := by
          simp only [← smul_add]; congr 1; abel
        rw [hdecomp]
        refine (eNorm_add_le _ _).trans (add_le_add le_rfl ((eNorm_add_le _ _).trans_eq ?_))
        rw [eNorm_smul, eNorm_smul, eNorm_sub_rev (b x) (b_n n x)]
    have hmeas1 : AEMeasurable (fun x ↦ ‖ε⁻¹ • (b_n n x - b_n n (x - ε • w))‖ₑ) (μ.restrict K) :=
      ((((hbn_cd n).continuous.sub ((hbn_cd n).continuous.comp
        (continuous_id.sub continuous_const))).const_smul ε⁻¹).measurable.eNorm).aemeasurable
    have hmeas2 : AEMeasurable (fun x ↦ ‖b_n n x - b x‖ₑ) (μ.restrict K) :=
      (((hbn_cd n).continuous.aestronglyMeasurable.sub
        hb_loc.aestronglyMeasurable).restrict).eNorm
    have h1 := (lintegral_mono hpt).trans_eq (lintegral_add_left' hmeas1 _)
    rw [lintegral_add_left' (hmeas2.const_mul _) _,
      lintegral_const_mul' _ _ eNorm_ne_top, lintegral_const_mul' _ _ eNorm_ne_top, ← mul_add] at h1
    have h2 : ∫⁻ x in K, ‖ε⁻¹ • (b_n n x - b_n n (x - ε • w))‖ₑ ∂μ ≤
        ‖w‖ₑ * (∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ +
          ∫⁻ y in cthickening 1 K, ‖Db_n n y - Db y‖ₑ ∂μ) := by
      refine (setLIntegral_norm_diffQuot_le_of_contDiff (hbn_cd n) hK hε hε1 hw).trans ?_
      rw [hbn_fd n]; gcongr
      have hDb_tri : ∀ y, ‖Db_n n y‖ₑ ≤ ‖Db y‖ₑ + ‖Db_n n y - Db y‖ₑ := fun y ↦ by
        simpa [add_sub_cancel] using eNorm_add_le (Db y) (Db_n n y - Db y)
      exact (lintegral_mono hDb_tri).trans_eq (lintegral_add_left'
        hDb_loc.aestronglyMeasurable.restrict.eNorm _)
    have h3 : ∫⁻ x in K, ‖b_n n (x - ε • w) - b (x - ε • w)‖ₑ ∂μ ≤
        ∫⁻ y in cthickening 1 K, ‖b_n n y - b y‖ₑ ∂μ :=
      setLIntegral_sub_le_cthickening hK hεw fun y ↦ ‖b_n n y - b y‖ₑ
    exact h1.trans (by gcongr)
  have hlim_Db : Tendsto (fun n ↦ ∫⁻ y in cthickening 1 K, ‖Db_n n y - Db y‖ₑ ∂μ) atTop (𝓝 0) :=
    TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hDb_loc hK.cthickening
  have hlim_bK : Tendsto (fun n ↦ ∫⁻ x in K, ‖b_n n x - b x‖ₑ ∂μ) atTop (𝓝 0) :=
    TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hb_loc hK
  have hlim_bK1 : Tendsto (fun n ↦ ∫⁻ y in cthickening 1 K, ‖b_n n y - b y‖ₑ ∂μ) atTop (𝓝 0) :=
    TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hb_loc hK.cthickening
  have hlim_rhs : Tendsto (fun n ↦
      ‖w‖ₑ * (∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ +
          ∫⁻ y in cthickening 1 K, ‖Db_n n y - Db y‖ₑ ∂μ) +
        ‖ε⁻¹‖ₑ * (∫⁻ x in K, ‖b_n n x - b x‖ₑ ∂μ +
          ∫⁻ y in cthickening 1 K, ‖b_n n y - b y‖ₑ ∂μ))
      atTop (𝓝 (‖w‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ)) := by
    have h1 := ENNReal.Tendsto.const_mul
      ((tendsto_const_nhds (x := ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ)).add hlim_Db)
      (a := ‖w‖ₑ) (Or.inr eNorm_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (hlim_bK.add hlim_bK1) (a := ‖ε⁻¹‖ₑ) (Or.inr eNorm_ne_top)
    simpa [add_zero, mul_zero] using h1.add h2
  exact ge_of_tendsto hlim_rhs (Eventually.of_forall hle_n)

end DifferenceQuotientL1

section CommutatorBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Universal constant `C_ρ(μ) = ∫ ‖w‖ ‖∇ρ₁(w)‖ dμ + ‖tr‖` appearing in the uniform `L¹`
Friedrichs commutator estimate. -/
noncomputable def commutatorConst (μ : Measure E) : ℝ :=
  (∫ w, ‖w‖ * ‖∇ ((mollifierBump (E := E) 1 zero_lt_one).normed μ) w‖ ∂μ) +
    ‖TauCeti.traceCLM ℝ E‖

omit [BorelSpace E] in
/-- Nonnegativity of the commutator constant `commutatorConst μ`. -/
theorem commutatorConst_nonneg (μ : Measure E) : 0 ≤ commutatorConst μ :=
  add_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

private lemma integrable_norm_mul_norm_gradient_mollifier {μ : Measure E} [μ.IsAddHaarMeasure] :
    Integrable
      (fun w : E ↦ ‖w‖ * ‖∇ ((mollifierBump (E := E) 1 zero_lt_one).normed μ) w‖) μ := by
  have hc : Continuous
      (fun w : E ↦ ‖w‖ * ‖∇ ((mollifierBump (E := E) 1 zero_lt_one).normed μ) w‖) :=
    continuous_norm.mul (continuous_gradient_mollifierBump_normed (μ := μ) 1 zero_lt_one).norm
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) fun w hw ↦
      tsupport_gradient_mollifierBump_normed_subset (μ := μ) 1 zero_lt_one
        (subset_tsupport _ fun h0 ↦ by simp [h0] at hw))

private lemma lintegral_enorm_mollifierBump_one {μ : Measure E} [μ.IsAddHaarMeasure] :
    ∫⁻ w, ‖(mollifierBump (E := E) 1 zero_lt_one).normed μ w‖ₑ ∂μ = 1 := by
  have hnn : ∀ w, 0 ≤ (mollifierBump (E := E) 1 zero_lt_one).normed μ w :=
    (mollifierBump 1 zero_lt_one).nonneg_normed
  calc ∫⁻ w, ‖(mollifierBump (E := E) 1 zero_lt_one).normed μ w‖ₑ ∂μ
      = ∫⁻ w, ENNReal.ofReal ((mollifierBump (E := E) 1 zero_lt_one).normed μ w) ∂μ :=
        lintegral_congr fun w ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hnn w)]
    _ = ENNReal.ofReal (∫ w, (mollifierBump (E := E) 1 zero_lt_one).normed μ w ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (mollifierBump 1 zero_lt_one).integrable_normed
          (ae_of_all _ hnn)).symm
    _ = 1 := by simp [(mollifierBump 1 zero_lt_one).integral_normed]

private lemma lintegral_commutatorConst_eq {μ : Measure E} [μ.IsAddHaarMeasure] :
    (∫⁻ w, ‖w‖ₑ * ‖∇ ((mollifierBump (E := E) 1 zero_lt_one).normed μ) w‖ₑ ∂μ) +
        ‖TauCeti.traceCLM ℝ E‖ₑ =
      ENNReal.ofReal (commutatorConst μ) := by
  rw [commutatorConst,
    ENNReal.ofReal_add (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _), ofReal_norm]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal integrable_norm_mul_norm_gradient_mollifier
    (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact lintegral_congr fun w ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- Uniform `L¹(K)` bound on the Friedrichs commutator for any `W^{1,1}_loc` vector field `b` with
weak derivative `Db` and any `u` with `‖u‖ ≤ U` a.e., valid uniformly for `0 < ε ≤ 1`. -/
theorem setLIntegral_enorm_friedrichsCommutator_le {μ : Measure E} [μ.IsAddHaarMeasure]
    {b : E → E} {Db : E → E →L[ℝ] E} (hb : TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) b Db)
    {u : E → ℝ} {U : ℝ} (hU : 0 ≤ U) (hu_le : ∀ᵐ y ∂μ, ‖u y‖ ≤ U)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ x in K, ‖friedrichsCommutator μ ε hε b Db u x‖ₑ ∂μ ≤
      ENNReal.ofReal (U * commutatorConst μ) * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := by
  set ρ₁ := (mollifierBump (E := E) 1 zero_lt_one).normed μ
  have hb_loc : LocallyIntegrable b μ := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn
  have hDb_loc : LocallyIntegrable Db μ := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv
  have hqmp := quasiMeasurePreserving_fst_sub_smul (μ := μ) ε K
  have hqmp_fst := quasiMeasurePreserving_fst_restrict (μ := μ) K
  have hu_ae_slice : ∀ᵐ x ∂μ.restrict K, ∀ᵐ w ∂μ, ‖u (x - ε • w)‖ ≤ U :=
    Measure.ae_ae_of_ae_prod (hqmp.ae hu_le)
  have hpt : ∀ᵐ x ∂μ.restrict K,
      ‖friedrichsCommutator μ ε hε b Db u x‖ₑ ≤
        ENNReal.ofReal U *
          (∫⁻ w, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ +
            ∫⁻ w, ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ ∂μ) := by
    filter_upwards [hu_ae_slice] with x hx
    rw [friedrichsCommutator_eq_rescaled]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hsub : ∀ᵐ w ∂μ,
        ‖u (x - ε • w) * (⟪ε⁻¹ • (b x - b (x - ε • w)), ∇ ρ₁ w⟫_ℝ +
          LinearMap.trace ℝ E (Db (x - ε • w)) * ρ₁ w)‖ₑ ≤
          ENNReal.ofReal U * (‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ +
            ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ) := by
      filter_upwards [hx] with w hw
      rw [eNorm_mul]
      refine mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_mono hw)
        ((eNorm_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_mono (norm_inner_le_norm _ _)
      · rw [eNorm_mul]; gcongr
        rw [← TauCeti.traceCLM_apply, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_mono ((TauCeti.traceCLM ℝ E).le_opNorm _)
    have hmeasA : AEMeasurable (fun w ↦ ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ) μ :=
      ((aestronglyMeasurable_const.sub
        (hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_smul_left hε x))).const_smul ε⁻¹).eNorm.mul
        (continuous_gradient_mollifierBump_normed 1 zero_lt_one).measurable.eNorm.aemeasurable
    calc ∫⁻ w, ‖u (x - ε • w) * (⟪ε⁻¹ • (b x - b (x - ε • w)), ∇ ρ₁ w⟫_ℝ +
              LinearMap.trace ℝ E (Db (x - ε • w)) * ρ₁ w)‖ₑ ∂μ
        ≤ ∫⁻ w, ENNReal.ofReal U * (‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ +
              ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ) ∂μ :=
          lintegral_mono_ae hsub
      _ = ENNReal.ofReal U * ∫⁻ w, (‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ +
              ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal U * (∫⁻ w, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ +
              ∫⁻ w, ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ ∂μ) := by
          rw [lintegral_add_left' hmeasA]
  have hm1 : AEMeasurable
      (fun p : E × E ↦ ‖ε⁻¹ • (b p.1 - b (p.1 - ε • p.2))‖ₑ * ‖∇ ρ₁ p.2‖ₑ)
      ((μ.restrict K).prod μ) :=
    (((hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_fst).sub
      (hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).const_smul ε⁻¹).eNorm.mul
      (((continuous_gradient_mollifierBump_normed (μ := μ) 1 zero_lt_one).comp
        continuous_snd).measurable.eNorm.aemeasurable)
  have hm2 : AEMeasurable
      (fun p : E × E ↦ ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (p.1 - ε • p.2)‖ₑ * ‖ρ₁ p.2‖ₑ)
      ((μ.restrict K).prod μ) :=
    ((hDb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).eNorm.const_mul _).mul
      (((mollifierBump 1 zero_lt_one).continuous_normed.comp
        continuous_snd).measurable.eNorm.aemeasurable)
  have hterm1 : ∫⁻ x in K, (∫⁻ w, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ) ∂μ ≤
      (∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ) * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := by
    rw [lintegral_lintegral_swap hm1]
    have hinner : ∀ w : E,
        ∫⁻ x in K, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ ≤
          (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := fun w ↦ by
      by_cases hw : ∇ ρ₁ w = 0
      · simp [hw]
      · have hw1 : ‖w‖ ≤ 1 := by
          simpa [mem_closedBall_zero_iff] using
            tsupport_gradient_mollifierBump_normed_subset (μ := μ) 1 zero_lt_one
              (subset_tsupport _ hw)
        rw [lintegral_mul_const' _ _ eNorm_ne_top]
        calc (∫⁻ x in K, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ∂μ) * ‖∇ ρ₁ w‖ₑ
            ≤ (‖w‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ) * ‖∇ ρ₁ w‖ₑ := by
              gcongr; exact setLIntegral_norm_diffQuot_le_of_hasWeakFDerivOn hb hK hε hε1 hw1
          _ = (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := by ring
    exact (lintegral_mono hinner).trans_eq (lintegral_mul_const _
      (show Measurable (fun a : E ↦ ‖a‖ₑ * ‖∇ ρ₁ a‖ₑ) from
        continuous_eNorm.measurable.mul
          (continuous_gradient_mollifierBump_normed (μ := μ) 1 zero_lt_one).measurable.eNorm))
  have hterm2 : ∫⁻ x in K, (∫⁻ w, ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ ∂μ) ∂μ ≤
      ‖TauCeti.traceCLM ℝ E‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := by
    rw [lintegral_lintegral_swap hm2]
    have hinner : ∀ w : E,
        ∫⁻ x in K, ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ ∂μ ≤
          ‖ρ₁ w‖ₑ * (‖TauCeti.traceCLM ℝ E‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ) := fun w ↦ by
      by_cases hw : ρ₁ w = 0
      · simp [hw]
      · have hw1 : ‖w‖ ≤ 1 := by
          have hmem := (mollifierBump (E := E) 1 zero_lt_one).support_normed_eq (μ := μ) ▸
            Function.mem_support.mpr hw
          exact (mem_ball_zero_iff.mp (by simpa using hmem)).le
        have hεw : ‖ε • w‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.le]; nlinarith [norm_nonneg w]
        rw [lintegral_mul_const' _ _ eNorm_ne_top, lintegral_const_mul' _ _ eNorm_ne_top, mul_comm]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (setLIntegral_sub_le_cthickening hK hεw fun y ↦ ‖Db y‖ₑ))
    calc ∫⁻ w, (∫⁻ x in K, ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ ∂μ) ∂μ
        ≤ ∫⁻ w, ‖ρ₁ w‖ₑ * (‖TauCeti.traceCLM ℝ E‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ) ∂μ :=
          lintegral_mono hinner
      _ = (∫⁻ w, ‖ρ₁ w‖ₑ ∂μ) * (‖TauCeti.traceCLM ℝ E‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ) :=
          lintegral_mul_const _ (mollifierBump 1 zero_lt_one).continuous_normed.measurable.eNorm
      _ = ‖TauCeti.traceCLM ℝ E‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := by
          rw [lintegral_enorm_mollifierBump_one, one_mul]
  calc ∫⁻ x in K, ‖friedrichsCommutator μ ε hε b Db u x‖ₑ ∂μ
      ≤ ∫⁻ x in K, ENNReal.ofReal U *
          ((∫⁻ w, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ) +
            ∫⁻ w, ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ ∂μ) ∂μ :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal U *
          ((∫⁻ x in K, (∫⁻ w, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ) ∂μ) +
            ∫⁻ x in K, (∫⁻ w, ‖TauCeti.traceCLM ℝ E‖ₑ * ‖Db (x - ε • w)‖ₑ * ‖ρ₁ w‖ₑ ∂μ) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' hm1.lintegral_prod_right']
    _ ≤ ENNReal.ofReal U *
          (((∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ ∂μ) * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ) +
            ‖TauCeti.traceCLM ℝ E‖ₑ * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ) := by gcongr
    _ = ENNReal.ofReal (U * commutatorConst μ) * ∫⁻ y in cthickening 1 K, ‖Db y‖ₑ ∂μ := by
        rw [← add_mul, ← mul_assoc, lintegral_commutatorConst_eq, ENNReal.ofReal_mul hU]

end CommutatorBounds

section CommutatorConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sequence of positive mollification scales `ε_n = 1 / (n + 1)`. -/
noncomputable def mollifierScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- Positivity of the mollification scale `mollifierScale n = (n + 1)⁻¹`. -/
theorem mollifierScale_pos (n : ℕ) : 0 < mollifierScale n := by
  dsimp only [mollifierScale]; positivity

/-- Upper bound `mollifierScale n ≤ 1` for every `n : ℕ`. -/
theorem mollifierScale_le_one (n : ℕ) : mollifierScale n ≤ 1 := by
  dsimp only [mollifierScale]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The mollification scales `mollifierScale n` converge to `0` as `n → ∞`. -/
theorem tendsto_mollifierScale : Tendsto mollifierScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma memLp_top_ae_norm_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : MemLp f ∞ ν) : ∀ᵐ x ∂ν, ‖f x‖ ≤ (eLpNorm f ∞ ν).toReal := by
  have hlt : eLpNormEssSup f ν ≠ ∞ := by
    simpa [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f)] with x hx
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono hlt hx

/-- Spatial `L¹(K)` convergence of the Friedrichs commutator to `0` for a `C¹` vector field `b`. -/
private lemma tendsto_setLIntegral_friedrichsCommutator_of_contDiff {μ : Measure E}
    [μ.IsAddHaarMeasure] {b : E → E} (hb : ContDiff ℝ 1 b) {u : E → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hu_meas : AEStronglyMeasurable u μ) (hu_le : ∀ᵐ y ∂μ, ‖u y‖ ≤ U)
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦
        ∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
          b (fderiv ℝ b) u x‖ₑ ∂μ)
      atTop (𝓝 0) := by
  set ρ₁ := (mollifierBump (E := E) 1 zero_lt_one).normed μ
  have hfd_cont : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  have hgrad_cont : Continuous (∇ ρ₁) :=
    continuous_gradient_mollifierBump_normed (μ := μ) 1 zero_lt_one
  have hρ₁_cont : Continuous ρ₁ := (mollifierBump 1 zero_lt_one).continuous_normed
  have hzero_int : ∀ x : E,
      ∫ w, (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) ∂μ = 0 :=
    fun x ↦ by
      have hi1 : Integrable (fun w ↦ ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ) μ :=
        (continuous_inner.comp
          ((fderiv ℝ b x).continuous.prodMk hgrad_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
            fun w hw ↦ tsupport_gradient_mollifierBump_normed_subset 1 zero_lt_one
              (subset_tsupport _ fun h0 ↦ hw (by dsimp only; rw [h0, inner_zero_right])))
      have hi2 : Integrable (fun w ↦ LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) μ :=
        (mollifierBump 1 zero_lt_one).integrable_normed.const_mul _
      rw [integral_add hi1 hi2, integral_inner_clm_gradient_mollifier, integral_const_mul,
        (mollifierBump 1 zero_lt_one).integral_normed, mul_one, neg_add_cancel]
  set I₁ : ℕ → E → ℝ := fun n x ↦
    ∫ w, (u (x - mollifierScale n • w) - u x) *
      (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) ∂μ
  set I₂ : ℕ → E → ℝ := fun n x ↦
    ∫ w, u (x - mollifierScale n • w) *
      (⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
          ∇ ρ₁ w⟫_ℝ +
        (LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w)) -
          LinearMap.trace ℝ E (fderiv ℝ b x)) * ρ₁ w) ∂μ
  have hsplit : ∀ n x,
      friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) b (fderiv ℝ b) u x =
        I₁ n x + I₂ n x := fun n x ↦ by
    rw [friedrichsCommutator_eq_rescaled]
    have hqmp_x := quasiMeasurePreserving_sub_smul_left (μ := μ) (mollifierScale_pos n) x
    have hu_x_meas : AEStronglyMeasurable (fun w ↦ u (x - mollifierScale n • w)) μ :=
      hu_meas.comp_quasiMeasurePreserving hqmp_x
    have hu_x_le : ∀ᵐ w ∂μ, ‖u (x - mollifierScale n • w)‖ ≤ U := hqmp_x.ae hu_le
    have hker1 : Integrable (fun w ↦
        ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) μ := by
      have hc : Continuous (fun w ↦
          ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) :=
        (continuous_inner.comp ((fderiv ℝ b x).continuous.prodMk hgrad_cont)).add
          (continuous_const.mul hρ₁_cont)
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw ↦ ?_)
      by_contra hnot
      obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall (μ := μ) zero_lt_one hnot
      exact hw (by change ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + _ * ρ₁ w = 0; simp [ρ₁, h1, h2])
    have hker2 : Integrable (fun w ↦
        ⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
            ∇ ρ₁ w⟫_ℝ +
          (LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w)) -
            LinearMap.trace ℝ E (fderiv ℝ b x)) * ρ₁ w) μ := by
      have hc : Continuous (fun w ↦
          ⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
              ∇ ρ₁ w⟫_ℝ +
            (LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w)) -
              LinearMap.trace ℝ E (fderiv ℝ b x)) * ρ₁ w) := by
        have hb1 : Continuous
            (fun w ↦ (mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w))) :=
          continuous_const.smul (continuous_const.sub
            (hb.continuous.comp (continuous_const.sub (continuous_const.smul continuous_id))))
        have htr1 : Continuous
            (fun w ↦ LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w))) := by
          simp_rw [← TauCeti.traceCLM_apply]
          exact (TauCeti.traceCLM ℝ E).continuous.comp
            (hfd_cont.comp (continuous_const.sub (continuous_const.smul continuous_id)))
        exact (continuous_inner.comp ((hb1.sub (fderiv ℝ b x).continuous).prodMk hgrad_cont)).add
          ((htr1.sub continuous_const).mul hρ₁_cont)
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw ↦ ?_)
      by_contra hnot
      obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall (μ := μ) zero_lt_one hnot
      exact hw (by change ⟪_, ∇ ρ₁ w⟫_ℝ + _ * ρ₁ w = 0; simp [ρ₁, h1, h2])
    have hiI1 : Integrable (fun w ↦ (u (x - mollifierScale n • w) - u x) *
        (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w)) μ :=
      ((hker1.bdd_mul hu_x_meas hu_x_le).sub (hker1.const_mul (u x))).congr
        (ae_of_all _ fun w ↦ by simp only [Pi.sub_apply]; ring)
    have hiI2 : Integrable (fun w ↦ u (x - mollifierScale n • w) *
        (⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
            ∇ ρ₁ w⟫_ℝ +
          (LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w)) -
            LinearMap.trace ℝ E (fderiv ℝ b x)) * ρ₁ w)) μ :=
      hker2.bdd_mul hu_x_meas hu_x_le
    have hsub0 : ∫ w, u x *
        (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) ∂μ = 0 := by
      rw [integral_const_mul, hzero_int x, mul_zero]
    have hsum : I₁ n x + I₂ n x = (I₁ n x + I₂ n x) +
        ∫ w, u x * (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) ∂μ := by
      rw [hsub0, add_zero]
    rw [hsum, ← integral_add hiI1 hiI2,
      ← integral_add (show Integrable (fun w ↦ _ + _) μ from hiI1.add hiI2) (hker1.const_mul (u x))]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [inner_sub_left]; ring)
  -- Step 1: `∫⁻_{K} ‖I₁ n x‖ₑ → 0` via translation continuity in `L¹` and DCT.
  have hlim1 : Tendsto (fun n ↦ ∫⁻ x in K, ‖I₁ n x‖ₑ ∂μ) atTop (𝓝 0) := by
    obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hfd_cont.continuousOn
    set B := max B₀ 0; have hB_nonneg : 0 ≤ B := le_max_right _ _
    set Ψ : E → ℝ≥0∞ := fun w ↦ ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ + ‖TauCeti.traceCLM ℝ E‖ₑ * ‖ρ₁ w‖ₑ
    have hΨ1_meas : Measurable (fun w : E ↦ ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) :=
      continuous_eNorm.measurable.mul hgrad_cont.measurable.eNorm
    have hΨ_meas : Measurable Ψ := hΨ1_meas.add (measurable_const.mul hρ₁_cont.measurable.eNorm)
    have hΨ_int : ∫⁻ w, Ψ w ∂μ ≠ ∞ := by
      rw [lintegral_add_left hΨ1_meas, lintegral_const_mul _ hρ₁_cont.measurable.eNorm,
        lintegral_enorm_mollifierBump_one, mul_one, lintegral_commutatorConst_eq]
      exact ENNReal.ofReal_ne_top
    set uK : E → ℝ := (cthickening 1 K).indicator u
    have huK_mem : MemLp uK 1 μ := by
      refine memLp_one_iff_integrable.mpr ?_
      have hdom : Integrable ((cthickening 1 K).indicator fun _ : E ↦ U) μ :=
        (integrable_indicator_iff isClosed_cthickening.measurableSet).mpr
          (integrableOn_const (hs := hK.cthickening.measure_lt_top.ne))
      refine hdom.mono' (hu_meas.indicator isClosed_cthickening.measurableSet) ?_
      filter_upwards [hu_le] with y hy
      by_cases hmem : y ∈ cthickening 1 K
      · simpa [uK, Set.indicator_of_mem hmem] using hy
      · simp [uK, Set.indicator_of_notMem hmem]
    have hI1_le : ∀ n : ℕ,
        ∫⁻ x in K, ‖I₁ n x‖ₑ ∂μ ≤
          ENNReal.ofReal B * ∫⁻ w, Ψ w *
            (∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ ∂μ) ∂μ := fun n ↦ by
      have hpt1 : ∀ x ∈ K,
          ‖I₁ n x‖ₑ ≤ ENNReal.ofReal B *
            ∫⁻ w, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w ∂μ := fun x hx ↦ by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun w ↦ ?_
        rw [eNorm_mul, mul_left_comm]; gcongr
        have hBx : ‖fderiv ℝ b x‖ ≤ B := (hB₀ x hx).trans (le_max_left _ _)
        refine (eNorm_add_le _ _).trans ?_; rw [mul_add]; refine add_le_add ?_ ?_
        · rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg w), ← ENNReal.ofReal_mul hB_nonneg]
          refine ENNReal.ofReal_mono ((norm_inner_le_norm _ _).trans ?_)
          exact (mul_le_mul_of_nonneg_right (((fderiv ℝ b x).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right hBx (norm_nonneg w))) (norm_nonneg _)).trans_eq
              (mul_assoc _ _ _)
        · rw [eNorm_mul, ← mul_assoc]; gcongr
          rw [← TauCeti.traceCLM_apply, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul hB_nonneg]
          refine ENNReal.ofReal_mono (((TauCeti.traceCLM ℝ E).le_opNorm _).trans ?_)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hBx (norm_nonneg _)
      have hm_prod : AEMeasurable
          (fun p : E × E ↦ ‖u (p.1 - mollifierScale n • p.2) - u p.1‖ₑ * Ψ p.2)
          ((μ.restrict K).prod μ) :=
        ((hu_meas.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_fst_sub_smul (μ := μ) (mollifierScale n) K)).sub
          (hu_meas.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_fst_restrict (μ := μ) K))).eNorm.mul
            (hΨ_meas.comp measurable_snd).aemeasurable
      calc ∫⁻ x in K, ‖I₁ n x‖ₑ ∂μ
          ≤ ∫⁻ x in K, ENNReal.ofReal B *
              (∫⁻ w, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w ∂μ) ∂μ :=
            setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ hpt1)
        _ = ENNReal.ofReal B * ∫⁻ x in K,
              (∫⁻ w, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w ∂μ) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal B * ∫⁻ w,
              (∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w ∂μ) ∂μ := by
            rw [lintegral_lintegral_swap hm_prod]
        _ = ENNReal.ofReal B * ∫⁻ w,
              Ψ w * (∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ ∂μ) ∂μ := by
            congr 1; refine lintegral_congr fun w ↦ ?_
            have hΨw : Ψ w ≠ ∞ := ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top,
                ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top⟩
            rw [lintegral_mul_const' _ _ hΨw, mul_comm]
    have hdom_tendsto : Tendsto (fun n ↦
        ∫⁻ w, Ψ w * (∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ ∂μ) ∂μ)
        atTop (𝓝 0) := by
      set g : ℕ → E → ℝ≥0∞ := fun n w ↦
        Ψ w * ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ ∂μ
      set dom : E → ℝ≥0∞ := fun w ↦ Ψ w * (ENNReal.ofReal (2 * U) * μ K)
      have hdom_fin : ∫⁻ w, dom w ∂μ ≠ ∞ := by
        rw [lintegral_mul_const _ hΨ_meas]
        exact ENNReal.mul_ne_top hΨ_int
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne)
      have hle_dom : ∀ n, ∀ᵐ w ∂μ, g n w ≤ dom w := fun n ↦ ae_of_all _ fun w ↦ by
        dsimp only [g, dom]; gcongr
        have hqmp_w := quasiMeasurePreserving_sub_right_restrict (μ := μ) (mollifierScale n • w) K
        have hqmp_id : QuasiMeasurePreserving (id : E → E) (μ.restrict K) μ :=
          (MeasurePreserving.id μ).quasiMeasurePreserving.mono_left
            Measure.restrict_le_self.absolutelyContinuous
        have hae : ∀ᵐ x ∂μ.restrict K,
            ‖u (x - mollifierScale n • w) - u x‖ₑ ≤ ENNReal.ofReal (2 * U) := by
          filter_upwards [hqmp_w.ae hu_le, hqmp_id.ae hu_le] with x hx1 hx2
          refine eNorm_sub_le.trans ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_mono (by simp only [id_eq] at hx2; linarith)
        exact (lintegral_mono_ae hae).trans_eq (by simp)
      have hpt_lim : ∀ᵐ w ∂μ, Tendsto (fun n ↦ g n w) atTop (𝓝 0) := ae_of_all _ fun w ↦ by
        by_cases hw : ‖w‖ ≤ 1
        · have htrans : Tendsto (fun n ↦ eLpNorm (fun x ↦
              uK (x + -(mollifierScale n • w)) - uK x) 1 μ) atTop (𝓝 0) :=
            (huK_mem.tendsto_eLpNorm_comp_add_sub ENNReal.one_ne_top).comp
              (by simpa using (tendsto_mollifierScale.smul_const w).neg)
          have hinner_lim : Tendsto (fun n ↦
              ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ ∂μ) atTop (𝓝 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htrans
              (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
            have hmem_sub : ∀ x ∈ K, x - mollifierScale n • w ∈ cthickening 1 K := fun x hx ↦ by
              refine mem_cthickening_of_dist_le _ x 1 _ hx ?_
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mollifierScale_pos n).le]
              nlinarith [mollifierScale_le_one n, norm_nonneg w]
            have hle_eq : ∀ x ∈ K,
                ‖u (x - mollifierScale n • w) - u x‖ₑ =
                  ‖uK (x + -(mollifierScale n • w)) - uK x‖ₑ := fun x hx ↦ by
              simp only [uK, ← sub_eq_add_neg, Set.indicator_of_mem (hmem_sub x hx),
                Set.indicator_of_mem (self_subset_cthickening K hx)]
            rw [setLIntegral_congr_fun hK.measurableSet hle_eq]
            refine (setLIntegral_le_lintegral _ _).trans ?_
            have hmeas_diff : AEStronglyMeasurable
                (fun x ↦ uK (x + -(mollifierScale n • w)) - uK x) μ :=
              (huK_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
                (measurePreserving_add_right μ _).quasiMeasurePreserving).sub
                  huK_mem.aestronglyMeasurable
            rw [eLpNorm_one_eq_lintegral_eNorm hmeas_diff]
          have hΨw_fin : Ψ w ≠ ∞ := ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top,
              ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top⟩
          simpa [g] using ENNReal.Tendsto.const_mul hinner_lim (Or.inr hΨw_fin)
        · obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall (μ := μ)
            zero_lt_one (by simpa [mem_closedBall_zero_iff] using hw)
          simp [g, Ψ, ρ₁, h1, h2]
      have hg_aemeas : ∀ n, AEMeasurable (g n) μ := fun n ↦ by
        have hm_prod : AEMeasurable
            (fun p : E × E ↦ ‖u (p.1 - mollifierScale n • p.2) - u p.1‖ₑ)
            ((μ.restrict K).prod μ) :=
          ((hu_meas.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_fst_sub_smul (μ := μ) (mollifierScale n) K)).sub
            (hu_meas.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_fst_restrict (μ := μ) K))).eNorm
        exact hΨ_meas.aemeasurable.mul hm_prod.lintegral_prod_left'
      simpa using tendsto_lintegral_of_dominated_convergence' dom hg_aemeas hle_dom hdom_fin hpt_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hdom_tendsto (Or.inr ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hI1_le)
  -- Step 2: `∫⁻_{K} ‖I₂ n x‖ₑ → 0` via uniform continuity of `fderiv ℝ b` on `cthickening 1 K`.
  have hlim2 : Tendsto (fun n ↦ ∫⁻ x in K, ‖I₂ n x‖ₑ ∂μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]; intro η hη
    have hK_fin : μ K ≠ ∞ := hK.measure_lt_top.ne
    set M := (U * commutatorConst μ + 1) * (μ K).toReal + 1
    have hM_pos : 0 < M := by have := commutatorConst_nonneg μ; positivity
    set δ : ℝ := min 1 (if η = ∞ then 1 else η.toReal / M)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by
      split_ifs with htop
      · exact zero_lt_one
      · exact div_pos (ENNReal.toReal_pos hη.ne' htop) hM_pos)
    have huc : UniformContinuousOn (fderiv ℝ b) (cthickening 1 K) :=
      hK.cthickening.uniformContinuousOn_of_continuous hfd_cont.continuousOn
    obtain ⟨r, hr, huc_r⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_mollifierScale.eventually (gt_mem_nhds hr))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrn : mollifierScale n < r := hN n hn
    have hqmp := quasiMeasurePreserving_fst_sub_smul (μ := μ) (mollifierScale n) K
    have hu_ae_slice : ∀ᵐ x ∂μ.restrict K, ∀ᵐ w ∂μ, ‖u (x - mollifierScale n • w)‖ ≤ U :=
      Measure.ae_ae_of_ae_prod (hqmp.ae hu_le)
    have hpt2 : ∀ᵐ x ∂μ.restrict K,
        ‖I₂ n x‖ₑ ≤ ENNReal.ofReal (U * δ * commutatorConst μ) := by
      filter_upwards [hu_ae_slice, ae_restrict_mem hK.measurableSet] with x hx hxK
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      have hsub : ∀ᵐ w ∂μ,
          ‖u (x - mollifierScale n • w) *
            (⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
                ∇ ρ₁ w⟫_ℝ +
              (LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w)) -
                LinearMap.trace ℝ E (fderiv ℝ b x)) * ρ₁ w)‖ₑ ≤
            ENNReal.ofReal (U * δ) *
              (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ + ‖TauCeti.traceCLM ℝ E‖ₑ * ‖ρ₁ w‖ₑ) := by
        filter_upwards [hx] with w hw
        by_cases hw1 : ‖w‖ ≤ 1
        · have hx_in : x ∈ cthickening 1 K := self_subset_cthickening K hxK
          have hclose : ∀ s ∈ Icc (0 : ℝ) 1,
              ‖fderiv ℝ b (x - (1 - s) • (mollifierScale n • w)) - fderiv ℝ b x‖ ≤ δ := by
            intro s hs
            have hnorm_step : ‖(1 - s) • (mollifierScale n • w)‖ =
                (1 - s) * (mollifierScale n * ‖w‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2), norm_smul,
                Real.norm_eq_abs, abs_of_nonneg (mollifierScale_pos n).le]
            have hdist : dist (x - (1 - s) • (mollifierScale n • w)) x < r := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_step]
              have hsw : mollifierScale n * ‖w‖ ≤ mollifierScale n :=
                mul_le_of_le_one_right (mollifierScale_pos n).le hw1
              exact (show (1 - s) * (mollifierScale n * ‖w‖) ≤ mollifierScale n by
                nlinarith [hs.1, hs.2, mollifierScale_pos n]).trans_lt hrn
            have hmem_s : x - (1 - s) • (mollifierScale n • w) ∈ cthickening 1 K := by
              refine mem_cthickening_of_dist_le _ x 1 _ hxK ?_
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_step]
              have hsw : mollifierScale n * ‖w‖ ≤ 1 := by
                nlinarith [mollifierScale_pos n, mollifierScale_le_one n, norm_nonneg w]
              nlinarith [hs.1, hs.2, mollifierScale_pos n, norm_nonneg w]
            simpa [dist_eq_norm] using (huc_r _ hmem_s _ hx_in hdist).le
          have hdq : ‖(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) -
              fderiv ℝ b x w‖ ≤ δ * ‖w‖ := by
            set ε := mollifierScale n; have hε : 0 < ε := mollifierScale_pos n
            set γ : ℝ → E := fun s ↦ x - (1 - s) • (ε • w)
            have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (ε • w) s := fun s ↦ by
              simpa [γ] using (((hasDerivAt_id s).const_sub 1).smul_const (ε • w)).const_sub x
            have hcont_int : Continuous (fun s : ℝ ↦ fderiv ℝ b (γ s) (ε • w)) :=
              (ContinuousLinearMap.apply ℝ E (ε • w)).continuous.comp
                (hfd_cont.comp (continuous_const.sub ((continuous_const.sub continuous_id).smul
                  continuous_const)))
            have hcont_w : Continuous (fun s : ℝ ↦ fderiv ℝ b (γ s) w) :=
              (ContinuousLinearMap.apply ℝ E w).continuous.comp
                (hfd_cont.comp (continuous_const.sub ((continuous_const.sub continuous_id).smul
                  continuous_const)))
            have hftc : ∫ s in (0 : ℝ)..1, fderiv ℝ b (γ s) (ε • w) = b x - b (x - ε • w) := by
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun s _ ↦ (hb.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s
                  (hγ_deriv s)) (hcont_int.intervalIntegrable 0 1)]; simp [γ]
            have hsub_eq : ε⁻¹ • (b x - b (x - ε • w)) - fderiv ℝ b x w =
                ∫ s in Icc (0 : ℝ) 1, (fderiv ℝ b (γ s) - fderiv ℝ b x) w := by
              have h1 : ε⁻¹ • (b x - b (x - ε • w)) =
                  ∫ s in Icc (0 : ℝ) 1, fderiv ℝ b (γ s) w := by
                rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
                  ← integral_Icc_eq_integral_Ioc, ← integral_smul]
                exact integral_congr_ae (ae_of_all _ fun s ↦ by
                  dsimp only; rw [← map_smul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul])
              have h2 : fderiv ℝ b x w = ∫ _ in Icc (0 : ℝ) 1, fderiv ℝ b x w := by
                simp [Measure.real, Real.volume_Icc]
              rw [h1, h2, ← integral_sub hcont_w.integrableOn_Icc
                (integrableOn_const measure_Icc_lt_top.ne)]; rfl
            rw [hsub_eq]
            refine (norm_integral_le_of_norm_le (integrableOn_const (C := δ * ‖w‖)
              measure_Icc_lt_top.ne) ?_).trans_eq (by simp [Measure.real, Real.volume_Icc])
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact ((fderiv ℝ b (γ s) - fderiv ℝ b x).le_opNorm w).trans
              (mul_le_mul_of_nonneg_right (hclose s hs) (norm_nonneg w))
          have htr_diff : ‖LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w)) -
              LinearMap.trace ℝ E (fderiv ℝ b x)‖ ≤ ‖TauCeti.traceCLM ℝ E‖ * δ := by
            have hcl : LinearMap.trace ℝ E (fderiv ℝ b (x - mollifierScale n • w)) -
                LinearMap.trace ℝ E (fderiv ℝ b x) =
                TauCeti.traceCLM ℝ E (fderiv ℝ b (x - mollifierScale n • w) - fderiv ℝ b x) := by
              simp [map_sub]
            rw [hcl]
            exact ((TauCeti.traceCLM ℝ E).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (by simpa using hclose 0 ⟨le_rfl, zero_le_one⟩)
                (norm_nonneg _))
          rw [eNorm_mul, ENNReal.ofReal_mul hU, mul_assoc]
          refine mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_mono hw) ?_
          rw [mul_add]; refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hδ_pos.le]
            exact ENNReal.ofReal_mono ((norm_inner_le_norm _ _).trans
              (by nlinarith [norm_nonneg (∇ ρ₁ w)]))
          · rw [eNorm_mul, ← mul_assoc]; gcongr
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hδ_pos.le]
            exact ENNReal.ofReal_mono (by rw [mul_comm]; exact htr_diff)
        · obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall (μ := μ)
            zero_lt_one (by simpa [mem_closedBall_zero_iff] using hw1)
          simp [ρ₁, h1, h2]
      refine (lintegral_mono_ae hsub).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (show Measurable (fun a : E ↦ ‖a‖ₑ * ‖∇ ρ₁ a‖ₑ) from
          continuous_eNorm.measurable.mul hgrad_cont.measurable.eNorm),
        lintegral_const_mul _ hρ₁_cont.measurable.eNorm,
        lintegral_enorm_mollifierBump_one, mul_one, lintegral_commutatorConst_eq,
        ← ENNReal.ofReal_mul (by positivity)]
    refine (lintegral_mono_ae hpt2).trans ?_; rw [setLIntegral_const]
    by_cases htop : η = ∞
    · subst htop; exact le_top
    · rw [← ENNReal.ofReal_toReal hK_fin, ← ENNReal.ofReal_mul (by
          have := commutatorConst_nonneg μ; positivity), ← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_mono ?_
      have hδ_le : δ ≤ η.toReal / M := by simp only [δ, htop, ↓reduceIte]; exact min_le_right _ _
      have hη_nn : 0 ≤ η.toReal := ENNReal.toReal_nonneg
      calc U * δ * commutatorConst μ * (μ K).toReal
          = δ * (U * commutatorConst μ * (μ K).toReal) := by ring
        _ ≤ (η.toReal / M) * M := mul_le_mul hδ_le (by
              dsimp only [M]; nlinarith [ENNReal.toReal_nonneg (a := μ K)])
            (by have := commutatorConst_nonneg μ; positivity) (div_nonneg hη_nn hM_pos.le)
        _ = η.toReal := div_mul_cancel₀ _ hM_pos.ne'
  -- Combine `I₁` and `I₂`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim1.add hlim2)
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
  have htri : ∀ x : E,
      ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) b (fderiv ℝ b) u x‖ₑ ≤
        ‖I₁ n x‖ₑ + ‖I₂ n x‖ₑ := fun x ↦ by rw [hsplit n x]; exact eNorm_add_le _ _
  have hmI1 : AEMeasurable (fun x ↦ ‖I₁ n x‖ₑ) (μ.restrict K) := by
    set u' := hu_meas.mk u
    have hu_eq : ∀ᵐ x ∂μ.restrict K, I₁ n x =
        ∫ w, (u' (x - mollifierScale n • w) - u' x) *
          (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b x) * ρ₁ w) ∂μ := by
      have hqmp := quasiMeasurePreserving_fst_sub_smul (μ := μ) (mollifierScale n) K
      have hqmp_id : QuasiMeasurePreserving (id : E → E) (μ.restrict K) μ :=
        (MeasurePreserving.id μ).quasiMeasurePreserving.mono_left
          Measure.restrict_le_self.absolutelyContinuous
      filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hu_meas.ae_eq_mk),
        hqmp_id.ae hu_meas.ae_eq_mk] with x hx1 hx2
      refine integral_congr_ae ?_; filter_upwards [hx1] with w hw
      simp only [id_eq] at hx2; rw [hw, hx2]
    refine (AEStronglyMeasurable.congr ?_ (EventuallyEq.symm hu_eq)).eNorm
    have hsm : StronglyMeasurable (fun p : E × E ↦
        (u' (p.1 - mollifierScale n • p.2) - u' p.1) *
          (⟪fderiv ℝ b p.1 p.2, ∇ ρ₁ p.2⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b p.1) * ρ₁ p.2)) := by
      have hsm1 : StronglyMeasurable (fun p : E × E ↦ u' (p.1 - mollifierScale n • p.2)) :=
        hu_meas.stronglyMeasurable_mk.comp_measurable
          (measurable_fst.sub (measurable_snd.const_smul (mollifierScale n)))
      have hsm2 : StronglyMeasurable (fun p : E × E ↦ u' p.1) :=
        hu_meas.stronglyMeasurable_mk.comp_measurable measurable_fst
      have hcont_tr : Continuous (fun p : E × E ↦ LinearMap.trace ℝ E (fderiv ℝ b p.1)) := by
        simp_rw [← TauCeti.traceCLM_apply]
        exact (TauCeti.traceCLM ℝ E).continuous.comp (hfd_cont.comp continuous_fst)
      have hcont_ker : Continuous (fun p : E × E ↦
          ⟪fderiv ℝ b p.1 p.2, ∇ ρ₁ p.2⟫_ℝ + LinearMap.trace ℝ E (fderiv ℝ b p.1) * ρ₁ p.2) :=
        (continuous_inner.comp (((hfd_cont.comp continuous_fst).clm_apply continuous_snd).prodMk
          (hgrad_cont.comp continuous_snd))).add (hcont_tr.mul (hρ₁_cont.comp continuous_snd))
      exact (hsm1.sub hsm2).mul hcont_ker.stronglyMeasurable
    exact hsm.integral_prod_right'.aestronglyMeasurable
  exact (lintegral_mono htri).trans_eq (lintegral_add_left' hmI1 _)

/-- **Spatial Friedrichs Commutator Lemma**: for any `W^{1,1}_loc` vector field `b` with weak
derivative `Db` and any essentially bounded `u`, the commutators `R_{1/(n+1)}(b, Db, u)` converge
to `0` in `L¹(K)` for every compact set `K ⊆ E`. -/
theorem tendsto_setLIntegral_friedrichsCommutator {μ : Measure E} [μ.IsAddHaarMeasure]
    {b : E → E} {Db : E → E →L[ℝ] E} (hb : TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) b Db)
    {u : E → ℝ} {U : ℝ} (hU : 0 ≤ U) (hu_meas : AEStronglyMeasurable u μ)
    (hu_le : ∀ᵐ y ∂μ, ‖u y‖ ≤ U) {K : Set E} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦
        ∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) b Db u x‖ₑ ∂μ)
      atTop (𝓝 0) := by
  have hb_loc : LocallyIntegrable b μ := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn
  have hDb_loc : LocallyIntegrable Db μ := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv
  set φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  have hφ : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  set b_m : ℕ → E → E := fun m ↦ (φ m).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] b
  set Db_m : ℕ → E → E →L[ℝ] E := fun m ↦ (φ m).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Db
  have hbm_eq : ∀ m, b_m m = b ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] (φ m).normed μ :=
    fun m ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)).symm
  have hDbm_eq : ∀ m, Db_m m = Db ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] (φ m).normed μ :=
    fun m ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)).symm
  have hbm_cd : ∀ m, ContDiff ℝ 1 (b_m m) := fun m ↦
    hbm_eq m ▸ (φ m).hasCompactSupport_normed.contDiff_convolution_right _ hb_loc
      ((φ m).contDiff_normed (n := 1))
  have hbm_fd : ∀ m, fderiv ℝ (b_m m) = Db_m m := fun m ↦ funext fun x ↦ by
    rw [hbm_eq m, hDbm_eq m]
    exact hb.fderiv_convolution_right hb_loc hDb_loc _ (φ m).contDiff_normed
      (φ m).hasCompactSupport_normed x fun _ _ ↦ trivial
  have hbm_wf : ∀ m, TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (b_m m) (Db_m m) := fun m ↦ by
    rw [← hbm_fd m]
    exact TauCeti.hasWeakFDerivOn_of_differentiableOn
      (((hbm_cd m).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ (hbm_cd m).differentiable one_ne_zero x)
  have hint_comm : ∀ (n : ℕ) (g : E → E) (Dg : E → E →L[ℝ] E),
      LocallyIntegrable g μ → LocallyIntegrable Dg μ → ∀ x : E,
      Integrable (fun y ↦ u y * (⟪g x - g y,
          ∇ ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ) (x - y)⟫_ℝ +
        LinearMap.trace ℝ E (Dg y) *
          (mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ (x - y))) μ := by
    intro n g Dg hg hDg x
    set ε := mollifierScale n; have hε := mollifierScale_pos n
    set ρ := (mollifierBump (E := E) ε hε).normed μ
    have hgrad_c : Continuous (fun y ↦ ∇ ρ (x - y)) :=
      (continuous_gradient_mollifierBump_normed ε hε).comp (continuous_const.sub continuous_id)
    have hρ_c : Continuous (fun y ↦ ρ (x - y)) :=
      (mollifierBump ε hε).continuous_normed.comp (continuous_const.sub continuous_id)
    have hcpt_g : HasCompactSupport (fun y ↦ ∇ ρ (x - y)) :=
      (hasCompactSupport_gradient_mollifierBump_normed ε hε).comp_homeomorph (Homeomorph.subLeft x)
    have hcpt_ρ : HasCompactSupport (fun y ↦ ρ (x - y)) :=
      (mollifierBump ε hε).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    obtain ⟨Cg, hCg⟩ := hgrad_c.bounded_above_of_compact_support hcpt_g
    obtain ⟨Cρ, hCρ⟩ := hρ_c.bounded_above_of_compact_support hcpt_ρ
    have hi1 : Integrable (fun y ↦ ⟪g x - g y, ∇ ρ (x - y)⟫_ℝ) μ := by
      refine (integrableOn_iff_integrable_of_support_subset
        (s := tsupport (fun y ↦ ∇ ρ (x - y))) fun y hy ↦ by
          by_contra h; exact hy (by simp [image_eq_zero_of_notMem_tsupport h])).mp ?_
      have hloc_sub : LocallyIntegrable (fun y ↦ g x - g y) μ :=
        (locallyIntegrable_const (g x)).sub hg
      refine ((hloc_sub.integrableOn_isCompact hcpt_g).norm.const_mul (max Cg 0)).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hloc_sub.aestronglyMeasurable.restrict.prodMk hgrad_c.aestronglyMeasurable))
        (ae_of_all _ fun y ↦ (norm_inner_le_norm _ _).trans ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hCg y).trans (le_max_left _ _)) (norm_nonneg _)
    have hi2 : Integrable (fun y ↦ LinearMap.trace ℝ E (Dg y) * ρ (x - y)) μ := by
      refine (integrableOn_iff_integrable_of_support_subset
        (s := tsupport (fun y ↦ ρ (x - y))) fun y hy ↦ by
          by_contra h; exact hy (by simp [image_eq_zero_of_notMem_tsupport h])).mp ?_
      have htr_loc : LocallyIntegrable (fun y ↦ LinearMap.trace ℝ E (Dg y)) μ := by
        simpa [Function.comp_def] using
          locallyIntegrableOn_univ.mp ((TauCeti.traceCLM ℝ E).locallyIntegrableOn_comp
            (locallyIntegrableOn_univ.mpr hDg))
      refine ((htr_loc.integrableOn_isCompact hcpt_ρ).norm.const_mul (max Cρ 0)).mono'
        (htr_loc.aestronglyMeasurable.restrict.mul hρ_c.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hCρ y).trans (le_max_left _ _)) (norm_nonneg _))
    exact (hi1.add hi2).bdd_mul hu_meas hu_le
  rw [ENNReal.tendsto_atTop_zero]; intro η hη
  by_cases htop : η = ∞
  · exact ⟨0, fun _ _ ↦ htop ▸ le_top⟩
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by simp)
  have hlim_Db := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hDb_loc
    (hK.cthickening (r := 1))
  have hlim_err : Tendsto (fun m ↦ ENNReal.ofReal (U * commutatorConst μ) *
      ∫⁻ y in cthickening 1 K, ‖Db_m m y - Db y‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim_Db (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨m, hm⟩ := (hlim_err.eventually (gt_mem_nhds hη2)).exists
  have hsm_lim := tendsto_setLIntegral_friedrichsCommutator_of_contDiff
    (hbm_cd m) hU hu_meas hu_le hK
  rw [hbm_fd m] at hsm_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsm_lim.eventually (gt_mem_nhds hη2))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hDbm_loc : LocallyIntegrable (Db_m m) μ :=
    hbm_fd m ▸ ((hbm_cd m).continuous_fderiv one_ne_zero).locallyIntegrable
  have hsplit_m : ∀ x : E,
      friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) b Db u x =
        friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
          (b - b_m m) (Db - Db_m m) u x +
        friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) (b_m m) (Db_m m) u x :=
    fun x ↦ by
      dsimp only [friedrichsCommutator]
      rw [← integral_add
        (hint_comm n (b - b_m m) (Db - Db_m m)
          (hb_loc.sub (hbm_cd m).continuous.locallyIntegrable) (hDb_loc.sub hDbm_loc) x)
        (hint_comm n (b_m m) (Db_m m) (hbm_cd m).continuous.locallyIntegrable hDbm_loc x)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [Pi.sub_apply, ContinuousLinearMap.toLinearMap_sub, map_sub, inner_sub_left]
        ring)
  have hmeas_diff : AEMeasurable (fun x ↦
      ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
        (b - b_m m) (Db - Db_m m) u x‖ₑ) (μ.restrict K) := by
    set g := b - b_m m; set Dg := Db - Db_m m
    have hg_loc : LocallyIntegrable g μ := hb_loc.sub (hbm_cd m).continuous.locallyIntegrable
    have hDg_loc : LocallyIntegrable Dg μ := hDb_loc.sub hDbm_loc
    set g' := hg_loc.aestronglyMeasurable.mk g; set Dg' := hDg_loc.aestronglyMeasurable.mk Dg
    set u' := hu_meas.mk u
    have hae_x : ∀ᵐ x ∂μ.restrict K,
        friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) g Dg u x =
          friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) g' Dg' u' x := by
      filter_upwards [ae_restrict_of_ae hg_loc.aestronglyMeasurable.ae_eq_mk] with x hx
      refine integral_congr_ae ?_
      filter_upwards [hu_meas.ae_eq_mk, hg_loc.aestronglyMeasurable.ae_eq_mk,
        hDg_loc.aestronglyMeasurable.ae_eq_mk] with y hy1 hy2 hy3
      rw [hx, hy1, hy2, hy3]
    refine (AEStronglyMeasurable.congr ?_ (EventuallyEq.symm hae_x)).eNorm
    have hsm : StronglyMeasurable (fun p : E × E ↦
        u' p.2 * (⟪g' p.1 - g' p.2,
            ∇ ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ) (p.1 - p.2)⟫_ℝ +
          LinearMap.trace ℝ E (Dg' p.2) *
            (mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ (p.1 - p.2))) := by
      have h1 : StronglyMeasurable (fun p : E × E ↦ u' p.2) :=
        hu_meas.stronglyMeasurable_mk.comp_measurable measurable_snd
      have h2 : StronglyMeasurable (fun p : E × E ↦ g' p.1) :=
        hg_loc.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_fst
      have h3 : StronglyMeasurable (fun p : E × E ↦ g' p.2) :=
        hg_loc.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd
      have hc_sub : Continuous (fun p : E × E ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
      have h4 := (continuous_gradient_mollifierBump_normed (μ := μ)
        (mollifierScale n) (mollifierScale_pos n)).comp hc_sub
      have h5 : StronglyMeasurable (fun p : E × E ↦ LinearMap.trace ℝ E (Dg' p.2)) := by
        simp_rw [← TauCeti.traceCLM_apply]
        exact (TauCeti.traceCLM ℝ E).continuous.comp_stronglyMeasurable
          (hDg_loc.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
      have h6 := ((mollifierBump (E := E) (mollifierScale n)
        (mollifierScale_pos n)).continuous_normed (μ := μ)).comp hc_sub
      exact h1.mul ((continuous_inner.comp_stronglyMeasurable
        ((h2.sub h3).prodMk h4.stronglyMeasurable)).add (h5.mul h6.stronglyMeasurable))
    exact hsm.integral_prod_right'.aestronglyMeasurable
  have h1 := setLIntegral_enorm_friedrichsCommutator_le (hb.sub (hbm_wf m)) hU hu_le hK
    (mollifierScale_pos n) (mollifierScale_le_one n)
  have h1' : ∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
      (b - b_m m) (Db - Db_m m) u x‖ₑ ∂μ ≤ η / 2 :=
    h1.trans (le_of_lt (by simpa only [Pi.sub_apply, eNorm_sub_rev (Db _)] using hm))
  have h2' : ∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
      (b_m m) (Db_m m) u x‖ₑ ∂μ ≤ η / 2 := (hN n hn).le
  calc ∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n) b Db u x‖ₑ ∂μ
      ≤ ∫⁻ x in K, (‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
            (b - b_m m) (Db - Db_m m) u x‖ₑ +
          ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
            (b_m m) (Db_m m) u x‖ₑ) ∂μ :=
        lintegral_mono fun x ↦ by rw [hsplit_m x]; exact eNorm_add_le _ _
    _ = (∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
            (b - b_m m) (Db - Db_m m) u x‖ₑ ∂μ) +
          ∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
            (b_m m) (Db_m m) u x‖ₑ ∂μ := lintegral_add_left' hmeas_diff _
    _ ≤ η / 2 + η / 2 := add_le_add h1' h2'
    _ = η := ENNReal.add_halves η

/-- Joint measurability of the spacetime Friedrichs commutator on `(0, T) × E`. -/
theorem aestronglyMeasurable_friedrichsCommutator_spacetime {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E} {u : ℝ × E → ℝ}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hu_meas : AEStronglyMeasurable u ((volume.restrict (Ioo 0 T)).prod μ))
    (ε : ℝ) (hε : 0 < ε) :
    AEStronglyMeasurable
      (fun p : ℝ × E ↦ friedrichsCommutator μ ε hε (fun x ↦ b (p.1, x))
        (fun x ↦ Db (p.1, x)) (fun x ↦ u (p.1, x)) p.2)
      ((volume.restrict (Ioo 0 T)).prod μ) := by
  set b' := hb_meas.mk b; set Db' := hDb_meas.mk Db; set u' := hu_meas.mk u
  have hae : (fun p : ℝ × E ↦ friedrichsCommutator μ ε hε (fun x ↦ b (p.1, x))
      (fun x ↦ Db (p.1, x)) (fun x ↦ u (p.1, x)) p.2) =ᵐ[(volume.restrict (Ioo 0 T)).prod μ]
      fun p : ℝ × E ↦ friedrichsCommutator μ ε hε (fun x ↦ b' (p.1, x))
        (fun x ↦ Db' (p.1, x)) (fun x ↦ u' (p.1, x)) p.2 := by
    have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∀ᵐ y ∂μ, b (t, y) = b' (t, y)) ∧
        (∀ᵐ y ∂μ, Db (t, y) = Db' (t, y)) ∧
        (∀ᵐ y ∂μ, u (t, y) = u' (t, y)) :=
      (Measure.ae_ae_of_ae_prod hb_meas.ae_eq_mk).and
        ((Measure.ae_ae_of_ae_prod hDb_meas.ae_eq_mk).and
          (Measure.ae_ae_of_ae_prod hu_meas.ae_eq_mk))
    have hlift := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T))
      (ν := μ)).ae hslice
    filter_upwards [hb_meas.ae_eq_mk, hlift] with ⟨t, x⟩ hp ⟨hb_y, hDb_y, hu_y⟩
    refine integral_congr_ae ?_; filter_upwards [hb_y, hDb_y, hu_y] with y hy1 hy2 hy3
    rw [hp, hy1, hy2, hy3]
  refine AEStronglyMeasurable.congr ?_ hae.symm
  have hsm : StronglyMeasurable (fun q : (ℝ × E) × E ↦
      u' (q.1.1, q.2) * (⟪b' q.1 - b' (q.1.1, q.2),
          ∇ ((mollifierBump ε hε).normed μ) (q.1.2 - q.2)⟫_ℝ +
        LinearMap.trace ℝ E (Db' (q.1.1, q.2)) *
          (mollifierBump ε hε).normed μ (q.1.2 - q.2))) := by
    have hm_t2 : Measurable (fun q : (ℝ × E) × E ↦ (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hc_sub : Continuous (fun q : (ℝ × E) × E ↦ q.1.2 - q.2) :=
      (continuous_snd.comp continuous_fst).sub continuous_snd
    have h1 := hu_meas.stronglyMeasurable_mk.comp_measurable hm_t2
    have h2 := hb_meas.stronglyMeasurable_mk.comp_measurable
      (measurable_fst : Measurable (Prod.fst : (ℝ × E) × E → ℝ × E))
    have h3 := hb_meas.stronglyMeasurable_mk.comp_measurable hm_t2
    have h4 := (continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp hc_sub
    have h5 : StronglyMeasurable
        (fun q : (ℝ × E) × E ↦ LinearMap.trace ℝ E (Db' (q.1.1, q.2))) := by
      simp_rw [← TauCeti.traceCLM_apply]
      exact (TauCeti.traceCLM ℝ E).continuous.comp_stronglyMeasurable
        (hDb_meas.stronglyMeasurable_mk.comp_measurable hm_t2)
    have h6 := ((mollifierBump (E := E) ε hε).continuous_normed (μ := μ)).comp hc_sub
    exact h1.mul ((continuous_inner.comp_stronglyMeasurable
      ((h2.sub h3).prodMk h4.stronglyMeasurable)).add (h5.mul h6.stronglyMeasurable))
  exact hsm.integral_prod_right'.aestronglyMeasurable

/-- Integrability of the spacetime Friedrichs commutator on `(0, T) × K` for every compact `K`
and `0 < ε ≤ 1`. -/
theorem integrableOn_friedrichsCommutator_spacetime {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E} {u : ℝ × E → ℝ}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn
      (fun p : ℝ × E ↦ friedrichsCommutator μ ε hε (fun x ↦ b (p.1, x))
        (fun x ↦ Db (p.1, x)) (fun x ↦ u (p.1, x)) p.2)
      (Ioo 0 T ×ˢ K) (volume.prod μ) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg; have hu_le := memLp_top_ae_norm_le hu
  have hmeas := (aestronglyMeasurable_friedrichsCommutator_spacetime hb_meas hDb_meas
    hu.aestronglyMeasurable ε hε).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫⁻ x in K, ‖friedrichsCommutator μ ε hε (fun x ↦ b (t, x))
        (fun x ↦ Db (t, x)) (fun x ↦ u (t, x)) x‖ₑ ∂μ ≤
        ENNReal.ofReal (U * commutatorConst μ) * ∫⁻ y in cthickening 1 K, ‖Db (t, y)‖ₑ ∂μ := by
    filter_upwards [hDb_weak, Measure.ae_ae_of_ae_prod hu_le] with t htw htu
    exact setLIntegral_enorm_friedrichsCommutator_le htw hU htu hK hε hε1
  have hDb_fin : (∫⁻ t in Ioo 0 T, (∫⁻ y in cthickening 1 K, ‖Db (t, y)‖ₑ ∂μ) ∂volume) < ∞ := by
    have hDbK1 := hDb_int (cthickening 1 K) hK.cthickening
    rw [IntegrableOn, ← Measure.prod_restrict] at hDbK1
    simpa [HasFiniteIntegral, lintegral_prod _ hDbK1.aestronglyMeasurable.eNorm] using hDbK1.2
  calc ∫⁻ t in Ioo 0 T, (∫⁻ x in K, ‖friedrichsCommutator μ ε hε (fun x ↦ b (t, x))
          (fun x ↦ Db (t, x)) (fun x ↦ u (t, x)) x‖ₑ ∂μ) ∂volume
      ≤ ∫⁻ t in Ioo 0 T, ENNReal.ofReal (U * commutatorConst μ) *
          (∫⁻ y in cthickening 1 K, ‖Db (t, y)‖ₑ ∂μ) ∂volume := lintegral_mono_ae hbound
    _ = ENNReal.ofReal (U * commutatorConst μ) *
          ∫⁻ t in Ioo 0 T, (∫⁻ y in cthickening 1 K, ‖Db (t, y)‖ₑ ∂μ) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDb_fin

/-- **Spacetime Friedrichs Commutator Lemma**: for a DiPerna–Lions velocity field `(b, Db)` and
bounded `u`, the commutators `R_{1/(n+1)}(t, x)` converge to `0` in `L¹((0, T) × K)` for every
compact set `K ⊆ E`. -/
theorem tendsto_integral_norm_friedrichsCommutator_spacetime {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E} {u : ℝ × E → ℝ}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦
        ∫ p in Ioo 0 T ×ˢ K,
          ‖friedrichsCommutator μ (mollifierScale n) (mollifierScale_pos n)
            (fun x ↦ b (p.1, x)) (fun x ↦ Db (p.1, x)) (fun x ↦ u (p.1, x)) p.2‖
          ∂(volume.prod μ))
      atTop (𝓝 0) := by
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg; have hu_le := memLp_top_ae_norm_le hu
  have hu_slice_meas : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x ↦ u (t, x)) μ :=
    (Measure.ae_ae_of_ae_prod hu.aestronglyMeasurable.ae_eq_mk).mono fun t ht ↦
      ⟨fun x ↦ hu.aestronglyMeasurable.mk u (t, x),
        hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht⟩
  have hDbK1 : Integrable Db ((volume.restrict (Ioo 0 T)).prod (μ.restrict (cthickening 1 K))) := by
    simpa [IntegrableOn, ← Measure.prod_restrict] using hDb_int (cthickening 1 K) hK.cthickening
  set F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ∫⁻ x in K, ‖friedrichsCommutator μ (mollifierScale n)
    (mollifierScale_pos n) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)) (fun x ↦ u (t, x)) x‖ₑ ∂μ
  set G : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (U * commutatorConst μ) * ∫⁻ y in cthickening 1 K, ‖Db (t, y)‖ₑ ∂μ
  have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Ioo 0 T)) := fun n ↦
    ((aestronglyMeasurable_friedrichsCommutator_spacetime hb_meas hDb_meas
      hu.aestronglyMeasurable (mollifierScale n) (mollifierScale_pos n)).mono_measure
        (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))).eNorm.lintegral_prod_right'
  have hF_le : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), F n t ≤ G t := fun n ↦ by
    filter_upwards [hDb_weak, Measure.ae_ae_of_ae_prod hu_le] with t htw htu
    exact setLIntegral_enorm_friedrichsCommutator_le htw hU htu hK
      (mollifierScale_pos n) (mollifierScale_le_one n)
  have hG_fin : ∫⁻ t in Ioo 0 T, G t ∂volume ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hfin : (∫⁻ t in Ioo 0 T, (∫⁻ y in cthickening 1 K, ‖Db (t, y)‖ₑ ∂μ) ∂volume) < ∞ := by
      simpa [HasFiniteIntegral, lintegral_prod _ hDbK1.aestronglyMeasurable.eNorm] using hDbK1.2
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
    filter_upwards [hDb_weak, hu_slice_meas, Measure.ae_ae_of_ae_prod hu_le] with t htw htm htu
    exact tendsto_setLIntegral_friedrichsCommutator htw hU htm htu hK
  have hlint_lim : Tendsto (fun n ↦ ∫⁻ t in Ioo 0 T, F n t ∂volume) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' G hF_meas hF_le hG_fin hF_lim
  have hreal_lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlint_lim
  simp only [ENNReal.toReal_zero, Function.comp_def] at hreal_lim
  refine hreal_lim.congr fun n ↦ ?_
  have hint := integrableOn_friedrichsCommutator_spacetime hb_meas hDb_meas hDb_weak hDb_int hu hK
    (mollifierScale_pos n) (mollifierScale_le_one n)
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]; congr 1
  rw [IntegrableOn, ← Measure.prod_restrict] at hint; rw [← Measure.prod_restrict]
  exact (lintegral_prod _ hint.aestronglyMeasurable.eNorm).symm

end CommutatorConvergence

end MeasureTheory
