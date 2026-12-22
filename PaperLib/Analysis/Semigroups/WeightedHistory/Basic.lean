module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weighted Past-History $L^2$ Spaces, Integral Pairings, and Volterra Operators

This module constructs the weighted past-history Hilbert space $L^2_\kappa((0, \infty); H)$ for a
real Hilbert space $H$ and a continuous, integrable, strictly positive, antitone memory kernel
$\kappa : [0, \infty) \to (0, \infty)$, together with bounded constant, integral, multiplier, and
exponential Volterra operators, proved under standard Lean axioms:

1. **Weighted history measure and kernel predicates**: `weightedHistoryMeasure κ`,
   `IsWeightedHistoryKernel κ`, and `IsExponentialDampingKernel κ κ' δ`, with mutual absolute
   continuity relative to `volume.restrict (Ioi 0)`, exponential decay `κ(s) ≤ κ(0) e^{-δ s}`, and
   improper integral identities `∫₀^∞ κ'(s) ds = -κ(0)`.
2. **Weighted $L^2_\kappa$ inner products, local restrictions, and integral maps**:
   `inner_lp_weightedHistoryMeasure`, `norm_sq_lp_weightedHistoryMeasure`, local $L^2$/$L^1$
   restrictions on `(0, R]`, the constant embedding `weightedHistoryConstL`, and the weighted
   integral map `weightedHistoryIntegralL` (`η ↦ ∫₀^∞ κ(s) η(s) ds`) with adjointness and
   continuous-linear-map commutation.
3. **Exponential Volterra and $(1 - e^{-s})$ operators**: `weightedHistoryVolterraL`
   (`(V f)(s) = ∫₀^s e^{y - s} f(y) dy`) with contraction norm bound `‖V f‖ ≤ ‖f‖`, and
   `weightedHistoryOneSubExpL` (`x ↦ (s ↦ (1 - e^{-s}) x)`).

## Main declarations

* `WeightedHistory.weightedHistoryMeasure`, `WeightedHistory.IsWeightedHistoryKernel`,
  `WeightedHistory.IsExponentialDampingKernel`,
  `WeightedHistory.IsExponentialDampingKernel.integral_neg_κ'_Ioi`.
* `WeightedHistory.inner_lp_weightedHistoryMeasure`,
  `WeightedHistory.norm_sq_lp_weightedHistoryMeasure`,
  `WeightedHistory.weightedHistoryConstL`,
  `WeightedHistory.weightedHistoryIntegralL`.
* `WeightedHistory.weightedHistoryVolterraFun`,
  `WeightedHistory.weightedHistoryVolterraL`,
  `WeightedHistory.weightedHistoryOneSubExpL`.
* `WeightedHistory.isExponentialDampingKernel_exp`.

## References

* Afaf Ahmima, Abdelfeteh Fareh, *On the time behavior of a porous thermoelastic system with
  only thermal dissipation given by Gurtin–Pipkin law*, arXiv:2307.04697 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace WeightedHistory

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have hle := sq_le_sq.mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at hle

/-! ### Section 1: Weighted history measure and kernels -/

section MeasureAndKernels

/-- The weighted Lebesgue measure `κ(s) ds` supported on `(0, ∞)`. -/
def weightedHistoryMeasure (κ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (κ s)

/-- Definitional formula for `weightedHistoryMeasure`. -/
theorem weightedHistoryMeasure_def (κ : ℝ → ℝ) :
    weightedHistoryMeasure κ =
      (volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (κ s) := by
  rw [weightedHistoryMeasure]

/-- Kernel predicate for the weighted past-history space $L^2_\kappa((0, \infty); H)$:
$\kappa$ is continuous on $[0, \infty)$, integrable on $(0, \infty)$, strictly positive on
$[0, \infty)$, and antitone on $[0, \infty)$. -/
def IsWeightedHistoryKernel (κ : ℝ → ℝ) : Prop :=
  ContinuousOn κ (Ici 0) ∧ IntegrableOn κ (Ioi 0) volume ∧
    (∀ s ≥ 0, 0 < κ s) ∧ AntitoneOn κ (Ici 0)

/-- Definitional unfolding of `IsWeightedHistoryKernel`. -/
theorem isWeightedHistoryKernel_def (κ : ℝ → ℝ) :
    IsWeightedHistoryKernel κ =
      (ContinuousOn κ (Ici 0) ∧ IntegrableOn κ (Ioi 0) volume ∧
        (∀ s ≥ 0, 0 < κ s) ∧ AntitoneOn κ (Ici 0)) := by
  rw [IsWeightedHistoryKernel]

/-- Logical unfolding of `IsWeightedHistoryKernel`. -/
@[simp, grind =]
theorem isWeightedHistoryKernel_iff (κ : ℝ → ℝ) :
    IsWeightedHistoryKernel κ ↔
      ContinuousOn κ (Ici 0) ∧ IntegrableOn κ (Ioi 0) volume ∧
        (∀ s ≥ 0, 0 < κ s) ∧ AntitoneOn κ (Ici 0) := by
  rw [isWeightedHistoryKernel_def]

/-- Kernel predicate for exponential damping of past history: `κ` is a weighted history kernel,
`δ > 0`, `κ` is differentiable on `(0, ∞)` with derivative `κ'`, and `κ'(s) ≤ -δ κ(s)` for all
`s ≥ 0`. -/
def IsExponentialDampingKernel (κ κ' : ℝ → ℝ) (δ : ℝ) : Prop :=
  IsWeightedHistoryKernel κ ∧ 0 < δ ∧ (∀ s > 0, HasDerivAt κ (κ' s) s) ∧
    ∀ s ≥ 0, κ' s ≤ -δ * κ s

/-- Definitional unfolding of `IsExponentialDampingKernel`. -/
theorem isExponentialDampingKernel_def (κ κ' : ℝ → ℝ) (δ : ℝ) :
    IsExponentialDampingKernel κ κ' δ =
      (IsWeightedHistoryKernel κ ∧ 0 < δ ∧ (∀ s > 0, HasDerivAt κ (κ' s) s) ∧
        ∀ s ≥ 0, κ' s ≤ -δ * κ s) := by
  rw [IsExponentialDampingKernel]

/-- Logical unfolding of `IsExponentialDampingKernel`. -/
@[simp, grind =]
theorem isExponentialDampingKernel_iff (κ κ' : ℝ → ℝ) (δ : ℝ) :
    IsExponentialDampingKernel κ κ' δ ↔
      IsWeightedHistoryKernel κ ∧ 0 < δ ∧ (∀ s > 0, HasDerivAt κ (κ' s) s) ∧
        ∀ s ≥ 0, κ' s ≤ -δ * κ s := by
  rw [isExponentialDampingKernel_def]

/-- The measure `weightedHistoryMeasure κ` is absolutely continuous with respect to Lebesgue
measure on `(0, ∞)`. -/
theorem weightedHistoryMeasure_absolutelyContinuous (κ : ℝ → ℝ) :
    weightedHistoryMeasure κ ≪ volume.restrict (Ioi 0) := by
  rw [weightedHistoryMeasure_def]
  exact withDensity_absolutelyContinuous _ _

namespace IsWeightedHistoryKernel

variable {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)

include hκ

/-- Continuity of `κ` on `[0, ∞)`. -/
theorem continuousOn : ContinuousOn κ (Ici 0) := hκ.1

/-- Integrability of `κ` on `(0, ∞)`. -/
theorem integrableOn : IntegrableOn κ (Ioi 0) volume := hκ.2.1

/-- Strict positivity of `κ` on `[0, ∞)`. -/
theorem pos {s : ℝ} (hs : 0 ≤ s) : 0 < κ s := hκ.2.2.1 s hs

/-- Nonnegativity of `κ` on `[0, ∞)`. -/
theorem nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ κ s := (hκ.pos hs).le

/-- Antitonicity of `κ` on `[0, ∞)`. -/
theorem antitoneOn : AntitoneOn κ (Ici 0) := hκ.2.2.2

/-- Almost-everywhere measurability of `κ` on `(0, ∞)`. -/
theorem aemeasurable : AEMeasurable κ (volume.restrict (Ioi 0)) :=
  (hκ.continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.aemeasurable

/-- Almost-everywhere measurability of `s ↦ ENNReal.ofReal (κ s)` on `(0, ∞)`. -/
theorem aemeasurable_ofReal :
    AEMeasurable (fun s ↦ ENNReal.ofReal (κ s)) (volume.restrict (Ioi 0)) :=
  hκ.aemeasurable.ennreal_ofReal

/-- Finiteness of `weightedHistoryMeasure κ`. -/
theorem isFiniteMeasure : IsFiniteMeasure (weightedHistoryMeasure κ) := by
  rw [weightedHistoryMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal hκ.integrableOn.hasFiniteIntegral

/-- Equivalence of `weightedHistoryMeasure κ`-a.e. properties and Lebesgue-a.e. properties on
`(0, ∞)`. -/
theorem ae_iff {p : ℝ → Prop} :
    (∀ᵐ s ∂weightedHistoryMeasure κ, p s) ↔ ∀ᵐ s ∂volume.restrict (Ioi 0), p s := by
  rw [weightedHistoryMeasure_def, ae_withDensity_iff' hκ.aemeasurable_ofReal]
  constructor <;> intro h
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with s hs hpos
    exact hs (ENNReal.ofReal_pos.2 (hκ.pos hpos.le)).ne'
  · filter_upwards [h] with s hs _
    exact hs

/-- Equivalence of a.e. function equality under `weightedHistoryMeasure κ` and
`volume.restrict (Ioi 0)`. -/
theorem ae_eq_iff {E : Type*} {f g : ℝ → E} :
    f =ᵐ[weightedHistoryMeasure κ] g ↔ f =ᵐ[volume.restrict (Ioi 0)] g :=
  hκ.ae_iff

/-- Absolute continuity of `volume.restrict (Ioi 0)` with respect to `weightedHistoryMeasure κ`. -/
theorem restrict_Ioi_absolutelyContinuous :
    volume.restrict (Ioi 0) ≪ weightedHistoryMeasure κ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
  rw [measure_eq_zero_iff_ae_notMem] at h0 ⊢
  exact hκ.ae_iff.mp h0

/-- Upper bound `κ s ≤ κ 0` for all `s ≥ 0`. -/
theorem le_κ_zero {s : ℝ} (hs : 0 ≤ s) : κ s ≤ κ 0 :=
  hκ.antitoneOn self_mem_Ici hs hs

/-- Strict positivity of the total mass `∫₀^∞ κ(s) ds`. -/
theorem integral_Ioi_pos : 0 < ∫ s in Ioi 0, κ s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support κ ∩ Ioi 0 := fun s hs ↦
      ⟨(hκ.pos hs.le).ne', hs⟩
    have hpos_meas : (0 : ENNReal) < volume (Ioi (0 : ℝ)) := by simp
    exact lt_of_lt_of_le hpos_meas (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hκ.nonneg hs.le
  · exact hκ.integrableOn

end IsWeightedHistoryKernel

namespace IsExponentialDampingKernel

variable {κ κ' : ℝ → ℝ} {δ : ℝ} (hκ : IsExponentialDampingKernel κ κ' δ)

include hκ

/-- Underlying weighted history kernel of an exponential damping kernel. -/
theorem kernel : IsWeightedHistoryKernel κ := hκ.1

/-- Strict positivity of the damping rate `δ`. -/
theorem delta_pos : 0 < δ := hκ.2.1

/-- Pointwise differentiability of `κ` on `(0, ∞)`. -/
theorem hasDerivAt {s : ℝ} (hs : 0 < s) : HasDerivAt κ (κ' s) s := hκ.2.2.1 s hs

/-- Differential damping inequality `κ'(s) ≤ -δ κ(s)` on `[0, ∞)`. -/
theorem deriv_le {s : ℝ} (hs : 0 ≤ s) : κ' s ≤ -δ * κ s := hκ.2.2.2 s hs

/-- Strict negativity of `κ'(s)` on `[0, ∞)`. -/
theorem κ'_neg {s : ℝ} (hs : 0 ≤ s) : κ' s < 0 := by
  have h1 := hκ.deriv_le hs
  have h2 : 0 < δ * κ s := mul_pos hκ.delta_pos (hκ.kernel.pos hs)
  linarith

/-- Nonpositivity of `κ'(s)` on `[0, ∞)`. -/
theorem κ'_nonpos {s : ℝ} (hs : 0 ≤ s) : κ' s ≤ 0 :=
  (hκ.κ'_neg hs).le

/-- Exponential upper bound `κ(s) ≤ κ(0) e^{-δ s}` for `s ≥ 0`. -/
theorem le_mul_exp {s : ℝ} (hs : 0 ≤ s) : κ s ≤ κ 0 * Real.exp (-δ * s) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (δ * t) * κ t
  have hcont : ContinuousOn f (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hκ.kernel.continuousOn
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have hd1 : HasDerivAt (fun t ↦ Real.exp (δ * t)) (Real.exp (δ * x) * δ) x := by
        simpa [mul_comm] using (hasDerivAt_id x |>.const_mul δ).exp
      exact (hd1.mul (hκ.hasDerivAt hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have hd1 : HasDerivAt (fun t ↦ Real.exp (δ * t)) (Real.exp (δ * x) * δ) x := by
        simpa [mul_comm] using (hasDerivAt_id x |>.const_mul δ).exp
      rw [(hd1.fun_mul (hκ.hasDerivAt hx')).deriv]
      have hle := hκ.deriv_le hx'.le
      have hexp : 0 ≤ Real.exp (δ * x) := (Real.exp_pos _).le
      rw [show Real.exp (δ * x) * δ * κ x + Real.exp (δ * x) * κ' x =
          Real.exp (δ * x) * (δ * κ x + κ' x) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hexp (by linarith)
  have hle : Real.exp (δ * s) * κ s ≤ κ 0 := by
    simpa [f] using hanti self_mem_Ici hs hs
  have hexp_pos : 0 < Real.exp (-δ * s) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hle hexp_pos.le
  have hcancel : Real.exp (δ * s) * κ s * Real.exp (-δ * s) = κ s := by
    calc Real.exp (δ * s) * κ s * Real.exp (-δ * s)
        = κ s * (Real.exp (δ * s) * Real.exp (-δ * s)) := by ring
      _ = κ s * Real.exp (δ * s + -δ * s) := by rw [← Real.exp_add]
      _ = κ s := by simp
  rwa [hcancel] at hmul

/-- Vanishing at infinity: `κ(s) → 0` as `s → ∞`. -/
theorem tendsto_atTop : Tendsto κ atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
    (h := fun s ↦ κ 0 * Real.exp (-δ * s)) tendsto_const_nhds ?_ ?_ ?_
  · have hlin : Tendsto (fun s : ℝ ↦ -δ * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hκ.delta_pos) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (κ 0)
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    exact hκ.kernel.nonneg hs
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    exact hκ.le_mul_exp hs

/-- Integrability of `κ'` on `(0, ∞)`. -/
theorem integrableOn_κ' : IntegrableOn κ' (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonpos (hκ.kernel.continuousOn 0 self_mem_Ici)
    (fun _ hs ↦ hκ.hasDerivAt hs) (fun _ hs ↦ hκ.κ'_nonpos hs.le) hκ.tendsto_atTop

/-- Fundamental theorem of calculus for `κ'` on `[a, b] ⊆ [0, ∞)`. -/
theorem integral_κ'_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, κ' s = κ b - κ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hκ.kernel.continuousOn.mono fun _ hx ↦ ha.trans hx.1)
    (fun x hx ↦ hκ.hasDerivAt (ha.trans_lt hx.1)) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hκ.integrableOn_κ'.mono_set fun _ hx ↦ ha.trans_lt hx.1

/-- Improper integral identity `∫₀^∞ κ'(s) ds = -κ(0)`. -/
theorem integral_κ'_Ioi : ∫ s in Ioi 0, κ' s = -κ 0 := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonpos (hκ.kernel.continuousOn 0 self_mem_Ici)
    (fun _ hs ↦ hκ.hasDerivAt hs) (fun _ hs ↦ hκ.κ'_nonpos hs.le) hκ.tendsto_atTop

/-- Improper integral identity `∫₀^∞ (-κ'(s)) ds = κ(0)`. -/
theorem integral_neg_κ'_Ioi : ∫ s in Ioi 0, (-κ' s) = κ 0 := by
  rw [MeasureTheory.integral_neg, hκ.integral_κ'_Ioi, neg_neg]

end IsExponentialDampingKernel

/-- Standard exponential kernel `κ(s) = e^{-s}` is an exponential damping kernel with `δ = 1`. -/
theorem isExponentialDampingKernel_exp :
    IsExponentialDampingKernel (fun s ↦ Real.exp (-s)) (fun s ↦ -Real.exp (-s)) 1 := by
  refine ⟨⟨(Real.continuous_exp.comp continuous_neg).continuousOn,
    integrableOn_exp_neg_Ioi 0, fun s _ ↦ Real.exp_pos (-s), ?_⟩,
    zero_lt_one, fun s _ ↦ by simpa using (hasDerivAt_neg s).exp, fun s _ ↦ by simp⟩
  intro x _ y _ hxy
  exact Real.exp_le_exp.2 (neg_le_neg hxy)

end MeasureAndKernels

/-! ### Section 2: Inner products, local restrictions, and weighted integrals -/

section WeightedLpCalculus_Part1

/-- Criterion for `MemLp f 2 (weightedHistoryMeasure κ)` in terms of Lebesgue measurability and
weighted square-integrability on `(0, ∞)`. -/
theorem memLp_weightedHistoryMeasure_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    {f : ℝ → E} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_int : IntegrableOn (fun s ↦ κ s * ‖f s‖ ^ 2) (Ioi 0) volume) :
    MemLp f 2 (weightedHistoryMeasure κ) := by
  have hm : AEStronglyMeasurable f (weightedHistoryMeasure κ) :=
    hf_meas.mono_ac (weightedHistoryMeasure_absolutelyContinuous κ)
  rw [memLp_two_iff_integrable_sq_norm hm, weightedHistoryMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hκ.aemeasurable_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hf_int.congr_fun (fun s hs ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (hκ.nonneg hs.le), smul_eq_mul]) measurableSet_Ioi

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrability of `s ↦ κ s * ⟪f s, g s⟫_ℝ` on `(0, ∞)` for `f, g ∈ L²_κ((0, ∞); H)`. -/
theorem integrableOn_κ_mul_inner {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f g : Lp H 2 (weightedHistoryMeasure κ)) :
    IntegrableOn (fun s ↦ κ s * ⟪f s, g s⟫_ℝ) (Ioi 0) volume := by
  let F : ℝ → ℝ := fun s ↦ ⟪f s, g s⟫_ℝ
  have hint :
      Integrable F ((volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (κ s)) := by
    rw [← weightedHistoryMeasure_def]
    exact L2.integrable_inner (𝕜 := ℝ) f g
  have hint' : IntegrableOn (fun s ↦ (ENNReal.ofReal (κ s)).toReal • F s) (Ioi 0) volume :=
    (integrable_withDensity_iff_integrable_smul₀' hκ.aemeasurable_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hint
  refine hint'.congr_fun ?_ measurableSet_Ioi
  intro s hs
  dsimp [F]
  rw [ENNReal.toReal_ofReal (hκ.nonneg hs.le)]

/-- Inner product in $L^2_\kappa((0, \infty); H)$ as a Lebesgue integral over $(0, \infty)$. -/
theorem inner_lp_weightedHistoryMeasure {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f g : Lp H 2 (weightedHistoryMeasure κ)) :
    ⟪f, g⟫_ℝ = ∫ s in Ioi 0, κ s * ⟪f s, g s⟫_ℝ := by
  let F : ℝ → ℝ := fun s ↦ ⟪f s, g s⟫_ℝ
  have h1 : ⟪f, g⟫_ℝ = ∫ s, F s ∂weightedHistoryMeasure κ := L2.inner_def f g
  have h2 : ∫ s, F s ∂weightedHistoryMeasure κ =
      ∫ s, F s ∂((volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (κ s)) :=
    congrArg (fun μ ↦ ∫ s, F s ∂μ) (weightedHistoryMeasure_def κ)
  rw [h1, h2, integral_withDensity_eq_integral_toReal_smul₀ hκ.aemeasurable_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  dsimp [F]
  rw [ENNReal.toReal_ofReal (hκ.nonneg hs.le)]

/-- Squared norm in $L^2_\kappa((0, \infty); H)$ as a weighted integral over $(0, \infty)$. -/
theorem norm_sq_lp_weightedHistoryMeasure {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    ‖f‖ ^ 2 = ∫ s in Ioi 0, κ s * ‖f s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lp_weightedHistoryMeasure hκ]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact congrArg (κ s * ·) (real_inner_self_eq_norm_sq (f s))

/-- Integrability of `s ↦ κ s * ‖f s‖ ^ 2` on `(0, ∞)` for `f ∈ L²_κ((0, ∞); H)`. -/
theorem integrableOn_κ_mul_norm_sq {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    IntegrableOn (fun s ↦ κ s * ‖f s‖ ^ 2) (Ioi 0) volume := by
  refine (integrableOn_κ_mul_inner hκ f f).congr_fun ?_ measurableSet_Ioi
  intro s _
  exact congrArg (κ s * ·) (real_inner_self_eq_norm_sq (f s))

/-- On every bounded interval `(0, R]`, any element of `L²_κ((0, ∞); H)` belongs to `L²((0, R])`. -/
theorem memLp_Ioc_of_mem_weightedHistory {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (f : ℝ → H) 2 (volume.restrict (Ioc 0 R)) := by
  have hf_meas : AEStronglyMeasurable (f : ℝ → H) (volume.restrict (Ioc 0 R)) :=
    ((Lp.aestronglyMeasurable f).mono_ac hκ.restrict_Ioi_absolutelyContinuous).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  rw [memLp_two_iff_integrable_sq_norm hf_meas]
  have hint_sq : Integrable (fun s ↦ (κ R)⁻¹ * (κ s * ‖f s‖ ^ 2)) (volume.restrict (Ioc 0 R)) :=
    ((integrableOn_κ_mul_norm_sq hκ f).mono_set Ioc_subset_Ioi_self).const_mul (κ R)⁻¹
  refine hint_sq.mono' (hf_meas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hκR : 0 < κ R := hκ.pos hR
  have hκle : κ R ≤ κ s := hκ.antitoneOn hs.1.le hR hs.2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc ‖f s‖ ^ 2 = (κ R)⁻¹ * (κ R * ‖f s‖ ^ 2) := by field_simp [hκR.ne']
    _ ≤ (κ R)⁻¹ * (κ s * ‖f s‖ ^ 2) := by gcongr

/-- On every bounded interval `(0, R]`, any element of `L²_κ((0, ∞); H)` is Bochner integrable. -/
theorem integrableOn_Ioc_of_mem_weightedHistory {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (f : ℝ → H) (Ioc 0 R) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact (memLp_Ioc_of_mem_weightedHistory hκ f hR).integrable one_le_two

/-- Any element of `L²_κ((0, ∞); H)` is locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_Ioi_of_mem_weightedHistory {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    LocallyIntegrableOn (f : ℝ → H) (Ioi 0) volume := by
  intro x hx
  have hx0 : 0 < x := hx
  refine ⟨Ioi 0 ∩ Ioo (x / 2) (x + 1), ?_, ?_⟩
  · exact inter_mem_nhdsWithin (Ioi 0)
      (Ioo_mem_nhds (by linarith : x / 2 < x) (by linarith : x < x + 1))
  · refine (integrableOn_Ioc_of_mem_weightedHistory hκ f (by linarith : 0 ≤ x + 1)).mono_set ?_
    rintro y ⟨hy1, hy2⟩
    exact ⟨hy1, hy2.2.le⟩

/-- Integrability of `s ↦ κ s • η s` on `(0, ∞)` for `η ∈ L²_κ((0, ∞); H)`. -/
theorem integrableOn_κ_smul_of_mem_weightedHistory {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : Lp H 2 (weightedHistoryMeasure κ)) :
    IntegrableOn (fun s ↦ κ s • η s) (Ioi 0) volume := by
  have : IsFiniteMeasure (weightedHistoryMeasure κ) := hκ.isFiniteMeasure
  let F : ℝ → H := fun s ↦ η s
  have h1 : Integrable F ((volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (κ s)) := by
    rw [← weightedHistoryMeasure_def]
    exact (Lp.memLp η).integrable one_le_two
  have h1' : IntegrableOn (fun s ↦ (ENNReal.ofReal (κ s)).toReal • F s) (Ioi 0) volume :=
    (integrable_withDensity_iff_integrable_smul₀' hκ.aemeasurable_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
  refine h1'.congr_fun ?_ measurableSet_Ioi
  intro s hs
  dsimp [F]
  rw [ENNReal.toReal_ofReal (hκ.nonneg hs.le)]

/-- Norm bound `‖∫₀^∞ κ(s) η(s) ds‖ ≤ √(∫₀^∞ κ(s) ds) ‖η‖` for `η ∈ L²_κ((0, ∞); H)`. -/
theorem norm_integral_κ_smul_le {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : Lp H 2 (weightedHistoryMeasure κ)) :
    ‖∫ s in Ioi 0, κ s • η s‖ ≤ Real.sqrt (∫ s in Ioi 0, κ s) * ‖η‖ := by
  let f1 : ℝ → ℝ := fun s ↦ Real.sqrt (κ s)
  let f2 : ℝ → ℝ := fun s ↦ Real.sqrt (κ s) * ‖η s‖
  have hf1_mem : MemLp f1 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm
      (hκ.aemeasurable.sqrt.aestronglyMeasurable)).2 ?_
    refine hκ.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro s hs
    dsimp [f1]
    simp [Real.sq_sqrt (hκ.nonneg hs.le), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hf2_meas : AEStronglyMeasurable f2 (volume.restrict (Ioi 0)) :=
    hκ.aemeasurable.sqrt.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable η).mono_ac hκ.restrict_Ioi_absolutelyContinuous).norm
  have hf2_mem : MemLp f2 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_two_iff_integrable_sq_norm hf2_meas]
    refine (integrableOn_κ_mul_norm_sq hκ η).congr_fun ?_ measurableSet_Ioi
    intro s hs
    dsimp [f2]
    rw [sq_abs, mul_pow, Real.sq_sqrt (hκ.nonneg hs.le)]
  have hprod_le : (∫ s in Ioi 0, f1 s * f2 s) ^ 2 ≤
      (∫ s in Ioi 0, f1 s ^ 2) * (∫ s in Ioi 0, f2 s ^ 2) :=
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf1_mem hf2_mem
  have hL : ∫ s in Ioi 0, f1 s * f2 s = ∫ s in Ioi 0, ‖κ s • η s‖ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp [f1, f2]
    rw [norm_smul, Real.norm_of_nonneg (hκ.nonneg hs.le), ← mul_assoc,
      Real.mul_self_sqrt (hκ.nonneg hs.le)]
  have hR1 : ∫ s in Ioi 0, f1 s ^ 2 = ∫ s in Ioi 0, κ s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp [f1]
    simp [Real.sq_sqrt (hκ.nonneg hs.le)]
  have hR2 : ∫ s in Ioi 0, f2 s ^ 2 = ‖η‖ ^ 2 := by
    rw [norm_sq_lp_weightedHistoryMeasure hκ]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp [f2]
    simp [mul_pow, Real.sq_sqrt (hκ.nonneg hs.le)]
  rw [hL, hR1, hR2] at hprod_le
  have hnorm_sq : ‖∫ s in Ioi 0, κ s • η s‖ ^ 2 ≤ (Real.sqrt (∫ s in Ioi 0, κ s) * ‖η‖) ^ 2 := by
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) (fun s ↦ κ s • η s)
    have h2 : ‖∫ s in Ioi 0, κ s • η s‖ ^ 2 ≤ (∫ s in Ioi 0, ‖κ s • η s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans (hprod_le.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hκ.integral_Ioi_pos.le]
  exact le_of_sq_le_sq_nonneg (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg η)) hnorm_sq

end WeightedLpCalculus_Part1

/-- Constant embedding `H →L[ℝ] L²_κ((0, ∞); H)` sending `x` to the constant function `s ↦ x`. -/
def weightedHistoryConstL (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) :
    H →L[ℝ] Lp H 2 (weightedHistoryMeasure κ) :=
  have : IsFiniteMeasure (weightedHistoryMeasure κ) := hκ.isFiniteMeasure
  LinearMap.mkContinuous
    { toFun := fun x ↦ Lp.const 2 (weightedHistoryMeasure κ) x
      map_add' := fun x y ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_const 2 (weightedHistoryMeasure κ) (x + y),
          Lp.coeFn_add (Lp.const 2 (weightedHistoryMeasure κ) x)
            (Lp.const 2 (weightedHistoryMeasure κ) y),
          Lp.coeFn_const 2 (weightedHistoryMeasure κ) x,
          Lp.coeFn_const 2 (weightedHistoryMeasure κ) y] with s h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        rfl
      map_smul' := fun c x ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_const 2 (weightedHistoryMeasure κ) (c • x),
          Lp.coeFn_smul c (Lp.const 2 (weightedHistoryMeasure κ) x),
          Lp.coeFn_const 2 (weightedHistoryMeasure κ) x] with s h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        rfl }
    (Real.sqrt (∫ s in Ioi 0, κ s))
    fun x ↦ by
      change ‖Lp.const 2 (weightedHistoryMeasure κ) x‖ ≤ Real.sqrt (∫ s in Ioi 0, κ s) * ‖x‖
      refine le_of_sq_le_sq_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) ?_
      rw [norm_sq_lp_weightedHistoryMeasure hκ, mul_pow, Real.sq_sqrt hκ.integral_Ioi_pos.le]
      have hcongr : ∫ s in Ioi 0, κ s *
          ‖(Lp.const 2 (weightedHistoryMeasure κ) x : ℝ → H) s‖ ^ 2 =
          ∫ s in Ioi 0, κ s * ‖x‖ ^ 2 := by
        refine integral_congr_ae ?_
        have hcoe := hκ.ae_iff.mp (Lp.coeFn_const 2 (weightedHistoryMeasure κ) x)
        filter_upwards [hcoe] with s hs
        rw [hs, Function.const_apply]
      rw [hcongr, MeasureTheory.integral_mul_const]

section WeightedLpConstProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise a.e. equality for `weightedHistoryConstL`. -/
theorem coeFn_weightedHistoryConstL {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) (x : H) :
    (weightedHistoryConstL H hκ x : ℝ → H) =ᵐ[weightedHistoryMeasure κ] fun _ ↦ x := by
  have : IsFiniteMeasure (weightedHistoryMeasure κ) := hκ.isFiniteMeasure
  exact Lp.coeFn_const 2 (weightedHistoryMeasure κ) x

/-- Pointwise a.e. equality for `weightedHistoryConstL` with respect to Lebesgue measure on
`(0, ∞)`. -/
theorem coeFn_weightedHistoryConstL_Ioi {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) (x : H) :
    (weightedHistoryConstL H hκ x : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ x :=
  hκ.ae_iff.mp (coeFn_weightedHistoryConstL hκ x)

/-- Exact squared norm of `weightedHistoryConstL H hκ x`. -/
@[simp, grind =]
theorem norm_sq_weightedHistoryConstL {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) (x : H) :
    ‖weightedHistoryConstL H hκ x‖ ^ 2 = (∫ s in Ioi 0, κ s) * ‖x‖ ^ 2 := by
  rw [norm_sq_lp_weightedHistoryMeasure hκ]
  have hcongr : ∫ s in Ioi 0, κ s * ‖(weightedHistoryConstL H hκ x : ℝ → H) s‖ ^ 2 =
      ∫ s in Ioi 0, κ s * ‖x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightedHistoryConstL_Ioi hκ x] with s hs
    rw [hs]
  rw [hcongr, MeasureTheory.integral_mul_const]

/-- Inner product against `weightedHistoryConstL H hκ x`. -/
theorem inner_weightedHistoryConstL {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) (x : H)
    (η : Lp H 2 (weightedHistoryMeasure κ)) :
    ⟪weightedHistoryConstL H hκ x, η⟫_ℝ = ∫ s in Ioi 0, κ s * ⟪x, η s⟫_ℝ := by
  rw [inner_lp_weightedHistoryMeasure hκ]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightedHistoryConstL_Ioi hκ x] with s hs
  rw [hs]

end WeightedLpConstProps

/-- The continuous linear weighted integral map `Lp H 2 (weightedHistoryMeasure κ) →L[ℝ] H`
sending `η` to `∫₀^∞ κ(s) η(s) ds`. -/
def weightedHistoryIntegralL (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) :
    Lp H 2 (weightedHistoryMeasure κ) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ∫ s in Ioi 0, κ s • η s
      map_add' := fun η₁ η₂ ↦ by
        have hae : (fun s ↦ κ s • (η₁ + η₂) s) =ᵐ[volume.restrict (Ioi 0)]
            fun s ↦ κ s • η₁ s + κ s • η₂ s := by
          have hadd := hκ.ae_iff.mp (Lp.coeFn_add η₁ η₂)
          filter_upwards [hadd] with s hs
          rw [hs, Pi.add_apply, smul_add]
        rw [integral_congr_ae hae,
          integral_add (integrableOn_κ_smul_of_mem_weightedHistory hκ η₁)
            (integrableOn_κ_smul_of_mem_weightedHistory hκ η₂)]
      map_smul' := fun c η ↦ by
        have hae : (fun s ↦ κ s • (c • η) s) =ᵐ[volume.restrict (Ioi 0)]
            fun s ↦ c • (κ s • η s) := by
          have hsmul := hκ.ae_iff.mp (Lp.coeFn_smul c η)
          filter_upwards [hsmul] with s hs
          rw [hs, Pi.smul_apply, smul_comm]
        rw [RingHom.id_apply, integral_congr_ae hae, MeasureTheory.integral_smul] }
    (Real.sqrt (∫ s in Ioi 0, κ s))
    (norm_integral_κ_smul_le hκ)

section WeightedLpIntegralProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise evaluation of `weightedHistoryIntegralL`. -/
@[simp, grind =]
theorem weightedHistoryIntegralL_apply {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : Lp H 2 (weightedHistoryMeasure κ)) :
    weightedHistoryIntegralL H hκ η = ∫ s in Ioi 0, κ s • η s := by
  rw [weightedHistoryIntegralL]
  rfl

/-- Operator norm bound for `weightedHistoryIntegralL`. -/
theorem norm_weightedHistoryIntegralL_le {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : Lp H 2 (weightedHistoryMeasure κ)) :
    ‖weightedHistoryIntegralL H hκ η‖ ≤ Real.sqrt (∫ s in Ioi 0, κ s) * ‖η‖ :=
  norm_integral_κ_smul_le hκ η

/-- Adjoint identity `⟪∫₀^∞ κ(s) η(s) ds, x⟫ = ⟪η, const x⟫_{L²_κ}`. -/
theorem inner_weightedHistoryIntegralL [CompleteSpace H] {κ : ℝ → ℝ}
    (hκ : IsWeightedHistoryKernel κ)
    (η : Lp H 2 (weightedHistoryMeasure κ)) (x : H) :
    ⟪weightedHistoryIntegralL H hκ η, x⟫_ℝ = ⟪η, weightedHistoryConstL H hκ x⟫_ℝ := by
  rw [weightedHistoryIntegralL_apply, real_inner_comm (weightedHistoryConstL H hκ x) η,
    inner_weightedHistoryConstL hκ x η]
  have h1 := ((innerSL ℝ x).integral_comp_comm
    (integrableOn_κ_smul_of_mem_weightedHistory hκ η)).symm
  rw [innerSL_apply_apply] at h1
  rw [real_inner_comm, h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  change innerSL ℝ x (κ s • η s) = κ s * ⟪x, η s⟫_ℝ
  rw [innerSL_apply_apply, inner_smul_right]

/-- Commutation of a continuous linear map `L : H →L[ℝ] G` with `weightedHistoryIntegralL`. -/
theorem clm_weightedHistoryIntegralL [CompleteSpace H] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (L : H →L[ℝ] G) (η : Lp H 2 (weightedHistoryMeasure κ)) :
    L (weightedHistoryIntegralL H hκ η) =
      weightedHistoryIntegralL G hκ (L.compLpL 2 (weightedHistoryMeasure κ) η) := by
  rw [weightedHistoryIntegralL_apply, weightedHistoryIntegralL_apply,
    ← L.integral_comp_comm (integrableOn_κ_smul_of_mem_weightedHistory hκ η)]
  refine integral_congr_ae ?_
  have hae := hκ.ae_iff.mp (L.coeFn_compLpL η)
  filter_upwards [hae] with s hs
  change L (κ s • η s) = κ s • (L.compLpL 2 (weightedHistoryMeasure κ) η) s
  rw [map_smul, hs]

end WeightedLpIntegralProps

/-! ### Section 3: Exponential Volterra and $(1 - e^{-s})$ operators -/

section VolterraOperator

/-- Pointwise Volterra integral `(V f)(s) = ∫₀^s e^{y - s} f(y) dy`. -/
def weightedHistoryVolterraFun {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ℝ → H) (s : ℝ) : H :=
  ∫ y in (0 : ℝ)..s, Real.exp (y - s) • f y

/-- Definitional formula for `weightedHistoryVolterraFun`. -/
theorem weightedHistoryVolterraFun_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ℝ → H) (s : ℝ) :
    weightedHistoryVolterraFun f s = ∫ y in (0 : ℝ)..s, Real.exp (y - s) • f y := by
  rw [weightedHistoryVolterraFun]

/-- Factorization `weightedHistoryVolterraFun f s = e^{-s} • ∫₀^s e^y f(y) dy`. -/
theorem weightedHistoryVolterraFun_eq_exp_neg_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f : ℝ → H) (s : ℝ) :
    weightedHistoryVolterraFun f s =
      Real.exp (-s) • ∫ y in (0 : ℝ)..s, Real.exp y • f y := by
  rw [weightedHistoryVolterraFun_def, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [smul_smul, ← Real.exp_add, neg_add_eq_sub]

section HilbertVolterra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrability of `y ↦ e^{y - s} • f(y)` on `(0, s]`. -/
theorem integrableOn_exp_sub_smul {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun y ↦ Real.exp (y - s) • (f : ℝ → H) y) (Ioc 0 s) volume := by
  have hint : Integrable (f : ℝ → H) (volume.restrict (Ioc 0 s)) :=
    integrableOn_Ioc_of_mem_weightedHistory hκ f hs
  refine hint.norm.mono'
    ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (y - s)).aestronglyMeasurable.smul
      hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (sub_nonpos.2 hy.2))

/-- Integrability of `y ↦ e^y • f(y)` on `(0, R]`. -/
theorem integrableOn_exp_smul_Ioc {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun y ↦ Real.exp y • (f : ℝ → H) y) (Ioc 0 R) volume := by
  have hint : Integrable (f : ℝ → H) (volume.restrict (Ioc 0 R)) :=
    integrableOn_Ioc_of_mem_weightedHistory hκ f hR
  refine (hint.norm.const_mul (Real.exp R)).mono'
    ((Real.continuous_exp.aestronglyMeasurable).smul hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hy.2) (norm_nonneg _)

/-- Continuity of `weightedHistoryVolterraFun (f : ℝ → H)` on `[0, ∞)`. -/
theorem continuousOn_weightedHistoryVolterraFun {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    ContinuousOn (weightedHistoryVolterraFun (f : ℝ → H)) (Ici 0) := by
  have hcont_exp : ContinuousOn (fun s : ℝ ↦ Real.exp (-s)) (Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hcont_prim : ContinuousOn (fun s : ℝ ↦ ∫ y in (0 : ℝ)..s, Real.exp y • (f : ℝ → H) y)
      (Ici 0) := by
    intro x hx
    have hR : (0 : ℝ) < x + 1 := by linarith [mem_Ici.mp hx]
    have hint : IntervalIntegrable (fun y ↦ Real.exp y • (f : ℝ → H) y) volume 0 (x + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        (integrableOn_exp_smul_Ioc hκ f hR.le)
    have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le hR.le] at hc
    have hmem_nhds : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one x)))
        fun t ht ↦ ⟨ht.1, ht.2.le⟩
    exact (hc x ⟨mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin hmem_nhds
  exact (hcont_exp.smul hcont_prim).congr fun s _ ↦ weightedHistoryVolterraFun_eq_exp_neg_smul _ s

private lemma norm_sq_weightedHistoryVolterraFun_le {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) {s : ℝ} (hs : 0 ≤ s) :
    ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2 ≤
      ∫ y in Ioc 0 s, Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 := by
  let g1 : ℝ → ℝ := fun y ↦ Real.sqrt (Real.exp (y - s))
  let g2 : ℝ → ℝ := fun y ↦ Real.sqrt (Real.exp (y - s)) * ‖(f : ℝ → H) y‖
  have hf_lp := memLp_Ioc_of_mem_weightedHistory hκ f hs
  have hg1_cont : Continuous g1 := by
    dsimp [g1]; fun_prop
  have : IsFiniteMeasure (volume.restrict (Ioc 0 s)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg1_mem : MemLp g1 2 (volume.restrict (Ioc 0 s)) :=
    MemLp.of_bound hg1_cont.aestronglyMeasurable 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      dsimp [g1]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (Real.exp_le_one_iff.2 (sub_nonpos.2 hy.2)))
  have hg2_meas : AEStronglyMeasurable g2 (volume.restrict (Ioc 0 s)) :=
    hg1_cont.aestronglyMeasurable.mul hf_lp.aestronglyMeasurable.norm
  have hg2_mem : MemLp g2 2 (volume.restrict (Ioc 0 s)) := by
    refine (hf_lp.norm).mono' hg2_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    dsimp [g2]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_norm]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.sqrt_le_one.2 (Real.exp_le_one_iff.2 (sub_nonpos.2 hy.2)))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg1_mem hg2_mem
  have hL : ∫ y in Ioc 0 s, g1 y * g2 y =
      ∫ y in Ioc 0 s, ‖Real.exp (y - s) • (f : ℝ → H) y‖ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    dsimp [g1, g2]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      Real.mul_self_sqrt (Real.exp_pos _).le]
  have hR1 : ∫ y in Ioc 0 s, g1 y ^ 2 ≤ 1 := by
    have hcongr : ∫ y in Ioc 0 s, g1 y ^ 2 = ∫ y in (0 : ℝ)..s, Real.exp (y - s) := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
        dsimp [g1]; exact Real.sq_sqrt (Real.exp_pos _).le
    rw [hcongr]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) s, HasDerivAt (fun y ↦ Real.exp (y - s))
        (Real.exp (x - s)) x := fun x _ ↦ by
      simpa using ((hasDerivAt_id x).sub_const s).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (y - s)).intervalIntegrable _ _)]
    simp only [sub_self, Real.exp_zero, zero_sub]
    linarith [Real.exp_pos (-s)]
  have hR2 : ∫ y in Ioc 0 s, g2 y ^ 2 =
      ∫ y in Ioc 0 s, Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    dsimp [g2]
    rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
  have hR2_nn : 0 ≤ ∫ y in Ioc 0 s, Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ by positivity
  rw [hL, hR2] at hcs
  have hnorm : ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ≤
      ∫ y in Ioc 0 s, ‖Real.exp (y - s) • (f : ℝ → H) y‖ := by
    rw [weightedHistoryVolterraFun_def, intervalIntegral.integral_of_le hs]
    exact norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 s)) _
  calc ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2
      ≤ (∫ y in Ioc 0 s, ‖Real.exp (y - s) • (f : ℝ → H) y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∫ y in Ioc 0 s, g1 y ^ 2) *
          (∫ y in Ioc 0 s, Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2) := hcs
    _ ≤ 1 * (∫ y in Ioc 0 s, Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hR1 hR2_nn
    _ = ∫ y in Ioc 0 s, Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 := one_mul _

private lemma integrableOn_κ_mul_volterra_norm_sq {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    IntegrableOn (fun s ↦ κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2) (Ioi 0) volume ∧
      ∫ s in Ioi 0, κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hint_R : ∀ R : ℝ, IntegrableOn
      (fun s ↦ κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2) (Ioc 0 R) volume := by
    intro R
    rcases le_or_gt R 0 with hR | hR
    · rw [Ioc_eq_empty (not_lt.mpr hR)]
      exact integrableOn_empty
    · have hc : ContinuousOn (fun s ↦ κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2)
          (Icc 0 R) :=
        (hκ.continuousOn.mono Icc_subset_Ici_self).mul
          (((continuousOn_weightedHistoryVolterraFun hκ f).mono Icc_subset_Ici_self).norm.pow 2)
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hbound_R : ∀ R : ℝ, 0 ≤ R →
      ∫ s in (0 : ℝ)..R, ‖κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2‖ ≤ ‖f‖ ^ 2 := by
    intro R hR
    rw [intervalIntegral.integral_of_le hR]
    have hnn : EqOn (fun s ↦ ‖κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2‖)
        (fun s ↦ κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2) (Ioc 0 R) := fun s hs ↦ by
      dsimp only
      exact Real.norm_of_nonneg (mul_nonneg (hκ.nonneg hs.1.le) (sq_nonneg _))
    rw [setIntegral_congr_fun measurableSet_Ioc hnn]
    let μR := volume.restrict (Ioc 0 R)
    let G : ℝ × ℝ → ℝ := fun p ↦
      if p.2 ≤ p.1 then κ p.1 * Real.exp (p.2 - p.1) * ‖(f : ℝ → H) p.2‖ ^ 2 else 0
    have hf_sq_R : Integrable (fun y ↦ ‖(f : ℝ → H) y‖ ^ 2) μR :=
      (memLp_Ioc_of_mem_weightedHistory hκ f hR).norm.integrable_sq
    have hκ_R : Integrable κ μR := hκ.integrableOn.mono_set Ioc_subset_Ioi_self
    have hG_meas : AEStronglyMeasurable G (μR.prod μR) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ κ p.1 * Real.exp (p.2 - p.1))
          (μR.prod μR) :=
        (hκ_R.aestronglyMeasurable.comp_fst).mul
          (Real.continuous_exp.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖(f : ℝ → H) p.2‖ ^ 2) (μR.prod μR) :=
        hf_sq_R.aestronglyMeasurable.comp_snd
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      exact ((hm1.mul hm2).indicator hset).congr (Eventually.of_forall fun p ↦ by
        by_cases hp : p.2 ≤ p.1 <;> simp [G, hp, mul_assoc])
    have hG_int : Integrable G (μR.prod μR) := by
      refine (hκ_R.mul_prod hf_sq_R).mono' hG_meas ?_
      have hae_prod : ∀ᵐ p ∂(μR.prod μR), p ∈ (Ioc 0 R) ×ˢ (Ioc 0 R) := by
        dsimp [μR]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae_prod] with p hp
      dsimp [G]
      split_ifs with hle
      · have hκ0 : 0 ≤ κ p.1 := hκ.nonneg hp.1.1.le
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hκ0 (Real.exp_pos _).le) (sq_nonneg _))]
        have hexp : Real.exp (p.2 - p.1) ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 hle)
        calc κ p.1 * Real.exp (p.2 - p.1) * ‖(f : ℝ → H) p.2‖ ^ 2
            ≤ κ p.1 * 1 * ‖(f : ℝ → H) p.2‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hκ0) (sq_nonneg _)
          _ = κ p.1 * ‖(f : ℝ → H) p.2‖ ^ 2 := by ring
      · rw [abs_zero]
        exact mul_nonneg (hκ.nonneg hp.1.1.le) (sq_nonneg _)
    have hstep1 : ∫ s in Ioc 0 R, κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2 ≤
        ∫ s, (∫ y, G (s, y) ∂μR) ∂μR := by
      refine setIntegral_mono_on (hint_R R) hG_int.integral_prod_left measurableSet_Ioc
        fun s hs ↦ ?_
      have hrow : ∫ y, G (s, y) ∂μR =
          κ s * ∫ y in Ioc 0 s, Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 := by
        have hind : (fun y ↦ G (s, y)) =
            (Iic s).indicator (fun y ↦ κ s * (Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2)) := by
          ext y; by_cases hy : y ≤ s <;> simp [G, hy, mul_assoc]
        rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Iic_inter_Ioc_of_le hs.2, integral_const_mul]
      rw [hrow]
      exact mul_le_mul_of_nonneg_left (norm_sq_weightedHistoryVolterraFun_le hκ f hs.1.le)
        (hκ.nonneg hs.1.le)
    have hstep2 : ∫ s, (∫ y, G (s, y) ∂μR) ∂μR ≤ ‖f‖ ^ 2 := by
      rw [integral_integral_swap hG_int]
      have hcol : ∀ y ∈ Ioc 0 R, ∫ s, G (s, y) ∂μR ≤ κ y * ‖(f : ℝ → H) y‖ ^ 2 := by
        intro y hy
        have hind : (fun s ↦ G (s, y)) =
            (Ici y).indicator (fun s ↦ κ s * Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2) := by
          ext s; by_cases hs : y ≤ s <;> simp [G, hs]
        rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hinter : Ici y ∩ Ioc 0 R = Icc y R := by
          ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.1.trans_le h1, h2⟩⟩
        rw [hinter, integral_Icc_eq_integral_Ioc]
        have hint_exp : IntegrableOn (fun s ↦ κ y * Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2)
            (Ioc y R) volume :=
          ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hint_G : IntegrableOn (fun s ↦ κ s * Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2)
            (Ioc y R) volume := by
          refine hint_exp.mono'
            (((hκ.continuousOn.mono fun s (hs : s ∈ Ioc y R) ↦ (hy.1.trans hs.1).le).mul
              (Continuous.continuousOn (by fun_prop))).mul continuousOn_const
              |>.aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs0 : 0 ≤ s := (hy.1.trans hs.1).le
          rw [Real.norm_of_nonneg
            (mul_nonneg (mul_nonneg (hκ.nonneg hs0) (Real.exp_pos _).le) (sq_nonneg _))]
          have hanti := hκ.antitoneOn hy.1.le hs0 hs.1.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hanti (Real.exp_pos _).le) (sq_nonneg _)
        have hmono : ∫ s in Ioc y R, κ s * Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 ≤
            ∫ s in Ioc y R, κ y * Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 := by
          refine setIntegral_mono_on hint_G hint_exp measurableSet_Ioc fun s hs ↦ ?_
          have hanti := hκ.antitoneOn hy.1.le (hy.1.trans hs.1).le hs.1.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hanti (Real.exp_pos _).le) (sq_nonneg _)
        refine hmono.trans ?_
        have hfactor : ∫ s in Ioc y R, κ y * Real.exp (y - s) * ‖(f : ℝ → H) y‖ ^ 2 =
            (κ y * ‖(f : ℝ → H) y‖ ^ 2) * ∫ s in y..R, Real.exp (y - s) := by
          rw [intervalIntegral.integral_of_le hy.2, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
        rw [hfactor]
        have hderiv : ∀ x ∈ uIcc y R, HasDerivAt (fun s ↦ -Real.exp (y - s))
            (Real.exp (y - x)) x := fun x _ ↦ by
          have hd : HasDerivAt (fun s ↦ Real.exp (y - s)) (-Real.exp (y - x)) x := by
            simpa using ((hasDerivAt_const x y).sub (hasDerivAt_id x)).exp
          simpa using hd.fun_neg
        have hint_val : ∫ s in y..R, Real.exp (y - s) ≤ 1 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (y - s)).intervalIntegrable _ _)]
          simp only [sub_self, Real.exp_zero, neg_sub_neg]
          linarith [Real.exp_pos (y - R)]
        exact mul_le_of_le_one_right (mul_nonneg (hκ.nonneg hy.1.le) (sq_nonneg _)) hint_val
      have hle_R : ∫ y, (∫ s, G (s, y) ∂μR) ∂μR ≤
          ∫ y in Ioc 0 R, κ y * ‖(f : ℝ → H) y‖ ^ 2 :=
        setIntegral_mono_on hG_int.integral_prod_right
          ((integrableOn_κ_mul_norm_sq hκ f).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hcol
      refine hle_R.trans ?_
      rw [norm_sq_lp_weightedHistoryMeasure hκ]
      exact setIntegral_mono_set (integrableOn_κ_mul_norm_sq hκ f)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
          mul_nonneg (hκ.nonneg hs.le) (sq_nonneg _))
        Ioc_subset_Ioi_self.eventuallySubset
    exact hstep1.trans hstep2
  have hint_all : IntegrableOn
      (fun s ↦ κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (‖f‖ ^ 2) 0
      (fun n : ℕ ↦ hint_R n) tendsto_natCast_atTop_atTop ?_
    filter_upwards with n
    exact hbound_R n n.cast_nonneg
  refine ⟨hint_all, ?_⟩
  have htend := intervalIntegral_tendsto_integral_Ioi 0 hint_all tendsto_id
  refine le_of_tendsto htend ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
  have hR' : 0 ≤ R := hR
  refine (le_of_eq ?_).trans (hbound_R R hR')
  refine intervalIntegral.integral_congr_ae ?_
  change ∀ᵐ x, x ∈ uIoc 0 R → _
  rw [uIoc_of_le hR']
  exact Eventually.of_forall fun s hs ↦
    (Real.norm_of_nonneg (mul_nonneg (hκ.nonneg hs.1.le) (sq_nonneg _))).symm

private lemma memLp_volterra_aux {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    MemLp (weightedHistoryVolterraFun (f : ℝ → H)) 2 (weightedHistoryMeasure κ) :=
  memLp_weightedHistoryMeasure_of_integrableOn hκ
    (((continuousOn_weightedHistoryVolterraFun hκ f).mono Ioi_subset_Ici_self)
      |>.aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_κ_mul_volterra_norm_sq hκ f).1

private lemma memLp_oneSubExp_aux {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) (x : H) :
    MemLp (fun s : ℝ ↦ (1 - Real.exp (-s)) • x) 2 (weightedHistoryMeasure κ) := by
  refine memLp_weightedHistoryMeasure_of_integrableOn hκ
    (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
      continuous_const).aestronglyMeasurable) ?_
  refine (hκ.integrableOn.mul_const (‖x‖ ^ 2)).mono'
    (hκ.aemeasurable.aestronglyMeasurable.mul
      (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
        continuous_const).norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hκ0 : 0 ≤ κ s := hκ.nonneg hs.le
  have h1 : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hs.le))
  have h2 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
  rw [Real.norm_of_nonneg (mul_nonneg hκ0 (sq_nonneg _)), norm_smul,
    Real.norm_of_nonneg h1, mul_pow]
  calc κ s * ((1 - Real.exp (-s)) ^ 2 * ‖x‖ ^ 2)
      ≤ κ s * (1 ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) (sq_nonneg _)) hκ0
    _ = κ s * ‖x‖ ^ 2 := by ring

end HilbertVolterra

/-- The bounded exponential Volterra operator `V : L²_κ((0, ∞); H) →L[ℝ] L²_κ((0, ∞); H)`
acting by `(V f)(s) = ∫₀^s e^{y - s} f(y) dy` with norm `≤ 1`. -/
def weightedHistoryVolterraL (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) :
    Lp H 2 (weightedHistoryMeasure κ) →L[ℝ] Lp H 2 (weightedHistoryMeasure κ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_volterra_aux hκ f).toLp (weightedHistoryVolterraFun (f : ℝ → H))
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hadd : (⇑(f + g) : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun y ↦ f y + g y :=
          hκ.ae_iff.mp (Lp.coeFn_add f g)
        have hadd_all : ∀ s ≥ (0 : ℝ),
            weightedHistoryVolterraFun (⇑(f + g)) s =
              weightedHistoryVolterraFun (f : ℝ → H) s +
                weightedHistoryVolterraFun (g : ℝ → H) s := by
          intro s hs
          rw [weightedHistoryVolterraFun_def, weightedHistoryVolterraFun_def,
            weightedHistoryVolterraFun_def]
          have hcongr : ∫ y in (0 : ℝ)..s, Real.exp (y - s) • (⇑(f + g) : ℝ → H) y =
              ∫ y in (0 : ℝ)..s, (Real.exp (y - s) • f y + Real.exp (y - s) • g y) := by
            rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hadd]
              with y hy
            rw [hy, smul_add]
          rw [hcongr, intervalIntegral.integral_add
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
              (integrableOn_exp_sub_smul hκ f hs))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
              (integrableOn_exp_sub_smul hκ g hs))]
        filter_upwards [(memLp_volterra_aux hκ (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterra_aux hκ f).toLp _) ((memLp_volterra_aux hκ g).toLp _),
          (memLp_volterra_aux hκ f).coeFn_toLp, (memLp_volterra_aux hκ g).coeFn_toLp,
          hκ.ae_iff.mpr (ae_restrict_mem measurableSet_Ioi)] with s h1 h2 h3 h4 hs
        rw [h1, h2, Pi.add_apply, h3, h4, hadd_all s hs.le]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hsmul : (⇑(c • f) : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun y ↦ c • f y :=
          hκ.ae_iff.mp (Lp.coeFn_smul c f)
        have hsmul_all : ∀ s ≥ (0 : ℝ),
            weightedHistoryVolterraFun (⇑(c • f)) s =
              c • weightedHistoryVolterraFun (f : ℝ → H) s := by
          intro s hs
          rw [weightedHistoryVolterraFun_def, weightedHistoryVolterraFun_def]
          have hcongr : ∫ y in (0 : ℝ)..s, Real.exp (y - s) • (⇑(c • f) : ℝ → H) y =
              ∫ y in (0 : ℝ)..s, c • (Real.exp (y - s) • f y) := by
            rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hsmul]
              with y hy
            rw [hy, smul_comm]
          rw [hcongr, intervalIntegral.integral_smul]
        filter_upwards [(memLp_volterra_aux hκ (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterra_aux hκ f).toLp _),
          (memLp_volterra_aux hκ f).coeFn_toLp,
          hκ.ae_iff.mpr (ae_restrict_mem measurableSet_Ioi)] with s h1 h2 h3 hs
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hsmul_all s hs.le] }
    1
    fun f ↦ by
      rw [one_mul]
      change ‖(memLp_volterra_aux hκ f).toLp (weightedHistoryVolterraFun (f : ℝ → H))‖ ≤ ‖f‖
      refine le_of_sq_le_sq_nonneg (norm_nonneg _) (norm_nonneg f) ?_
      rw [norm_sq_lp_weightedHistoryMeasure hκ]
      have hcongr : ∫ s in Ioi 0,
          κ s * ‖((memLp_volterra_aux hκ f).toLp (weightedHistoryVolterraFun (f : ℝ → H)) :
            ℝ → H) s‖ ^ 2 =
          ∫ s in Ioi 0, κ s * ‖weightedHistoryVolterraFun (f : ℝ → H) s‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hκ.ae_iff.mp (memLp_volterra_aux hκ f).coeFn_toLp] with s hs
        rw [hs]
      rw [hcongr]
      exact (integrableOn_κ_mul_volterra_norm_sq hκ f).2

section VolterraProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Almost-everywhere evaluation of `weightedHistoryVolterraL` on `(0, ∞)`. -/
theorem coeFn_weightedHistoryVolterraL_Ioi {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    (weightedHistoryVolterraL H hκ f : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
      weightedHistoryVolterraFun (f : ℝ → H) := by
  rw [weightedHistoryVolterraL]
  exact hκ.ae_iff.mp (memLp_volterra_aux hκ f).coeFn_toLp

/-- Contraction bound `‖weightedHistoryVolterraL H hκ f‖ ≤ ‖f‖`. -/
theorem norm_weightedHistoryVolterraL_le {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (f : Lp H 2 (weightedHistoryMeasure κ)) :
    ‖weightedHistoryVolterraL H hκ f‖ ≤ ‖f‖ := by
  have h1 : ‖weightedHistoryVolterraL H hκ‖ ≤ 1 := by
    rw [weightedHistoryVolterraL]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖weightedHistoryVolterraL H hκ f‖
      ≤ ‖weightedHistoryVolterraL H hκ‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

end VolterraProps

/-- Bounded multiplier `(s ↦ (1 - e^{-s}) • x)` in `L²_κ((0, ∞); H)`. -/
def weightedHistoryOneSubExpL (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) :
    H →L[ℝ] Lp H 2 (weightedHistoryMeasure κ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (memLp_oneSubExp_aux hκ x).toLp (fun s ↦ (1 - Real.exp (-s)) • x)
      map_add' := fun x y ↦ by
        apply Lp.ext
        filter_upwards [(memLp_oneSubExp_aux hκ (x + y)).coeFn_toLp,
          Lp.coeFn_add ((memLp_oneSubExp_aux hκ x).toLp _) ((memLp_oneSubExp_aux hκ y).toLp _),
          (memLp_oneSubExp_aux hκ x).coeFn_toLp, (memLp_oneSubExp_aux hκ y).coeFn_toLp]
          with s h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, smul_add]
      map_smul' := fun c x ↦ by
        apply Lp.ext
        filter_upwards [(memLp_oneSubExp_aux hκ (c • x)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_oneSubExp_aux hκ x).toLp _),
          (memLp_oneSubExp_aux hκ x).coeFn_toLp] with s h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_comm] }
    (Real.sqrt (∫ s in Ioi 0, κ s))
    fun x ↦ by
      let g := (memLp_oneSubExp_aux hκ x).toLp (fun s ↦ (1 - Real.exp (-s)) • x)
      change ‖g‖ ≤ Real.sqrt (∫ s in Ioi 0, κ s) * ‖x‖
      refine le_of_sq_le_sq_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) ?_
      rw [norm_sq_lp_weightedHistoryMeasure hκ, mul_pow, Real.sq_sqrt hκ.integral_Ioi_pos.le,
        ← MeasureTheory.integral_mul_const]
      have hcongr : ∫ s in Ioi 0, κ s * ‖(g : ℝ → H) s‖ ^ 2 =
          ∫ s in Ioi 0, κ s * ‖(1 - Real.exp (-s)) • x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hκ.ae_iff.mp (memLp_oneSubExp_aux hκ x).coeFn_toLp] with s hs
        rw [hs]
      rw [hcongr]
      have hint_lhs :
          IntegrableOn (fun s ↦ κ s * ‖(1 - Real.exp (-s)) • x‖ ^ 2) (Ioi 0) volume := by
        have h2 : Integrable (fun s ↦ κ s * ‖(g : ℝ → H) s‖ ^ 2) (volume.restrict (Ioi 0)) :=
          integrableOn_κ_mul_norm_sq hκ g
        exact h2.congr (by
          filter_upwards [hκ.ae_iff.mp (memLp_oneSubExp_aux hκ x).coeFn_toLp] with s hs
          rw [hs])
      refine setIntegral_mono_on hint_lhs (hκ.integrableOn.mul_const (‖x‖ ^ 2)) measurableSet_Ioi
        fun s hs ↦ ?_
      have hκ0 : 0 ≤ κ s := hκ.nonneg hs.le
      have h1 : 0 ≤ 1 - Real.exp (-s) :=
        sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hs.le))
      have h2 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
      change κ s * ‖(1 - Real.exp (-s)) • x‖ ^ 2 ≤ κ s * ‖x‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg h1, mul_pow]
      calc κ s * ((1 - Real.exp (-s)) ^ 2 * ‖x‖ ^ 2)
          ≤ κ s * (1 ^ 2 * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) (sq_nonneg _)) hκ0
        _ = κ s * ‖x‖ ^ 2 := by ring

section OneSubExpProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise a.e. formula for `weightedHistoryOneSubExpL` on `(0, ∞)`. -/
theorem coeFn_weightedHistoryOneSubExpL_Ioi {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) (x : H) :
    (weightedHistoryOneSubExpL H hκ x : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (1 - Real.exp (-s)) • x := by
  rw [weightedHistoryOneSubExpL]
  exact hκ.ae_iff.mp (memLp_oneSubExp_aux hκ x).coeFn_toLp

/-- Weighted integral of `weightedHistoryOneSubExpL H hκ x` equals
`(∫₀^∞ κ(s)(1 - e^{-s}) ds) • x`. -/
theorem weightedHistoryIntegralL_oneSubExp [CompleteSpace H] {κ : ℝ → ℝ}
    (hκ : IsWeightedHistoryKernel κ) (x : H) :
    weightedHistoryIntegralL H hκ (weightedHistoryOneSubExpL H hκ x) =
      (∫ s in Ioi 0, κ s * (1 - Real.exp (-s))) • x := by
  rw [weightedHistoryIntegralL_apply]
  have hcongr : ∫ s in Ioi 0, κ s • (weightedHistoryOneSubExpL H hκ x : ℝ → H) s =
      ∫ s in Ioi 0, (κ s * (1 - Real.exp (-s))) • x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightedHistoryOneSubExpL_Ioi hκ x] with s hs
    rw [hs, smul_smul]
  rw [hcongr, integral_smul_const]

end OneSubExpProps

end VolterraOperator

end WeightedHistory
