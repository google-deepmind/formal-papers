module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Regular Integral Kernels, Hille–Tamarkin and Rank-One Operators, and Iterated Kernels

Unified $L^p$ theory of scalar-valued integral operators over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ (`[RCLike 𝕜]`) on $s$-finite measure spaces, built on `TauCeti`
(`TauCeti.MeasureTheory.Integral.SchurTest` and
`TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic`). Covers scalar Schur/Folland operators
with `essSup` bridges, Hille–Tamarkin mixed-norm operators, rank-one separable operators, iterated
Bochner kernels, Krasnosel'skii regular kernels, permanence under iteration, the Fubini power
identity $(A^{m+1} u)(t) = \int_\Omega K_m(t, s) u(s)\,d\mu(s)$, and nontrivial witnesses on
$(\mathbb{R}, \mathrm{volume})$.

## Main declarations

- `ae_lintegral_enorm_le_of_essSup_le`, `ae_lintegral_enorm_le_of_essSup_integral_norm_le`,
  `ae_integrable_scalarKernel_mul`, `scalarKernelCLM`, `coeFn_scalarKernelCLM`,
  `scalarKernelCLM_eq_iff`, `norm_scalarKernelCLM_le`, `norm_scalarKernelCLM_le_max`.
- `IsHilleTamarkinKernel`, `isHilleTamarkinKernel_iff`, `isHilleTamarkinKernel_of_integrable_rpow`,
  `eLpNorm_lintegral_mul_le_hilleTamarkin`, `ae_integrable_hilleTamarkin_mul`, `hilleTamarkinCLM`,
  `coeFn_hilleTamarkinCLM`, `hilleTamarkinCLM_eq_iff`, `norm_hilleTamarkinCLM_le`.
- `integrable_rankOne_mul`, `ae_integrable_rankOne_mul`, `rankOneKernelCLM`,
  `rankOneKernelCLM_apply`, `coeFn_rankOneKernelCLM`, `norm_rankOneKernelCLM_le`.
- `iteratedKernel`, `iteratedKernel_zero`, `iteratedKernel_succ`, `iteratedKernel_zero_kernel`,
  `enorm_iteratedKernel_succ_le`, `iteratedKernel_indicator_right`, `iteratedKernel_mul`.
- `IsRegularKernelLp`, `isRegularKernelLp_iff`, `isRegularKernelLp_of_schur`,
  `isRegularKernelLp_of_hilleTamarkin`, `isRegularKernelLp_of_mul`,
  `IsRegularKernelLp.indicator_right`, `isRegularKernelLp_indicator_right`,
  `isRegularKernelLp_of_continuousOn_compact`, `IsRegularKernelLp.ae_integrable_mul`,
  `regularKernelCLM`, `coeFn_regularKernelCLM`, `regularKernelCLM_eq_iff`,
  `norm_regularKernelCLM_le`, `IsRegularKernelLp.aestronglyMeasurable_iteratedKernel`,
  `IsRegularKernelLp.enorm_iteratedKernel_le`,
  `IsRegularKernelLp.eLpNorm_lintegral_iteratedKernel_le`,
  `IsRegularKernelLp.isRegularKernelLp_iteratedKernel`,
  `IsRegularKernelLp.ae_integrable_iteratedKernel_mul`,
  `IsRegularKernelLp.coeFn_pow_succ_ae_eq_iteratedKernel`.
- `isRegularKernelLp_indicator_unitIcc`, `isHilleTamarkinKernel_indicator_unitIcc`,
  `not_isRegularKernelLp_const_one`, `not_isHilleTamarkinKernel_const_one`.

## Source correspondence

- `scalarKernelCLM`, `coeFn_scalarKernelCLM`,
  `ae_integrable_scalarKernel_mul`, `scalarKernelCLM_eq_iff`, `norm_scalarKernelCLM_le`,
  `norm_scalarKernelCLM_le_max`, `ae_lintegral_enorm_le_of_essSup_le`,
  `ae_lintegral_enorm_le_of_essSup_integral_norm_le`.
- `IsHilleTamarkinKernel`,
  `isHilleTamarkinKernel_of_integrable_rpow`, `eLpNorm_lintegral_mul_le_hilleTamarkin`,
  `hilleTamarkinCLM`, `coeFn_hilleTamarkinCLM`, `ae_integrable_hilleTamarkin_mul`,
  `norm_hilleTamarkinCLM_le`, `rankOneKernelCLM`, `coeFn_rankOneKernelCLM`,
  `ae_integrable_rankOne_mul`, `norm_rankOneKernelCLM_le`.
-:
  `iteratedKernel`, `iteratedKernel_indicator_right`, `iteratedKernel_mul`, `IsRegularKernelLp`,
  `isRegularKernelLp_of_schur`, `isRegularKernelLp_of_hilleTamarkin`, `isRegularKernelLp_of_mul`,
  `isRegularKernelLp_indicator_right`, `isRegularKernelLp_of_continuousOn_compact`,
  `regularKernelCLM`.
- `IsRegularKernelLp.aestronglyMeasurable_iteratedKernel`,
  `IsRegularKernelLp.enorm_iteratedKernel_le`, `IsRegularKernelLp.isRegularKernelLp_iteratedKernel`,
  `IsRegularKernelLp.ae_integrable_iteratedKernel_mul`,
  `IsRegularKernelLp.coeFn_pow_succ_ae_eq_iteratedKernel`.

## References

* Hayato Chiba, Georgi S. Medvedev, *Stability and bifurcation of mixing in the Kuramoto model
  with inertia*, arXiv:2106.07784 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Private shared engine -/

section PrivateEngine

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private theorem ae_aemeasurable_left [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (uncurry f) (μ.prod ν)) : ∀ᵐ x ∂μ, AEMeasurable (f x) ν :=
  (Measure.ae_ae_of_ae_prod hf.ae_eq_mk).mono fun _ hx ↦
    (hf.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (hx.mono fun _ ↦ Eq.symm)

private theorem eLpNorm_mul_const_ennreal_le {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (c : ℝ≥0∞) {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (fun x ↦ f x * c) p μ ≤ c * eLpNorm f p μ := by
  rcases eq_or_ne c 0 with rfl | hc0; · simp
  rcases eq_or_ne c ∞ with rfl | hctop
  · by_cases hf0 : eLpNorm f p μ = 0
    · have hmul : (fun x ↦ f x * ∞) =ᵐ[μ] 0 :=
        ((eLpNorm_eq_zero_iff hp).1 hf0).mono fun _ hx ↦ by simp [hx]
      rw [eLpNorm_congr_ae hmul, eLpNorm_zero]; exact zero_le
    · rw [ENNReal.top_mul hf0]; exact le_top
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top (hf.mul_const c).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound <| (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono
      fun _ hx ↦ by simpa only [eNorm_eq_self, mul_comm c] using mul_le_mul_left hx c
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp hptop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop (hf.mul_const c).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hf.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [show (fun x ↦ (f x * c) ^ p.toReal) = fun x ↦ f x ^ p.toReal * c ^ p.toReal from
        funext fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      lintegral_mul_const'' _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one, mul_comm]

section BoundHelpers
variable [RCLike 𝕜] [SFinite ν] {K : α → β → 𝕜} {p : ℝ≥0∞} {C : ℝ≥0}
  (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
  (hbound : ∀ g : β → ℝ≥0∞, AEMeasurable g ν →
    eLpNorm (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * g y ∂ν) p μ ≤ C * eLpNorm g p ν)
include hK hbound

private theorem ae_integrable_mul_of_bound (hp : p ≠ 0) {u : β → 𝕜} (hu : MemLp u p ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * u y) ν := by
  have hmem : MemLp (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * ‖u y‖ₑ ∂ν) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero hp).mpr <|
      (hbound _ hu.aestronglyMeasurable.eNorm).trans_lt <| by
        rw [eLpNorm_eNorm _ hu.aestronglyMeasurable]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top
  filter_upwards [hmem.ae_enorm_lt_top hp,
    (hK.mul hu.aestronglyMeasurable.comp_snd).prodMk_left] with x hfin hmeas
  exact ⟨hmeas, by simpa only [hasFiniteIntegral_iff_eNorm, eNorm_mul, eNorm_eq_self] using hfin⟩

private theorem eLpNorm_integral_mul_le_of_bound {u : β → 𝕜} (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun x ↦ ∫ y, K x y * u y ∂ν) p μ ≤ C * eLpNorm u p ν :=
  (eLpNorm_mono_eNorm (hK.mul hu.comp_snd).integral_prod_right' fun _ ↦ by
    rw [eNorm_eq_self]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun _ ↦ eNorm_mul _ _)).trans <|
    (hbound _ hu.eNorm).trans_eq (by rw [eLpNorm_eNorm _ hu])

private theorem memLp_integral_mul_of_bound (hp : p ≠ 0) {u : β → 𝕜} (hu : MemLp u p ν) :
    MemLp (fun x ↦ ∫ y, K x y * u y ∂ν) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero hp).mpr <|
    (eLpNorm_integral_mul_le_of_bound hK hbound hu.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top)

private def kernelCLMOfBound [Fact (1 ≤ p)] : Lp 𝕜 p ν →L[𝕜] Lp 𝕜 p μ :=
  LinearMap.mkContinuous
    { toFun u := (memLp_integral_mul_of_bound hK hbound (zero_lt_one.trans_le Fact.out).ne'
        (Lp.memLp u)).toLp
      map_add' u v := by
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_integrable_mul_of_bound hK hbound hp0 (Lp.memLp u),
          ae_integrable_mul_of_bound hK hbound hp0 (Lp.memLp v)] with _ hu hv
        rw [Pi.add_apply, ← integral_add hu hv]
        exact integral_congr_ae ((Lp.coeFn_add u v).mono fun _ hy ↦ by
          dsimp only; rw [hy, Pi.add_apply, mul_add])
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun _ ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c u).mono fun _ hy ↦ by
          dsimp only; rw [hy, Pi.smul_apply, smul_eq_mul]; ring) }
    C fun u ↦ by
      refine (Lp.norm_toLp _ (memLp_integral_mul_of_bound hK hbound
        (zero_lt_one.trans_le Fact.out).ne' (Lp.memLp u))).trans_le
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
      rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal,
        ofReal_norm, MeasureTheory.Lp.eNorm_def]
      exact eLpNorm_integral_mul_le_of_bound hK hbound (Lp.memLp u).aestronglyMeasurable

private theorem norm_kernelCLMOfBound_le [Fact (1 ≤ p)] :
    ‖kernelCLMOfBound hK hbound‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ (NNReal.coe_nonneg C) _

end BoundHelpers
end PrivateEngine

/-! ### Section 1: Scalar Schur/Folland integral operators -/

section EssSupBridges

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- `ℝ≥0∞` `essSup` bridge: `essSup (fun x ↦ ∫⁻ y, ‖K x y‖ₑ ∂ν) μ ≤ A` yields
`∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A` with no integrability or boundedness assumptions. -/
theorem ae_lintegral_enorm_le_of_essSup_le [ENorm E] {K : α → β → E} {A : ℝ≥0∞}
    (hA : essSup (fun x ↦ ∫⁻ y, ‖K x y‖ₑ ∂ν) μ ≤ A) : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A :=
  (ENNReal.ae_le_essSup fun x ↦ ∫⁻ y, ‖K x y‖ₑ ∂ν).mono fun _ hx ↦ hx.trans hA

/-- Real-valued `essSup` bridge: if `K x` is a.e. integrable and `x ↦ ∫ y, ‖K x y‖ ∂ν` is
essentially bounded above by `C ≥ 0`, then `∫⁻ y, ‖K x y‖ₑ ∂ν ≤ ENNReal.ofNNReal ⟨C, hC⟩` a.e. -/
theorem ae_lintegral_enorm_le_of_essSup_integral_norm_le [NormedAddCommGroup E] {K : α → β → E}
    (hInt : ∀ᵐ x ∂μ, Integrable (K x) ν)
    (hBdd : Filter.IsBoundedUnder (· ≤ ·) (ae μ) (fun x ↦ ∫ y, ‖K x y‖ ∂ν))
    {C : ℝ} (hC : 0 ≤ C) (hEss : essSup (fun x ↦ ∫ y, ‖K x y‖ ∂ν) μ ≤ C) :
    ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ ENNReal.ofNNReal (NNReal.mk C hC) := by
  filter_upwards [hInt, ae_le_essSup hBdd] with x hxInt hxEss
  rw [← ENNReal.ofReal_eq_coe_nnreal hC,
    show ∫⁻ y, ‖K x y‖ₑ ∂ν = ENNReal.ofReal (∫ y, ‖K x y‖ ∂ν) by
      rw [ofReal_integral_eq_lintegral_ofReal hxInt.norm (.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun y ↦ (ofReal_norm (K x y)).symm]
  exact ENNReal.ofReal_le_ofReal (hxEss.trans hEss)

end EssSupBridges

section ScalarSchur

private def scalarOpKernel {α β 𝕜 : Type*} [RCLike 𝕜] (K : α → β → 𝕜) : α → β → 𝕜 →L[𝕜] 𝕜 :=
  fun x y ↦ K x y • ContinuousLinearMap.id 𝕜 𝕜

private theorem enorm_scalarOpKernel {α β 𝕜 : Type*} [RCLike 𝕜] (K : α → β → 𝕜) (x : α) (y : β) :
    ‖scalarOpKernel K x y‖ₑ = ‖K x y‖ₑ := by
  change ‖K x y • ContinuousLinearMap.id 𝕜 𝕜‖ₑ = ‖K x y‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, norm_smul, ContinuousLinearMap.norm_id, mul_one]

private theorem aestronglyMeasurable_scalarOpKernel {α β 𝕜 : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {K : α → β → 𝕜}
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)) :
    AEStronglyMeasurable (uncurry (scalarOpKernel K)) (μ.prod ν) :=
  ((continuous_id.smul continuous_const :
    Continuous fun c : 𝕜 ↦ c • ContinuousLinearMap.id 𝕜 𝕜).comp_aestronglyMeasurable hK)

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [RCLike 𝕜]

/-- Fiberwise integrability for a scalar kernel satisfying Schur's row and column bounds. -/
theorem ae_integrable_scalarKernel_mul {K : α → β → 𝕜} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (u : Lp 𝕜 p ν) : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * u y) ν :=
  (TauCeti.ae_integrable_apply_of_memLp (aestronglyMeasurable_scalarOpKernel hK)
    (Lp.memLp u) Fact.out (hA.mono fun _ hx ↦ by simpa only [enorm_scalarOpKernel] using hx)
    (hB.mono fun _ hy ↦ by simpa only [enorm_scalarOpKernel] using hy)).mono fun _ hx ↦ by
      simpa only [scalarOpKernel, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hx

/-- Scalar integral operator `u ↦ (x ↦ ∫ y, K x y * u y ∂ν)` on `Lᵖ` (`1 ≤ p ≤ ∞`),
wrapping `TauCeti.integralOperatorLp`. -/
def scalarKernelCLM (K : α → β → 𝕜) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    Lp 𝕜 p ν →L[𝕜] Lp 𝕜 p μ :=
  TauCeti.integralOperatorLp (scalarOpKernel K) p (aestronglyMeasurable_scalarOpKernel hK)
    (hA.mono fun _ hx ↦ by simpa only [enorm_scalarOpKernel] using hx)
    (hB.mono fun _ hy ↦ by simpa only [enorm_scalarOpKernel] using hy)

section ScalarKernelCLM
variable {K : α → β → 𝕜} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)} {A B : ℝ≥0}
  {hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A} {hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B}

/-- `scalarKernelCLM` acts almost everywhere by `x ↦ ∫ y, K x y * u y ∂ν`. -/
theorem coeFn_scalarKernelCLM (u : Lp 𝕜 p ν) :
    scalarKernelCLM K p hK hA hB u =ᵐ[μ] fun x ↦ ∫ y, K x y * u y ∂ν := by
  simpa only [scalarKernelCLM, scalarOpKernel, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using TauCeti.coeFn_integralOperatorLp (K := scalarOpKernel K) (p := p)
      (hK := aestronglyMeasurable_scalarOpKernel hK)
      (hA := hA.mono fun _ hx ↦ by simpa only [enorm_scalarOpKernel] using hx)
      (hB := hB.mono fun _ hy ↦ by simpa only [enorm_scalarOpKernel] using hy) u

/-- Equality characterization for `scalarKernelCLM`. -/
theorem scalarKernelCLM_eq_iff {u : Lp 𝕜 p ν} {v : Lp 𝕜 p μ} :
    scalarKernelCLM K p hK hA hB u = v ↔ (fun x ↦ ∫ y, K x y * u y ∂ν) =ᵐ[μ] v :=
  ⟨fun h ↦ h ▸ (coeFn_scalarKernelCLM u).symm, fun h ↦ Lp.ext ((coeFn_scalarKernelCLM u).trans h)⟩

/-- Schur's test norm bound for `scalarKernelCLM`. -/
theorem norm_scalarKernelCLM_le :
    ‖scalarKernelCLM K p hK hA hB‖ ≤ ((A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ : ℝ≥0) : ℝ) :=
  TauCeti.norm_integralOperatorLp_le

/-- Coarse Schur norm bound `‖scalarKernelCLM ...‖ ≤ max A B`. -/
theorem norm_scalarKernelCLM_le_max : ‖scalarKernelCLM K p hK hA hB‖ ≤ max A B :=
  TauCeti.norm_integralOperatorLp_le_max

end ScalarKernelCLM
end ScalarSchur

/-! ### Section 2: Hille–Tamarkin mixed-norm kernel operators -/

section HilleTamarkin

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- A kernel `K : α → β → E` is **Hille–Tamarkin** with conjugate exponents `p, q` (`1 < p, q < ∞`)
if it is a.e. strongly measurable on `μ.prod ν` and
`∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ < ∞`. -/
def IsHilleTamarkinKernel [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β)
    (p q : ℝ) (K : α → β → E) : Prop :=
  p.HolderConjugate q ∧ AEStronglyMeasurable (uncurry K) (μ.prod ν) ∧
    ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ < ∞

@[simp, grind =]
theorem isHilleTamarkinKernel_iff [NormedAddCommGroup E] {p q : ℝ} {K : α → β → E} :
    IsHilleTamarkinKernel μ ν p q K ↔
      p.HolderConjugate q ∧ AEStronglyMeasurable (uncurry K) (μ.prod ν) ∧
        ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ < ∞ := Iff.rfl

section NormedGroup
variable [NormedAddCommGroup E] {p q : ℝ} {K : α → β → E}

/-- Projection extracting `p.HolderConjugate q`. -/
theorem IsHilleTamarkinKernel.holderConjugate (hK : IsHilleTamarkinKernel μ ν p q K) :
    p.HolderConjugate q := hK.1

/-- Projection extracting product-measure strong measurability. -/
theorem IsHilleTamarkinKernel.aestronglyMeasurable (hK : IsHilleTamarkinKernel μ ν p q K) :
    AEStronglyMeasurable (uncurry K) (μ.prod ν) := hK.2.1

/-- Projection extracting finiteness of the mixed-norm double integral. -/
theorem IsHilleTamarkinKernel.lintegral_lt_top (hK : IsHilleTamarkinKernel μ ν p q K) :
    ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ < ∞ := hK.2.2

/-- A Hille–Tamarkin exponent `p` satisfies `1 ≤ ENNReal.ofReal p`. -/
theorem IsHilleTamarkinKernel.fact_one_le_ofReal (hK : IsHilleTamarkinKernel μ ν p q K) :
    Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.1 hK.holderConjugate).1.le⟩

/-- Real-valued Hutson–Pym bridge to `IsHilleTamarkinKernel`. -/
theorem isHilleTamarkinKernel_of_integrable_rpow (hpq : p.HolderConjugate q)
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hrow : ∀ᵐ x ∂μ, Integrable (fun y ↦ ‖K x y‖ ^ q) ν)
    (houter : Integrable (fun x ↦ (∫ y, ‖K x y‖ ^ q ∂ν) ^ (p / q)) μ) :
    IsHilleTamarkinKernel μ ν p q K := by
  refine ⟨hpq, hK, ?_⟩
  have hcongr : (fun x ↦ (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal ((∫ y, ‖K x y‖ ^ q ∂ν) ^ (p / q)) :=
    hrow.mono fun x hx ↦ by
      dsimp only
      rw [show ∫⁻ y, ‖K x y‖ₑ ^ q ∂ν = ENNReal.ofReal (∫ y, ‖K x y‖ ^ q ∂ν) by
          rw [ofReal_integral_eq_lintegral_ofReal hx
            (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
          exact lintegral_congr fun _ ↦ by
            rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le],
        ← ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (div_nonneg hpq.pos.le hpq.symm.pos.le)]
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal houter
    (.of_forall fun _ ↦ Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
  exact ENNReal.ofReal_lt_top

/-- Non-negative `Lᵖ` seminorm bound for a Hille–Tamarkin kernel. -/
theorem eLpNorm_lintegral_mul_le_hilleTamarkin [SFinite ν]
    (hK : IsHilleTamarkinKernel μ ν p q K) {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * g y ∂ν) (ENNReal.ofReal p) μ ≤
      (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^ (1 / p) *
        eLpNorm g (ENNReal.ofReal p) ν := by
  have hpq := hK.holderConjugate; have hp0 : 0 < p := hpq.pos
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hk : AEMeasurable (uncurry fun x y ↦ ‖K x y‖ₑ) (μ.prod ν) := hK.aestronglyMeasurable.eNorm
  have hmeas : AEMeasurable (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * g y ∂ν) μ :=
    (hk.mul hg.comp_snd).lintegral_prod_right'
  have hkpow : AEMeasurable (fun x ↦ (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q)) μ :=
    ((hk.pow_const q).lintegral_prod_right').pow_const (p / q)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  have hinner : ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * g y ∂ν) ^ p ∂μ ≤
      (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) * ∫⁻ y, g y ^ p ∂ν := by
    refine (lintegral_mono_ae ?_).trans_eq (lintegral_mul_const'' _ hkpow)
    filter_upwards [ae_aemeasurable_left hk] with x hkx
    calc (∫⁻ y, ‖K x y‖ₑ * g y ∂ν) ^ p
        ≤ ((∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (1 / q) * (∫⁻ y, g y ^ p ∂ν) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm hkx hg) hp0.le
      _ = (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) * ∫⁻ y, g y ^ p ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
  exact (ENNReal.rpow_le_rpow hinner (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))

private theorem hilleTamarkin_const_lt_top (hK : IsHilleTamarkinKernel μ ν p q K) :
    (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^ (1 / p) < ∞ :=
  ENNReal.rpow_lt_top_of_nonneg (by have := hK.holderConjugate.pos; positivity)
    hK.lintegral_lt_top.ne

end NormedGroup

section HilleTamarkinCLM
variable {𝕜 : Type*} [RCLike 𝕜] [SFinite ν] {p q : ℝ} {K : α → β → 𝕜}

private theorem hilleTamarkin_nnreal_bound (hK : IsHilleTamarkinKernel μ ν p q K)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * g y ∂ν) (ENNReal.ofReal p) μ ≤
      (((∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^ (1 / p)).toNNReal : ℝ≥0) *
        eLpNorm g (ENNReal.ofReal p) ν := by
  rw [ENNReal.coe_toNNReal (hilleTamarkin_const_lt_top hK).ne]
  exact eLpNorm_lintegral_mul_le_hilleTamarkin hK hg

/-- For a Hille–Tamarkin kernel `K` and `u ∈ Lᵖ(ν)`, `y ↦ K x y * u y` is a.e. integrable. -/
theorem ae_integrable_hilleTamarkin_mul (hK : IsHilleTamarkinKernel μ ν p q K)
    (u : Lp 𝕜 (ENNReal.ofReal p) ν) : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * u y) ν :=
  ae_integrable_mul_of_bound hK.aestronglyMeasurable
    (fun _ hg ↦ hilleTamarkin_nnreal_bound hK hg)
    (ENNReal.ofReal_pos.2 hK.holderConjugate.pos).ne' (Lp.memLp u)

/-- Bounded integral operator `Lp 𝕜 (ENNReal.ofReal p) ν →L[𝕜] Lp 𝕜 (ENNReal.ofReal p) μ`
induced by a Hille–Tamarkin kernel `K`. -/
def hilleTamarkinCLM (K : α → β → 𝕜) {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hK : IsHilleTamarkinKernel μ ν p q K) :
    Lp 𝕜 (ENNReal.ofReal p) ν →L[𝕜] Lp 𝕜 (ENNReal.ofReal p) μ :=
  kernelCLMOfBound hK.aestronglyMeasurable (fun _ hg ↦ hilleTamarkin_nnreal_bound hK hg)

/-- `hilleTamarkinCLM` acts almost everywhere by `x ↦ ∫ y, K x y * u y ∂ν`. -/
theorem coeFn_hilleTamarkinCLM [Fact (1 ≤ ENNReal.ofReal p)]
    (hK : IsHilleTamarkinKernel μ ν p q K) (u : Lp 𝕜 (ENNReal.ofReal p) ν) :
    hilleTamarkinCLM K hK u =ᵐ[μ] fun x ↦ ∫ y, K x y * u y ∂ν :=
  MemLp.coeFn_toLp (memLp_integral_mul_of_bound hK.aestronglyMeasurable
    (fun _ hg ↦ hilleTamarkin_nnreal_bound hK hg) (zero_lt_one.trans_le Fact.out).ne'
    (Lp.memLp u))

/-- Equality characterization for `hilleTamarkinCLM`. -/
theorem hilleTamarkinCLM_eq_iff [Fact (1 ≤ ENNReal.ofReal p)]
    (hK : IsHilleTamarkinKernel μ ν p q K) {u : Lp 𝕜 (ENNReal.ofReal p) ν}
    {v : Lp 𝕜 (ENNReal.ofReal p) μ} :
    hilleTamarkinCLM K hK u = v ↔ (fun x ↦ ∫ y, K x y * u y ∂ν) =ᵐ[μ] v :=
  ⟨fun h ↦ h ▸ (coeFn_hilleTamarkinCLM hK u).symm,
    fun h ↦ Lp.ext ((coeFn_hilleTamarkinCLM hK u).trans h)⟩

/-- Operator-norm bound for `hilleTamarkinCLM`. -/
theorem norm_hilleTamarkinCLM_le [Fact (1 ≤ ENNReal.ofReal p)]
    (hK : IsHilleTamarkinKernel μ ν p q K) :
    ‖hilleTamarkinCLM K hK‖ ≤
      ((∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^ (1 / p)).toReal :=
  norm_kernelCLMOfBound_le hK.aestronglyMeasurable (fun _ hg ↦ hilleTamarkin_nnreal_bound hK hg)

end HilleTamarkinCLM
end HilleTamarkin

/-! ### Section 3: Rank-one separable kernel operators -/

section RankOne

variable {α β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
  {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]

/-- For `c ∈ L^q(ν)` and `u ∈ L^p(ν)` with `p, q` Hölder conjugate (`1 ≤ p, q ≤ ∞`),
`y ↦ (a x * c y) * u y` is integrable for every `x : α`. -/
theorem integrable_rankOne_mul {a : α → 𝕜} {c : β → 𝕜} (hc : MemLp c q ν)
    (u : Lp 𝕜 p ν) (x : α) : Integrable (fun y ↦ (a x * c y) * u y) ν := by
  simpa only [mul_assoc] using
    (memLp_one_iff_integrable.1 (hc.fun_mul (Lp.memLp u))).const_mul (a x)

variable [MeasurableSpace α] {μ : Measure α}

/-- Almost-everywhere fiberwise integrability for a rank-one kernel `(x, y) ↦ a x * c y`. -/
theorem ae_integrable_rankOne_mul {a : α → 𝕜} {c : β → 𝕜} (hc : MemLp c q ν) (u : Lp 𝕜 p ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ (a x * c y) * u y) ν := .of_forall (integrable_rankOne_mul hc u)

/-- Rank-one separable kernel operator `u ↦ (∫ y, c y * u y ∂ν) • a` from `Lp 𝕜 p ν` to
`Lp 𝕜 p μ` for all Hölder conjugate exponents `1 ≤ p, q ≤ ∞`. -/
def rankOneKernelCLM [Fact (1 ≤ p)] {a : α → 𝕜} {c : β → 𝕜}
    (ha : MemLp a p μ) (hc : MemLp c q ν) : Lp 𝕜 p ν →L[𝕜] Lp 𝕜 p μ :=
  LinearMap.mkContinuous
    { toFun u := (∫ y, c y * u y ∂ν) • ha.toLp a
      map_add' u v := by
        rw [← add_smul, ← integral_add (memLp_one_iff_integrable.1 (hc.fun_mul (Lp.memLp u)))
          (memLp_one_iff_integrable.1 (hc.fun_mul (Lp.memLp v)))]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' r u := by
        rw [RingHom.id_apply, ← mul_smul, ← integral_const_mul]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r u] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    (eLpNorm a p μ * eLpNorm c q ν).toReal fun u ↦ by
      have hcu : ‖∫ y, c y * u y ∂ν‖ ≤ (eLpNorm c q ν).toReal * ‖u‖ := by
        rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
        refine ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg u)) ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.eLpNorm_lt_top.ne,
          ofReal_norm, MeasureTheory.Lp.eNorm_def]
        exact (eNorm_integral_le_lintegral_eNorm _).trans <|
          (eLpNorm_one_eq_lintegral_eNorm
            (hc.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)).symm.le.trans <|
          eLpNorm_smul_le_mul_eLpNorm hc.aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable
      change ‖(∫ y, c y * u y ∂ν) • ha.toLp a‖ ≤ _
      rw [norm_smul, ENNReal.toReal_mul, Lp.norm_toLp a ha]
      exact (mul_le_mul_of_nonneg_right hcu ENNReal.toReal_nonneg).trans_eq (by ring)

@[simp, grind =]
theorem rankOneKernelCLM_apply [Fact (1 ≤ p)] {a : α → 𝕜} {c : β → 𝕜}
    (ha : MemLp a p μ) (hc : MemLp c q ν) (u : Lp 𝕜 p ν) :
    rankOneKernelCLM ha hc u = (∫ y, c y * u y ∂ν) • ha.toLp a := by
  dsimp only [rankOneKernelCLM]; exact rfl

/-- `rankOneKernelCLM` acts a.e. as the integral operator with kernel `(x, y) ↦ a x * c y`. -/
theorem coeFn_rankOneKernelCLM [Fact (1 ≤ p)] {a : α → 𝕜} {c : β → 𝕜}
    (ha : MemLp a p μ) (hc : MemLp c q ν) (u : Lp 𝕜 p ν) :
    rankOneKernelCLM ha hc u =ᵐ[μ] fun x ↦ ∫ y, (a x * c y) * u y ∂ν := by
  filter_upwards [Lp.coeFn_smul (∫ y, c y * u y ∂ν) (ha.toLp a), ha.coeFn_toLp] with x h1 h2
  rw [rankOneKernelCLM_apply, h1, Pi.smul_apply, h2, smul_eq_mul, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

/-- Operator-norm bound for `rankOneKernelCLM`. -/
theorem norm_rankOneKernelCLM_le [Fact (1 ≤ p)] {a : α → 𝕜} {c : β → 𝕜}
    (ha : MemLp a p μ) (hc : MemLp c q ν) :
    ‖rankOneKernelCLM ha hc‖ ≤ (eLpNorm a p μ * eLpNorm c q ν).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

end RankOne

/-! ### Section 4: Iterated kernels -/

section IteratedKernel

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

/-- The `m`-th iterated Bochner kernel of `K : Ω → Ω → 𝕜`:
`iteratedKernel μ K 0 = K`, `iteratedKernel μ K (m + 1) t s = ∫ τ, K t τ * K_m τ s ∂μ`. -/
@[expose]
def iteratedKernel (μ : Measure Ω) (K : Ω → Ω → 𝕜) : ℕ → Ω → Ω → 𝕜
  | 0 => K
  | m + 1 => fun t s ↦ ∫ τ, K t τ * iteratedKernel μ K m τ s ∂μ

@[simp, grind =]
theorem iteratedKernel_zero (μ : Measure Ω) (K : Ω → Ω → 𝕜) : iteratedKernel μ K 0 = K := rfl

@[simp, grind =]
theorem iteratedKernel_succ (μ : Measure Ω) (K : Ω → Ω → 𝕜) (m : ℕ) (t s : Ω) :
    iteratedKernel μ K (m + 1) t s = ∫ τ, K t τ * iteratedKernel μ K m τ s ∂μ := rfl

@[simp, grind =]
theorem iteratedKernel_zero_kernel (μ : Measure Ω) (m : ℕ) (t s : Ω) :
    iteratedKernel μ (fun _ _ ↦ (0 : 𝕜)) m t s = 0 := by
  induction m with | zero => rfl | succ _ _ => simp [iteratedKernel_succ]

/-- Pointwise extended-norm bound for the `(m + 1)`-st iterated kernel. -/
theorem enorm_iteratedKernel_succ_le (μ : Measure Ω) (K : Ω → Ω → 𝕜) (m : ℕ) (t s : Ω) :
    ‖iteratedKernel μ K (m + 1) t s‖ₑ ≤ ∫⁻ τ, ‖K t τ‖ₑ * ‖iteratedKernel μ K m τ s‖ₑ ∂μ :=
  (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun _ ↦ eNorm_mul _ _)

/-- Exact compatibility of `iteratedKernel` with right-indicator restriction to a measurable `E`.
Holds unconditionally without integrability hypotheses. -/
theorem iteratedKernel_indicator_right (μ : Measure Ω) (K : Ω → Ω → 𝕜)
    {E : Set Ω} (hE : MeasurableSet E) (m : ℕ) (t s : Ω) :
    iteratedKernel μ (fun t s ↦ E.indicator (K t) s) m t s =
      E.indicator (iteratedKernel (μ.restrict E) K m t) s := by
  induction m generalizing t s with
  | zero => rfl
  | succ m ih =>
    rw [iteratedKernel_succ]; simp_rw [ih]
    by_cases hs : s ∈ E
    · rw [Set.indicator_of_mem hs, iteratedKernel_succ, ← integral_indicator hE]
      congr 1; ext τ; by_cases hτ : τ ∈ E <;> simp [hτ, hs]
    · simp [hs]

/-- Exact closed-form formula for the iterated kernel of a rank-one kernel `(t, s) ↦ a t * c s`.
Holds unconditionally without integrability hypotheses. -/
theorem iteratedKernel_mul (μ : Measure Ω) (a c : Ω → 𝕜) (m : ℕ) (t s : Ω) :
    iteratedKernel μ (fun t s ↦ a t * c s) m t s = a t * c s * (∫ τ, a τ * c τ ∂μ) ^ m := by
  induction m generalizing t s with
  | zero => simp
  | succ m ih =>
    rw [iteratedKernel_succ]; simp_rw [ih]
    rw [show (fun τ ↦ (a t * c τ) * (a τ * c s * (∫ u, a u * c u ∂μ) ^ m)) =
        fun τ ↦ (a t * c s * (∫ u, a u * c u ∂μ) ^ m) * (a τ * c τ) from funext fun _ ↦ by ring,
      integral_const_mul, pow_succ, mul_assoc]

end IteratedKernel

/-! ### Section 5: Krasnosel'skii regular kernels and iterated-kernel Fubini theorem -/

section RegularKernel

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A kernel `K : Ω → Ω → E` is **Krasnosel'skii regular** on `Lᵖ(Ω, μ)` (`IsRegularKernelLp`)
if it is a.e. strongly measurable on `μ.prod μ` and its modulus kernel `(t, s) ↦ ‖K t s‖ₑ`
defines a bounded integral operator on non-negative a.e. measurable functions in `Lᵖ(μ)`. -/
def IsRegularKernelLp [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ≥0∞) (K : Ω → Ω → E) : Prop :=
  AEStronglyMeasurable (uncurry K) (μ.prod μ) ∧
    ∃ C : ℝ≥0, ∀ g : Ω → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (fun t ↦ ∫⁻ s, ‖K t s‖ₑ * g s ∂μ) p μ ≤ C * eLpNorm g p μ

@[simp, grind =]
theorem isRegularKernelLp_iff [NormedAddCommGroup E] {p : ℝ≥0∞} {K : Ω → Ω → E} :
    IsRegularKernelLp μ p K ↔
      AEStronglyMeasurable (uncurry K) (μ.prod μ) ∧
        ∃ C : ℝ≥0, ∀ g : Ω → ℝ≥0∞, AEMeasurable g μ →
          eLpNorm (fun t ↦ ∫⁻ s, ‖K t s‖ₑ * g s ∂μ) p μ ≤ C * eLpNorm g p μ := Iff.rfl

section Criteria
variable [NormedAddCommGroup E]

/-- Projection extracting product-measure strong measurability from `IsRegularKernelLp`. -/
theorem IsRegularKernelLp.aestronglyMeasurable {p : ℝ≥0∞} {K : Ω → Ω → E}
    (hK : IsRegularKernelLp μ p K) : AEStronglyMeasurable (uncurry K) (μ.prod μ) := hK.1

/-- Projection extracting the uniform `ℝ≥0` operator bound for the modulus kernel. -/
theorem IsRegularKernelLp.exists_bound {p : ℝ≥0∞} {K : Ω → Ω → E}
    (hK : IsRegularKernelLp μ p K) :
    ∃ C : ℝ≥0, ∀ g : Ω → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (fun t ↦ ∫⁻ s, ‖K t s‖ₑ * g s ∂μ) p μ ≤ C * eLpNorm g p μ := hK.2

/-- **Schur criterion**: finite a.e. row bound `A` and column bound `B` imply regularity on
`Lᵖ(μ)` for all `1 ≤ p ≤ ∞`. -/
theorem isRegularKernelLp_of_schur [SFinite μ] {p : ℝ≥0∞} {K : Ω → Ω → E}
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) (hp : 1 ≤ p) {A B : ℝ≥0}
    (hA : ∀ᵐ t ∂μ, ∫⁻ s, ‖K t s‖ₑ ∂μ ≤ A) (hB : ∀ᵐ s ∂μ, ∫⁻ t, ‖K t s‖ₑ ∂μ ≤ B) :
    IsRegularKernelLp μ p K :=
  ⟨hK, A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹, fun _ hg ↦ by
    rw [TauCeti.coe_rpow_one_sub_toReal_inv_mul_rpow_toReal_inv hp A B]
    exact TauCeti.eLpNorm_lintegral_mul_le hK.eNorm hg hp hA hB⟩

/-- **Hille–Tamarkin criterion**: any Hille–Tamarkin kernel on `(μ, μ)` is regular on `Lᵖ(μ)`. -/
theorem isRegularKernelLp_of_hilleTamarkin [SFinite μ] {p q : ℝ} {K : Ω → Ω → E}
    (hK : IsHilleTamarkinKernel μ μ p q K) : IsRegularKernelLp μ (ENNReal.ofReal p) K :=
  ⟨hK.aestronglyMeasurable,
    ((∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂μ) ^ (p / q) ∂μ) ^ (1 / p)).toNNReal, fun _ hg ↦ by
      rw [ENNReal.coe_toNNReal (hilleTamarkin_const_lt_top hK).ne]
      exact eLpNorm_lintegral_mul_le_hilleTamarkin hK hg⟩

/-- **Rank-one criterion**: for Hölder conjugate `1 ≤ p, q ≤ ∞`, `a ∈ L^p(μ)`, and `c ∈ L^q(μ)`,
the separable kernel `(t, s) ↦ a t * c s` is regular on `Lᵖ(μ)`. -/
theorem isRegularKernelLp_of_mul {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {a c : Ω → 𝕜} (ha : MemLp a p μ) (hc : MemLp c q μ) :
    IsRegularKernelLp μ p (fun t s ↦ a t * c s) := by
  refine ⟨ha.aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable.comp_snd,
    (eLpNorm a p μ * eLpNorm c q μ).toNNReal, fun g hg ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_lt_top ha.eLpNorm_lt_top hc.eLpNorm_lt_top).ne]
  have hcg : AEMeasurable (fun s ↦ ‖c s‖ₑ * g s) μ := hc.aestronglyMeasurable.eNorm.fun_mul hg
  have hHolder : ∫⁻ s, ‖c s‖ₑ * g s ∂μ ≤ eLpNorm c q μ * eLpNorm g p μ := by
    calc ∫⁻ s, ‖c s‖ₑ * g s ∂μ
        = eLpNorm (fun s ↦ ‖c s‖ₑ * g s) 1 μ := by
            rw [eLpNorm_one_eq_lintegral_eNorm hcg.aestronglyMeasurable]; simp only [eNorm_eq_self]
      _ ≤ eLpNorm (fun s ↦ ‖c s‖ₑ) q μ * eLpNorm g p μ := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
            hc.aestronglyMeasurable.eNorm.aestronglyMeasurable hg.aestronglyMeasurable
      _ = eLpNorm c q μ * eLpNorm g p μ := by rw [eLpNorm_eNorm _ hc.aestronglyMeasurable]
  rw [show (fun t ↦ ∫⁻ s, ‖a t * c s‖ₑ * g s ∂μ) = fun t ↦ ‖a t‖ₑ * ∫⁻ s, ‖c s‖ₑ * g s ∂μ from
    funext fun t ↦ by rw [show (fun s ↦ ‖a t * c s‖ₑ * g s) = fun s ↦ ‖a t‖ₑ * (‖c s‖ₑ * g s) from
      funext fun s ↦ by rw [eNorm_mul, mul_assoc], lintegral_const_mul'' _ hcg]]
  calc eLpNorm (fun t ↦ ‖a t‖ₑ * ∫⁻ s, ‖c s‖ₑ * g s ∂μ) p μ
      ≤ (∫⁻ s, ‖c s‖ₑ * g s ∂μ) * eLpNorm (fun t ↦ ‖a t‖ₑ) p μ :=
        eLpNorm_mul_const_ennreal_le ha.aestronglyMeasurable.eNorm _
          (ENNReal.HolderConjugate.ne_zero p q)
    _ = (∫⁻ s, ‖c s‖ₑ * g s ∂μ) * eLpNorm a p μ := by rw [eLpNorm_eNorm _ ha.aestronglyMeasurable]
    _ ≤ (eLpNorm c q μ * eLpNorm g p μ) * eLpNorm a p μ := by gcongr
    _ = eLpNorm a p μ * eLpNorm c q μ * eLpNorm g p μ := by ring

/-- Right-indicator restriction preserves regularity. -/
theorem IsRegularKernelLp.indicator_right [SFinite μ] {p : ℝ≥0∞} {K : Ω → Ω → E}
    (hK : IsRegularKernelLp μ p K) {E : Set Ω} (hE : MeasurableSet E) :
    IsRegularKernelLp μ p (fun t s ↦ E.indicator (K t) s) := by
  obtain ⟨hmeas, C, hC⟩ := hK
  have hmeas' : AEStronglyMeasurable (uncurry fun t s ↦ E.indicator (K t) s) (μ.prod μ) := by
    rw [show uncurry (fun t s ↦ E.indicator (K t) s) = (Set.univ ×ˢ E).indicator (uncurry K) from
      funext fun ⟨_, s⟩ ↦ by by_cases hs : s ∈ E <;> simp [hs]]
    exact hmeas.indicator (MeasurableSet.univ.prod hE)
  refine ⟨hmeas', C, fun g hg ↦ (eLpNorm_mono_eNorm
    ((hmeas'.eNorm.mul hg.comp_snd).lintegral_prod_right').aestronglyMeasurable fun _ ↦ ?_).trans
    (hC g hg)⟩
  simpa only [eNorm_eq_self] using lintegral_mono fun s ↦ by by_cases hs : s ∈ E <;> simp [hs]

/-- Schur criterion for right-indicated kernels on `(μ, μ.restrict E)` for measurable `E`. -/
theorem isRegularKernelLp_indicator_right [SFinite μ] {p : ℝ≥0∞} {K : Ω → Ω → E}
    {E : Set Ω} (hE : MeasurableSet E)
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod (μ.restrict E))) (hp : 1 ≤ p) {A B : ℝ≥0}
    (hA : ∀ᵐ t ∂μ, ∫⁻ s in E, ‖K t s‖ₑ ∂μ ≤ A)
    (hB : ∀ᵐ s ∂(μ.restrict E), ∫⁻ t, ‖K t s‖ₑ ∂μ ≤ B) :
    IsRegularKernelLp μ p (fun t s ↦ E.indicator (K t) s) := by
  have hmeas : AEStronglyMeasurable (uncurry fun t s ↦ E.indicator (K t) s) (μ.prod μ) := by
    rw [show uncurry (fun t s ↦ E.indicator (K t) s) = (Set.univ ×ˢ E).indicator (uncurry K) from
        funext fun ⟨_, s⟩ ↦ by by_cases hs : s ∈ E <;> simp [hs],
      aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE),
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact hK
  refine isRegularKernelLp_of_schur hmeas hp (A := A) (B := B)
    (hA.mono fun t ht ↦ by
      rw [show (fun s ↦ ‖E.indicator (K t) s‖ₑ) = E.indicator (fun s ↦ ‖K t s‖ₑ) from
        funext fun s ↦ by by_cases hs : s ∈ E <;> simp [hs], lintegral_indicator hE]; exact ht)
    (((ae_restrict_iff' hE).1 hB).mono fun s hs ↦ by by_cases hsE : s ∈ E <;> simp [hsE, hs])

/-- Compact-continuous criterion: if `K` is continuous on `S ×ˢ T` for compact measurable sets
`T ⊆ S` with `μ S ≠ ∞`, then `(t, s) ↦ T.indicator (K t) s` is regular on `Lᵖ(μ.restrict S)`. -/
theorem isRegularKernelLp_of_continuousOn_compact [TopologicalSpace Ω]
    [OpensMeasurableSpace (Ω × Ω)] {p : ℝ≥0∞} {K : Ω → Ω → E} {S T : Set Ω}
    (hS : IsCompact S) (hT : IsCompact T) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hTS : T ⊆ S) (hμS : μ S ≠ ∞) (hK : ContinuousOn (uncurry K) (S ×ˢ T)) (hp : 1 ≤ p) :
    IsRegularKernelLp (μ.restrict S) p (fun t s ↦ T.indicator (K t) s) := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hμS.lt_top⟩
  have hμT : μ T ≠ ∞ := ne_top_of_le_ne_top hμS (measure_mono hTS)
  have hST : (μ.restrict S).restrict T = μ.restrict T := Measure.restrict_restrict_of_subset hTS
  obtain ⟨M, hM⟩ := (hS.prod hT).exists_bound_of_continuousOn hK
  let M₀ : ℝ≥0 := Real.toNNReal M
  have hbound : ∀ t ∈ S, ∀ s ∈ T, ‖K t s‖ₑ ≤ M₀ := fun t ht s hs ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM (t, s) ⟨ht, hs⟩)
  have hmeas_prod :
      AEStronglyMeasurable (uncurry K) ((μ.restrict S).prod ((μ.restrict S).restrict T)) := by
    rw [show (μ.restrict S).prod ((μ.restrict S).restrict T) =
        ((μ.restrict S).prod (μ.restrict S)).restrict (S ×ˢ T) by
      rw [← Measure.prod_restrict (μ := μ.restrict S) (ν := μ.restrict S),
        Measure.restrict_restrict_of_subset Set.Subset.rfl]]
    exact hK.aestronglyMeasurable_of_isCompact (hS.prod hT) (hSm.prod hTm)
  have hint : ∀ {A : Set Ω} (hA : μ A ≠ ∞) {f : Ω → ℝ≥0∞}, (∀ᵐ x ∂μ.restrict A, f x ≤ M₀) →
      ∫⁻ x, f x ∂μ.restrict A ≤ ((M₀ * (μ A).toNNReal : ℝ≥0) : ℝ≥0∞) := fun hA _ hf ↦
    (lintegral_mono_ae hf).trans_eq <| by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.coe_mul, ENNReal.coe_toNNReal hA]
  refine isRegularKernelLp_indicator_right (μ := μ.restrict S) hTm hmeas_prod hp
    (A := M₀ * (μ T).toNNReal) (B := M₀ * (μ S).toNNReal) ?_ ?_
  · filter_upwards [ae_restrict_mem hSm] with t ht
    rw [hST]; exact hint hμT ((ae_restrict_mem hTm).mono fun s hs ↦ hbound t ht s hs)
  · rw [hST]; filter_upwards [ae_restrict_mem hTm] with s hs
    exact hint hμS ((ae_restrict_mem hSm).mono fun t ht ↦ hbound t ht s hs)

end Criteria

section OperatorAndPowers

variable {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] {p : ℝ≥0∞} {K : Ω → Ω → 𝕜}

/-- Fiberwise integrability for a regular kernel: for `p ≠ 0` and `u ∈ Lᵖ(μ)`, `s ↦ K t s * u s`
is integrable for almost every `t`. -/
theorem IsRegularKernelLp.ae_integrable_mul (hK : IsRegularKernelLp μ p K) (hp : p ≠ 0)
    (u : Lp 𝕜 p μ) : ∀ᵐ t ∂μ, Integrable (fun s ↦ K t s * u s) μ := by
  obtain ⟨_, hC⟩ := hK.exists_bound
  exact ae_integrable_mul_of_bound hK.aestronglyMeasurable hC hp (Lp.memLp u)

/-- Bounded integral operator `Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ` for a regular kernel (`1 ≤ p ≤ ∞`). -/
def regularKernelCLM (K : Ω → Ω → 𝕜) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hK : IsRegularKernelLp μ p K) :
    Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  kernelCLMOfBound hK.aestronglyMeasurable hK.exists_bound.choose_spec

/-- `regularKernelCLM` acts almost everywhere by `t ↦ ∫ s, K t s * u s ∂μ`. -/
theorem coeFn_regularKernelCLM [Fact (1 ≤ p)] (hK : IsRegularKernelLp μ p K) (u : Lp 𝕜 p μ) :
    regularKernelCLM K p hK u =ᵐ[μ] fun t ↦ ∫ s, K t s * u s ∂μ :=
  MemLp.coeFn_toLp (memLp_integral_mul_of_bound hK.aestronglyMeasurable
    hK.exists_bound.choose_spec (zero_lt_one.trans_le Fact.out).ne' (Lp.memLp u))

/-- Equality characterization for `regularKernelCLM`. -/
theorem regularKernelCLM_eq_iff [Fact (1 ≤ p)] (hK : IsRegularKernelLp μ p K) {u v : Lp 𝕜 p μ} :
    regularKernelCLM K p hK u = v ↔ (fun t ↦ ∫ s, K t s * u s ∂μ) =ᵐ[μ] v :=
  ⟨fun h ↦ h ▸ (coeFn_regularKernelCLM hK u).symm,
    fun h ↦ Lp.ext ((coeFn_regularKernelCLM hK u).trans h)⟩

/-- Operator-norm bound for `regularKernelCLM` for any `C : ℝ≥0` bounding the modulus kernel. -/
theorem norm_regularKernelCLM_le [Fact (1 ≤ p)] (hK : IsRegularKernelLp μ p K) {C : ℝ≥0}
    (hC : ∀ g : Ω → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (fun t ↦ ∫⁻ s, ‖K t s‖ₑ * g s ∂μ) p μ ≤ C * eLpNorm g p μ) :
    ‖regularKernelCLM K p hK‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg C) fun u ↦ ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_regularKernelCLM hK u)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, ofReal_norm,
    MeasureTheory.Lp.eNorm_def]
  exact eLpNorm_integral_mul_le_of_bound hK.aestronglyMeasurable hC
    (Lp.memLp u).aestronglyMeasurable

/-- Product-measure strong measurability of all iterated kernels of a regular kernel. -/
theorem IsRegularKernelLp.aestronglyMeasurable_iteratedKernel (hK : IsRegularKernelLp μ p K)
    (m : ℕ) : AEStronglyMeasurable (uncurry (iteratedKernel μ K m)) (μ.prod μ) := by
  have hqL : QuasiMeasurePreserving (fun p : (Ω × Ω) × Ω ↦ (p.1.1, p.2))
      ((μ.prod μ).prod μ) (μ.prod μ) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).prodMap (QuasiMeasurePreserving.id μ)
  have hqR : QuasiMeasurePreserving (fun p : (Ω × Ω) × Ω ↦ (p.2, p.1.2))
      ((μ.prod μ).prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.comp
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).prodMap
        (QuasiMeasurePreserving.id μ))
  induction m with
  | zero => exact hK.aestronglyMeasurable
  | succ _ ih =>
    exact ((hK.aestronglyMeasurable.comp_quasiMeasurePreserving hqL).mul
      (ih.comp_quasiMeasurePreserving hqR)).integral_prod_right'

/-- Almost-everywhere Tonelli majorization for iterated kernels. -/
theorem IsRegularKernelLp.enorm_iteratedKernel_le (hK : IsRegularKernelLp μ p K) (m : ℕ)
    {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∀ᵐ t ∂μ, ∫⁻ s, ‖iteratedKernel μ K (m + 1) t s‖ₑ * g s ∂μ ≤
      ∫⁻ τ, ‖K t τ‖ₑ * (∫⁻ s, ‖iteratedKernel μ K m τ s‖ₑ * g s ∂μ) ∂μ := by
  have hk : AEMeasurable (uncurry fun t τ ↦ ‖K t τ‖ₑ) (μ.prod μ) := hK.aestronglyMeasurable.eNorm
  have hKm := (hK.aestronglyMeasurable_iteratedKernel m).eNorm
  have hKmg : AEMeasurable (uncurry fun τ s ↦ ‖iteratedKernel μ K m τ s‖ₑ * g s) (μ.prod μ) :=
    hKm.mul hg.comp_snd
  filter_upwards [ae_aemeasurable_left hk] with t hkt
  have hF : AEMeasurable (uncurry fun τ s ↦ ‖K t τ‖ₑ * ‖iteratedKernel μ K m τ s‖ₑ) (μ.prod μ) :=
    hkt.comp_fst.mul hKm
  have hF_col : ∀ᵐ s ∂μ, AEMeasurable (fun τ ↦ ‖K t τ‖ₑ * ‖iteratedKernel μ K m τ s‖ₑ) μ :=
    (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      hF.ae_eq_mk)).mono fun _ hs ↦
      (hF.measurable_mk.comp measurable_prodMk_right).aemeasurable.congr (hs.mono fun _ ↦ Eq.symm)
  calc ∫⁻ s, ‖iteratedKernel μ K (m + 1) t s‖ₑ * g s ∂μ
      ≤ ∫⁻ s, (∫⁻ τ, ‖K t τ‖ₑ * ‖iteratedKernel μ K m τ s‖ₑ ∂μ) * g s ∂μ :=
        lintegral_mono fun s ↦ by have := enorm_iteratedKernel_succ_le μ K m t s; gcongr
    _ = ∫⁻ s, ∫⁻ τ, ‖K t τ‖ₑ * ‖iteratedKernel μ K m τ s‖ₑ * g s ∂μ ∂μ :=
        lintegral_congr_ae (hF_col.mono fun s hs ↦ (lintegral_mul_const'' (g s) hs).symm)
    _ = ∫⁻ τ, ∫⁻ s, ‖K t τ‖ₑ * (‖iteratedKernel μ K m τ s‖ₑ * g s) ∂μ ∂μ := by
        simpa only [mul_assoc] using (lintegral_lintegral_swap (hkt.comp_fst.mul hKmg)).symm
    _ = ∫⁻ τ, ‖K t τ‖ₑ * ∫⁻ s, ‖iteratedKernel μ K m τ s‖ₑ * g s ∂μ ∂μ :=
        lintegral_congr_ae ((ae_aemeasurable_left hKmg).mono fun _ hτ ↦ lintegral_const_mul'' _ hτ)

/-- Explicit `Lᵖ` bound for iterated kernels: `C` for `K` yields `C ^ (m + 1)` for `K_m`. -/
theorem IsRegularKernelLp.eLpNorm_lintegral_iteratedKernel_le (hK : IsRegularKernelLp μ p K)
    {C : ℝ≥0} (hC : ∀ g : Ω → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (fun t ↦ ∫⁻ s, ‖K t s‖ₑ * g s ∂μ) p μ ≤ C * eLpNorm g p μ)
    (m : ℕ) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) :
    eLpNorm (fun t ↦ ∫⁻ s, ‖iteratedKernel μ K m t s‖ₑ * g s ∂μ) p μ ≤
      ((C ^ (m + 1) : ℝ≥0) : ℝ≥0∞) * eLpNorm g p μ := by
  induction m with
  | zero => simpa only [iteratedKernel_zero, zero_add, pow_one] using hC g hg
  | succ m ih =>
    have hKm_m := ((hK.aestronglyMeasurable_iteratedKernel m).eNorm.mul
      hg.comp_snd).lintegral_prod_right'
    have hLHS_m := ((hK.aestronglyMeasurable_iteratedKernel (m + 1)).eNorm.mul
      hg.comp_snd).lintegral_prod_right'
    calc eLpNorm (fun t ↦ ∫⁻ s, ‖iteratedKernel μ K (m + 1) t s‖ₑ * g s ∂μ) p μ
        ≤ eLpNorm (fun t ↦ ∫⁻ τ, ‖K t τ‖ₑ *
            (∫⁻ s, ‖iteratedKernel μ K m τ s‖ₑ * g s ∂μ) ∂μ) p μ :=
          eLpNorm_mono_eNorm_ae hLHS_m.aestronglyMeasurable
            ((hK.enorm_iteratedKernel_le m hg).mono fun _ ht ↦ by
              simpa only [eNorm_eq_self] using ht)
      _ ≤ (C : ℝ≥0∞) * eLpNorm (fun τ ↦ ∫⁻ s, ‖iteratedKernel μ K m τ s‖ₑ * g s ∂μ) p μ :=
          hC _ hKm_m
      _ ≤ (C : ℝ≥0∞) * (((C ^ (m + 1) : ℝ≥0) : ℝ≥0∞) * eLpNorm g p μ) := by gcongr
      _ = ((C ^ (m + 2) : ℝ≥0) : ℝ≥0∞) * eLpNorm g p μ := by
          rw [← mul_assoc, ← ENNReal.coe_mul]; congr 2; ring

/-- Permanence under iteration: every `iteratedKernel μ K m` of a regular kernel is regular. -/
theorem IsRegularKernelLp.isRegularKernelLp_iteratedKernel (hK : IsRegularKernelLp μ p K)
    (m : ℕ) : IsRegularKernelLp μ p (iteratedKernel μ K m) := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  exact ⟨hK.aestronglyMeasurable_iteratedKernel m, C ^ (m + 1),
    fun _ hg ↦ hK.eLpNorm_lintegral_iteratedKernel_le hC m hg⟩

/-- Fiberwise integrability for iterated kernels of a regular kernel. -/
theorem IsRegularKernelLp.ae_integrable_iteratedKernel_mul (hK : IsRegularKernelLp μ p K)
    (hp : p ≠ 0) (m : ℕ) (u : Lp 𝕜 p μ) :
    ∀ᵐ t ∂μ, Integrable (fun s ↦ iteratedKernel μ K m t s * u s) μ :=
  (hK.isRegularKernelLp_iteratedKernel m).ae_integrable_mul hp u

/-- **Iterated-kernel Fubini power theorem**: if `K` is regular on `Lᵖ(μ)` (`1 ≤ p ≤ ∞`) and
`A : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ` is represented a.e. by `K`, then `A ^ (m + 1)` is represented a.e.
by `iteratedKernel μ K m`. -/
theorem IsRegularKernelLp.coeFn_pow_succ_ae_eq_iteratedKernel [Fact (1 ≤ p)]
    (hK : IsRegularKernelLp μ p K) (A : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ)
    (hA : ∀ u : Lp 𝕜 p μ, (A u : Ω → 𝕜) =ᵐ[μ] fun t ↦ ∫ s, K t s * u s ∂μ)
    (m : ℕ) (u : Lp 𝕜 p μ) :
    (((A ^ (m + 1)) u : Lp 𝕜 p μ) : Ω → 𝕜) =ᵐ[μ]
      fun t ↦ ∫ s, iteratedKernel μ K m t s * u s ∂μ := by
  induction m with
  | zero => simpa only [zero_add, pow_one, iteratedKernel_zero] using hA u
  | succ m ih =>
    obtain ⟨_, hC⟩ := hK.exists_bound
    have hKm := hK.aestronglyMeasurable_iteratedKernel m
    have hu_m := (Lp.memLp u).aestronglyMeasurable
    have hprod : AEMeasurable (uncurry fun τ s ↦ ‖iteratedKernel μ K m τ s‖ₑ * ‖u s‖ₑ)
        (μ.prod μ) := hKm.eNorm.mul hu_m.eNorm.comp_snd
    have h_inner : MemLp (fun τ ↦ ∫⁻ s, ‖iteratedKernel μ K m τ s‖ₑ * ‖u s‖ₑ ∂μ) p μ :=
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').mpr <|
        (hK.eLpNorm_lintegral_iteratedKernel_le hC m hu_m.eNorm).trans_lt <| by
          rw [eLpNorm_eNorm _ hu_m]
          exact ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp u).eLpNorm_lt_top
    have h_outer : MemLp
        (fun t ↦ ∫⁻ τ, ‖K t τ‖ₑ * ∫⁻ s, ‖iteratedKernel μ K m τ s‖ₑ * ‖u s‖ₑ ∂μ ∂μ) p μ :=
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').mpr <|
        (hC _ hprod.lintegral_prod_right').trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top h_inner.eLpNorm_lt_top)
    filter_upwards [hA ((A ^ (m + 1)) u), hK.aestronglyMeasurable.prodMk_left,
      h_outer.ae_enorm_lt_top (zero_lt_one.trans_le Fact.out).ne'] with t htA hkt hfin
    rw [show (A ^ (m + 2)) u = A ((A ^ (m + 1)) u) by rw [pow_succ']; rfl, htA,
      integral_congr_ae (ih.mono fun _ hτ ↦ by rw [hτ])]
    have hF_m : AEStronglyMeasurable
        (uncurry fun τ s ↦ K t τ * (iteratedKernel μ K m τ s * u s)) (μ.prod μ) :=
      hkt.comp_fst.mul (hKm.mul hu_m.comp_snd)
    have hF_int : Integrable (uncurry fun τ s ↦ K t τ * (iteratedKernel μ K m τ s * u s))
        (μ.prod μ) := by
      refine ⟨hF_m, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_m.eNorm]
      dsimp only [uncurry]
      rw [lintegral_congr_ae ((ae_aemeasurable_left hprod).mono fun _ hτ ↦ by
        simp_rw [eNorm_mul]; exact lintegral_const_mul'' _ hτ)]
      simpa only [eNorm_eq_self] using hfin
    calc ∫ τ, K t τ * (∫ s, iteratedKernel μ K m τ s * u s ∂μ) ∂μ
        = ∫ τ, ∫ s, K t τ * (iteratedKernel μ K m τ s * u s) ∂μ ∂μ := by
          simp_rw [integral_const_mul]
      _ = ∫ s, ∫ τ, K t τ * (iteratedKernel μ K m τ s * u s) ∂μ ∂μ :=
          integral_integral_swap hF_int
      _ = ∫ s, ∫ τ, (K t τ * iteratedKernel μ K m τ s) * u s ∂μ ∂μ := by simp_rw [mul_assoc]
      _ = ∫ s, (∫ τ, K t τ * iteratedKernel μ K m τ s ∂μ) * u s ∂μ := by
          simp_rw [integral_mul_const]
      _ = ∫ s, iteratedKernel μ K (m + 1) t s * u s ∂μ := rfl

end OperatorAndPowers
end RegularKernel

/-! ### Section 6: Nontrivial positive and negative witnesses -/

section Witnesses

private theorem enorm_ind_unitIcc_mul (t s : ℝ) :
    ‖(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
      (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s‖ₑ =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht, hs]

private theorem lintegral_ind_unitIcc :
    ∫⁻ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume = 1 := by
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    one_mul]

private theorem aestronglyMeasurable_ind_unitIcc_mul :
    AEStronglyMeasurable (uncurry fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
      (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s) ((volume : Measure ℝ).prod volume) :=
  let h1 : Measurable ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Icc
  ((h1.comp measurable_fst).mul (h1.comp measurable_snd)).aestronglyMeasurable

/-- Positive `[Nontrivial]` witness: `1_{[0, 1] × [0, 1]}` is regular on `Lᵖ(ℝ, volume)` for all
`1 ≤ p ≤ ∞`. -/
theorem isRegularKernelLp_indicator_unitIcc {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsRegularKernelLp (volume : Measure ℝ) p
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s) := by
  refine isRegularKernelLp_of_schur aestronglyMeasurable_ind_unitIcc_mul hp (A := 1) (B := 1)
    (.of_forall fun t ↦ ?_) (.of_forall fun s ↦ ?_)
  · simp_rw [enorm_ind_unitIcc_mul]
    rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc),
      lintegral_ind_unitIcc, mul_one]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
  · simp_rw [enorm_ind_unitIcc_mul]
    rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Icc),
      lintegral_ind_unitIcc, one_mul]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs]

/-- Positive `[Nontrivial]` witness: `1_{[0, 1] × [0, 1]}` is a Hille–Tamarkin kernel for
`p = q = 2` on `(ℝ, volume)`. -/
theorem isHilleTamarkinKernel_indicator_unitIcc :
    IsHilleTamarkinKernel (volume : Measure ℝ) (volume : Measure ℝ) 2 2
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s) := by
  refine ⟨Real.holderConjugate_iff.2 (by norm_num), aestronglyMeasurable_ind_unitIcc_mul, ?_⟩
  have hinner : ∀ x : ℝ, (∫⁻ y,
      ‖(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((2 : ℝ) / 2) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [show (fun y ↦ ‖(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x *
          (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ ^ (2 : ℝ)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) from
        funext fun y ↦ by by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hy],
        Set.indicator_of_mem hx, lintegral_ind_unitIcc]
    · simp [hx]
  simp_rw [hinner]; rw [lintegral_ind_unitIcc]; exact ENNReal.one_lt_top

/-- Negative `[Nontrivial]` witness: constant kernel `1` is not regular on `Lᵖ(ℝ, volume)` for
any `p ≠ 0` (in particular, for all `1 ≤ p ≤ ∞`). -/
theorem not_isRegularKernelLp_const_one {p : ℝ≥0∞} (hp : p ≠ 0) :
    ¬ IsRegularKernelLp (volume : Measure ℝ) p (fun _ _ ↦ (1 : ℝ)) := by
  rintro ⟨_, C, hC⟩
  have hvol_ne : (volume : Measure ℝ) ≠ 0 := NeZero.ne _
  rcases eq_or_ne p ∞ with rfl | hptop
  · have h := hC (fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const
    have hvol : ∫⁻ _y : ℝ, ‖(1 : ℝ)‖ₑ * (1 : ℝ≥0∞) ∂volume = ∞ := by simp
    simp_rw [hvol] at h
    rw [eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const ∞ hvol_ne,
      eLpNormEssSup_const 1 hvol_ne, eNorm_eq_self, eNorm_eq_self, mul_one] at h
    exact (not_le_of_gt (ENNReal.coe_lt_top (r := C))) h
  · let g : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    have hg : Measurable g := measurable_const.indicator measurableSet_Icc
    have h := hC g hg.aemeasurable
    have hrow : ∫⁻ s, ‖(1 : ℝ)‖ₑ * g s ∂volume = 1 := by
      simp [g, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    change eLpNorm (fun _ : ℝ ↦ ∫⁻ s, ‖(1 : ℝ)‖ₑ * g s ∂volume) p volume ≤ _ at h
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp hptop
    rw [hrow, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop aestronglyMeasurable_const,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hg.aestronglyMeasurable,
      show (fun s ↦ ‖g s‖ₑ ^ p.toReal) = g from
        funext fun s ↦ by by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hs, hr],
      lintegral_ind_unitIcc, ENNReal.one_rpow, mul_one] at h
    rw [show (∫⁻ _ : ℝ, ‖(1 : ℝ≥0∞)‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) = ∞ by simp [hr]] at h
    exact (not_le_of_gt (ENNReal.coe_lt_top (r := C))) h

/-- Negative `[Nontrivial]` witness: constant kernel `1` is not Hille–Tamarkin for `p = q = 2`. -/
theorem not_isHilleTamarkinKernel_const_one :
    ¬ IsHilleTamarkinKernel (volume : Measure ℝ) (volume : Measure ℝ) 2 2
      (fun _ _ ↦ (1 : ℝ)) := by
  rintro ⟨_, _, hlt⟩
  have hrow : (∫⁻ _y : ℝ, ‖(1 : ℝ)‖ₑ ^ (2 : ℝ) ∂volume) ^ ((2 : ℝ) / 2) = ∞ := by
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]; simp
  change ∫⁻ _x : ℝ, (∫⁻ _y : ℝ, ‖(1 : ℝ)‖ₑ ^ (2 : ℝ) ∂volume) ^ ((2 : ℝ) / 2) ∂volume < ∞ at hlt
  rw [hrow, lintegral_const, Real.volume_univ, ENNReal.top_mul_top] at hlt
  exact lt_irrefl ∞ hlt

end Witnesses

end MeasureTheory
