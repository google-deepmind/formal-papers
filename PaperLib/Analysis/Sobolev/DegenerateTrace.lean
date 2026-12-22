module

public import PaperLib.Analysis.Sobolev.DegenerateInterval
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Derivative Traces, Representatives, and Endpoint Vanishing for $H^2_\sigma(0, 1)$

This module develops the first-derivative trace and representative theory for the weighted
degenerate second-order Hilbert Sobolev space $H^2_\sigma(0, 1)$ (`MeasureTheory.DegenerateH2`)
associated with a degenerate diffusion weight $\sigma \colon \mathbb{R} \to \mathbb{R}$ on $(0, 1)$,
proved under standard Lean axioms (F. Alabau-Boussouira, P. Cannarsa, and G. Fragnelli,
*J. Evol. Equ.* 6 (2006), 161--204; P. Cannarsa, P. Martinez, and J. Vancostenoble,
*Mem. Amer. Math. Soc.* 239 (2016), no. 1133; F. Alabau-Boussouira, P. Cannarsa, and G. Leugering,
*SIAM J. Control Optim.* 55 (2017), 2052--2087):

1. **Right-endpoint derivative trace and locally absolutely continuous representative**:
   because $\sigma > 0$ is bounded away from zero on $[1/2, 1]$, restricting $u'$ to $(1/2, 1)$
   yields a bounded linear lift into $H^1(1/2, 1)$, inducing the continuous right-endpoint trace
   $u \mapsto u'(1)$ (`MeasureTheory.DegenerateH2.derivOneL`) and the canonical backward integral
   representative `MeasureTheory.DegenerateH2.derivRep` of $u'$ on $(0, 1]$, which is locally
   absolutely continuous on $(0, 1]$, agrees with `derivL u` almost everywhere on $(0, 1)$,
   integrates to `repL u` on $[0, 1]$, and has classical derivative
   $\xi(x) / \sqrt{\sigma(x)}$ almost everywhere on $(0, 1)$.
2. **Global regularity and left-endpoint Neumann trace under weak degeneracy**:
   when $\sigma$ is weakly degenerate ($0 < K_\sigma < 1$), $\sigma^{-1} \in L^1(0, 1)$ implies
   $\xi / \sqrt{\sigma} \in L^1(0, 1)$, upgrading `derivRep u` to global absolute continuity and
   continuity on $[0, 1]$ and yielding the continuous linear left-endpoint derivative trace
   $u \mapsto u'(0)$ (`MeasureTheory.DegenerateH2.derivZeroWL`).
3. **Quantitative endpoint trace inequalities and singular boundary vanishing**:
   Tonelli's theorem and the Hardy-type integral bound on $x / \sigma(x)$ yield the explicit right
   trace estimate $(u'(1))^2 \le 2 (\|u'\|_{L^2}^2 + \|\sqrt{\sigma} u''\|_{L^2}^2 /
   (\sigma(1)(2 - K_\sigma)))$ across both weak and strong degeneracy, while sublinear decay of
   $x \int_x^1 \sigma(t)^{-1}\,dt \to 0$ as $x \to 0^+$ yields $\lim_{x \to 0^+} x (u'(x))^2 = 0$
   and $\lim_{x \to 0^+} \sqrt{x}\, u'(x) = 0$ without boundary conditions at $x = 0$.

## Main declarations

* `MeasureTheory.IsDegenerateWeight.tendsto_mul_setIntegral_inv_Ioo_zero`
* `MeasureTheory.DegenerateH2.derivOneL`, `MeasureTheory.DegenerateH2.derivRep`,
  `MeasureTheory.DegenerateH2.derivRep_def`, `MeasureTheory.DegenerateH2.derivRep_apply`,
  `MeasureTheory.DegenerateH2.derivRep_one`
* `MeasureTheory.DegenerateH2.absolutelyContinuousOnInterval_derivRep`,
  `MeasureTheory.DegenerateH2.continuousOn_derivRep_Ioc`,
  `MeasureTheory.DegenerateH2.sub_derivRep_eq_integral`,
  `MeasureTheory.DegenerateH2.derivL_ae_eq_derivRep`,
  `MeasureTheory.DegenerateH2.integrableOn_derivRep`,
  `MeasureTheory.DegenerateH2.integral_derivRep_eq_repL_sub`,
  `MeasureTheory.DegenerateH2.ae_hasDerivAt_derivRep`
* `MeasureTheory.DegenerateH2.integrableOn_weightedSecondDeriv_div_sqrt_of_isWeaklyDegenerate`,
  `MeasureTheory.DegenerateH2.absolutelyContinuousOnInterval_derivRep_of_isWeaklyDegenerate`,
  `MeasureTheory.DegenerateH2.continuousOn_derivRep_Icc_of_isWeaklyDegenerate`,
  `MeasureTheory.DegenerateH2.derivZeroWL`, `MeasureTheory.DegenerateH2.derivZeroWL_apply`,
  `MeasureTheory.DegenerateH2.derivZeroWL_sq_le`
* `MeasureTheory.DegenerateH2.derivOneL_sq_le`,
  `MeasureTheory.DegenerateH2.tendsto_mul_derivRep_sq_zero`,
  `MeasureTheory.DegenerateH2.tendsto_sqrt_mul_derivRep_zero`

## References

* Ben Bakary Junior Siriki, Adama Coulibaly, *Boundary Stabilization of a Degenerate
  Euler-Bernoulli Beam under Axial Force and Time Delay*, arXiv:2512.18179 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace MeasureTheory

/-- For every degenerate weight `σ`, `x * ∫ t in (x, 1), (σ t)⁻¹` tends to `0` as `x → 0⁺`. -/
theorem IsDegenerateWeight.tendsto_mul_setIntegral_inv_Ioo_zero {σ : ℝ → ℝ}
    (hσ : IsDegenerateWeight σ) :
    Tendsto (fun x ↦ x * ∫ t in Set.Ioo x 1, (σ t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, β, _, hβ, hbound⟩ := hσ.exists_mul_setIntegral_inv_Ioo_le
  have hupper : Tendsto (fun x : ℝ ↦ C * x ^ β) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ C * x ^ β) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le))
    simpa [Real.zero_rpow hβ.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact mul_nonneg hx.1.le (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      inv_nonneg.mpr (hσ.pos_of_mem_Ioc ⟨hx.1.trans ht.1, ht.2.le⟩).le)
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact hbound x hx

namespace DegenerateH2

local instance instFactOneLeTwoDegTrace : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01DegTrace :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureIooHalf1DegTrace :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (1 / 2 : ℝ) 1)) := ⟨by simp⟩

section DerivativeRepresentative

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

private lemma memLp_div_sqrt_half (hσ : IsDegenerateWeight σ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp (fun x ↦ f x / Real.sqrt (σ x)) 2
      (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) := by
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo (by norm_num) le_rfl
  have hf_half : MemLp f 2 (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hlow_half : 0 < σ 1 * (1 / 2 : ℝ) ^ degeneracyConst σ :=
    mul_pos hσ.apply_one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  let C : ℝ := (Real.sqrt (σ 1 * (1 / 2 : ℝ) ^ degeneracyConst σ))⁻¹
  have hcont_inv : ContinuousOn (fun x ↦ (Real.sqrt (σ x))⁻¹) (Set.Ioo (1 / 2 : ℝ) 1) :=
    (Real.continuous_sqrt.comp_continuousOn
      (hσ.continuousOn_Icc.mono (hsub.trans Ioo_subset_Icc_self))).inv₀ fun x hx ↦
        (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self (hsub hx)))).ne'
  have hmeas : AEStronglyMeasurable (fun x ↦ f x / Real.sqrt (σ x))
      (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) := by
    have hmul := hf_half.aestronglyMeasurable.mul
      (hcont_inv.aestronglyMeasurable measurableSet_Ioo)
    exact hmul.congr (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  refine hf_half.of_le_mul (c := C) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
  have hrpow : (1 / 2 : ℝ) ^ degeneracyConst σ ≤ x ^ degeneracyConst σ :=
    Real.rpow_le_rpow (by norm_num) hx.1.le hσ.degeneracyConst_pos.le
  have hσx : σ 1 * (1 / 2 : ℝ) ^ degeneracyConst σ ≤ σ x :=
    (mul_le_mul_of_nonneg_left hrpow hσ.apply_one_pos.le).trans (hσ.mul_rpow_le hxIcc)
  rw [div_eq_mul_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hlow_half) (Real.sqrt_le_sqrt hσx)) (abs_nonneg _)

private def divSqrtHalfLpL (hσ : IsDegenerateWeight σ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) :=
  let C : ℝ := (Real.sqrt (σ 1 * (1 / 2 : ℝ) ^ degeneracyConst σ))⁻¹
  have hlow_half : 0 < σ 1 * (1 / 2 : ℝ) ^ degeneracyConst σ :=
    mul_pos hσ.apply_one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  LinearMap.mkContinuous
    { toFun f := (memLp_div_sqrt_half hσ f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) (Lp.coeFn_add f g)] with x hx
        simp only [hx, Pi.add_apply, add_div]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) (Lp.coeFn_smul c f)] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, mul_div_assoc] }
    C fun f ↦ by
      have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
        Ioo_subset_Ioo (by norm_num) le_rfl
      have hf_half : MemLp f 2 (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) :=
        (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)
      have hle1 : ‖(memLp_div_sqrt_half hσ f).toLp _‖ ≤ C * ‖hf_half.toLp f‖ :=
        Lp.norm_le_mul_norm_of_ae_le_mul <| by
          filter_upwards [(memLp_div_sqrt_half hσ f).coeFn_toLp, hf_half.coeFn_toLp,
            ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
          have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hxIoo.1], hxIoo.2.le⟩
          have hrpow : (1 / 2 : ℝ) ^ degeneracyConst σ ≤ x ^ degeneracyConst σ :=
            Real.rpow_le_rpow (by norm_num) hxIoo.1.le hσ.degeneracyConst_pos.le
          have hσx : σ 1 * (1 / 2 : ℝ) ^ degeneracyConst σ ≤ σ x :=
            (mul_le_mul_of_nonneg_left hrpow hσ.apply_one_pos.le).trans (hσ.mul_rpow_le hxIcc)
          rw [hx1, hx2, div_eq_mul_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (Real.sqrt_pos.mpr hlow_half) (Real.sqrt_le_sqrt hσx)) (abs_nonneg _)
      have hle2 : ‖hf_half.toLp f‖ ≤ ‖f‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
          (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl))
      have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
      exact hle1.trans (mul_le_mul_of_nonneg_left hle2 hC)

private def restrictHalfLpL :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun f := ((Lp.memLp f).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl)
          le_rfl)).toLp f
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        exact ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) (Lp.coeFn_add f g)
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        exact ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) (Lp.coeFn_smul c f) }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure f (Measure.restrict_mono
          (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) le_rfl))

private lemma hasWeakFDerivOn_derivHalf (u : DegenerateH2 hσ) :
    TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (1 / 2 : ℝ) 1, isOpen_Ioo⟩
      (restrictHalfLpL (derivL u))
      (fun x ↦ innerSL ℝ (divSqrtHalfLpL hσ (weightedSecondDerivL u) x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hw := (hasWeakLineDerivOn_derivL u).mono
    (Ω' := ⟨Set.Ioo (1 / 2 : ℝ) 1, isOpen_Ioo⟩)
    (Ioo_subset_Ioo (by norm_num) le_rfl)
  have hw_smul : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (1 / 2 : ℝ) 1, isOpen_Ioo⟩
      (derivL u)
      (fun x ↦ innerSL ℝ (weightedSecondDerivL u x / Real.sqrt (σ x)) v) v := by
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hw.smul_direction v
  have hae1 : (derivL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)]
      restrictHalfLpL (derivL u) :=
    ((Lp.memLp (derivL u)).mono_measure (Measure.restrict_mono
      (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) le_rfl)).coeFn_toLp.symm
  have hae2 : (fun x ↦ innerSL ℝ (weightedSecondDerivL u x / Real.sqrt (σ x)) v)
      =ᵐ[volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)]
      fun x ↦ innerSL ℝ (divSqrtHalfLpL hσ (weightedSecondDerivL u) x) v := by
    filter_upwards [(memLp_div_sqrt_half hσ (weightedSecondDerivL u)).coeFn_toLp] with x hx
    rw [show divSqrtHalfLpL hσ (weightedSecondDerivL u) x =
      (memLp_div_sqrt_half hσ (weightedSecondDerivL u)).toLp _ x from rfl, hx]
  exact (hw_smul.congr_ae hae1).congr_ae_deriv hae2

private def derivHalfW1pAux (u : DegenerateH2 hσ) :
    TauCeti.W1p volume ⟨Set.Ioo (1 / 2 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  TauCeti.W1p.mk (restrictHalfLpL (derivL u))
    (divSqrtHalfLpL hσ (weightedSecondDerivL u)) (hasWeakFDerivOn_derivHalf u)

private def derivHalfW1pL (hσ : IsDegenerateWeight σ) :
    DegenerateH2 hσ →L[ℝ] TauCeti.W1p volume ⟨Set.Ioo (1 / 2 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  LinearMap.mkContinuous
    { toFun := derivHalfW1pAux (hσ := hσ)
      map_add' u v := by
        apply TauCeti.W1p.ext_value
        simp only [map_add, derivHalfW1pAux, TauCeti.W1p.value_mk]
      map_smul' c u := by
        apply TauCeti.W1p.ext_value
        simp only [RingHom.id_apply, map_smul, derivHalfW1pAux, TauCeti.W1p.value_mk] }
    (‖restrictHalfLpL‖ + ‖divSqrtHalfLpL hσ‖) fun u ↦ by
      have hsq : ‖derivHalfW1pAux u‖ ^ 2 ≤
          ((‖restrictHalfLpL‖ + ‖divSqrtHalfLpL hσ‖) * ‖u‖) ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, derivHalfW1pAux,
          TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
        have h1 : ‖restrictHalfLpL (derivL u)‖ ≤ ‖restrictHalfLpL‖ * ‖u‖ :=
          (restrictHalfLpL.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_derivL_le u) (norm_nonneg _))
        have h2 : ‖divSqrtHalfLpL hσ (weightedSecondDerivL u)‖ ≤
            ‖divSqrtHalfLpL hσ‖ * ‖u‖ :=
          ((divSqrtHalfLpL hσ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_weightedSecondDerivL_le u) (norm_nonneg _))
        have hsq1 : ‖restrictHalfLpL (derivL u)‖ ^ 2 ≤ (‖restrictHalfLpL‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hsq2 : ‖divSqrtHalfLpL hσ (weightedSecondDerivL u)‖ ^ 2 ≤
            (‖divSqrtHalfLpL hσ‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        have hcross : 0 ≤ 2 * (‖restrictHalfLpL‖ * ‖divSqrtHalfLpL hσ‖ * ‖u‖ ^ 2) := by
          positivity
        calc
          ‖restrictHalfLpL (derivL u)‖ ^ 2 +
              ‖divSqrtHalfLpL hσ (weightedSecondDerivL u)‖ ^ 2 ≤
              (‖restrictHalfLpL‖ * ‖u‖) ^ 2 + (‖divSqrtHalfLpL hσ‖ * ‖u‖) ^ 2 :=
            add_le_add hsq1 hsq2
          _ ≤ ((‖restrictHalfLpL‖ + ‖divSqrtHalfLpL hσ‖) * ‖u‖) ^ 2 := by
            nlinarith [hcross]
      exact le_of_sq_le_sq hsq (by positivity)

/-- Continuous right-endpoint derivative trace `u ↦ u'(1)` on `DegenerateH2 hσ`. -/
def derivOneL : DegenerateH2 hσ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ
    (⟨1, right_mem_Icc.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩ : Set.Icc (1 / 2 : ℝ) 1)).comp
    ((TauCeti.W1p.intervalRepresentativeL (p := 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (derivHalfW1pL hσ))

/-- Canonical locally absolutely continuous representative of the first derivative on `(0, 1]`,
reconstructed backward from the right-endpoint trace `derivOneL u`. -/
def derivRep (u : DegenerateH2 hσ) (x : ℝ) : ℝ :=
  derivOneL u - ∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t)

/-- Unapplied definitional equation for `derivRep`. -/
theorem derivRep_def (u : DegenerateH2 hσ) :
    derivRep u = fun x ↦ derivOneL u - ∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t) :=
  (rfl)

/-- Pointwise integral formula for `derivRep u x`. -/
theorem derivRep_apply (u : DegenerateH2 hσ) (x : ℝ) :
    derivRep u x = derivOneL u - ∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t) :=
  (rfl)

/-- At `x = 1`, `derivRep u 1` equals the right-endpoint trace `derivOneL u`. -/
@[simp, grind =]
theorem derivRep_one (u : DegenerateH2 hσ) : derivRep u 1 = derivOneL u := by
  simp [derivRep]

private lemma integrableOn_weightedSecondDeriv_div_sqrt_Ioo (u : DegenerateH2 hσ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun x ↦ weightedSecondDerivL u x / Real.sqrt (σ x)) (Set.Ioo ε 1) volume := by
  rcases eq_or_lt_of_le hε1 with rfl | hlt
  · simp
  have hsub : Set.Ioo ε 1 ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hε0.le le_rfl
  have hxi_Ioo : IntegrableOn (weightedSecondDerivL u : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (weightedSecondDerivL u)).integrable (by norm_num)
  have hxi : IntegrableOn (weightedSecondDerivL u : ℝ → ℝ) (Set.Ioo ε 1) volume :=
    hxi_Ioo.mono_set hsub
  have hlow : 0 < σ 1 * ε ^ degeneracyConst σ :=
    mul_pos hσ.apply_one_pos (Real.rpow_pos_of_pos hε0 _)
  have hcont_inv : ContinuousOn (fun x ↦ (Real.sqrt (σ x))⁻¹) (Set.Ioo ε 1) :=
    (Real.continuous_sqrt.comp_continuousOn
      (hσ.continuousOn_Icc.mono (hsub.trans Ioo_subset_Icc_self))).inv₀ fun x hx ↦
        (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self (hsub hx)))).ne'
  have hmeas : AEStronglyMeasurable (fun x ↦ weightedSecondDerivL u x / Real.sqrt (σ x))
      (volume.restrict (Set.Ioo ε 1)) :=
    (hxi.aestronglyMeasurable.mul (hcont_inv.aestronglyMeasurable measurableSet_Ioo)).congr
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  refine (hxi.norm.const_mul (Real.sqrt (σ 1 * ε ^ degeneracyConst σ))⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hrpow : ε ^ degeneracyConst σ ≤ x ^ degeneracyConst σ :=
    Real.rpow_le_rpow hε0.le hx.1.le hσ.degeneracyConst_pos.le
  have hσx : σ 1 * ε ^ degeneracyConst σ ≤ σ x :=
    (mul_le_mul_of_nonneg_left hrpow hσ.apply_one_pos.le).trans
      (hσ.mul_rpow_le ⟨(hε0.trans hx.1).le, hx.2.le⟩)
  rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hlow) (Real.sqrt_le_sqrt hσx)) (abs_nonneg _)

/-- For every `ε ∈ (0, 1]`, `derivRep u` is absolutely continuous on `[ε, 1]`. -/
theorem absolutelyContinuousOnInterval_derivRep (u : DegenerateH2 hσ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    AbsolutelyContinuousOnInterval (derivRep u) ε 1 := by
  have hint : IntervalIntegrable (fun t ↦ weightedSecondDerivL u t / Real.sqrt (σ t))
      volume ε 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hε1).mpr
      (integrableOn_weightedSecondDeriv_div_sqrt_Ioo u hε0 hε1)
  have hac_int : AbsolutelyContinuousOnInterval
      (fun x ↦ ∫ t in (1 : ℝ)..x, weightedSecondDerivL u t / Real.sqrt (σ t)) ε 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le hε1]; exact ⟨hε1, le_rfl⟩)
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ derivOneL u) ε 1 :=
    (LipschitzWith.const (derivOneL u)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (hac_const.add hac_int).congr fun x _ ↦ ?_
  simp only [Pi.add_apply, derivRep, integral_symm x 1]
  ring

/-- Continuity of `derivRep u` on `(0, 1]`. -/
theorem continuousOn_derivRep_Ioc (u : DegenerateH2 hσ) :
    ContinuousOn (derivRep u) (Set.Ioc 0 1) := by
  intro x hx
  have hε : 0 < x / 2 := half_pos hx.1
  have hle : x / 2 ≤ 1 := by linarith [hx.2]
  have hac := absolutelyContinuousOnInterval_derivRep u hε hle
  have hcont : ContinuousOn (derivRep u) (Set.Icc (x / 2) 1) := by
    simpa [uIcc_of_le hle] using hac.continuousOn
  have hmem : Set.Icc (x / 2) 1 ∈ 𝓝[Set.Ioc 0 1] x := by
    filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds (by linarith [hx.1] : x / 2 < x)),
      self_mem_nhdsWithin] with y hy1 hy2
    exact ⟨hy1, hy2.2⟩
  exact (hcont x ⟨by linarith [hx.1], hx.2⟩).mono_of_mem_nhdsWithin hmem

/-- Fundamental theorem of calculus increment identity for `derivRep u` on `(0, 1]`. -/
theorem sub_derivRep_eq_integral (u : DegenerateH2 hσ) {x y : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    derivRep u y - derivRep u x =
      ∫ t in x..y, weightedSecondDerivL u t / Real.sqrt (σ t) := by
  have hint_x : IntervalIntegrable (fun t ↦ weightedSecondDerivL u t / Real.sqrt (σ t))
      volume x 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2).mpr
      (integrableOn_weightedSecondDeriv_div_sqrt_Ioo u hx.1 hx.2)
  have hint_y : IntervalIntegrable (fun t ↦ weightedSecondDerivL u t / Real.sqrt (σ t))
      volume y 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.2).mpr
      (integrableOn_weightedSecondDeriv_div_sqrt_Ioo u hy.1 hy.2)
  have hint_xy : IntervalIntegrable (fun t ↦ weightedSecondDerivL u t / Real.sqrt (σ t))
      volume x y := by
    rcases le_total x y with hxy | hxy
    · exact hint_x.mono_set
        (by rw [uIcc_of_le hxy, uIcc_of_le hx.2]; exact Icc_subset_Icc le_rfl hy.2)
    · exact hint_y.symm.mono_set
        (by rw [uIcc_of_ge hxy, uIcc_of_ge hy.2]; exact Icc_subset_Icc le_rfl hx.2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_xy hint_y
  dsimp only [derivRep]
  linarith

/-- Almost everywhere on `(0, 1)`, `derivL u` agrees with `derivRep u`. -/
theorem derivL_ae_eq_derivRep (u : DegenerateH2 hσ) :
    (derivL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] derivRep u := by
  let wHalf := derivHalfW1pL hσ u
  let repHalf :=
    TauCeti.W1p.intervalRepresentativeL (p := 2) (by norm_num : (1 / 2 : ℝ) < 1) wHalf
  have hae_half1 : (derivL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)]
      fun x ↦ repHalf (projIcc (1 / 2 : ℝ) 1 (by norm_num) x) := by
    have hval : TauCeti.W1p.value wHalf = restrictHalfLpL (derivL u) :=
      TauCeti.W1p.value_mk _ _ _
    have h1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL
      (by norm_num : (1 / 2 : ℝ) < 1) wHalf
    rw [hval] at h1
    exact ((Lp.memLp (derivL u)).mono_measure (Measure.restrict_mono
      (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) le_rfl)).coeFn_toLp.symm.trans h1
  have hrep_eq_derivRep : ∀ (x : ℝ) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1),
      repHalf ⟨x, hx⟩ = derivRep u x := by
    intro x hx
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
      (by norm_num : (1 / 2 : ℝ) < 1) wHalf ⟨x, hx⟩ ⟨1, right_mem_Icc.2 (by norm_num)⟩
    have hgrad : TauCeti.W1p.gradient wHalf = divSqrtHalfLpL hσ (weightedSecondDerivL u) :=
      TauCeti.W1p.gradient_mk _ _ _
    have hint_eq : ∫ r in x..1, TauCeti.W1p.gradient wHalf r =
        ∫ r in x..1, weightedSecondDerivL u r / Real.sqrt (σ r) := by
      rw [hgrad, intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hx.1 le_rfl)
        (memLp_div_sqrt_half hσ (weightedSecondDerivL u)).coeFn_toLp
    have hone : repHalf ⟨1, right_mem_Icc.2 (by norm_num)⟩ = derivOneL u := rfl
    rw [hint_eq, hone] at hftc
    linarith [hftc, derivRep_apply u x]
  have hae_half : (derivL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)] derivRep u := by
    filter_upwards [hae_half1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hxIcc : x ∈ Set.Icc (1 / 2 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
    rw [hx, projIcc_of_mem (by norm_num) hxIcc, hrep_eq_derivRep x hxIcc]
  obtain ⟨c, hc⟩ := (hasWeakLineDerivOn_derivL u).exists_ae_eq_add_intervalIntegral
    (t₀ := (3 / 4 : ℝ)) (by norm_num)
  have hc_half : (fun x ↦ c + ∫ s in (3 / 4 : ℝ)..x,
      weightedSecondDerivL u s / Real.sqrt (σ s))
      =ᵐ[volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)] derivRep u :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl) hc.symm)
      hae_half
  have hcont_lhs : ContinuousOn (fun x ↦ c + ∫ s in (3 / 4 : ℝ)..x,
      weightedSecondDerivL u s / Real.sqrt (σ s)) (Set.Ioo (1 / 2 : ℝ) 1) := by
    have hint : IntervalIntegrable (fun t ↦ weightedSecondDerivL u t / Real.sqrt (σ t))
        volume (1 / 2 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
        (integrableOn_weightedSecondDeriv_div_sqrt_Ioo u (by norm_num) (by norm_num))
    have hac := hint.absolutelyContinuousOnInterval_intervalIntegral'
      (c := (3 / 4 : ℝ)) (by rw [uIcc_of_le (by norm_num)]; norm_num)
    exact continuousOn_const.add
      ((uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ hac.continuousOn).mono Ioo_subset_Icc_self)
  have heq_34 := Measure.eqOn_open_of_ae_eq hc_half isOpen_Ioo hcont_lhs
    ((continuousOn_derivRep_Ioc u).mono (Ioo_subset_Ioo (by norm_num) le_rfl |>.trans
      Ioo_subset_Ioc_self)) (x := (3 / 4 : ℝ)) (by norm_num)
  simp only [integral_same, add_zero] at heq_34
  filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [hx, heq_34]
  have hsub := sub_derivRep_eq_integral u (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Set.Ioc 0 1)
    (Ioo_subset_Ioc_self hxIoo)
  linarith

/-- For every `u : DegenerateH2 hσ`, `derivRep u` is integrable on `(0, 1)`. -/
theorem integrableOn_derivRep (u : DegenerateH2 hσ) :
    IntegrableOn (derivRep u) (Set.Ioo (0 : ℝ) 1) volume :=
  ((Lp.memLp (derivL u)).integrable (by norm_num)).congr (derivL_ae_eq_derivRep u)

/-- For all `x, y ∈ [0, 1]`, the interval integral of `derivRep u` over `x..y` equals
`repL u y - repL u x`. -/
theorem integral_derivRep_eq_repL_sub (u : DegenerateH2 hσ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in x..y, derivRep u t = repL u ⟨y, hy⟩ - repL u ⟨x, hx⟩ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
    (zero_lt_one : (0 : ℝ) < 1) (toW1pL u) ⟨x, hx⟩ ⟨y, hy⟩
  rw [← derivL_apply_eq_w1p_gradient, ← repL_def] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → derivRep u t = derivL u t :=
    (ae_restrict_iff' measurableSet_Ioo).mp (derivL_ae_eq_derivRep u).symm
  rcases le_total x y with hxy | hxy
  · rw [uIoc_of_le hxy]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have h_not_y : ∀ᵐ t ∂volume, t ≠ y := by simp [ae_iff]
      filter_upwards [hae, h_not_y] with t ht hne htIoc
      exact ht ⟨hx.1.trans_lt htIoc.1, lt_of_le_of_ne htIoc.2 hne |>.trans_le hy.2⟩
  · rw [uIoc_of_ge hxy]
    rcases eq_or_lt_of_le hxy with hge | hlt
    · simp [hge]
    · have h_not_x : ∀ᵐ t ∂volume, t ≠ x := by simp [ae_iff]
      filter_upwards [hae, h_not_x] with t ht hne htIoc
      exact ht ⟨hy.1.trans_lt htIoc.1, lt_of_le_of_ne htIoc.2 hne |>.trans_le hx.2⟩

/-- Almost everywhere on `(0, 1)`, `derivRep u` has classical derivative
`weightedSecondDerivL u x / √(σ x)`. -/
theorem ae_hasDerivAt_derivRep (u : DegenerateH2 hσ) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (derivRep u) (weightedSecondDerivL u x / Real.sqrt (σ x)) x := by
  have hae := (hasWeakLineDerivOn_derivL u).ae_hasDerivAt
    ((continuousOn_derivRep_Ioc u).mono Ioo_subset_Ioc_self)
    (derivL_ae_eq_derivRep u) zero_le_one
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with x hx hxIoo
  exact hx (by rw [uIoc_of_le zero_le_one]; exact Ioo_subset_Ioc_self hxIoo)

private lemma memLp_inv_sqrt_of_isWeaklyDegenerate (hwd : IsWeaklyDegenerate σ) :
    MemLp (fun x ↦ (Real.sqrt (σ x))⁻¹) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun x ↦ (Real.sqrt (σ x))⁻¹) (Set.Ioo (0 : ℝ) 1) :=
    (Real.continuous_sqrt.comp_continuousOn
      (hwd.isDegenerateWeight.continuousOn_Icc.mono Ioo_subset_Icc_self)).inv₀ fun x hx ↦
        (Real.sqrt_pos.mpr (hwd.isDegenerateWeight.pos_of_mem_Ioc
          (Ioo_subset_Ioc_self hx))).ne'
  rw [memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable measurableSet_Ioo)]
  refine hwd.integrableOn_inv.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (hwd.isDegenerateWeight.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).le]

/-- When `σ` is weakly degenerate, `x ↦ weightedSecondDerivL u x / √(σ x)` is integrable on
the entire interval `(0, 1)`. -/
theorem integrableOn_weightedSecondDeriv_div_sqrt_of_isWeaklyDegenerate
    (hwd : IsWeaklyDegenerate σ) (u : DegenerateH2 hwd.isDegenerateWeight) :
    IntegrableOn (fun x ↦ weightedSecondDerivL u x / Real.sqrt (σ x))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hmul := (Lp.memLp (weightedSecondDerivL u)).integrable_mul
    (memLp_inv_sqrt_of_isWeaklyDegenerate hwd)
  exact hmul.congr (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)

/-- When `σ` is weakly degenerate, `derivRep u` is globally absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_derivRep_of_isWeaklyDegenerate
    (hwd : IsWeaklyDegenerate σ) (u : DegenerateH2 hwd.isDegenerateWeight) :
    AbsolutelyContinuousOnInterval (derivRep u) 0 1 := by
  have hint : IntervalIntegrable (fun t ↦ weightedSecondDerivL u t / Real.sqrt (σ t))
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_weightedSecondDeriv_div_sqrt_of_isWeaklyDegenerate hwd u)
  have hac_int : AbsolutelyContinuousOnInterval
      (fun x ↦ ∫ t in (1 : ℝ)..x, weightedSecondDerivL u t / Real.sqrt (σ t)) 0 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ derivOneL u) 0 1 :=
    (LipschitzWith.const (derivOneL u)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (hac_const.add hac_int).congr fun x _ ↦ ?_
  simp only [Pi.add_apply, derivRep, integral_symm x 1]
  ring

/-- When `σ` is weakly degenerate, `derivRep u` is continuous on `[0, 1]`. -/
theorem continuousOn_derivRep_Icc_of_isWeaklyDegenerate
    (hwd : IsWeaklyDegenerate σ) (u : DegenerateH2 hwd.isDegenerateWeight) :
    ContinuousOn (derivRep u) (Set.Icc 0 1) := by
  simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
    (absolutelyContinuousOnInterval_derivRep_of_isWeaklyDegenerate hwd u).continuousOn

/-- Continuous left-endpoint derivative trace `u ↦ u'(0)` on `DegenerateH2 hwd.isDegenerateWeight`
for a weakly degenerate weight `σ`. -/
def derivZeroWL (hwd : IsWeaklyDegenerate σ) : DegenerateH2 hwd.isDegenerateWeight →L[ℝ] ℝ :=
  derivOneL -
    (innerSL ℝ ((memLp_inv_sqrt_of_isWeaklyDegenerate hwd).toLp _)).comp weightedSecondDerivL

/-- Evaluation of `derivZeroWL hwd` at `u` agrees with `derivRep u 0`. -/
@[simp, grind =]
theorem derivZeroWL_apply (hwd : IsWeaklyDegenerate σ) (u : DegenerateH2 hwd.isDegenerateWeight) :
    derivZeroWL hwd u = derivRep u 0 := by
  simp only [derivZeroWL, sub_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def, derivRep_apply]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_inv_sqrt_of_isWeaklyDegenerate hwd).coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, div_eq_mul_inv]

private lemma abs_integral_weightedSecondDeriv_div_sqrt_le (u : DegenerateH2 hσ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t)| ≤
      ‖weightedSecondDerivL u‖ * Real.sqrt (∫ t in Set.Ioo x 1, (σ t)⁻¹) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp
  have hsub : Set.Ioo x 1 ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hx0.le le_rfl
  have hint_inv : IntegrableOn (fun t ↦ (σ t)⁻¹) (Set.Ioo x 1) volume := by
    have hcont : ContinuousOn (fun t ↦ (σ t)⁻¹) (Set.Icc x 1) :=
      (hσ.continuousOn_Icc.mono (Icc_subset_Icc hx0.le le_rfl)).inv₀ fun t ht ↦
        (hσ.pos_of_mem_Ioc ⟨hx0.trans_le ht.1, ht.2⟩).ne'
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmem_inv : MemLp (fun t ↦ (Real.sqrt (σ t))⁻¹) 2 (volume.restrict (Set.Ioo x 1)) := by
    have hcont : ContinuousOn (fun t ↦ (Real.sqrt (σ t))⁻¹) (Set.Ioo x 1) :=
      (Real.continuous_sqrt.comp_continuousOn
        (hσ.continuousOn_Icc.mono (hsub.trans Ioo_subset_Icc_self))).inv₀ fun t ht ↦
          (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc ⟨hx0.trans ht.1, ht.2.le⟩)).ne'
    rw [memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable measurableSet_Ioo)]
    refine hint_inv.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (hσ.pos_of_mem_Ioc ⟨hx0.trans ht.1, ht.2.le⟩).le]
  let fLp := ((Lp.memLp (weightedSecondDerivL u)).mono_measure
    (Measure.restrict_mono hsub le_rfl)).toLp (weightedSecondDerivL u)
  let gLp := hmem_inv.toLp (fun t ↦ (Real.sqrt (σ t))⁻¹)
  have hinner_eq : ⟪fLp, gLp⟫_ℝ = ∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [((Lp.memLp (weightedSecondDerivL u)).mono_measure
      (Measure.restrict_mono hsub le_rfl)).coeFn_toLp, hmem_inv.coeFn_toLp] with t ht1 ht2
    simp only [fLp, gLp, RCLike.inner_apply, conj_trivial, ht1, ht2, div_eq_mul_inv, mul_comm]
  have hcs := abs_real_inner_le_norm fLp gLp
  rw [hinner_eq] at hcs
  have hf_le : ‖fLp‖ ≤ ‖weightedSecondDerivL u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
  have hg_eq : ‖gLp‖ = Real.sqrt (∫ t in Set.Ioo x 1, (σ t)⁻¹) := by
    have hsq := (Lp.integral_norm_sq_eq_norm_sq gLp).symm
    have hcongr : ∫ t in Set.Ioo x 1, ‖gLp t‖ ^ 2 = ∫ t in Set.Ioo x 1, (σ t)⁻¹ := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_inv.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      rw [show gLp t = hmem_inv.toLp _ t from rfl, ht, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (hσ.pos_of_mem_Ioc ⟨hx0.trans htIoo.1, htIoo.2.le⟩).le]
    rw [hcongr] at hsq
    rw [← Real.sqrt_sq (norm_nonneg gLp), hsq]
  rw [hg_eq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hf_le (Real.sqrt_nonneg _))

/-- Quantitative left-endpoint derivative trace bound under weak degeneracy:
`(u'(0))^2 ≤ 2 (u'(1))^2 + 2 ‖√σ u''‖_{L^2(0, 1)}^2 / (σ(1) (1 - K_σ))`. -/
theorem derivZeroWL_sq_le (hwd : IsWeaklyDegenerate σ) (u : DegenerateH2 hwd.isDegenerateWeight) :
    (derivZeroWL hwd u) ^ 2 ≤
      2 * (derivOneL u) ^ 2 +
        2 * ‖weightedSecondDerivL u‖ ^ 2 / (σ 1 * (1 - degeneracyConst σ)) := by
  let gLp := (memLp_inv_sqrt_of_isWeaklyDegenerate hwd).toLp (fun x ↦ (Real.sqrt (σ x))⁻¹)
  have hsub : derivZeroWL hwd u = derivOneL u - ⟪gLp, weightedSecondDerivL u⟫_ℝ := rfl
  have h2 : (derivZeroWL hwd u) ^ 2 ≤
      2 * (derivOneL u) ^ 2 + 2 * ⟪gLp, weightedSecondDerivL u⟫_ℝ ^ 2 := by
    rw [hsub]
    nlinarith [sq_nonneg (derivOneL u + ⟪gLp, weightedSecondDerivL u⟫_ℝ)]
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm gLp (weightedSecondDerivL u)) 2
  rw [sq_abs, mul_pow] at hcs
  have hg_sq : ‖gLp‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, (σ x)⁻¹ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq gLp]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_inv_sqrt_of_isWeaklyDegenerate hwd).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [show gLp x = (memLp_inv_sqrt_of_isWeaklyDegenerate hwd).toLp _ x from rfl, hx,
      Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (hwd.isDegenerateWeight.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo)).le]
  rw [hg_sq, mul_comm (∫ x in Set.Ioo (0 : ℝ) 1, (σ x)⁻¹)] at hcs
  have hinv_le := mul_le_mul_of_nonneg_left hwd.setIntegral_inv_le
    (show 0 ≤ 2 * ‖weightedSecondDerivL u‖ ^ 2 by positivity)
  linarith [h2, hcs, hinv_le,
    show 2 * ‖weightedSecondDerivL u‖ ^ 2 * (1 / (σ 1 * (1 - degeneracyConst σ))) =
      2 * ‖weightedSecondDerivL u‖ ^ 2 / (σ 1 * (1 - degeneracyConst σ)) by ring]

/-- Quantitative right-endpoint derivative trace inequality on `DegenerateH2 hσ`:
`(u'(1))^2 ≤ 2 (‖u'‖_{L^2(0, 1)}^2 + ‖√σ u''‖_{L^2(0, 1)}^2 / (σ(1) (2 - K_σ)))`. -/
theorem derivOneL_sq_le (u : DegenerateH2 hσ) :
    (derivOneL u) ^ 2 ≤
      2 * (‖derivL u‖ ^ 2 +
        ‖weightedSecondDerivL u‖ ^ 2 / (σ 1 * (2 - degeneracyConst σ))) := by
  let F : ℝ × ℝ → ℝ := fun z ↦ if z.1 < z.2 then (σ z.2)⁻¹ else 0
  have hF_meas : AEStronglyMeasurable F
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ (σ z.2)⁻¹)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
      ((hσ.continuousOn_Icc.mono Ioo_subset_Icc_self).comp continuousOn_snd
        fun _ (hz : _ ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ↦ hz.2).inv₀ fun z hz ↦
          (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hz.2)).ne'
    have hlt_meas : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
      measurableSet_lt measurable_fst measurable_snd
    rw [Measure.prod_restrict]
    exact AEStronglyMeasurable.piecewise hlt_meas.nullMeasurableSet
      ((hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).mono_measure
        Measure.restrict_le_self)
      aestronglyMeasurable_const
  have hslice_y : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      (∫ x in Set.Ioo (0 : ℝ) 1, ‖F (x, y)‖) = y / σ y := by
    intro y hy
    have hpos : 0 < σ y := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hy)
    have heq : EqOn (fun x ↦ ‖F (x, y)‖)
        ((Set.Ioo (0 : ℝ) y).indicator (fun _ ↦ (σ y)⁻¹)) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      simp only [F, indicator_apply, mem_Ioo]
      by_cases hxy : x < y
      · simp [hxy, hx.1, abs_of_pos hpos]
      · simp [hxy]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right hy.2.le), setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hy.1.le, div_eq_mul_inv]
  have hF_int : Integrable F
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hpos : 0 < σ y := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hy)
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (σ y)⁻¹)).mono' ?_ ?_
      · exact (Measurable.ite
          (measurableSet_lt (measurable_id' (α := ℝ)) (measurable_const (a := y)))
          (measurable_const (a := (σ y)⁻¹)) (measurable_const (a := (0 : ℝ)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
        simp only [F]
        split_ifs
        · simp [abs_of_pos hpos]
        · simp [inv_nonneg.mpr hpos.le]
    · refine hσ.integrableOn_div.congr_fun (fun y hy ↦ (hslice_y y hy).symm) measurableSet_Ioo
  have htonelli : ∫ x in Set.Ioo (0 : ℝ) 1, (∫ t in Set.Ioo x 1, (σ t)⁻¹) =
      ∫ y in Set.Ioo (0 : ℝ) 1, y / σ y := by
    have h1 := integral_prod F hF_int
    have h2 := integral_prod_symm F hF_int
    have hL : (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, F (x, y)) =
        ∫ x in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo x 1, (σ t)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have heq : EqOn (fun y ↦ F (x, y))
          ((Set.Ioo x 1).indicator (fun t ↦ (σ t)⁻¹)) (Set.Ioo (0 : ℝ) 1) := by
        intro y hy
        simp only [F, indicator_apply, mem_Ioo]
        by_cases hxy : x < y <;> simp [hxy, hy.2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_left hx.1.le)]
    have hR : (∫ y in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1, F (x, y)) =
        ∫ y in Set.Ioo (0 : ℝ) 1, y / σ y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [← hslice_y y hy]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      have hpos : 0 < σ y := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hy)
      simp only [F, Real.norm_eq_abs]
      split_ifs
      · simp [abs_of_pos hpos]
      · simp
    linarith [h1, h2, hL, hR]
  have hint_g : IntegrableOn (fun x ↦ ∫ t in Set.Ioo x 1, (σ t)⁻¹)
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine hF_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have heq : EqOn (fun y ↦ F (x, y))
        ((Set.Ioo x 1).indicator (fun t ↦ (σ t)⁻¹)) (Set.Ioo (0 : ℝ) 1) := by
      intro y hy
      simp only [F, indicator_apply, mem_Ioo]
      by_cases hxy : x < y <;> simp [hxy, hy.2]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left hx.1.le)]
  have hderiv_sq_int : IntegrableOn (fun x ↦ (derivRep u x) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    have hlp := (Lp.memLp (derivL u)).integrable_sq
    refine hlp.congr ?_
    filter_upwards [derivL_ae_eq_derivRep u] with x hx
    rw [hx]
  have hderiv_sq_eq : ∫ x in Set.Ioo (0 : ℝ) 1, (derivRep u x) ^ 2 = ‖derivL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (derivL u)]
    refine integral_congr_ae ?_
    filter_upwards [derivL_ae_eq_derivRep u] with x hx
    rw [Real.norm_eq_abs, sq_abs, hx]
  have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (derivOneL u) ^ 2 ≤
        2 * (derivRep u x) ^ 2 +
          2 * ‖weightedSecondDerivL u‖ ^ 2 * ∫ t in Set.Ioo x 1, (σ t)⁻¹ := by
    intro x hx
    have hid : derivOneL u =
        derivRep u x + ∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t) := by
      simp [derivRep]
    set I := ∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t)
    have h2 : (derivOneL u) ^ 2 ≤ 2 * (derivRep u x) ^ 2 + 2 * I ^ 2 := by
      rw [hid]; nlinarith [sq_nonneg (derivRep u x - I)]
    have hI := abs_integral_weightedSecondDeriv_div_sqrt_le u hx.1 hx.2.le
    have hIsq : I ^ 2 ≤ ‖weightedSecondDerivL u‖ ^ 2 * ∫ t in Set.Ioo x 1, (σ t)⁻¹ := by
      have hnn : 0 ≤ ∫ t in Set.Ioo x 1, (σ t)⁻¹ :=
        setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          inv_nonneg.mpr (hσ.pos_of_mem_Ioc ⟨hx.1.trans ht.1, ht.2.le⟩).le
      have hmul := pow_le_pow_left₀ (abs_nonneg I) hI 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hnn] at hmul
    linarith
  have hint_rhs : IntegrableOn
      (fun x ↦ 2 * (derivRep u x) ^ 2 +
        2 * ‖weightedSecondDerivL u‖ ^ 2 * ∫ t in Set.Ioo x 1, (σ t)⁻¹)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (hderiv_sq_int.const_mul 2).add (hint_g.const_mul _)
  have hint_lhs : IntegrableOn (fun _ : ℝ ↦ (derivOneL u) ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_le := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hpt
  have hlhs_eval : (∫ _ in Set.Ioo (0 : ℝ) 1, (derivOneL u) ^ 2) = (derivOneL u) ^ 2 := by
    simp [Measure.real]
  rw [hlhs_eval, integral_add (hderiv_sq_int.const_mul 2) (hint_g.const_mul _),
    integral_const_mul, integral_const_mul, hderiv_sq_eq, htonelli] at hint_le
  have hdiv_le := mul_le_mul_of_nonneg_left hσ.setIntegral_div_le
    (show 0 ≤ 2 * ‖weightedSecondDerivL u‖ ^ 2 by positivity)
  linarith [hint_le, hdiv_le,
    show 2 * ‖weightedSecondDerivL u‖ ^ 2 * (1 / (σ 1 * (2 - degeneracyConst σ))) =
      2 * (‖weightedSecondDerivL u‖ ^ 2 / (σ 1 * (2 - degeneracyConst σ))) by ring]

/-- Singular left-endpoint vanishing `lim_{x → 0⁺} x (u'(x))^2 = 0` for every
`u : DegenerateH2 hσ` across both weak and strong degeneracy. -/
theorem tendsto_mul_derivRep_sq_zero (u : DegenerateH2 hσ) :
    Tendsto (fun x ↦ x * (derivRep u x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 * (derivOneL u) ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul
      (2 * (derivOneL u) ^ 2)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto
      (fun x : ℝ ↦ 2 * ‖weightedSecondDerivL u‖ ^ 2 * (x * ∫ t in Set.Ioo x 1, (σ t)⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hσ.tendsto_mul_setIntegral_inv_Ioo_zero.const_mul
      (2 * ‖weightedSecondDerivL u‖ ^ 2)
  have hsum : Tendsto
      (fun x : ℝ ↦ 2 * (derivOneL u) ^ 2 * x +
        2 * ‖weightedSecondDerivL u‖ ^ 2 * (x * ∫ t in Set.Ioo x 1, (σ t)⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact mul_nonneg hx.1.le (sq_nonneg _)
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    set I := ∫ t in x..1, weightedSecondDerivL u t / Real.sqrt (σ t)
    have hsq : (derivRep u x) ^ 2 ≤ 2 * (derivOneL u) ^ 2 + 2 * I ^ 2 := by
      rw [derivRep_apply]
      nlinarith [sq_nonneg (derivOneL u + I)]
    have hI := abs_integral_weightedSecondDeriv_div_sqrt_le u hx.1 hx.2
    have hIsq : I ^ 2 ≤ ‖weightedSecondDerivL u‖ ^ 2 * ∫ t in Set.Ioo x 1, (σ t)⁻¹ := by
      have hnn : 0 ≤ ∫ t in Set.Ioo x 1, (σ t)⁻¹ :=
        setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          inv_nonneg.mpr (hσ.pos_of_mem_Ioc ⟨hx.1.trans ht.1, ht.2.le⟩).le
      have hmul := pow_le_pow_left₀ (abs_nonneg I) hI 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hnn] at hmul
    have hpt : (derivRep u x) ^ 2 ≤
        2 * (derivOneL u) ^ 2 +
          2 * ‖weightedSecondDerivL u‖ ^ 2 * ∫ t in Set.Ioo x 1, (σ t)⁻¹ := by
      linarith
    calc
      x * (derivRep u x) ^ 2 ≤
          x * (2 * (derivOneL u) ^ 2 +
            2 * ‖weightedSecondDerivL u‖ ^ 2 * ∫ t in Set.Ioo x 1, (σ t)⁻¹) :=
        mul_le_mul_of_nonneg_left hpt hx.1.le
      _ = 2 * (derivOneL u) ^ 2 * x +
            2 * ‖weightedSecondDerivL u‖ ^ 2 * (x * ∫ t in Set.Ioo x 1, (σ t)⁻¹) := by ring

/-- Singular left-endpoint vanishing `lim_{x → 0⁺} √x u'(x) = 0` for every
`u : DegenerateH2 hσ` across both weak and strong degeneracy. -/
theorem tendsto_sqrt_mul_derivRep_zero (u : DegenerateH2 hσ) :
    Tendsto (fun x ↦ Real.sqrt x * derivRep u x) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (tendsto_mul_derivRep_sq_zero u)
  rw [Real.sqrt_zero] at hsqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_mul hx.le, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg x)]

end DerivativeRepresentative

end DegenerateH2

end MeasureTheory
