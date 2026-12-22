/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Vector-Valued $W^{1,\infty}$ Interval Sobolev Spaces and Linear Carathéodory Operators

For `a < b` and `[Fintype ι]`, this module develops the operator-theoretic calculus of
vector-valued $W^{1,\infty}((a, b); \mathbb{R}^\iota)$ on the product Banach space
`W1InfVec a b ι := ι → TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤`:

1. **Bounded projections, continuous representatives, and traces**: Bochner $L^\infty$ value and
   weak-derivative operators `vecValueLpL` and `vecDerivLpL`, the injective representative map
   `vecIntervalRepL`, point/endpoint traces `vecEvalAtL`, `vecEvalLeftL`, `vecEvalRightL`, and
   `integralLpTopL` of norm `b - a`.
2. **Vector FTC, Euclidean integration by parts, and AC/Picard reconstruction**: the vector FTC,
   Euclidean integration by parts, and unique reconstruction from Picard integral curves, AC curves
   with $L^\infty$ derivative, and `(u', u(a))` data.
3. **Forward linear Carathéodory IVP isomorphism**: bounded multiplication `clmMulLpTopL`,
   bijectivity of `forwardLinIVPL` (`u ↦ (A u - u', u(a))`), Banach isomorphism
   `forwardLinIVPEquiv`, and inverse characterizations for `.symm (r, r₀)` and `-.symm (src, 0)`.
4. **Backward adjoint linear TVP and sensitivity pairing**: unique `backwardAdjointSol` solving
   `-λ' = A* λ + q_rhs` a.e. with `λ(b) = lam_f`, and the adjoint sensitivity pairing identity.
5. **Non-vacuity witnesses on `Fin 2` and `(0, 1)`**: nilpotent shear witness with unit sensitivity
   pairing (`= 1`) and a discontinuous measurable coefficient field on `(0, 1)`.

## Main declarations

* `Sobolev.W1InfVec`, `Sobolev.vecValueLpL`, `Sobolev.vecDerivLpL`,
  `Sobolev.vecIntervalRepL`, `Sobolev.vecIntervalRepL_injective`,
  `Sobolev.vecValueLpL_ae_eq_vecIntervalRepL`, `Sobolev.vecEvalAtL`,
  `Sobolev.vecEvalLeftL`, `Sobolev.vecEvalRightL`, `Sobolev.integralLpTopL`,
  `Sobolev.norm_integralLpTopL_le`, `Sobolev.norm_integralLpTopL`.
* `Sobolev.vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL`,
  `Sobolev.integral_inner_vecDerivLpL_add_inner_vecDerivLpL`,
  `Sobolev.exists_w1InfVec_of_picard`, `Sobolev.existsUnique_w1InfVec_of_picard`,
  `Sobolev.existsUnique_w1InfVec_of_ac`, `Sobolev.existsUnique_w1InfVec_deriv_evalLeft`.
* `Sobolev.clmMulLpTopL`, `Sobolev.forwardLinIVPL`,
  `Sobolev.bijective_forwardLinIVPL`, `Sobolev.forwardLinIVPEquiv`,
  `Sobolev.eq_forwardLinIVPEquiv_symm_iff`,
  `Sobolev.eq_neg_forwardLinIVPEquiv_symm_zero_iff`.
* `Sobolev.existsUnique_w1InfVec_backwardAdjoint`, `Sobolev.backwardAdjointSol`,
  `Sobolev.backwardAdjointSol_spec`, `Sobolev.backwardAdjointSol_unique`,
  `Sobolev.adjoint_sensitivity_pairing`,
  `Sobolev.adjoint_sensitivity_pairing_forwardLinIVPEquiv_symm`.
* `Sobolev.nilpotentShearCLM`, `Sobolev.nilpotentShear_sensitivity_witness`,
  `Sobolev.discIndicatorCLM`, `Sobolev.not_continuousOn_discIndicatorCLM`,
  `Sobolev.bijective_forwardLinIVPL_discIndicatorCLM`.

## References

* Jonathan R. Cangelosi, Matthias Heinkenschloss, *Sensitivity of ODE Solutions and Quantities
  of Interest with Respect to Component Functions in the Dynamics*, arXiv:2411.09655 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

open TauCeti TauCeti.W1p

namespace Sobolev

/-! ### 1. Bounded linear projections, continuous representatives, and endpoint traces -/

/-- Vector-valued first-order $L^\infty$ Sobolev space on `(a, b)`, modeled coordinatewise as
`ι → TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤`. -/
abbrev W1InfVec (a b : ℝ) (ι : Type*) :=
  ι → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤

section ProjectionDefs

/-- Coordinatewise assembly from `ι → Lp ℝ ⊤ (volume.restrict (Ioo a b))` into the Euclidean
Bochner space `Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))`. -/
def piToEuclidLpTopL (a b : ℝ) (ι : Type*) [Fintype ι] :
    (ι → Lp ℝ ⊤ (volume.restrict (Ioo a b))) →L[ℝ]
      Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (MemLp.of_eval_piLp (f := fun t ↦ (WithLp.toLp 2 fun i ↦ f i t : EuclideanSpace ℝ ι))
          fun i ↦ Lp.memLp (f i)).toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hm (h : ι → Lp ℝ ⊤ (volume.restrict (Ioo a b))) :
            MemLp (fun t ↦ (WithLp.toLp 2 fun i ↦ h i t : EuclideanSpace ℝ ι)) ⊤
              (volume.restrict (Ioo a b)) := MemLp.of_eval_piLp fun i ↦ Lp.memLp (h i)
        filter_upwards [(hm (f + g)).coeFn_toLp, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _),
          (hm f).coeFn_toLp, (hm g).coeFn_toLp,
          eventually_all.2 fun i ↦ Lp.coeFn_add (f i) (g i)] with t hfg hlp hf hg hc
        rw [hfg, hlp, Pi.add_apply, hf, hg]; exact PiLp.ext hc
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hm (h : ι → Lp ℝ ⊤ (volume.restrict (Ioo a b))) :
            MemLp (fun t ↦ (WithLp.toLp 2 fun i ↦ h i t : EuclideanSpace ℝ ι)) ⊤
              (volume.restrict (Ioo a b)) := MemLp.of_eval_piLp fun i ↦ Lp.memLp (h i)
        filter_upwards [(hm (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hm f).toLp _),
          (hm f).coeFn_toLp, eventually_all.2 fun i ↦ Lp.coeFn_smul c (f i)]
          with t hcf hlp hf hc
        rw [RingHom.id_apply, hcf, hlp, Pi.smul_apply, hf]; exact PiLp.ext hc }
    ‖(EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap‖
    fun f ↦ by
      refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
      have hf_m : MemLp (fun t ↦ (WithLp.toLp 2 fun i ↦ f i t : EuclideanSpace ℝ ι)) ⊤
          (volume.restrict (Ioo a b)) := MemLp.of_eval_piLp fun i ↦ Lp.memLp (f i)
      filter_upwards [hf_m.coeFn_toLp, eventually_all.2 fun i ↦ Lp.ae_norm_le_norm_top (f i)]
        with t ht hc
      have hpi : ‖fun i ↦ f i t‖ ≤ ‖f‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun i ↦ (hc i).trans (norm_le_pi_norm f i)
      have heq : (WithLp.toLp 2 fun i ↦ f i t : EuclideanSpace ℝ ι) =
          (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ f i t) := rfl
      rw [LinearMap.coe_mk, AddHom.coe_mk, ht, heq]
      exact ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hpi (norm_nonneg _))

/-- Bounded linear projection sending `u : W1InfVec a b ι` to its Euclidean $L^\infty$ value. -/
def vecValueLpL (a b : ℝ) (ι : Type*) [Fintype ι] :
    W1InfVec a b ι →L[ℝ] Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)) :=
  (piToEuclidLpTopL a b ι).comp <| ContinuousLinearMap.pi fun i ↦
    (value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := ⊤)).comp
      (ContinuousLinearMap.proj i)

theorem vecValueLpL_def (a b : ℝ) (ι : Type*) [Fintype ι] :
    vecValueLpL a b ι = (piToEuclidLpTopL a b ι).comp (ContinuousLinearMap.pi fun i ↦
      (value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := ⊤)).comp
        (ContinuousLinearMap.proj i)) := rfl

/-- Bounded linear projection sending `u : W1InfVec a b ι` to its Euclidean $L^\infty$ weak
derivative. -/
def vecDerivLpL (a b : ℝ) (ι : Type*) [Fintype ι] :
    W1InfVec a b ι →L[ℝ] Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)) :=
  (piToEuclidLpTopL a b ι).comp <| ContinuousLinearMap.pi fun i ↦
    (gradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := ⊤)).comp
      (ContinuousLinearMap.proj i)

theorem vecDerivLpL_def (a b : ℝ) (ι : Type*) [Fintype ι] :
    vecDerivLpL a b ι = (piToEuclidLpTopL a b ι).comp (ContinuousLinearMap.pi fun i ↦
      (gradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := ⊤)).comp
        (ContinuousLinearMap.proj i)) := rfl

/-- Bounded linear operator sending `u : W1InfVec a b ι` to its unique continuous representative in
`C(Icc a b, EuclideanSpace ℝ ι)`. -/
def vecIntervalRepL {a b : ℝ} (hab : a < b) (ι : Type*) [Fintype ι] :
    W1InfVec a b ι →L[ℝ] C(Icc a b, EuclideanSpace ℝ ι) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun t ↦ (EuclideanSpace.equiv ι ℝ).symm fun i ↦ intervalRepresentativeL hab (u i) t,
          (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
            (continuous_pi fun i ↦ (intervalRepresentativeL hab (u i)).continuous)⟩
      map_add' := fun u v ↦ ContinuousMap.ext fun t ↦ PiLp.ext fun i ↦ by
        simp only [ContinuousMap.coe_mk, add_apply, PiLp.add_apply, map_add,
          Pi.add_apply, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply]
      map_smul' := fun c u ↦ ContinuousMap.ext fun t ↦ PiLp.ext fun i ↦ by
        simp only [ContinuousMap.coe_mk, smul_apply, PiLp.smul_apply, map_smul,
          Pi.smul_apply, RingHom.id_apply, EuclideanSpace.equiv,
          PiLp.continuousLinearEquiv_symm_apply] }
    (‖(EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap‖ *
      (((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / (⊤ : ℝ≥0∞).toReal)).toReal))
    fun u ↦ by
      set C := ((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / (⊤ : ℝ≥0∞).toReal)).toReal
      have hC : 0 ≤ C := by have : 0 < b - a := sub_pos.2 hab; positivity
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
      have hpi : ‖fun i ↦ intervalRepresentativeL hab (u i) t‖ ≤ C * ‖u‖ :=
        (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg u))).2 fun i ↦
          ((intervalRepresentativeL hab (u i)).norm_coe_le_norm t).trans <|
            (norm_intervalRepresentativeL_le hab (u i)).trans <|
              mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) hC
      rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, mul_assoc]
      exact ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hpi (norm_nonneg _))

/-- Point evaluation of the continuous representative at `t ∈ [a, b]` as a bounded linear map. -/
def vecEvalAtL {a b : ℝ} (hab : a < b) (ι : Type*) [Fintype ι] (t : Icc a b) :
    W1InfVec a b ι →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousMap.evalCLM ℝ t).comp (vecIntervalRepL hab ι)

theorem vecEvalAtL_def {a b : ℝ} (hab : a < b) (ι : Type*) [Fintype ι] (t : Icc a b) :
    vecEvalAtL hab ι t = (ContinuousMap.evalCLM ℝ t).comp (vecIntervalRepL hab ι) := rfl

/-- Left-endpoint trace `u ↦ u(a)` on $W^{1,\infty}((a, b); \mathbb{R}^\iota)$. -/
def vecEvalLeftL {a b : ℝ} (hab : a < b) (ι : Type*) [Fintype ι] :
    W1InfVec a b ι →L[ℝ] EuclideanSpace ℝ ι :=
  vecEvalAtL hab ι ⟨a, left_mem_Icc.2 hab.le⟩

theorem vecEvalLeftL_def {a b : ℝ} (hab : a < b) (ι : Type*) [Fintype ι] :
    vecEvalLeftL hab ι = vecEvalAtL hab ι ⟨a, left_mem_Icc.2 hab.le⟩ := rfl

/-- Right-endpoint trace `u ↦ u(b)` on $W^{1,\infty}((a, b); \mathbb{R}^\iota)$. -/
def vecEvalRightL {a b : ℝ} (hab : a < b) (ι : Type*) [Fintype ι] :
    W1InfVec a b ι →L[ℝ] EuclideanSpace ℝ ι :=
  vecEvalAtL hab ι ⟨b, right_mem_Icc.2 hab.le⟩

theorem vecEvalRightL_def {a b : ℝ} (hab : a < b) (ι : Type*) [Fintype ι] :
    vecEvalRightL hab ι = vecEvalAtL hab ι ⟨b, right_mem_Icc.2 hab.le⟩ := rfl

end ProjectionDefs

section ProjectionLemmas

variable {a b : ℝ} {ι : Type*} [Fintype ι]

/-- Almost-everywhere evaluation of `piToEuclidLpTopL`. -/
theorem coeFn_piToEuclidLpTopL (f : ι → Lp ℝ ⊤ (volume.restrict (Ioo a b))) :
    piToEuclidLpTopL a b ι f =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (WithLp.toLp 2 fun i ↦ f i t : EuclideanSpace ℝ ι) :=
  (MemLp.of_eval_piLp (f := fun t ↦ (WithLp.toLp 2 fun i ↦ f i t : EuclideanSpace ℝ ι))
    fun i ↦ Lp.memLp (f i)).coeFn_toLp

/-- Almost everywhere on `(a, b)`, `vecValueLpL a b ι u` is the Euclidean vector of scalar
values. -/
theorem coeFn_vecValueLpL (u : W1InfVec a b ι) :
    vecValueLpL a b ι u =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (WithLp.toLp 2 fun i ↦ value (u i) t : EuclideanSpace ℝ ι) := by
  have harg : (ContinuousLinearMap.pi fun i ↦
      (value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := ⊤)).comp
        (ContinuousLinearMap.proj i)) u = fun i ↦ value (u i) := rfl
  rw [vecValueLpL_def, ContinuousLinearMap.comp_apply, harg]
  exact coeFn_piToEuclidLpTopL fun i ↦ value (u i)

/-- Almost everywhere on `(a, b)`, coordinate `i` of `vecValueLpL a b ι u` equals `value (u i)`. -/
theorem coeFn_vecValueLpL_apply (u : W1InfVec a b ι) (i : ι) :
    (fun t ↦ vecValueLpL a b ι u t i) =ᵐ[volume.restrict (Ioo a b)] value (u i) :=
  (coeFn_vecValueLpL u).mono fun _ ht ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) ht

/-- Almost everywhere on `(a, b)`, `vecDerivLpL a b ι u` is the Euclidean vector of gradients. -/
theorem coeFn_vecDerivLpL (u : W1InfVec a b ι) :
    vecDerivLpL a b ι u =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (WithLp.toLp 2 fun i ↦ gradient (u i) t : EuclideanSpace ℝ ι) := by
  have harg : (ContinuousLinearMap.pi fun i ↦
      (gradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := ⊤)).comp
        (ContinuousLinearMap.proj i)) u = fun i ↦ gradient (u i) := rfl
  rw [vecDerivLpL_def, ContinuousLinearMap.comp_apply, harg]
  exact coeFn_piToEuclidLpTopL fun i ↦ gradient (u i)

/-- Almost everywhere on `(a, b)`, coordinate `i` of `vecDerivLpL a b ι u` equals
`gradient (u i)`. -/
theorem coeFn_vecDerivLpL_apply (u : W1InfVec a b ι) (i : ι) :
    (fun t ↦ vecDerivLpL a b ι u t i) =ᵐ[volume.restrict (Ioo a b)] gradient (u i) :=
  (coeFn_vecDerivLpL u).mono fun _ ht ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) ht

@[simp, grind =]
theorem vecIntervalRepL_apply_coord (hab : a < b) (u : W1InfVec a b ι) (t : Icc a b) (i : ι) :
    vecIntervalRepL hab ι u t i = intervalRepresentativeL hab (u i) t := rfl

/-- The continuous-representative operator `vecIntervalRepL hab ι` is injective. -/
theorem vecIntervalRepL_injective (hab : a < b) :
    Function.Injective (vecIntervalRepL hab ι) := fun _ _ h ↦
  funext fun i ↦ intervalRepresentativeL_injective hab <| ContinuousMap.ext fun t ↦ by
    simpa only [← vecIntervalRepL_apply_coord] using
      congrArg (fun f : C(Icc a b, EuclideanSpace ℝ ι) ↦ f t i) h

/-- Almost everywhere on `(a, b)`, `vecValueLpL a b ι u` agrees with `vecIntervalRepL hab ι u`
composed with `projIcc`. -/
theorem vecValueLpL_ae_eq_vecIntervalRepL (hab : a < b) (u : W1InfVec a b ι) :
    vecValueLpL a b ι u =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ vecIntervalRepL hab ι u (projIcc a b hab.le t) :=
  (eventually_all.2 fun i ↦ (coeFn_vecValueLpL_apply u i).trans
    (value_ae_eq_intervalRepresentativeL hab (u i))).mono fun _ ht ↦ PiLp.ext ht

@[simp, grind =]
theorem vecEvalAtL_apply (hab : a < b) (t : Icc a b) (u : W1InfVec a b ι) :
    vecEvalAtL hab ι t u = vecIntervalRepL hab ι u t := rfl

@[simp, grind =]
theorem vecEvalLeftL_apply (hab : a < b) (u : W1InfVec a b ι) :
    vecEvalLeftL hab ι u = vecIntervalRepL hab ι u ⟨a, left_mem_Icc.2 hab.le⟩ := rfl

@[simp, grind =]
theorem vecEvalRightL_apply (hab : a < b) (u : W1InfVec a b ι) :
    vecEvalRightL hab ι u = vecIntervalRepL hab ι u ⟨b, right_mem_Icc.2 hab.le⟩ := rfl

end ProjectionLemmas

section IntegralLpTop

variable {a b : ℝ}

local instance instIsFiniteMeasureIntegralLpTopIoo : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

/-- Bounded linear integration functional `h ↦ ∫ t in a..b, h t` on
`Lp ℝ ⊤ (volume.restrict (Ioo a b))`. -/
def integralLpTopL (hab : a < b) : Lp ℝ ⊤ (volume.restrict (Ioo a b)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ t in a..b, h t
      map_add' := fun h₁ h₂ ↦ by
        simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        rw [← integral_add ((Lp.memLp h₁).integrable le_top) ((Lp.memLp h₂).integrable le_top)]
        exact integral_congr_ae (Lp.coeFn_add h₁ h₂)
      map_smul' := fun c h ↦ by
        simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
          RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Lp.coeFn_smul c h) }
    (b - a) fun h ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo]
      have h1 := Lp.integral_norm_le_mul_norm h
      simp only [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_top, div_zero,
        sub_zero, ENNReal.rpow_one, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le)] at h1
      exact (norm_integral_le_integral_norm _).trans h1

@[simp, grind =]
theorem integralLpTopL_apply (hab : a < b) (h : Lp ℝ ⊤ (volume.restrict (Ioo a b))) :
    integralLpTopL hab h = ∫ t in a..b, h t := rfl

/-- The operator norm of `integralLpTopL hab` is at most `b - a`. -/
theorem norm_integralLpTopL_le (hab : a < b) : ‖integralLpTopL hab‖ ≤ b - a :=
  LinearMap.mkContinuous_norm_le _ (sub_nonneg.2 hab.le) _

/-- The operator norm of `integralLpTopL hab` equals `b - a`. -/
theorem norm_integralLpTopL (hab : a < b) : ‖integralLpTopL hab‖ = b - a := by
  refine le_antisymm (norm_integralLpTopL_le hab) ?_
  let c1 : Lp ℝ ⊤ (volume.restrict (Ioo a b)) := Lp.const ⊤ (volume.restrict (Ioo a b)) 1
  have hne : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have : NeZero (volume.restrict (Ioo a b)) := ⟨hne⟩
  have hc1_norm : ‖c1‖ = 1 := by dsimp only [c1]; rw [Lp.norm_const _ _ _ ENNReal.top_ne_zero]; simp
  have hc1_int : integralLpTopL hab c1 = b - a := by
    rw [integralLpTopL_apply, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (Lp.coeFn_const ⊤ (volume.restrict (Ioo a b)) (1 : ℝ))]
    simp [Real.volume_real_Ioo_of_le hab.le]
  have hle := (integralLpTopL hab).le_opNorm c1
  rw [hc1_int, hc1_norm, mul_one, Real.norm_of_nonneg (sub_nonneg.2 hab.le)] at hle
  exact hle

end IntegralLpTop

/-! ### 2. Vector FTC, Euclidean integration by parts, and AC / Picard reconstruction -/

section CalculusAndReconstruction

variable {a b : ℝ} {ι : Type*} [Fintype ι]

local instance instIsFiniteMeasureCalcIoo : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

local instance instIsFiniteMeasureCalcOpensIoo : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

private lemma uIcc_subset_Icc_of_mem {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    uIcc s t ⊆ Icc a b :=
  fun _ hx ↦ ⟨(le_inf hs.1 ht.1).trans hx.1, hx.2.trans (sup_le hs.2 ht.2)⟩

private lemma integrableOn_Icc_of_memLp_Ioo {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b))) : IntegrableOn g (Icc a b) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hg.integrable le_top

private lemma intervalIntegrable_of_memLp_Ioo {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b))) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable g volume s t :=
  intervalIntegrable_iff.2 <| (integrableOn_Icc_of_memLp_Ioo hg).mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc_of_mem hs ht))

/-- **Fundamental Theorem of Calculus on $W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL (hab : a < b)
    (u : W1InfVec a b ι) (s t : Icc a b) :
    vecEvalAtL hab ι t u - vecEvalAtL hab ι s u =
      ∫ τ in (s : ℝ)..(t : ℝ), vecDerivLpL a b ι u τ := by
  have hint := intervalIntegrable_of_memLp_Ioo (Lp.memLp
      (vecDerivLpL a b ι u)) s.property t.property
  refine PiLp.ext fun i ↦ ?_
  simp only [vecEvalAtL_apply, PiLp.sub_apply, vecIntervalRepL_apply_coord]
  change intervalRepresentativeL hab (u i) t - intervalRepresentativeL hab (u i) s =
    EuclideanSpace.proj i (∫ τ in (s : ℝ)..(t : ℝ), vecDerivLpL a b ι u τ)
  rw [← (EuclideanSpace.proj i).intervalIntegral_comp_comm hint]
  have hae_Icc : (fun τ ↦ vecDerivLpL a b ι u τ i) =ᵐ[volume.restrict (Icc a b)]
      gradient (u i) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact coeFn_vecDerivLpL_apply u i
  have hae_uIoc := ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc_of_mem s.property t.property)) hae_Icc
  simp only [EuclideanSpace.coe_proj]
  rw [intervalIntegral.integral_congr_ae_restrict hae_uIoc,
    integral_gradient_eq_intervalRepresentativeL_sub hab (u i) s t]

/-- Endpoint form of the fundamental theorem of calculus on
$W^{1,\infty}((a, b); \mathbb{R}^\iota)$. -/
theorem vecEvalRightL_sub_vecEvalLeftL_eq_intervalIntegral (hab : a < b) (u : W1InfVec a b ι) :
    vecEvalRightL hab ι u - vecEvalLeftL hab ι u = ∫ τ in a..b, vecDerivLpL a b ι u τ :=
  vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL hab u
    ⟨a, left_mem_Icc.2 hab.le⟩ ⟨b, right_mem_Icc.2 hab.le⟩

/-- Pointwise Euclidean inner product of two $L^\infty((a, b); \mathbb{R}^\iota)$ classes is
interval integrable on `[a, b]`. -/
theorem intervalIntegrable_inner_lpTop (hab : a ≤ b)
    (f g : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun t ↦ ⟪f t, g t⟫_ℝ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (innerSL ℝ (E := EuclideanSpace ℝ ι)).integrable_of_bilin_of_bdd_left ‖f‖
    (Lp.aestronglyMeasurable f) (Lp.ae_norm_le_norm_top f) ((Lp.memLp g).integrable le_top)

/-- **Euclidean Integration by Parts on $W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem integral_inner_vecDerivLpL_add_inner_vecDerivLpL (hab : a < b) (w u : W1InfVec a b ι) :
    ∫ t in a..b, (⟪vecDerivLpL a b ι w t, vecValueLpL a b ι u t⟫_ℝ +
        ⟪vecValueLpL a b ι w t, vecDerivLpL a b ι u t⟫_ℝ) =
      ⟪vecEvalRightL hab ι w, vecEvalRightL hab ι u⟫_ℝ -
        ⟪vecEvalLeftL hab ι w, vecEvalLeftL hab ι u⟫_ℝ := by
  let F (i : ι) (t : ℝ) : ℝ :=
    gradient (w i) t * intervalRepresentativeL hab (u i) (projIcc a b hab.le t) +
      intervalRepresentativeL hab (w i) (projIcc a b hab.le t) * gradient (u i) t
  have hae_uIoc : (fun t ↦ ⟪vecDerivLpL a b ι w t, vecValueLpL a b ι u t⟫_ℝ +
        ⟪vecValueLpL a b ι w t, vecDerivLpL a b ι u t⟫_ℝ) =ᵐ[volume.restrict (uIoc a b)]
      fun t ↦ ∑ i : ι, F i t := by
    rw [uIoc_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [vecValueLpL_ae_eq_vecIntervalRepL hab w,
      vecValueLpL_ae_eq_vecIntervalRepL hab u, eventually_all.2 (coeFn_vecDerivLpL_apply w),
      eventually_all.2 (coeFn_vecDerivLpL_apply u)] with t hvw hvu hdw hdu
    rw [hvw, hvu, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [F, RCLike.inner_apply, conj_trivial, hdw i, hdu i, vecIntervalRepL_apply_coord]; ring
  have hint_prod (y z : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤) :
      IntervalIntegrable (fun t ↦ intervalRepresentativeL hab y (projIcc a b hab.le t) *
        gradient z t) volume a b :=
    (intervalIntegrable_of_memLp_Ioo (Lp.memLp (gradient z)) (left_mem_Icc.2 hab.le)
      (right_mem_Icc.2 hab.le)).continuousOn_mul
      ((intervalRepresentativeL hab y).continuous.comp continuous_projIcc).continuousOn
  have hint_prod' (y z : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤) :
      IntervalIntegrable (fun t ↦ gradient y t *
        intervalRepresentativeL hab z (projIcc a b hab.le t)) volume a b := by
    simpa only [mul_comm] using hint_prod z y
  rw [intervalIntegral.integral_congr_ae_restrict hae_uIoc, intervalIntegral.integral_finsetSum
    (f := F) fun i _ ↦ (hint_prod' (w i) (u i)).add (hint_prod (w i) (u i))]
  have hterm (i : ι) : (∫ t in a..b, F i t) =
      intervalRepresentativeL hab (w i) ⟨b, right_mem_Icc.2 hab.le⟩ *
          intervalRepresentativeL hab (u i) ⟨b, right_mem_Icc.2 hab.le⟩ -
        intervalRepresentativeL hab (w i) ⟨a, left_mem_Icc.2 hab.le⟩ *
          intervalRepresentativeL hab (u i) ⟨a, left_mem_Icc.2 hab.le⟩ := by
    dsimp only [F]
    rw [intervalIntegral.integral_add (hint_prod' (w i) (u i)) (hint_prod (w i) (u i)),
      integral_intervalRepresentativeL_mul_gradient_eq_sub hab (w i) (u i)]
    simp only [intervalTraceL_apply]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [vecEvalRightL_apply, vecEvalRightL_apply, vecEvalLeftL_apply, vecEvalLeftL_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp only [RCLike.inner_apply, conj_trivial, vecIntervalRepL_apply_coord] <;> ring

/-- Rearranged Euclidean integration by parts on $W^{1,\infty}((a, b); \mathbb{R}^\iota)$. -/
theorem integral_inner_vecValueLpL_vecDerivLpL (hab : a < b) (w u : W1InfVec a b ι) :
    ∫ t in a..b, ⟪vecValueLpL a b ι w t, vecDerivLpL a b ι u t⟫_ℝ =
      ⟪vecEvalRightL hab ι w, vecEvalRightL hab ι u⟫_ℝ -
        ⟪vecEvalLeftL hab ι w, vecEvalLeftL hab ι u⟫_ℝ -
      ∫ t in a..b, ⟪vecDerivLpL a b ι w t, vecValueLpL a b ι u t⟫_ℝ := by
  have h := integral_inner_vecDerivLpL_add_inner_vecDerivLpL hab w u
  rw [intervalIntegral.integral_add (intervalIntegrable_inner_lpTop hab.le _ _)
    (intervalIntegrable_inner_lpTop hab.le _ _)] at h
  linarith

/-- **Picard integral reconstruction in $W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem exists_w1InfVec_of_picard (hab : a < b) {x g : ℝ → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ ι} (hg : MemLp g ⊤ (volume.restrict (Ioo a b)))
    (hx : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, g s) :
    ∃ u : W1InfVec a b ι, (∀ t : Icc a b, vecIntervalRepL hab ι u t = x t) ∧
      vecValueLpL a b ι u =ᵐ[volume.restrict (Ioo a b)] x ∧
      vecDerivLpL a b ι u =ᵐ[volume.restrict (Ioo a b)] g ∧
      ∀ w : W1InfVec a b ι, (∀ t : Icc a b, vecIntervalRepL hab ι w t = x t) → w = u := by
  have hxa : x a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx a (left_mem_Icc.2 hab.le)
  have hcoord (i : ι) : ∃ u_i : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤,
      (∀ t : Icc a b, intervalRepresentativeL hab u_i t = x t i) ∧
      value u_i =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ x t i) ∧
      gradient u_i =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ g t i) := by
    have hg_i : MemLp (fun t ↦ g t i) ⊤ (volume.restrict (Ioo a b)) := hg.eval_piLp i
    have hx_i : ∀ t ∈ Icc a b, x t i = x a i + ∫ s in a..t, g s i := fun t ht ↦ by
      have hint := intervalIntegrable_of_memLp_Ioo hg (left_mem_Icc.2 hab.le) ht
      have hproj := congrArg (EuclideanSpace.proj i) (hx t ht)
      rw [map_add, ← (EuclideanSpace.proj i).intervalIntegral_comp_comm hint] at hproj
      simpa only [EuclideanSpace.coe_proj, hxa] using hproj
    have hg_int : IntervalIntegrable (fun t ↦ g t i) volume a b :=
      intervalIntegrable_of_memLp_Ioo hg_i (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
    have hx_ac : AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b :=
      ((LipschitzWith.const (x a i)).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hg_int.absolutelyContinuousOnInterval_intervalIntegral'
          (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.2 hab.le))).congr fun t ht ↦ by
        rw [uIcc_of_le hab.le] at ht
        rw [Pi.add_apply, hx_i t ht]
    have hderiv_ae : deriv (fun t ↦ x t i) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ g t i := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg_int.ae_hasDerivAt_integral] with t hd ht
      rw [uIcc_of_le hab.le] at hd
      refine (((hd (Ioo_subset_Icc_self ht) a (left_mem_Icc.2 hab.le)).const_add
        (x a i)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hx_i s (Ioo_subset_Icc_self hs)
    obtain ⟨u_i, hval_i, hgrad_i⟩ :=
      hx_ac.exists_w1p_value_gradient_ae_eq (hg_i.ae_eq hderiv_ae.symm)
    let wMap : C(Icc a b, ℝ) :=
      ⟨fun t ↦ x t i, (uIcc_of_le hab.le ▸ hx_ac.continuousOn).domRestrict⟩
    have hrep : intervalRepresentativeL hab u_i = wMap := by
      apply (intervalRepresentativeL_eq_iff hab u_i wMap).2
      filter_upwards [hval_i, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact ht
    exact ⟨u_i, fun t ↦ congrArg (fun f : C(Icc a b, ℝ) ↦ f t) hrep, hval_i,
      hgrad_i.trans hderiv_ae⟩
  choose u hu_rep hu_val hu_grad using hcoord
  have hrep_u : ∀ t : Icc a b, vecIntervalRepL hab ι u t = x t := fun t ↦
    PiLp.ext fun i ↦ hu_rep i t
  refine ⟨u, hrep_u, ?_, ?_, fun w hw ↦ vecIntervalRepL_injective hab <|
    ContinuousMap.ext fun t ↦ (hw t).trans (hrep_u t).symm⟩
  · filter_upwards [eventually_all.2 (coeFn_vecValueLpL_apply u), eventually_all.2 hu_val]
      with t h1 h2
    exact PiLp.ext fun i ↦ (h1 i).trans (h2 i)
  · filter_upwards [eventually_all.2 (coeFn_vecDerivLpL_apply u), eventually_all.2 hu_grad]
      with t h1 h2
    exact PiLp.ext fun i ↦ (h1 i).trans (h2 i)

/-- **Unique Picard integral reconstruction in $W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem existsUnique_w1InfVec_of_picard (hab : a < b) {x g : ℝ → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ ι} (hg : MemLp g ⊤ (volume.restrict (Ioo a b)))
    (hx : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, g s) :
    ∃! u : W1InfVec a b ι, (∀ t : Icc a b, vecIntervalRepL hab ι u t = x t) ∧
      vecValueLpL a b ι u =ᵐ[volume.restrict (Ioo a b)] x ∧
      vecDerivLpL a b ι u =ᵐ[volume.restrict (Ioo a b)] g := by
  obtain ⟨u, hrep, hval, hgrad, huniq⟩ := exists_w1InfVec_of_picard hab hg hx
  exact ⟨u, ⟨hrep, hval, hgrad⟩, fun w hw ↦ huniq w hw.1⟩

/-- **Unique AC reconstruction in $W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem existsUnique_w1InfVec_of_ac (hab : a < b) {x : ℝ → EuclideanSpace ℝ ι}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hdx : MemLp (deriv x) ⊤ (volume.restrict (Ioo a b))) :
    ∃! u : W1InfVec a b ι, (∀ t : Icc a b, vecIntervalRepL hab ι u t = x t) ∧
      vecValueLpL a b ι u =ᵐ[volume.restrict (Ioo a b)] x ∧
      vecDerivLpL a b ι u =ᵐ[volume.restrict (Ioo a b)] deriv x := by
  have hx_picard : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, deriv x s := fun t ht ↦ by
    have hsub : AbsolutelyContinuousOnInterval x a t :=
      hx.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)
    rw [hsub.integral_deriv_eq_sub_of_finiteDimensional]; abel
  exact existsUnique_w1InfVec_of_picard hab hdx hx_picard

/-- Given `x₀` and `v ∈ L^\infty((a, b); \mathbb{R}^\iota)`, there exists a unique `u` in
$W^{1,\infty}((a, b); \mathbb{R}^\iota)$ with `vecDerivLpL a b ι u = v` and
`vecEvalLeftL hab ι u = x₀`. -/
theorem existsUnique_w1InfVec_deriv_evalLeft (hab : a < b) (x₀ : EuclideanSpace ℝ ι)
    (v : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) :
    ∃! u : W1InfVec a b ι, vecDerivLpL a b ι u = v ∧ vecEvalLeftL hab ι u = x₀ := by
  let x : ℝ → EuclideanSpace ℝ ι := fun t ↦ x₀ + ∫ s in a..t, v s
  obtain ⟨u, hrep, -, hgrad, huniq⟩ :=
    exists_w1InfVec_of_picard hab (Lp.memLp v) (x := x) (x₀ := x₀) fun _ _ ↦ rfl
  have hua : vecEvalLeftL hab ι u = x₀ := by
    rw [vecEvalLeftL_apply, hrep ⟨a, left_mem_Icc.2 hab.le⟩]; simp [x]
  refine ⟨u, ⟨Lp.ext hgrad, hua⟩, fun w ⟨hdw, hwa⟩ ↦ huniq w fun t ↦ ?_⟩
  have hftc := vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL hab w ⟨a, left_mem_Icc.2 hab.le⟩ t
  have hwa' : vecEvalAtL hab ι ⟨a, left_mem_Icc.2 hab.le⟩ w = x₀ := hwa
  rw [hdw, vecEvalAtL_apply, hwa'] at hftc
  exact eq_add_of_sub_eq' hftc

end CalculusAndReconstruction

/-! ### 3. Forward linear Carathéodory IVP Banach isomorphism -/

section ForwardLinearIVP

section OperatorMul

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ → E →L[ℝ] E}

/-- Bounded linear multiplication operator `v ↦ (t ↦ A t (v t))` on
`Lp E ⊤ (volume.restrict (Ioo a b))` for an a.e. strongly measurable, essentially bounded `A`. -/
def clmMulLpTopL (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
    (hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K) :
    Lp E ⊤ (volume.restrict (Ioo a b)) →L[ℝ] Lp E ⊤ (volume.restrict (Ioo a b)) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL (volume.restrict (Ioo a b)) ⊤ ⊤ ⊤
    ((memLp_top_of_bound hA_meas hA_bdd.choose hA_bdd.choose_spec).toLp A)

/-- Almost everywhere on `(a, b)`, `clmMulLpTopL hA_meas hA_bdd v` evaluates to `A t (v t)`. -/
theorem coeFn_clmMulLpTopL (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
    (hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K)
    (v : Lp E ⊤ (volume.restrict (Ioo a b))) :
    clmMulLpTopL hA_meas hA_bdd v =ᵐ[volume.restrict (Ioo a b)] fun t ↦ A t (v t) := by
  let hA_lp := memLp_top_of_bound hA_meas hA_bdd.choose hA_bdd.choose_spec
  filter_upwards [(ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder (r := ⊤) (hA_lp.toLp A) v,
    hA_lp.coeFn_toLp] with t hhold htoLp
  simpa only [clmMulLpTopL, ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.id_apply,
    htoLp] using hhold

/-- Operator norm bound for `clmMulLpTopL` from any nonnegative essential bound `K`. -/
theorem norm_clmMulLpTopL_le (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
    (hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K) :
    ‖clmMulLpTopL hA_meas hA_bdd‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK₀ fun v ↦
    Lp.norm_le_of_ae_bound_top (mul_nonneg hK₀ (norm_nonneg v)) ?_
  filter_upwards [coeFn_clmMulLpTopL hA_meas hA_bdd v, hK, Lp.ae_norm_le_norm_top v]
    with t hmul hAt hvt
  rw [hmul]; exact ((A t).le_opNorm (v t)).trans (mul_le_mul hAt hvt (norm_nonneg _) hK₀)

end OperatorMul

section ForwardIso

variable {a b : ℝ} {ι : Type*} [Fintype ι]
  {A : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}

local instance instIsFiniteMeasureForwardIsoIoo : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

private lemma memLp_clm_apply_continuousOn
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
    {K : ℝ} (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K)
    {x : ℝ → EuclideanSpace ℝ ι} (hx : ContinuousOn x (Icc a b)) :
    MemLp (fun s ↦ A s (x s)) ⊤ (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  let idCLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  refine memLp_top_of_bound (idCLM.aestronglyMeasurable_comp₂ hA_meas
    ((hx.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
    (max K 0 * max C 0) ?_
  filter_upwards [hK, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
  exact ((A s).le_opNorm (x s)).trans <| mul_le_mul (hs.trans (le_max_left _ _))
    ((hC s (Ioo_subset_Icc_self hs_mem)).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

variable (hab : a < b)
  (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
  (hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K)

/-- Forward linear Carathéodory IVP operator `u ↦ (A u - u', u(a))`. -/
def forwardLinIVPL : W1InfVec a b ι →L[ℝ]
    Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)) × EuclideanSpace ℝ ι :=
  (((clmMulLpTopL hA_meas hA_bdd).comp (vecValueLpL a b ι) - vecDerivLpL a b ι)).prod
    (vecEvalLeftL hab ι)

theorem forwardLinIVPL_def : forwardLinIVPL hab hA_meas hA_bdd =
    (((clmMulLpTopL hA_meas hA_bdd).comp (vecValueLpL a b ι) - vecDerivLpL a b ι)).prod
      (vecEvalLeftL hab ι) := rfl

@[simp, grind =]
theorem forwardLinIVPL_apply (u : W1InfVec a b ι) :
    forwardLinIVPL hab hA_meas hA_bdd u =
      (clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u) - vecDerivLpL a b ι u,
        vecEvalLeftL hab ι u) := rfl

/-- Almost-everywhere formula for the differential component of `forwardLinIVPL`. -/
theorem coeFn_fst_forwardLinIVPL (u : W1InfVec a b ι) :
    (forwardLinIVPL hab hA_meas hA_bdd u).1 =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ A t (vecValueLpL a b ι u t) - vecDerivLpL a b ι u t := by
  rw [forwardLinIVPL_apply]
  filter_upwards [Lp.coeFn_sub (clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u))
      (vecDerivLpL a b ι u),
    coeFn_clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u)] with t hsub hmul
  rw [hsub, Pi.sub_apply, hmul]

/-- **Bijectivity of the forward linear Carathéodory IVP operator on
$W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem bijective_forwardLinIVPL : Function.Bijective (forwardLinIVPL hab hA_meas hA_bdd) := by
  obtain ⟨K, hK⟩ := hA_bdd
  have hA_int : IntegrableOn A (Icc a b) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact (memLp_top_of_bound hA_meas K hK).integrable le_top
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    rw [forwardLinIVPL_apply, Prod.mk_eq_zero, sub_eq_zero] at hu
    rcases hu with ⟨hderiv_eq, hleft⟩
    let x : ℝ → EuclideanSpace ℝ ι := fun t ↦ vecIntervalRepL hab ι u (projIcc a b hab.le t)
    have hx_cont : ContinuousOn x (Icc a b) :=
      ((vecIntervalRepL hab ι u).continuous.comp continuous_projIcc).continuousOn
    have hae_Icc : vecDerivLpL a b ι u =ᵐ[volume.restrict (Icc a b)] fun s ↦ A s (x s) := by
      rw [← restrict_Ioo_eq_restrict_Icc, ← hderiv_eq]
      filter_upwards [coeFn_clmMulLpTopL hA_meas ⟨K, hK⟩ (vecValueLpL a b ι u),
        vecValueLpL_ae_eq_vecIntervalRepL hab u] with s hmul hval
      rw [hmul, hval]
    have hx_picard : ∀ t ∈ Icc a b, x t = ODE.picard (fun s y ↦ A s y + 0) a 0 x t := fun t ht ↦ by
      have hftc := vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL hab u
        ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
      have hleft' : vecEvalAtL hab ι ⟨a, left_mem_Icc.2 hab.le⟩ u = 0 := hleft
      rw [vecEvalAtL_apply, hleft', sub_zero] at hftc
      have hae_sub : vecDerivLpL a b ι u =ᵐ[volume.restrict (uIoc a t)] fun s ↦ A s (x s) + 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc_of_mem (left_mem_Icc.2 hab.le) ht)) hae_Icc]
          with s hs
        rw [hs, add_zero]
      simp only [x, projIcc_of_mem hab.le ht, hftc, ODE.picard_apply, zero_add]
      exact intervalIntegral.integral_congr_ae_restrict hae_sub
    have heq := TauCeti.eqOn_of_forall_mem_Icc_eq_picard (x₂ := (0 : ℝ → EuclideanSpace ℝ ι))
      (left_mem_Icc.2 hab.le) hA_int integrableOn_zero hx_cont continuousOn_const hx_picard
      (fun _ _ ↦ by simp [ODE.picard_apply])
    refine vecIntervalRepL_injective hab (ContinuousMap.ext fun t ↦ ?_)
    have ht0 : x t.val = 0 := heq t.property
    dsimp only [x] at ht0
    rw [projIcc_of_mem hab.le t.property] at ht0; rw [ht0, map_zero, zero_apply]
  · rintro ⟨r, r₀⟩
    have hF : IntegrableOn (fun s ↦ -r s) (Icc a b) volume := by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
      exact ((Lp.memLp r).integrable le_top).neg
    obtain ⟨x, hx_cont, hx_pic⟩ :=
      TauCeti.exists_continuousOn_forall_mem_Icc_eq_picard (left_mem_Icc.2 hab.le) hA_int hF r₀
    have hg_lp : MemLp (fun s ↦ A s (x s) - r s) ⊤ (volume.restrict (Ioo a b)) :=
      (memLp_clm_apply_continuousOn hA_meas hK hx_cont).sub (Lp.memLp r)
    have hx_int : ∀ t ∈ Icc a b, x t = r₀ + ∫ s in a..t, (A s (x s) - r s) := fun t ht ↦ by
      simpa only [ODE.picard_apply, sub_eq_add_neg] using hx_pic t ht
    obtain ⟨u, hrep, hval, hgrad, -⟩ := exists_w1InfVec_of_picard hab hg_lp hx_int
    refine ⟨u, Prod.ext (Lp.ext ?_) ?_⟩
    · filter_upwards [Lp.coeFn_sub (clmMulLpTopL hA_meas ⟨K, hK⟩ (vecValueLpL a b ι u))
          (vecDerivLpL a b ι u),
        coeFn_clmMulLpTopL hA_meas ⟨K, hK⟩ (vecValueLpL a b ι u), hval, hgrad]
        with t hsub hmul hv hd
      rw [forwardLinIVPL_apply, hsub, Pi.sub_apply, hmul, hv, hd, sub_sub_cancel]
    · rw [forwardLinIVPL_apply, vecEvalLeftL_apply, hrep ⟨a, left_mem_Icc.2 hab.le⟩,
        hx_int a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same, add_zero]

/-- **Banach isomorphism for the forward linear Carathéodory IVP operator** via Banach's open
mapping theorem (`ContinuousLinearEquiv.ofBijective`). -/
def forwardLinIVPEquiv : W1InfVec a b ι ≃L[ℝ]
    Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)) × EuclideanSpace ℝ ι :=
  ContinuousLinearEquiv.ofBijective (forwardLinIVPL hab hA_meas hA_bdd)
    (LinearMap.ker_eq_bot.2 (bijective_forwardLinIVPL hab hA_meas hA_bdd).1)
    (LinearMap.range_eq_top.2 (bijective_forwardLinIVPL hab hA_meas hA_bdd).2)

@[simp, grind =]
theorem forwardLinIVPEquiv_apply (u : W1InfVec a b ι) :
    forwardLinIVPEquiv hab hA_meas hA_bdd u = forwardLinIVPL hab hA_meas hA_bdd u := rfl

theorem toContinuousLinearMap_forwardLinIVPEquiv :
    (forwardLinIVPEquiv hab hA_meas hA_bdd).toContinuousLinearMap =
      forwardLinIVPL hab hA_meas hA_bdd :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp, grind =]
theorem vecIntervalRepL_forwardLinIVPEquiv_symm_left
    (r : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (r₀ : EuclideanSpace ℝ ι) :
    vecIntervalRepL hab ι ((forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀))
      ⟨a, left_mem_Icc.2 hab.le⟩ = r₀ := by
  simpa only [forwardLinIVPEquiv_apply, forwardLinIVPL_apply, vecEvalLeftL_apply] using
    congrArg Prod.snd ((forwardLinIVPEquiv hab hA_meas hA_bdd).apply_symm_apply (r, r₀))

/-- Left-endpoint trace of `(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)`. -/
@[grind =]
theorem vecEvalLeftL_forwardLinIVPEquiv_symm
    (r : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (r₀ : EuclideanSpace ℝ ι) :
    vecEvalLeftL hab ι ((forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)) = r₀ := by simp

/-- Exact $L^\infty$ derivative equation for
`(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)`. -/
theorem vecDerivLpL_forwardLinIVPEquiv_symm
    (r : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (r₀ : EuclideanSpace ℝ ι) :
    vecDerivLpL a b ι ((forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)) =
      clmMulLpTopL hA_meas hA_bdd
        (vecValueLpL a b ι ((forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀))) - r := by
  let u := (forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)
  have h : clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u) - vecDerivLpL a b ι u = r := by
    simpa only [forwardLinIVPEquiv_apply, forwardLinIVPL_apply] using
      congrArg Prod.fst ((forwardLinIVPEquiv hab hA_meas hA_bdd).apply_symm_apply (r, r₀))
  exact (sub_sub_self (clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u))
    (vecDerivLpL a b ι u)).symm.trans (congrArg _ h)

/-- Almost-everywhere differential equation satisfied by
`(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)`. -/
theorem coeFn_vecDerivLpL_forwardLinIVPEquiv_symm
    (r : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (r₀ : EuclideanSpace ℝ ι) :
    vecDerivLpL a b ι ((forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀))
      =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ A t (vecValueLpL a b ι ((forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)) t) -
        r t := by
  let u := (forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)
  have heq : vecDerivLpL a b ι u = clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u) - r :=
    vecDerivLpL_forwardLinIVPEquiv_symm hab hA_meas hA_bdd r r₀
  rw [heq]
  filter_upwards [Lp.coeFn_sub (clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u)) r,
    coeFn_clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u)] with t hsub hmul
  rw [hsub, Pi.sub_apply, hmul]

/-- Necessary and sufficient condition for
`u = (forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀)`. -/
theorem eq_forwardLinIVPEquiv_symm_iff {u : W1InfVec a b ι}
    {r : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))} {r₀ : EuclideanSpace ℝ ι} :
    u = (forwardLinIVPEquiv hab hA_meas hA_bdd).symm (r, r₀) ↔
      (vecDerivLpL a b ι u =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ A t (vecValueLpL a b ι u t) - r t) ∧
      vecEvalLeftL hab ι u = r₀ := by
  rw [(forwardLinIVPEquiv hab hA_meas hA_bdd).eq_symm_apply, forwardLinIVPEquiv_apply,
    forwardLinIVPL_apply, Prod.ext_iff]
  refine and_congr_left fun _ ↦ ?_
  rw [Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, Lp.coeFn_sub (clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u))
        (vecDerivLpL a b ι u),
      coeFn_clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u)] with t ht hsub hmul
    rw [hsub, Pi.sub_apply, hmul] at ht; rw [← ht, sub_sub_self]
  · filter_upwards [h, Lp.coeFn_sub (clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u))
        (vecDerivLpL a b ι u),
      coeFn_clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι u)] with t ht hsub hmul
    rw [hsub, Pi.sub_apply, hmul, ht, sub_sub_cancel]

/-- Left-endpoint trace of `-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)` vanishes. -/
@[grind =]
theorem vecEvalLeftL_neg_forwardLinIVPEquiv_symm_zero
    (src : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) :
    vecEvalLeftL hab ι (-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)) = 0 := by simp

/-- Exact $L^\infty$ derivative equation for the linearized sensitivity trajectory
`-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)`. -/
theorem vecDerivLpL_neg_forwardLinIVPEquiv_symm_zero
    (src : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) :
    vecDerivLpL a b ι (-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)) =
      clmMulLpTopL hA_meas hA_bdd
        (vecValueLpL a b ι (-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0))) + src := by
  rw [map_neg, vecDerivLpL_forwardLinIVPEquiv_symm, map_neg, map_neg]; abel

/-- Almost-everywhere differential equation `δx' = A δx + src` satisfied by
`δx = -(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)`. -/
theorem coeFn_vecDerivLpL_neg_forwardLinIVPEquiv_symm_zero
    (src : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) :
    vecDerivLpL a b ι (-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0))
      =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ A t
        (vecValueLpL a b ι (-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)) t) +
        src t := by
  let δx := -(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)
  have heq : vecDerivLpL a b ι δx = clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι δx) + src :=
    vecDerivLpL_neg_forwardLinIVPEquiv_symm_zero hab hA_meas hA_bdd src
  rw [heq]
  filter_upwards [Lp.coeFn_add (clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι δx)) src,
    coeFn_clmMulLpTopL hA_meas hA_bdd (vecValueLpL a b ι δx)] with t hadd hmul
  rw [hadd, Pi.add_apply, hmul]

/-- Characterization of `δx = -(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)` as the unique
trajectory in $W^{1,\infty}((a, b); \mathbb{R}^\iota)$ solving `δx' = A δx + src` a.e. on `(a, b)`
with `δx(a) = 0`. -/
theorem eq_neg_forwardLinIVPEquiv_symm_zero_iff {δx : W1InfVec a b ι}
    {src : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))} :
    δx = -(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0) ↔
      (vecDerivLpL a b ι δx =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ A t (vecValueLpL a b ι δx t) + src t) ∧
      vecEvalLeftL hab ι δx = 0 := by
  have hneg : -(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0) =
      (forwardLinIVPEquiv hab hA_meas hA_bdd).symm (-src, 0) := by
    rw [← map_neg]; congr 1; ext <;> simp
  rw [hneg, eq_forwardLinIVPEquiv_symm_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (filter_upwards [h, Lp.coeFn_neg src] with t ht hns;
      rw [ht, hns, Pi.neg_apply, sub_neg_eq_add])

end ForwardIso

end ForwardLinearIVP

/-! ### 4. Backward adjoint linear TVP in $W^{1,\infty}$ and adjoint sensitivity pairing -/

section BackwardAdjoint

variable {a b : ℝ} {ι : Type*} [Fintype ι]
  {A : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}

local instance instIsFiniteMeasureBackwardAdjointIoo :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

/-- **Global existence and uniqueness of the backward adjoint linear TVP in
$W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem existsUnique_w1InfVec_backwardAdjoint (hab : a < b)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
    (hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K)
    (q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)))
    (lam_f : EuclideanSpace ℝ ι) :
    ∃! lam : W1InfVec a b ι,
      (-vecDerivLpL a b ι lam =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (A t).adjoint (vecValueLpL a b ι lam t) + q_rhs t) ∧
      vecEvalRightL hab ι lam = lam_f := by
  obtain ⟨K, hK⟩ := hA_bdd
  have hAdj_meas : AEStronglyMeasurable (fun t ↦ -(A t).adjoint) (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA_meas).neg
  have hAdj_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖-(A t).adjoint‖ ≤ K :=
    hK.mono fun _ ht ↦ by simpa only [norm_neg, LinearIsometryEquiv.norm_map] using ht
  have hAdj_int : IntegrableOn (fun t ↦ -(A t).adjoint) (Icc a b) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact (memLp_top_of_bound hAdj_meas K hAdj_bdd).integrable le_top
  have hq_int : IntegrableOn (fun t ↦ -q_rhs t) (Icc a b) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact ((Lp.memLp q_rhs).integrable le_top).neg
  obtain ⟨p, hp_cont, hp_pic⟩ := TauCeti.exists_continuousOn_forall_mem_Icc_eq_picard
    (right_mem_Icc.2 hab.le) hAdj_int hq_int lam_f
  have hpb : p b = lam_f := by
    simpa only [ODE.picard_apply, intervalIntegral.integral_same, add_zero] using
      hp_pic b (right_mem_Icc.2 hab.le)
  have hg_lp : MemLp (fun t ↦ -(A t).adjoint (p t) - q_rhs t) ⊤ (volume.restrict (Ioo a b)) :=
    ((memLp_clm_apply_continuousOn
      (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA_meas)
      (hK.mono fun _ ht ↦ by rwa [LinearIsometryEquiv.norm_map]) hp_cont).neg).sub (Lp.memLp q_rhs)
  have hp_fwd : ∀ t ∈ Icc a b, p t = p a + ∫ s in a..t, (-(A s).adjoint (p s) - q_rhs s) :=
    fun t ht ↦ by
      have hpa := hp_pic a (left_mem_Icc.2 hab.le)
      have hpt := hp_pic t ht
      simp only [ODE.picard_apply, neg_apply, ← sub_eq_add_neg] at hpa hpt
      have h1 := intervalIntegrable_of_memLp_Ioo hg_lp (right_mem_Icc.2 hab.le)
        (left_mem_Icc.2 hab.le)
      have h2 := intervalIntegrable_of_memLp_Ioo hg_lp (left_mem_Icc.2 hab.le) ht
      rw [hpa, add_assoc, intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hpt]
  obtain ⟨lam, hrep, hval, hgrad, huniq_rep⟩ := exists_w1InfVec_of_picard hab hg_lp hp_fwd
  have hlam_ode : -vecDerivLpL a b ι lam =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (A t).adjoint (vecValueLpL a b ι lam t) + q_rhs t := by
    filter_upwards [Lp.coeFn_neg (vecDerivLpL a b ι lam), hgrad, hval] with t hneg hg hv
    rw [hneg, Pi.neg_apply, hg, hv]; abel
  refine ⟨lam, ⟨hlam_ode, by rw [vecEvalRightL_apply, hrep ⟨b, right_mem_Icc.2 hab.le⟩, hpb]⟩, ?_⟩
  rintro w ⟨hw_ode, hwb⟩
  let q_curve : ℝ → EuclideanSpace ℝ ι := fun t ↦ vecIntervalRepL hab ι w (projIcc a b hab.le t)
  have hw_deriv_Icc : vecDerivLpL a b ι w =ᵐ[volume.restrict (Icc a b)]
      fun s ↦ -((A s).adjoint (q_curve s) + q_rhs s) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [Lp.coeFn_neg (vecDerivLpL a b ι w), hw_ode,
      vecValueLpL_ae_eq_vecIntervalRepL hab w] with s hneg hode hvw
    rw [hneg, Pi.neg_apply, hvw] at hode; rw [← neg_neg (vecDerivLpL a b ι w s), hode]
  have hq_pic : ∀ t ∈ Icc a b,
      q_curve t = ODE.picard (fun s y ↦ -(A s).adjoint y + -q_rhs s) b lam_f q_curve t :=
    fun t ht ↦ by
      have hftc := vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL hab w
        ⟨b, right_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
      have hwb' : vecEvalAtL hab ι ⟨b, right_mem_Icc.2 hab.le⟩ w = lam_f := hwb
      rw [hwb', vecEvalAtL_apply] at hftc
      have hae_sub := ae_restrict_of_ae_restrict_of_subset
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc_of_mem (right_mem_Icc.2 hab.le) ht)) hw_deriv_Icc
      have hqt : q_curve t = vecIntervalRepL hab ι w ⟨t, ht⟩ := by
        simp [q_curve, projIcc_of_mem hab.le ht]
      rw [hqt, ODE.picard_apply, ← sub_add_cancel (vecIntervalRepL hab ι w ⟨t, ht⟩) lam_f, hftc,
        add_comm]
      congr 1
      refine intervalIntegral.integral_congr_ae_restrict (hae_sub.mono fun s hs ↦ ?_)
      simp only [hs, neg_add]
  have heq := TauCeti.eqOn_of_forall_mem_Icc_eq_picard (right_mem_Icc.2 hab.le) hAdj_int hq_int
    ((vecIntervalRepL hab ι w).continuous.comp continuous_projIcc).continuousOn hp_cont
    hq_pic hp_pic
  exact huniq_rep w fun t ↦ by
    simpa only [Function.comp_apply, projIcc_of_mem hab.le t.property] using heq t.property

/-- The unique solution in $W^{1,\infty}((a, b); \mathbb{R}^\iota)$ of `-lam' = A* lam + q_rhs` a.e.
on `(a, b)` with `lam(b) = lam_f`. -/
def backwardAdjointSol (hab : a < b)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
    (hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K)
    (q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)))
    (lam_f : EuclideanSpace ℝ ι) : W1InfVec a b ι :=
  (existsUnique_w1InfVec_backwardAdjoint hab hA_meas hA_bdd q_rhs lam_f).choose

variable (hab : a < b)
  (hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
  (hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ K)

/-- Defining specification of `backwardAdjointSol`. -/
theorem backwardAdjointSol_spec (q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)))
    (lam_f : EuclideanSpace ℝ ι) :
    (-vecDerivLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f)
        =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (A t).adjoint
        (vecValueLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f) t) + q_rhs t) ∧
    vecEvalRightL hab ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f) = lam_f :=
  (existsUnique_w1InfVec_backwardAdjoint hab hA_meas hA_bdd q_rhs lam_f).choose_spec.1

/-- Negated derivative equation for `backwardAdjointSol`. -/
theorem neg_vecDerivLpL_backwardAdjointSol_ae_eq
    (q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (lam_f : EuclideanSpace ℝ ι) :
    -vecDerivLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f)
      =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (A t).adjoint
        (vecValueLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f) t) + q_rhs t :=
  (backwardAdjointSol_spec hab hA_meas hA_bdd q_rhs lam_f).1

/-- Pointwise a.e. formula for `vecDerivLpL` of `backwardAdjointSol`. -/
theorem vecDerivLpL_backwardAdjointSol_ae_eq
    (q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (lam_f : EuclideanSpace ℝ ι) :
    vecDerivLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f)
      =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ -(A t).adjoint
        (vecValueLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f) t) - q_rhs t := by
  let lam := backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f
  filter_upwards [Lp.coeFn_neg (vecDerivLpL a b ι lam),
    neg_vecDerivLpL_backwardAdjointSol_ae_eq hab hA_meas hA_bdd q_rhs lam_f] with t hneg hode
  change (-vecDerivLpL a b ι lam) t =
    (A t).adjoint (vecValueLpL a b ι lam t) + q_rhs t at hode
  rw [hneg, Pi.neg_apply] at hode; rw [← neg_neg (vecDerivLpL a b ι lam t), hode]; abel

@[simp, grind =]
theorem vecIntervalRepL_backwardAdjointSol_right
    (q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (lam_f : EuclideanSpace ℝ ι) :
    vecIntervalRepL hab ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f)
      ⟨b, right_mem_Icc.2 hab.le⟩ = lam_f :=
  (backwardAdjointSol_spec hab hA_meas hA_bdd q_rhs lam_f).2

/-- Right-endpoint trace of `backwardAdjointSol`. -/
@[grind =]
theorem vecEvalRightL_backwardAdjointSol
    (q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))) (lam_f : EuclideanSpace ℝ ι) :
    vecEvalRightL hab ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f) = lam_f :=
  (backwardAdjointSol_spec hab hA_meas hA_bdd q_rhs lam_f).2

/-- Uniqueness of `backwardAdjointSol`. -/
theorem backwardAdjointSol_unique {q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))}
    {lam_f : EuclideanSpace ℝ ι} {w : W1InfVec a b ι}
    (hw_ode : -vecDerivLpL a b ι w =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (A t).adjoint (vecValueLpL a b ι w t) + q_rhs t)
    (hw_b : vecEvalRightL hab ι w = lam_f) :
    w = backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f :=
  (existsUnique_w1InfVec_backwardAdjoint hab hA_meas hA_bdd q_rhs lam_f).choose_spec.2 w
    ⟨hw_ode, hw_b⟩

/-- Equivalence characterization of `backwardAdjointSol`. -/
theorem eq_backwardAdjointSol_iff {q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))}
    {lam_f : EuclideanSpace ℝ ι} {w : W1InfVec a b ι} :
    w = backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f ↔
      (-vecDerivLpL a b ι w =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (A t).adjoint (vecValueLpL a b ι w t) + q_rhs t) ∧
      vecEvalRightL hab ι w = lam_f :=
  ⟨fun h ↦ h ▸ backwardAdjointSol_spec hab hA_meas hA_bdd q_rhs lam_f,
    fun ⟨h1, h2⟩ ↦ backwardAdjointSol_unique hab hA_meas hA_bdd h1 h2⟩

/-- **Adjoint Sensitivity Pairing Identity in $W^{1,\infty}((a, b); \mathbb{R}^\iota)$.** -/
theorem adjoint_sensitivity_pairing
    {src q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b))}
    {lam_f : EuclideanSpace ℝ ι} {δx : W1InfVec a b ι}
    (hδx_ode : vecDerivLpL a b ι δx =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ A t (vecValueLpL a b ι δx t) + src t)
    (hδx_a : vecEvalLeftL hab ι δx = 0) :
    ⟪lam_f, vecEvalRightL hab ι δx⟫_ℝ +
        ∫ t in a..b, ⟪q_rhs t, vecValueLpL a b ι δx t⟫_ℝ =
      ∫ t in a..b,
        ⟪vecValueLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f) t, src t⟫_ℝ := by
  set lam := backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f
  have hibp := integral_inner_vecDerivLpL_add_inner_vecDerivLpL hab lam δx
  rw [vecEvalRightL_backwardAdjointSol, hδx_a, inner_zero_right, sub_zero] at hibp
  have hae_uIoc : (fun t ↦ ⟪vecDerivLpL a b ι lam t, vecValueLpL a b ι δx t⟫_ℝ +
        ⟪vecValueLpL a b ι lam t, vecDerivLpL a b ι δx t⟫_ℝ) =ᵐ[volume.restrict (uIoc a b)]
      fun t ↦ ⟪vecValueLpL a b ι lam t, src t⟫_ℝ - ⟪q_rhs t, vecValueLpL a b ι δx t⟫_ℝ := by
    rw [uIoc_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [vecDerivLpL_backwardAdjointSol_ae_eq hab hA_meas hA_bdd q_rhs lam_f,
      hδx_ode] with t hlam hdx
    rw [hlam, hdx, inner_sub_left, inner_neg_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [intervalIntegral.integral_congr_ae_restrict hae_uIoc,
    intervalIntegral.integral_sub (intervalIntegrable_inner_lpTop hab.le _ _)
      (intervalIntegrable_inner_lpTop hab.le _ _)] at hibp
  linarith

/-- Unconditional adjoint sensitivity pairing for
`δx = -(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)`. -/
theorem adjoint_sensitivity_pairing_forwardLinIVPEquiv_symm
    (src q_rhs : Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo a b)))
    (lam_f : EuclideanSpace ℝ ι) :
    ⟪lam_f, vecEvalRightL hab ι (-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0))⟫_ℝ +
        ∫ t in a..b,
          ⟪q_rhs t,
            vecValueLpL a b ι (-(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)) t⟫_ℝ =
      ∫ t in a..b,
        ⟪vecValueLpL a b ι (backwardAdjointSol hab hA_meas hA_bdd q_rhs lam_f) t, src t⟫_ℝ :=
  adjoint_sensitivity_pairing hab hA_meas hA_bdd
    (coeFn_vecDerivLpL_neg_forwardLinIVPEquiv_symm_zero hab hA_meas hA_bdd src)
    (vecEvalLeftL_neg_forwardLinIVPEquiv_symm_zero hab hA_meas hA_bdd src)

end BackwardAdjoint

/-! ### 5. Non-vacuity witnesses on `Fin 2` and `(0, 1)` -/

section Witnesses

local instance instIsFiniteMeasureSobolevUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Nilpotent upper-triangular shear operator `(x₀, x₁) ↦ (x₁, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def nilpotentShearCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then EuclideanSpace.proj 1 else 0)

@[simp, grind =]
theorem nilpotentShearCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nilpotentShearCLM x 0 = x 1 := rfl

@[simp, grind =]
theorem nilpotentShearCLM_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    nilpotentShearCLM x 1 = 0 := rfl

/-- The Euclidean adjoint of `nilpotentShearCLM` sends `(y₀, y₁)` to `(0, y₀)`. -/
theorem adjoint_nilpotentShearCLM_apply (y : EuclideanSpace ℝ (Fin 2)) :
    nilpotentShearCLM.adjoint y = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else y 0 := by
  apply ext_inner_right ℝ; intro x
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

/-- **Concrete `[Nontrivial]` sensitivity witness on `Fin 2` and `(0, 1)`.** -/
theorem nilpotentShear_sensitivity_witness :
    let hab : (0 : ℝ) < 1 := by norm_num
    let A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ nilpotentShearCLM
    let hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo (0 : ℝ) 1)) :=
      aestronglyMeasurable_const
    let hA_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ‖A t‖ ≤ K :=
      ⟨‖nilpotentShearCLM‖, Eventually.of_forall fun _ ↦ le_rfl⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let src : Lp (EuclideanSpace ℝ (Fin 2)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
      Lp.const ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) e₁
    let δx := -(forwardLinIVPEquiv hab hA_meas hA_bdd).symm (src, 0)
    let lam := backwardAdjointSol hab hA_meas hA_bdd src e₀
    vecEvalRightL hab (Fin 2) δx = WithLp.toLp 2 ![1 / 2, 1] ∧
    vecEvalLeftL hab (Fin 2) lam = WithLp.toLp 2 ![1, 2] ∧
    ⟪e₀, vecEvalRightL hab (Fin 2) δx⟫_ℝ +
        (∫ t in (0 : ℝ)..1, ⟪src t, vecValueLpL 0 1 (Fin 2) δx t⟫_ℝ) = 1 ∧
    (∫ t in (0 : ℝ)..1, ⟪vecValueLpL 0 1 (Fin 2) lam t, src t⟫_ℝ) = 1 := by
  intro hab A hA_meas hA_bdd e₁ e₀ src δx lam
  let x_curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t ^ 2 / 2, t]
  let g_x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 1]
  have hgx_lp : MemLp g_x ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_eval_piLp fun i ↦ ?_; fin_cases i
    · refine memLp_top_of_bound measurable_id.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change ‖t‖ ≤ 1; rw [Real.norm_of_nonneg ht.1.le]; exact ht.2.le
    · exact memLp_const (1 : ℝ)
  have hx_pic : ∀ t ∈ Icc (0 : ℝ) 1, x_curve t = 0 + ∫ s in (0 : ℝ)..t, g_x s := fun t ht ↦ by
    have hint := intervalIntegrable_of_memLp_Ioo hgx_lp (left_mem_Icc.2 hab.le) ht
    refine PiLp.ext fun i ↦ ?_; fin_cases i
    · change t ^ 2 / 2 = 0 + EuclideanSpace.proj 0 (∫ s in (0 : ℝ)..t, g_x s)
      rw [← (EuclideanSpace.proj 0).intervalIntegral_comp_comm hint]
      simp only [EuclideanSpace.coe_proj, g_x, Matrix.cons_val_zero, zero_add]
      rw [integral_id]; ring
    · change t = 0 + EuclideanSpace.proj 1 (∫ s in (0 : ℝ)..t, g_x s)
      rw [← (EuclideanSpace.proj 1).intervalIntegral_comp_comm hint]
      simp only [EuclideanSpace.coe_proj, g_x, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, zero_add]
  obtain ⟨u_x, hux_rep, hux_val, hux_grad, -⟩ := exists_w1InfVec_of_picard hab hgx_lp hx_pic
  have hux_eq : u_x = δx := by
    rw [eq_neg_forwardLinIVPEquiv_symm_zero_iff]; refine ⟨?_, ?_⟩
    · filter_upwards [hux_grad, hux_val,
        Lp.coeFn_const ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) e₁] with t hg hv hsrc
      refine PiLp.ext fun i ↦ ?_; rw [hg, PiLp.add_apply, hv, hsrc]
      fin_cases i <;> simp [A, x_curve, g_x, e₁]
    · rw [vecEvalLeftL_apply, hux_rep ⟨0, left_mem_Icc.2 hab.le⟩]
      exact PiLp.ext fun i ↦ by fin_cases i <;> simp [x_curve]
  have hδx_b : vecEvalRightL hab (Fin 2) δx = WithLp.toLp 2 ![1 / 2, 1] := by
    rw [← hux_eq, vecEvalRightL_apply, hux_rep ⟨1, right_mem_Icc.2 hab.le⟩]
    exact PiLp.ext fun i ↦ by fin_cases i <;> norm_num [x_curve]
  let p_curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1, 2 * (1 - t)]
  let g_p : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, -2]
  have hgp_lp : MemLp g_p ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := memLp_const _
  have hp_pic : ∀ t ∈ Icc (0 : ℝ) 1,
      p_curve t = WithLp.toLp 2 ![1, 2] + ∫ s in (0 : ℝ)..t, g_p s := fun t ht ↦ by
    have hint := intervalIntegrable_of_memLp_Ioo hgp_lp (left_mem_Icc.2 hab.le) ht
    refine PiLp.ext fun i ↦ ?_; fin_cases i
    · change (1 : ℝ) = 1 + EuclideanSpace.proj 0 (∫ s in (0 : ℝ)..t, g_p s)
      rw [← (EuclideanSpace.proj 0).intervalIntegral_comp_comm hint]; simp [g_p]
    · change 2 * (1 - t) = 2 + EuclideanSpace.proj 1 (∫ s in (0 : ℝ)..t, g_p s)
      rw [← (EuclideanSpace.proj 1).intervalIntegral_comp_comm hint]
      simp only [EuclideanSpace.coe_proj, g_p, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  obtain ⟨u_p, hup_rep, hup_val, hup_grad, -⟩ := exists_w1InfVec_of_picard hab hgp_lp hp_pic
  have hup_eq : u_p = lam := by
    apply backwardAdjointSol_unique hab hA_meas hA_bdd
    · filter_upwards [Lp.coeFn_neg (vecDerivLpL 0 1 (Fin 2) u_p), hup_grad, hup_val,
        Lp.coeFn_const ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) e₁] with t hneg hg hv hsrc
      refine PiLp.ext fun i ↦ ?_
      rw [hneg, Pi.neg_apply, hg, PiLp.neg_apply, PiLp.add_apply, hv, hsrc]
      fin_cases i <;> simp [A, adjoint_nilpotentShearCLM_apply, p_curve, g_p, e₁]; ring
    · rw [vecEvalRightL_apply, hup_rep ⟨1, right_mem_Icc.2 hab.le⟩]
      exact PiLp.ext fun i ↦ by fin_cases i <;> simp [p_curve, e₀]
  have hlam_a : vecEvalLeftL hab (Fin 2) lam = WithLp.toLp 2 ![1, 2] := by
    rw [← hup_eq, vecEvalLeftL_apply, hup_rep ⟨0, left_mem_Icc.2 hab.le⟩]
    exact PiLp.ext fun i ↦ by fin_cases i <;> norm_num [p_curve]
  have hrhs : (∫ t in (0 : ℝ)..1, ⟪vecValueLpL 0 1 (Fin 2) lam t, src t⟫_ℝ) = 1 := by
    have hae : (fun t ↦ ⟪vecValueLpL 0 1 (Fin 2) lam t, src t⟫_ℝ)
        =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] fun t ↦ 2 * (1 - t) := by
      rw [uIoc_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [hup_eq ▸ hup_val,
        Lp.coeFn_const ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) e₁] with t hv hsrc
      rw [hv, hsrc, PiLp.inner_apply, Fin.sum_univ_two]; simp [p_curve, e₁]
    rw [intervalIntegral.integral_congr_ae_restrict hae,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ 2 * s - s ^ 2)
        (fun t _ ↦ (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_pow 2 t)).congr_deriv
          (by ring))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  exact ⟨hδx_b, hlam_a,
    (adjoint_sensitivity_pairing_forwardLinIVPEquiv_symm hab hA_meas hA_bdd src src e₀).trans hrhs,
    hrhs⟩

/-- Discontinuous measurable operator field `t ↦ 1_{(0, 1/2)}(t) • id` on
`EuclideanSpace ℝ (Fin 2)`. -/
def discIndicatorCLM (t : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) t

/-- `discIndicatorCLM` is not continuous on `[0, 1]` (jumping at `t = 1 / 2`). -/
theorem not_continuousOn_discIndicatorCLM : ¬ ContinuousOn discIndicatorCLM (Icc 0 1) := by
  intro hcont
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heval : ContinuousOn (fun t ↦ discIndicatorCLM t e₀ 0) (Icc 0 1) :=
    (EuclideanSpace.proj 0).continuous.comp_continuousOn <|
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) e₀).continuous.comp_continuousOn hcont
  have hseq_mem (n : ℕ) : (1 / 2 - 1 / ((n : ℝ) + 3)) ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [show 1 / ((n : ℝ) + 3) < 1 / 2 from
      one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])],
     by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 - 1 / ((n : ℝ) + 3))) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))))
  have hlim := (heval (1 / 2) (by norm_num)).tendsto.comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend <|
      Eventually.of_forall fun n ↦ ⟨(hseq_mem n).1.le, (hseq_mem n).2.le.trans (by norm_num)⟩
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (discIndicatorCLM (1 / 2) e₀ 0)) :=
    hlim.congr fun n ↦ by
      change discIndicatorCLM (1 / 2 - 1 / ((n : ℝ) + 3)) e₀ 0 = 1
      rw [discIndicatorCLM, indicator_of_mem (hseq_mem n)]; simp [e₀]
  have hval_half : discIndicatorCLM (1 / 2) e₀ 0 = 0 := by
    rw [discIndicatorCLM, indicator_of_notMem (by norm_num)]; rfl
  rw [hval_half] at hlim1
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim1)

/-- Despite its interior jump at `1 / 2`, `discIndicatorCLM` induces a bijective forward linear IVP
operator on $W^{1,\infty}((0, 1); \mathbb{R}^2)$. -/
theorem bijective_forwardLinIVPL_discIndicatorCLM :
    Function.Bijective
      (forwardLinIVPL (ι := Fin 2) (by norm_num : (0 : ℝ) < 1) (A := discIndicatorCLM)
        (aestronglyMeasurable_const.indicator measurableSet_Ioo)
        ⟨1, Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ Ioo (0 : ℝ) (1 / 2)
          · rw [discIndicatorCLM, indicator_of_mem ht]; exact ContinuousLinearMap.norm_id_le
          · rw [discIndicatorCLM, indicator_of_notMem ht, norm_zero]; exact zero_le_one⟩) :=
  bijective_forwardLinIVPL _ _ _

end Witnesses

end Sobolev
