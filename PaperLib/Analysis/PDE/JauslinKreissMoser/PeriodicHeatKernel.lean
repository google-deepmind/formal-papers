module

public import Mathlib.Algebra.Ring.Periodic
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Periodic Heat-Kernel Positivity Bounds and Spatial Derivative Shifts

Foundational periodic heat-kernel and Duhamel integral calculus (under standard Lean axioms) on
$\mathbb{R}$ for one-dimensional parabolic evolution:

1. **Two-sided periodic Gaussian convolution bounds**: `PDE.heatCauchyPotential_periodic_bounds`,
   proving explicit strictly positive upper and lower bounds in terms of $\int_0^1 g(z)\,dz$ for
   nonnegative continuous $1$-periodic data via unit-interval restriction and Fubini shift
   averaging.
2. **Spatial derivative commutation and smoothing**:
   `PDE.iteratedDeriv_heatCauchyPotential_periodic`,
   `PDE.continuousOn_iteratedDeriv_heatCauchyPotential`, `PDE.continuousOn_heatDuhamelPotential`,
   and `PDE.iteratedDeriv_heatDuhamelPotential_periodic`.

## Main declarations

* `PDE.heatCauchyPotential_periodic_bounds`.
* `PDE.iteratedDeriv_heatCauchyPotential_periodic`,
  `PDE.continuousOn_iteratedDeriv_heatCauchyPotential`.
* `PDE.continuousOn_heatDuhamelPotential`, `PDE.iteratedDeriv_heatDuhamelPotential_periodic`.

## References

* Quansen Jiu, Yuhan Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
  Constructive Example*, arXiv:2608.05677 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Convolution Interval NNReal

/-! ### Periodic boundedness and two-sided Gaussian convolution bounds -/

section PeriodicBounds

private lemma periodic_fract_eq {g : ℝ → ℝ} (hg : Function.Periodic g 1) (y : ℝ) :
    g (Int.fract y) = g y := by
  have h1 := hg.int_mul ⌊y⌋ (Int.fract y)
  rw [mul_one, Int.fract_add_floor] at h1
  exact h1.symm

private lemma periodic_exists_bound {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1) :
    ∃ M ≥ 0, ∀ y : ℝ, |g y| ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun y ↦ ?_⟩
  have hmem : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [← periodic_fract_eq hg_per y, ← Real.norm_eq_abs]
  exact (hB (Int.fract y) hmem).trans (le_max_left B 0)

private lemma periodic_slab_exists_bound {V : ℝ → ℝ → ℝ} (hV_cont : Continuous (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1) (a b : ℝ) :
    ∃ B ≥ 0, ∀ τ ∈ Icc a b, ∀ y : ℝ, |V τ y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hV_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun τ hτ y ↦ ?_⟩
  have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [← periodic_fract_eq (hV_per τ) y, ← Real.norm_eq_abs]
  exact (hB (τ, Int.fract y) ⟨hτ, hy⟩).trans (le_max_left B 0)

private lemma heatKernel_real_eq {T : ℝ} (hT : 0 < T) (z : ℝ) :
    TauCeti.heatKernel T z =
      (Real.sqrt (4 * Real.pi * T))⁻¹ * Real.exp (-z ^ 2 / (4 * T)) := by
  have hpos : 0 < 4 * Real.pi * T := by positivity
  rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]

private lemma heatKernel_shift_le {T : ℝ} (hT : 0 < T) (z : ℝ) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) :
    TauCeti.heatKernel T (z + w) ≤
      Real.sqrt 2 * Real.exp (1 / (4 * T)) * TauCeti.heatKernel (2 * T) z := by
  have h2T : 0 < 2 * T := by positivity
  rw [heatKernel_real_eq hT, heatKernel_real_eq h2T]
  have hpre : (Real.sqrt (4 * Real.pi * T))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * T)))⁻¹ := by
    have hpos : 0 < 4 * Real.pi * T := by positivity
    have hmul : 4 * Real.pi * (2 * T) = 2 * (4 * Real.pi * T) := by ring
    rw [hmul, Real.sqrt_mul zero_le_two, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
  have hw_sq : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  have hsq : z ^ 2 ≤ 2 * (z + w) ^ 2 + 2 := by
    have hnn : 0 ≤ (z + 2 * w) ^ 2 := sq_nonneg _
    nlinarith
  have hexp_arg : -(z + w) ^ 2 / (4 * T) ≤ 1 / (4 * T) + -z ^ 2 / (4 * (2 * T)) := by
    have h8T : 0 < 8 * T := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    have hdiv : -(z + w) ^ 2 / (4 * T) * (4 * T * (4 * (2 * T))) =
        -(z + w) ^ 2 * (8 * T) := by field_simp [hT.ne']; ring
    rw [hdiv]
    nlinarith
  have hexp_le : Real.exp (-(z + w) ^ 2 / (4 * T)) ≤
      Real.exp (1 / (4 * T)) * Real.exp (-z ^ 2 / (4 * (2 * T))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_arg
  rw [hpre]
  calc Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * T)))⁻¹ * Real.exp (-(z + w) ^ 2 / (4 * T))
      ≤ Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * T)))⁻¹ *
          (Real.exp (1 / (4 * T)) * Real.exp (-z ^ 2 / (4 * (2 * T)))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = Real.sqrt 2 * Real.exp (1 / (4 * T)) *
          ((Real.sqrt (4 * Real.pi * (2 * T)))⁻¹ * Real.exp (-z ^ 2 / (4 * (2 * T)))) := by ring

/-- **Two-sided periodic Gaussian convolution bounds:** for every positive time $T > 0$ and every
nonnegative continuous $1$-periodic initial profile $g : \mathbb{R} \to \mathbb{R}$, the Cauchy
heat potential `TauCeti.heatCauchyPotential g T` satisfies explicit strictly positive upper and
lower bounds proportional to $\int_0^1 g(z)\,dz$ uniformly in $y \in \mathbb{R}$. -/
theorem heatCauchyPotential_periodic_bounds {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) (hg_nn : ∀ y : ℝ, 0 ≤ g y) :
    ∀ y : ℝ,
      (Real.sqrt (4 * Real.pi * T))⁻¹ * Real.exp (-1 / (4 * T)) *
          (∫ z in (0 : ℝ)..1, g z) ≤ TauCeti.heatCauchyPotential g T y ∧
        TauCeti.heatCauchyPotential g T y ≤
          Real.sqrt 2 * Real.exp (1 / (4 * T)) * (∫ z in (0 : ℝ)..1, g z) := by
  obtain ⟨M, hM_nn, hM⟩ := periodic_exists_bound hg_cont hg_per
  have h2T : 0 < 2 * T := by positivity
  intro y
  have hconv_eq : TauCeti.heatCauchyPotential g T y =
      ∫ z : ℝ, TauCeti.heatKernel T z * g (y - z) := by
    rw [TauCeti.heatCauchyPotential_eq_convolution g hT y, MeasureTheory.convolution_def]
    rfl
  have hint_T : Integrable fun z : ℝ ↦ TauCeti.heatKernel T z * g (y - z) := by
    refine ((TauCeti.integrable_heatKernel (E := ℝ) hT).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel (k := 0) T).continuous.mul
        (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hT z)]
    exact mul_le_mul_of_nonneg_left (hM (y - z)) (TauCeti.heatKernel_pos hT z).le
  have hunit_shift : ∀ a : ℝ, ∫ w in (0 : ℝ)..1, g (a - w) = ∫ u in (0 : ℝ)..1, g u := fun a ↦ by
    have hsub := intervalIntegral.integral_comp_sub_left g a (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero] at hsub
    rw [hsub]
    have hper := hg_per.intervalIntegral_add_eq (a - 1) 0
    simpa [sub_add_cancel] using hper
  constructor
  · rw [hconv_eq]
    have hset_le : ∫ z in Ioc (0 : ℝ) 1, TauCeti.heatKernel T z * g (y - z) ≤
        ∫ z : ℝ, TauCeti.heatKernel T z * g (y - z) :=
      setIntegral_le_integral hint_T (Eventually.of_forall fun z ↦
        mul_nonneg (TauCeti.heatKernel_pos hT z).le (hg_nn (y - z)))
    rw [← intervalIntegral.integral_of_le zero_le_one] at hset_le
    set c_lo : ℝ := (Real.sqrt (4 * Real.pi * T))⁻¹ * Real.exp (-1 / (4 * T))
    have hK_lo : ∀ z ∈ Icc (0 : ℝ) 1, c_lo ≤ TauCeti.heatKernel T z := fun z hz ↦ by
      rw [heatKernel_real_eq hT z]
      have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      have hexp : -1 / (4 * T) ≤ -z ^ 2 / (4 * T) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    have hint_lo : ∫ z in (0 : ℝ)..1, c_lo * g (y - z) ≤
        ∫ z in (0 : ℝ)..1, TauCeti.heatKernel T z * g (y - z) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul (hg_cont.comp
          (continuous_const.sub continuous_id))).intervalIntegrable 0 1)
        (hint_T.intervalIntegrable)
        fun z hz ↦ mul_le_mul_of_nonneg_right (hK_lo z hz) (hg_nn (y - z))
    rw [intervalIntegral.integral_const_mul, hunit_shift y] at hint_lo
    exact hint_lo.trans hset_le
  · rw [hconv_eq]
    set c_hi : ℝ := Real.sqrt 2 * Real.exp (1 / (4 * T))
    have hint_2T : ∀ w : ℝ, Integrable fun z : ℝ ↦ TauCeti.heatKernel (2 * T) z * g (y - z - w) :=
      fun w ↦ by
        refine ((TauCeti.integrable_heatKernel (E := ℝ) h2T).mul_const M).mono'
          (((TauCeti.contDiff_heatKernel (k := 0) (2 * T)).continuous.mul
            (hg_cont.comp ((continuous_const.sub continuous_id).sub
              continuous_const))).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos h2T z)]
        exact mul_le_mul_of_nonneg_left (hM _) (TauCeti.heatKernel_pos h2T z).le
    have hpt_w : ∀ w ∈ Icc (0 : ℝ) 1,
        (∫ z : ℝ, TauCeti.heatKernel T z * g (y - z)) ≤
          c_hi * ∫ z : ℝ, TauCeti.heatKernel (2 * T) z * g (y - z - w) := fun w hw ↦ by
      have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun z : ℝ ↦ TauCeti.heatKernel T z * g (y - z)) w
      rw [← htr, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono (hint_T.comp_add_right w) ((hint_2T w).const_mul c_hi)
        fun z ↦ ?_
      have harg : y - (z + w) = y - z - w := by ring
      rw [harg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (heatKernel_shift_le hT z hw) (hg_nn (y - z - w))
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        TauCeti.heatKernel (2 * T) p.2 * g (y - p.2 - p.1))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have hconst_int : Integrable (fun _ : ℝ ↦ M) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hdom : Integrable (fun p : ℝ × ℝ ↦ M * TauCeti.heatKernel (2 * T) p.2)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
        hconst_int.mul_prod (TauCeti.integrable_heatKernel (E := ℝ) h2T)
      refine hdom.mono'
        (((TauCeti.contDiff_heatKernel (k := 0) (2 * T)).continuous.comp continuous_snd |>.mul
          (hg_cont.comp ((continuous_const.sub continuous_snd).sub
            continuous_fst))).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos h2T p.2), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (TauCeti.heatKernel_pos h2T p.2).le
    have hcont_w : Continuous fun w : ℝ ↦
        ∫ z : ℝ, TauCeti.heatKernel (2 * T) z * g (y - z - w) := by
      refine continuous_of_dominated (bound := fun z ↦ TauCeti.heatKernel (2 * T) z * M)
        (fun w ↦ (hint_2T w).aestronglyMeasurable)
        (fun w ↦ ae_of_all _ fun z ↦ ?_)
        ((TauCeti.integrable_heatKernel (E := ℝ) h2T).mul_const M)
        (ae_of_all _ fun z ↦ continuous_const.mul
          (hg_cont.comp (continuous_const.sub continuous_id)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos h2T z)]
      exact mul_le_mul_of_nonneg_left (hM _) (TauCeti.heatKernel_pos h2T z).le
    have hint_w : (∫ z : ℝ, TauCeti.heatKernel T z * g (y - z)) ≤
        c_hi * ∫ w in (0 : ℝ)..1, ∫ z : ℝ, TauCeti.heatKernel (2 * T) z * g (y - z - w) := by
      have h1 := intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const : IntervalIntegrable
          (fun _ ↦ ∫ z : ℝ, TauCeti.heatKernel T z * g (y - z)) volume 0 1)
        ((hcont_w.const_mul c_hi).intervalIntegrable 0 1) hpt_w
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        intervalIntegral.integral_const_mul] at h1
      exact h1
    have hswap : (∫ w in (0 : ℝ)..1, ∫ z : ℝ, TauCeti.heatKernel (2 * T) z * g (y - z - w)) =
        ∫ z : ℝ, ∫ w in (0 : ℝ)..1, TauCeti.heatKernel (2 * T) z * g (y - z - w) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_integral_swap hprod_int
    have hinner : (∫ z : ℝ, ∫ w in (0 : ℝ)..1, TauCeti.heatKernel (2 * T) z * g (y - z - w)) =
        ∫ u in (0 : ℝ)..1, g u := by
      have hcongr : (fun z : ℝ ↦
          ∫ w in (0 : ℝ)..1, TauCeti.heatKernel (2 * T) z * g (y - z - w)) =
          fun z : ℝ ↦ TauCeti.heatKernel (2 * T) z * ∫ u in (0 : ℝ)..1, g u := funext fun z ↦ by
        rw [intervalIntegral.integral_const_mul, hunit_shift (y - z)]
      rw [hcongr, MeasureTheory.integral_mul_const, TauCeti.integral_heatKernel h2T, one_mul]
    rw [hswap, hinner] at hint_w
    exact hint_w

end PeriodicBounds

/-! ### Spatial derivative shifts and joint continuity of Cauchy and Duhamel potentials -/

section PotentialCalculus

private lemma hasDerivAt_heatCauchyPotential_real {h : ℝ → ℝ} {M₁ : ℝ}
    (hh_diff : ∀ y : ℝ, DifferentiableAt ℝ h y)
    (hdh_cont : Continuous (deriv h)) (hM₁ : ∀ y : ℝ, |deriv h y| ≤ M₁)
    (τ y : ℝ) :
    HasDerivAt (TauCeti.heatCauchyPotential h τ)
      (TauCeti.heatCauchyPotential (deriv h) τ y) y := by
  have hM₁_nn : 0 ≤ max M₁ 0 := le_max_right M₁ 0
  let C_lip : ℝ≥0 := ⟨max M₁ 0, hM₁_nn⟩
  have hlip : LipschitzWith C_lip h := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun z ↦ hh_diff z)
    intro z
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact (hM₁ z).trans (le_max_left M₁ 0)
  have hfn : TauCeti.heatCauchyPotential h τ =
      fun y' ↦ ∫ z : ℝ, TauCeti.heatKernel 1 z * h (y' - Real.sqrt τ * z) :=
    funext fun y' ↦ by simp [TauCeti.heatCauchyPotential_def, smul_eq_mul]
  rw [hfn, TauCeti.heatCauchyPotential_def]
  simp only [smul_eq_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) univ_mem
    (F := fun y' z ↦ TauCeti.heatKernel 1 z * h (y' - Real.sqrt τ * z))
    (F' := fun y' z ↦ TauCeti.heatKernel 1 z * deriv h (y' - Real.sqrt τ * z))
    (bound := fun z ↦ TauCeti.heatKernel 1 z * max M₁ 0)
    (Eventually.of_forall fun y' ↦ ?_)
    ?_ ?_
    (ae_of_all _ fun z y' _ ↦ ?_)
    ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const (max M₁ 0))
    (ae_of_all _ fun z y' _ ↦ ?_)).2
  · exact ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
      (hlip.continuous.comp (continuous_const.sub
        (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · simpa [smul_eq_mul] using
      TauCeti.integrable_heatKernel_one_smul_sub_smul hlip.holderWith hlip.continuous y
        (Real.sqrt τ)
  · exact ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
      (hdh_cont.comp (continuous_const.sub
        (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos z)]
    exact mul_le_mul_of_nonneg_left ((hM₁ _).trans (le_max_left M₁ 0))
      (TauCeti.heatKernel_pos one_pos z).le
  · have hsub : HasDerivAt (fun y' : ℝ ↦ y' - Real.sqrt τ * z) 1 y' :=
      (hasDerivAt_id y').sub_const _
    exact (((hh_diff (y' - Real.sqrt τ * z)).hasDerivAt.comp y' hsub).const_mul
      (TauCeti.heatKernel 1 z)).congr_deriv (by ring)

private lemma periodic_deriv {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    Function.Periodic (deriv g) 1 := fun y ↦ by
  have hshift : (fun z ↦ g (z + 1)) = g := funext hg
  simpa [hshift] using (deriv_comp_add_const g 1 y).symm

private lemma periodic_iteratedDeriv {g : ℝ → ℝ} (hg : Function.Periodic g 1) (m : ℕ) :
    Function.Periodic (iteratedDeriv m g) 1 := by
  induction m generalizing g with
  | zero => simpa using hg
  | succ m ih =>
    rw [iteratedDeriv_succ']
    exact ih (periodic_deriv hg)

private lemma periodic_heatCauchyPotential {g : ℝ → ℝ} (hg : Function.Periodic g 1) (τ : ℝ) :
    Function.Periodic (TauCeti.heatCauchyPotential g τ) 1 := fun y ↦ by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have harg : y + 1 - Real.sqrt τ * z = (y - Real.sqrt τ * z) + 1 := by ring
  rw [harg, hg]

/-- **Spatial derivative commutation for periodic Cauchy heat potentials:** if
$g \in C^m(\mathbb{R})$ is $1$-periodic, then `TauCeti.heatCauchyPotential g τ` is $C^m$ and its
$m$-th spatial derivative equals `TauCeti.heatCauchyPotential (iteratedDeriv m g) τ`. -/
theorem iteratedDeriv_heatCauchyPotential_periodic {m : ℕ} {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ m g) (hg_per : Function.Periodic g 1) (τ : ℝ) :
    ContDiff ℝ m (TauCeti.heatCauchyPotential g τ) ∧
      iteratedDeriv m (TauCeti.heatCauchyPotential g τ) =
        TauCeti.heatCauchyPotential (iteratedDeriv m g) τ := by
  induction m generalizing g with
  | zero =>
    obtain ⟨M, _, hM⟩ := periodic_exists_bound hg_cd.continuous hg_per
    have hcont : Continuous (TauCeti.heatCauchyPotential g τ) :=
      (TauCeti.continuous_heatCauchyPotential hg_cd.continuous
        (fun y ↦ by simpa [Real.norm_eq_abs] using hM y)).comp
        (continuous_const.prodMk continuous_id)
    exact ⟨contDiff_zero.mpr hcont, by simp⟩
  | succ m ih =>
    have hg_cd' : ContDiff ℝ (m + 1 : ℕ∞ω) g := by exact_mod_cast hg_cd
    have hg_diff : Differentiable ℝ g := (contDiff_succ_iff_deriv.mp hg_cd').1
    have hdg_cd : ContDiff ℝ m (deriv g) := (contDiff_succ_iff_deriv.mp hg_cd').2.2
    have hdg_per : Function.Periodic (deriv g) 1 := periodic_deriv hg_per
    obtain ⟨M₁, _, hM₁⟩ := periodic_exists_bound hdg_cd.continuous hdg_per
    have hd_eq : deriv (TauCeti.heatCauchyPotential g τ) =
        TauCeti.heatCauchyPotential (deriv g) τ :=
      funext fun y ↦ (hasDerivAt_heatCauchyPotential_real (fun z ↦ hg_diff z)
        hdg_cd.continuous hM₁ τ y).deriv
    have hdiff_cp : Differentiable ℝ (TauCeti.heatCauchyPotential g τ) :=
      fun y ↦ (hasDerivAt_heatCauchyPotential_real (fun z ↦ hg_diff z)
        hdg_cd.continuous hM₁ τ y).differentiableAt
    obtain ⟨hcd_m, hit_m⟩ := ih hdg_cd hdg_per
    have hcd_succ : ContDiff ℝ (m + 1 : ℕ∞ω) (TauCeti.heatCauchyPotential g τ) :=
      contDiff_succ_iff_deriv.mpr ⟨hdiff_cp, by simp, hd_eq.symm ▸ hcd_m⟩
    refine ⟨by exact_mod_cast hcd_succ, ?_⟩
    rw [iteratedDeriv_succ', hd_eq, hit_m, iteratedDeriv_succ']

/-- **Instantaneous spatial $C^\infty$ smoothing and joint continuity of spatial derivatives** for
the Cauchy heat potential of a continuous $1$-periodic initial profile $g$: for every $\tau > 0$,
`TauCeti.heatCauchyPotential g τ` is $C^\infty$, and for every $m \in \mathbb{N}$,
$(\tau, y) \mapsto \partial_y^m (\text{heatCauchyPotential } g\;\tau)(y)$ is jointly continuous on
$(0, \infty) \times \mathbb{R}$. -/
theorem continuousOn_iteratedDeriv_heatCauchyPotential {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) (m : ℕ) :
    (∀ τ : ℝ, 0 < τ → ContDiff ℝ ∞ (TauCeti.heatCauchyPotential g τ)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv m (TauCeti.heatCauchyPotential g p.1) p.2)
        (Ioi (0 : ℝ) ×ˢ univ) := by
  obtain ⟨M, _, hM⟩ := periodic_exists_bound hg_cont hg_per
  have hM_norm : ∀ y : ℝ, ‖g y‖ ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · rw [TauCeti.heatCauchyPotential_eq_convolution_fun g hτ]
    exact TauCeti.contDiff_heatKernel_convolution hτ (ae_of_all _ hM_norm)
  · have hK_cont : Continuous (iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : ℝ → ℝ)) :=
      (TauCeti.contDiff_heatKernel (k := ⊤) 1).continuous_iteratedFDeriv le_top
    have hint_cont : Continuous fun p : ℝ × ℝ ↦
        ∫ z : ℝ, (iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : ℝ → ℝ) z).smulRight
          (g (p.2 - Real.sqrt p.1 • z)) := by
      refine continuous_of_dominated
        (bound := fun z ↦ ‖iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : ℝ → ℝ) z‖ * M)
        (fun p ↦ ?_) (fun p ↦ ae_of_all _ fun z ↦ ?_)
        ((TauCeti.integrable_iteratedFDeriv_heatKernel one_pos m).norm.mul_const M)
        (ae_of_all _ fun z ↦ ?_)
      · exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ ℝ) ℝ).continuous₂.comp
          (hK_cont.prodMk (hg_cont.comp (by fun_prop :
            Continuous fun z : ℝ ↦ p.2 - Real.sqrt p.1 • z)))).aestronglyMeasurable
      · rw [ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_left (hM_norm _) (norm_nonneg _)
      · exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ ℝ) ℝ
          (iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : ℝ → ℝ) z)).continuous.comp
          (hg_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 - Real.sqrt p.1 • z))
    have heval_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        ((Real.sqrt p.1)⁻¹ ^ m •
          ∫ z : ℝ, (iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : ℝ → ℝ) z).smulRight
            (g (p.2 - Real.sqrt p.1 • z))) (fun _ : Fin m ↦ (1 : ℝ)))
        (Ioi (0 : ℝ) ×ˢ univ) := by
      have hscale : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sqrt p.1)⁻¹ ^ m)
          (Ioi (0 : ℝ) ×ˢ univ) :=
        (((Real.continuous_sqrt.comp continuous_fst).continuousOn
          (s := Ioi (0 : ℝ) ×ˢ univ)).inv₀ fun p hp ↦ (Real.sqrt_pos.mpr hp.1).ne').pow m
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ
        (fun _ ↦ 1)).continuous.comp_continuousOn (hscale.smul hint_cont.continuousOn)
    refine heval_cont.congr fun p hp ↦ ?_
    have hτ : 0 < p.1 := hp.1
    rw [iteratedDeriv_eq_iteratedFDeriv, TauCeti.heatCauchyPotential_eq_convolution_fun g hτ,
      TauCeti.iteratedFDeriv_heatKernel_convolution_eq_smul_integral hτ
        hg_cont.aestronglyMeasurable (ae_of_all _ hM_norm)]

/-- **Joint continuity of the Duhamel heat potential:** for any bounded jointly continuous forcing
$f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, `(τ, y) ↦ TauCeti.heatDuhamelPotential f τ y` is
jointly continuous on $[0, \infty) \times \mathbb{R}$. -/
theorem continuousOn_heatDuhamelPotential {f : ℝ → ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hM : ∀ s y : ℝ, |f s y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ TauCeti.heatDuhamelPotential f p.1 p.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  set M' : ℝ := max M 0
  have hM'_norm : ∀ s y : ℝ, ‖f s y‖ ≤ M' := fun s y ↦ by
    rw [Real.norm_eq_abs]
    exact (hM s y).trans (le_max_left M 0)
  have hslice_cont : Continuous fun q : ℝ × ℝ × ℝ ↦
      TauCeti.heatCauchyPotential (f (q.2.1 - q.1)) q.1 q.2.2 := by
    simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
    refine continuous_of_dominated
      (bound := fun z ↦ TauCeti.heatKernel 1 z * M')
      (fun q ↦ ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
        (hf_cont.comp (by fun_prop :
          Continuous fun z : ℝ ↦ (q.2.1 - q.1, q.2.2 - Real.sqrt q.1 * z)))).aestronglyMeasurable)
      (fun q ↦ ae_of_all _ fun z ↦ ?_)
      ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const M')
      (ae_of_all _ fun z ↦ continuous_const.mul (hf_cont.comp (by fun_prop :
        Continuous fun q : ℝ × ℝ × ℝ ↦ (q.2.1 - q.1, q.2.2 - Real.sqrt q.1 * z))))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos z)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM'_norm _ _)
      (TauCeti.heatKernel_pos one_pos z).le
  rintro p₀ ⟨hp₀, -⟩
  set T : ℝ := p₀.1 + 1
  let indFun : ℝ × ℝ → ℝ → ℝ := fun p r ↦
    (Iic p.1).indicator (fun r ↦ TauCeti.heatCauchyPotential (f (p.1 - r)) r p.2) r
  have hind_eq : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ T →
      TauCeti.heatDuhamelPotential f p.1 p.2 = ∫ r in (0 : ℝ)..T, indFun p r := by
    intro p hp1 hpT
    have hrhs : ∫ r in (0 : ℝ)..T, indFun p r =
        ∫ r in (0 : ℝ)..p.1, TauCeti.heatCauchyPotential (f (p.1 - r)) r p.2 := by
      rw [intervalIntegral.integral_of_le (hp1.trans hpT), intervalIntegral.integral_of_le hp1]
      simp only [indFun]
      rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hpT]
    rw [hrhs, TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hp1]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r ↦ TauCeti.heatCauchyPotential (f (p.1 - r)) r p.2) p.1 (a := (0 : ℝ)) (b := p.1)
    simpa [sub_sub_cancel, sub_self, sub_zero] using hsub
  have hind_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..T, indFun p r) p₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ M')
      (Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun r _ ↦ ?_)
      intervalIntegrable_const ?_
    · exact ((hslice_cont.comp (by fun_prop :
        Continuous fun r : ℝ ↦ (r, p.1, p.2))).stronglyMeasurable.indicator
        measurableSet_Iic).aestronglyMeasurable
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      exact TauCeti.norm_heatCauchyPotential_le (fun y ↦ hM'_norm _ y) r p.2
    · filter_upwards [Measure.ae_ne volume p₀.1] with r hr _
      rcases hr.lt_or_gt with hlt | hlt
      · refine (hslice_cont.comp (by fun_prop :
          Continuous fun p : ℝ × ℝ ↦ (r, p.1, p.2))).continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hlt)] with p hp
        exact indicator_of_mem (mem_Iic.mpr hp.le) _
      · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
        exact indicator_of_notMem (notMem_Iic.mpr hp) _
  refine hind_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hmem : Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) ∈ 𝓝[Ici (0 : ℝ) ×ˢ univ] p₀ := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ, ← Ici_inter_Iic]
      exact prod_mem_prod (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))) univ_mem
    filter_upwards [hmem] with p hp
    exact hind_eq p hp.1.1 hp.1.2
  · exact hind_eq p₀ hp₀ (by linarith)

/-- **Spatial derivative commutation for periodic Duhamel heat potentials:** if $F(s, \cdot)$ is
$C^m$ and $1$-periodic for every $s$, and $(s, z) \mapsto \partial_z^k F(s, z)$ is jointly
continuous for every $k \le m$, then for every $\sigma \ge 0$, `TauCeti.heatDuhamelPotential F σ`
is $C^m$ and its $m$-th spatial derivative is the Duhamel potential of
$(s, z) \mapsto \partial_z^m F(s, z)$. -/
theorem iteratedDeriv_heatDuhamelPotential_periodic {m : ℕ} {F : ℝ → ℝ → ℝ}
    (hF_cd : ∀ s : ℝ, ContDiff ℝ m (F s))
    (hF_per : ∀ s : ℝ, Function.Periodic (F s) 1)
    (hF_cont : ∀ k ≤ m, Continuous (Function.uncurry fun s z ↦ iteratedDeriv k (F s) z))
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ContDiff ℝ m (TauCeti.heatDuhamelPotential F σ) ∧
      iteratedDeriv m (TauCeti.heatDuhamelPotential F σ) =
        TauCeti.heatDuhamelPotential (fun s z ↦ iteratedDeriv m (F s) z) σ := by
  induction m generalizing F with
  | zero =>
    have hF0_cont : Continuous (Function.uncurry F) := by simpa using hF_cont 0 le_rfl
    obtain ⟨B, _, hB⟩ := periodic_slab_exists_bound hF0_cont hF_per 0 (σ + 1)
    let Fc : ℝ → ℝ → ℝ := fun s z ↦ F (projIcc 0 (σ + 1) (by linarith) s : ℝ) z
    have hFc_cont : Continuous (Function.uncurry Fc) := by
      have hmap : Continuous fun p : ℝ × ℝ ↦
          ((projIcc 0 (σ + 1) (by linarith) p.1 : ℝ), p.2) :=
        (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
      exact hF0_cont.comp hmap |>.congr fun _ ↦ rfl
    have hFc_bd : ∀ s z : ℝ, |Fc s z| ≤ B := fun s z ↦
      hB _ (projIcc 0 (σ + 1) (by linarith) s).property z
    have hcont_Fc : Continuous (TauCeti.heatDuhamelPotential Fc σ) := by
      have hc := continuousOn_heatDuhamelPotential hFc_cont hFc_bd
      exact hc.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hσ, trivial⟩
    have heq_Fc : TauCeti.heatDuhamelPotential F σ = TauCeti.heatDuhamelPotential Fc σ := by
      ext y
      rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ,
        TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hσ] at hs
      have hs_mem : s ∈ Icc 0 (σ + 1) := ⟨hs.1, hs.2.trans (by linarith)⟩
      have hFs : Fc s = F s := funext fun z ↦ by simp [Fc, projIcc_of_mem _ hs_mem]
      rw [hFs]
    exact ⟨contDiff_zero.mpr (heq_Fc ▸ hcont_Fc), by simp⟩
  | succ m ih =>
    have hF1_cd : ∀ s : ℝ, ContDiff ℝ (m + 1 : ℕ∞ω) (F s) := fun s ↦ by exact_mod_cast hF_cd s
    have hF_diff : ∀ s : ℝ, Differentiable ℝ (F s) :=
      fun s ↦ (contDiff_succ_iff_deriv.mp (hF1_cd s)).1
    have hdF_cd : ∀ s : ℝ, ContDiff ℝ m (deriv (F s)) :=
      fun s ↦ (contDiff_succ_iff_deriv.mp (hF1_cd s)).2.2
    have hdF_per : ∀ s : ℝ, Function.Periodic (deriv (F s)) 1 :=
      fun s ↦ periodic_deriv (hF_per s)
    have hdF_cont : ∀ k ≤ m,
        Continuous (Function.uncurry fun s z ↦ iteratedDeriv k (deriv (F s)) z) := by
      intro k hk
      have hsucc : (fun s z ↦ iteratedDeriv k (deriv (F s)) z) =
          fun s z ↦ iteratedDeriv (k + 1) (F s) z :=
        funext fun s ↦ funext fun z ↦ (iteratedDeriv_succ' (n := k) (f := F s)).symm ▸ rfl
      rw [hsucc]
      exact hF_cont (k + 1) (Nat.succ_le_succ hk)
    have hF0_cont : Continuous (Function.uncurry F) := by simpa using hF_cont 0 (Nat.zero_le _)
    have hdF0_cont : Continuous (Function.uncurry fun s z ↦ deriv (F s) z) := by
      simpa using hdF_cont 0 (Nat.zero_le _)
    obtain ⟨B₀, _, hB₀⟩ := periodic_slab_exists_bound hF0_cont hF_per 0 σ
    obtain ⟨B₁, _, hB₁⟩ := periodic_slab_exists_bound hdF0_cont hdF_per 0 σ
    have hhasDeriv : ∀ y : ℝ, HasDerivAt (TauCeti.heatDuhamelPotential F σ)
        (TauCeti.heatDuhamelPotential (fun s z ↦ deriv (F s) z) σ y) y := by
      intro y
      rcases hσ.eq_or_lt with rfl | hσ_pos
      · simp
      have hfn : TauCeti.heatDuhamelPotential F σ =
          fun y' ↦ ∫ s in (0 : ℝ)..σ, TauCeti.heatCauchyPotential (F s) (σ - s) y' :=
        funext fun y' ↦ TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ y'
      rw [hfn, TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ]
      have hmeasF : StronglyMeasurable (Function.uncurry F) := hF0_cont.stronglyMeasurable
      have hmeasdF : StronglyMeasurable (Function.uncurry fun s z ↦ deriv (F s) z) :=
        hdF0_cont.stronglyMeasurable
      have hB₀_norm : ∀ s ∈ Icc (0 : ℝ) σ, ∀ z : ℝ, ‖F s z‖ ≤ B₀ :=
        fun s hs z ↦ by simpa [Real.norm_eq_abs] using hB₀ s hs z
      have hB₁_norm : ∀ s ∈ Icc (0 : ℝ) σ, ∀ z : ℝ, ‖deriv (F s) z‖ ≤ B₁ :=
        fun s hs z ↦ by simpa [Real.norm_eq_abs] using hB₁ s hs z
      have hσ_mem : σ ∈ Icc (0 : ℝ) σ := ⟨hσ, le_rfl⟩
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := univ) univ_mem
        (F := fun y' s ↦ TauCeti.heatCauchyPotential (F s) (σ - s) y')
        (F' := fun y' s ↦ TauCeti.heatCauchyPotential (deriv (F s)) (σ - s) y')
        (bound := fun _ ↦ B₁)
        (Eventually.of_forall fun y' ↦ by
          rw [uIoc_of_le hσ]
          exact (TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hmeasF hB₀_norm hσ_mem
            σ y').1.aestronglyMeasurable)
        (TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hmeasF hB₀_norm hσ_mem σ y)
        (by
          rw [uIoc_of_le hσ]
          exact (TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hmeasdF hB₁_norm hσ_mem
            σ y).1.aestronglyMeasurable)
        (ae_of_all _ fun s hs y' _ ↦ ?_)
        intervalIntegrable_const
        (ae_of_all _ fun s _ y' _ ↦ ?_)).2
      · rw [uIoc_of_le hσ] at hs
        exact TauCeti.norm_heatCauchyPotential_le
          (hB₁_norm s (Ioc_subset_Icc_self hs)) (σ - s) y'
      · obtain ⟨Ms, _, hMs⟩ := periodic_exists_bound (hdF_cd s).continuous (hdF_per s)
        exact hasDerivAt_heatCauchyPotential_real (fun z ↦ hF_diff s z)
          (hdF_cd s).continuous hMs (σ - s) y'
    obtain ⟨hcd_m, hit_m⟩ := ih hdF_cd hdF_per hdF_cont
    have hd_eq : deriv (TauCeti.heatDuhamelPotential F σ) =
        TauCeti.heatDuhamelPotential (fun s z ↦ deriv (F s) z) σ :=
      funext fun y ↦ (hhasDeriv y).deriv
    have hcd_succ : ContDiff ℝ (m + 1 : ℕ∞ω) (TauCeti.heatDuhamelPotential F σ) :=
      contDiff_succ_iff_deriv.mpr
        ⟨fun y ↦ (hhasDeriv y).differentiableAt, by simp, hd_eq.symm ▸ hcd_m⟩
    refine ⟨by exact_mod_cast hcd_succ, ?_⟩
    rw [iteratedDeriv_succ', hd_eq, hit_m]
    congr 1
    funext s z
    rw [iteratedDeriv_succ']

end PotentialCalculus

end PDE
