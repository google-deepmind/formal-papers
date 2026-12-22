module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.TorusSobolev.PeriodicMollifier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Lifts and $L^2$ Friedrichs Commutator Estimates on the Unit Circle

Lifts $L^2(\mathbb{R}/\mathbb{Z})$ functions to $1$-periodic locally integrable functions on
`ℝ` via `UnitAddTorus.periodicLift`, proves torus-interval integral identities, uniform and $L^2$
Friedrichs commutator estimates `tendsto_realPeriodicMollifyDeriv_mul_comm_uniform` and
`tendsto_realPeriodicMollifyDeriv_mul_periodicLift_L2`, and $L^2$ convergence of spatial
mollification.

## Main declarations

* `UnitAddTorus.periodicLift`, `UnitAddTorus.periodicLift_def`,
  `UnitAddTorus.periodicLift_apply`, `UnitAddTorus.periodic_periodicLift`,
  `UnitAddTorus.intervalIntegrable_periodicLift`, `UnitAddTorus.locallyIntegrable_periodicLift`,
  `UnitAddTorus.integral_unitAddTorus_finOne`, `UnitAddTorus.intervalIntegral_sq_periodicLift`.
* `UnitAddTorus.tendsto_realPeriodicMollifyDeriv_mul_comm_uniform`,
  `UnitAddTorus.realPeriodicMollify_periodicLift_comm_le`,
  `UnitAddTorus.tendsto_realPeriodicMollify_periodicLift_L2`,
  `UnitAddTorus.tendsto_realPeriodicMollifyDeriv_mul_periodicLift_L2`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *The Cauchy problem and continuation of periodic
  solutions for a generalized Camassa-Holm equation*, arXiv:2202.07110 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace UnitAddTorus

/-! ### 1. Periodic $L^2$ Lifts and Torus Integration -/

section PeriodicLift

private def liftMap : ℝ → UnitAddTorus (Fin 1) := fun x _ ↦ (x : UnitAddCircle)

private theorem continuous_liftMap : Continuous liftMap :=
  continuous_pi fun _ ↦ QuotientAddGroup.continuous_mk

private theorem periodic_liftMap : Function.Periodic liftMap 1 := fun x ↦ by
  ext i; simp [liftMap]

private theorem measurePreserving_liftMap (t : ℝ) :
    MeasurePreserving liftMap (volume.restrict (Set.Ioc t (t + 1)))
      (volume : Measure (UnitAddTorus (Fin 1))) :=
  (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.comp
    (UnitAddCircle.measurePreserving_mk t)

private theorem liftMap_ae_eq_of_ae {f g : UnitAddTorus (Fin 1) → ℝ} (h : f =ᵐ[volume] g) :
    (fun x : ℝ ↦ f (liftMap x)) =ᵐ[volume] (fun x : ℝ ↦ g (liftMap x)) := by
  rw [Filter.EventuallyEq, ae_iff]
  have hS : {x : ℝ | ¬ f (liftMap x) = g (liftMap x)} =
      ⋃ n : ℤ, ({x : ℝ | ¬ f (liftMap x) = g (liftMap x)} ∩
        Set.Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ ⟨Int.ceil x - 1, hx, by have := Int.ceil_lt_add_one x; push_cast; linarith,
      by have := Int.le_ceil x; push_cast; linarith⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hS]
  refine measure_iUnion_null fun n ↦ ?_
  simpa [Measure.restrict_apply'] using
    ae_iff.mp ((measurePreserving_liftMap (n : ℝ)).quasiMeasurePreserving.ae_eq_comp h)

private theorem periodic_volLift (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    Function.Periodic (fun x : ℝ ↦ f (liftMap x)) 1 := fun x ↦ by
  dsimp only; rw [periodic_liftMap x]

private theorem intervalIntegrable_volLift_sq
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ f (liftMap x) ^ 2) volume a b := by
  have hf2 : Integrable (fun z : UnitAddTorus (Fin 1) ↦ f z ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_sq
  have hmp := measurePreserving_liftMap 0
  rw [zero_add] at hmp
  have h01 : IntervalIntegrable (fun x ↦ f (liftMap x) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hmp.integrable_comp_of_integrable hf2)
  exact Function.Periodic.intervalIntegrable₀
    (fun x ↦ by rw [periodic_liftMap x]) one_ne_zero h01 a b

private theorem intervalIntegrable_volLift
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ f (liftMap x)) volume a b := by
  have hmp := measurePreserving_liftMap 0
  rw [zero_add] at hmp
  have h01 : IntervalIntegrable (fun x ↦ f (liftMap x)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hmp.integrable_comp_of_integrable ((Lp.memLp f).integrable one_le_two))
  exact (periodic_volLift f).intervalIntegrable₀ one_ne_zero h01 a b

/-- Integration formula equating the Haar integral on `UnitAddTorus (Fin 1)` to `[0, 1]`. -/
theorem integral_unitAddTorus_finOne (φ : UnitAddTorus (Fin 1) → ℝ) :
    ∫ z : UnitAddTorus (Fin 1), φ z =
      ∫ x in (0 : ℝ)..1, φ (fun _ : Fin 1 ↦ (x : UnitAddCircle)) := by
  have h1 : ∫ z : UnitAddTorus (Fin 1), φ z = ∫ b : UnitAddCircle, φ (fun _ ↦ b) :=
    ((volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.integral_comp' φ).symm
  rw [h1, ← UnitAddCircle.intervalIntegral_preimage 0 (fun b : UnitAddCircle ↦ φ (fun _ ↦ b)),
    zero_add]

private theorem intervalIntegral_sq_volLift
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    ∫ x in (0 : ℝ)..1, f (liftMap x) ^ 2 = ‖f‖ ^ 2 := by
  have hnorm : ‖f‖ ^ 2 = ∫ z : UnitAddTorus (Fin 1), f z ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [RCLike.inner_apply, conj_trivial, sq])
  rw [hnorm, integral_unitAddTorus_finOne (fun z ↦ f z ^ 2)]
  rfl

/-- Periodic lift of an element `f : Lp ℝ 2 (periodicBoxMeasure 1 1)` to `ℝ → ℝ` via
`x ↦ f (fun _ : Fin 1 ↦ (x : UnitAddCircle))`. -/
def periodicLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) (x : ℝ) : ℝ :=
  f (fun _ : Fin 1 ↦ (x : UnitAddCircle))

/-- Unfolding identity for `periodicLift`. -/
theorem periodicLift_def (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    periodicLift f = fun x : ℝ ↦ f (fun _ : Fin 1 ↦ (x : UnitAddCircle)) := by rfl

/-- Pointwise evaluation formula for `periodicLift`. -/
@[simp]
theorem periodicLift_apply (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) (x : ℝ) :
    periodicLift f x = f (fun _ : Fin 1 ↦ (x : UnitAddCircle)) := by rfl

/-- `1`-periodicity of `periodicLift f`. -/
theorem periodic_periodicLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    Function.Periodic (periodicLift f) 1 := fun x ↦ by
  simp [periodicLift_apply]

private theorem periodicLift_ae_eq_volLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    periodicLift f =ᵐ[volume]
      fun x ↦ (periodicL2ToVolCLE 1 one_pos f) (liftMap x) :=
  liftMap_ae_eq_of_ae (coeFn_periodicL2ToVolCLE one_pos f).symm

private theorem periodicLift_sub_ae (f g : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    periodicLift (f - g) =ᵐ[volume] fun x ↦ periodicLift f x - periodicLift g x :=
  liftMap_ae_eq_of_ae ((ae_periodicBoxMeasure_iff one_pos).mp (Lp.coeFn_sub f g))

private theorem locallyIntegrable_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) : LocallyIntegrable f volume := fun x ↦
  ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x - 1 ≤ x + 1)).1
      (hf (x - 1) (x + 1))).mono_set Set.Ioo_subset_Ioc_self⟩

private theorem intervalIntegrable_periodicLift_sq (f : Lp ℝ 2 (periodicBoxMeasure 1 1))
    (a b : ℝ) : IntervalIntegrable (fun x ↦ periodicLift f x ^ 2) volume a b := by
  refine IntervalIntegrable.congr_ae
    (intervalIntegrable_volLift_sq (periodicL2ToVolCLE 1 one_pos f) a b) ?_
  filter_upwards [ae_restrict_of_ae (periodicLift_ae_eq_volLift f)] with x hx
  exact congrArg (· ^ 2) hx.symm

/-- Interval integrability of `periodicLift f` on every bounded interval. -/
theorem intervalIntegrable_periodicLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) (a b : ℝ) :
    IntervalIntegrable (periodicLift f) volume a b :=
  IntervalIntegrable.congr_ae
    (intervalIntegrable_volLift (periodicL2ToVolCLE 1 one_pos f) a b)
    (ae_restrict_of_ae (periodicLift_ae_eq_volLift f).symm)

/-- Local integrability of `periodicLift f` on `ℝ`. -/
theorem locallyIntegrable_periodicLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    LocallyIntegrable (periodicLift f) volume :=
  locallyIntegrable_of_intervalIntegrable (intervalIntegrable_periodicLift f)

/-- $L^2([0, 1])$ isometry of `periodicLift`: `∫ x in 0..1, periodicLift f x ^ 2 = ‖f‖ ^ 2`. -/
theorem intervalIntegral_sq_periodicLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    ∫ x in (0 : ℝ)..1, periodicLift f x ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ∫ x in (0 : ℝ)..1, periodicLift f x ^ 2 =
      ∫ x in (0 : ℝ)..1, (periodicL2ToVolCLE 1 one_pos f) (liftMap x) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [periodicLift_ae_eq_volLift f] with x hx _
    exact congrArg (· ^ 2) hx
  have hnorm : ‖periodicL2ToVolCLE 1 one_pos f‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa only [pow_one, one_mul] using (norm_sq_periodicBoxMeasure_eq one_pos f).symm
  rw [h1, intervalIntegral_sq_volLift, hnorm]

end PeriodicLift

/-! ### 2. Uniform and $L^2$ Friedrichs Commutator Estimates -/

section FriedrichsCommutator

private theorem cont_ii {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable F volume a b := hF.intervalIntegrable a b

private theorem locallyIntegrable_intervalIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)

private theorem locallyIntegrable_mul_cont {a f : ℝ → ℝ} (ha : Continuous a)
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun y ↦ a y * f y) volume :=
  locallyIntegrable_of_intervalIntegrable fun c d ↦
    (locallyIntegrable_intervalIntegrable hf c d).continuousOn_mul ha.continuousOn

private theorem intervalIntegrable_kernel_mul_sub {K f : ℝ → ℝ} (hK : Continuous K)
    (hf : LocallyIntegrable f volume) (a b x : ℝ) :
    IntervalIntegrable (fun z ↦ K z * f (x - z)) volume a b := by
  have hf_sub : IntervalIntegrable (fun z ↦ f (x - z)) volume a b := by
    simpa only [sub_sub_cancel] using
      (locallyIntegrable_intervalIntegrable hf (x - a) (x - b)).comp_sub_left x
  exact hf_sub.continuousOn_mul hK.continuousOn

private theorem periodic_uniformContinuous {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) :
    ∀ δ > 0, ∃ η > 0, ∀ x y : ℝ, |x - y| < η → |f x - f y| < δ := by
  intro δ hδ
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hc.continuousOn)
    δ hδ
  refine ⟨min (1 / 2 : ℝ) η, lt_min (by norm_num) hη, fun x y hxy ↦ ?_⟩
  let n : ℤ := Int.floor x
  have hn0 : (0 : ℝ) ≤ x - n := sub_nonneg.mpr (Int.floor_le x)
  have hn1 : x - n < 1 := by linarith [Int.lt_floor_add_one x]
  rcases abs_lt.mp (lt_of_lt_of_le hxy (min_le_left _ _)) with ⟨_, _⟩
  have hper_eq : ∀ z : ℝ, f (z - n) = f z := fun z ↦ by
    simpa only [mul_one] using hper.sub_int_mul_eq n
  rw [← hper_eq x, ← hper_eq y, ← Real.dist_eq]
  exact huc (x - n) ⟨by linarith, by linarith⟩ (y - n) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, show (x - n) - (y - n) = x - y by ring]
        exact lt_of_lt_of_le hxy (min_le_right _ _))

private theorem periodic_bounded {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) : ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩⟩ hc.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun x ↦ ?_⟩
  let n : ℤ := Int.floor x
  rw [← (by simpa only [mul_one] using hper.sub_int_mul_eq n : f (x - n) = f x)]
  exact hx₀ ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩

private theorem periodic_deriv {a : ℝ → ℝ} (hpa : Function.Periodic a 1) :
    Function.Periodic (deriv a) 1 := fun x ↦ by
  rw [← deriv_comp_add_const a 1 x, show (fun t : ℝ ↦ a (t + 1)) = a from funext hpa]

private theorem abs_sub_add_mul_deriv_le {a : ℝ → ℝ} (ha : Differentiable ℝ a) {η err : ℝ}
    (huc : ∀ t y : ℝ, |t - y| < η → |deriv a t - deriv a y| < err)
    {x z ε : ℝ} (hz : |z| ≤ ε) (hε : ε < η) :
    |a (x - z) - a x + z * deriv a x| ≤ err * |z| := by
  have h := (convex_uIcc x (x - z)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (ha t).sub (differentiableAt_id.mul (differentiableAt_const _)))
    (fun t ht ↦ by
      have hd : HasDerivAt (fun s ↦ a s - s * deriv a x) (deriv a t - deriv a x) t :=
        (ha t).hasDerivAt.sub (by simpa using (hasDerivAt_id t).mul_const (deriv a x))
      rw [show deriv (a - id * fun _ ↦ deriv a x) t = deriv a t - deriv a x from hd.deriv,
        Real.norm_eq_abs]
      rw [abs_le] at hz; rw [Set.mem_uIcc] at ht
      exact (huc t x (by
        rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) hε)).le)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa only [Pi.sub_apply, Pi.mul_apply, id_eq, show a (x - z) - (x - z) * deriv a x -
    (a x - x * deriv a x) = a (x - z) - a x + z * deriv a x by ring,
    show (x - z) - x = -z by ring, abs_neg] using h

private theorem mul_div_three_add_lt {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    A * (δ / (3 * (A + 1))) < δ / 3 := by
  have h1 : (A + 1 : ℝ) ≠ 0 := by linarith
  rw [(show A * (δ / (3 * (A + 1))) = (δ / 3) * (A / (A + 1)) by field_simp [h1])]
  exact mul_lt_of_lt_one_right (div_pos hδ (by norm_num))
    ((div_lt_one (by linarith)).2 (by linarith))

/-- Uniform Friedrichs commutator convergence for `a ∈ C^1`, `g ∈ C^0`, both `1`-periodic:
`|(K_ε' * (a g))(x) - a(x) (K_ε' * g)(x) - a'(x) (K_ε * g)(x)| → 0` uniformly in `x`. -/
theorem tendsto_realPeriodicMollifyDeriv_mul_comm_uniform {a g : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hpa : Function.Periodic a 1) (hg : Continuous g) (hpg : Function.Periodic g 1) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x,
      |realPeriodicMollifyDeriv ε (fun y ↦ a y * g y) x - a x * realPeriodicMollifyDeriv ε g x -
        deriv a x * realPeriodicMollify ε g x| < δ := by
  intro δ hδ
  have ha_diff : Differentiable ℝ a := ha.differentiable_one
  have had_cont : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have had_per : Function.Periodic (deriv a) 1 := periodic_deriv hpa
  obtain ⟨M_g, hMg0, hMg⟩ := periodic_bounded hg hpg
  obtain ⟨M_ad, hMad0, hMad⟩ := periodic_bounded had_cont had_per
  obtain ⟨C_K, hCK0, hCK⟩ := exists_const_integral_abs_mul_deriv_periodicMollifyKernel
  obtain ⟨η₁, hη₁, huc_a⟩ := periodic_uniformContinuous had_cont had_per
    (δ / (3 * (C_K * M_g + 1))) (by positivity)
  obtain ⟨η₂, hη₂, huc_g⟩ := periodic_uniformContinuous hg hpg
    (δ / (3 * (M_ad * C_K + 1))) (by positivity)
  obtain ⟨ε₃, hε₃, hmol_g⟩ := tendsto_realPeriodicMollify_uniform hg hpg
    (δ / (3 * (M_ad + 1))) (by positivity)
  refine ⟨min (min η₁ η₂) ε₃, lt_min (lt_min hη₁ hη₂) hε₃, fun ε hε x ↦ ?_⟩
  simp only [Set.mem_Ioo] at hε
  have hε1 : ε < η₁ := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε2 : ε < η₂ := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε3_mem : ε ∈ Set.Ioo 0 ε₃ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  let K := periodicMollifyKernel ε
  let Kd := deriv K
  have hK : Continuous K := (contDiff_periodicMollifyKernel ε).continuous
  have hKd : Continuous Kd :=
    ((contDiff_periodicMollifyKernel ε).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_deriv
      le_rfl
  simp only [realPeriodicMollifyDeriv_apply, realPeriodicMollify_apply, hε.1, ↓reduceIte]
  change |(∫ z in (-ε)..ε, Kd z * (a (x - z) * g (x - z))) -
    a x * (∫ z in (-ε)..ε, Kd z * g (x - z)) - deriv a x * ∫ z in (-ε)..ε, K z * g (x - z)| < δ
  let I₁ := ∫ z in (-ε)..ε, Kd z * (a (x - z) - a x + z * deriv a x) * g (x - z)
  let I₂ := deriv a x * ∫ z in (-ε)..ε, (z * Kd z) * (g (x - z) - g x)
  let I₃ := deriv a x * ((∫ z in (-ε)..ε, K z * g (x - z)) - g x)
  have hdecomp :
      (∫ z in (-ε)..ε, Kd z * (a (x - z) * g (x - z))) -
        a x * (∫ z in (-ε)..ε, Kd z * g (x - z)) -
        deriv a x * (∫ z in (-ε)..ε, K z * g (x - z)) = I₁ - I₂ - I₃ := by
    have h0 : ∫ z in (-ε)..ε, (deriv a x * g x) * (z * Kd z + K z) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (cont_ii (by fun_prop) (-ε) ε)
          (hK.intervalIntegrable (-ε) ε),
        integral_mul_deriv_periodicMollifyKernel hε.1,
        intervalIntegral_periodicMollifyKernel hε.1, neg_add_cancel, mul_zero]
    have hI₂' : I₂ = ∫ z in (-ε)..ε, deriv a x * ((z * Kd z) * (g (x - z) - g x)) :=
      (intervalIntegral.integral_const_mul _ _).symm
    have hI₃' : I₃ =
        ∫ z in (-ε)..ε, deriv a x * (K z * g (x - z)) - (deriv a x * g x) * K z := by
      rw [intervalIntegral.integral_sub (cont_ii (by fun_prop) (-ε) ε)
          (cont_ii (by fun_prop) (-ε) ε),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_periodicMollifyKernel hε.1, mul_one]
      dsimp only [I₃]; ring
    have hcomb : I₁ - I₂ - I₃ = ∫ z in (-ε)..ε,
        (Kd z * (a (x - z) - a x + z * deriv a x) * g (x - z) -
          deriv a x * ((z * Kd z) * (g (x - z) - g x)) -
          (deriv a x * (K z * g (x - z)) - (deriv a x * g x) * K z)) := by
      dsimp only [I₁]; rw [hI₂', hI₃',
        ← intervalIntegral.integral_sub (cont_ii (by fun_prop) (-ε) ε)
          (cont_ii (by fun_prop) (-ε) ε),
        ← intervalIntegral.integral_sub (cont_ii (by fun_prop) (-ε) ε)
          (cont_ii (by fun_prop) (-ε) ε)]
    rw [hcomb, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (cont_ii (by fun_prop) (-ε) ε)
        (cont_ii (by fun_prop) (-ε) ε),
      ← intervalIntegral.integral_sub (cont_ii (by fun_prop) (-ε) ε)
        (cont_ii (by fun_prop) (-ε) ε),
      ← add_zero (∫ z in (-ε)..ε, _), ← h0,
      ← intervalIntegral.integral_add (cont_ii (by fun_prop) (-ε) ε)
        (cont_ii (by fun_prop) (-ε) ε)]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  rw [hdecomp]
  have hbound₁ : |I₁| < δ / 3 := by
    let err : ℝ := δ / (3 * (C_K * M_g + 1))
    calc |I₁|
        ≤ ∫ z in (-ε)..ε, |Kd z * (a (x - z) - a x + z * deriv a x) * g (x - z)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [hε.1])
      _ ≤ ∫ z in (-ε)..ε, |z * Kd z| * (err * M_g) := by
          refine intervalIntegral.integral_mono_on (by linarith [hε.1])
            (cont_ii (by fun_prop) (-ε) ε).abs (cont_ii (by fun_prop) (-ε) ε) fun z hz ↦ ?_
          have hmvt := abs_sub_add_mul_deriv_le ha_diff huc_a (x := x)
            (abs_le.mpr ⟨hz.1, hz.2⟩) hε1
          rw [abs_mul, abs_mul]
          calc |Kd z| * |a (x - z) - a x + z * deriv a x| * |g (x - z)|
              ≤ |Kd z| * (err * |z|) * M_g := by gcongr; exact hMg (x - z)
            _ = |z * Kd z| * (err * M_g) := by rw [abs_mul]; ring
      _ = (∫ z in (-ε)..ε, |z * Kd z|) * (err * M_g) := by
          simp_rw [mul_comm _ (err * M_g)]; rw [intervalIntegral.integral_const_mul, mul_comm]
      _ ≤ C_K * (err * M_g) := mul_le_mul_of_nonneg_right (hCK hε.1) (by positivity)
      _ = (C_K * M_g) * (δ / (3 * (C_K * M_g + 1))) := by dsimp only [err]; ring
      _ < δ / 3 := mul_div_three_add_lt (mul_nonneg hCK0.le hMg0) hδ
  have hbound₂ : |I₂| < δ / 3 := by
    let err₂ : ℝ := δ / (3 * (M_ad * C_K + 1))
    calc |I₂|
        = |deriv a x| * |∫ z in (-ε)..ε, (z * Kd z) * (g (x - z) - g x)| := abs_mul _ _
      _ ≤ M_ad * ∫ z in (-ε)..ε, |(z * Kd z) * (g (x - z) - g x)| :=
          mul_le_mul (hMad x) (intervalIntegral.abs_integral_le_integral_abs (by linarith [hε.1]))
            (abs_nonneg _) hMad0
      _ ≤ M_ad * ∫ z in (-ε)..ε, |z * Kd z| * err₂ := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith [hε.1])
            (cont_ii (by fun_prop) (-ε) ε).abs (cont_ii (by fun_prop) (-ε) ε)
            fun z hz ↦ ?_) hMad0
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (huc_g (x - z) x ?_).le (abs_nonneg _)
          rw [show (x - z) - x = -z by ring, abs_neg]
          exact lt_of_le_of_lt (abs_le.mpr ⟨hz.1, hz.2⟩) hε2
      _ = M_ad * ((∫ z in (-ε)..ε, |z * Kd z|) * err₂) := by
          congr 1; simp_rw [mul_comm _ err₂]; rw [intervalIntegral.integral_const_mul, mul_comm]
      _ ≤ M_ad * (C_K * err₂) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hCK hε.1) (by positivity)) hMad0
      _ = (M_ad * C_K) * (δ / (3 * (M_ad * C_K + 1))) := by dsimp only [err₂]; ring
      _ < δ / 3 := mul_div_three_add_lt (mul_nonneg hMad0 hCK0.le) hδ
  have hbound₃ : |I₃| < δ / 3 := by
    have hmol_x : |(∫ z in (-ε)..ε, K z * g (x - z)) - g x| < δ / (3 * (M_ad + 1)) := by
      simpa only [realPeriodicMollify_apply, hε.1, ↓reduceIte] using hmol_g ε hε3_mem x
    calc |I₃|
        = |deriv a x| * |(∫ z in (-ε)..ε, K z * g (x - z)) - g x| := abs_mul _ _
      _ ≤ M_ad * (δ / (3 * (M_ad + 1))) := mul_le_mul (hMad x) hmol_x.le (abs_nonneg _) hMad0
      _ < δ / 3 := mul_div_three_add_lt hMad0 hδ
  calc |I₁ - I₂ - I₃| ≤ |I₁ - I₂| + |I₃| := abs_sub _ _
    _ ≤ |I₁| + |I₂| + |I₃| := by gcongr; exact abs_sub _ _
    _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add hbound₁ hbound₂) hbound₃
    _ = δ := by ring

private theorem intervalIntegral_mul_sq_le {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu2 : IntervalIntegrable (fun x ↦ u x ^ 2) volume a b)
    (huv : IntervalIntegrable (fun x ↦ u x * v x) volume a b)
    (hv2 : IntervalIntegrable (fun x ↦ v x ^ 2) volume a b) :
    (∫ x in a..b, u x * v x) ^ 2 ≤ (∫ x in a..b, u x ^ 2) * (∫ x in a..b, v x ^ 2) := by
  let A := ∫ x in a..b, u x ^ 2
  let B := ∫ x in a..b, u x * v x
  let C := ∫ x in a..b, v x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (t * u x + v x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (t * u x + v x)
    have hid : ∫ x in a..b, (t * u x + v x) ^ 2 = t ^ 2 * A + 2 * t * B + C := by
      rw [show (∫ x in a..b, (t * u x + v x) ^ 2) =
          ∫ x in a..b, (t ^ 2 * u x ^ 2 + 2 * t * (u x * v x) + v x ^ 2) from
          intervalIntegral.integral_congr fun x _ ↦ by ring,
        intervalIntegral.integral_add ((hu2.const_mul (t ^ 2)).add (huv.const_mul (2 * t))) hv2,
        intervalIntegral.integral_add (hu2.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (u x)
  rcases eq_or_lt_of_le hA_nn with hA | hA
  · change B ^ 2 ≤ A * C
    by_cases hB : B = 0
    · rw [← hA, hB]; norm_num
    · have ht := hquad (-(C + 1) / (2 * B))
      have hA0 : A = 0 := hA.symm
      rw [hA0, mul_zero, zero_add,
        (show 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) by field_simp [hB])] at ht
      linarith
  · have ht := hquad (-B / A)
    rw [(show (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A by
        field_simp [hA.ne']; ring), sub_nonneg, div_le_iff₀ hA] at ht
    change B ^ 2 ≤ A * C; linarith

/-- Uniform pointwise commutator bound
`|a(x) (J_ε f)(x) - (J_ε (a f))(x)| ≤ C * L * √ε * ‖f‖_{L^2}`
for `a ∈ C^1` with `|a'| ≤ L` and `f ∈ L^2`. -/
theorem realPeriodicMollify_periodicLift_comm_le {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (_hpa : Function.Periodic a 1) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ y, |deriv a y| ≤ L)
    (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    ∃ C > 0, ∀ {ε}, 0 < ε → ε < 1 / 2 → ∀ x,
      |a x * realPeriodicMollify ε (periodicLift f) x -
        realPeriodicMollify ε (fun y ↦ a y * periodicLift f y) x| ≤
        C * L * Real.sqrt ε * ‖f‖ := by
  obtain ⟨C₀, hC₀, hK_sq⟩ := exists_const_integral_sq_periodicMollifyKernel
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun {ε} hε _ x ↦ ?_⟩
  simp only [realPeriodicMollify_apply, hε, ↓reduceIte]
  have hK : Continuous (periodicMollifyKernel ε) := (contDiff_periodicMollifyKernel ε).continuous
  have hf_loc := locallyIntegrable_periodicLift f
  have hfa_loc := locallyIntegrable_mul_cont ha.continuous hf_loc
  have h1 : a x * ∫ z in (-ε)..ε, periodicMollifyKernel ε z * periodicLift f (x - z) =
      ∫ z in (-ε)..ε, periodicMollifyKernel ε z * a x * periodicLift f (x - z) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have h2 : (∫ z in (-ε)..ε, periodicMollifyKernel ε z * a x * periodicLift f (x - z)) -
      ∫ z in (-ε)..ε, periodicMollifyKernel ε z * (a (x - z) * periodicLift f (x - z)) =
      ∫ z in (-ε)..ε, periodicMollifyKernel ε z * (a x - a (x - z)) * periodicLift f (x - z) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_kernel_mul_sub hK hf_loc (-ε) ε x).const_mul (a x) |>.congr
        fun z _ ↦ by ring)
      (intervalIntegrable_kernel_mul_sub hK hfa_loc (-ε) ε x)]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  rw [h1, h2]
  have h_abs_int : IntervalIntegrable
      (fun z ↦ periodicMollifyKernel ε z * |periodicLift f (x - z)|) volume (-ε) ε :=
    (intervalIntegrable_kernel_mul_sub hK hf_loc (-ε) ε x).abs.congr
      fun z _ ↦ by rw [abs_mul, abs_of_nonneg (periodicMollifyKernel_nonneg ε z)]
  have h_diff_int : IntervalIntegrable
      (fun z ↦ periodicMollifyKernel ε z * (a x - a (x - z)) * periodicLift f (x - z))
      volume (-ε) ε :=
    intervalIntegrable_kernel_mul_sub
      (hK.mul (continuous_const.sub (ha.continuous.comp (continuous_const.sub continuous_id))))
      hf_loc (-ε) ε x
  have hmvt : ∀ z ∈ Set.Icc (-ε) ε, |a x - a (x - z)| ≤ L * ε := fun z hz ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ ha.differentiable_one t) (fun t _ ↦ by simpa [Real.norm_eq_abs] using hL t)
      (Set.mem_univ (x - z)) (Set.mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show x - (x - z) = z by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz.1, hz.2⟩) hL0)
  have hf2_le : ∫ z in (-ε)..ε, |periodicLift f (x - z)| ^ 2 ≤ ‖f‖ ^ 2 := by
    have hsub : ∫ z in (-ε)..ε, |periodicLift f (x - z)| ^ 2 =
        ∫ u in (x - ε)..(x + ε), periodicLift f u ^ 2 := by
      have hc := intervalIntegral.integral_comp_sub_left
        (f := fun u ↦ periodicLift f u ^ 2) x (a := -ε) (b := ε)
      simp only [sub_neg_eq_add] at hc
      rw [← hc]; exact intervalIntegral.integral_congr fun z _ ↦ sq_abs _
    have hle_per : ∫ u in (x - ε)..(x + ε), periodicLift f u ^ 2 ≤
        ∫ u in (x - ε)..(x - ε + 1), periodicLift f u ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_periodicLift_sq f (x - ε) (x + ε))
        (intervalIntegrable_periodicLift_sq f (x + ε) (x - ε + 1))]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
    have heq01 : ∫ u in (x - ε)..(x - ε + 1), periodicLift f u ^ 2 =
        ∫ u in (0 : ℝ)..1, periodicLift f u ^ 2 := by
      have hper_sq : Function.Periodic (fun u ↦ periodicLift f u ^ 2) 1 := fun u ↦ by
        dsimp only; rw [periodic_periodicLift f u]
      simpa only [zero_add] using hper_sq.intervalIntegral_add_eq (x - ε) 0
    rw [hsub]; exact hle_per.trans_eq (heq01.trans (intervalIntegral_sq_periodicLift f))
  have hf2_sub_pre : IntervalIntegrable (fun z ↦ periodicLift f (x - z) ^ 2) volume (-ε) ε := by
    simpa only [sub_sub_cancel] using
      (intervalIntegrable_periodicLift_sq f (x - (-ε)) (x - ε)).comp_sub_left x
  have hf2_sub : IntervalIntegrable (fun z ↦ |periodicLift f (x - z)| ^ 2) volume (-ε) ε :=
    hf2_sub_pre.congr fun z _ ↦ (sq_abs _).symm
  have h_cs := intervalIntegral_mul_sq_le (by linarith)
    ((hK.pow 2).intervalIntegrable (-ε) ε) h_abs_int hf2_sub
  have h_cs_rt : ∫ z in (-ε)..ε, periodicMollifyKernel ε z * |periodicLift f (x - z)| ≤
      Real.sqrt C₀ * Real.sqrt ε⁻¹ * ‖f‖ := by
    refine Real.le_sqrt_of_sq_le (h_cs.trans ?_) |>.trans_eq (Real.sqrt_sq (by positivity))
    calc (∫ z in (-ε)..ε, periodicMollifyKernel ε z ^ 2) *
            ∫ z in (-ε)..ε, |periodicLift f (x - z)| ^ 2
        ≤ (C₀ * ε⁻¹) * ‖f‖ ^ 2 := mul_le_mul (hK_sq hε) hf2_le
            (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (Real.sqrt C₀ * Real.sqrt ε⁻¹ * ‖f‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC₀.le, Real.sq_sqrt (inv_nonneg.mpr hε.le)]
  have hrt_eq : (L * ε) * (Real.sqrt C₀ * Real.sqrt ε⁻¹ * ‖f‖) =
      Real.sqrt C₀ * L * Real.sqrt ε * ‖f‖ := by
    have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hinv : ε * Real.sqrt ε⁻¹ = Real.sqrt ε := by
      rw [Real.sqrt_inv, ← div_eq_mul_inv, div_eq_iff hs, Real.mul_self_sqrt hε.le]
    calc (L * ε) * (Real.sqrt C₀ * Real.sqrt ε⁻¹ * ‖f‖)
        = Real.sqrt C₀ * L * (ε * Real.sqrt ε⁻¹) * ‖f‖ := by ring
      _ = Real.sqrt C₀ * L * Real.sqrt ε * ‖f‖ := by rw [hinv]
  calc |∫ z in (-ε)..ε, periodicMollifyKernel ε z * (a x - a (x - z)) * periodicLift f (x - z)|
      ≤ ∫ z in (-ε)..ε, |periodicMollifyKernel ε z * (a x - a (x - z)) * periodicLift f (x - z)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ z in (-ε)..ε, (L * ε) * (periodicMollifyKernel ε z * |periodicLift f (x - z)|) := by
        refine intervalIntegral.integral_mono_on (by linarith) h_diff_int.abs
          (h_abs_int.const_mul (L * ε)) fun z hz ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (periodicMollifyKernel_nonneg ε z)]
        calc periodicMollifyKernel ε z * |a x - a (x - z)| * |periodicLift f (x - z)|
            ≤ periodicMollifyKernel ε z * (L * ε) * |periodicLift f (x - z)| := by
              gcongr
              · exact periodicMollifyKernel_nonneg ε z
              · exact hmvt z hz
          _ = (L * ε) * (periodicMollifyKernel ε z * |periodicLift f (x - z)|) := by ring
    _ = (L * ε) * ∫ z in (-ε)..ε, periodicMollifyKernel ε z * |periodicLift f (x - z)| :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (L * ε) * (Real.sqrt C₀ * Real.sqrt ε⁻¹ * ‖f‖) :=
        mul_le_mul_of_nonneg_left h_cs_rt (mul_nonneg hL0 hε.le)
    _ = Real.sqrt C₀ * L * Real.sqrt ε * ‖f‖ := hrt_eq

private theorem intervalIntegral_sq_convK_le {K h : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_nn : ∀ z, 0 ≤ K z) {ε : ℝ} (hε : 0 < ε) (hper : Function.Periodic h 1)
    (hf : LocallyIntegrable h volume) (hf2 : LocallyIntegrable (fun x ↦ h x ^ 2) volume) :
    IntervalIntegrable (fun x ↦ periodicKernelConv K ε h x ^ 2) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, periodicKernelConv K ε h x ^ 2 ≤
        (∫ z in (-ε)..ε, K z) ^ 2 * ∫ x in (0 : ℝ)..1, h x ^ 2 := by
  let I_K := ∫ z in (-ε)..ε, K z
  have h_pt : ∀ x : ℝ,
      periodicKernelConv K ε h x ^ 2 ≤ I_K * ∫ z in (-ε)..ε, K z * h (x - z) ^ 2 := fun x ↦ by
    have hcs := intervalIntegral_mul_sq_le (u := fun z ↦ Real.sqrt (K z))
      (v := fun z ↦ Real.sqrt (K z) * h (x - z)) (by linarith)
      ((hK_cont.sqrt.pow 2).intervalIntegrable (-ε) ε)
      ((intervalIntegrable_kernel_mul_sub hK_cont hf (-ε) ε x).congr fun z _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hK_nn z)])
      ((intervalIntegrable_kernel_mul_sub hK_cont hf2 (-ε) ε x).congr fun z _ ↦ by
        rw [mul_pow, Real.sq_sqrt (hK_nn z)])
    have hi1 : ∫ z in (-ε)..ε, Real.sqrt (K z) * (Real.sqrt (K z) * h (x - z)) =
        periodicKernelConv K ε h x := by
      rw [periodicKernelConv_apply]
      exact intervalIntegral.integral_congr fun z _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hK_nn z)]
    have hi2 : ∫ z in (-ε)..ε, Real.sqrt (K z) ^ 2 = I_K :=
      intervalIntegral.integral_congr fun z _ ↦ Real.sq_sqrt (hK_nn z)
    have hi3 : ∫ z in (-ε)..ε, (Real.sqrt (K z) * h (x - z)) ^ 2 =
        ∫ z in (-ε)..ε, K z * h (x - z) ^ 2 :=
      intervalIntegral.integral_congr fun z _ ↦ by rw [mul_pow, Real.sq_sqrt (hK_nn z)]
    rw [hi1, hi2, hi3] at hcs
    exact hcs
  have hint_prod1 := integrable_periodicKernelConv_prod hK_cont hf (locallyIntegrable_const 1) hε
  have hint_prod2 := integrable_periodicKernelConv_prod hK_cont hf2 (locallyIntegrable_const 1) hε
  have hmeas_lhs : AEStronglyMeasurable
      (fun x : ℝ ↦ periodicKernelConv K ε h x ^ 2) (volume.restrict (Set.Ioc 0 1)) := by
    have hm := hint_prod1.aestronglyMeasurable.integral_prod_right'
    rw [show (fun x : ℝ ↦ ∫ z in Set.Ioc (-ε) ε, K z * h (x - z) * 1) =
        periodicKernelConv K ε h from funext fun x ↦ by
      rw [periodicKernelConv_apply, intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ mul_one _] at hm
    exact hm.pow 2
  have hint_rhs : IntegrableOn
      (fun x : ℝ ↦ I_K * ∫ z in (-ε)..ε, K z * h (x - z) ^ 2) (Set.Ioc 0 1) volume := by
    have hi := hint_prod2.integral_prod_left
    dsimp only at hi
    rw [show (fun x : ℝ ↦ ∫ z in Set.Ioc (-ε) ε, K z * h (x - z) ^ 2 * 1) =
        fun x : ℝ ↦ ∫ z in (-ε)..ε, K z * h (x - z) ^ 2 from funext fun x ↦ by
      rw [intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ mul_one _] at hi
    exact hi.const_mul I_K
  have hint_lhs : IntervalIntegrable (fun x ↦ periodicKernelConv K ε h x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint_rhs.mono' hmeas_lhs (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_pt x))
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_rhs) fun x _ ↦ h_pt x
  have hfubini : ∫ x in (0 : ℝ)..1, (∫ z in (-ε)..ε, K z * h (x - z) ^ 2) =
      I_K * ∫ x in (0 : ℝ)..1, h x ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have heq1 : (∫ x in Set.Ioc 0 1, ∫ z in (-ε)..ε, K z * h (x - z) ^ 2) =
        ∫ x in Set.Ioc 0 1, ∫ z in Set.Ioc (-ε) ε, K z * h (x - z) ^ 2 * 1 :=
      setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
        exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ (mul_one _).symm
    rw [heq1, ← MeasureTheory.integral_prod _ hint_prod2,
      MeasureTheory.integral_prod_symm _ hint_prod2]
    have heq2 : (∫ z in Set.Ioc (-ε) ε, ∫ x in Set.Ioc 0 1, K z * h (x - z) ^ 2 * 1) =
        ∫ z in (-ε)..ε, K z * ∫ x in (0 : ℝ)..1, h x ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hper_sq : Function.Periodic (fun u ↦ h u ^ 2) 1 := fun u ↦ by dsimp only; rw [hper u]
      have hshift : ∫ x in Set.Ioc 0 1, h (x - z) ^ 2 = ∫ x in Set.Ioc 0 1, h x ^ 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_of_le zero_le_one]
        have hc := intervalIntegral.integral_comp_sub_right (f := fun u ↦ h u ^ 2) z
          (a := 0) (b := 1)
        simp only [zero_sub] at hc; rw [hc]
        simpa only [neg_add_eq_sub, zero_add] using hper_sq.intervalIntegral_add_eq (-z) 0
      rw [← hshift, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ mul_one _
    rw [heq2]; simp_rw [mul_comm (K _) (∫ x in (0 : ℝ)..1, h x ^ 2)]
    rw [intervalIntegral.integral_const_mul, mul_comm]
  refine ⟨hint_lhs, ?_⟩
  rw [intervalIntegral.integral_const_mul, hfubini] at hmono; linarith

private theorem intervalIntegral_sq_add_le {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1) (hv : IntervalIntegrable v volume 0 1)
    (hu2 : IntervalIntegrable (fun x ↦ u x ^ 2) volume 0 1)
    (hv2 : IntervalIntegrable (fun x ↦ v x ^ 2) volume 0 1) :
    IntervalIntegrable (fun x ↦ (u x + v x) ^ 2) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (u x + v x) ^ 2 ≤
        2 * (∫ x in (0 : ℝ)..1, u x ^ 2) + 2 * ∫ x in (0 : ℝ)..1, v x ^ 2 := by
  have hsm : AEStronglyMeasurable (fun x ↦ (u x + v x) ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hu |>.aestronglyMeasurable.add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        hv).aestronglyMeasurable).pow 2
  have hdom : IntegrableOn (fun x ↦ 2 * u x ^ 2 + 2 * v x ^ 2) (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hu2 |>.const_mul 2).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hv2 |>.const_mul 2)
  have hint : IntervalIntegrable (fun x ↦ (u x + v x) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hdom.mono' hsm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (u x - v x)]))
  refine ⟨hint, (intervalIntegral.integral_mono_on zero_le_one hint
    ((hu2.const_mul 2).add (hv2.const_mul 2)) fun x _ ↦ by
      nlinarith [sq_nonneg (u x - v x)]).trans_eq ?_⟩
  rw [intervalIntegral.integral_add (hu2.const_mul 2) (hv2.const_mul 2),
    intervalIntegral.integral_const_mul (2 : ℝ), intervalIntegral.integral_const_mul (2 : ℝ)]

private theorem exists_continuous_approx_periodicLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ (φLp : Lp ℝ 2 (periodicBoxMeasure 1 1)) (g : ℝ → ℝ),
      Continuous g ∧ Function.Periodic g 1 ∧
        periodicLift φLp =ᵐ[volume] g ∧ ‖f - φLp‖ < η := by
  let fv := periodicL2ToVolCLE 1 one_pos f
  have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞)
      (volume : Measure (UnitAddTorus (Fin 1))) ℝ :
      C(UnitAddTorus (Fin 1), ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :=
    ContinuousMap.toLp_denseRange ℝ (volume : Measure (UnitAddTorus (Fin 1))) ℝ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  obtain ⟨φ, hφ⟩ := hd.exists_dist_lt fv hη
  let φv := ContinuousMap.toLp (2 : ℝ≥0∞) (volume : Measure (UnitAddTorus (Fin 1))) ℝ φ
  let φLp := (periodicL2ToVolCLE 1 one_pos).symm φv
  have hnorm : ‖f - φLp‖ = ‖fv - φv‖ := by
    have hsq : ‖f - φLp‖ ^ 2 = ‖fv - φv‖ ^ 2 := by
      simpa only [pow_one, one_mul, map_sub, ContinuousLinearEquiv.apply_symm_apply, fv, φLp]
        using norm_sq_periodicBoxMeasure_eq one_pos (f - φLp)
    nlinarith [norm_nonneg (f - φLp), norm_nonneg (fv - φv)]
  have hae1 : (φLp : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] (φv : UnitAddTorus (Fin 1) → ℝ) :=
    (ae_periodicBoxMeasure_iff one_pos).mp (coeFn_periodicL2ToVolCLE_symm one_pos φv)
  have hae2 : (φv : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] φ :=
    ContinuousMap.coeFn_toLp (volume : Measure (UnitAddTorus (Fin 1))) φ
  have hae : (φLp : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] φ := hae1.trans hae2
  refine ⟨φLp, fun x ↦ φ (liftMap x), φ.continuous.comp continuous_liftMap,
    fun x ↦ congrArg φ (periodic_liftMap x), liftMap_ae_eq_of_ae hae, ?_⟩
  rw [hnorm, ← dist_eq_norm]; exact hφ

/-- $L^2([0, 1])$ convergence `realPeriodicMollify ε (periodicLift f) → periodicLift f` as
`ε → 0⁺`. -/
theorem tendsto_realPeriodicMollify_periodicLift_L2 (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    Tendsto (fun ε ↦ ∫ x in (0 : ℝ)..1,
      (realPeriodicMollify ε (periodicLift f) x - periodicLift f x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  let η : ℝ := Real.sqrt (δ / 16)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨φLp, g, hg_cont, hg_per, hae_φg, hnorm⟩ :=
    exists_continuous_approx_periodicLift f hη
  obtain ⟨ε₀, hε₀, hmol⟩ := tendsto_realPeriodicMollify_uniform hg_cont hg_per η hη
  refine ⟨ε₀, hε₀, fun {ε} hε hε_dist ↦ ?_⟩
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  have hε_mem : ε ∈ Set.Ioo 0 ε₀ :=
    ⟨hε_pos, by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist⟩
  have hae_sub : (fun x ↦ periodicLift f x - g x) =ᵐ[volume] periodicLift (f - φLp) := by
    filter_upwards [hae_φg, periodicLift_sub_ae f φLp] with x hx1 hx2
    linarith
  let u : ℝ → ℝ := fun x ↦ realPeriodicMollify ε (periodicLift (f - φLp)) x
  let v : ℝ → ℝ := fun x ↦ realPeriodicMollify ε g x - g x
  let w : ℝ → ℝ := fun x ↦ g x - periodicLift f x
  have hu_cont : Continuous u :=
    (contDiff_realPeriodicMollify ε (locallyIntegrable_periodicLift (f - φLp))).continuous
  have hv_cont : Continuous v :=
    (contDiff_realPeriodicMollify ε hg_cont.locallyIntegrable).continuous.sub hg_cont
  have hw_ae : w =ᵐ[volume] fun x ↦ -periodicLift (f - φLp) x :=
    hae_sub.symm.mono fun x hx ↦ by dsimp only [w] at hx ⊢; linarith
  have hw_int : IntervalIntegrable w volume 0 1 :=
    (intervalIntegrable_periodicLift (f - φLp) 0 1).neg.congr_ae (ae_restrict_of_ae hw_ae.symm)
  have hw2_int : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 1 :=
    (intervalIntegrable_periodicLift_sq (f - φLp) 0 1).congr_ae
      (ae_restrict_of_ae (hw_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [← hx, neg_sq]))
  have hu_bd := intervalIntegral_sq_convK_le (contDiff_periodicMollifyKernel ε).continuous
    (periodicMollifyKernel_nonneg ε) hε_pos (periodic_periodicLift (f - φLp))
    (locallyIntegrable_periodicLift (f - φLp))
    (locallyIntegrable_of_intervalIntegrable (intervalIntegrable_periodicLift_sq (f - φLp)))
  have hu_eq : (fun x ↦ u x ^ 2) = fun x ↦
      periodicKernelConv (periodicMollifyKernel ε) ε (periodicLift (f - φLp)) x ^ 2 :=
    funext fun x ↦ by simp [u, realPeriodicMollify_apply, periodicKernelConv_apply, hε_pos]
  have hu_le : ∫ x in (0 : ℝ)..1, u x ^ 2 ≤ ‖f - φLp‖ ^ 2 := by
    rw [hu_eq]
    refine hu_bd.2.trans_eq ?_
    rw [intervalIntegral_periodicMollifyKernel hε_pos, one_pow, one_mul,
      intervalIntegral_sq_periodicLift]
  have hv_le : ∫ x in (0 : ℝ)..1, v x ^ 2 ≤ η ^ 2 := by
    calc ∫ x in (0 : ℝ)..1, v x ^ 2
        ≤ ∫ _x in (0 : ℝ)..1, η ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one ((hv_cont.pow 2).intervalIntegrable 0 1)
            intervalIntegrable_const fun x _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hmol ε hε_mem x).le 2
      _ = η ^ 2 := by simp
  have hw_le : ∫ x in (0 : ℝ)..1, w x ^ 2 = ‖f - φLp‖ ^ 2 := by
    rw [← intervalIntegral_sq_periodicLift (f - φLp)]
    exact intervalIntegral.integral_congr_ae (hw_ae.mono fun x hx _ ↦ by rw [hx, neg_sq])
  have hsp1 := intervalIntegral_sq_add_le (hv_cont.intervalIntegrable 0 1) hw_int
    ((hv_cont.pow 2).intervalIntegrable 0 1) hw2_int
  have hsp2 := intervalIntegral_sq_add_le (hu_cont.intervalIntegrable 0 1)
    ((hv_cont.intervalIntegrable 0 1).add hw_int) ((hu_cont.pow 2).intervalIntegrable 0 1) hsp1.1
  have heq_f : ∀ x, realPeriodicMollify ε (periodicLift f) x - periodicLift f x =
    u x + (v x + w x) :=
    fun x ↦ by
      have h1 : periodicLift f =ᵐ[volume] periodicLift (f - φLp) + g := by
        filter_upwards [hae_sub] with y hy; dsimp only [Pi.add_apply]; linarith
      have hlin : realPeriodicMollify ε (periodicLift f) x = u x + realPeriodicMollify ε g x := by
        rw [realPeriodicMollify_congr_ae ε h1 x,
          realPeriodicMollify_add ε (locallyIntegrable_periodicLift (f -
            φLp)) hg_cont.locallyIntegrable
            x]
      dsimp only [u, v, w] at hlin ⊢; linarith
  have htot : ∫ x in (0 : ℝ)..1,
      (realPeriodicMollify ε (periodicLift f) x - periodicLift f x) ^ 2 ≤
      2 * ‖f - φLp‖ ^ 2 + 4 * η ^ 2 + 4 * ‖f - φLp‖ ^ 2 := by
    rw [intervalIntegral.integral_congr fun x _ ↦ congrArg (· ^ 2) (heq_f x)]
    linarith [hsp2.2, hsp1.2, hu_le, hv_le, hw_le]
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1,
      (realPeriodicMollify ε (periodicLift f) x - periodicLift f x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hη2 : η ^ 2 = δ / 16 := Real.sq_sqrt (by positivity)
  have hnorm2 : ‖f - φLp‖ ^ 2 < δ / 16 := by
    calc ‖f - φLp‖ ^ 2 < η ^ 2 := by nlinarith [norm_nonneg (f - φLp), hnorm]
      _ = δ / 16 := hη2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

private def commOp (ε : ℝ) (a h : ℝ → ℝ) (x : ℝ) : ℝ :=
  realPeriodicMollifyDeriv ε (fun y ↦ a y * h y) x - a x * realPeriodicMollifyDeriv ε h x -
    deriv a x * realPeriodicMollify ε h x

private theorem continuous_commOp {ε : ℝ} {a h : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hh : LocallyIntegrable h volume) : Continuous (commOp ε a h) :=
  ((continuous_realPeriodicMollifyDeriv ε (locallyIntegrable_mul_cont ha.continuous hh)).sub
    (ha.continuous.mul (continuous_realPeriodicMollifyDeriv ε hh))).sub
    ((ha.continuous_deriv le_rfl).mul (contDiff_realPeriodicMollify ε hh).continuous)

private theorem commOp_eq_add_of_ae {ε : ℝ} {a h h₁ h₂ : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hh₁ : LocallyIntegrable h₁ volume) (hh₂ : LocallyIntegrable h₂ volume)
    (hae : h =ᵐ[volume] fun x ↦ h₁ x + h₂ x) (x : ℝ) :
    commOp ε a h x = commOp ε a h₁ x + commOp ε a h₂ x := by
  have hae_mul : (fun y ↦ a y * h y) =ᵐ[volume] fun y ↦ a y * h₁ y + a y * h₂ y :=
    hae.mono fun y hy ↦ by dsimp only; rw [hy, mul_add]
  have hmul₁ := locallyIntegrable_mul_cont ha.continuous hh₁
  have hmul₂ := locallyIntegrable_mul_cont ha.continuous hh₂
  dsimp only [commOp]
  have hae_add : h =ᵐ[volume] h₁ + h₂ := hae
  have hae_madd : (fun y ↦ a y * h y) =ᵐ[volume]
      (fun y ↦ a y * h₁ y) + (fun y ↦ a y * h₂ y) := hae_mul
  rw [realPeriodicMollifyDeriv_congr_ae ε hae_madd x, realPeriodicMollifyDeriv_add ε hmul₁ hmul₂ x,
    realPeriodicMollifyDeriv_congr_ae ε hae_add x, realPeriodicMollifyDeriv_add ε hh₁ hh₂ x,
    realPeriodicMollify_congr_ae ε hae_add x, realPeriodicMollify_add ε hh₁ hh₂ x]
  ring

private theorem commOp_periodicLift_L2_le {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) {L C_K : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ y, |deriv a y| ≤ L)
    (hCK : ∀ {ε : ℝ}, 0 < ε → ∫ z in (-ε)..ε, |z * deriv (periodicMollifyKernel ε) z| ≤ C_K)
    {ε : ℝ} (hε : 0 < ε) (q : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    ∫ x in (0 : ℝ)..1, commOp ε a (periodicLift q) x ^ 2 ≤
      2 * ((L * C_K) ^ 2 + L ^ 2) * ‖q‖ ^ 2 := by
  let h := periodicLift q
  have hh_loc : LocallyIntegrable h volume := locallyIntegrable_periodicLift q
  have hh_abs_loc : LocallyIntegrable (fun y ↦ |h y|) volume :=
    locallyIntegrable_of_intervalIntegrable fun c d ↦
      (intervalIntegrable_periodicLift q c d).abs
  have hh2_loc : LocallyIntegrable (fun x ↦ |h x| ^ 2) volume :=
    locallyIntegrable_of_intervalIntegrable fun c d ↦
      (intervalIntegrable_periodicLift_sq q c d).congr fun x _ ↦ (sq_abs (h x)).symm
  let K₁ : ℝ → ℝ := fun z ↦ L * |z * deriv (periodicMollifyKernel ε) z|
  let K₂ : ℝ → ℝ := fun z ↦ L * periodicMollifyKernel ε z
  have hK_cont : Continuous (periodicMollifyKernel ε) :=
    (contDiff_periodicMollifyKernel ε).continuous
  have hKd_cont : Continuous (deriv (periodicMollifyKernel ε)) :=
    ((contDiff_periodicMollifyKernel ε).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_deriv
      le_rfl
  have hK₁_cont : Continuous K₁ := continuous_const.mul (continuous_id.mul hKd_cont).abs
  have hK₂_cont : Continuous K₂ := continuous_const.mul hK_cont
  have hcomm_pt : ∀ x : ℝ, |commOp ε a h x| ≤
      periodicKernelConv K₁ ε (fun y ↦ |h y|) x +
        periodicKernelConv K₂ ε (fun y ↦ |h y|) x := fun x ↦ by
    have hha := locallyIntegrable_mul_cont ha.continuous hh_loc
    have hax_eq : a x * realPeriodicMollifyDeriv ε h x =
        ∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * a x * h (x - z) := by
      simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    have hdiff_eq : realPeriodicMollifyDeriv ε (fun y ↦ a y * h y) x -
        a x * realPeriodicMollifyDeriv ε h x =
        ∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * (a (x - z) - a x) * h (x - z) := by
      simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte] at hax_eq ⊢
      rw [hax_eq, ← intervalIntegral.integral_sub
        (intervalIntegrable_kernel_mul_sub hKd_cont hha (-ε) ε x)
        ((intervalIntegrable_kernel_mul_sub hKd_cont hh_loc (-ε) ε x).const_mul (a x) |>.congr
          fun z _ ↦ by ring)]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    have hmvt : ∀ z : ℝ, |a (x - z) - a x| ≤ L * |z| := fun z ↦ by
      have hm := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ ha.differentiable_one t) (fun t _ ↦ by simpa [Real.norm_eq_abs] using hL t)
        (Set.mem_univ x) (Set.mem_univ (x - z))
      simpa only [Real.norm_eq_abs, show (x - z) - x = -z by ring, abs_neg] using hm
    have hbd1 : |realPeriodicMollifyDeriv ε (fun y ↦ a y * h y) x -
      a x * realPeriodicMollifyDeriv ε h x| ≤
        periodicKernelConv K₁ ε (fun y ↦ |h y|) x := by
      rw [hdiff_eq, periodicKernelConv_apply]
      have hi1 : IntervalIntegrable
          (fun z ↦ deriv (periodicMollifyKernel ε) z * (a (x - z) - a x) * h (x - z))
          volume (-ε) ε :=
        intervalIntegrable_kernel_mul_sub
          (hKd_cont.mul ((ha.continuous.comp (continuous_const.sub continuous_id)).sub
            continuous_const)) hh_loc (-ε) ε x
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
        (intervalIntegral.integral_mono_on (by linarith) hi1.abs
          (intervalIntegrable_kernel_mul_sub hK₁_cont hh_abs_loc (-ε) ε x) fun z _ ↦ ?_)
      dsimp only [K₁]; rw [abs_mul, abs_mul]
      calc |deriv (periodicMollifyKernel ε) z| * |a (x - z) - a x| * |h (x - z)|
          ≤ |deriv (periodicMollifyKernel ε) z| * (L * |z|) * |h (x - z)| := by gcongr; exact hmvt z
        _ = L * |z * deriv (periodicMollifyKernel ε) z| * |h (x - z)| := by rw [abs_mul]; ring
    have hbd2 : |deriv a x * realPeriodicMollify ε h x| ≤
        periodicKernelConv K₂ ε (fun y ↦ |h y|) x := by
      rw [abs_mul, realPeriodicMollify_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hε hn),
        periodicKernelConv_apply]
      refine (mul_le_mul (hL x) (intervalIntegral.abs_integral_le_integral_abs (by linarith))
        (abs_nonneg _) hL0).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((intervalIntegrable_kernel_mul_sub hK_cont hh_loc (-ε) ε x).abs.const_mul L)
        (intervalIntegrable_kernel_mul_sub hK₂_cont hh_abs_loc (-ε) ε x) fun z _ ↦ ?_
      dsimp only [K₂]; rw [abs_mul, abs_of_nonneg (periodicMollifyKernel_nonneg ε z)]; ring_nf; rfl
    exact (abs_sub _ _).trans (add_le_add hbd1 hbd2)
  have h1_bd := intervalIntegral_sq_convK_le hK₁_cont (fun _ ↦ by positivity) hε
    (fun y ↦ by dsimp only [h]; rw [periodic_periodicLift q y]) hh_abs_loc hh2_loc
  have h2_bd := intervalIntegral_sq_convK_le hK₂_cont
    (fun z ↦ mul_nonneg hL0 (periodicMollifyKernel_nonneg ε z)) hε
    (fun y ↦ by dsimp only [h]; rw [periodic_periodicLift q y]) hh_abs_loc hh2_loc
  have hI1 : ∫ z in (-ε)..ε, K₁ z ≤ L * C_K := by
    dsimp only [K₁]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCK hε) hL0
  have hI2 : ∫ z in (-ε)..ε, K₂ z = L := by
    dsimp only [K₂]; rw [intervalIntegral.integral_const_mul,
      intervalIntegral_periodicMollifyKernel hε, mul_one]
  have h_abs_int : ∫ x in (0 : ℝ)..1, |h x| ^ 2 = ‖q‖ ^ 2 := by
    simp_rw [sq_abs]; exact intervalIntegral_sq_periodicLift q
  have hle : ∫ x in (0 : ℝ)..1, commOp ε a h x ^ 2 ≤
      ∫ x in (0 : ℝ)..1,
        (2 * periodicKernelConv K₁ ε (fun y ↦ |h y|) x ^ 2 +
          2 * periodicKernelConv K₂ ε (fun y ↦ |h y|) x ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_commOp ha hh_loc).pow 2).intervalIntegrable 0 1)
      ((h1_bd.1.const_mul 2).add (h2_bd.1.const_mul 2)) fun x _ ↦ by
        have hsq : commOp ε a h x ^ 2 ≤
            (periodicKernelConv K₁ ε (fun y ↦ |h y|) x +
              periodicKernelConv K₂ ε (fun y ↦ |h y|) x) ^ 2 := by
          rw [← sq_abs (commOp ε a h x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcomm_pt x) 2
        nlinarith [sq_nonneg (periodicKernelConv K₁ ε (fun y ↦ |h y|) x -
          periodicKernelConv K₂ ε (fun y ↦ |h y|) x)]
  rw [intervalIntegral.integral_add (h1_bd.1.const_mul 2) (h2_bd.1.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  have hK1_sq : (∫ z in (-ε)..ε, K₁ z) ^ 2 ≤ (L * C_K) ^ 2 :=
    pow_le_pow_left₀ (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)
      hI1 2
  have h1_final : ∫ x in (0 : ℝ)..1, periodicKernelConv K₁ ε (fun y ↦ |h y|) x ^ 2 ≤
      (L * C_K) ^ 2 * ‖q‖ ^ 2 :=
    h1_bd.2.trans (by rw [h_abs_int]; exact mul_le_mul_of_nonneg_right hK1_sq (sq_nonneg _))
  have h2_final : ∫ x in (0 : ℝ)..1, periodicKernelConv K₂ ε (fun y ↦ |h y|) x ^ 2 ≤
      L ^ 2 * ‖q‖ ^ 2 :=
    h2_bd.2.trans_eq (by rw [hI2, h_abs_int])
  linarith

/-- $L^2([0, 1])$ Friedrichs commutator lemma for `a ∈ C^1` `1`-periodic and `f ∈ L^2`:
`∫ x in 0..1, ((K_ε' * (a f))(x) - a(x) (K_ε' * f)(x) - a'(x) (K_ε * f)(x))^2 → 0` as `ε → 0⁺`. -/
theorem tendsto_realPeriodicMollifyDeriv_mul_periodicLift_L2 {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hpa : Function.Periodic a 1) (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    Tendsto (fun ε ↦ ∫ x in (0 : ℝ)..1,
      (realPeriodicMollifyDeriv ε (fun y ↦ a y * periodicLift f y) x -
        a x * realPeriodicMollifyDeriv ε (periodicLift f) x -
        deriv a x * realPeriodicMollify ε (periodicLift f) x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L, hL0, hL⟩ := periodic_bounded (ha.continuous_deriv le_rfl) (periodic_deriv hpa)
  obtain ⟨C_K, _, hCK⟩ := exists_const_integral_abs_mul_deriv_periodicMollifyKernel
  let K_bd : ℝ := 2 * ((L * C_K) ^ 2 + L ^ 2) + 1
  have hK_bd : 0 < K_bd := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  let η : ℝ := Real.sqrt (δ / (4 * K_bd))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨φLp, g, hg_cont, hg_per, hae_φg, hnorm⟩ :=
    exists_continuous_approx_periodicLift f hη
  obtain ⟨ε₀, hε₀, hcomm_g⟩ :=
    tendsto_realPeriodicMollifyDeriv_mul_comm_uniform ha hpa hg_cont hg_per (Real.sqrt (δ / 8))
      (Real.sqrt_pos.mpr (by positivity))
  refine ⟨ε₀, hε₀, fun {ε} hε hε_dist ↦ ?_⟩
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  have hε_mem : ε ∈ Set.Ioo 0 ε₀ :=
    ⟨hε_pos, by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist⟩
  have hae_f : periodicLift f =ᵐ[volume] fun x ↦ periodicLift (f - φLp) x + g x := by
    filter_upwards [hae_φg, periodicLift_sub_ae f φLp] with x hx1 hx2
    linarith
  have h_comm_h_bd := commOp_periodicLift_L2_le ha hL0 hL hCK hε_pos (f - φLp)
  have h_comm_g_bd : ∫ x in (0 : ℝ)..1, commOp ε a g x ^ 2 ≤ δ / 8 := by
    have hg_int : IntervalIntegrable (fun x ↦ commOp ε a g x ^ 2) volume 0 1 :=
      ((continuous_commOp ha hg_cont.locallyIntegrable).pow 2).intervalIntegrable 0 1
    calc ∫ x in (0 : ℝ)..1, commOp ε a g x ^ 2
        ≤ ∫ _x in (0 : ℝ)..1, δ / 8 :=
          intervalIntegral.integral_mono_on zero_le_one hg_int intervalIntegrable_const
            fun x _ ↦ by
              rw [← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) (hcomm_g ε hε_mem x).le 2).trans_eq
                (Real.sq_sqrt (by positivity))
      _ = δ / 8 := by simp
  have hsp : ∫ x in (0 : ℝ)..1, commOp ε a (periodicLift f) x ^ 2 ≤
      2 * (∫ x in (0 : ℝ)..1, commOp ε a (periodicLift (f - φLp)) x ^ 2) +
        2 * ∫ x in (0 : ℝ)..1, commOp ε a g x ^ 2 := by
    have heq_fn : commOp ε a (periodicLift f) =
        fun x ↦ commOp ε a (periodicLift (f - φLp)) x + commOp ε a g x :=
      funext fun x ↦ commOp_eq_add_of_ae ha (locallyIntegrable_periodicLift (f - φLp))
        hg_cont.locallyIntegrable hae_f x
    rw [heq_fn]
    exact (intervalIntegral_sq_add_le
      ((continuous_commOp ha (locallyIntegrable_periodicLift (f - φLp))).intervalIntegrable 0 1)
      ((continuous_commOp ha hg_cont.locallyIntegrable).intervalIntegrable 0 1)
      (((continuous_commOp ha (locallyIntegrable_periodicLift (f - φLp))).pow 2).intervalIntegrable
        0 1)
      (((continuous_commOp ha hg_cont.locallyIntegrable).pow 2).intervalIntegrable 0 1)).2
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, commOp ε a (periodicLift f) x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hnorm2 : ‖f - φLp‖ ^ 2 < δ / (4 * K_bd) := by
    have hη2 : η ^ 2 = δ / (4 * K_bd) := Real.sq_sqrt (by positivity)
    nlinarith [norm_nonneg (f - φLp), hnorm]
  have hterm1 : 2 * (2 * ((L * C_K) ^ 2 + L ^ 2) * ‖f - φLp‖ ^ 2) < δ / 2 := by
    have hK_le : 2 * (2 * ((L * C_K) ^ 2 + L ^ 2)) ≤ 2 * K_bd := by dsimp only [K_bd]; linarith
    calc 2 * (2 * ((L * C_K) ^ 2 + L ^ 2) * ‖f - φLp‖ ^ 2)
        = (2 * (2 * ((L * C_K) ^ 2 + L ^ 2))) * ‖f - φLp‖ ^ 2 := by ring
      _ ≤ (2 * K_bd) * ‖f - φLp‖ ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
      _ < (2 * K_bd) * (δ / (4 * K_bd)) := mul_lt_mul_of_pos_left hnorm2 (by positivity)
      _ = δ / 2 := by field_simp [hK_bd.ne']; norm_num
  change dist (∫ x in (0 : ℝ)..1, commOp ε a (periodicLift f) x ^ 2) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end FriedrichsCommutator

end UnitAddTorus
