module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Polyatomic Maxwellian Distributions and Shifted Gaussians

Polyatomic velocity–internal-energy phase space `ℝ^d × ℝ^l` (modeled on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)`), scaled isotropic shifted Gaussian
densities built on `TauCeti.heatKernel`, two-temperature polyatomic Maxwellian distributions with
separate translational and internal temperatures (including the monoatomic boundary `l = 0`),
coordinate partial derivatives, polynomial-weighted integrability, and exact mass, momentum,
translational-energy, and internal-energy moment identities.

## Main declarations

* `KineticTheory.PhaseSpace`: Euclidean velocity–internal-energy phase space `ℝ^d × ℝ^l`.
* `KineticTheory.shiftedGaussian`, `KineticTheory.etaGaussian`, `KineticTheory.maxwellian`:
  scaled isotropic Gaussian on `ℝ^d`, internal-energy Gaussian factor on `ℝ^l`, and
  two-temperature polyatomic Maxwellian density on `ℝ^d × ℝ^l`.
* `KineticTheory.shiftedGaussian_pos`, `KineticTheory.contDiff_shiftedGaussian`,
  `KineticTheory.integrable_shiftedGaussian`, `KineticTheory.integral_shiftedGaussian`,
  `KineticTheory.hasFDerivAt_shiftedGaussian`, `KineticTheory.fderiv_shiftedGaussian_single`,
  `KineticTheory.fderiv_fderiv_shiftedGaussian_single`,
  `KineticTheory.integrable_norm_sub_pow_mul_shiftedGaussian`,
  `KineticTheory.integrable_norm_pow_mul_shiftedGaussian`,
  `KineticTheory.integral_shiftedGaussian_smul_sub`, `KineticTheory.integral_shiftedGaussian_smul`,
  `KineticTheory.integral_coord_sub_sq_mul_shiftedGaussian`,
  `KineticTheory.integral_norm_sub_sq_mul_shiftedGaussian`,
  `KineticTheory.integral_norm_sq_mul_shiftedGaussian`: analytic properties, derivatives, and
  moments of `shiftedGaussian`.
* `KineticTheory.maxwellian_pos`, `KineticTheory.contDiff_maxwellian`,
  `KineticTheory.integrable_maxwellian`, `KineticTheory.integrable_vel_norm_sub_pow_mul_maxwellian`,
  `KineticTheory.integrable_vel_norm_pow_mul_maxwellian`,
  `KineticTheory.integrable_eta_norm_pow_mul_maxwellian`,
  `KineticTheory.integrable_vel_smul_maxwellian`, `KineticTheory.integrable_eta_smul_maxwellian`,
  `KineticTheory.integral_maxwellian`, `KineticTheory.integral_vel_smul_maxwellian`,
  `KineticTheory.integral_eta_smul_maxwellian`,
  `KineticTheory.integral_vel_sub_norm_sq_mul_maxwellian`,
  `KineticTheory.integral_vel_norm_sq_mul_maxwellian`,
  `KineticTheory.integral_eta_norm_sq_mul_maxwellian`: positivity, smoothness, integrability,
  and exact mass, momentum, internal first-moment, translational-energy, and internal-energy
  moments of `maxwellian`.

## References

* Marlies Pirner, *A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic
  molecules*, arXiv:2501.04029 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KineticTheory

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

/-- Velocity–internal-energy phase space `ℝ^d × ℝ^l` for a polyatomic species with `d`
translational and `l` internal degrees of freedom. -/
abbrev PhaseSpace (d l : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)

private lemma integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (Integrable (fun x ↦ ∑ i ∈ s, f i x) μ) ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int_ih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    refine ⟨hfun ▸ ha_int.add hs_int_ih.1, ?_⟩
    rw [hfun, integral_add ha_int hs_int_ih.1, hs_int_ih.2, Finset.sum_insert ha]

/-! ### 1. Scaled Gaussian densities -/

section ShiftedGaussian

/-- Scaled isotropic Gaussian density on `ℝ^d` with mean `u`, variance `σ`, and unit mass:
`(2π σ)^(-d/2) exp(-‖v - u‖² / (2 σ))` for `σ > 0`, guarded to `0` otherwise. -/
def shiftedGaussian (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < σ then TauCeti.heatKernel (σ / 2) (v - u) else 0

/-- Defining formula for `shiftedGaussian`. -/
theorem shiftedGaussian_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussian d u σ v = if 0 < σ then TauCeti.heatKernel (σ / 2) (v - u) else 0 := rfl

/-- Pointwise evaluation of `shiftedGaussian` for positive variance `σ > 0`. -/
@[grind =]
theorem shiftedGaussian_of_pos {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussian d u σ v =
      (2 * π * σ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * σ)) := by
  rw [shiftedGaussian_def, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h),
    TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  congr 2 <;> ring

/-- Pointwise vanishing of `shiftedGaussian` for nonpositive variance `σ ≤ 0`. -/
theorem shiftedGaussian_of_nonpos {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : σ ≤ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussian d u σ v = 0 := by
  rw [shiftedGaussian_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ.not_gt)]

/-- Zero-dimensional evaluation: `shiftedGaussian 0 u σ η = 1` for `σ > 0`. -/
@[simp]
theorem shiftedGaussian_zero_dim (u : EuclideanSpace ℝ (Fin 0)) {σ : ℝ} (hσ : 0 < σ)
    (η : EuclideanSpace ℝ (Fin 0)) :
    shiftedGaussian 0 u σ η = 1 := by
  rw [shiftedGaussian_of_pos hσ, Subsingleton.elim (η - u) 0]
  simp

/-- Positivity of `shiftedGaussian` for `σ > 0`. -/
theorem shiftedGaussian_pos {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 < shiftedGaussian d u σ v := by
  rw [shiftedGaussian_def, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
  exact TauCeti.heatKernel_pos (half_pos hσ) (v - u)

/-- Smoothness of `shiftedGaussian` of every order `k`. -/
theorem contDiff_shiftedGaussian (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (shiftedGaussian d u σ) := by
  by_cases hσ : 0 < σ
  · have hfun : shiftedGaussian d u σ = fun v ↦ TauCeti.heatKernel (σ / 2) (v - u) :=
      funext fun v ↦ by rw [shiftedGaussian_def, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
    rw [hfun]
    exact (TauCeti.contDiff_heatKernel (σ / 2)).comp (contDiff_id.sub contDiff_const)
  · have hfun : shiftedGaussian d u σ = fun _ ↦ (0 : ℝ) :=
      funext fun v ↦ by rw [shiftedGaussian_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ)]
    rw [hfun]
    exact contDiff_const

/-- Integrability of `shiftedGaussian` on `ℝ^d`. -/
theorem integrable_shiftedGaussian (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (shiftedGaussian d u σ) := by
  by_cases hσ : 0 < σ
  · have hfun : shiftedGaussian d u σ = fun v ↦ TauCeti.heatKernel (σ / 2) (v - u) :=
      funext fun v ↦ by rw [shiftedGaussian_def, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
    rw [hfun]
    exact (TauCeti.integrable_heatKernel (half_pos hσ)).comp_sub_right u
  · have hfun : shiftedGaussian d u σ = fun _ ↦ (0 : ℝ) :=
      funext fun v ↦ by rw [shiftedGaussian_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ)]
    rw [hfun]
    exact integrable_zero _ _ _

/-- Total mass of `shiftedGaussian` equals `1` for `σ > 0`. -/
@[simp]
theorem integral_shiftedGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    ∫ v, shiftedGaussian d u σ v = 1 := by
  have hfun : shiftedGaussian d u σ = fun v ↦ TauCeti.heatKernel (σ / 2) (v - u) :=
    funext fun v ↦ by rw [shiftedGaussian_def, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
  rw [hfun, integral_sub_right_eq_self (f := fun v ↦ TauCeti.heatKernel (σ / 2) v) u,
    TauCeti.integral_heatKernel (half_pos hσ)]

/-- Fréchet derivative of `shiftedGaussian`:
`D(G_{u,σ})(v)(w) = -(⟨v - u, w⟩ / σ) * G_{u,σ}(v)`. -/
theorem hasFDerivAt_shiftedGaussian {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (shiftedGaussian d u σ)
      ((-(shiftedGaussian d u σ v / σ)) • innerSL ℝ (v - u)) v := by
  have hfun : shiftedGaussian d u σ =
      fun w ↦ (2 * π * σ) ^ (-(d : ℝ) / 2) * Real.exp (-‖w - u‖ ^ 2 / (2 * σ)) :=
    funext fun w ↦ shiftedGaussian_of_pos hσ w
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w - u‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (v - u)) v := by
    have hgrad := TauCeti.hasGradientAt_norm_sq_sub u v
    rw [hasGradientAt_iff_hasFDerivAt] at hgrad
    convert hgrad using 1
    ext w
    simp
  have hexp_arg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w - u‖ ^ 2 / (2 * σ))
      ((-1 / (2 * σ)) • ((2 : ℝ) • innerSL ℝ (v - u))) v := by
    have h := hsq.const_mul (-1 / (2 * σ))
    convert h using 1
    funext w; ring
  have hfull := (hexp_arg.exp).const_mul ((2 * π * σ) ^ (-(d : ℝ) / 2))
  have hv_eval : shiftedGaussian d u σ v =
      (2 * π * σ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * σ)) :=
    shiftedGaussian_of_pos (u := u) hσ v
  rw [hv_eval, hfun]
  convert hfull using 1
  ext w
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [hσ.ne']

/-- Coordinate partial derivative of `shiftedGaussian`:
`∂_i G_{u,σ}(v) = -((v i - u i) / σ) * G_{u,σ}(v)`. -/
theorem fderiv_shiftedGaussian_single {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (shiftedGaussian d u σ) v (EuclideanSpace.single i 1) =
      -((v i - u i) / σ) * shiftedGaussian d u σ v := by
  rw [(hasFDerivAt_shiftedGaussian hσ v).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, PiLp.sub_apply, starRingEnd_apply, star_trivial]
  ring

/-- Second coordinate partial derivative of `shiftedGaussian` along index `i`:
`∂_i (∂_i G_{u,σ})(v) = ((v i - u i)² / σ² - 1 / σ) * G_{u,σ}(v)`. -/
theorem fderiv_fderiv_shiftedGaussian_single {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hσ : 0 < σ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun w ↦ fderiv ℝ (shiftedGaussian d u σ) w (EuclideanSpace.single i 1)) v
        (EuclideanSpace.single i 1) =
      (((v i - u i) ^ 2 / σ ^ 2 - 1 / σ) * shiftedGaussian d u σ v) := by
  have hfun : (fun w ↦ fderiv ℝ (shiftedGaussian d u σ) w (EuclideanSpace.single i 1)) =
      fun w ↦ (-((w i - u i) / σ)) * shiftedGaussian d u σ w :=
    funext fun w ↦ fderiv_shiftedGaussian_single hσ w i
  rw [hfun]
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -((w i - u i) / σ))
      ((-σ⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) i) v := by
    have hp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).sub_const (u i)
    have hd := hp.const_mul (-σ⁻¹)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [PiLp.proj_apply]
    ring
  have h2 := hasFDerivAt_shiftedGaussian (u := u) hσ v
  rw [(h1.fun_mul h2).fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, PiLp.proj_apply, PiLp.single_apply, ite_true, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, PiLp.sub_apply, starRingEnd_apply, star_trivial]
  field_simp [hσ.ne']
  ring

private lemma rpow_mul_exp_neg_sq_le (p : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ^ p * Real.exp (-a * r ^ 2) ≤ C := by
  refine ⟨max 1 ((p.factorial : ℝ) / a ^ p), fun r hr ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · have h1 : r ^ p ≤ 1 := pow_le_one₀ hr hr1
    have h2 : Real.exp (-a * r ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    have hprod : r ^ p * Real.exp (-a * r ^ 2) ≤ 1 := by
      nlinarith [pow_nonneg hr p, (Real.exp_pos (-a * r ^ 2)).le]
    exact hprod.trans (le_max_left _ _)
  · push Not at hr1
    have hr2 : r ^ p ≤ (r ^ 2) ^ p := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hr1.le (by omega)
    have hexp := Real.pow_div_factorial_le_exp (a * r ^ 2) (by positivity) p
    have hmul : (a * r ^ 2) ^ p * Real.exp (-a * r ^ 2) ≤ (p.factorial : ℝ) := by
      have hpos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      have h1 : (a * r ^ 2) ^ p ≤ Real.exp (a * r ^ 2) * (p.factorial : ℝ) :=
        (div_le_iff₀ hpos).mp hexp
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-a * r ^ 2)).le
      have hcancel : Real.exp (a * r ^ 2) * Real.exp (-a * r ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hrhs : Real.exp (a * r ^ 2) * (p.factorial : ℝ) * Real.exp (-a * r ^ 2) =
          (p.factorial : ℝ) := by
        calc Real.exp (a * r ^ 2) * (p.factorial : ℝ) * Real.exp (-a * r ^ 2)
            = (p.factorial : ℝ) * (Real.exp (a * r ^ 2) * Real.exp (-a * r ^ 2)) := by ring
          _ = (p.factorial : ℝ) := by rw [hcancel, mul_one]
      linarith
    have hstep : r ^ p * Real.exp (-a * r ^ 2) ≤ (p.factorial : ℝ) / a ^ p := by
      rw [le_div_iff₀ (pow_pos ha p)]
      calc r ^ p * Real.exp (-a * r ^ 2) * a ^ p
          = a ^ p * r ^ p * Real.exp (-a * r ^ 2) := by ring
        _ ≤ a ^ p * (r ^ 2) ^ p * Real.exp (-a * r ^ 2) := by gcongr
        _ = (a * r ^ 2) ^ p * Real.exp (-a * r ^ 2) := by rw [mul_pow]
        _ ≤ (p.factorial : ℝ) := hmul
    exact hstep.trans (le_max_right _ _)

/-- Polynomial-weighted Gaussian integrability:
`‖v - u‖^p * G_{u,σ}(v)` is integrable for every `p : ℕ`. -/
theorem integrable_norm_sub_pow_mul_shiftedGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (p : ℕ) :
    Integrable (fun v ↦ ‖v - u‖ ^ p * shiftedGaussian d u σ v) := by
  have hfun : (fun v ↦ ‖v - u‖ ^ p * shiftedGaussian d u σ v) =
      fun v ↦ ‖v - u‖ ^ p * TauCeti.heatKernel (σ / 2) (v - u) :=
    funext fun v ↦ by rw [shiftedGaussian_def, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
  rw [hfun]
  have h0 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ p * TauCeti.heatKernel (σ / 2) w) := by
    obtain ⟨C, hC⟩ := rpow_mul_exp_neg_sq_le p (a := 1 / (4 * σ)) (by positivity)
    set K : ℝ := (2 * π * σ) ^ (-(d : ℝ) / 2) / (4 * π * σ) ^ (-(d : ℝ) / 2)
    have hK_nonneg : 0 ≤ K := by positivity
    have hK_int :=
      TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) (t := σ) hσ
    have hdom := hK_int.const_mul (C * K)
    have hmeas : AEStronglyMeasurable
        (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ p * TauCeti.heatKernel (σ / 2) w) volume :=
      ((continuous_norm.pow p).mul
        (TauCeti.contDiff_heatKernel (σ / 2) (k := 0)).continuous).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun w ↦ ?_)
    have hnonneg : 0 ≤ ‖w‖ ^ p * TauCeti.heatKernel (σ / 2) w :=
      mul_nonneg (pow_nonneg (norm_nonneg w) p) (TauCeti.heatKernel_pos (half_pos hσ) w).le
    rw [Real.norm_of_nonneg hnonneg, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
      finrank_euclideanSpace_fin]
    have h2 : 4 * π * (σ / 2) = 2 * π * σ := by ring
    have hexp_split : Real.exp (-‖w‖ ^ 2 / (4 * (σ / 2))) =
        Real.exp (-(1 / (4 * σ)) * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (4 * σ)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
    rw [h2, hexp_split]
    have hbound := hC ‖w‖ (norm_nonneg w)
    have hK_eq : (2 * π * σ) ^ (-(d : ℝ) / 2) = K * (4 * π * σ) ^ (-(d : ℝ) / 2) := by
      dsimp only [K]
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne']
    set Hw : ℝ := (4 * π * σ) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * σ))
    calc ‖w‖ ^ p * ((2 * π * σ) ^ (-(d : ℝ) / 2) *
          (Real.exp (-(1 / (4 * σ)) * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (4 * σ))))
        = (‖w‖ ^ p * Real.exp (-(1 / (4 * σ)) * ‖w‖ ^ 2)) * (K * Hw) := by
            dsimp only [Hw]; rw [hK_eq]; ring
      _ ≤ C * (K * Hw) := by
            have hHw : 0 ≤ Hw := by dsimp only [Hw]; positivity
            exact mul_le_mul_of_nonneg_right hbound (mul_nonneg hK_nonneg hHw)
      _ = C * K * Hw := by ring
  exact h0.comp_sub_right u

/-- Raw polynomial-weighted Gaussian integrability:
`‖v‖^p * G_{u,σ}(v)` is integrable for every `p : ℕ`. -/
theorem integrable_norm_pow_mul_shiftedGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (p : ℕ) :
    Integrable (fun v ↦ ‖v‖ ^ p * shiftedGaussian d u σ v) := by
  have hmeas : AEStronglyMeasurable (fun v ↦ ‖v‖ ^ p * shiftedGaussian d u σ v) volume :=
    ((continuous_norm.pow p).mul
      (contDiff_shiftedGaussian d u σ (k := 0)).continuous).aestronglyMeasurable
  have hdom := ((integrable_norm_sub_pow_mul_shiftedGaussian u hσ p).const_mul ((2 : ℝ) ^ p)).add
    ((integrable_shiftedGaussian d u σ).const_mul ((2 * ‖u‖) ^ p))
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  have hg : 0 < shiftedGaussian d u σ v := shiftedGaussian_pos hσ v
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) p) hg.le)]
  have htri : ‖v‖ ≤ ‖u‖ + ‖v - u‖ := norm_le_insert' v u
  have hp_bound : ‖v‖ ^ p ≤ (2 : ℝ) ^ p * ‖v - u‖ ^ p + (2 * ‖u‖) ^ p := by
    by_cases hcmp : ‖u‖ ≤ ‖v - u‖
    · have hle : ‖v‖ ≤ 2 * ‖v - u‖ := by linarith
      have hpow : ‖v‖ ^ p ≤ (2 * ‖v - u‖) ^ p := pow_le_pow_left₀ (norm_nonneg v) hle p
      rw [mul_pow] at hpow
      linarith [pow_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (norm_nonneg u)) p]
    · push Not at hcmp
      have hle : ‖v‖ ≤ 2 * ‖u‖ := by linarith
      have hpow : ‖v‖ ^ p ≤ (2 * ‖u‖) ^ p := pow_le_pow_left₀ (norm_nonneg v) hle p
      linarith [mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) p)
        (pow_nonneg (norm_nonneg (v - u)) p)]
  dsimp only [Pi.add_apply]
  calc ‖v‖ ^ p * shiftedGaussian d u σ v
      ≤ ((2 : ℝ) ^ p * ‖v - u‖ ^ p + (2 * ‖u‖) ^ p) * shiftedGaussian d u σ v :=
        mul_le_mul_of_nonneg_right hp_bound hg.le
    _ = (2 : ℝ) ^ p * (‖v - u‖ ^ p * shiftedGaussian d u σ v) +
        (2 * ‖u‖) ^ p * shiftedGaussian d u σ v := by ring

/-- Centered coordinate integrability: `(v i - u i) * G_{u,σ}(v)` is integrable. -/
theorem integrable_coord_sub_mul_shiftedGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (i : Fin d) :
    Integrable (fun v ↦ (v i - u i) * shiftedGaussian d u σ v) := by
  have h1 := integrable_norm_sub_pow_mul_shiftedGaussian u hσ 1
  have hmeas : AEStronglyMeasurable (fun v ↦ (v i - u i) * shiftedGaussian d u σ v) volume :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
      (contDiff_shiftedGaussian d u σ (k := 0)).continuous)).aestronglyMeasurable
  refine h1.mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (shiftedGaussian_pos hσ v), pow_one]
  refine mul_le_mul_of_nonneg_right ?_ (shiftedGaussian_pos hσ v).le
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - u) i

/-- Centered first-moment vector integrability: `G_{u,σ}(v) • (v - u)` is integrable. -/
theorem integrable_shiftedGaussian_smul_sub {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun v ↦ shiftedGaussian d u σ v • (v - u)) := by
  have h1 := integrable_norm_sub_pow_mul_shiftedGaussian u hσ 1
  have hmeas : AEStronglyMeasurable (fun v ↦ shiftedGaussian d u σ v • (v - u)) volume :=
    ((contDiff_shiftedGaussian d u σ (k := 0)).continuous.smul
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  refine h1.mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (shiftedGaussian_pos hσ v).le, pow_one, mul_comm]

/-- First-moment vector integrability: `G_{u,σ}(v) • v` is integrable. -/
theorem integrable_shiftedGaussian_smul {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun v ↦ shiftedGaussian d u σ v • v) := by
  have h1 := (integrable_shiftedGaussian_smul_sub u hσ).add
    ((integrable_shiftedGaussian d u σ).smul_const u)
  refine h1.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [smul_sub]

/-- Centered first moment of `shiftedGaussian` vanishes: `∫ G_{u,σ}(v) • (v - u) dv = 0`. -/
theorem integral_shiftedGaussian_smul_sub {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ v, shiftedGaussian d u σ v • (v - u) = 0 := by
  have hfun : (fun v ↦ shiftedGaussian d u σ v • (v - u)) =
      fun v ↦ TauCeti.heatKernel (σ / 2) (v - u) • (v - u) :=
    funext fun v ↦ by rw [shiftedGaussian_def, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
  rw [hfun, integral_sub_right_eq_self (f := fun w ↦ TauCeti.heatKernel (σ / 2) w • w) u]
  have hneg : ∫ w : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (σ / 2) w • w =
      -(∫ w : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (σ / 2) w • w) := by
    calc ∫ w : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (σ / 2) w • w
        = ∫ w : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (σ / 2) (-w) • (-w) :=
          (integral_neg_eq_self (fun w ↦ TauCeti.heatKernel (σ / 2) w • w) volume).symm
      _ = ∫ w : EuclideanSpace ℝ (Fin d), -(TauCeti.heatKernel (σ / 2) w • w) := by
          congr 1; funext w; simp [TauCeti.heatKernel_neg]
      _ = -(∫ w : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (σ / 2) w • w) := integral_neg _
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hneg
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
  linarith

/-- Mean velocity of `shiftedGaussian`: `∫ G_{u,σ}(v) • v dv = u`. -/
@[simp]
theorem integral_shiftedGaussian_smul {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ v, shiftedGaussian d u σ v • v = u := by
  have hsplit : (fun v ↦ shiftedGaussian d u σ v • v) =
      fun v ↦ shiftedGaussian d u σ v • (v - u) + shiftedGaussian d u σ v • u :=
    funext fun v ↦ by simp [smul_sub]
  rw [hsplit, integral_add (integrable_shiftedGaussian_smul_sub u hσ)
      ((integrable_shiftedGaussian d u σ).smul_const u),
    integral_shiftedGaussian_smul_sub u hσ, zero_add, integral_smul_const,
    integral_shiftedGaussian u hσ, one_smul]

private lemma fderiv_coord_sub_single {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ w i - u i) v (EuclideanSpace.single i 1) = 1 := by
  have h : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w i - u i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).sub_const (u i)
  rw [h.fderiv]
  simp [PiLp.proj_apply]

/-- Coordinate variance of `shiftedGaussian`: `∫ (v i - u i)² * G_{u,σ}(v) dv = σ`. -/
theorem integral_coord_sub_sq_mul_shiftedGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (i : Fin d) :
    ∫ v, (v i - u i) ^ 2 * shiftedGaussian d u σ v = σ := by
  have hg_int : Integrable (fun v ↦ (v i - u i) * shiftedGaussian d u σ v) :=
    integrable_coord_sub_mul_shiftedGaussian u hσ i
  have hf'g_int : Integrable (fun v ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ w i - u i) v (EuclideanSpace.single i 1) *
        shiftedGaussian d u σ v) := by
    simpa [fderiv_coord_sub_single u] using integrable_shiftedGaussian d u σ
  have hfg'_int : Integrable (fun v ↦ (v i - u i) *
      fderiv ℝ (shiftedGaussian d u σ) v (EuclideanSpace.single i 1)) := by
    have hrew : (fun v ↦ (v i - u i) *
        fderiv ℝ (shiftedGaussian d u σ) v (EuclideanSpace.single i 1)) =
        fun v ↦ -(σ⁻¹) * ((v i - u i) ^ 2 * shiftedGaussian d u σ v) := by
      funext v
      rw [fderiv_shiftedGaussian_single hσ v i]
      ring
    rw [hrew]
    have hsq_int : Integrable (fun v ↦ (v i - u i) ^ 2 * shiftedGaussian d u σ v) := by
      refine (integrable_norm_sub_pow_mul_shiftedGaussian u hσ 2).mono' ?_
        (Filter.Eventually.of_forall fun v ↦ ?_)
      · exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).pow 2).mul
          (contDiff_shiftedGaussian d u σ (k := 0)).continuous).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (shiftedGaussian_pos hσ v).le)]
        refine mul_le_mul_of_nonneg_right ?_ (shiftedGaussian_pos hσ v).le
        have hle := PiLp.norm_apply_le (v - u) i
        rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
        nlinarith [sq_abs (v i - u i), abs_nonneg (v i - u i)]
    exact hsq_int.const_mul (-(σ⁻¹))
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun w : EuclideanSpace ℝ (Fin d) ↦ w i - u i)
    (g := shiftedGaussian d u σ) (v := EuclideanSpace.single i 1)
    hf'g_int hfg'_int hg_int
    (fun x _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const (u i)))
    (fun x _ ↦ (hasFDerivAt_shiftedGaussian hσ x).differentiableAt)
  simp_rw [fderiv_shiftedGaussian_single hσ, fderiv_coord_sub_single u, one_mul] at hibp
  rw [integral_shiftedGaussian u hσ] at hibp
  have hlhs : (fun v : EuclideanSpace ℝ (Fin d) ↦ (v i - u i) * (-((v i - u i) / σ) *
      shiftedGaussian d u σ v)) =
      fun v ↦ -(σ⁻¹) * ((v i - u i) ^ 2 * shiftedGaussian d u σ v) := by
    funext v; ring
  rw [hlhs, integral_const_mul] at hibp
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne] at hibp ⊢
  linarith

/-- Total centered second moment of `shiftedGaussian`:
`∫ ‖v - u‖² * G_{u,σ}(v) dv = d * σ`. -/
@[simp]
theorem integral_norm_sub_sq_mul_shiftedGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ v, ‖v - u‖ ^ 2 * shiftedGaussian d u σ v = (d : ℝ) * σ := by
  have hsum : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2 * shiftedGaussian d u σ v) =
      fun v ↦ ∑ i : Fin d, (v i - u i) ^ 2 * shiftedGaussian d u σ v := by
    funext v
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    congr 1; funext i; simp [PiLp.sub_apply]
  have hint : ∀ i : Fin d, Integrable (fun v ↦ (v i - u i) ^ 2 * shiftedGaussian d u σ v) := by
    intro i
    refine (integrable_norm_sub_pow_mul_shiftedGaussian u hσ 2).mono' ?_
      (Filter.Eventually.of_forall fun v ↦ ?_)
    · exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).pow 2).mul
        (contDiff_shiftedGaussian d u σ (k := 0)).continuous).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (shiftedGaussian_pos hσ v).le)]
      refine mul_le_mul_of_nonneg_right ?_ (shiftedGaussian_pos hσ v).le
      have hle := PiLp.norm_apply_le (v - u) i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
      nlinarith [sq_abs (v i - u i), abs_nonneg (v i - u i)]
  rw [hsum, (integral_finset_sum_aux Finset.univ (fun i _ ↦ hint i)).2]
  simp [integral_coord_sub_sq_mul_shiftedGaussian u hσ]

/-- Raw second moment of `shiftedGaussian`:
`∫ ‖v‖² * G_{u,σ}(v) dv = ‖u‖² + d * σ`. -/
theorem integral_norm_sq_mul_shiftedGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ v, ‖v‖ ^ 2 * shiftedGaussian d u σ v = ‖u‖ ^ 2 + (d : ℝ) * σ := by
  have hexpand : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v‖ ^ 2 * shiftedGaussian d u σ v =
        (‖v - u‖ ^ 2 * shiftedGaussian d u σ v +
          2 * ⟪u, shiftedGaussian d u σ v • (v - u)⟫) +
          ‖u‖ ^ 2 * shiftedGaussian d u σ v := by
    intro v
    have hv : v = (v - u) + u := (sub_add_cancel v u).symm
    have hnorm : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪v - u, u⟫ + ‖u‖ ^ 2 := by
      conv_lhs => rw [hv]
      rw [norm_add_sq_real]
    rw [hnorm, inner_smul_right, real_inner_comm]
    ring
  have hint1 := integrable_norm_sub_pow_mul_shiftedGaussian u hσ 2
  have hint2 : Integrable (fun v ↦ 2 * ⟪u, shiftedGaussian d u σ v • (v - u)⟫) := by
    have h := (innerSL ℝ u).integrable_comp (integrable_shiftedGaussian_smul_sub u hσ)
    refine (h.const_mul 2).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp [innerSL_apply_apply, inner_smul_right]
  have hint3 := (integrable_shiftedGaussian d u σ).const_mul (‖u‖ ^ 2)
  have hmid : ∫ v, ⟪u, shiftedGaussian d u σ v • (v - u)⟫ = 0 := by
    have h := (innerSL ℝ u).integral_comp_comm (integrable_shiftedGaussian_smul_sub u hσ)
    simp only [innerSL_apply_apply, integral_shiftedGaussian_smul_sub u hσ, inner_zero_right] at h
    exact h
  have h1 := integral_add (hint1.add hint2) hint3
  have h2 := integral_add hint1 hint2
  dsimp only [Pi.add_apply] at h1 h2
  calc ∫ v, ‖v‖ ^ 2 * shiftedGaussian d u σ v
      = ∫ v, ((‖v - u‖ ^ 2 * shiftedGaussian d u σ v +
          2 * ⟪u, shiftedGaussian d u σ v • (v - u)⟫) +
          ‖u‖ ^ 2 * shiftedGaussian d u σ v) :=
        integral_congr_ae (Filter.Eventually.of_forall hexpand)
    _ = (∫ v, (‖v - u‖ ^ 2 * shiftedGaussian d u σ v +
          2 * ⟪u, shiftedGaussian d u σ v • (v - u)⟫)) +
          ∫ v, ‖u‖ ^ 2 * shiftedGaussian d u σ v := h1
    _ = (∫ v, ‖v - u‖ ^ 2 * shiftedGaussian d u σ v) +
          (∫ v, 2 * ⟪u, shiftedGaussian d u σ v • (v - u)⟫) +
          ∫ v, ‖u‖ ^ 2 * shiftedGaussian d u σ v := by rw [h2]
    _ = ‖u‖ ^ 2 + (d : ℝ) * σ := by
        rw [integral_norm_sub_sq_mul_shiftedGaussian u hσ, integral_const_mul, hmid, mul_zero,
          add_zero, integral_const_mul, integral_shiftedGaussian u hσ, mul_one]
        ring

end ShiftedGaussian

/-! ### 2. Polyatomic two-temperature Maxwellian on `ℝ^d × ℝ^l` -/

section PolyatomicMaxwellian

/-- Internal-energy Gaussian factor on `ℝ^l`: equals `shiftedGaussian l 0 (Θ / m)` when `l ≠ 0`
and `shiftedGaussian 0 0 1` (`= 1`) when `l = 0`. -/
def etaGaussian (l : ℕ) (m Θ : ℝ) (η : EuclideanSpace ℝ (Fin l)) : ℝ :=
  shiftedGaussian l 0 (if l = 0 then 1 else Θ / m) η

/-- Defining formula for `etaGaussian`. -/
theorem etaGaussian_def (l : ℕ) (m Θ : ℝ) :
    etaGaussian l m Θ = shiftedGaussian l 0 (if l = 0 then 1 else Θ / m) := rfl

private lemma etaVar_pos {l : ℕ} {m Θ : ℝ} (hm : 0 < m) (hΘ : l = 0 ∨ 0 < Θ) :
    0 < (if l = 0 then (1 : ℝ) else Θ / m) := by
  by_cases hl : l = 0
  · simp [hl]
  · simp [hl, div_pos (hΘ.resolve_left hl) hm]

/-- Zero-dimensional internal Gaussian factor equals `1`. -/
@[simp, grind =]
theorem etaGaussian_zero_dim (m Θ : ℝ) (η : EuclideanSpace ℝ (Fin 0)) :
    etaGaussian 0 m Θ η = 1 := by
  change shiftedGaussian 0 0 (if 0 = 0 then 1 else Θ / m) η = 1
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  exact shiftedGaussian_zero_dim 0 one_pos η

/-- Pointwise formula for `etaGaussian` when `l ≠ 0`. -/
theorem etaGaussian_of_ne_zero {l : ℕ} (hl : l ≠ 0) (m Θ : ℝ) (η : EuclideanSpace ℝ (Fin l)) :
    etaGaussian l m Θ η = shiftedGaussian l 0 (Θ / m) η := by
  change shiftedGaussian l 0 (if l = 0 then 1 else Θ / m) η = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]

private lemma integral_etaGaussian {l : ℕ} {m Θ : ℝ} (hm : 0 < m) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ η, etaGaussian l m Θ η = 1 := by
  rw [etaGaussian_def]
  exact integral_shiftedGaussian 0 (etaVar_pos hm hΘ)

/-- Two-temperature polyatomic Maxwellian density on `PhaseSpace d l = ℝ^d × ℝ^l`:
for `l > 0`,
`M(v, η) = n * (2π (Λ/m))^(-d/2) * (2π (Θ/m))^(-l/2) * exp(-m‖v - u‖²/(2Λ) - m‖η‖²/(2Θ))`;
for a monoatomic species `l = 0`, `etaGaussian 0 m Θ η = 1`, so `M(v, η)` reduces to the
monoatomic Maxwellian `n * (2π (Λ/m))^(-d/2) * exp(-m‖v - u‖²/(2Λ))`. -/
def maxwellian (d l : ℕ) (n m : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Λ Θ : ℝ)
    (z : PhaseSpace d l) : ℝ :=
  (n * shiftedGaussian d u (Λ / m) z.1) * etaGaussian l m Θ z.2

/-- Defining formula for `maxwellian`. -/
theorem maxwellian_def (d l : ℕ) (n m : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Λ Θ : ℝ) :
    maxwellian d l n m u Λ Θ =
      fun z ↦ (n * shiftedGaussian d u (Λ / m) z.1) * etaGaussian l m Θ z.2 := rfl

/-- Pointwise evaluation formula for `maxwellian`. -/
@[grind =]
theorem maxwellian_apply (d l : ℕ) (n m : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Λ Θ : ℝ)
    (z : PhaseSpace d l) :
    maxwellian d l n m u Λ Θ z =
      (n * shiftedGaussian d u (Λ / m) z.1) * etaGaussian l m Θ z.2 := rfl

/-- Explicit exponential formula for `maxwellian` when `m > 0`, `Λ > 0`, and
(`l = 0` or `Θ > 0`). -/
theorem maxwellian_eq_exp {d l : ℕ} {n m : ℝ} (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d))
    {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (z : PhaseSpace d l) :
    maxwellian d l n m u Λ Θ z =
      n * (2 * π * (Λ / m)) ^ (-(d : ℝ) / 2) *
        (if l = 0 then 1 else (2 * π * (Θ / m)) ^ (-(l : ℝ) / 2)) *
        Real.exp (-‖z.1 - u‖ ^ 2 / (2 * (Λ / m)) -
          if l = 0 then 0 else ‖z.2‖ ^ 2 / (2 * (Θ / m))) := by
  have hσv : 0 < Λ / m := div_pos hΛ hm
  by_cases hl : l = 0
  · subst hl
    rw [maxwellian_apply, etaGaussian_zero_dim, shiftedGaussian_of_pos hσv]
    simp only [ite_true, mul_one, sub_zero]
    ring
  · have hΘpos : 0 < Θ := hΘ.resolve_left hl
    have hση : 0 < Θ / m := div_pos hΘpos hm
    rw [maxwellian_apply, etaGaussian_of_ne_zero hl, shiftedGaussian_of_pos hσv,
      shiftedGaussian_of_pos hση]
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hl), sub_zero]
    have hexp : Real.exp (-‖z.1 - u‖ ^ 2 / (2 * (Λ / m)) - ‖z.2‖ ^ 2 / (2 * (Θ / m))) =
        Real.exp (-‖z.1 - u‖ ^ 2 / (2 * (Λ / m))) * Real.exp (-‖z.2‖ ^ 2 / (2 * (Θ / m))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring

/-- Monoatomic (`l = 0`) specialization of `maxwellian`, independent of `Θ`. -/
@[simp, grind =]
theorem maxwellian_zero_internal (d : ℕ) (n m : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Λ Θ : ℝ)
    (z : PhaseSpace d 0) :
    maxwellian d 0 n m u Λ Θ z = n * shiftedGaussian d u (Λ / m) z.1 := by
  rw [maxwellian_apply, etaGaussian_zero_dim, mul_one]

/-- Polyatomic (`l ≠ 0`) specialization of `maxwellian`. -/
theorem maxwellian_of_ne_zero {d l : ℕ} (hl : l ≠ 0) (n m : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Λ Θ : ℝ) (z : PhaseSpace d l) :
    maxwellian d l n m u Λ Θ z =
      n * shiftedGaussian d u (Λ / m) z.1 * shiftedGaussian l 0 (Θ / m) z.2 := by
  rw [maxwellian_apply, etaGaussian_of_ne_zero hl]

/-- Strict positivity of `maxwellian` when `n, m, Λ > 0` and (`l = 0` or `Θ > 0`). -/
theorem maxwellian_pos {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    (z : PhaseSpace d l) :
    0 < maxwellian d l n m u Λ Θ z := by
  rw [maxwellian_apply, etaGaussian_def]
  exact mul_pos (mul_pos hn (shiftedGaussian_pos (div_pos hΛ hm) z.1))
    (shiftedGaussian_pos (etaVar_pos hm hΘ) z.2)

/-- Smoothness of `maxwellian` on `PhaseSpace d l`. -/
theorem contDiff_maxwellian (d l : ℕ) (n m : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Λ Θ : ℝ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (maxwellian d l n m u Λ Θ) := by
  have hv : ContDiff ℝ k (fun z : PhaseSpace d l ↦ n * shiftedGaussian d u (Λ / m) z.1) :=
    contDiff_const.mul ((contDiff_shiftedGaussian d u (Λ / m)).comp contDiff_fst)
  have hη : ContDiff ℝ k (fun z : PhaseSpace d l ↦ etaGaussian l m Θ z.2) :=
    (contDiff_shiftedGaussian l 0 _).comp contDiff_snd
  exact hv.mul hη

/-- Integrability of `maxwellian` on `ℝ^d × ℝ^l`. -/
theorem integrable_maxwellian {d l : ℕ} (n : ℝ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Λ Θ : ℝ) :
    Integrable (maxwellian d l n m u Λ Θ) := by
  have hv : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ n * shiftedGaussian d u (Λ / m) v) :=
    (integrable_shiftedGaussian d u (Λ / m)).const_mul n
  have hη : Integrable (etaGaussian l m Θ) :=
    integrable_shiftedGaussian l 0 (if l = 0 then 1 else Θ / m)
  exact hv.mul_prod hη

/-- Total number density of `maxwellian`: `∫ M(v, η) dv dη = n`. -/
@[simp]
theorem integral_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z, maxwellian d l n m u Λ Θ z = n := by
  have h := integral_prod_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin l))))
    (fun v ↦ n * shiftedGaussian d u (Λ / m) v) (etaGaussian l m Θ)
  change ∫ z : PhaseSpace d l,
      (n * shiftedGaussian d u (Λ / m) z.1) * etaGaussian l m Θ z.2 = _ at h
  rw [maxwellian_def, h, integral_const_mul, integral_shiftedGaussian u (div_pos hΛ hm),
    integral_etaGaussian hm hΘ]
  ring

/-- Velocity first moment of `maxwellian`: `∫ M(v, η) • v dv dη = n • u`. -/
@[simp]
theorem integral_vel_smul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z, maxwellian d l n m u Λ Θ z • z.1 = n • u := by
  have hv : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (n * shiftedGaussian d u (Λ / m) v) • v) := by
    have h1 := (integrable_shiftedGaussian_smul u (div_pos hΛ hm)).smul n
    refine h1.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp [smul_smul]
  have hη : Integrable (etaGaussian l m Θ) :=
    integrable_shiftedGaussian l 0 (if l = 0 then 1 else Θ / m)
  have hbilin := integral_prod_bilin (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin l))))
    (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin d))).flip hv hη
  have heq : (fun z : PhaseSpace d l ↦ maxwellian d l n m u Λ Θ z • z.1) =
      fun z ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin d))).flip
        ((n * shiftedGaussian d u (Λ / m) z.1) • z.1) (etaGaussian l m Θ z.2) := by
    funext z
    simp only [maxwellian_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      smul_smul]
    congr 1; ring
  change ∫ z : PhaseSpace d l, _ = _ at hbilin
  rw [heq, hbilin]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  have hv_val : ∫ v : EuclideanSpace ℝ (Fin d), (n * shiftedGaussian d u (Λ / m) v) • v =
      n • u := by
    have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦ (n * shiftedGaussian d u (Λ / m) v) • v) =
        fun v ↦ n • (shiftedGaussian d u (Λ / m) v • v) :=
      funext fun v ↦ by simp [smul_smul]
    rw [hrew, integral_smul, integral_shiftedGaussian_smul u (div_pos hΛ hm)]
  rw [hv_val, integral_etaGaussian hm hΘ, one_smul]

/-- Internal first moment of `maxwellian` vanishes: `∫ M(v, η) • η dv dη = 0`. -/
@[simp]
theorem integral_eta_smul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Θ : ℝ} (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z, maxwellian d l n m u Λ Θ z • z.2 = 0 := by
  have h := integral_prod_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin l))))
    (fun v ↦ n * shiftedGaussian d u (Λ / m) v)
    (fun η ↦ etaGaussian l m Θ η • η)
  change ∫ z : PhaseSpace d l,
      (n * shiftedGaussian d u (Λ / m) z.1) • (etaGaussian l m Θ z.2 • z.2) = _ at h
  have hrew : (fun z : PhaseSpace d l ↦ maxwellian d l n m u Λ Θ z • z.2) =
      fun z ↦ (n * shiftedGaussian d u (Λ / m) z.1) • (etaGaussian l m Θ z.2 • z.2) :=
    funext fun z ↦ by simp [maxwellian_apply, smul_smul]
  have hη0 : ∫ y : EuclideanSpace ℝ (Fin l), etaGaussian l m Θ y • y = 0 := by
    rw [etaGaussian_def]
    exact integral_shiftedGaussian_smul 0 (etaVar_pos hm hΘ)
  rw [hrew, h, hη0, smul_zero]

/-- Centered translational temperature moment of `maxwellian`:
`∫ m * ‖v - u‖² * M(v, η) dv dη = d * n * Λ`. -/
@[simp]
theorem integral_vel_sub_norm_sq_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z, m * ‖z.1 - u‖ ^ 2 * maxwellian d l n m u Λ Θ z = (d : ℝ) * n * Λ := by
  have h := integral_prod_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin l))))
    (fun v ↦ (m * n) * (‖v - u‖ ^ 2 * shiftedGaussian d u (Λ / m) v))
    (etaGaussian l m Θ)
  change ∫ z : PhaseSpace d l, _ = _ at h
  have hrew : (fun z : PhaseSpace d l ↦ m * ‖z.1 - u‖ ^ 2 * maxwellian d l n m u Λ Θ z) =
      fun z ↦ ((m * n) * (‖z.1 - u‖ ^ 2 * shiftedGaussian d u (Λ / m) z.1)) *
        etaGaussian l m Θ z.2 :=
    funext fun z ↦ by rw [maxwellian_apply]; ring
  rw [hrew, h, integral_const_mul, integral_norm_sub_sq_mul_shiftedGaussian u (div_pos hΛ hm),
    integral_etaGaussian hm hΘ]
  field_simp [hm.ne']

/-- Raw translational kinetic-energy moment of `maxwellian`:
`∫ (m / 2) * ‖v‖² * M(v, η) dv dη = (m / 2) * n * ‖u‖² + (d / 2) * n * Λ`. -/
theorem integral_vel_norm_sq_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z, (m / 2) * ‖z.1‖ ^ 2 * maxwellian d l n m u Λ Θ z =
      (m / 2) * n * ‖u‖ ^ 2 + ((d : ℝ) / 2) * n * Λ := by
  have h := integral_prod_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin l))))
    (fun v ↦ ((m / 2) * n) * (‖v‖ ^ 2 * shiftedGaussian d u (Λ / m) v))
    (etaGaussian l m Θ)
  change ∫ z : PhaseSpace d l, _ = _ at h
  have hrew : (fun z : PhaseSpace d l ↦ (m / 2) * ‖z.1‖ ^ 2 * maxwellian d l n m u Λ Θ z) =
      fun z ↦ (((m / 2) * n) * (‖z.1‖ ^ 2 * shiftedGaussian d u (Λ / m) z.1)) *
        etaGaussian l m Θ z.2 :=
    funext fun z ↦ by rw [maxwellian_apply]; ring
  rw [hrew, h, integral_const_mul, integral_norm_sq_mul_shiftedGaussian u (div_pos hΛ hm),
    integral_etaGaussian hm hΘ]
  field_simp [hm.ne']

/-- Internal-energy moment of `maxwellian`:
`∫ m * ‖η‖² * M(v, η) dv dη = l * n * Θ` (automatically `0` when `l = 0`). -/
@[simp]
theorem integral_eta_norm_sq_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z, m * ‖z.2‖ ^ 2 * maxwellian d l n m u Λ Θ z = (l : ℝ) * n * Θ := by
  by_cases hl : l = 0
  · subst hl
    have hzero : (fun z : PhaseSpace d 0 ↦ m * ‖z.2‖ ^ 2 * maxwellian d 0 n m u Λ Θ z) =
        fun _ ↦ 0 := by
      funext z
      rw [Subsingleton.elim z.2 0, norm_zero]
      ring
    rw [hzero]
    simp
  · have hΘ' : 0 < Θ := hΘ.resolve_left hl
    have h := integral_prod_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin l))))
      (fun v ↦ n * shiftedGaussian d u (Λ / m) v)
      (fun η ↦ m * (‖η - 0‖ ^ 2 * shiftedGaussian l 0 (Θ / m) η))
    change ∫ z : PhaseSpace d l, _ = _ at h
    have hrew : (fun z : PhaseSpace d l ↦ m * ‖z.2‖ ^ 2 * maxwellian d l n m u Λ Θ z) =
        fun z ↦ (n * shiftedGaussian d u (Λ / m) z.1) *
          (m * (‖z.2 - 0‖ ^ 2 * shiftedGaussian l 0 (Θ / m) z.2)) := by
      funext z; rw [maxwellian_of_ne_zero hl, sub_zero]; ring
    rw [hrew, h, integral_const_mul, integral_shiftedGaussian u (div_pos hΛ hm),
      integral_const_mul, integral_norm_sub_sq_mul_shiftedGaussian 0 (div_pos hΘ' hm)]
    field_simp [hm.ne']

/-- Centered velocity polynomial-weighted integrability of `maxwellian`:
`‖v - u‖^p * M(v, η)` is integrable for every `p : ℕ`. -/
theorem integrable_vel_norm_sub_pow_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ : ℝ} (hΛ : 0 < Λ) (Θ : ℝ) (p : ℕ) :
    Integrable (fun z : PhaseSpace d l ↦ ‖z.1 - u‖ ^ p * maxwellian d l n m u Λ Θ z) := by
  have hv : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      n * (‖v - u‖ ^ p * shiftedGaussian d u (Λ / m) v)) :=
    (integrable_norm_sub_pow_mul_shiftedGaussian u (div_pos hΛ hm) p).const_mul n
  have hη : Integrable (etaGaussian l m Θ) :=
    integrable_shiftedGaussian l 0 (if l = 0 then 1 else Θ / m)
  refine (hv.mul_prod hη).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [maxwellian_apply]
  ring

/-- Raw velocity polynomial-weighted integrability of `maxwellian`:
`‖v‖^p * M(v, η)` is integrable for every `p : ℕ`. -/
theorem integrable_vel_norm_pow_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ : ℝ} (hΛ : 0 < Λ) (Θ : ℝ) (p : ℕ) :
    Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * maxwellian d l n m u Λ Θ z) := by
  have hv : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      n * (‖v‖ ^ p * shiftedGaussian d u (Λ / m) v)) :=
    (integrable_norm_pow_mul_shiftedGaussian u (div_pos hΛ hm) p).const_mul n
  have hη : Integrable (etaGaussian l m Θ) :=
    integrable_shiftedGaussian l 0 (if l = 0 then 1 else Θ / m)
  refine (hv.mul_prod hη).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [maxwellian_apply]
  ring

/-- Internal-energy polynomial-weighted integrability of `maxwellian`:
`‖η‖^p * M(v, η)` is integrable for every `p : ℕ`. -/
theorem integrable_eta_norm_pow_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Θ : ℝ} (hΘ : l = 0 ∨ 0 < Θ) (p : ℕ) :
    Integrable (fun z : PhaseSpace d l ↦ ‖z.2‖ ^ p * maxwellian d l n m u Λ Θ z) := by
  have hv : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ n * shiftedGaussian d u (Λ / m) v) :=
    (integrable_shiftedGaussian d u (Λ / m)).const_mul n
  have hη : Integrable (fun η : EuclideanSpace ℝ (Fin l) ↦ ‖η‖ ^ p * etaGaussian l m Θ η) := by
    rw [etaGaussian_def]
    exact integrable_norm_pow_mul_shiftedGaussian 0 (etaVar_pos hm hΘ) p
  refine (hv.mul_prod hη).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [maxwellian_apply]
  ring

/-- Velocity first-moment vector integrability of `maxwellian`: `M(v, η) • v` is integrable. -/
theorem integrable_vel_smul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ : ℝ} (hΛ : 0 < Λ) (Θ : ℝ) :
    Integrable (fun z : PhaseSpace d l ↦ maxwellian d l n m u Λ Θ z • z.1) := by
  have h1 := integrable_vel_norm_pow_mul_maxwellian (l := l) (|n|) hm u hΛ Θ 1
  have hmeas : AEStronglyMeasurable
      (fun z : PhaseSpace d l ↦ maxwellian d l n m u Λ Θ z • z.1) volume :=
    ((contDiff_maxwellian d l n m u Λ Θ (k := 0)).continuous.smul
      continuous_fst).aestronglyMeasurable
  refine h1.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  have hg : 0 ≤ shiftedGaussian d u (Λ / m) z.1 * etaGaussian l m Θ z.2 := by
    by_cases hση : 0 < (if l = 0 then (1 : ℝ) else Θ / m)
    · exact mul_nonneg (shiftedGaussian_pos (div_pos hΛ hm) z.1).le
        (shiftedGaussian_pos hση z.2).le
    · push Not at hση
      rw [etaGaussian_def, shiftedGaussian_of_nonpos hση, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, maxwellian_apply, maxwellian_apply, pow_one, mul_comm ‖z.1‖]
  have heq : |n * shiftedGaussian d u (Λ / m) z.1 * etaGaussian l m Θ z.2| =
      |n| * shiftedGaussian d u (Λ / m) z.1 * etaGaussian l m Θ z.2 := by
    rw [mul_assoc, abs_mul, abs_of_nonneg hg, mul_assoc]
  rw [heq]

/-- Internal first-moment vector integrability of `maxwellian`: `M(v, η) • η` is integrable. -/
theorem integrable_eta_smul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Θ : ℝ} (hΘ : l = 0 ∨ 0 < Θ) :
    Integrable (fun z : PhaseSpace d l ↦ maxwellian d l n m u Λ Θ z • z.2) := by
  have h1 := integrable_eta_norm_pow_mul_maxwellian (d := d) (|n|) hm u Λ hΘ 1
  have hmeas : AEStronglyMeasurable
      (fun z : PhaseSpace d l ↦ maxwellian d l n m u Λ Θ z • z.2) volume :=
    ((contDiff_maxwellian d l n m u Λ Θ (k := 0)).continuous.smul
      continuous_snd).aestronglyMeasurable
  refine h1.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hΛ : 0 < Λ
  · have hg : 0 ≤ shiftedGaussian d u (Λ / m) z.1 * etaGaussian l m Θ z.2 :=
      mul_nonneg (shiftedGaussian_pos (div_pos hΛ hm) z.1).le
        (by rw [etaGaussian_def]; exact (shiftedGaussian_pos (etaVar_pos hm hΘ) z.2).le)
    rw [norm_smul, Real.norm_eq_abs, maxwellian_apply, maxwellian_apply, pow_one, mul_comm ‖z.2‖]
    have heq : |n * shiftedGaussian d u (Λ / m) z.1 * etaGaussian l m Θ z.2| =
        |n| * shiftedGaussian d u (Λ / m) z.1 * etaGaussian l m Θ z.2 := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hg, mul_assoc]
    rw [heq]
  · push Not at hΛ
    have hdiv : Λ / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΛ hm.le
    simp [maxwellian_apply, shiftedGaussian_of_nonpos hdiv]

end PolyatomicMaxwellian

end KineticTheory
