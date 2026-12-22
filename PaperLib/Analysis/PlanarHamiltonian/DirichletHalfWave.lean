/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Quadrature
public import PaperLib.Analysis.PlanarHamiltonian.SymmetricTimeMap
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral

import PaperLib.Analysis.ODE.DirichletBVP
import PaperLib.Analysis.PlanarHamiltonian.Classification
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Set.Nat

/-!
# Dirichlet Half-Wave Solutions and Multi-Arch Quadrature Power Moments

Canonical Layer 3 analysis of classical `C²` two-point Dirichlet half-wave solutions on `[a, b]`
(`a < b`) for `u'' + μ u = ε u |u|^{q - 1}`, multi-arch quadrature power moments for
`ODE.symmPeriodicSol`, and dimensionless moment monotonicity criteria (`3 / 2 ≤ p`).

## Main declarations

- **Multi-arch symmetric quadrature moments and endpoint velocities**:
  `ODE.intervalIntegrable_rpow_div_sqrt`, `ODE.integral_abs_rpow_symmPeriodicSol_quarter`,
  `ODE.integral_abs_rpow_symmPeriodicSol_mul_half`, `ODE.symmPeriodicSolDeriv_add_half`,
  `ODE.symmPeriodicSolDeriv_mul_half`.
- **Dirichlet half-wave predicate, symmetries, turning-point reduction, and power moments**:
  `ODE.IsDirichletHalfWaveOn`, `ODE.isDirichletHalfWaveOn_def`, `ODE.isDirichletHalfWaveOn_iff`,
  `ODE.IsDirichletHalfWaveOn.congr`, `ODE.IsDirichletHalfWaveOn.neg`,
  `ODE.IsDirichletHalfWaveOn.reflect`, `ODE.IsDirichletHalfWaveOn.mode_unique`,
  `ODE.IsDirichletHalfWaveOn.derivWithin_left_ne_zero`,
  `ODE.IsDirichletHalfWaveOn.derivWithin_right_ne_zero`,
  `ODE.finite_zeros_of_contDiffOn_planarForceQ`, `ODE.isDirichletHalfWaveOn_iff_of_one_lt`,
  `ODE.isSignChangingTurningPoint_of_planarForceQ_neg`, `ODE.derivWithin_symmPeriodicSol_left`,
  `ODE.derivWithin_symmPeriodicSol_right`, `ODE.isDirichletHalfWaveOn_iff_exists_turningPoint`,
  `ODE.mu_pos_of_isDirichletHalfWaveOn_pos_one`, `ODE.integral_abs_rpow_of_isDirichletHalfWaveOn`,
  `ODE.setIntegral_abs_rpow_Icc_of_isDirichletHalfWaveOn`.
- **Dimensionless half-wave kernel, moments, inverse period map, and `3 / 2 ≤ p` monotonicity**:
  `ODE.halfWaveKernel`, `ODE.halfWavePowerMoment`, `ODE.halfWaveMoment`, `ODE.halfWaveScaledV`,
  `ODE.signChangingKernel_eq_mul_halfWaveKernel`,
  `ODE.signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment`,
  `ODE.hasDerivAt_halfWavePowerMoment`, `ODE.strictAntiOn_halfWaveMoment`,
  `ODE.image_halfWaveMoment_zero_Ioi_neg_one`, `ODE.halfWaveMomentInv`,
  `ODE.hasDerivAt_halfWaveMomentInv`, `ODE.hasDerivAt_halfWaveScaledV_of_neg`,
  `ODE.hasDerivAt_halfWaveScaledV_of_pos`, `ODE.deriv_halfWaveScaledV_pos_of_three_halves_le`,
  `ODE.strictMonoOn_halfWaveScaledV_Ici_zero`,
  `ODE.not_monotoneOn_halfWaveScaledV_Ioi_zero_of_lt_three_halves`, and `p = 2` elliptic formulas
  (`ODE.halfWaveMoment_two_eq_quarticMoment`, `ODE.halfWaveMoment_zero_two`,
  `ODE.halfWaveScaledV_two_of_nonneg`, `ODE.halfWaveScaledV_two_of_nonpos`,
  `ODE.halfWaveMoment_four_two`, `ODE.sq_mul_halfWaveMoment_four_two`).
- **Non-vacuity and non-tautology witnesses**: `ODE.exists_isDirichletHalfWaveOn_witness`,
  `ODE.not_isDirichletHalfWaveOn_zero`, `ODE.not_isDirichletHalfWaveOn_pos_one_of_nonpos`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace ODE

open Filter MeasureTheory Set Topology

/-! ### 1. Multi-Arch Quadrature Power Moments and Endpoint Velocities -/

section SymmMoments
variable {U : ℝ → ℝ} {E X : ℝ} (hX : 0 < X) (hUcont : Continuous U)
  (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 X, U x < E)
  (hint0 : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume 0 X)
include hX hUcont hUeven hlt hint0

omit hUeven in
/-- Interval integrability of `u ^ r / √(E - U u)` on `0..X` for every `0 ≤ r`. -/
theorem intervalIntegrable_rpow_div_sqrt {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ r / Real.sqrt (E - U u)) volume 0 X := by
  have hdom : IntegrableOn (fun u : ℝ ↦ X ^ r * (Real.sqrt (E - U u))⁻¹) (Ioo 0 X) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hX.le).mp hint0).const_mul (X ^ r)
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ r / Real.sqrt (E - U u)) (Ioo 0 X) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr).div
      (continuous_const.sub hUcont).sqrt.continuousOn fun u hu ↦
        (Real.sqrt_pos.mpr (sub_pos.mpr (hlt u ⟨hu.1.le, hu.2⟩))).ne'
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hX.le).mpr
    (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hu.1.le r)
    (Real.sqrt_nonneg _)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu.1.le hu.2.le hr)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
private lemma continuousOn_symmPeriodicSol_Icc_half :
    ContinuousOn (symmPeriodicSol U E X) (Icc 0 (2 * quadratureTime U E 0 X)) := by
  set τ := quadratureTime U E 0 X
  have hlt' : ∀ x ∈ Ioo 0 X, U x < E := fun x hx ↦ hlt x ⟨hx.1.le, hx.2⟩
  have hτ : 0 < τ := quadratureTime_pos hX hUcont hint0 hlt'
  have hc1 : ContinuousOn (symmPeriodicSol U E X) (Icc 0 τ) :=
    (continuousOn_quadratureInv hX.le hUcont hint0 hlt').congr
      fun t ht ↦ symmPeriodicSol_eq_inv_of_mem_Icc hX hUcont hUeven hlt hint0 ht
  have hc2 : ContinuousOn (symmPeriodicSol U E X) (Icc τ (2 * τ)) :=
    (hc1.comp (continuous_const.sub continuous_id).continuousOn fun _ ht ↦
      ⟨by simp only [Pi.sub_apply, id_eq]; linarith [ht.2],
       by simp only [Pi.sub_apply, id_eq]; linarith [ht.1]⟩).congr fun t _ ↦
      (symmPeriodicSol_reflect hX hUcont hUeven hlt hint0 t).symm
  rw [← Icc_union_Icc_eq_Icc hτ.le (by linarith)]
  exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
/-- Quarter-period quadrature change-of-variables identity for real power moments of
`ODE.symmPeriodicSol`. -/
theorem integral_abs_rpow_symmPeriodicSol_quarter (r : ℝ) :
    (∫ t in (0 : ℝ)..quadratureTime U E 0 X, |symmPeriodicSol U E X t| ^ r) =
      ∫ u in (0 : ℝ)..X, u ^ r / Real.sqrt (E - U u) := by
  set τ := quadratureTime U E 0 X
  have hlt' : ∀ x ∈ Ioo 0 X, U x < E := fun x hx ↦ hlt x ⟨hx.1.le, hx.2⟩
  have hτ : 0 < τ := quadratureTime_pos hX hUcont hint0 hlt'
  have hsm := strictMonoOn_quadratureTime hX.le hUcont hint0 hlt'
  have himg : quadratureTime U E 0 '' Ioo 0 X = Ioo 0 τ := by
    ext t; exact ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸
      ⟨by simpa using hsm ⟨le_rfl, hX.le⟩ (Ioo_subset_Icc_self hu) hu.1,
       hsm (Ioo_subset_Icc_self hu) ⟨hX.le, le_rfl⟩ hu.2⟩,
      fun ht ↦ ⟨quadratureInv U E 0 X t, quadratureInv_mem_Ioo hX.le hUcont hint0 hlt' ht,
        quadratureTime_quadratureInv hX.le hUcont hint0 hlt' (Ioo_subset_Icc_self ht)⟩⟩
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_quadratureTime hX.le hUcont hint0 hu (hlt' u hu)).hasDerivWithinAt)
    (hsm.injOn.mono Ioo_subset_Icc_self) (fun t : ℝ ↦ |symmPeriodicSol U E X t| ^ r)
  rw [himg, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hτ.le] at hjac
  rw [hjac, intervalIntegral.integral_of_le hX.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [symmPeriodicSol_eq_inv_of_mem_Icc hX hUcont hUeven hlt hint0
      (Ioo_subset_Icc_self (himg ▸ mem_image_of_mem _ hu)),
    quadratureInv_quadratureTime hX.le hUcont hint0 hlt' (Ioo_subset_Icc_self hu), abs_of_pos hu.1,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (hlt' u hu)))), smul_eq_mul,
    div_eq_mul_inv, mul_comm]
/-- Multi-half-period power-moment identity for `ODE.symmPeriodicSol` (`0 ≤ r`). -/
theorem integral_abs_rpow_symmPeriodicSol_mul_half (a : ℝ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in a..(a + (k : ℝ) * (2 * quadratureTime U E 0 X)),
        |symmPeriodicSol U E X (x - a)| ^ r) =
      2 * (k : ℝ) * ∫ u in (0 : ℝ)..X, u ^ r / Real.sqrt (E - U u) := by
  set τ := quadratureTime U E 0 X
  have hτ : 0 < τ := quadratureTime_pos hX hUcont hint0 fun x hx ↦ hlt x ⟨hx.1.le, hx.2⟩
  let f : ℝ → ℝ := fun t ↦ |symmPeriodicSol U E X t| ^ r
  have hf_per : Function.Periodic f (2 * τ) := fun t ↦ by
    dsimp only [f]; rw [symmPeriodicSol_add_half hX hUcont hUeven hlt hint0, abs_neg]
  have hf_int := hf_per.intervalIntegrable₀ (by positivity)
    (((continuousOn_symmPeriodicSol_Icc_half hX hUcont hUeven hlt hint0).abs.rpow_const
      fun _ _ ↦ Or.inr hr).intervalIntegrable_of_Icc (by positivity))
  have hhalf : ∫ t in (0 : ℝ)..(2 * τ), f t =
      2 * ∫ u in (0 : ℝ)..X, u ^ r / Real.sqrt (E - U u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 τ) (hf_int τ (2 * τ))]
    have h1 := intervalIntegral.integral_comp_sub_left f (2 * τ) (a := τ) (b := 2 * τ)
    rw [sub_self, show 2 * τ - τ = τ by ring] at h1
    rw [show ∫ t in τ..(2 * τ), f t = ∫ t in (0 : ℝ)..τ, f t from h1 ▸
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [f]; rw [symmPeriodicSol_reflect hX hUcont hUeven hlt hint0],
      ← two_mul, integral_abs_rpow_symmPeriodicSol_quarter hX hUcont hUeven hlt hint0 r]
  have hshift := intervalIntegral.integral_comp_sub_right f a (a := a) (b := a + (k : ℝ) * (2 * τ))
  have hmul := hf_per.intervalIntegral_add_zsmul_eq (k : ℤ) 0 hf_int
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hmul
  rw [sub_self, add_sub_cancel_left] at hshift; rw [hshift, hmul, hhalf]; ring

end SymmMoments

section SymmDeriv
variable {Q U : ℝ → ℝ} {E X : ℝ} (hX : 0 < X) (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
  (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 X, U x < E) (hUX : U X = E) (hQX : Q X < 0)
  (hQ : Continuous Q)
include hX hU hUeven hlt hUX hQX hQ

/-- Anti-periodicity of `ODE.symmPeriodicSolDeriv` across `2 * quadratureTime U E 0 X`. -/
theorem symmPeriodicSolDeriv_add_half (t : ℝ) :
    symmPeriodicSolDeriv U E X (t + 2 * quadratureTime U E 0 X) =
      -symmPeriodicSolDeriv U E X t := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt
  have hint0 := intervalIntegrable_inv_sqrt_right_turning hX hU hlt hUX hQX
  let g : ℝ → ℝ := fun u ↦ u + 2 * quadratureTime U E 0 X
  have hd1 := ((symmPeriodicSol_hasDerivAt hX hU hUeven hlt hUX hQX hQ (g t)).1.comp t
    ((hasDerivAt_id' t).add_const _)).congr_deriv (mul_one _)
  rw [show symmPeriodicSol U E X ∘ g = -symmPeriodicSol U E X from
    funext (symmPeriodicSol_add_half hX hUc hUeven hlt hint0)] at hd1
  exact hd1.unique (symmPeriodicSol_hasDerivAt hX hU hUeven hlt hUX hQX hQ t).1.neg
/-- Exact velocity of `ODE.symmPeriodicSol` at integer multiples of `2 * quadratureTime U E 0 X`. -/
theorem symmPeriodicSolDeriv_mul_half (k : ℕ) :
    symmPeriodicSolDeriv U E X ((k : ℝ) * (2 * quadratureTime U E 0 X)) =
      (-1 : ℝ) ^ k * Real.sqrt (E - U 0) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt
  have hint0 := intervalIntegrable_inv_sqrt_right_turning hX hU hlt hUX hQX
  induction k with
  | zero => simp [symmPeriodicSolDeriv_zero hX hUc hUeven hlt hint0]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      symmPeriodicSolDeriv_add_half hX hU hUeven hlt hUX hQX hQ, ih, pow_succ]; ring

end SymmDeriv

/-! ### 2. Classical `C²` Dirichlet Half-Waves and Symmetry Closure -/

/-- Predicate asserting that `u` is a classical `C²` solution on `[a, b]` (`a < b`) of
`u'' + μ u = ε u |u|^{q - 1}` with `u a = u b = 0`, nontrivial on `[a, b]`, and having finitely
many (`k - 1`, with `1 ≤ k`) interior zeros in `(a, b)`. -/
def IsDirichletHalfWaveOn (μ ε q a b : ℝ) (k : ℕ) (u : ℝ → ℝ) : Prop :=
  a < b ∧ 1 ≤ k ∧ ContDiffOn ℝ 2 u (Icc a b) ∧
    (∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x)) ∧
    u a = 0 ∧ u b = 0 ∧ ¬ EqOn u 0 (Icc a b) ∧
    Set.Finite {x ∈ Ioo a b | u x = 0} ∧ Set.ncard {x ∈ Ioo a b | u x = 0} = k - 1
theorem isDirichletHalfWaveOn_def (μ ε q a b : ℝ) (k : ℕ) (u : ℝ → ℝ) :
    IsDirichletHalfWaveOn μ ε q a b k u = (a < b ∧ 1 ≤ k ∧ ContDiffOn ℝ 2 u (Icc a b) ∧
      (∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x)) ∧ u a = 0 ∧ u b = 0 ∧
      ¬ EqOn u 0 (Icc a b) ∧ Set.Finite {x ∈ Ioo a b | u x = 0} ∧
      Set.ncard {x ∈ Ioo a b | u x = 0} = k - 1) := rfl
@[simp, grind =]
theorem isDirichletHalfWaveOn_iff (μ ε q a b : ℝ) (k : ℕ) (u : ℝ → ℝ) :
    IsDirichletHalfWaveOn μ ε q a b k u ↔ a < b ∧ 1 ≤ k ∧ ContDiffOn ℝ 2 u (Icc a b) ∧
      (∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x)) ∧ u a = 0 ∧ u b = 0 ∧
      ¬ EqOn u 0 (Icc a b) ∧ Set.Finite {x ∈ Ioo a b | u x = 0} ∧
      Set.ncard {x ∈ Ioo a b | u x = 0} = k - 1 := Iff.rfl
private lemma contDiffOn_reflect_Icc {μ ε q a b : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 2 u (Icc a b))
    (hode : ∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x)) :
    ContDiffOn ℝ 2 (fun x ↦ u (a + b - x)) (Icc a b) ∧
      (∀ x ∈ Ioo a b, deriv (deriv fun y ↦ u (a + b - y)) x = planarForceQ μ ε q (u (a + b - x))) ∧
      (∀ x ∈ Icc a b, derivWithin (fun y ↦ u (a + b - y)) (Icc a b) x =
        -derivWithin u (Icc a b) (a + b - x)) := by
  let φ : ℝ → ℝ := fun x ↦ a + b - x
  have hφ : MapsTo φ (Icc a b) (Icc a b) := fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdw : ∀ x ∈ Icc a b, derivWithin (u ∘ φ) (Icc a b) x = -derivWithin u (Icc a b) (φ x) :=
    fun x hx ↦ (((((hcd.differentiableOn (by decide) (φ x) (hφ hx)).hasDerivWithinAt).comp x
      (((hasDerivWithinAt_const x (Icc a b) (a + b)).fun_sub
        (hasDerivWithinAt_id x (Icc a b))).congr_deriv (show (0 : ℝ) - 1 = -1 by ring))
        hφ).congr_deriv (by ring)).derivWithin (uniqueDiffOn_Icc hab x hx))
  refine ⟨hcd.comp (contDiff_const.sub contDiff_id).contDiffOn hφ, fun x hx ↦ ?_, hdw⟩
  have hx' : φ x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hev : deriv (u ∘ φ) =ᶠ[𝓝 x] fun y ↦ -deriv u (φ y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hy' : φ y ∈ Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2), hdw y (Ioo_subset_Icc_self hy),
      derivWithin_of_mem_nhds (Icc_mem_nhds hy'.1 hy'.2)]
  have hu2 : DifferentiableAt ℝ (deriv u) (φ x) :=
    ((((hcd.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
      (by norm_num)).differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hx'))
  have hd2 := (hu2.hasDerivAt.comp x ((hasDerivAt_const x (a + b)).sub (hasDerivAt_id x))).deriv
  change deriv (deriv (u ∘ φ)) x = _; rw [hev.deriv_eq, deriv.fun_neg]
  simp only [Function.comp_def, φ] at hd2 ⊢
  rw [show deriv (fun y ↦ deriv u (a + b - y)) x = -deriv (deriv u) (a + b - x) by linarith [hd2],
    neg_neg, hode (a + b - x) hx']
/-- `ODE.IsDirichletHalfWaveOn` depends only on the restriction of `u` to `[a, b]`. -/
theorem IsDirichletHalfWaveOn.congr {μ ε q a b : ℝ} {k : ℕ} {u₁ u₂ : ℝ → ℝ}
    (h : IsDirichletHalfWaveOn μ ε q a b k u₁) (heq : EqOn u₁ u₂ (Icc a b)) :
    IsDirichletHalfWaveOn μ ε q a b k u₂ := by
  obtain ⟨hab, hk, hcd, hode, hua, hub, hne, hfin, hcard⟩ := h
  have hset : {x ∈ Ioo a b | u₁ x = 0} = {x ∈ Ioo a b | u₂ x = 0} := by
    ext x; exact ⟨fun ⟨hx, h0⟩ ↦ ⟨hx, heq (Ioo_subset_Icc_self hx) ▸ h0⟩,
      fun ⟨hx, h0⟩ ↦ ⟨hx, (heq (Ioo_subset_Icc_self hx)).trans h0⟩⟩
  refine ⟨hab, hk, hcd.congr heq.symm, fun x hx ↦ ?_,
    (heq ⟨le_rfl, hab.le⟩).symm.trans hua, (heq ⟨hab.le, le_rfl⟩).symm.trans hub,
    fun h0 ↦ hne (heq.trans h0), hset ▸ hfin, hset ▸ hcard⟩
  have hev : u₁ =ᶠ[𝓝 x] u₂ := Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun _ hy ↦ heq hy
  rw [← hev.deriv.deriv_eq, hode x hx, heq (Ioo_subset_Icc_self hx)]
/-- Sign-reversal invariance `u ↦ -u` of `ODE.IsDirichletHalfWaveOn`. -/
theorem IsDirichletHalfWaveOn.neg {μ ε q a b : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (h : IsDirichletHalfWaveOn μ ε q a b k u) :
    IsDirichletHalfWaveOn μ ε q a b k (fun x ↦ -u x) := by
  obtain ⟨hab, hk, hcd, hode, hua, hub, hne, hfin, hcard⟩ := h
  have hset : {x ∈ Ioo a b | -u x = 0} = {x ∈ Ioo a b | u x = 0} := by ext x; simp
  refine ⟨hab, hk, hcd.neg, fun x hx ↦ ?_, by simp [hua], by simp [hub],
    fun h0 ↦ hne fun _ hx ↦ neg_eq_zero.mp (h0 hx), hset ▸ hfin, hset ▸ hcard⟩
  rw [show deriv (fun y ↦ -u y) = fun y ↦ -deriv u y from funext fun _ ↦ deriv.fun_neg,
    deriv.fun_neg, hode x hx, planarForceQ_neg]
/-- Spatial interval reflection `x ↦ u (a + b - x)` preserves `ODE.IsDirichletHalfWaveOn`. -/
theorem IsDirichletHalfWaveOn.reflect {μ ε q a b : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (h : IsDirichletHalfWaveOn μ ε q a b k u) :
    IsDirichletHalfWaveOn μ ε q a b k (fun x ↦ u (a + b - x)) := by
  obtain ⟨hab, hk, hcd, hode, hua, hub, hne, hfin, hcard⟩ := h
  obtain ⟨hcd', hode', _⟩ := contDiffOn_reflect_Icc hab hcd hode
  let φ : ℝ → ℝ := fun x ↦ a + b - x
  have hset : {x ∈ Ioo a b | u (φ x) = 0} = φ '' {x ∈ Ioo a b | u x = 0} := by
    ext x; refine ⟨fun ⟨hx, h0⟩ ↦ ⟨φ x, ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, h0⟩,
      by dsimp [φ]; ring⟩, fun ⟨y, ⟨hy, h0⟩, hxy⟩ ↦ hxy ▸ ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩,
        by simpa [φ, show a + b - (a + b - y) = y by ring]⟩⟩
  refine ⟨hab, hk, hcd', hode', by simpa using hub, by simpa using hua, fun h0 ↦ hne fun x hx ↦ ?_,
    hset ▸ hfin.image φ, by rw [hset, Set.ncard_image_of_injective _
      (fun _ _ hxy ↦ by dsimp [φ] at hxy; linarith), hcard]⟩
  simpa [show a + b - (a + b - x) = x by ring] using
    h0 (⟨by linarith [hx.2], by linarith [hx.1]⟩ : a + b - x ∈ Icc a b)
/-- Exact mode-count uniqueness for `ODE.IsDirichletHalfWaveOn` on `[a, b]`. -/
theorem IsDirichletHalfWaveOn.mode_unique {μ₁ ε₁ q₁ μ₂ ε₂ q₂ a b : ℝ} {k₁ k₂ : ℕ} {u : ℝ → ℝ}
    (h₁ : IsDirichletHalfWaveOn μ₁ ε₁ q₁ a b k₁ u)
    (h₂ : IsDirichletHalfWaveOn μ₂ ε₂ q₂ a b k₂ u) : k₁ = k₂ := by
  have := h₁.2.1; have := h₂.2.1; have := h₁.2.2.2.2.2.2.2.2.symm.trans h₂.2.2.2.2.2.2.2.2; omega

/-! ### 3. Local Cauchy Uniqueness, Isolated Zeros, and Turning-Point Classification -/

section LocalIccODE

private lemma hasDerivWithinAt_of_contDiffOn_planarForceQ {μ ε q a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hq : 0 < q) (hcd : ContDiffOn ℝ 2 u (Icc a b))
    (hode : ∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x)) :
    ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt u (derivWithin u (Icc a b) x) (Icc a b) x ∧
        HasDerivWithinAt (derivWithin u (Icc a b)) (planarForceQ μ ε q (u x)) (Icc a b) x := by
  have hud := uniqueDiffOn_Icc hab
  have hcd1 : ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp hcd).2.2
  obtain ⟨hd1, hc2⟩ := (contDiffOn_one_iff_derivWithin hud).mp hcd1
  have heq_Ioo : EqOn (derivWithin (derivWithin u (Icc a b)) (Icc a b))
      (fun x ↦ planarForceQ μ ε q (u x)) (Ioo a b) := fun x hx ↦ by
    have hev : derivWithin u (Icc a b) =ᶠ[𝓝 x] deriv u := Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hev.deriv_eq, hode x hx]
  have heq_Icc := heq_Ioo.of_subset_closure hc2
    ((continuous_planarForceQ_of_pos μ ε hq).comp_continuousOn hcd.continuousOn)
    Ioo_subset_Icc_self ((closure_Ioo hab.ne) ▸ Subset.rfl)
  refine ⟨hcd1, fun x hx ↦ ⟨(hcd.differentiableOn (by decide) x hx).hasDerivWithinAt, ?_⟩⟩
  have hd2 := (hd1 x hx).hasDerivWithinAt; rwa [heq_Icc hx] at hd2
private lemma energy_const_on_Icc {μ ε q a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hq : 0 < q)
    (hcd : ContDiffOn ℝ 2 u (Icc a b))
    (hode : ∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x)) :
    ∀ x ∈ Icc a b, (derivWithin u (Icc a b) x) ^ 2 + planarPotentialU μ ε q (u x) =
      (derivWithin u (Icc a b) a) ^ 2 + planarPotentialU μ ε q (u a) := by
  obtain ⟨hcd1, hder⟩ := hasDerivWithinAt_of_contDiffOn_planarForceQ hab hq hcd hode
  let E : ℝ → ℝ := fun x ↦ (derivWithin u (Icc a b) x) ^ 2 + planarPotentialU μ ε q (u x)
  have hE_cont : ContinuousOn E (Icc a b) := (hcd1.continuousOn.pow 2).add
    ((continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith)).comp_continuousOn
      hcd.continuousOn)
  have hE_deriv : ∀ x ∈ Ioo a b, HasDerivAt E 0 x := fun x hx ↦ by
    have hnhds := Icc_mem_nhds hx.1 hx.2
    exact (((((hder x (Ioo_subset_Icc_self hx)).2).hasDerivAt hnhds).fun_pow 2).add
      ((hasDerivAt_planarPotentialU μ ε hq (u x)).comp x
        (((hder x (Ioo_subset_Icc_self hx)).1).hasDerivAt hnhds))).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ E (interior (Icc a b)) := fun x hx ↦
    (hE_deriv x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt
  have h0 : ∀ x ∈ interior (Icc a b), deriv E x = 0 := fun x hx ↦
    (hE_deriv x (by rwa [interior_Icc] at hx)).deriv
  exact fun x hx ↦ le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc a b) hE_cont hdiff (fun y hy ↦ (h0 y hy).le)
      ⟨le_rfl, hab.le⟩ hx hx.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc a b) hE_cont hdiff (fun y hy ↦ (h0 y hy).ge)
      ⟨le_rfl, hab.le⟩ hx hx.1)
private lemma eqOn_of_eq_at_on_Icc_right {μ ε q a b : ℝ} {u₁ u₂ : ℝ → ℝ} (hab : a < b) (hq : 1 < q)
    (hcd₁ : ContDiffOn ℝ 2 u₁ (Icc a b))
    (hode₁ : ∀ x ∈ Ioo a b, deriv (deriv u₁) x = planarForceQ μ ε q (u₁ x))
    (hcd₂ : ContDiffOn ℝ 2 u₂ (Icc a b))
    (hode₂ : ∀ x ∈ Ioo a b, deriv (deriv u₂) x = planarForceQ μ ε q (u₂ x)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hu₀ : u₁ x₀ = u₂ x₀)
    (hdu₀ : derivWithin u₁ (Icc a b) x₀ = derivWithin u₂ (Icc a b) x₀) :
    ∀ x ∈ Icc x₀ b, u₁ x = u₂ x ∧ derivWithin u₁ (Icc a b) x = derivWithin u₂ (Icc a b) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨hcd1₁, hder₁⟩ := hasDerivWithinAt_of_contDiffOn_planarForceQ hab hq0 hcd₁ hode₁
  obtain ⟨hcd1₂, hder₂⟩ := hasDerivWithinAt_of_contDiffOn_planarForceQ hab hq0 hcd₂ hode₂
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    hcd₁.continuousOn.abs
  obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    hcd₂.continuousOn.abs
  let L : ℝ := |μ| + |ε| * q * (max |u₁ s₁| |u₂ s₂|) ^ (q - 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let K : ℝ := 2 + L ^ 2
  set d₁ := derivWithin u₁ (Icc a b); set d₂ := derivWithin u₂ (Icc a b)
  let f : ℝ → ℝ := fun τ ↦ (u₁ τ - u₂ τ) ^ 2 + (d₁ τ - d₂ τ) ^ 2
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-K * (τ - x₀)) * f τ
  have hg_cont : ContinuousOn g (Icc x₀ b) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
      |>.continuousOn).mul ((((hcd₁.continuousOn.sub hcd₂.continuousOn).pow 2).add
        ((hcd1₁.continuousOn.sub hcd1₂.continuousOn).pow 2)).mono (Icc_subset_Icc_left hx₀.1))
  have hg_deriv : ∀ τ ∈ Ioo x₀ b, HasDerivAt g (Real.exp (-K * (τ - x₀)) *
      ((2 * (u₁ τ - u₂ τ) * (d₁ τ - d₂ τ) +
        2 * (d₁ τ - d₂ τ) * (planarForceQ μ ε q (u₁ τ) - planarForceQ μ ε q (u₂ τ))) -
        K * f τ)) τ := fun τ hτ ↦ by
    have hnhds : Icc a b ∈ 𝓝 τ := Icc_mem_nhds (hx₀.1.trans_lt hτ.1) hτ.2
    have hτI : τ ∈ Icc a b := ⟨(hx₀.1.trans_lt hτ.1).le, hτ.2.le⟩
    refine (((Real.hasDerivAt_exp _).comp τ (((hasDerivAt_id τ).sub_const x₀).const_mul (-K))).mul
      ((((((hder₁ τ hτI).1.hasDerivAt hnhds).fun_sub
        ((hder₂ τ hτI).1.hasDerivAt hnhds)).fun_pow 2).fun_add
        ((((hder₁ τ hτI).2.hasDerivAt hnhds).fun_sub
          ((hder₂ τ hτI).2.hasDerivAt hnhds)).fun_pow 2)))).congr_deriv ?_
    dsimp only [f]; simp only [Function.comp_apply, id_eq]; norm_num; ring
  have hg_anti : AntitoneOn g (Icc x₀ b) := antitoneOn_of_deriv_nonpos (convex_Icc x₀ b) hg_cont
    (fun τ hτ ↦ (hg_deriv τ (by rwa [interior_Icc] at hτ)).differentiableAt.differentiableWithinAt)
    fun τ hτ ↦ by
      rw [interior_Icc] at hτ; rw [(hg_deriv τ hτ).deriv]
      have hτI : τ ∈ Icc a b := ⟨(hx₀.1.trans_lt hτ.1).le, hτ.2.le⟩
      have hQ := abs_planarForceQ_sub_le_of_one_lt μ ε hq
        ((hs₁ hτI).trans (le_max_left _ _)) ((hs₂ hτI).trans (le_max_right _ _))
      set dx := u₁ τ - u₂ τ; set dy := d₁ τ - d₂ τ
      set dQ := planarForceQ μ ε q (u₁ τ) - planarForceQ μ ε q (u₂ τ)
      have hQ2 : dQ ^ 2 ≤ L ^ 2 * dx ^ 2 := by
        rw [← sq_abs dQ, ← sq_abs dx, ← mul_pow, sq_le_sq, abs_abs,
          abs_of_nonneg (mul_nonneg hL (abs_nonneg _))]; exact hQ
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      change 2 * dx * dy + 2 * dy * dQ - (2 + L ^ 2) * (dx ^ 2 + dy ^ 2) ≤ 0
      nlinarith [sq_nonneg (dx - dy), sq_nonneg (dy - dQ), sq_nonneg L, sq_nonneg dy, hQ2]
  intro x hx
  have hgx : g x ≤ 0 := by simpa [g, f, hu₀, hdu₀] using hg_anti ⟨le_rfl, hx₀.2⟩ hx hx.1
  have hfx : (u₁ x - u₂ x) ^ 2 + (d₁ x - d₂ x) ^ 2 = 0 := ((mul_eq_zero.mp (le_antisymm hgx
    (mul_nonneg (Real.exp_pos _).le (by dsimp [f]; positivity)))).resolve_left (Real.exp_pos _).ne')
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (u₁ x - u₂ x), sq_nonneg (d₁ x - d₂ x)]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (u₁ x - u₂ x), sq_nonneg (d₁ x - d₂ x)])⟩
private lemma eqOn_of_eq_at_on_Icc {μ ε q a b : ℝ} {u₁ u₂ : ℝ → ℝ} (hab : a < b) (hq : 1 < q)
    (hcd₁ : ContDiffOn ℝ 2 u₁ (Icc a b))
    (hode₁ : ∀ x ∈ Ioo a b, deriv (deriv u₁) x = planarForceQ μ ε q (u₁ x))
    (hcd₂ : ContDiffOn ℝ 2 u₂ (Icc a b))
    (hode₂ : ∀ x ∈ Ioo a b, deriv (deriv u₂) x = planarForceQ μ ε q (u₂ x)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hu₀ : u₁ x₀ = u₂ x₀)
    (hdu₀ : derivWithin u₁ (Icc a b) x₀ = derivWithin u₂ (Icc a b) x₀) :
    ∀ x ∈ Icc a b, u₁ x = u₂ x ∧ derivWithin u₁ (Icc a b) x = derivWithin u₂ (Icc a b) x := by
  intro x hx; rcases le_total x₀ x with hle | hle
  · exact eqOn_of_eq_at_on_Icc_right hab hq hcd₁ hode₁ hcd₂ hode₂ hx₀ hu₀ hdu₀ x ⟨hle, hx.2⟩
  · obtain ⟨hr₁, ho₁, hd₁⟩ := contDiffOn_reflect_Icc hab hcd₁ hode₁
    obtain ⟨hr₂, ho₂, hd₂⟩ := contDiffOn_reflect_Icc hab hcd₂ hode₂
    have hx₀' : a + b - x₀ ∈ Icc a b := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
    have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hres := eqOn_of_eq_at_on_Icc_right (x₀ := a + b - x₀) hab hq hr₁ ho₁ hr₂ ho₂ hx₀'
      (by simpa [show a + b - (a + b - x₀) = x₀ by ring] using hu₀)
      (by rw [hd₁ _ hx₀', hd₂ _ hx₀', show a + b - (a + b - x₀) = x₀ by ring, hdu₀])
      (a + b - x) ⟨by linarith, by linarith [hx.1]⟩
    have h2 := hres.2; rw [hd₁ _ hx', hd₂ _ hx'] at h2
    simp only [show a + b - (a + b - x) = x by ring, neg_inj] at hres h2; exact ⟨hres.1, h2⟩
/-- Left-endpoint derivative of any Dirichlet half-wave (`1 < q`) is nonzero. -/
theorem IsDirichletHalfWaveOn.derivWithin_left_ne_zero {μ ε q a b : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hq : 1 < q) (hu : IsDirichletHalfWaveOn μ ε q a b k u) : derivWithin u (Icc a b) a ≠ 0 :=
  fun hda ↦ hu.2.2.2.2.2.2.1 fun x hx ↦
    (eqOn_of_eq_at_on_Icc hu.1 hq hu.2.2.1 hu.2.2.2.1 contDiffOn_const (fun _ _ ↦ by simp)
      ⟨le_rfl, hu.1.le⟩ hu.2.2.2.2.1 (by simpa [derivWithin_const] using hda) x hx).1
/-- Right-endpoint derivative of any Dirichlet half-wave (`1 < q`) is nonzero. -/
theorem IsDirichletHalfWaveOn.derivWithin_right_ne_zero {μ ε q a b : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hq : 1 < q) (hu : IsDirichletHalfWaveOn μ ε q a b k u) : derivWithin u (Icc a b) b ≠ 0 :=
  fun hdb ↦ hu.2.2.2.2.2.2.1 fun x hx ↦
    (eqOn_of_eq_at_on_Icc hu.1 hq hu.2.2.1 hu.2.2.2.1 contDiffOn_const (fun _ _ ↦ by simp)
      ⟨hu.1.le, le_rfl⟩ hu.2.2.2.2.2.1 (by simpa [derivWithin_const] using hdb) x hx).1
/-- For `1 < q`, any nontrivial `C²` solution on `[a, b]` (`a < b`) of `u'' = planarForceQ μ ε q u`
has only finitely many zeros in `[a, b]`. -/
theorem finite_zeros_of_contDiffOn_planarForceQ {μ ε q a b : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hq : 1 < q) (hcd : ContDiffOn ℝ 2 u (Icc a b))
    (hode : ∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x))
    (hne : ¬ EqOn u 0 (Icc a b)) : Set.Finite {x ∈ Icc a b | u x = 0} := by
  have hiso : ∀ z ∈ Icc a b, ∃ r > 0, ∀ x ∈ Icc a b ∩ Metric.ball z r, u x = 0 → x = z := by
    intro z hz; by_cases huz : u z = 0
    · have hdz_ne : derivWithin u (Icc a b) z ≠ 0 := fun hdz ↦ hne fun x hx ↦
        (eqOn_of_eq_at_on_Icc hab hq hcd hode contDiffOn_const (fun _ _ ↦ by simp) hz huz
          (by simpa [derivWithin_const] using hdz) x hx).1
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        (Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp
          ((hcd.differentiableOn (by decide) z hz).hasDerivWithinAt))
          |derivWithin u (Icc a b) z| (abs_pos.mpr hdz_ne)))
      refine ⟨r, hr, fun x ⟨hxI, hxb⟩ hx0 ↦ by_contra fun hxz ↦ ?_⟩
      have hsl := hball (by simpa [Metric.mem_ball] using hxb) ⟨hxI, hxz⟩
      simp only [slope_def_field, hx0, huz, sub_self, zero_div, Real.dist_eq, zero_sub,
        abs_neg, lt_irrefl] at hsl
    · obtain ⟨r, hr, hball⟩ := Metric.continuousOn_iff.mp hcd.continuousOn z hz |u z|
        (abs_pos.mpr huz)
      refine ⟨r, hr, fun x ⟨hxI, hxb⟩ hx0 ↦ False.elim ?_⟩
      have h := hball x hxI hxb; simp [hx0, Real.dist_eq] at h
  choose r hr_pos hr_iso using hiso
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun z : {z // z ∈ Icc a b} ↦ Metric.ball z.val (r z.val z.property))
        (fun _ ↦ Metric.isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos z hz)⟩
  refine (t.finite_toSet.image Subtype.val).subset fun x ⟨hxI, hx0⟩ ↦ ?_
  have hx_cov := ht_cov hxI; simp only [mem_iUnion, exists_prop] at hx_cov
  obtain ⟨z, hzt, hxz⟩ := hx_cov; exact ⟨z, hzt, (hr_iso z.val z.property x ⟨hxI, hxz⟩ hx0).symm⟩
/-- When `1 < q`, the finiteness clause in `ODE.IsDirichletHalfWaveOn` holds automatically. -/
theorem isDirichletHalfWaveOn_iff_of_one_lt {μ ε q a b : ℝ} {k : ℕ} {u : ℝ → ℝ} (hq : 1 < q) :
    IsDirichletHalfWaveOn μ ε q a b k u ↔ a < b ∧ 1 ≤ k ∧ ContDiffOn ℝ 2 u (Icc a b) ∧
      (∀ x ∈ Ioo a b, deriv (deriv u) x = planarForceQ μ ε q (u x)) ∧ u a = 0 ∧ u b = 0 ∧
      ¬ EqOn u 0 (Icc a b) ∧ Set.ncard {x ∈ Ioo a b | u x = 0} = k - 1 := by
  rw [isDirichletHalfWaveOn_iff]
  exact ⟨fun ⟨hab, hk, hcd, hode, hua, hub, hne, _, hcard⟩ ↦
    ⟨hab, hk, hcd, hode, hua, hub, hne, hcard⟩,
    fun ⟨hab, hk, hcd, hode, hua, hub, hne, hcard⟩ ↦ ⟨hab, hk, hcd, hode, hua, hub, hne,
      (finite_zeros_of_contDiffOn_planarForceQ hab hq hcd hode hne).subset
        fun _ ⟨hx, hx0⟩ ↦ ⟨Ioo_subset_Icc_self hx, hx0⟩, hcard⟩⟩
private lemma potential_lt_of_turning_max {μ ε q X : ℝ} (hε : ε = 1 ∨ ε = -1) (hq : 1 < q)
    (hX : 0 < X) (hUX : 0 < planarPotentialU μ ε q X) (hQX : planarForceQ μ ε q X < 0) :
    ∀ y ∈ Ico 0 X, planarPotentialU μ ε q y < planarPotentialU μ ε q X := by
  have hq1 : 0 < q + 1 := by linarith
  rcases hε with rfl | rfl
  · have hXpow : X ^ (q - 1) < μ := by
      rw [planarForceQ_apply, signedPow_apply, abs_of_pos hX] at hQX; nlinarith
    have hsm : StrictMonoOn (planarPotentialU μ 1 q) (Icc 0 X) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 X)
        (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith)).continuousOn fun z hz ↦ by
          rw [interior_Icc] at hz
          rw [(hasDerivAt_planarPotentialU μ 1 (zero_lt_one.trans hq) z).deriv,
            planarForceQ_apply, signedPow_apply, abs_of_pos hz.1]
          have hzpow := Real.rpow_lt_rpow hz.1.le hz.2 (by linarith : 0 < q - 1)
          nlinarith [mul_pos hz.1 (by linarith : 0 < μ - z ^ (q - 1))]
    exact fun y hy ↦ hsm ⟨hy.1, hy.2.le⟩ ⟨hX.le, le_rfl⟩ hy.2
  · intro y hy; rcases le_or_gt (planarPotentialU μ (-1) q y) 0 with hle | hgt
    · exact hle.trans_lt hUX
    · have hypos : 0 < y := lt_of_le_of_ne hy.1 fun h0 ↦ by
        rw [← h0, planarPotentialU_zero (by linarith)] at hgt; exact lt_irrefl 0 hgt
      have hfac : ∀ z : ℝ, 0 < z → planarPotentialU μ (-1) q z =
          z ^ 2 * (μ + 2 / (q + 1) * z ^ (q - 1)) := fun z hz ↦ by
        rw [planarPotentialU_apply, abs_of_pos hz, show q + 1 = 2 + (q - 1) by ring,
          Real.rpow_add hz, Real.rpow_two]; ring
      rw [hfac y hypos] at hgt ⊢; rw [hfac X hX]
      have hlt_pow : y ^ (q - 1) < X ^ (q - 1) := Real.rpow_lt_rpow hypos.le hy.2 (by linarith)
      exact mul_lt_mul (sq_lt_sq.mpr (by rw [abs_of_pos hypos, abs_of_pos hX]; exact hy.2))
        (by linarith [mul_lt_mul_of_pos_left hlt_pow (div_pos (by norm_num : (0 : ℝ) < 2) hq1)])
        ((mul_pos_iff_of_pos_left (sq_pos_of_pos hypos)).mp hgt) (sq_pos_of_pos hX).le
private lemma zeros_symmPeriodicSol_Ioo {U : ℝ → ℝ} {E X a : ℝ} (hX : 0 < X)
    (hUcont : Continuous U) (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 X, U x < E)
    (hint0 : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume 0 X) (m : ℕ) :
    {x ∈ Ioo a (a + (m : ℝ) * (2 * quadratureTime U E 0 X)) |
        symmPeriodicSol U E X (x - a) = 0} =
      (fun j : ℕ ↦ a + (j : ℝ) * (2 * quadratureTime U E 0 X)) '' Ioo 0 m := by
  set τ := quadratureTime U E 0 X
  have hτ : 0 < 2 * τ :=
    mul_pos two_pos (quadratureTime_pos hX hUcont hint0 fun x hx ↦ hlt x ⟨hx.1.le, hx.2⟩)
  ext x; constructor
  · rintro ⟨hx, h0⟩
    obtain ⟨n, hn⟩ := (symmPeriodicSol_eq_zero_iff hX hUcont hUeven hlt hint0 (x - a)).mp h0
    have hn_pos : (0 : ℝ) < n := (mul_pos_iff_of_pos_right hτ).mp (by linarith [hx.1])
    have hn_lt : (n : ℝ) < m := (mul_lt_mul_iff_left₀ hτ).mp (by linarith [hx.2])
    lift n to ℕ using (Int.cast_pos.mp hn_pos).le; push_cast at hn hn_pos hn_lt
    exact ⟨n, ⟨Nat.cast_pos.mp hn_pos, Nat.cast_lt.mp hn_lt⟩, by dsimp; linarith⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨by linarith [mul_pos (Nat.cast_pos.mpr hj.1) hτ],
      by linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj.2) hτ]⟩, ?_⟩
    rw [add_sub_cancel_left, symmPeriodicSol_eq_zero_iff hX hUcont hUeven hlt hint0]
    exact ⟨j, by push_cast; rfl⟩
/-- For `1 < q` and `ε ∈ {-1, 1}`, any `X > 0` with `0 < U(X)` and `Q(X) < 0` is the first
positive sign-changing turning point at initial velocity `√(U(X))`. -/
theorem isSignChangingTurningPoint_of_planarForceQ_neg {μ ε q X : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hq : 1 < q) (hX : 0 < X) (hUX : 0 < planarPotentialU μ ε q X)
    (hQX : planarForceQ μ ε q X < 0) :
    IsSignChangingTurningPoint μ ε q X (Real.sqrt (planarPotentialU μ ε q X)) :=
  ⟨hX, (Real.sq_sqrt hUX.le).symm, fun y hy ↦ by
    rw [Real.sq_sqrt hUX.le]; exact potential_lt_of_turning_max hε hq hX hUX hQX y hy⟩
private lemma turningPoint_quadrature_setup {μ ε q X s : ℝ} (hq : 0 < q)
    (hturn : IsSignChangingTurningPoint μ ε q X s) (hQX : planarForceQ μ ε q X < 0) :
    0 < X ∧ (∀ y ∈ Ico 0 X, planarPotentialU μ ε q y < planarPotentialU μ ε q X) ∧
      Continuous (planarPotentialU μ ε q) ∧ IntervalIntegrable (fun u ↦
        (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q u))⁻¹) volume 0 X := by
  have hlt : ∀ y ∈ Ico 0 X, planarPotentialU μ ε q y < planarPotentialU μ ε q X :=
    fun y hy ↦ hturn.2.1.symm ▸ hturn.2.2 y hy
  exact ⟨hturn.1, hlt, continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith),
    intervalIntegrable_inv_sqrt_right_turning hturn.1 (hasDerivAt_planarPotentialU μ ε hq) hlt rfl
      hQX⟩
/-- Left-endpoint derivative on `[a, b]` of the canonical `symmPeriodicSol` half-wave profile. -/
theorem derivWithin_symmPeriodicSol_left {μ ε q a b X s : ℝ} (hab : a < b) (hq : 0 < q)
    (hs : 0 ≤ s) (hturn : IsSignChangingTurningPoint μ ε q X s) (hQX : planarForceQ μ ε q X < 0) :
    derivWithin (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q X) X (x - a)) (Icc a b) a = s := by
  obtain ⟨hX, hlt, hUc, hint⟩ := turningPoint_quadrature_setup hq hturn hQX
  let g : ℝ → ℝ := fun x ↦ x - a
  have hda := ((symmPeriodicSol_hasDerivAt hX (hasDerivAt_planarPotentialU μ ε hq)
    (planarPotentialU_neg μ ε q) hlt rfl hQX (continuous_planarForceQ_of_pos μ ε hq)
    (g a)).1.comp a ((hasDerivAt_id' a).sub_const a)).congr_deriv (mul_one _)
  change derivWithin (symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q X) X ∘ g)
    (Icc a b) a = s
  rw [hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩)]
  dsimp only [g]; rw [sub_self, symmPeriodicSolDeriv_zero hX hUc (planarPotentialU_neg μ ε q) hlt
    hint, planarPotentialU_zero (by linarith), sub_zero, hturn.2.1, Real.sqrt_sq hs]
/-- Right-endpoint derivative on `[a, b]` of the canonical `k`-arch half-wave profile. -/
theorem derivWithin_symmPeriodicSol_right {μ ε q a b X s : ℝ} {k : ℕ} (hab : a < b) (hq : 0 < q)
    (hs : 0 ≤ s) (hturn : IsSignChangingTurningPoint μ ε q X s) (hQX : planarForceQ μ ε q X < 0)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ ε q X / 2)) :
    derivWithin (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q X) X (x - a)) (Icc a b) b = (-1 : ℝ) ^ k * s := by
  obtain ⟨hX, hlt, _, _⟩ := turningPoint_quadrature_setup hq hturn hQX
  let g : ℝ → ℝ := fun x ↦ x - a
  have hdb := ((symmPeriodicSol_hasDerivAt hX (hasDerivAt_planarPotentialU μ ε hq)
    (planarPotentialU_neg μ ε q) hlt rfl hQX (continuous_planarForceQ_of_pos μ ε hq)
    (g b)).1.comp b ((hasDerivAt_id' b).sub_const a)).congr_deriv (mul_one _)
  have hlen' : b - a = (k : ℝ) *
      (2 * quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q X) 0 X) := by
    rw [← four_mul_quadratureTime_eq_signChangingTimeMap] at hlen; linarith
  change derivWithin (symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q X) X ∘ g)
    (Icc a b) b = (-1 : ℝ) ^ k * s
  rw [hdb.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab b ⟨hab.le, le_rfl⟩)]
  dsimp only [g]; rw [hlen', symmPeriodicSolDeriv_mul_half hX (hasDerivAt_planarPotentialU μ ε hq)
    (planarPotentialU_neg μ ε q) hlt rfl hQX (continuous_planarForceQ_of_pos μ ε hq) k,
    planarPotentialU_zero (by linarith), sub_zero, hturn.2.1, Real.sqrt_sq hs]
/-- **Necessary and sufficient turning-point reduction for Dirichlet half-waves** (`1 < q`,
`ε ∈ {-1, 1}`). -/
theorem isDirichletHalfWaveOn_iff_exists_turningPoint {μ ε q a b : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hε : ε = 1 ∨ ε = -1) (hq : 1 < q) :
    IsDirichletHalfWaveOn μ ε q a b k u ↔
      a < b ∧ 1 ≤ k ∧ ∃ X s : ℝ, 0 < s ∧ IsSignChangingTurningPoint μ ε q X s ∧
        planarForceQ μ ε q X < 0 ∧ b - a = (k : ℝ) * (signChangingTimeMap μ ε q X / 2) ∧
        (EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
            (planarPotentialU μ ε q X) X (x - a)) (Icc a b) ∨
          EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ ε q)
            (planarPotentialU μ ε q X) X (x - a)) (Icc a b)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨fun hu ↦ ?_, fun ⟨hab, hk, X, s, _, hturn, hQX, hlen, heq⟩ ↦ ?_⟩
  · have hab := hu.1; have hk := hu.2.1
    have hda_ne : derivWithin u (Icc a b) a ≠ 0 := hu.derivWithin_left_ne_zero hq
    let v : ℝ → ℝ := if 0 < derivWithin u (Icc a b) a then u else fun x ↦ -u x
    have hv : IsDirichletHalfWaveOn μ ε q a b k v := by
      dsimp only [v]; split_ifs <;> [exact hu; exact hu.neg]
    have hdva : derivWithin v (Icc a b) a = |derivWithin u (Icc a b) a| := by
      dsimp only [v]; split_ifs with hpos
      · exact (abs_of_pos hpos).symm
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hda_ne)]
        exact (((hu.2.2.1.differentiableOn (by decide) a ⟨le_rfl, hab.le⟩).hasDerivWithinAt.neg)
          |>.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩))
    have hdva_pos : 0 < derivWithin v (Icc a b) a := hdva ▸ abs_pos.mpr hda_ne
    let Z : Set ℝ := {x ∈ Icc a b | a < x ∧ v x = 0}
    have hZ_fin : Z.Finite := (finite_zeros_of_contDiffOn_planarForceQ hab hq hv.2.2.1 hv.2.2.2.1
      hv.2.2.2.2.2.2.1).subset fun _ ⟨hx, _, h0⟩ ↦ ⟨hx, h0⟩
    let z₁ : ℝ := hZ_fin.toFinset.min'
      (hZ_fin.toFinset_nonempty.mpr ⟨b, ⟨hab.le, le_rfl⟩, hab, hv.2.2.2.2.2.1⟩)
    have hz₁Z : z₁ ∈ Z := hZ_fin.mem_toFinset.mp (Finset.min'_mem _ _)
    obtain ⟨x₁, hx₁, hvx₁⟩ : ∃ x₁ ∈ Ioo a z₁, 0 < v x₁ := by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        ((tendsto_order.mp (hasDerivWithinAt_iff_tendsto_slope.mp
          ((hv.2.2.1.differentiableOn (by decide) a ⟨le_rfl, hab.le⟩).hasDerivWithinAt))).1
            (derivWithin v (Icc a b) a / 2) (half_lt_self hdva_pos)))
      let x₁ : ℝ := min ((a + z₁) / 2) (a + r / 2)
      have hx₁a : a < x₁ := lt_min (by linarith [hz₁Z.2.1]) (by linarith)
      have hx₁z : x₁ < z₁ := (min_le_left _ _).trans_lt (by linarith [hz₁Z.2.1])
      have hsl := hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₁a)]
                            linarith [min_le_right ((a + z₁) / 2) (a + r / 2)])
        ⟨⟨hx₁a.le, hx₁z.le.trans hz₁Z.1.2⟩, hx₁a.ne'⟩
      rw [slope_def_field, hv.2.2.2.2.1, sub_zero] at hsl
      exact ⟨x₁, ⟨hx₁a, hx₁z⟩,
        (div_pos_iff_of_pos_right (sub_pos.mpr hx₁a)).mp ((half_pos hdva_pos).trans hsl)⟩
    obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz₁Z.2.1.le)
      (hv.2.2.1.continuousOn.mono (Icc_subset_Icc_right hz₁Z.1.2))
    set X := v xm
    have hX : 0 < X := hvx₁.trans_le (hmax (Ioo_subset_Icc_self hx₁))
    have hxm_Ioo : xm ∈ Ioo a z₁ := ⟨lt_of_le_of_ne hxm.1 fun h ↦ by
        have : v a = X := h ▸ rfl; rw [hv.2.2.2.2.1] at this; linarith,
      lt_of_le_of_ne hxm.2 fun h ↦ by have : v z₁ = X := h ▸ rfl; rw [hz₁Z.2.2] at this; linarith⟩
    have hxm_ab : xm ∈ Ioo a b := ⟨hxm_Ioo.1, hxm_Ioo.2.trans_le hz₁Z.1.2⟩
    have hextr := deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
      (hmax.isLocalMax (Icc_mem_nhds hxm_Ioo.1 hxm_Ioo.2))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxm_ab) fun _ hy ↦
        ((hv.2.2.1.differentiableOn (by decide)).differentiableAt
          (Icc_mem_nhds hy.1 hy.2)).hasDerivAt)
      ((((hv.2.2.1.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
        (by norm_num)).differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds hxm_ab)).hasDerivAt
    have hQX : planarForceQ μ ε q X < 0 :=
      lt_of_le_of_ne (hv.2.2.2.1 xm hxm_ab ▸ hextr.2) fun h0 ↦ by
        have heq := eqOn_of_eq_at_on_Icc hab hq hv.2.2.1 hv.2.2.2.1 (contDiffOn_const (c := X))
          (fun _ _ ↦ by rw [deriv_const', deriv_const', h0]) (Ioo_subset_Icc_self hxm_ab) rfl
          (by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxm_ab.1 hxm_ab.2), hextr.1,
                (hasDerivWithinAt_const xm (Icc a b) X).derivWithin
                  (uniqueDiffOn_Icc hab xm (Ioo_subset_Icc_self hxm_ab))]) a ⟨le_rfl, hab.le⟩
        linarith [heq.1, hv.2.2.2.2.1]
    set s := derivWithin v (Icc a b) a
    have hEn := energy_const_on_Icc hab hq0 hv.2.2.1 hv.2.2.2.1 xm (Ioo_subset_Icc_self hxm_ab)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxm_ab.1 hxm_ab.2), hextr.1, hv.2.2.2.2.1,
      planarPotentialU_zero (by linarith)] at hEn
    have hUX : planarPotentialU μ ε q X = s ^ 2 := by linarith
    have hturn : IsSignChangingTurningPoint μ ε q X s :=
      ⟨hX, hUX, fun y hy ↦ hUX ▸ potential_lt_of_turning_max hε hq hX
        (by rw [hUX]; exact sq_pos_of_pos hdva_pos) hQX y hy⟩
    obtain ⟨_, hlt, hUc, hint⟩ := turningPoint_quadrature_setup hq0 hturn hQX
    let w : ℝ → ℝ := fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
      (planarPotentialU μ ε q X) X (x - a)
    have hw_sol := (isAngularODESol_symmPeriodicSol hq0 hX hlt hQX).shift (-a)
    have hw_a : w a = 0 := by
      simpa [w] using symmPeriodicSol_zero hX hUc (planarPotentialU_neg μ ε q) hlt hint
    have hvw : EqOn v w (Icc a b) := fun x hx ↦
      (eqOn_of_eq_at_on_Icc hab hq hv.2.2.1 hv.2.2.2.1 (hw_sol.contDiff_two hq0).contDiffOn
        (fun y _ ↦ hw_sol.deriv_deriv y) ⟨le_rfl, hab.le⟩ (hv.2.2.2.2.1.trans hw_a.symm)
        (derivWithin_symmPeriodicSol_left hab hq0 hdva_pos.le hturn hQX).symm x hx).1
    set τ := quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q X) 0 X
    have hτ : 0 < 2 * τ := mul_pos two_pos
      (quadratureTime_pos hX hUc hint fun y hy ↦ hlt y ⟨hy.1.le, hy.2⟩)
    obtain ⟨m, hm⟩ := (symmPeriodicSol_eq_zero_iff hX hUc (planarPotentialU_neg μ ε q)
      hlt hint (b - a)).mp ((hvw ⟨hab.le, le_rfl⟩).symm.trans hv.2.2.2.2.2.1)
    have hm_pos : 0 < m := Int.cast_pos.mp ((mul_pos_iff_of_pos_right hτ).mp (by linarith))
    lift m to ℕ using hm_pos.le
    have hset : {x ∈ Ioo a b | v x = 0} = (fun j : ℕ ↦ a + (j : ℝ) * (2 * τ)) '' Ioo 0 m := by
      have heq_b : b = a + (m : ℝ) * (2 * τ) := by push_cast at hm; linarith
      have hz := zeros_symmPeriodicSol_Ioo hX hUc (planarPotentialU_neg μ ε q) hlt hint m (a := a)
      rw [← heq_b] at hz; rw [← hz]; ext x
      exact ⟨fun ⟨hx, h0⟩ ↦ ⟨hx, (hvw (Ioo_subset_Icc_self hx)).symm.trans h0⟩,
        fun ⟨hx, h0⟩ ↦ ⟨hx, (hvw (Ioo_subset_Icc_self hx)).trans h0⟩⟩
    have hcard := hv.2.2.2.2.2.2.2.2
    rw [hset, Set.ncard_image_of_injective _ (fun _ _ hij ↦
      Nat.cast_injective (mul_right_cancel₀ hτ.ne' (by linarith))), Set.ncard_Ioo_nat,
      Nat.sub_zero] at hcard
    have hmk : m = k := by omega
    subst hmk; refine ⟨hab, hk, X, s, hdva_pos, hturn, hQX, ?_, ?_⟩
    · rw [← four_mul_quadratureTime_eq_signChangingTimeMap]; push_cast at hm; linarith
    · dsimp only [v] at hvw; split_ifs at hvw
      · exact Or.inl hvw
      · exact Or.inr fun _ hx ↦ neg_eq_iff_eq_neg.mp (hvw hx)
  · obtain ⟨hX, hlt, hUc, hint⟩ := turningPoint_quadrature_setup hq0 hturn hQX
    let w : ℝ → ℝ := fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
      (planarPotentialU μ ε q X) X (x - a)
    have hw_sol := (isAngularODESol_symmPeriodicSol hq0 hX hlt hQX).shift (-a)
    set τ := quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q X) 0 X
    have hτ : 0 < τ := quadratureTime_pos hX hUc hint fun y hy ↦ hlt y ⟨hy.1.le, hy.2⟩
    have hlen' : b = a + (k : ℝ) * (2 * τ) := by
      rw [← four_mul_quadratureTime_eq_signChangingTimeMap] at hlen; linarith
    have hw_hw : IsDirichletHalfWaveOn μ ε q a b k w := by
      have hset : {x ∈ Ioo a b | w x = 0} = (fun j : ℕ ↦ a + (j : ℝ) * (2 * τ)) '' Ioo 0 k :=
        hlen' ▸ zeros_symmPeriodicSol_Ioo hX hUc (planarPotentialU_neg μ ε q) hlt hint k (a := a)
      refine ⟨hab, hk, (hw_sol.contDiff_two hq0).contDiffOn, fun x _ ↦ hw_sol.deriv_deriv x,
        by simpa [w] using symmPeriodicSol_zero hX hUc (planarPotentialU_neg μ ε q) hlt hint,
        by rw [hlen']; dsimp only [w]; rw [add_sub_cancel_left,
            symmPeriodicSol_eq_zero_iff hX hUc (planarPotentialU_neg μ ε q) hlt hint]
           exact ⟨k, by push_cast; rfl⟩,
        fun h0 ↦ ?_, hset ▸ (Set.finite_Ioo 0 k).image _,
        by rw [hset, Set.ncard_image_of_injective _ (fun _ _ hij ↦ Nat.cast_injective
            (mul_right_cancel₀ (by positivity : (2 * τ) ≠ 0) (by linarith))),
            Set.ncard_Ioo_nat, Nat.sub_zero]⟩
      have hval : w (a + τ) = X := by
        dsimp only [w]; rw [add_sub_cancel_left]
        exact symmPeriodicSol_quarter hX hUc (planarPotentialU_neg μ ε q) hlt hint
      have h0v : w (a + τ) = 0 :=
        h0 ⟨by linarith, by rw [hlen']; nlinarith [(Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)]⟩
      linarith
    rcases heq with heq | heq <;> [exact hw_hw.congr heq.symm; exact hw_hw.neg.congr heq.symm]
/-- Focusing Dirichlet half-waves (`ε = 1, 1 < q`) force `0 < μ`. -/
theorem mu_pos_of_isDirichletHalfWaveOn_pos_one {μ q a b : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hq : 1 < q) (hu : IsDirichletHalfWaveOn μ 1 q a b k u) : 0 < μ := by
  obtain ⟨_, _, X, s, hs, hturn, _, _, _⟩ :=
    (isDirichletHalfWaveOn_iff_exists_turningPoint (Or.inl rfl) hq).mp hu
  by_contra hle; have hle' : μ ≤ 0 := not_lt.mp hle
  have hUX := hturn.2.1; rw [planarPotentialU_apply] at hUX
  nlinarith [sq_nonneg X, sq_pos_of_pos hs, mul_pos (div_pos (by norm_num : (0 : ℝ) < 2 * 1)
    (by linarith : 0 < q + 1)) (Real.rpow_pos_of_pos (abs_pos.mpr hturn.1.ne') (q + 1))]
/-- Rescaled kernel power-moment formula (`∫ x in a..b, |u x| ^ r`) for a Dirichlet half-wave. -/
theorem integral_abs_rpow_of_isDirichletHalfWaveOn {μ ε q a b X s r : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hq : 1 < q) (hr : 0 ≤ r) (hab : a < b) (hturn : IsSignChangingTurningPoint μ ε q X s)
    (hQX : planarForceQ μ ε q X < 0) (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ ε q X / 2))
    (heq : EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q X) X (x - a)) (Icc a b) ∨
      EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q X) X (x - a)) (Icc a b)) :
    (∫ x in a..b, |u x| ^ r) = 2 * (k : ℝ) * X ^ r *
      ∫ t in (0 : ℝ)..1, t ^ r / Real.sqrt (signChangingKernel μ ε q X t) := by
  obtain ⟨hX, hlt, hUc, hint⟩ := turningPoint_quadrature_setup (zero_lt_one.trans hq) hturn hQX
  have hab_eq : (∫ x in a..b, |u x| ^ r) = ∫ x in a..b, |symmPeriodicSol (planarPotentialU μ ε q)
      (planarPotentialU μ ε q X) X (x - a)| ^ r := intervalIntegral.integral_congr fun x hx ↦ by
    rw [uIcc_of_le hab.le] at hx; rcases heq with h1 | h1 <;> simp [h1 hx]
  have hb_eq : b = a + (k : ℝ) *
      (2 * quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q X) 0 X) := by
    rw [← four_mul_quadratureTime_eq_signChangingTimeMap] at hlen; linarith
  rw [hab_eq, hb_eq, integral_abs_rpow_symmPeriodicSol_mul_half hX hUc
    (planarPotentialU_neg μ ε q) hlt hint a k hr]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u ↦ u ^ r / Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q u))
    (a := (0 : ℝ)) (b := 1) hX.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hrew : (∫ u in (0 : ℝ)..X,
        u ^ r / Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q u)) =
      X ^ r * ∫ t in (0 : ℝ)..1, t ^ r / Real.sqrt (signChangingKernel μ ε q X t) := by
    have hmul_sub : X * ∫ t in (0 : ℝ)..1, (X * t) ^ r /
          Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q (X * t)) =
        ∫ u in (0 : ℝ)..X,
          u ^ r / Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q u) := by
      rw [hsub, mul_inv_cancel_left₀ hX.ne']
    rw [← hmul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [planarPotentialU_sub_mul_eq hX ht.1, Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX.le,
      Real.mul_rpow hX.le ht.1]; field_simp [hX.ne']
  rw [hrew]; ring
/-- Set-integral power-moment formula (`∫ x in Icc a b, |u x| ^ r`) for a Dirichlet half-wave. -/
theorem setIntegral_abs_rpow_Icc_of_isDirichletHalfWaveOn {μ ε q a b X s r : ℝ} {k : ℕ}
    {u : ℝ → ℝ} (hq : 1 < q) (hr : 0 ≤ r) (hab : a < b)
    (hturn : IsSignChangingTurningPoint μ ε q X s) (hQX : planarForceQ μ ε q X < 0)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ ε q X / 2))
    (heq : EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q X) X (x - a)) (Icc a b) ∨
      EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q X) X (x - a)) (Icc a b)) :
    (∫ x in Icc a b, |u x| ^ r) = 2 * (k : ℝ) * X ^ r *
      ∫ t in (0 : ℝ)..1, t ^ r / Real.sqrt (signChangingKernel μ ε q X t) := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab.le]
  exact integral_abs_rpow_of_isDirichletHalfWaveOn hq hr hab hturn hQX hlen heq

end LocalIccODE

/-! ### 4. Dimensionless Half-Wave Moment Integrals, Inverse Map, and `3 / 2 ≤ p` Monotonicity -/

/-- Unified dimensionless half-wave potential kernel `1 - t ^ 2 + (σ / p^*) * (1 - t ^ (2 * p^*))`
(`p^* = p.conjExponent`). -/
noncomputable def halfWaveKernel (p σ t : ℝ) : ℝ :=
  1 - t ^ 2 + σ / p.conjExponent * (1 - t ^ (2 * p.conjExponent))
theorem halfWaveKernel_def (p σ : ℝ) : halfWaveKernel p σ =
    fun t ↦ 1 - t ^ 2 + σ / p.conjExponent * (1 - t ^ (2 * p.conjExponent)) := rfl
@[simp, grind =] theorem halfWaveKernel_apply (p σ t : ℝ) : halfWaveKernel p σ t =
    1 - t ^ 2 + σ / p.conjExponent * (1 - t ^ (2 * p.conjExponent)) := rfl
/-- Real-exponent half-wave moment integral `∫₀¹ t ^ r / √(K_p(σ, t)) dt`. -/
noncomputable def halfWavePowerMoment (r p σ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ r / Real.sqrt (halfWaveKernel p σ t)
theorem halfWavePowerMoment_def (r p : ℝ) : halfWavePowerMoment r p =
    fun σ ↦ ∫ t in (0 : ℝ)..1, t ^ r / Real.sqrt (halfWaveKernel p σ t) := rfl
@[simp, grind =] theorem halfWavePowerMoment_apply (r p σ : ℝ) : halfWavePowerMoment r p σ =
    ∫ t in (0 : ℝ)..1, t ^ r / Real.sqrt (halfWaveKernel p σ t) := rfl
/-- Natural-exponent half-wave moment integral `I_{m, p}(σ) = ∫₀¹ t ^ m / √(K_p(σ, t)) dt`. -/
noncomputable def halfWaveMoment (m : ℕ) (p σ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ m / Real.sqrt (halfWaveKernel p σ t)
theorem halfWaveMoment_def (m : ℕ) (p : ℝ) : halfWaveMoment m p =
    fun σ ↦ ∫ t in (0 : ℝ)..1, t ^ m / Real.sqrt (halfWaveKernel p σ t) := rfl
theorem halfWaveMoment_apply (m : ℕ) (p σ : ℝ) : halfWaveMoment m p σ =
    ∫ t in (0 : ℝ)..1, t ^ m / Real.sqrt (halfWaveKernel p σ t) := rfl
/-- Exact agreement between `ODE.halfWaveMoment` and `ODE.halfWavePowerMoment` at `r = (m : ℝ)`. -/
theorem halfWaveMoment_eq_halfWavePowerMoment (m : ℕ) (p σ : ℝ) :
    halfWaveMoment m p σ = halfWavePowerMoment (m : ℝ) p σ := by
  simp_rw [halfWaveMoment_apply, halfWavePowerMoment_apply, Real.rpow_natCast]
/-- Scaled second half-wave moment `V_p(σ) = |σ| ^ (p - 1) * halfWaveMoment 2 p σ`. -/
noncomputable def halfWaveScaledV (p σ : ℝ) : ℝ := |σ| ^ (p - 1) * halfWaveMoment 2 p σ
theorem halfWaveScaledV_def (p : ℝ) : halfWaveScaledV p =
    fun σ ↦ |σ| ^ (p - 1) * halfWaveMoment 2 p σ := rfl
theorem halfWaveScaledV_apply (p σ : ℝ) :
    halfWaveScaledV p σ = |σ| ^ (p - 1) * halfWaveMoment 2 p σ := rfl
/-- Rescaling bridge from `ODE.signChangingKernel` at `q = 2 * p^* - 1` to `ODE.halfWaveKernel`. -/
theorem signChangingKernel_eq_mul_halfWaveKernel {μ ε p X t : ℝ} (hμ : μ ≠ 0) :
    signChangingKernel μ ε (2 * p.conjExponent - 1) X t =
      μ * halfWaveKernel p (-ε * X ^ (2 * p.conjExponent - 2) / μ) t := by
  rw [signChangingKernel_apply, halfWaveKernel_apply,
    show 2 * p.conjExponent - 1 - 1 = 2 * p.conjExponent - 2 by ring,
    show 2 * p.conjExponent - 1 + 1 = 2 * p.conjExponent by ring]
  by_cases hp : p.conjExponent = 0 <;> [simp [hp]; (field_simp [hμ, hp]; ring)]
/-- Rescaling bridge from `ODE.signChangingTimeMap` at `q = 2 * p^* - 1` to `halfWaveMoment 0 p`. -/
theorem signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment {μ ε p X : ℝ} (hμ : 0 < μ)
    (hX : 0 < X) : signChangingTimeMap μ ε (2 * p.conjExponent - 1) X =
      4 / Real.sqrt μ * halfWaveMoment 0 p (-ε * X ^ (2 * p.conjExponent - 2) / μ) := by
  rw [signChangingTimeMap_eq_kernel_integral μ ε _ hX, halfWaveMoment_apply]
  have hrew : (∫ τ in (0 : ℝ)..1,
        (Real.sqrt (signChangingKernel μ ε (2 * p.conjExponent - 1) X τ))⁻¹) =
      (Real.sqrt μ)⁻¹ * ∫ t in (0 : ℝ)..1,
        t ^ 0 / Real.sqrt (halfWaveKernel p (-ε * X ^ (2 * p.conjExponent - 2) / μ) t) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [signChangingKernel_eq_mul_halfWaveKernel hμ.ne', Real.sqrt_mul hμ.le, mul_inv, pow_zero,
      one_div]
  rw [hrew]; ring
private lemma one_lt_conjExponent {p : ℝ} (hp : 1 < p) : 1 < p.conjExponent :=
  (Real.HolderConjugate.conjExponent hp).symm.lt
private lemma one_sub_two_mul_conj_bounds {p t : ℝ} (hp : 1 < p) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - t ^ 2 ≤ 1 - t ^ (2 * p.conjExponent) ∧
      1 - t ^ (2 * p.conjExponent) ≤ p.conjExponent * (1 - t ^ 2) := by
  have hp' : 1 < p.conjExponent := one_lt_conjExponent hp
  have h1 : t ^ (2 * p.conjExponent) ≤ t ^ 2 :=
    Real.rpow_two t ▸ Real.rpow_le_rpow_of_exponent_ge' ht.1 ht.2 (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [Real.one_rpow]
  · have hu : t ^ 2 < 1 := by nlinarith [ht.1, hlt]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ p.conjExponent)
      (fun u ↦ p.conjExponent * u ^ (p.conjExponent - 1)) hu
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
      (fun _ hu' ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (sq_nonneg t) hu'.1).ne'))
    have heq := (eq_div_iff (sub_pos.mpr hu).ne').mp hslope
    rw [Real.one_rpow, ← Real.rpow_two, ← Real.rpow_mul ht.1] at heq; rw [Real.rpow_two] at heq
    nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_one ((sq_nonneg t).trans hξ.1.le) hξ.2.le
      (by linarith : 0 ≤ p.conjExponent - 1)) (by linarith : 0 ≤ p.conjExponent)]
/-- Two-sided quadratic comparison for `ODE.halfWaveKernel` across all `1 < p` and `t ∈ [0, 1]`. -/
theorem halfWaveKernel_quad_bounds {p : ℝ} (σ : ℝ) {t : ℝ} (hp : 1 < p) (ht : t ∈ Icc (0 : ℝ) 1) :
    min (1 + σ) (1 + σ / p.conjExponent) * (1 - t ^ 2) ≤ halfWaveKernel p σ t ∧
      halfWaveKernel p σ t ≤ max (1 + σ) (1 + σ / p.conjExponent) * (1 - t ^ 2) := by
  have hp' : 0 < p.conjExponent := zero_lt_one.trans (one_lt_conjExponent hp)
  obtain ⟨hlo, hhi⟩ := one_sub_two_mul_conj_bounds hp ht; rw [halfWaveKernel_apply]
  rcases le_or_gt 0 σ with hσ | hσ
  · have hle : 1 + σ / p.conjExponent ≤ 1 + σ := by
      linarith [div_le_self hσ (one_lt_conjExponent hp).le]
    rw [min_eq_right hle, max_eq_left hle]
    have hcanc : σ / p.conjExponent * (p.conjExponent * (1 - t ^ 2)) = σ * (1 - t ^ 2) := by
      field_simp [hp'.ne']
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hlo (div_nonneg hσ hp'.le)],
      by linarith [mul_le_mul_of_nonneg_left hhi (div_nonneg hσ hp'.le)]⟩
  · have hle : 1 + σ ≤ 1 + σ / p.conjExponent := by
      have : -σ / p.conjExponent ≤ -σ := div_le_self (by linarith) (one_lt_conjExponent hp).le
      linarith [show σ / p.conjExponent = -(-σ / p.conjExponent) by ring]
    rw [min_eq_left hle, max_eq_right hle]
    have hm1 := mul_le_mul_of_nonneg_left hhi (div_nonneg (by linarith : 0 ≤ -σ) hp'.le)
    have hm2 := mul_le_mul_of_nonneg_left hlo (div_nonneg (by linarith : 0 ≤ -σ) hp'.le)
    have hc2 : -σ / p.conjExponent * (p.conjExponent * (1 - t ^ 2)) = -σ * (1 - t ^ 2) := by
      field_simp [hp'.ne']
    exact ⟨by linarith [show -σ / p.conjExponent * (1 - t ^ (2 * p.conjExponent)) =
        -(σ / p.conjExponent * (1 - t ^ (2 * p.conjExponent))) by ring],
      by linarith [show -σ / p.conjExponent * (1 - t ^ (2 * p.conjExponent)) =
        -(σ / p.conjExponent * (1 - t ^ (2 * p.conjExponent))) by ring,
        show -σ / p.conjExponent * (1 - t ^ 2) = -(σ / p.conjExponent * (1 - t ^ 2)) by ring]⟩
private lemma min_one_add_pos {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) :
    0 < min (1 + σ) (1 + σ / p.conjExponent) := by
  have hp' : 1 < p.conjExponent := one_lt_conjExponent hp
  refine lt_min (by linarith) ?_; rcases le_or_gt 0 σ with h | h
  · positivity
  · linarith [(div_lt_one (by linarith : 0 < p.conjExponent)).mpr
      (by linarith : -σ < p.conjExponent), show σ / p.conjExponent = -(-σ / p.conjExponent) by ring]
/-- Strict positivity of `ODE.halfWaveKernel p σ t` for `1 < p`, `-1 < σ`, and `t ∈ [0, 1)`. -/
theorem halfWaveKernel_pos {p σ t : ℝ} (hp : 1 < p) (hσ : -1 < σ) (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < halfWaveKernel p σ t :=
  (mul_pos (min_one_add_pos hp hσ) (by nlinarith [ht.1, ht.2])).trans_le
    (halfWaveKernel_quad_bounds σ hp ⟨ht.1, ht.2.le⟩).1
private lemma continuousOn_halfWaveKernel {p : ℝ} (hp : 1 < p) (σ : ℝ) :
    ContinuousOn (halfWaveKernel p σ) (Ioo 0 1) :=
  (continuousOn_const.sub (continuousOn_id.pow 2)).add (continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_id.rpow_const
      fun _ _ ↦ Or.inr (by linarith [one_lt_conjExponent hp]))))
private lemma abs_div_kernel_mul_sqrt_le {r p x c M t v : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hM : 0 ≤ M) (ht : t ∈ Ioo (0 : ℝ) 1) (hK : c * (1 - t ^ 2) ≤ halfWaveKernel p x t)
    (hv : |v| ≤ M * (1 - t ^ 2)) :
    |t ^ r * v / (halfWaveKernel p x t * Real.sqrt (halfWaveKernel p x t))| ≤
      M / (c * Real.sqrt c) * (Real.sqrt (1 - t ^ 2))⁻¹ := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hKpos : 0 < halfWaveKernel p x t := (mul_pos hc h1t).trans_le hK
  rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le r),
    abs_of_pos (mul_pos hKpos (Real.sqrt_pos.mpr hKpos))]
  have hden : c * Real.sqrt c * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) ≤
      halfWaveKernel p x t * Real.sqrt (halfWaveKernel p x t) := by
    rw [show c * Real.sqrt c * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) =
        (c * (1 - t ^ 2)) * Real.sqrt (c * (1 - t ^ 2)) by rw [Real.sqrt_mul hc.le]; ring]
    exact mul_le_mul hK (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _) hKpos.le
  refine (div_le_div₀ (mul_nonneg hM h1t.le)
    ((mul_le_mul (Real.rpow_le_one ht.1.le ht.2.le hr) hv (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _))
    (mul_pos (mul_pos hc (Real.sqrt_pos.mpr hc)) (mul_pos h1t (Real.sqrt_pos.mpr h1t))) hden
      |>.trans_eq ?_)
  field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne', h1t.ne', (Real.sqrt_pos.mpr h1t).ne']
/-- Interval integrability of `t ^ r / √(halfWaveKernel p σ t)` on `0..1` (`1 < p`, `-1 < σ`,
`0 ≤ r`). -/
theorem intervalIntegrable_halfWavePowerMoment_integrand {r p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ)
    (hr : 0 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ r / Real.sqrt (halfWaveKernel p σ t)) volume 0 1 := by
  set c := min (1 + σ) (1 + σ / p.conjExponent); have hc : 0 < c := min_one_add_pos hp hσ
  have hdom := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul (Real.sqrt c)⁻¹)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r / Real.sqrt (halfWaveKernel p σ t)) (Ioo 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr).div (continuousOn_halfWaveKernel hp σ).sqrt
      fun _ ht ↦ (Real.sqrt_pos.mpr (halfWaveKernel_pos hp hσ ⟨ht.1.le, ht.2⟩)).ne'
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1.le r)
    (Real.sqrt_nonneg _)), div_eq_mul_inv, ← mul_inv, ← Real.sqrt_mul hc.le]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le ht.2.le hr)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans (by
      rw [one_mul]; exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc (by nlinarith [ht.1, ht.2])))
        (Real.sqrt_le_sqrt (halfWaveKernel_quad_bounds σ hp ⟨ht.1.le, ht.2.le⟩).1))
private lemma intervalIntegrable_one_sub_two_conj_div_kernel {r p σ : ℝ} (hp : 1 < p)
    (hσ : -1 < σ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ r * (1 - t ^ (2 * p.conjExponent)) /
      (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) volume 0 1 := by
  set c := min (1 + σ) (1 + σ / p.conjExponent); have hc : 0 < c := min_one_add_pos hp hσ
  have hp' : 1 < p.conjExponent := one_lt_conjExponent hp
  have hdom := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul (p.conjExponent / (c * Real.sqrt c)))
  have hK_cont := continuousOn_halfWaveKernel hp σ
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r * (1 - t ^ (2 * p.conjExponent)) /
      (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) (Ioo 0 1) :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr).mul
      (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))).div
      (hK_cont.mul hK_cont.sqrt) fun _ ht ↦ by
        have hpos := halfWaveKernel_pos hp hσ ⟨ht.1.le, ht.2⟩
        exact (mul_pos hpos (Real.sqrt_pos.mpr hpos)).ne'
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; rw [Real.norm_eq_abs]
  exact abs_div_kernel_mul_sqrt_le hc hr (by linarith) ht
    (halfWaveKernel_quad_bounds σ hp ⟨ht.1.le, ht.2.le⟩).1 (by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2.le (by linarith)))]
      exact (one_sub_two_mul_conj_bounds hp ⟨ht.1.le, ht.2.le⟩).2)
/-- Strict positivity of `ODE.halfWavePowerMoment r p σ` (`1 < p`, `-1 < σ`, `0 ≤ r`). -/
theorem halfWavePowerMoment_pos {r p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) (hr : 0 ≤ r) :
    0 < halfWavePowerMoment r p σ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_halfWavePowerMoment_integrand hp hσ hr)
    (fun _ ht ↦ div_pos (Real.rpow_pos_of_pos ht.1 r)
      (Real.sqrt_pos.mpr (halfWaveKernel_pos hp hσ ⟨ht.1.le, ht.2⟩))) zero_lt_one
/-- Strict positivity of `ODE.halfWaveMoment m p σ` (`1 < p`, `-1 < σ`). -/
theorem halfWaveMoment_pos (m : ℕ) {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) :
    0 < halfWaveMoment m p σ :=
  halfWaveMoment_eq_halfWavePowerMoment m p σ ▸ halfWavePowerMoment_pos hp hσ (Nat.cast_nonneg m)
/-- Exact evaluation `halfWaveMoment 0 p 0 = π / 2` for every `p : ℝ`. -/
@[simp, grind =] theorem halfWaveMoment_zero_zero (p : ℝ) : halfWaveMoment 0 p 0 = Real.pi / 2 := by
  have h : halfWaveMoment 0 p 0 = ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2))⁻¹ := by
    rw [halfWaveMoment_apply]; exact intervalIntegral.integral_congr fun _ _ ↦ by simp
  linarith [four_mul_integral_inv_sqrt_one_sub_sq, h]
/-- Parametric derivative of `ODE.halfWavePowerMoment r p` at `σ ∈ (-1, ∞)` (`1 < p`, `0 ≤ r`). -/
theorem hasDerivAt_halfWavePowerMoment {r p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) (hr : 0 ≤ r) :
    HasDerivAt (halfWavePowerMoment r p) (-(1 / (2 * p.conjExponent)) * ∫ t in (0 : ℝ)..1,
      t ^ r * (1 - t ^ (2 * p.conjExponent)) /
        (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) σ := by
  have hp' : 1 < p.conjExponent := one_lt_conjExponent hp
  let σ₀ : ℝ := (-1 + σ) / 2; have hσ₀ : -1 < σ₀ := by dsimp [σ₀]; linarith
  let c : ℝ := min (1 + σ₀) (1 + σ₀ / p.conjExponent); have hc : 0 < c := min_one_add_pos hp hσ₀
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ r / Real.sqrt (halfWaveKernel p x t)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(1 / (2 * p.conjExponent)) *
    (t ^ r * (1 - t ^ (2 * p.conjExponent)) /
      (halfWaveKernel p x t * Real.sqrt (halfWaveKernel p x t)))
  have hnhds : Ici σ₀ ∈ 𝓝 σ := Ici_mem_nhds (by dsimp [σ₀]; linarith)
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ici σ₀, HasDerivAt (fun y ↦ F y t) (F' x t) x ∧
      ‖F' x t‖ ≤ (1 / (2 * c * Real.sqrt c)) * (Real.sqrt (1 - t ^ 2))⁻¹ := by
    intro t ht x hx
    have h1q : 0 ≤ 1 - t ^ (2 * p.conjExponent) :=
      sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2.le (by linarith))
    have hK : c * (1 - t ^ 2) ≤ halfWaveKernel p x t :=
      (halfWaveKernel_quad_bounds σ₀ hp ⟨ht.1.le, ht.2.le⟩).1.trans (by
        rw [halfWaveKernel_apply, halfWaveKernel_apply]
        nlinarith [div_le_div_of_nonneg_right hx (by linarith : 0 ≤ p.conjExponent)])
    have hKpos : 0 < halfWaveKernel p x t := (mul_pos hc (by nlinarith [ht.1, ht.2])).trans_le hK
    have hdK : HasDerivAt (fun y ↦ halfWaveKernel p y t)
        ((1 - t ^ (2 * p.conjExponent)) / p.conjExponent) x :=
      ((((hasDerivAt_id x).div_const p.conjExponent).mul_const
        (1 - t ^ (2 * p.conjExponent))).const_add (1 - t ^ 2)).congr_deriv (by ring)
    refine ⟨((((Real.hasDerivAt_sqrt hKpos.ne').comp x hdK).inv
        (Real.sqrt_pos.mpr hKpos).ne').const_mul (t ^ r)).congr_deriv (by
          dsimp only [Function.comp_apply, F']; rw [Real.sq_sqrt hKpos.le]
          set q1 := 1 - t ^ (2 * p.conjExponent)
          field_simp [hp'.ne', hKpos.ne', (Real.sqrt_pos.mpr hKpos).ne']), ?_⟩
    dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 1 / (2 * p.conjExponent))]
    refine (mul_le_mul_of_nonneg_left (abs_div_kernel_mul_sqrt_le (x := x) hc hr
      (by linarith : 0 ≤ p.conjExponent) ht hK (by rw [abs_of_nonneg h1q]; exact
        (one_sub_two_mul_conj_bounds hp ⟨ht.1.le, ht.2.le⟩).2)) (by positivity)).trans_eq ?_
    field_simp [hp'.ne', hc.ne', (Real.sqrt_pos.mpr hc).ne']
  have hae_Ioo : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have haesm : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 1 →
      AEStronglyMeasurable g (volume.restrict (uIoc 0 1)) := fun hg ↦ by
    rw [uIoc_of_le zero_le_one]; exact hg.1.aestronglyMeasurable
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Filter.eventually_of_mem hnhds fun x hx ↦
      haesm (intervalIntegrable_halfWavePowerMoment_integrand hp (hσ₀.trans_le hx) hr))
    (intervalIntegrable_halfWavePowerMoment_integrand hp hσ hr)
    (haesm ((intervalIntegrable_one_sub_two_conj_div_kernel hp hσ hr).const_mul _))
    (hae_Ioo.mono fun _ ht htI x hx ↦ (hpt _ (ht htI) x hx).2)
    (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul _)
    (hae_Ioo.mono fun _ ht htI x hx ↦ (hpt _ (ht htI) x hx).1)).2
/-- Parametric derivative of `ODE.halfWaveMoment m p` at `σ ∈ (-1, ∞)` (`1 < p`). -/
theorem hasDerivAt_halfWaveMoment (m : ℕ) {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) :
    HasDerivAt (halfWaveMoment m p) (-(1 / (2 * p.conjExponent)) * ∫ t in (0 : ℝ)..1,
      t ^ m * (1 - t ^ (2 * p.conjExponent)) /
        (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) σ := by
  have hd := hasDerivAt_halfWavePowerMoment hp hσ (Nat.cast_nonneg m)
  rw [← funext (halfWaveMoment_eq_halfWavePowerMoment m p)] at hd
  exact hd.congr_deriv (by simp_rw [Real.rpow_natCast])
/-- Strictly negative derivative of `ODE.halfWaveMoment m p` on `(-1, ∞)` (`1 < p`). -/
theorem deriv_halfWaveMoment_neg (m : ℕ) {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) :
    deriv (halfWaveMoment m p) σ < 0 := by
  have hp' : 1 < p.conjExponent := one_lt_conjExponent hp
  rw [(hasDerivAt_halfWaveMoment m hp hσ).deriv]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ m * (1 - t ^ (2 * p.conjExponent)) /
      (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) volume 0 1 := by
    simpa [Real.rpow_natCast] using
      intervalIntegrable_one_sub_two_conj_div_kernel (r := (m : ℝ)) hp hσ (Nat.cast_nonneg m)
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun t ht ↦ ?_) zero_lt_one)
  have hK := halfWaveKernel_pos hp hσ ⟨ht.1.le, ht.2⟩
  exact div_pos (mul_pos (pow_pos ht.1 m)
    (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 (by linarith))))
    (mul_pos hK (Real.sqrt_pos.mpr hK))
/-- Continuity of `ODE.halfWavePowerMoment r p` on `(-1, ∞)` (`1 < p`, `0 ≤ r`). -/
theorem continuousOn_halfWavePowerMoment {r p : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    ContinuousOn (halfWavePowerMoment r p) (Ioi (-1)) :=
  fun _ hσ ↦ (hasDerivAt_halfWavePowerMoment hp hσ hr).continuousAt.continuousWithinAt
/-- Continuity of `ODE.halfWaveMoment m p` on `(-1, ∞)` (`1 < p`). -/
theorem continuousOn_halfWaveMoment (m : ℕ) {p : ℝ} (hp : 1 < p) :
    ContinuousOn (halfWaveMoment m p) (Ioi (-1)) :=
  fun _ hσ ↦ (hasDerivAt_halfWaveMoment m hp hσ).continuousAt.continuousWithinAt
/-- Strict decrease of `ODE.halfWaveMoment m p` on `(-1, ∞)` (`1 < p`). -/
theorem strictAntiOn_halfWaveMoment (m : ℕ) {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (halfWaveMoment m p) (Ioi (-1)) :=
  strictAntiOn_of_deriv_neg (convex_Ioi (-1)) (continuousOn_halfWaveMoment m hp)
    fun _ hσ ↦ deriv_halfWaveMoment_neg m hp (by rwa [interior_Ioi] at hσ)
/-- Endpoint blow-up `halfWaveMoment 0 p σ → +∞` as `σ → (-1)⁺` (`1 < p`). -/
theorem tendsto_halfWaveMoment_zero_nhdsGT_neg_one {p : ℝ} (hp : 1 < p) :
    Tendsto (halfWaveMoment 0 p) (𝓝[>] (-1)) atTop := by
  have hp' := Real.HolderConjugate.conjExponent hp
  have hq : 1 < 2 * p.conjExponent - 1 := by linarith [hp'.symm.lt]
  have hc1 : planarCriticalPoint 1 (2 * p.conjExponent - 1) = 1 := by
    rw [planarCriticalPoint_apply, abs_one, Real.one_rpow]
  let g : ℝ → ℝ := fun σ ↦ (-σ) ^ ((p - 1) / 2)
  have hg_tend : Tendsto g (𝓝[>] (-1)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g ?_ ?_
    · simpa [g, Real.one_rpow] using (continuousAt_id.neg.rpow_const (x := (-1 : ℝ))
        (Or.inl (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))] with σ hσ1 hσ0
      exact Real.rpow_lt_one (by linarith) (by linarith [mem_Ioi.mp hσ1]) (by linarith)
  refine (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4⁻¹) ((hc1 ▸
    tendsto_signChangingTimeMap_pos_one_nhdsLT_criticalPoint_of_one_lt zero_lt_one hq).comp
      hg_tend)).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))] with σ hσ0
  have hneg : 0 < -σ := neg_pos.mpr hσ0
  have hg_pow : g σ ^ (2 * p.conjExponent - 2) = -σ := by
    dsimp only [g]; rw [← Real.rpow_mul hneg.le, show (p - 1) / 2 * (2 * p.conjExponent - 2) = 1 by
      rw [hp'.conjugate_eq]; field_simp [(sub_pos.mpr hp).ne']; ring, Real.rpow_one]
  simp only [Function.comp_apply]
  rw [signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment zero_lt_one
    (Real.rpow_pos_of_pos hneg _), Real.sqrt_one, div_one, hg_pow, show -1 * -σ / 1 = σ by ring]
  ring
/-- Decay `halfWaveMoment 0 p σ → 0` as `σ → +∞` (`1 < p`). -/
theorem tendsto_halfWaveMoment_zero_atTop {p : ℝ} (hp : 1 < p) :
    Tendsto (halfWaveMoment 0 p) atTop (𝓝 0) := by
  have hp' := Real.HolderConjugate.conjExponent hp
  have hq : 1 < 2 * p.conjExponent - 1 := by linarith [hp'.symm.lt]
  let g : ℝ → ℝ := fun σ ↦ σ ^ ((p - 1) / 2)
  refine (show Tendsto (fun σ ↦ (4 : ℝ)⁻¹ *
      signChangingTimeMap 1 (-1) (2 * p.conjExponent - 1) (g σ)) atTop (𝓝 0) by
    simpa using ((tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt (μ := 1) hq).comp
      (tendsto_rpow_atTop (by linarith))).const_mul (4 : ℝ)⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hg_pow : g σ ^ (2 * p.conjExponent - 2) = σ := by
    dsimp only [g]; rw [← Real.rpow_mul hσ.le, show (p - 1) / 2 * (2 * p.conjExponent - 2) = 1 by
      rw [hp'.conjugate_eq]; field_simp [(sub_pos.mpr hp).ne']; ring, Real.rpow_one]
  rw [signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment zero_lt_one
    (Real.rpow_pos_of_pos hσ _), Real.sqrt_one, div_one, hg_pow, show -(-1) * σ / 1 = σ by ring]
  ring
/-- Exact global range `halfWaveMoment 0 p '' Ioi (-1) = Ioi 0` (`1 < p`). -/
theorem image_halfWaveMoment_zero_Ioi_neg_one {p : ℝ} (hp : 1 < p) :
    halfWaveMoment 0 p '' Ioi (-1) = Ioi 0 := by
  ext y; refine ⟨fun ⟨σ, hσ, hfy⟩ ↦ hfy ▸ halfWaveMoment_pos 0 hp hσ, fun hy ↦ ?_⟩
  obtain ⟨σ₂, hgt₂, hσ₂⟩ := (((tendsto_halfWaveMoment_zero_nhdsGT_neg_one hp).eventually
    (eventually_gt_atTop y)).and self_mem_nhdsWithin).exists
  obtain ⟨σ₁, hlt₁, hσ₁⟩ := (((tendsto_halfWaveMoment_zero_atTop hp).eventually
    (gt_mem_nhds hy)).and (eventually_gt_atTop σ₂)).exists
  obtain ⟨σ, hσI, heq⟩ := intermediate_value_Icc' hσ₁.le
    ((continuousOn_halfWaveMoment 0 hp).mono fun _ hz ↦ (mem_Ioi.mp hσ₂).trans_le hz.1)
    ⟨hlt₁.le, hgt₂.le⟩
  exact ⟨σ, (mem_Ioi.mp hσ₂).trans_le hσI.1, heq⟩
/-- Exact defocusing-branch range `halfWaveMoment 0 p '' Ioi 0 = Ioo 0 (π / 2)` (`1 < p`). -/
theorem image_halfWaveMoment_zero_Ioi_zero {p : ℝ} (hp : 1 < p) :
    halfWaveMoment 0 p '' Ioi 0 = Ioo 0 (Real.pi / 2) := by
  have hanti := strictAntiOn_halfWaveMoment 0 hp
  ext y; refine ⟨fun ⟨σ, hσ, hfy⟩ ↦ hfy ▸ ⟨halfWaveMoment_pos 0 hp (by linarith [mem_Ioi.mp hσ]),
    halfWaveMoment_zero_zero p ▸ hanti (by norm_num) (mem_Ioi.mpr (by linarith [mem_Ioi.mp hσ]))
      hσ⟩, fun ⟨hy0, hypi⟩ ↦ ?_⟩
  obtain ⟨σ, hσ, rfl⟩ : y ∈ halfWaveMoment 0 p '' Ioi (-1) :=
    image_halfWaveMoment_zero_Ioi_neg_one hp ▸ hy0
  refine ⟨σ, by_contra fun hle ↦ ?_, rfl⟩
  have hge := hanti.antitoneOn hσ (by norm_num : (-1 : ℝ) < 0) (not_lt.mp hle)
  rw [halfWaveMoment_zero_zero p] at hge; linarith
/-- Exact focusing-branch range `halfWaveMoment 0 p '' Ioo (-1) 0 = Ioi (π / 2)` (`1 < p`). -/
theorem image_halfWaveMoment_zero_Ioo_neg_one_zero {p : ℝ} (hp : 1 < p) :
    halfWaveMoment 0 p '' Ioo (-1) 0 = Ioi (Real.pi / 2) := by
  have hanti := strictAntiOn_halfWaveMoment 0 hp
  ext y; refine ⟨fun ⟨σ, hσ, hfy⟩ ↦ hfy ▸ (mem_Ioi.mpr (halfWaveMoment_zero_zero p ▸
    hanti hσ.1 (by norm_num) hσ.2)), fun hy ↦ ?_⟩
  obtain ⟨σ, hσ, rfl⟩ : y ∈ halfWaveMoment 0 p '' Ioi (-1) :=
    image_halfWaveMoment_zero_Ioi_neg_one hp ▸ (Real.pi_div_two_pos.trans hy)
  refine ⟨σ, ⟨hσ, by_contra fun hge ↦ ?_⟩, rfl⟩
  have hle := hanti.antitoneOn (by norm_num : (-1 : ℝ) < 0) hσ (not_lt.mp hge)
  rw [halfWaveMoment_zero_zero p] at hle; linarith [mem_Ioi.mp hy]
/-- Inverse half-wave zeroth-moment map `(0, ∞) → (-1, ∞)` (`1 < p`), defined via
`Function.invFunOn (halfWaveMoment 0 p) (Ioi (-1))`. -/
noncomputable def halfWaveMomentInv (p y : ℝ) : ℝ :=
  Function.invFunOn (halfWaveMoment 0 p) (Ioi (-1)) y
theorem halfWaveMomentInv_def (p : ℝ) :
    halfWaveMomentInv p = Function.invFunOn (halfWaveMoment 0 p) (Ioi (-1)) := rfl
private lemma exists_halfWaveMoment_zero_eq {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    ∃ σ ∈ Ioi (-1 : ℝ), halfWaveMoment 0 p σ = y := by
  have hmem : y ∈ halfWaveMoment 0 p '' Ioi (-1) :=
    (image_halfWaveMoment_zero_Ioi_neg_one hp).symm ▸ mem_Ioi.mpr hy
  exact hmem
/-- For `1 < p` and `0 < y`, `halfWaveMomentInv p y ∈ (-1, ∞)`. -/
theorem halfWaveMomentInv_mem_Ioi {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    -1 < halfWaveMomentInv p y :=
  Function.invFunOn_mem (exists_halfWaveMoment_zero_eq hp hy)
/-- Right-inverse identity `halfWaveMoment 0 p (halfWaveMomentInv p y) = y` (`1 < p`, `0 < y`). -/
@[simp, grind =] theorem halfWaveMoment_halfWaveMomentInv {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    halfWaveMoment 0 p (halfWaveMomentInv p y) = y :=
  Function.invFunOn_eq (exists_halfWaveMoment_zero_eq hp hy)
/-- Left-inverse identity `halfWaveMomentInv p (halfWaveMoment 0 p σ) = σ` (`1 < p`, `-1 < σ`). -/
@[simp, grind =] theorem halfWaveMomentInv_halfWaveMoment {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) :
    halfWaveMomentInv p (halfWaveMoment 0 p σ) = σ :=
  (strictAntiOn_halfWaveMoment 0 hp).injOn
    (halfWaveMomentInv_mem_Ioi hp (halfWaveMoment_pos 0 hp hσ)) hσ
    (halfWaveMoment_halfWaveMomentInv hp (halfWaveMoment_pos 0 hp hσ))
/-- At `y = π / 2`, `halfWaveMomentInv p (π / 2) = 0` (`1 < p`). -/
@[simp, grind =] theorem halfWaveMomentInv_pi_div_two {p : ℝ} (hp : 1 < p) :
    halfWaveMomentInv p (Real.pi / 2) = 0 := by
  rw [← halfWaveMoment_zero_zero p, halfWaveMomentInv_halfWaveMoment hp (by norm_num)]
/-- Strict decrease of `ODE.halfWaveMomentInv p` on `(0, ∞)` (`1 < p`). -/
theorem strictAntiOn_halfWaveMomentInv {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (halfWaveMomentInv p) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra hge
  have hle := (strictAntiOn_halfWaveMoment 0 hp).antitoneOn
    (halfWaveMomentInv_mem_Ioi hp hy₁) (halfWaveMomentInv_mem_Ioi hp hy₂) (not_lt.mp hge)
  rw [halfWaveMoment_halfWaveMomentInv hp hy₁, halfWaveMoment_halfWaveMomentInv hp hy₂] at hle
  linarith
/-- Sign trichotomy (`y < π / 2`): `0 < halfWaveMomentInv p y ↔ y < π / 2` (`1 < p`, `0 < y`). -/
theorem halfWaveMomentInv_pos_iff {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    0 < halfWaveMomentInv p y ↔ y < Real.pi / 2 := by
  rw [← halfWaveMomentInv_pi_div_two hp]
  exact ⟨fun h ↦ by_contra fun hge ↦ not_le_of_gt h
      ((strictAntiOn_halfWaveMomentInv hp).antitoneOn Real.pi_div_two_pos hy (not_lt.mp hge)),
    fun h ↦ strictAntiOn_halfWaveMomentInv hp hy Real.pi_div_two_pos h⟩
/-- Sign trichotomy (`π / 2 < y`): `halfWaveMomentInv p y < 0 ↔ π / 2 < y` (`1 < p`, `0 < y`). -/
theorem halfWaveMomentInv_neg_iff {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    halfWaveMomentInv p y < 0 ↔ Real.pi / 2 < y := by
  rw [← halfWaveMomentInv_pi_div_two hp]
  exact ⟨fun h ↦ by_contra fun hle ↦ not_le_of_gt h
      ((strictAntiOn_halfWaveMomentInv hp).antitoneOn hy Real.pi_div_two_pos (not_lt.mp hle)),
    fun h ↦ strictAntiOn_halfWaveMomentInv hp Real.pi_div_two_pos hy h⟩
/-- Continuity of `ODE.halfWaveMomentInv p` at every `y > 0` (`1 < p`). -/
theorem continuousAt_halfWaveMomentInv {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    ContinuousAt (halfWaveMomentInv p) y := by
  have hc : ContinuousAt (fun z ↦ -halfWaveMomentInv p z) y :=
    ((strictAntiOn_halfWaveMomentInv hp).neg).continuousAt_of_image_mem_nhds (Ioi_mem_nhds hy)
      (mem_of_superset (Iio_mem_nhds
        (by linarith [halfWaveMomentInv_mem_Ioi hp hy] : -halfWaveMomentInv p y < 1)) fun w hw ↦ by
          have hnw : -1 < -w := by linarith [mem_Iio.mp hw]
          exact ⟨halfWaveMoment 0 p (-w), halfWaveMoment_pos 0 hp hnw,
            by dsimp only; rw [halfWaveMomentInv_halfWaveMoment hp hnw, neg_neg]⟩)
  simpa using hc.neg
/-- Derivative of `ODE.halfWaveMomentInv p` at every `y > 0` (`1 < p`). -/
theorem hasDerivAt_halfWaveMomentInv {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    HasDerivAt (halfWaveMomentInv p)
      ((deriv (halfWaveMoment 0 p) (halfWaveMomentInv p y))⁻¹) y := by
  have hσ := halfWaveMomentInv_mem_Ioi hp hy
  exact HasDerivAt.of_local_left_inverse (continuousAt_halfWaveMomentInv hp hy)
    (hasDerivAt_halfWaveMoment 0 hp hσ).differentiableAt.hasDerivAt
    (deriv_halfWaveMoment_neg 0 hp hσ).ne
    (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun _ hz ↦ halfWaveMoment_halfWaveMomentInv hp hz)
/-- At `σ = 0`, `halfWaveScaledV p 0 = 0` for `1 < p`. -/
@[simp, grind =] theorem halfWaveScaledV_zero {p : ℝ} (hp : 1 < p) : halfWaveScaledV p 0 = 0 := by
  rw [halfWaveScaledV_apply, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul]
/-- Strict positivity of `halfWaveScaledV p σ` for `-1 < σ` and `σ ≠ 0` (`1 < p`). -/
theorem halfWaveScaledV_pos {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) (hne : σ ≠ 0) :
    0 < halfWaveScaledV p σ :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hne) _) (halfWaveMoment_pos 2 hp hσ)
/-- Continuity of `halfWaveScaledV p` on `(-1, ∞)` (`1 < p`). -/
theorem continuousOn_halfWaveScaledV {p : ℝ} (hp : 1 < p) :
    ContinuousOn (halfWaveScaledV p) (Ioi (-1)) :=
  (continuous_abs.continuousOn.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hp).le).mul
    (continuousOn_halfWaveMoment 2 hp)
/-- Focusing-branch derivative of `halfWaveScaledV p` on `(-1, 0)` (`1 < p`). -/
theorem hasDerivAt_halfWaveScaledV_of_neg {p σ : ℝ} (hp : 1 < p) (hσ : σ ∈ Ioo (-1) 0) :
    HasDerivAt (halfWaveScaledV p) (-(p - 1) * (-σ) ^ (p - 2) * halfWaveMoment 2 p σ +
      (-σ) ^ (p - 1) * (-(1 / (2 * p.conjExponent)) * ∫ t in (0 : ℝ)..1,
        t ^ 2 * (1 - t ^ (2 * p.conjExponent)) /
          (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t)))) σ := by
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (p - 1)) (-(p - 1) * (-σ) ^ (p - 2)) σ :=
    (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (neg_pos.mpr hσ.2).ne')).comp σ
      (hasDerivAt_neg σ)).congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring]; ring))
  refine (hd_pow.mul (hasDerivAt_halfWaveMoment 2 hp hσ.1)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hσ.2] with x hx
  rw [halfWaveScaledV_apply, Pi.mul_apply, abs_of_neg hx]
/-- Strictly negative derivative of `halfWaveScaledV p` on `(-1, 0)` for all `1 < p`. -/
theorem deriv_halfWaveScaledV_neg_of_neg {p σ : ℝ} (hp : 1 < p) (hσ : σ ∈ Ioo (-1) 0) :
    deriv (halfWaveScaledV p) σ < 0 := by
  rw [(hasDerivAt_halfWaveScaledV_of_neg hp hσ).deriv,
    ← (hasDerivAt_halfWaveMoment 2 hp hσ.1).deriv]
  linarith [mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith : -(p - 1) < 0)
      (Real.rpow_pos_of_pos (neg_pos.mpr hσ.2) (p - 2))) (halfWaveMoment_pos 2 hp hσ.1),
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (neg_pos.mpr hσ.2) (p - 1))
      (deriv_halfWaveMoment_neg 2 hp hσ.1)]
/-- Strict decrease of `halfWaveScaledV p` on `(-1, 0]` for all `1 < p`. -/
theorem strictAntiOn_halfWaveScaledV_Ioc_zero {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (halfWaveScaledV p) (Ioc (-1) 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioc (-1) 0)
    ((continuousOn_halfWaveScaledV hp).mono Ioc_subset_Ioi_self)
    fun _ hσ ↦ deriv_halfWaveScaledV_neg_of_neg hp (by rwa [interior_Ioc] at hσ)
private lemma scaledV_integrand_parts {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) :
    IntervalIntegrable (fun t : ℝ ↦ (p - 1) * (t ^ 2 / Real.sqrt (halfWaveKernel p σ t)))
      volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ ↦ σ / (2 * p.conjExponent) *
      (t ^ 2 * (1 - t ^ (2 * p.conjExponent)) /
        (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t)))) volume 0 1 ∧
    ((fun t : ℝ ↦ (p - 1) * (t ^ 2 / Real.sqrt (halfWaveKernel p σ t)) -
        σ / (2 * p.conjExponent) * (t ^ 2 * (1 - t ^ (2 * p.conjExponent)) /
          (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t)))) =ᵐ[volume.restrict (uIoc 0 1)]
      fun t : ℝ ↦ ((p - 1) * t ^ 2 * (1 - t ^ 2) +
        (2 * p - 3) / (2 * p.conjExponent) * σ * t ^ 2 * (1 - t ^ (2 * p.conjExponent))) /
        (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) := by
  have hp' : 1 < p.conjExponent := one_lt_conjExponent hp
  refine ⟨by simpa [Real.rpow_two] using
    (intervalIntegrable_halfWavePowerMoment_integrand (r := 2) hp hσ zero_le_two).const_mul (p - 1),
    by simpa [Real.rpow_two] using
      (intervalIntegrable_one_sub_two_conj_div_kernel (r := 2) hp hσ zero_le_two).const_mul
        (σ / (2 * p.conjExponent)), ?_⟩
  rw [EventuallyEq, uIoc_of_le zero_le_one, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht
  have hK := halfWaveKernel_pos hp hσ ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩
  have hsq : 0 < Real.sqrt (halfWaveKernel p σ t) := Real.sqrt_pos.mpr hK
  rw [show t ^ 2 / Real.sqrt (halfWaveKernel p σ t) = t ^ 2 * halfWaveKernel p σ t /
      (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t)) by field_simp [hK.ne', hsq.ne']]
  nth_rw 1 [halfWaveKernel_apply]; field_simp [hp'.ne', hK.ne', hsq.ne']; ring
private lemma intervalIntegrable_scaledV_combined {p σ : ℝ} (hp : 1 < p) (hσ : -1 < σ) :
    IntervalIntegrable (fun t : ℝ ↦
      ((p - 1) * t ^ 2 * (1 - t ^ 2) +
        (2 * p - 3) / (2 * p.conjExponent) * σ * t ^ 2 * (1 - t ^ (2 * p.conjExponent))) /
        (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) volume 0 1 := by
  obtain ⟨hi1, hi2, hae⟩ := scaledV_integrand_parts hp hσ; exact (hi1.sub hi2).congr_ae hae
/-- Defocusing-branch derivative decomposition of `halfWaveScaledV p` on `(0, ∞)` (`1 < p`) into a
combined `(K_p)^{3/2}` integral exhibiting the `(p - 1)` and `(2 * p - 3)` weights. -/
theorem hasDerivAt_halfWaveScaledV_of_pos {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) :
    HasDerivAt (halfWaveScaledV p) (σ ^ (p - 2) * ∫ t in (0 : ℝ)..1,
      ((p - 1) * t ^ 2 * (1 - t ^ 2) +
        (2 * p - 3) / (2 * p.conjExponent) * σ * t ^ 2 * (1 - t ^ (2 * p.conjExponent))) /
        (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) σ := by
  have hσ' : -1 < σ := by linarith
  obtain ⟨hi1, hi2, hae⟩ := scaledV_integrand_parts hp hσ'
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1) * σ ^ (p - 2)) σ := by
    simpa [show p - 1 - 1 = p - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hσ.ne')
  refine ((hd_pow.mul (hasDerivAt_halfWaveMoment 2 hp hσ')).congr_of_eventuallyEq
    (Filter.eventually_of_mem (eventually_gt_nhds hσ) fun x hx ↦ by
      change halfWaveScaledV p x = x ^ (p - 1) * halfWaveMoment 2 p x
      rw [halfWaveScaledV_apply, abs_of_pos hx])).congr_deriv ?_
  rw [halfWaveMoment_apply, show σ ^ (p - 1) = σ ^ (p - 2) * σ by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hσ, Real.rpow_one]]
  rw [show (p - 1) * σ ^ (p - 2) * (∫ t in (0 : ℝ)..1, t ^ 2 / Real.sqrt (halfWaveKernel p σ t)) +
        σ ^ (p - 2) * σ * (-(1 / (2 * p.conjExponent)) * ∫ t in (0 : ℝ)..1,
          t ^ 2 * (1 - t ^ (2 * p.conjExponent)) /
            (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t))) =
      σ ^ (p - 2) * ((∫ t in (0 : ℝ)..1, (p - 1) * (t ^ 2 / Real.sqrt (halfWaveKernel p σ t))) -
        ∫ t in (0 : ℝ)..1, σ / (2 * p.conjExponent) * (t ^ 2 * (1 - t ^ (2 * p.conjExponent)) /
          (halfWaveKernel p σ t * Real.sqrt (halfWaveKernel p σ t)))) by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring,
    ← intervalIntegral.integral_sub hi1 hi2]; congr 1
  exact intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae)
/-- **Key `3 / 2 ≤ p` monotonicity derivative theorem**: for `3 / 2 ≤ p` and `0 < σ`,
`deriv (halfWaveScaledV p) σ > 0`. -/
theorem deriv_halfWaveScaledV_pos_of_three_halves_le {p σ : ℝ} (hp : 3 / 2 ≤ p) (hσ : 0 < σ) :
    0 < deriv (halfWaveScaledV p) σ := by
  have hp1 : 1 < p := by linarith
  have hp' : 1 < p.conjExponent := one_lt_conjExponent hp1
  rw [(hasDerivAt_halfWaveScaledV_of_pos hp1 hσ).deriv]
  refine mul_pos (Real.rpow_pos_of_pos hσ _)
    (intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_scaledV_combined hp1 (by linarith)) (fun t ht ↦ ?_) zero_lt_one)
  have hK := halfWaveKernel_pos (σ := σ) hp1 (by linarith) ⟨ht.1.le, ht.2⟩
  have hterm1 : 0 < (p - 1) * t ^ 2 * (1 - t ^ 2) :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos ht.1)) (by nlinarith [ht.1, ht.2])
  have hterm2 : 0 ≤ (2 * p - 3) / (2 * p.conjExponent) * σ * t ^ 2 *
      (1 - t ^ (2 * p.conjExponent)) := by
    have : 0 ≤ 2 * p - 3 := by linarith
    have : 0 ≤ 1 - t ^ (2 * p.conjExponent) :=
      sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2.le (by linarith))
    positivity
  exact div_pos (by linarith) (mul_pos hK (Real.sqrt_pos.mpr hK))
/-- Strict monotonicity of `ODE.halfWaveScaledV p` on `[0, ∞)` whenever `3 / 2 ≤ p`. -/
theorem strictMonoOn_halfWaveScaledV_Ici_zero {p : ℝ} (hp : 3 / 2 ≤ p) :
    StrictMonoOn (halfWaveScaledV p) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((continuousOn_halfWaveScaledV (by linarith)).mono fun _ hx ↦
      mem_Ioi.mpr (by linarith [mem_Ici.mp hx]))
    fun _ hσ ↦ deriv_halfWaveScaledV_pos_of_three_halves_le hp (by rwa [interior_Ici] at hσ)
/-- **Threshold sharpness (`1 < p < 3 / 2`)**: `halfWaveScaledV p σ → 0` as `σ → +∞`. -/
theorem tendsto_halfWaveScaledV_atTop_zero_of_lt_three_halves {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 3 / 2) : Tendsto (halfWaveScaledV p) atTop (𝓝 0) := by
  have hp' : 0 < p.conjExponent := zero_lt_one.trans (one_lt_conjExponent hp1)
  let C : ℝ := Real.sqrt p.conjExponent * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2))⁻¹
  have hpow0 : Tendsto (fun σ : ℝ ↦ C * σ ^ (p - 3 / 2)) atTop (𝓝 0) :=
    ((show Tendsto (fun σ : ℝ ↦ C * (σ ^ (3 / 2 - p))⁻¹) atTop (𝓝 (C * 0)) from
      (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by linarith))).const_mul C).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun σ hσ ↦ by
          simp only [← Real.rpow_neg hσ.le, show -(3 / 2 - p) = p - 3 / 2 by ring])).trans (by simp)
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun σ hσ ↦
    (halfWaveScaledV_pos hp1 (by linarith) hσ.ne').le) ?_ hpow0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hle_int : halfWaveMoment 2 p σ ≤
      Real.sqrt (p.conjExponent / σ) * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2))⁻¹ := by
    rw [halfWaveMoment_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      (by simpa [Real.rpow_two] using
        intervalIntegrable_halfWavePowerMoment_integrand (r := 2) hp1 (by linarith) zero_le_two)
      (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul _) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_of_le_of_ne ht.2 ht1]
    have hKlb : σ / p.conjExponent * (1 - t ^ 2) ≤ halfWaveKernel p σ t := by
      have h := (halfWaveKernel_quad_bounds σ hp1 ht).1
      rw [min_eq_right (by linarith [div_le_self hσ.le (one_lt_conjExponent hp1).le])] at h
      linarith
    refine ((div_le_div_of_nonneg_right (by nlinarith [ht.1, ht.2]) (Real.sqrt_nonneg _)).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos (div_pos hσ hp') h1t))
        (Real.sqrt_le_sqrt hKlb))).trans_eq ?_
    rw [Real.sqrt_mul (div_nonneg hσ.le hp'.le), Real.sqrt_div hσ.le, Real.sqrt_div hp'.le,
      one_div, mul_inv, inv_div]
  rw [halfWaveScaledV_apply, abs_of_pos hσ]
  refine (mul_le_mul_of_nonneg_left hle_int (Real.rpow_nonneg hσ.le _)).trans_eq ?_
  dsimp only [C]; rw [Real.sqrt_div hp'.le, div_eq_mul_inv, Real.sqrt_eq_rpow (x := σ),
    ← Real.rpow_neg hσ.le]
  have hexp : σ ^ (p - 1) * σ ^ (-(1 / 2 : ℝ)) = σ ^ (p - 3 / 2) := by
    rw [← Real.rpow_add hσ]; congr 1; ring
  linear_combination (Real.sqrt p.conjExponent * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2))⁻¹) *
    hexp
/-- **Threshold sharpness corollary (`1 < p < 3 / 2`)**: `halfWaveScaledV p` is not monotone on
`(0, ∞)`. -/
theorem not_monotoneOn_halfWaveScaledV_Ioi_zero_of_lt_three_halves {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 3 / 2) : ¬ MonotoneOn (halfWaveScaledV p) (Ioi 0) := fun hmono ↦ by
  obtain ⟨σ, hlt, hgt⟩ := (((tendsto_halfWaveScaledV_atTop_zero_of_lt_three_halves hp1 hp2)
    |>.eventually (gt_mem_nhds (halfWaveScaledV_pos hp1 (by norm_num) one_ne_zero))).and
      (eventually_gt_atTop (1 : ℝ))).exists
  exact not_le_of_gt hlt (hmono zero_lt_one (zero_lt_one.trans hgt) hgt.le)
/-- At `p = 2`, `halfWaveKernel 2 σ t = 1 - t ^ 2 + (σ / 2) * (1 - t ^ 4)`. -/
theorem halfWaveKernel_two (σ t : ℝ) :
    halfWaveKernel 2 σ t = 1 - t ^ 2 + σ / 2 * (1 - t ^ 4) := by
  rw [halfWaveKernel_apply, Real.HolderConjugate.two_two.conjExponent_eq,
    show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
/-- Exact bridge at `p = 2`: `ODE.halfWaveMoment m 2 σ = TauCeti.Real.quarticMoment m σ`. -/
theorem halfWaveMoment_two_eq_quarticMoment (m : ℕ) (σ : ℝ) :
    halfWaveMoment m 2 σ = TauCeti.Real.quarticMoment m σ := by
  simp_rw [halfWaveMoment_apply, TauCeti.Real.quarticMoment_def, halfWaveKernel_two]
/-- Closed-form elliptic evaluation of `halfWaveMoment 0 2 σ` for `-1 < σ`. -/
theorem halfWaveMoment_zero_two {σ : ℝ} (hσ : -1 < σ) : halfWaveMoment 0 2 σ =
    2 / Real.sqrt (4 + 2 * σ) * TauCeti.Real.ellipticKParam (-σ / (2 + σ)) := by
  rw [halfWaveMoment_two_eq_quarticMoment, TauCeti.Real.quarticMoment_zero hσ]
/-- Closed-form elliptic evaluation of `halfWaveScaledV 2 σ` on `0 ≤ σ`. -/
theorem halfWaveScaledV_two_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : halfWaveScaledV 2 σ =
    Real.sqrt (4 + 2 * σ) * (TauCeti.Real.ellipticEParam (-σ / (2 + σ)) -
      TauCeti.Real.ellipticKParam (-σ / (2 + σ))) := by
  rw [halfWaveScaledV_apply, abs_of_nonneg hσ, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    halfWaveMoment_two_eq_quarticMoment, TauCeti.Real.mul_quarticMoment_two (by linarith)]
/-- Closed-form elliptic evaluation of `halfWaveScaledV 2 σ` on `-1 < σ ≤ 0`. -/
theorem halfWaveScaledV_two_of_nonpos {σ : ℝ} (hσ : -1 < σ) (hσ0 : σ ≤ 0) : halfWaveScaledV 2 σ =
    Real.sqrt (4 + 2 * σ) * (TauCeti.Real.ellipticKParam (-σ / (2 + σ)) -
      TauCeti.Real.ellipticEParam (-σ / (2 + σ))) := by
  rw [halfWaveScaledV_apply, abs_of_nonpos hσ0, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    halfWaveMoment_two_eq_quarticMoment]
  linear_combination -TauCeti.Real.mul_quarticMoment_two hσ
/-- Closed-form elliptic evaluation of `halfWaveMoment 4 2 σ` for `-1 < σ` and `σ ≠ 0`. -/
theorem halfWaveMoment_four_two {σ : ℝ} (hσ : -1 < σ) (hσ0 : σ ≠ 0) : halfWaveMoment 4 2 σ =
    Real.sqrt (4 + 2 * σ) / (3 * σ ^ 2) * ((4 + σ) * TauCeti.Real.ellipticKParam (-σ / (2 + σ)) -
      4 * TauCeti.Real.ellipticEParam (-σ / (2 + σ))) := by
  rw [halfWaveMoment_two_eq_quarticMoment, TauCeti.Real.quarticMoment_four hσ hσ0]
/-- Division-free scaled fourth-moment identity at `p = 2` for all `-1 < σ` (including `σ = 0`). -/
theorem sq_mul_halfWaveMoment_four_two {σ : ℝ} (hσ : -1 < σ) :
    σ ^ 2 * halfWaveMoment 4 2 σ = Real.sqrt (4 + 2 * σ) / 3 *
      ((4 + σ) * TauCeti.Real.ellipticKParam (-σ / (2 + σ)) -
        4 * TauCeti.Real.ellipticEParam (-σ / (2 + σ))) := by
  by_cases h0 : σ = 0
  · subst h0; simp [TauCeti.Real.ellipticKParam_zero, TauCeti.Real.ellipticEParam_zero]
  · rw [halfWaveMoment_four_two hσ h0]; field_simp [h0]

/-! ### 5. Concrete Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-vacuity witness: explicit single-arch cubic defocusing Dirichlet half-wave on `[0, 1]`. -/
theorem exists_isDirichletHalfWaveOn_witness :
    ∃ u : ℝ → ℝ, IsDirichletHalfWaveOn 0 (-1) 3 0 1 1 u := by
  have hU_eq : ∀ z : ℝ, 0 ≤ z → planarPotentialU 0 (-1) 3 z = z ^ (4 : ℝ) / 2 := fun z hz ↦ by
    rw [planarPotentialU_apply, abs_of_nonneg hz, show (3 : ℝ) + 1 = 4 by norm_num]; ring
  have hQ₁ : planarForceQ 0 (-1) 3 1 < 0 := by
    rw [planarForceQ_apply, signedPow_one_right]; norm_num
  have hturn₁ := isSignChangingTurningPoint_of_planarForceQ_neg (Or.inr rfl) (by norm_num)
    zero_lt_one (by rw [hU_eq 1 zero_le_one, Real.one_rpow]; norm_num) hQ₁
  obtain ⟨_, hlt₁, hUc₁, hint₁⟩ := turningPoint_quadrature_setup (by norm_num) hturn₁ hQ₁
  have hT₁_pos : 0 < signChangingTimeMap 0 (-1) 3 1 := by
    rw [← four_mul_quadratureTime_eq_signChangingTimeMap]
    exact mul_pos (by norm_num)
      (quadratureTime_pos zero_lt_one hUc₁ hint₁ fun y hy ↦ hlt₁ y ⟨hy.1.le, hy.2⟩)
  set X := signChangingTimeMap 0 (-1) 3 1 / 2; have hX : 0 < X := half_pos hT₁_pos
  have hUX_pos : 0 < planarPotentialU 0 (-1) 3 X := by
    rw [hU_eq X hX.le]; exact div_pos (Real.rpow_pos_of_pos hX 4) two_pos
  have hQX : planarForceQ 0 (-1) 3 X < 0 := by
    rw [planarForceQ_apply, signedPow_of_pos hX]; linarith [Real.rpow_pos_of_pos hX (3 : ℝ)]
  have hTX : signChangingTimeMap 0 (-1) 3 X = 2 := by
    rw [signChangingTimeMap_zero_neg_one_scaling (q := 3) hX, show (3 : ℝ) - 1 = 2 by norm_num,
      Real.rpow_two, Real.sqrt_sq hX.le]; dsimp only [X]; field_simp [hT₁_pos.ne']
  refine ⟨fun x ↦ symmPeriodicSol (planarPotentialU 0 (-1) 3)
      (planarPotentialU 0 (-1) 3 X) X (x - 0), ?_⟩
  rw [isDirichletHalfWaveOn_iff_exists_turningPoint (Or.inr rfl) (by norm_num)]
  exact ⟨zero_lt_one, le_rfl, X, Real.sqrt (planarPotentialU 0 (-1) 3 X),
    Real.sqrt_pos.mpr hUX_pos,
    isSignChangingTurningPoint_of_planarForceQ_neg (Or.inr rfl) (by norm_num) hX hUX_pos hQX,
    hQX, by rw [hTX]; norm_num, Or.inl fun _ _ ↦ rfl⟩
/-- Non-tautology witness: the zero function never satisfies `ODE.IsDirichletHalfWaveOn`. -/
theorem not_isDirichletHalfWaveOn_zero (μ ε q a b : ℝ) (k : ℕ) :
    ¬ IsDirichletHalfWaveOn μ ε q a b k 0 := fun h ↦ h.2.2.2.2.2.2.1 (fun _ _ ↦ rfl)
/-- Non-tautology witness: for `1 < q` and `μ ≤ 0`, no focusing (`ε = 1`) half-wave exists. -/
theorem not_isDirichletHalfWaveOn_pos_one_of_nonpos {μ q a b : ℝ} {k : ℕ} (hq : 1 < q)
    (hμ : μ ≤ 0) (u : ℝ → ℝ) : ¬ IsDirichletHalfWaveOn μ 1 q a b k u :=
  fun hu ↦ not_lt_of_ge hμ (mu_pos_of_isDirichletHalfWaveOn_pos_one hq hu)

end ODE
