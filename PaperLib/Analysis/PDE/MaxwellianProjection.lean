/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# 1D Isothermal Shifted Maxwellian and Hydrodynamic BGK Projection

The one-dimensional isothermal shifted Maxwellian distribution on $\mathbb{R}$, its exact
Gaussian velocity moments, velocity and parameter derivatives, and the canonical
$L^2(\mathcal{M}^{-1}\,\mathrm{d}v)$-orthogonal BGK hydrodynamic projection onto the mass and
momentum collision-invariant subspace $\mathrm{span}\{\mathcal{M}, (v - c)\mathcal{M}\}$.

## Main declarations

- **Shifted 1D Maxwellian and derivatives**: `maxwellian1D`, `maxwellian1D_def`,
  `maxwellian1D_apply`, `maxwellian1D_pos`, `maxwellian1D_nonneg`, `maxwellian1D_zero_density`,
  `maxwellian1D_eq_rpow`, `contDiff_maxwellian1D_vel`, `hasDerivAt_maxwellian1D_vel`,
  `deriv_maxwellian1D_vel`, `hasDerivAt_maxwellian1D_param`,
  `hasDerivAt_maxwellian1D_param_mul`.
- **Integrability and exact Gaussian moments**: `integrable_maxwellian1D`,
  `integrable_sub_pow_mul_maxwellian1D`, `integrable_pow_mul_maxwellian1D`,
  `integral_maxwellian1D`, `integral_sub_mul_maxwellian1D`, `integral_mul_maxwellian1D`,
  `integral_sub_sq_mul_maxwellian1D`, `integral_sq_mul_maxwellian1D`,
  `integral_sub_cube_mul_maxwellian1D`, `integral_vel_deriv_maxwellian1D`,
  `integral_sub_mul_vel_deriv_maxwellian1D`, `integral_mul_vel_deriv_maxwellian1D`.
- **Hydrodynamic projection $\Pi_{\mathcal{M}}$ and microscopic complement
  $\Pi_{\mathcal{M}}^{\perp}$**: `maxwellianProj1D`, `maxwellianProj1D_def`,
  `maxwellianProj1D_apply`, `maxwellianProjPerp1D`, `maxwellianProjPerp1D_def`,
  `maxwellianProjPerp1D_apply`, `maxwellianProj1D_zero`, `maxwellianProj1D_smul`,
  `maxwellianProj1D_add`, `maxwellianProj1D_neg`, `maxwellianProj1D_sub`,
  `maxwellianProjPerp1D_zero`, `maxwellianProjPerp1D_smul`, `maxwellianProjPerp1D_add`,
  `maxwellianProjPerp1D_neg`, `maxwellianProjPerp1D_sub`, `maxwellianProj1D_add_perp`,
  `maxwellianProjPerp1D_eq_expanded`, `maxwellianProj1D_self`,
  `maxwellianProj1D_sub_mul_self`, `maxwellianProj1D_mul_self`,
  `maxwellianProj1D_vel_deriv`, `maxwellianProj1D_affine_mul_self`,
  `maxwellianProj1D_eq_zero_of_moments_zero`, `maxwellianProj1D_idem`,
  `maxwellianProjPerp1D_idem`, `maxwellianProj1D_perp_eq_zero`,
  `maxwellianProjPerp1D_proj_eq_zero`, `integrable_maxwellianProj1D`,
  `integrable_sub_mul_maxwellianProj1D`, `integrable_mul_maxwellianProj1D`,
  `integral_maxwellianProj1D`, `integral_sub_mul_maxwellianProj1D`,
  `integral_mul_maxwellianProj1D`, `integral_maxwellianProjPerp1D_eq_zero`,
  `integral_mul_maxwellianProjPerp1D_eq_zero`, `maxwellianProjPerp1D_sub_sq_mul_self`,
  `maxwellianProjPerp1D_mul_sub_mul_self`, `maxwellianProj1D_eq_zero_iff_moments`,
  `hasDerivAt_maxwellianProj1D_vel`, `hasDerivAt_maxwellianProj1D_param`.
- **Non-vacuity and sharpness witnesses**: `maxwellian1D_unit_witness`,
  `maxwellian1D_shifted_witness`, `maxwellianProj1D_microProfile_witness`.

## References

* Zeyu Liu, Fabrice Deluzet, Chang Yang, *An Asymptotic-Preserving Scheme for Plasma Simulation
  in Quasi-Neutral and Low-Mach-Number Regimes with Kinetic Upgrades*, arXiv:2608.07197 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace KineticTransport

open MeasureTheory Filter Real

/-! ### Shifted 1D Maxwellian Distribution -/

section Maxwellian1D

/-- The one-dimensional isothermal shifted Maxwellian distribution with mass density `n`,
mean velocity `c`, and temperature `T`:
$$\mathcal{M}(n, c, T, v) = \frac{n}{\sqrt{2\pi T}} \exp\!\left(-\frac{(v - c)^2}{2T}\right).$$ -/
noncomputable def maxwellian1D (n c T v : ℝ) : ℝ :=
  n / Real.sqrt (2 * Real.pi * T) * Real.exp (-((v - c) ^ 2) / (2 * T))

/-- Function-level unfolding of `maxwellian1D`. -/
theorem maxwellian1D_def (n c T : ℝ) :
    maxwellian1D n c T =
      fun v ↦ n / Real.sqrt (2 * Real.pi * T) * Real.exp (-((v - c) ^ 2) / (2 * T)) :=
  funext fun _ ↦ by rw [maxwellian1D]

@[simp, grind =]
theorem maxwellian1D_apply (n c T v : ℝ) :
    maxwellian1D n c T v =
      n / Real.sqrt (2 * Real.pi * T) * Real.exp (-((v - c) ^ 2) / (2 * T)) := by
  rw [maxwellian1D]

/-- Positivity of `maxwellian1D n c T v` when `0 < n` and `0 < T`. -/
theorem maxwellian1D_pos {n T : ℝ} (hn : 0 < n) (hT : 0 < T) (c v : ℝ) :
    0 < maxwellian1D n c T v := by
  rw [maxwellian1D_apply]
  have h2piT : 0 < 2 * Real.pi * T := by positivity
  exact mul_pos (div_pos hn (Real.sqrt_pos.mpr h2piT)) (Real.exp_pos _)

/-- Nonnegativity of `maxwellian1D n c T v` when `0 ≤ n` (for every `c, T, v : ℝ`,
in particular for `0 ≤ T`). -/
theorem maxwellian1D_nonneg {n : ℝ} (hn : 0 ≤ n) (c T v : ℝ) :
    0 ≤ maxwellian1D n c T v := by
  rw [maxwellian1D_apply]
  exact mul_nonneg (div_nonneg hn (Real.sqrt_nonneg _)) (Real.exp_pos _).le

/-- Vanishing of `maxwellian1D` at zero density `n = 0`. -/
theorem maxwellian1D_zero_density (c T v : ℝ) : maxwellian1D 0 c T v = 0 := by
  rw [maxwellian1D_apply, zero_div, zero_mul]

/-- Equivalence between the square-root normalization `1 / √(2πT)` and the real-power form
`(1 / (2πT))^(1/2)` in `maxwellian1D` when `0 < T`. -/
theorem maxwellian1D_eq_rpow (n c : ℝ) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    maxwellian1D n c T v =
      n * (1 / (2 * Real.pi * T)) ^ (1 / 2 : ℝ) * Real.exp (-((v - c) ^ 2) / (2 * T)) := by
  rw [maxwellian1D_apply]
  have h2piT : 0 ≤ 2 * Real.pi * T := by positivity
  have hrpow : (1 / (2 * Real.pi * T)) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (2 * Real.pi * T) := by
    rw [one_div, Real.inv_rpow h2piT, ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow, mul_one_div]

/-- Smoothness (`C^∞`) of the velocity profile `v ↦ maxwellian1D n c T v`. -/
theorem contDiff_maxwellian1D_vel (n c T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ maxwellian1D n c T v) := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ v - c) := contDiff_id.sub contDiff_const
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ Real.exp (-((v - c) ^ 2) / (2 * T))) :=
    (((hsub.pow 2).neg).div_const (2 * T)).exp
  simpa only [maxwellian1D_apply] using contDiff_const.mul hexp

/-- Velocity derivative of `maxwellian1D`:
$$\partial_v \mathcal{M}(n, c, T, v) = -\frac{v - c}{T} \mathcal{M}(n, c, T, v).$$ -/
theorem hasDerivAt_maxwellian1D_vel (n c : ℝ) {T : ℝ} (hT : T ≠ 0) (v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ maxwellian1D n c T w) (-((v - c) / T) * maxwellian1D n c T v) v := by
  have hsub : HasDerivAt (fun w : ℝ ↦ w - c) 1 v := (hasDerivAt_id v).sub_const c
  have hsq : HasDerivAt (fun w : ℝ ↦ (w - c) ^ 2) (2 * (v - c) * 1) v := by
    simpa [pow_one] using hsub.fun_pow 2
  have harg : HasDerivAt (fun w : ℝ ↦ -((w - c) ^ 2) / (2 * T)) (-(2 * (v - c) * 1) / (2 * T)) v :=
    hsq.neg.div_const (2 * T)
  have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-((w - c) ^ 2) / (2 * T)))
      (Real.exp (-((v - c) ^ 2) / (2 * T)) * (-(2 * (v - c) * 1) / (2 * T))) v :=
    harg.exp
  have hmul := hexp.const_mul (n / Real.sqrt (2 * Real.pi * T))
  have hfun : (fun w : ℝ ↦ maxwellian1D n c T w) =
      fun w : ℝ ↦ n / Real.sqrt (2 * Real.pi * T) * Real.exp (-((w - c) ^ 2) / (2 * T)) :=
    maxwellian1D_def n c T
  rw [hfun]
  convert hmul using 1
  rw [maxwellian1D_apply]
  field_simp [hT]

/-- Closed-form `deriv` of the velocity profile `maxwellian1D n c T` for `T ≠ 0`. -/
theorem deriv_maxwellian1D_vel (n c : ℝ) {T : ℝ} (hT : T ≠ 0) (v : ℝ) :
    deriv (maxwellian1D n c T) v = -((v - c) / T) * maxwellian1D n c T v :=
  (hasDerivAt_maxwellian1D_vel n c hT v).deriv

/-- Parameter derivative of `r ↦ maxwellian1D (n r) (c r) T v` when `n` and `c` are
differentiable at `s` and `T ≠ 0`. -/
theorem hasDerivAt_maxwellian1D_param {n c : ℝ → ℝ} {n' c' s T : ℝ}
    (hn : HasDerivAt n n' s) (hc : HasDerivAt c c' s) (hT : T ≠ 0) (v : ℝ) :
    HasDerivAt (fun r : ℝ ↦ maxwellian1D (n r) (c r) T v)
      (n' / Real.sqrt (2 * Real.pi * T) * Real.exp (-((v - c s) ^ 2) / (2 * T)) +
        c' * ((v - c s) / T) * maxwellian1D (n s) (c s) T v) s := by
  have hpre : HasDerivAt (fun r : ℝ ↦ n r / Real.sqrt (2 * Real.pi * T))
      (n' / Real.sqrt (2 * Real.pi * T)) s := hn.div_const _
  have hsub : HasDerivAt (fun r : ℝ ↦ v - c r) (-c') s := by
    simpa using hc.const_sub v
  have hsq : HasDerivAt (fun r : ℝ ↦ (v - c r) ^ 2) (2 * (v - c s) * (-c')) s := by
    simpa [pow_one] using hsub.fun_pow 2
  have harg : HasDerivAt (fun r : ℝ ↦ -((v - c r) ^ 2) / (2 * T))
      (-(2 * (v - c s) * (-c')) / (2 * T)) s :=
    hsq.neg.div_const (2 * T)
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-((v - c r) ^ 2) / (2 * T)))
      (Real.exp (-((v - c s) ^ 2) / (2 * T)) * (-(2 * (v - c s) * (-c')) / (2 * T))) s :=
    harg.exp
  have hprod := hpre.fun_mul hexp
  have hfun : (fun r : ℝ ↦ maxwellian1D (n r) (c r) T v) =
      fun r : ℝ ↦ (n r / Real.sqrt (2 * Real.pi * T)) *
        Real.exp (-((v - c r) ^ 2) / (2 * T)) := by
    funext r; exact maxwellian1D_apply (n r) (c r) T v
  rw [hfun]
  convert hprod using 1
  rw [maxwellian1D_apply]
  field_simp [hT]

/-- Multiplicative form of the parameter derivative of `maxwellian1D (n r) (c r) T v`
when `n s ≠ 0` and `T ≠ 0`. -/
theorem hasDerivAt_maxwellian1D_param_mul {n c : ℝ → ℝ} {n' c' s T : ℝ}
    (hn : HasDerivAt n n' s) (hc : HasDerivAt c c' s) (hns : n s ≠ 0) (hT : T ≠ 0) (v : ℝ) :
    HasDerivAt (fun r : ℝ ↦ maxwellian1D (n r) (c r) T v)
      ((n' / n s + c' * (v - c s) / T) * maxwellian1D (n s) (c s) T v) s := by
  convert hasDerivAt_maxwellian1D_param hn hc hT v using 1
  rw [maxwellian1D_apply]
  field_simp [hns, hT]

end Maxwellian1D

/-! ### Integrability and Exact Gaussian Velocity Moments -/

section Moments

private lemma maxwellian1D_eq_shift_gaussian (n c T v : ℝ) :
    maxwellian1D n c T v =
      (n / Real.sqrt (2 * Real.pi * T)) * Real.exp (-(1 / (2 * T)) * (v - c) ^ 2) := by
  rw [maxwellian1D_apply]
  congr 2
  ring

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) volume := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h := integrable_rpow_mul_exp_neg_mul_sq hb hk
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_natCast]

/-- Integrability of `v ↦ maxwellian1D n c T v` on `ℝ` for `0 < T`. -/
theorem integrable_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : ℝ ↦ maxwellian1D n c T v) volume := by
  have hb : 0 < 1 / (2 * T) := by positivity
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(1 / (2 * T)) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hshift := (hbase.comp_sub_right c).const_mul (n / Real.sqrt (2 * Real.pi * T))
  refine hshift.congr (Eventually.of_forall fun v ↦ ?_)
  exact (maxwellian1D_eq_shift_gaussian n c T v).symm

/-- Integrability of centered polynomial moments `v ↦ (v - c) ^ k * maxwellian1D n c T v`
on `ℝ` for every `k : ℕ` and `0 < T`. -/
theorem integrable_sub_pow_mul_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Integrable (fun v : ℝ ↦ (v - c) ^ k * maxwellian1D n c T v) volume := by
  have hb : 0 < 1 / (2 * T) := by positivity
  have hbase := ((integrable_pow_mul_exp_neg_mul_sq hb k).comp_sub_right c).const_mul
    (n / Real.sqrt (2 * Real.pi * T))
  refine hbase.congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [maxwellian1D_eq_shift_gaussian]
  ring

/-- Integrability of raw polynomial moments `v ↦ v ^ k * maxwellian1D n c T v`
on `ℝ` for every `k : ℕ` and `0 < T`. -/
theorem integrable_pow_mul_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ k * maxwellian1D n c T v) volume := by
  have hsum : ∀ m : ℕ, Integrable
      (fun v : ℝ ↦ ∑ j ∈ Finset.range m,
        ((c ^ (k - j) * (k.choose j : ℝ)) * ((v - c) ^ j * maxwellian1D n c T v))) volume := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hterm : Integrable
          (fun v : ℝ ↦ (c ^ (k - m) * (k.choose m : ℝ)) *
            ((v - c) ^ m * maxwellian1D n c T v)) volume :=
        (integrable_sub_pow_mul_maxwellian1D n c hT m).const_mul _
      refine (ih.add hterm).congr (Eventually.of_forall fun v ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Finset.sum_range_succ]
  refine (hsum (k + 1)).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hbin : v ^ k = ∑ j ∈ Finset.range (k + 1), (v - c) ^ j * c ^ (k - j) * (k.choose j : ℝ) := by
    simpa [sub_add_cancel] using add_pow (v - c) c k
  rw [hbin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Zeroth velocity moment (total mass):
$$\int_{\mathbb{R}} \mathcal{M}(n, c, T, v)\,\mathrm{d}v = n$$ for $T > 0$. -/
theorem integral_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ v : ℝ, maxwellian1D n c T v) = n := by
  have heq : (fun v : ℝ ↦ maxwellian1D n c T v) =
      fun v : ℝ ↦ (n / Real.sqrt (2 * Real.pi * T)) * Real.exp (-(1 / (2 * T)) * (v - c) ^ 2) := by
    funext v; exact maxwellian1D_eq_shift_gaussian n c T v
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / (2 * T)) * x ^ 2)) c,
    integral_gaussian]
  have h2piT : 0 < 2 * Real.pi * T := by positivity
  have hsq : Real.sqrt (Real.pi / (1 / (2 * T))) = Real.sqrt (2 * Real.pi * T) := by
    congr 1; field_simp [hT.ne']
  rw [hsq, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2piT)]

private lemma integral_odd_sub_pow_mul_maxwellian1D (n c : ℝ) {T : ℝ} (m : ℕ) :
    (∫ v : ℝ, (v - c) ^ (2 * m + 1) * maxwellian1D n c T v) = 0 := by
  have heq : (fun v : ℝ ↦ (v - c) ^ (2 * m + 1) * maxwellian1D n c T v) =
      fun v : ℝ ↦ (n / Real.sqrt (2 * Real.pi * T)) *
        ((v - c) ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * (v - c) ^ 2)) := by
    funext v; rw [maxwellian1D_eq_shift_gaussian]; ring
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self
      (fun x : ℝ ↦ x ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * x ^ 2)) c]
  have hneg : (∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * x ^ 2)) =
      -(∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * x ^ 2)) := by
    calc
      (∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * x ^ 2))
          = ∫ x : ℝ, (-x) ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * (-x) ^ 2) :=
        (integral_neg_eq_self _ _).symm
      _ = ∫ x : ℝ, -(x ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * x ^ 2)) := by
        congr 1; funext x
        rw [Odd.neg_pow ⟨m, rfl⟩, neg_sq, neg_mul]
      _ = -(∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * x ^ 2)) := integral_neg _
  have hzero : (∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-(1 / (2 * T)) * x ^ 2)) = 0 := by
    linarith
  rw [hzero, mul_zero]

/-- Centered first velocity moment:
$$\int_{\mathbb{R}} (v - c)\,\mathcal{M}(n, c, T, v)\,\mathrm{d}v = 0.$$ -/
theorem integral_sub_mul_maxwellian1D (n c T : ℝ) :
    (∫ v : ℝ, (v - c) * maxwellian1D n c T v) = 0 := by
  simpa using integral_odd_sub_pow_mul_maxwellian1D n c (T := T) 0

/-- First velocity moment (momentum):
$$\int_{\mathbb{R}} v\,\mathcal{M}(n, c, T, v)\,\mathrm{d}v = n c$$ for $T > 0$. -/
theorem integral_mul_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ v : ℝ, v * maxwellian1D n c T v) = n * c := by
  have heq : (fun v : ℝ ↦ v * maxwellian1D n c T v) =
      fun v : ℝ ↦ (v - c) * maxwellian1D n c T v + c * maxwellian1D n c T v := by
    funext v; ring
  have h1 : Integrable (fun v : ℝ ↦ (v - c) * maxwellian1D n c T v) volume := by
    simpa using integrable_sub_pow_mul_maxwellian1D n c hT 1
  have h2 : Integrable (fun v : ℝ ↦ c * maxwellian1D n c T v) volume :=
    (integrable_maxwellian1D n c hT).const_mul c
  rw [heq, integral_add h1 h2, integral_sub_mul_maxwellian1D, integral_const_mul,
    integral_maxwellian1D n c hT]
  ring

/-- Centered third velocity moment:
$$\int_{\mathbb{R}} (v - c)^3\,\mathcal{M}(n, c, T, v)\,\mathrm{d}v = 0.$$ -/
theorem integral_sub_cube_mul_maxwellian1D (n c T : ℝ) :
    (∫ v : ℝ, (v - c) ^ 3 * maxwellian1D n c T v) = 0 := by
  simpa using integral_odd_sub_pow_mul_maxwellian1D n c (T := T) 1

/-- Integral of the velocity derivative of `maxwellian1D`:
$$\int_{\mathbb{R}} \partial_v \mathcal{M}(n, c, T, v)\,\mathrm{d}v = 0$$ for $T > 0$. -/
theorem integral_vel_deriv_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ v : ℝ, deriv (maxwellian1D n c T) v) = 0 := by
  have heq : (fun v : ℝ ↦ deriv (maxwellian1D n c T) v) =
      fun v : ℝ ↦ (-1 / T) * ((v - c) * maxwellian1D n c T v) := by
    funext v
    rw [deriv_maxwellian1D_vel n c hT.ne' v]
    ring
  rw [heq, integral_const_mul, integral_sub_mul_maxwellian1D, mul_zero]

/-- Integration-by-parts identity for `(v - c) * ∂_v M`:
$$\int_{\mathbb{R}} (v - c)\,\partial_v \mathcal{M}(n, c, T, v)\,\mathrm{d}v = -n$$
for $T > 0$. -/
theorem integral_sub_mul_vel_deriv_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ v : ℝ, (v - c) * deriv (maxwellian1D n c T) v) = -n := by
  have hderiv : ∀ v : ℝ, HasDerivAt (fun w : ℝ ↦ (w - c) * maxwellian1D n c T w)
      (maxwellian1D n c T v + (v - c) * deriv (maxwellian1D n c T) v) v := by
    intro v
    have h1 : HasDerivAt (fun w : ℝ ↦ w - c) 1 v := (hasDerivAt_id v).sub_const c
    have h2 : HasDerivAt (fun w : ℝ ↦ maxwellian1D n c T w)
        (deriv (maxwellian1D n c T) v) v := by
      rw [deriv_maxwellian1D_vel n c hT.ne' v]
      exact hasDerivAt_maxwellian1D_vel n c hT.ne' v
    simpa [one_mul] using h1.fun_mul h2
  have hf : Integrable (fun v : ℝ ↦ (v - c) * maxwellian1D n c T v) volume := by
    simpa using integrable_sub_pow_mul_maxwellian1D n c hT 1
  have hM : Integrable (fun v : ℝ ↦ maxwellian1D n c T v) volume :=
    integrable_maxwellian1D n c hT
  have hsub_dM : Integrable (fun v : ℝ ↦ (v - c) * deriv (maxwellian1D n c T) v) volume := by
    have h2 : Integrable (fun v : ℝ ↦ (-1 / T) * ((v - c) ^ 2 * maxwellian1D n c T v)) volume :=
      (integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul (-1 / T)
    refine h2.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [deriv_maxwellian1D_vel n c hT.ne' v]
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hM.add hsub_dM) hf
  rw [integral_add hM hsub_dM, integral_maxwellian1D n c hT] at hzero
  linarith

/-- Centered second velocity moment (variance / temperature moment):
$$\int_{\mathbb{R}} (v - c)^2\,\mathcal{M}(n, c, T, v)\,\mathrm{d}v = n T$$ for $T > 0$. -/
theorem integral_sub_sq_mul_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ v : ℝ, (v - c) ^ 2 * maxwellian1D n c T v) = n * T := by
  have heq : (fun v : ℝ ↦ (v - c) ^ 2 * maxwellian1D n c T v) =
      fun v : ℝ ↦ (-T) * ((v - c) * deriv (maxwellian1D n c T) v) := by
    funext v
    rw [deriv_maxwellian1D_vel n c hT.ne' v]
    field_simp [hT.ne']
  rw [heq, integral_const_mul, integral_sub_mul_vel_deriv_maxwellian1D n c hT]
  ring

/-- Raw second velocity moment (kinetic energy density):
$$\int_{\mathbb{R}} v^2\,\mathcal{M}(n, c, T, v)\,\mathrm{d}v = n (c^2 + T)$$ for $T > 0$. -/
theorem integral_sq_mul_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ v : ℝ, v ^ 2 * maxwellian1D n c T v) = n * (c ^ 2 + T) := by
  have heq : (fun v : ℝ ↦ v ^ 2 * maxwellian1D n c T v) =
      fun v : ℝ ↦ ((v - c) ^ 2 * maxwellian1D n c T v +
        (2 * c) * ((v - c) * maxwellian1D n c T v)) + c ^ 2 * maxwellian1D n c T v := by
    funext v; ring
  have h2 : Integrable (fun v : ℝ ↦ (v - c) ^ 2 * maxwellian1D n c T v) volume :=
    integrable_sub_pow_mul_maxwellian1D n c hT 2
  have h1 : Integrable (fun v : ℝ ↦ (2 * c) * ((v - c) * maxwellian1D n c T v)) volume := by
    simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul (2 * c)
  have h0 : Integrable (fun v : ℝ ↦ c ^ 2 * maxwellian1D n c T v) volume :=
    (integrable_maxwellian1D n c hT).const_mul (c ^ 2)
  have h21 : Integrable
      (fun v : ℝ ↦ (v - c) ^ 2 * maxwellian1D n c T v +
        (2 * c) * ((v - c) * maxwellian1D n c T v)) volume := h2.add h1
  rw [heq, integral_add h21 h0, integral_add h2 h1,
    integral_sub_sq_mul_maxwellian1D n c hT, integral_const_mul,
    integral_sub_mul_maxwellian1D, integral_const_mul, integral_maxwellian1D n c hT]
  ring

/-- Integral of `v * ∂_v M`:
$$\int_{\mathbb{R}} v\,\partial_v \mathcal{M}(n, c, T, v)\,\mathrm{d}v = -n$$ for $T > 0$. -/
theorem integral_mul_vel_deriv_maxwellian1D (n c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ v : ℝ, v * deriv (maxwellian1D n c T) v) = -n := by
  have heq : (fun v : ℝ ↦ v * deriv (maxwellian1D n c T) v) =
      fun v : ℝ ↦ (v - c) * deriv (maxwellian1D n c T) v + c * deriv (maxwellian1D n c T) v := by
    funext v; ring
  have h1 : Integrable (fun v : ℝ ↦ (v - c) * deriv (maxwellian1D n c T) v) volume := by
    have hbase := (integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul (-1 / T)
    refine hbase.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [deriv_maxwellian1D_vel n c hT.ne' v]
    ring
  have h2 : Integrable (fun v : ℝ ↦ c * deriv (maxwellian1D n c T) v) volume := by
    have hbase := (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul (-(c / T))
    refine hbase.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [deriv_maxwellian1D_vel n c hT.ne' v]
    ring
  rw [heq, integral_add h1 h2, integral_sub_mul_vel_deriv_maxwellian1D n c hT,
    integral_const_mul, integral_vel_deriv_maxwellian1D n c hT]
  ring

end Moments

/-! ### Hydrodynamic Micro–Macro Projection Operator -/

section Projection

/-- The hydrodynamic $L^2(\mathcal{M}^{-1}\,\mathrm{d}v)$-orthogonal projection onto the
mass-and-momentum collision-invariant subspace $\mathrm{span}\{\mathcal{M}, (v - c)\mathcal{M}\}$:
$$(\Pi_{\mathcal{M}} \varphi)(v) = \frac{1}{n} \left( \int_{\mathbb{R}} \varphi(w)\,\mathrm{d}w
  + \frac{v - c}{T} \int_{\mathbb{R}} (w - c)\varphi(w)\,\mathrm{d}w \right)
  \mathcal{M}(n, c, T, v).$$ -/
noncomputable def maxwellianProj1D (n c T : ℝ) (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / n) * ((∫ w : ℝ, φ w) + ((v - c) / T) * (∫ w : ℝ, (w - c) * φ w)) * maxwellian1D n c T v

/-- The microscopic complement projection
$\Pi_{\mathcal{M}}^{\perp} \varphi = (I - \Pi_{\mathcal{M}}) \varphi$. -/
noncomputable def maxwellianProjPerp1D (n c T : ℝ) (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  φ v - maxwellianProj1D n c T φ v

/-- Function-level unfolding of `maxwellianProj1D`. -/
theorem maxwellianProj1D_def (n c T : ℝ) (φ : ℝ → ℝ) :
    maxwellianProj1D n c T φ =
      fun v ↦ (1 / n) * ((∫ w : ℝ, φ w) + ((v - c) / T) * (∫ w : ℝ, (w - c) * φ w)) *
        maxwellian1D n c T v :=
  funext fun _ ↦ by rw [maxwellianProj1D]

@[simp, grind =]
theorem maxwellianProj1D_apply (n c T : ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProj1D n c T φ v =
      (1 / n) * ((∫ w : ℝ, φ w) + ((v - c) / T) * (∫ w : ℝ, (w - c) * φ w)) *
        maxwellian1D n c T v := by
  rw [maxwellianProj1D]

/-- Function-level unfolding of `maxwellianProjPerp1D`. -/
theorem maxwellianProjPerp1D_def (n c T : ℝ) (φ : ℝ → ℝ) :
    maxwellianProjPerp1D n c T φ = fun v ↦ φ v - maxwellianProj1D n c T φ v :=
  funext fun _ ↦ by rw [maxwellianProjPerp1D]

@[simp, grind =]
theorem maxwellianProjPerp1D_apply (n c T : ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProjPerp1D n c T φ v = φ v - maxwellianProj1D n c T φ v := by
  rw [maxwellianProjPerp1D]

/-- Vanishing of `maxwellianProj1D` on the zero function. -/
theorem maxwellianProj1D_zero (n c T v : ℝ) :
    maxwellianProj1D n c T (fun _ ↦ 0) v = 0 := by
  simp

/-- Vanishing of `maxwellianProjPerp1D` on the zero function. -/
theorem maxwellianProjPerp1D_zero (n c T v : ℝ) :
    maxwellianProjPerp1D n c T (fun _ ↦ 0) v = 0 := by
  simp

/-- Scalar homogeneity of `maxwellianProj1D`. -/
theorem maxwellianProj1D_smul (n c T a : ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProj1D n c T (fun w ↦ a * φ w) v = a * maxwellianProj1D n c T φ v := by
  rw [maxwellianProj1D_apply, maxwellianProj1D_apply, integral_const_mul]
  have hmul : (fun w : ℝ ↦ (w - c) * (a * φ w)) = fun w : ℝ ↦ a * ((w - c) * φ w) := by
    funext w; ring
  rw [hmul, integral_const_mul]
  ring

/-- Scalar homogeneity of `maxwellianProjPerp1D`. -/
theorem maxwellianProjPerp1D_smul (n c T a : ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProjPerp1D n c T (fun w ↦ a * φ w) v = a * maxwellianProjPerp1D n c T φ v := by
  rw [maxwellianProjPerp1D_apply, maxwellianProjPerp1D_apply, maxwellianProj1D_smul]
  ring

/-- Negation equivariance of `maxwellianProj1D`. -/
theorem maxwellianProj1D_neg (n c T : ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProj1D n c T (fun w ↦ -φ w) v = -maxwellianProj1D n c T φ v := by
  simpa using maxwellianProj1D_smul n c T (-1) φ v

/-- Negation equivariance of `maxwellianProjPerp1D`. -/
theorem maxwellianProjPerp1D_neg (n c T : ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProjPerp1D n c T (fun w ↦ -φ w) v = -maxwellianProjPerp1D n c T φ v := by
  simpa using maxwellianProjPerp1D_smul n c T (-1) φ v

/-- Additivity of `maxwellianProj1D` on functions with integrable zeroth and centered first
moments. -/
theorem maxwellianProj1D_add (n c T : ℝ) {φ ψ : ℝ → ℝ}
    (hφ0 : Integrable φ volume) (hψ0 : Integrable ψ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ (w - c) * φ w) volume)
    (hψ1 : Integrable (fun w : ℝ ↦ (w - c) * ψ w) volume) (v : ℝ) :
    maxwellianProj1D n c T (fun w ↦ φ w + ψ w) v =
      maxwellianProj1D n c T φ v + maxwellianProj1D n c T ψ v := by
  rw [maxwellianProj1D_apply, maxwellianProj1D_apply, maxwellianProj1D_apply, integral_add hφ0 hψ0]
  have h1 : (fun w : ℝ ↦ (w - c) * (φ w + ψ w)) =
      fun w : ℝ ↦ (w - c) * φ w + (w - c) * ψ w := by
    funext w; ring
  rw [h1, integral_add hφ1 hψ1]
  ring

/-- Additivity of `maxwellianProjPerp1D` on functions with integrable zeroth and centered first
moments. -/
theorem maxwellianProjPerp1D_add (n c T : ℝ) {φ ψ : ℝ → ℝ}
    (hφ0 : Integrable φ volume) (hψ0 : Integrable ψ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ (w - c) * φ w) volume)
    (hψ1 : Integrable (fun w : ℝ ↦ (w - c) * ψ w) volume) (v : ℝ) :
    maxwellianProjPerp1D n c T (fun w ↦ φ w + ψ w) v =
      maxwellianProjPerp1D n c T φ v + maxwellianProjPerp1D n c T ψ v := by
  rw [maxwellianProjPerp1D_apply, maxwellianProjPerp1D_apply, maxwellianProjPerp1D_apply,
    maxwellianProj1D_add n c T hφ0 hψ0 hφ1 hψ1]
  ring

/-- Subtractivity of `maxwellianProj1D` on functions with integrable zeroth and centered first
moments. -/
theorem maxwellianProj1D_sub (n c T : ℝ) {φ ψ : ℝ → ℝ}
    (hφ0 : Integrable φ volume) (hψ0 : Integrable ψ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ (w - c) * φ w) volume)
    (hψ1 : Integrable (fun w : ℝ ↦ (w - c) * ψ w) volume) (v : ℝ) :
    maxwellianProj1D n c T (fun w ↦ φ w - ψ w) v =
      maxwellianProj1D n c T φ v - maxwellianProj1D n c T ψ v := by
  have heq : (fun w : ℝ ↦ φ w - ψ w) = fun w : ℝ ↦ φ w + (fun u ↦ -ψ u) w := by
    funext w; ring
  have hψ0' : Integrable (fun u : ℝ ↦ -ψ u) volume := hψ0.neg
  have hψ1' : Integrable (fun w : ℝ ↦ (w - c) * (fun u ↦ -ψ u) w) volume := by
    simpa [mul_neg] using hψ1.neg
  rw [heq, maxwellianProj1D_add n c T hφ0 hψ0' hφ1 hψ1', maxwellianProj1D_neg]
  ring

/-- Subtractivity of `maxwellianProjPerp1D` on functions with integrable zeroth and centered first
moments. -/
theorem maxwellianProjPerp1D_sub (n c T : ℝ) {φ ψ : ℝ → ℝ}
    (hφ0 : Integrable φ volume) (hψ0 : Integrable ψ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ (w - c) * φ w) volume)
    (hψ1 : Integrable (fun w : ℝ ↦ (w - c) * ψ w) volume) (v : ℝ) :
    maxwellianProjPerp1D n c T (fun w ↦ φ w - ψ w) v =
      maxwellianProjPerp1D n c T φ v - maxwellianProjPerp1D n c T ψ v := by
  rw [maxwellianProjPerp1D_apply, maxwellianProjPerp1D_apply, maxwellianProjPerp1D_apply,
    maxwellianProj1D_sub n c T hφ0 hψ0 hφ1 hψ1]
  ring

/-- Micro–macro decomposition identity: `Π_M φ + Π_M^⊥ φ = φ`. -/
theorem maxwellianProj1D_add_perp (n c T : ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProj1D n c T φ v + maxwellianProjPerp1D n c T φ v = φ v := by
  rw [maxwellianProjPerp1D_apply]
  ring

/-- Expanded raw-moment formula for `maxwellianProjPerp1D` when `φ` and `w ↦ w * φ w` are
integrable:
$$(\Pi_{\mathcal{M}}^{\perp} \varphi)(v) = \varphi(v) - \frac{1}{n}
  \left(\left(1 - \frac{c(v - c)}{T}\right) \int_{\mathbb{R}} \varphi(w)\,\mathrm{d}w
  + \frac{v - c}{T} \int_{\mathbb{R}} w\,\varphi(w)\,\mathrm{d}w\right)
  \mathcal{M}(n, c, T, v).$$ -/
theorem maxwellianProjPerp1D_eq_expanded (n c T : ℝ) {φ : ℝ → ℝ}
    (hφ0 : Integrable φ volume) (hφ1 : Integrable (fun w : ℝ ↦ w * φ w) volume) (v : ℝ) :
    maxwellianProjPerp1D n c T φ v =
      φ v - (1 / n) *
        ((1 - c * (v - c) / T) * (∫ w : ℝ, φ w) +
          ((v - c) / T) * (∫ w : ℝ, w * φ w)) * maxwellian1D n c T v := by
  rw [maxwellianProjPerp1D_apply, maxwellianProj1D_apply]
  have hsub : (fun w : ℝ ↦ (w - c) * φ w) = fun w : ℝ ↦ w * φ w - c * φ w := by
    funext w; ring
  rw [hsub, integral_sub hφ1 (hφ0.const_mul c), integral_const_mul]
  ring

/-- The Maxwellian itself is fixed by `maxwellianProj1D` for `n ≠ 0` and `0 < T`. -/
theorem maxwellianProj1D_self {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    maxwellianProj1D n c T (maxwellian1D n c T) v = maxwellian1D n c T v := by
  rw [maxwellianProj1D_apply, integral_maxwellian1D n c hT, integral_sub_mul_maxwellian1D]
  field_simp [hn]
  ring

/-- The centered first velocity mode `(v - c) * maxwellian1D n c T v` is fixed by
`maxwellianProj1D` for `n ≠ 0` and `0 < T`. -/
theorem maxwellianProj1D_sub_mul_self {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    maxwellianProj1D n c T (fun w ↦ (w - c) * maxwellian1D n c T w) v =
      (v - c) * maxwellian1D n c T v := by
  rw [maxwellianProj1D_apply, integral_sub_mul_maxwellian1D]
  have hsq : (fun w : ℝ ↦ (w - c) * ((w - c) * maxwellian1D n c T w)) =
      fun w : ℝ ↦ (w - c) ^ 2 * maxwellian1D n c T w := by
    funext w; ring
  rw [hsq, integral_sub_sq_mul_maxwellian1D n c hT]
  field_simp [hn, hT.ne']
  ring

/-- The raw first velocity mode `v * maxwellian1D n c T v` is fixed by `maxwellianProj1D`
for `n ≠ 0` and `0 < T`. -/
theorem maxwellianProj1D_mul_self {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    maxwellianProj1D n c T (fun w ↦ w * maxwellian1D n c T w) v =
      v * maxwellian1D n c T v := by
  have heq : (fun w : ℝ ↦ w * maxwellian1D n c T w) =
      fun w : ℝ ↦ (w - c) * maxwellian1D n c T w + c * maxwellian1D n c T w := by
    funext w; ring
  have hφ0 : Integrable (fun w : ℝ ↦ (w - c) * maxwellian1D n c T w) volume := by
    simpa using integrable_sub_pow_mul_maxwellian1D n c hT 1
  have hψ0 : Integrable (fun w : ℝ ↦ c * maxwellian1D n c T w) volume :=
    (integrable_maxwellian1D n c hT).const_mul c
  have hφ1 : Integrable (fun w : ℝ ↦ (w - c) * ((w - c) * maxwellian1D n c T w)) volume := by
    refine (integrable_sub_pow_mul_maxwellian1D n c hT 2).congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only; ring
  have hψ1 : Integrable (fun w : ℝ ↦ (w - c) * (c * maxwellian1D n c T w)) volume := by
    refine ((integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul c).congr
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only; ring
  rw [heq, maxwellianProj1D_add n c T hφ0 hψ0 hφ1 hψ1, maxwellianProj1D_sub_mul_self hn c hT,
    maxwellianProj1D_smul, maxwellianProj1D_self hn c hT]
  ring

/-- The velocity derivative `∂_v M` lies in the hydrodynamic range of `maxwellianProj1D`
for `n ≠ 0` and `0 < T`. -/
theorem maxwellianProj1D_vel_deriv {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    maxwellianProj1D n c T (deriv (maxwellian1D n c T)) v = deriv (maxwellian1D n c T) v := by
  have heq : deriv (maxwellian1D n c T) =
      fun w : ℝ ↦ (-1 / T) * ((w - c) * maxwellian1D n c T w) := by
    funext w
    rw [deriv_maxwellian1D_vel n c hT.ne' w]
    ring
  rw [heq, maxwellianProj1D_smul, maxwellianProj1D_sub_mul_self hn c hT]

/-- Every affine-velocity multiple `(a + b * (v - c)) * M` is fixed by `maxwellianProj1D`
for `n ≠ 0` and `0 < T`. -/
theorem maxwellianProj1D_affine_mul_self {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (a b v : ℝ) :
    maxwellianProj1D n c T (fun w ↦ (a + b * (w - c)) * maxwellian1D n c T w) v =
      (a + b * (v - c)) * maxwellian1D n c T v := by
  have heq : (fun w : ℝ ↦ (a + b * (w - c)) * maxwellian1D n c T w) =
      fun w : ℝ ↦ a * maxwellian1D n c T w + b * ((w - c) * maxwellian1D n c T w) := by
    funext w; ring
  have hφ0 : Integrable (fun w : ℝ ↦ a * maxwellian1D n c T w) volume :=
    (integrable_maxwellian1D n c hT).const_mul a
  have hψ0 : Integrable (fun w : ℝ ↦ b * ((w - c) * maxwellian1D n c T w)) volume := by
    simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul b
  have hφ1 : Integrable (fun w : ℝ ↦ (w - c) * (a * maxwellian1D n c T w)) volume := by
    refine ((integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul a).congr
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only; ring
  have hψ1 : Integrable (fun w : ℝ ↦ (w - c) * (b * ((w - c) * maxwellian1D n c T w))) volume := by
    refine ((integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul b).congr
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only; ring
  rw [heq, maxwellianProj1D_add n c T hφ0 hψ0 hφ1 hψ1, maxwellianProj1D_smul,
    maxwellianProj1D_smul, maxwellianProj1D_self hn c hT,
    maxwellianProj1D_sub_mul_self hn c hT]
  ring

/-- If both the zeroth moment and the centered first moment of `φ` vanish, then
`maxwellianProj1D n c T φ v = 0`. -/
theorem maxwellianProj1D_eq_zero_of_moments_zero (n c T : ℝ) {φ : ℝ → ℝ}
    (h0 : (∫ w : ℝ, φ w) = 0) (h1 : (∫ w : ℝ, (w - c) * φ w) = 0) (v : ℝ) :
    maxwellianProj1D n c T φ v = 0 := by
  rw [maxwellianProj1D_apply, h0, h1]
  ring

/-- Idempotence of the hydrodynamic projection: `Π_M (Π_M φ) = Π_M φ` for `n ≠ 0` and `0 < T`. -/
theorem maxwellianProj1D_idem {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProj1D n c T (maxwellianProj1D n c T φ) v = maxwellianProj1D n c T φ v := by
  let a : ℝ := (1 / n) * (∫ w : ℝ, φ w)
  let b : ℝ := (1 / n) * ((1 / T) * (∫ w : ℝ, (w - c) * φ w))
  have heq : maxwellianProj1D n c T φ =
      fun w : ℝ ↦ (a + b * (w - c)) * maxwellian1D n c T w := by
    funext w
    rw [maxwellianProj1D_apply]
    dsimp only [a, b]
    ring
  rw [heq, maxwellianProj1D_affine_mul_self hn c hT a b v]

/-- Integrability of `v ↦ maxwellianProj1D n c T φ v` for `0 < T`. -/
theorem integrable_maxwellianProj1D (n c : ℝ) {T : ℝ} (hT : 0 < T) (φ : ℝ → ℝ) :
    Integrable (maxwellianProj1D n c T φ) volume := by
  let a : ℝ := (1 / n) * (∫ w : ℝ, φ w)
  let b : ℝ := (1 / n) * ((1 / T) * (∫ w : ℝ, (w - c) * φ w))
  have h1 : Integrable (fun w : ℝ ↦ a * maxwellian1D n c T w) volume :=
    (integrable_maxwellian1D n c hT).const_mul a
  have h2 : Integrable (fun w : ℝ ↦ b * ((w - c) * maxwellian1D n c T w)) volume := by
    simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul b
  refine (h1.add h2).congr (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [maxwellianProj1D_apply]
  dsimp only [a, b]
  ring

/-- Integrability of `v ↦ (v - c) * maxwellianProj1D n c T φ v` for `0 < T`. -/
theorem integrable_sub_mul_maxwellianProj1D (n c : ℝ) {T : ℝ} (hT : 0 < T) (φ : ℝ → ℝ) :
    Integrable (fun v : ℝ ↦ (v - c) * maxwellianProj1D n c T φ v) volume := by
  let a : ℝ := (1 / n) * (∫ w : ℝ, φ w)
  let b : ℝ := (1 / n) * ((1 / T) * (∫ w : ℝ, (w - c) * φ w))
  have h1 : Integrable (fun w : ℝ ↦ a * ((w - c) * maxwellian1D n c T w)) volume := by
    simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul a
  have h2 : Integrable (fun w : ℝ ↦ b * ((w - c) ^ 2 * maxwellian1D n c T w)) volume :=
    (integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul b
  refine (h1.add h2).congr (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [maxwellianProj1D_apply]
  dsimp only [a, b]
  ring

/-- Integrability of `v ↦ v * maxwellianProj1D n c T φ v` for `0 < T`. -/
theorem integrable_mul_maxwellianProj1D (n c : ℝ) {T : ℝ} (hT : 0 < T) (φ : ℝ → ℝ) :
    Integrable (fun v : ℝ ↦ v * maxwellianProj1D n c T φ v) volume := by
  have hsum : Integrable
      (fun v : ℝ ↦ (v - c) * maxwellianProj1D n c T φ v + c * maxwellianProj1D n c T φ v)
      volume :=
    (integrable_sub_mul_maxwellianProj1D n c hT φ).add
      ((integrable_maxwellianProj1D n c hT φ).const_mul c)
  refine hsum.congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  ring

/-- Mass preservation of `maxwellianProj1D`:
$$\int_{\mathbb{R}} (\Pi_{\mathcal{M}} \varphi)(v)\,\mathrm{d}v =
  \int_{\mathbb{R}} \varphi(v)\,\mathrm{d}v$$
for `n ≠ 0` and `0 < T`. -/
theorem integral_maxwellianProj1D {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (φ : ℝ → ℝ) :
    (∫ v : ℝ, maxwellianProj1D n c T φ v) = ∫ v : ℝ, φ v := by
  let a : ℝ := (1 / n) * (∫ w : ℝ, φ w)
  let b : ℝ := (1 / n) * ((1 / T) * (∫ w : ℝ, (w - c) * φ w))
  have heq : maxwellianProj1D n c T φ =
      fun v : ℝ ↦ a * maxwellian1D n c T v + b * ((v - c) * maxwellian1D n c T v) := by
    funext v
    rw [maxwellianProj1D_apply]
    dsimp only [a, b]
    ring
  have h1 : Integrable (fun v : ℝ ↦ a * maxwellian1D n c T v) volume :=
    (integrable_maxwellian1D n c hT).const_mul a
  have h2 : Integrable (fun v : ℝ ↦ b * ((v - c) * maxwellian1D n c T v)) volume := by
    simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul b
  rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_maxwellian1D n c hT, integral_sub_mul_maxwellian1D]
  dsimp only [a, b]
  field_simp [hn]
  ring

/-- Centered momentum preservation of `maxwellianProj1D`:
$$\int_{\mathbb{R}} (v - c)(\Pi_{\mathcal{M}} \varphi)(v)\,\mathrm{d}v =
  \int_{\mathbb{R}} (v - c)\varphi(v)\,\mathrm{d}v$$
for `n ≠ 0` and `0 < T`. -/
theorem integral_sub_mul_maxwellianProj1D {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (φ : ℝ → ℝ) :
    (∫ v : ℝ, (v - c) * maxwellianProj1D n c T φ v) = ∫ v : ℝ, (v - c) * φ v := by
  let a : ℝ := (1 / n) * (∫ w : ℝ, φ w)
  let b : ℝ := (1 / n) * ((1 / T) * (∫ w : ℝ, (w - c) * φ w))
  have heq : (fun v : ℝ ↦ (v - c) * maxwellianProj1D n c T φ v) =
      fun v : ℝ ↦ a * ((v - c) * maxwellian1D n c T v) +
        b * ((v - c) ^ 2 * maxwellian1D n c T v) := by
    funext v
    rw [maxwellianProj1D_apply]
    dsimp only [a, b]
    ring
  have h1 : Integrable (fun v : ℝ ↦ a * ((v - c) * maxwellian1D n c T v)) volume := by
    simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul a
  have h2 : Integrable (fun v : ℝ ↦ b * ((v - c) ^ 2 * maxwellian1D n c T v)) volume :=
    (integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul b
  rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_sub_mul_maxwellian1D, integral_sub_sq_mul_maxwellian1D n c hT]
  dsimp only [a, b]
  field_simp [hn, hT.ne']
  ring

/-- Momentum preservation of `maxwellianProj1D`:
$$\int_{\mathbb{R}} v\,(\Pi_{\mathcal{M}} \varphi)(v)\,\mathrm{d}v =
  \int_{\mathbb{R}} v\,\varphi(v)\,\mathrm{d}v$$
when `n ≠ 0`, `0 < T`, and `φ`, `w ↦ w * φ w` are integrable. -/
theorem integral_mul_maxwellianProj1D {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ0 : Integrable φ volume) (hφ1 : Integrable (fun w : ℝ ↦ w * φ w) volume) :
    (∫ v : ℝ, v * maxwellianProj1D n c T φ v) = ∫ v : ℝ, v * φ v := by
  have heqP : (fun v : ℝ ↦ v * maxwellianProj1D n c T φ v) =
      fun v : ℝ ↦ (v - c) * maxwellianProj1D n c T φ v + c * maxwellianProj1D n c T φ v := by
    funext v; ring
  have heqφ : (fun v : ℝ ↦ (v - c) * φ v) = fun v : ℝ ↦ v * φ v - c * φ v := by
    funext v; ring
  rw [heqP, integral_add (integrable_sub_mul_maxwellianProj1D n c hT φ)
      ((integrable_maxwellianProj1D n c hT φ).const_mul c),
    integral_sub_mul_maxwellianProj1D hn c hT φ, integral_const_mul,
    integral_maxwellianProj1D hn c hT φ, heqφ, integral_sub hφ1 (hφ0.const_mul c),
    integral_const_mul]
  ring

/-- Vanishing of the zeroth moment of `maxwellianProjPerp1D φ` for `n ≠ 0`, `0 < T`, and
integrable `φ`. -/
theorem integral_maxwellianProjPerp1D_eq_zero {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ0 : Integrable φ volume) :
    (∫ v : ℝ, maxwellianProjPerp1D n c T φ v) = 0 := by
  rw [maxwellianProjPerp1D_def, integral_sub hφ0 (integrable_maxwellianProj1D n c hT φ),
    integral_maxwellianProj1D hn c hT φ, sub_self]

/-- Vanishing of the first moment of `maxwellianProjPerp1D φ` for `n ≠ 0`, `0 < T`, and
integrable `φ`, `w ↦ w * φ w`. -/
theorem integral_mul_maxwellianProjPerp1D_eq_zero {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ}
    (hT : 0 < T) {φ : ℝ → ℝ} (hφ0 : Integrable φ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ w * φ w) volume) :
    (∫ v : ℝ, v * maxwellianProjPerp1D n c T φ v) = 0 := by
  have heq : (fun v : ℝ ↦ v * maxwellianProjPerp1D n c T φ v) =
      fun v : ℝ ↦ v * φ v - v * maxwellianProj1D n c T φ v := by
    funext v; rw [maxwellianProjPerp1D_apply]; ring
  rw [heq, integral_sub hφ1 (integrable_mul_maxwellianProj1D n c hT φ),
    integral_mul_maxwellianProj1D hn c hT hφ0 hφ1, sub_self]

/-- Orthogonality composition `Π_M (Π_M^⊥ φ) = 0` when `n ≠ 0`, `0 < T`, and `φ` has integrable
zeroth and centered first moments. -/
theorem maxwellianProj1D_perp_eq_zero {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ0 : Integrable φ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ (w - c) * φ w) volume) (v : ℝ) :
    maxwellianProj1D n c T (maxwellianProjPerp1D n c T φ) v = 0 := by
  rw [maxwellianProjPerp1D_def,
    maxwellianProj1D_sub n c T hφ0 (integrable_maxwellianProj1D n c hT φ)
      hφ1 (integrable_sub_mul_maxwellianProj1D n c hT φ),
    maxwellianProj1D_idem hn c hT φ v, sub_self]

/-- Orthogonality composition `Π_M^⊥ (Π_M φ) = 0` for `n ≠ 0` and `0 < T`. -/
theorem maxwellianProjPerp1D_proj_eq_zero {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (φ : ℝ → ℝ) (v : ℝ) :
    maxwellianProjPerp1D n c T (maxwellianProj1D n c T φ) v = 0 := by
  rw [maxwellianProjPerp1D_apply, maxwellianProj1D_idem hn c hT φ v, sub_self]

/-- Idempotence of the microscopic complement projection `Π_M^⊥ (Π_M^⊥ φ) = Π_M^⊥ φ`
when `n ≠ 0`, `0 < T`, and `φ` has integrable zeroth and centered first moments. -/
theorem maxwellianProjPerp1D_idem {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ0 : Integrable φ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ (w - c) * φ w) volume) (v : ℝ) :
    maxwellianProjPerp1D n c T (maxwellianProjPerp1D n c T φ) v =
      maxwellianProjPerp1D n c T φ v := by
  rw [maxwellianProjPerp1D_apply, maxwellianProj1D_perp_eq_zero hn c hT hφ0 hφ1 v, sub_zero]

/-- Microscopic projection of the centered quadratic mode `(v - c)^2 * M`:
$$\Pi_{\mathcal{M}}^{\perp}((v - c)^2 \mathcal{M}) = ((v - c)^2 - T)\,\mathcal{M}.$$ -/
theorem maxwellianProjPerp1D_sub_sq_mul_self {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (v : ℝ) :
    maxwellianProjPerp1D n c T (fun w ↦ (w - c) ^ 2 * maxwellian1D n c T w) v =
      ((v - c) ^ 2 - T) * maxwellian1D n c T v := by
  rw [maxwellianProjPerp1D_apply, maxwellianProj1D_apply, integral_sub_sq_mul_maxwellian1D n c hT]
  have hcube : (fun w : ℝ ↦ (w - c) * ((w - c) ^ 2 * maxwellian1D n c T w)) =
      fun w : ℝ ↦ (w - c) ^ 3 * maxwellian1D n c T w := by
    funext w; ring
  rw [hcube, integral_sub_cube_mul_maxwellian1D]
  field_simp [hn]
  ring

/-- Microscopic projection of the flux mode `v * (v - c) * M`:
$$\Pi_{\mathcal{M}}^{\perp}(v(v - c)\mathcal{M}) = ((v - c)^2 - T)\,\mathcal{M}.$$ -/
theorem maxwellianProjPerp1D_mul_sub_mul_self {n : ℝ} (hn : n ≠ 0) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (v : ℝ) :
    maxwellianProjPerp1D n c T (fun w ↦ w * (w - c) * maxwellian1D n c T w) v =
      ((v - c) ^ 2 - T) * maxwellian1D n c T v := by
  have heq : (fun w : ℝ ↦ w * (w - c) * maxwellian1D n c T w) =
      fun w : ℝ ↦ (w - c) ^ 2 * maxwellian1D n c T w + c * ((w - c) * maxwellian1D n c T w) := by
    funext w; ring
  have hφ0 : Integrable (fun w : ℝ ↦ (w - c) ^ 2 * maxwellian1D n c T w) volume :=
    integrable_sub_pow_mul_maxwellian1D n c hT 2
  have hψ0 : Integrable (fun w : ℝ ↦ c * ((w - c) * maxwellian1D n c T w)) volume := by
    simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul c
  have hφ1 : Integrable (fun w : ℝ ↦ (w - c) * ((w - c) ^ 2 * maxwellian1D n c T w)) volume := by
    refine (integrable_sub_pow_mul_maxwellian1D n c hT 3).congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only; ring
  have hψ1 : Integrable (fun w : ℝ ↦ (w - c) * (c * ((w - c) * maxwellian1D n c T w))) volume := by
    refine ((integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul c).congr
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only; ring
  rw [heq, maxwellianProjPerp1D_add n c T hφ0 hψ0 hφ1 hψ1,
    maxwellianProjPerp1D_sub_sq_mul_self hn c hT, maxwellianProjPerp1D_smul,
    maxwellianProjPerp1D_apply, maxwellianProj1D_sub_mul_self hn c hT, sub_self, mul_zero, add_zero]

/-- Kernel characterization of `maxwellianProj1D`: for `0 < n`, `0 < T`, and integrable
`φ`, `w ↦ w * φ w`, `Π_M φ = 0` everywhere iff both mass and momentum moments vanish. -/
theorem maxwellianProj1D_eq_zero_iff_moments {n T : ℝ} (hn : 0 < n) (hT : 0 < T) (c : ℝ)
    {φ : ℝ → ℝ} (hφ0 : Integrable φ volume)
    (hφ1 : Integrable (fun w : ℝ ↦ w * φ w) volume) :
    (∀ v : ℝ, maxwellianProj1D n c T φ v = 0) ↔
      (∫ w : ℝ, φ w) = 0 ∧ (∫ w : ℝ, w * φ w) = 0 := by
  constructor
  · intro hzero
    have hmass : (∫ w : ℝ, φ w) = 0 := by
      have hc := hzero c
      rw [maxwellianProj1D_apply, sub_self, zero_div, zero_mul, add_zero] at hc
      have hpos : 0 < maxwellian1D n c T c := maxwellian1D_pos hn hT c c
      have hleft : (1 / n) * (∫ w : ℝ, φ w) = 0 :=
        (mul_eq_zero.mp hc).resolve_right hpos.ne'
      exact (mul_eq_zero.mp hleft).resolve_left (by positivity)
    have hsub : (∫ w : ℝ, (w - c) * φ w) = 0 := by
      have hc1 := hzero (c + T)
      rw [maxwellianProj1D_apply, hmass, zero_add, add_sub_cancel_left, div_self hT.ne',
        one_mul] at hc1
      have hpos : 0 < maxwellian1D n c T (c + T) := maxwellian1D_pos hn hT c (c + T)
      have hleft : (1 / n) * (∫ w : ℝ, (w - c) * φ w) = 0 :=
        (mul_eq_zero.mp hc1).resolve_right hpos.ne'
      exact (mul_eq_zero.mp hleft).resolve_left (by positivity)
    have hmom : (∫ w : ℝ, w * φ w) = 0 := by
      have heq : (fun w : ℝ ↦ (w - c) * φ w) = fun w : ℝ ↦ w * φ w - c * φ w := by
        funext w; ring
      rw [heq, integral_sub hφ1 (hφ0.const_mul c), integral_const_mul, hmass, mul_zero,
        sub_zero] at hsub
      exact hsub
    exact ⟨hmass, hmom⟩
  · rintro ⟨hmass, hmom⟩ v
    have hsub : (∫ w : ℝ, (w - c) * φ w) = 0 := by
      have heq : (fun w : ℝ ↦ (w - c) * φ w) = fun w : ℝ ↦ w * φ w - c * φ w := by
        funext w; ring
      rw [heq, integral_sub hφ1 (hφ0.const_mul c), integral_const_mul, hmass, hmom]
      ring
    exact maxwellianProj1D_eq_zero_of_moments_zero n c T hmass hsub v

/-- Velocity derivative of `v ↦ maxwellianProj1D n c T φ v` for `T ≠ 0`:
$$\partial_v (\Pi_{\mathcal{M}} \varphi)(v) = \frac{1}{n T} \left(
  \int_{\mathbb{R}} (w - c)\varphi(w)\,\mathrm{d}w
  - (v - c) \int_{\mathbb{R}} \varphi(w)\,\mathrm{d}w
  - \frac{(v - c)^2}{T} \int_{\mathbb{R}} (w - c)\varphi(w)\,\mathrm{d}w
  \right) \mathcal{M}(n, c, T, v).$$ -/
theorem hasDerivAt_maxwellianProj1D_vel (n c : ℝ) {T : ℝ} (hT : T ≠ 0) (φ : ℝ → ℝ) (v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ maxwellianProj1D n c T φ w)
      ((1 / (n * T)) *
        ((∫ w : ℝ, (w - c) * φ w) - (v - c) * (∫ w : ℝ, φ w) -
          ((v - c) ^ 2 / T) * (∫ w : ℝ, (w - c) * φ w)) * maxwellian1D n c T v) v := by
  let I0 : ℝ := ∫ w : ℝ, φ w
  let I1 : ℝ := ∫ w : ℝ, (w - c) * φ w
  have hlin : HasDerivAt (fun w : ℝ ↦ (1 / n) * (I0 + ((w - c) / T) * I1))
      ((1 / n) * ((1 / T) * I1)) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ (w - c) / T) (1 / T) v :=
      ((hasDerivAt_id v).sub_const c).div_const T
    have h2 : HasDerivAt (fun w : ℝ ↦ I0 + ((w - c) / T) * I1) ((1 / T) * I1) v := by
      simpa using (h1.mul_const I1).const_add I0
    exact h2.const_mul (1 / n)
  have hM := hasDerivAt_maxwellian1D_vel n c hT v
  have hprod := hlin.fun_mul hM
  have hfun : (fun w : ℝ ↦ maxwellianProj1D n c T φ w) =
      fun w : ℝ ↦ ((1 / n) * (I0 + ((w - c) / T) * I1)) * maxwellian1D n c T w :=
    maxwellianProj1D_def n c T φ
  rw [hfun]
  convert hprod using 1
  dsimp only [I0, I1]
  by_cases hn : n = 0
  · subst hn; simp
  · field_simp [hn, hT]
    ring

/-- Parameter derivative of `r ↦ maxwellianProj1D (n r) (c r) T φ v` for a fixed integrand `φ`
with integrable zeroth and first moments, when `n` and `c` are differentiable at `s` with
`n s ≠ 0` and `T ≠ 0`:
$$\partial_s (\Pi_{\mathcal{M}(s)} \varphi)(v) = \frac{c'(s)}{n(s)\,T}
  \left(\frac{(v - c(s))^2}{T} - 1\right)
  \left(\int_{\mathbb{R}} (w - c(s))\varphi(w)\,\mathrm{d}w\right)
  \mathcal{M}(n(s), c(s), T, v).$$ -/
theorem hasDerivAt_maxwellianProj1D_param {n c : ℝ → ℝ} {n' c' s T : ℝ}
    (hn : HasDerivAt n n' s) (hc : HasDerivAt c c' s) (hns : n s ≠ 0) (hT : T ≠ 0)
    {φ : ℝ → ℝ} (hφ0 : Integrable φ volume) (hφ1 : Integrable (fun w : ℝ ↦ w * φ w) volume)
    (v : ℝ) :
    HasDerivAt (fun r : ℝ ↦ maxwellianProj1D (n r) (c r) T φ v)
      ((c' / (n s * T)) * (((v - c s) ^ 2 / T - 1) * (∫ w : ℝ, (w - c s) * φ w)) *
        maxwellian1D (n s) (c s) T v) s := by
  let I0 : ℝ := ∫ w : ℝ, φ w
  let J1 : ℝ := ∫ w : ℝ, w * φ w
  have hI1 : ∀ r : ℝ, (∫ w : ℝ, (w - c r) * φ w) = J1 - c r * I0 := by
    intro r
    have heq : (fun w : ℝ ↦ (w - c r) * φ w) = fun w : ℝ ↦ w * φ w - c r * φ w := by
      funext w; ring
    rw [heq, integral_sub hφ1 (hφ0.const_mul (c r)), integral_const_mul]
  have hcoef : HasDerivAt
      (fun r : ℝ ↦ I0 + ((v - c r) / T) * (J1 - c r * I0))
      ((-c' / T) * (J1 - c s * I0) + ((v - c s) / T) * (-(c' * I0))) s := by
    have hvc : HasDerivAt (fun r : ℝ ↦ (v - c r) / T) (-c' / T) s := by
      simpa using (hc.const_sub v).div_const T
    have hj : HasDerivAt (fun r : ℝ ↦ J1 - c r * I0) (-(c' * I0)) s := by
      simpa using (hc.mul_const I0).const_sub J1
    simpa using (hvc.fun_mul hj).const_add I0
  have hinv : HasDerivAt (fun r : ℝ ↦ 1 / n r) (-n' / (n s) ^ 2) s := by
    have h := hn.fun_inv hns
    simpa [one_div] using h
  have hA := hinv.fun_mul hcoef
  have hM := hasDerivAt_maxwellian1D_param_mul hn hc hns hT v
  have hprod := hA.fun_mul hM
  have hfun : (fun r : ℝ ↦ maxwellianProj1D (n r) (c r) T φ v) =
      fun r : ℝ ↦ ((1 / n r) * (I0 + ((v - c r) / T) * (J1 - c r * I0))) *
        maxwellian1D (n r) (c r) T v := by
    funext r
    rw [maxwellianProj1D_apply, hI1 r]
  rw [hfun]
  convert hprod using 1
  rw [hI1 s]
  dsimp only [I0, J1]
  field_simp [hns, hT]
  ring

end Projection

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Unit Maxwellian witness at `(n, c, T) = (1, 0, 1)`: strictly positive everywhere with
unit mass, zero mean velocity, and unit variance. -/
theorem maxwellian1D_unit_witness :
    (∀ v : ℝ, 0 < maxwellian1D 1 0 1 v) ∧
      (∫ v : ℝ, maxwellian1D 1 0 1 v) = 1 ∧
      (∫ v : ℝ, v * maxwellian1D 1 0 1 v) = 0 ∧
      (∫ v : ℝ, v ^ 2 * maxwellian1D 1 0 1 v) = 1 := by
  refine ⟨fun v ↦ maxwellian1D_pos zero_lt_one zero_lt_one 0 v,
    integral_maxwellian1D 1 0 zero_lt_one, ?_, ?_⟩
  · rw [integral_mul_maxwellian1D 1 0 zero_lt_one]; ring
  · rw [integral_sq_mul_maxwellian1D 1 0 zero_lt_one]; ring

/-- Non-degenerate shifted Maxwellian witness at `(n, c, T) = (2, 3, 1/2)`:
total mass `2`, momentum `6`, and kinetic energy moment `19`. -/
theorem maxwellian1D_shifted_witness :
    (∀ v : ℝ, 0 < maxwellian1D 2 3 (1 / 2) v) ∧
      (∫ v : ℝ, maxwellian1D 2 3 (1 / 2) v) = 2 ∧
      (∫ v : ℝ, v * maxwellian1D 2 3 (1 / 2) v) = 6 ∧
      (∫ v : ℝ, v ^ 2 * maxwellian1D 2 3 (1 / 2) v) = 19 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hT : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨fun v ↦ maxwellian1D_pos h2 hT 3 v,
    integral_maxwellian1D 2 3 hT, ?_, ?_⟩
  · rw [integral_mul_maxwellian1D 2 3 hT]; norm_num
  · rw [integral_sq_mul_maxwellian1D 2 3 hT]; norm_num

/-- Sharpness witness for the microscopic kernel of `maxwellianProj1D`:
for `0 < n` and `0 < T`, the centered second-Hermite profile
`g(v) = ((v - c)^2 - T) * maxwellian1D n c T v` satisfies `Π_M g = 0` everywhere, is nonzero
at `v = c`, and carries nonzero second velocity moment `2 * n * T ^ 2`. -/
theorem maxwellianProj1D_microProfile_witness {n T : ℝ} (hn : 0 < n) (hT : 0 < T) (c : ℝ) :
    let g : ℝ → ℝ := fun v ↦ ((v - c) ^ 2 - T) * maxwellian1D n c T v
    (∀ v : ℝ, maxwellianProj1D n c T g v = 0) ∧
      g c ≠ 0 ∧
      (∫ v : ℝ, v ^ 2 * g v) = 2 * n * T ^ 2 ∧
      (∫ v : ℝ, v ^ 2 * g v) ≠ 0 := by
  intro g
  have hproj : ∀ v : ℝ, maxwellianProj1D n c T g v = 0 := by
    intro v
    have hg : g = maxwellianProjPerp1D n c T (fun w ↦ (w - c) ^ 2 * maxwellian1D n c T w) := by
      funext w
      exact (maxwellianProjPerp1D_sub_sq_mul_self hn.ne' c hT w).symm
    have h0 : Integrable (fun w : ℝ ↦ (w - c) ^ 2 * maxwellian1D n c T w) volume :=
      integrable_sub_pow_mul_maxwellian1D n c hT 2
    have h1 : Integrable (fun w : ℝ ↦ (w - c) * ((w - c) ^ 2 * maxwellian1D n c T w)) volume := by
      refine (integrable_sub_pow_mul_maxwellian1D n c hT 3).congr (Eventually.of_forall fun w ↦ ?_)
      dsimp only; ring
    rw [hg]
    exact maxwellianProj1D_perp_eq_zero hn.ne' c hT h0 h1 v
  have hgc : g c ≠ 0 := by
    dsimp only [g]
    rw [sub_self, zero_pow two_ne_zero, zero_sub, neg_mul]
    exact neg_ne_zero.mpr (mul_pos hT (maxwellian1D_pos hn hT c c)).ne'
  have hint4 : (∫ v : ℝ, (v - c) ^ 4 * maxwellian1D n c T v) = 3 * n * T ^ 2 := by
    have hderiv : ∀ v : ℝ, HasDerivAt (fun w : ℝ ↦ (w - c) ^ 3 * maxwellian1D n c T w)
        (3 * (v - c) ^ 2 * maxwellian1D n c T v +
          (v - c) ^ 3 * deriv (maxwellian1D n c T) v) v := by
      intro v
      have h1 : HasDerivAt (fun w : ℝ ↦ (w - c) ^ 3) (3 * (v - c) ^ 2 * 1) v := by
        simpa using ((hasDerivAt_id v).sub_const c).fun_pow 3
      have h2 : HasDerivAt (fun w : ℝ ↦ maxwellian1D n c T w)
          (deriv (maxwellian1D n c T) v) v := by
        rw [deriv_maxwellian1D_vel n c hT.ne' v]
        exact hasDerivAt_maxwellian1D_vel n c hT.ne' v
      simpa [mul_one] using h1.fun_mul h2
    have hf : Integrable (fun v : ℝ ↦ (v - c) ^ 3 * maxwellian1D n c T v) volume :=
      integrable_sub_pow_mul_maxwellian1D n c hT 3
    have hA : Integrable (fun v : ℝ ↦ 3 * (v - c) ^ 2 * maxwellian1D n c T v) volume := by
      refine ((integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul 3).congr
        (Eventually.of_forall fun v ↦ ?_)
      dsimp only; ring
    have hB : Integrable (fun v : ℝ ↦ (v - c) ^ 3 * deriv (maxwellian1D n c T) v) volume := by
      refine ((integrable_sub_pow_mul_maxwellian1D n c hT 4).const_mul (-1 / T)).congr
        (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [deriv_maxwellian1D_vel n c hT.ne' v]
      ring
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hA.add hB) hf
    rw [integral_add hA hB] at hzero
    have hAeq : (∫ v : ℝ, 3 * (v - c) ^ 2 * maxwellian1D n c T v) = 3 * (n * T) := by
      have : (fun v : ℝ ↦ 3 * (v - c) ^ 2 * maxwellian1D n c T v) =
          fun v : ℝ ↦ 3 * ((v - c) ^ 2 * maxwellian1D n c T v) := by
        funext v; ring
      rw [this, integral_const_mul, integral_sub_sq_mul_maxwellian1D n c hT]
    have hBeq : (∫ v : ℝ, (v - c) ^ 3 * deriv (maxwellian1D n c T) v) =
        (-1 / T) * (∫ v : ℝ, (v - c) ^ 4 * maxwellian1D n c T v) := by
      have : (fun v : ℝ ↦ (v - c) ^ 3 * deriv (maxwellian1D n c T) v) =
          fun v : ℝ ↦ (-1 / T) * ((v - c) ^ 4 * maxwellian1D n c T v) := by
        funext v
        rw [deriv_maxwellian1D_vel n c hT.ne' v]
        ring
      rw [this, integral_const_mul]
    rw [hAeq, hBeq] at hzero
    have hmul : (∫ v : ℝ, (v - c) ^ 4 * maxwellian1D n c T v) / T = 3 * n * T := by
      linarith [show (-1 / T) * (∫ v : ℝ, (v - c) ^ 4 * maxwellian1D n c T v) =
        -((∫ v : ℝ, (v - c) ^ 4 * maxwellian1D n c T v) / T) by ring]
    calc
      (∫ v : ℝ, (v - c) ^ 4 * maxwellian1D n c T v)
          = ((∫ v : ℝ, (v - c) ^ 4 * maxwellian1D n c T v) / T) * T :=
        (div_mul_cancel₀ _ hT.ne').symm
      _ = 3 * n * T * T := by rw [hmul]
      _ = 3 * n * T ^ 2 := by ring
  have hmom2 : (∫ v : ℝ, v ^ 2 * g v) = 2 * n * T ^ 2 := by
    have heq : (fun v : ℝ ↦ v ^ 2 * g v) =
        fun v : ℝ ↦ (((v - c) ^ 4 * maxwellian1D n c T v +
          (2 * c) * ((v - c) ^ 3 * maxwellian1D n c T v)) +
          ((c ^ 2 - T) * ((v - c) ^ 2 * maxwellian1D n c T v) +
            (-2 * c * T) * ((v - c) * maxwellian1D n c T v))) +
          (-(c ^ 2 * T)) * maxwellian1D n c T v := by
      funext v
      dsimp only [g]
      ring
    have i4 : Integrable (fun v : ℝ ↦ (v - c) ^ 4 * maxwellian1D n c T v) volume :=
      integrable_sub_pow_mul_maxwellian1D n c hT 4
    have i3 : Integrable (fun v : ℝ ↦ (2 * c) * ((v - c) ^ 3 * maxwellian1D n c T v)) volume :=
      (integrable_sub_pow_mul_maxwellian1D n c hT 3).const_mul (2 * c)
    have i2 : Integrable
        (fun v : ℝ ↦ (c ^ 2 - T) * ((v - c) ^ 2 * maxwellian1D n c T v)) volume :=
      (integrable_sub_pow_mul_maxwellian1D n c hT 2).const_mul (c ^ 2 - T)
    have i1 : Integrable (fun v : ℝ ↦ (-2 * c * T) * ((v - c) * maxwellian1D n c T v)) volume := by
      simpa using (integrable_sub_pow_mul_maxwellian1D n c hT 1).const_mul (-2 * c * T)
    have i0 : Integrable (fun v : ℝ ↦ (-(c ^ 2 * T)) * maxwellian1D n c T v) volume :=
      (integrable_maxwellian1D n c hT).const_mul (-(c ^ 2 * T))
    have i43 : Integrable (fun v : ℝ ↦ (v - c) ^ 4 * maxwellian1D n c T v +
        (2 * c) * ((v - c) ^ 3 * maxwellian1D n c T v)) volume := i4.add i3
    have i21 : Integrable (fun v : ℝ ↦ (c ^ 2 - T) * ((v - c) ^ 2 * maxwellian1D n c T v) +
        (-2 * c * T) * ((v - c) * maxwellian1D n c T v)) volume := i2.add i1
    have i4321 : Integrable (fun v : ℝ ↦ ((v - c) ^ 4 * maxwellian1D n c T v +
        (2 * c) * ((v - c) ^ 3 * maxwellian1D n c T v)) +
        ((c ^ 2 - T) * ((v - c) ^ 2 * maxwellian1D n c T v) +
          (-2 * c * T) * ((v - c) * maxwellian1D n c T v))) volume := i43.add i21
    rw [heq, integral_add i4321 i0, integral_add i43 i21, integral_add i4 i3, integral_add i2 i1,
      hint4, integral_const_mul, integral_sub_cube_mul_maxwellian1D,
      integral_const_mul, integral_sub_sq_mul_maxwellian1D n c hT,
      integral_const_mul, integral_sub_mul_maxwellian1D,
      integral_const_mul, integral_maxwellian1D n c hT]
    ring
  refine ⟨hproj, hgc, hmom2, ?_⟩
  rw [hmom2]
  positivity

end Witnesses

end KineticTransport
