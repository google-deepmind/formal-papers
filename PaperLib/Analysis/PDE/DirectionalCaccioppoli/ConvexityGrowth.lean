module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Strict Convexity, Hessian Decay Bounds, and Spherical-Mean Growth

Reusable convexity, gradient-monotonicity, polynomial Hessian decay, and spherical-mean growth
estimates on `EuclideanSpace ℝ (Fin n)` for `C²` Lagrangians `f` with positive-(semi)definite
Hessian.

## Main declarations

* `DirectionalCaccioppoli.strictConvexOn_of_hessian_pos`,
  `DirectionalCaccioppoli.lt_add_fderiv_of_hessian_pos`,
  `DirectionalCaccioppoli.inner_gradient_sub_pos_of_hessian_pos`: strict convexity, strict
  supporting hyperplane inequality, and strict gradient monotonicity from positive-definite Hessian.
* `DirectionalCaccioppoli.norm_gradient_sub_le_of_hessian_le_pow`,
  `DirectionalCaccioppoli.inner_gradient_sub_ge_of_hessian_ge_pow`: gradient and Lagrangian growth
  bounds under polynomial Hessian decay `D²f(p)(ξ, ξ) ≤ Λ₀ (1 + ‖p‖²)^{-γ} ‖ξ‖²` (`γ > 1/2`) and
  lower ellipticity bounds `l₀ (1 + ‖p‖²)^{-β} ‖ξ‖² ≤ D²f(p)(ξ, ξ)`.
* `DirectionalCaccioppoli.abs_le_of_hessian_le_inv`,
  `DirectionalCaccioppoli.abs_le_log_of_hessian_pos_of_le_log_div`: linear and log-linear radial
  growth bounds on `EuclideanSpace ℝ (Fin m)` (`m ≠ 1`) via two-dimensional spherical-mean angular
  integration by parts.

## References

* Michael Bildhauer, Martin Fuchs, *Variants of Bernstein's theorem for variational integrals
  with linear and nearly linear growth*, arXiv:2402.11225 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Pointwise RealInnerProductSpace Topology

namespace DirectionalCaccioppoli

open TauCeti

section ConvexityAndHessianDecay

variable {n : ℕ}

private theorem hasDerivAt_comp_line {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (p v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (p + s • v)) (fderiv ℝ g (p + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  exact (hg.differentiable two_ne_zero (p + t • v)).hasFDerivAt.comp_hasDerivAt t hline

private theorem hasDerivAt_fderiv_comp_line {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (p v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (p + s • v) v)
      (fderiv ℝ (fderiv ℝ g) (p + t • v) v v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hfd : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (p + s • v))
      (fderiv ℝ (fderiv ℝ g) (p + t • v) v) t :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      (p + t • v)).hasFDerivAt.comp_hasDerivAt t hline
  simpa using hfd.clm_apply (hasDerivAt_const t v)

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` is `C²` and `D²f(p)(q, q) > 0` for all `p` and `q ≠ 0`,
then `f` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_of_hessian_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : ∀ p q : EuclideanSpace ℝ (Fin n), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q) :
    StrictConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := q - p
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ p + t • v
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add p
  have hγ_deriv2 : ∀ t : ℝ, iteratedDeriv 2 γ t = 0 := fun t ↦ by
    have hd : deriv γ = fun _ : ℝ ↦ v := funext fun s ↦ (hγ_deriv s).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const]
  have hg_sc : StrictConvexOn ℝ Set.univ (f ∘ γ) := by
    refine strictConvexOn_of_deriv2_pos' convex_univ
      (hf.continuous.comp hγ_cd.continuous).continuousOn fun t _ ↦ ?_
    have h2 : deriv (deriv (f ∘ γ)) t = iteratedDeriv 2 (f ∘ γ) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    change 0 < deriv (deriv (f ∘ γ)) t
    rw [h2, iteratedDeriv_two_comp hf.contDiffAt hγ_cd.contDiffAt, (hγ_deriv t).deriv, hγ_deriv2 t,
      map_zero, add_zero]
    exact hpos (γ t) v (sub_ne_zero.mpr hpq.symm)
  have hcomb : a • p + b • q = γ b := by
    have ha1 : a = 1 - b := by linarith
    rw [ha1]; simp only [γ, v]; module
  have h01 := hg_sc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  simpa [hcomb, γ, v] using h01

/-- Strict supporting hyperplane inequality for a `C²` function with positive-definite Hessian:
for `p ≠ q`, `f p + fderiv ℝ f p (q - p) < f q`. -/
theorem lt_add_fderiv_of_hessian_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : ∀ p q : EuclideanSpace ℝ (Fin n), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    f p + fderiv ℝ f p (q - p) < f q := by
  have hsc := strictConvexOn_of_hessian_pos hf hpos
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm_lt : f m < (1 / 2 : ℝ) * f p + (1 / 2 : ℝ) * f q :=
    hsc.2 (Set.mem_univ p) (Set.mem_univ q) hpq (by norm_num) (by norm_num) (by norm_num)
  have hpm : p ≠ m := fun h ↦ hpq (by
    ext i; have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith)
  have hline : HasDerivAt (fun t : ℝ ↦ f (p + t • (m - p))) (fderiv ℝ f p (m - p)) 0 := by
    simpa using hasDerivAt_comp_line hf p (m - p) 0
  have hsec : ∀ t : ℝ, 0 < t → t < 1 →
      t⁻¹ * (f (p + t • (m - p)) - f p) < f m - f p := fun t ht0 ht1 ↦ by
    have hpt : p + t • (m - p) = (1 - t) • p + t • m := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have ht_lt : f (p + t • (m - p)) < (1 - t) • f p + t • f m :=
      hpt ▸ hsc.2 (Set.mem_univ p) (Set.mem_univ m) hpm (by linarith) ht0 (by linarith)
    have hsub : f (p + t • (m - p)) - f p < t * (f m - f p) := by
      simp only [smul_eq_mul] at ht_lt; linarith
    rw [inv_mul_lt_iff₀ ht0]; exact hsub
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (p + t • (m - p)) - f p))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f p (m - p))) := by
    simpa [slope_def_field] using hline.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have hle : fderiv ℝ f p (m - p) ≤ f m - f p := by
    refine le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    exact (hsec t ht.1 ht.2).le
  have hmp : m - p = (1 / 2 : ℝ) • (q - p) := by
    ext i; simp only [m, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hmp, map_smul, smul_eq_mul] at hle
  linarith

/-- Strict monotonicity of `∇ f` for a `C²` function with positive-definite Hessian:
for `p ≠ q`, `0 < ⟪∇ f q - ∇ f p, q - p⟫_ℝ`. -/
theorem inner_gradient_sub_pos_of_hessian_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : ∀ p q : EuclideanSpace ℝ (Fin n), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    0 < ⟪∇ f q - ∇ f p, q - p⟫_ℝ := by
  have h1 := lt_add_fderiv_of_hessian_pos hf hpos hpq
  have h2 := lt_add_fderiv_of_hessian_pos hf hpos hpq.symm
  have hfd1 : fderiv ℝ f p (q - p) = ⟪∇ f p, q - p⟫_ℝ :=
    (inner_gradient_left (f := f) (x := p) (y := q - p)).symm
  have hfd2 : fderiv ℝ f q (p - q) = -⟪∇ f q, q - p⟫_ℝ := by
    rw [← inner_gradient_left, show p - q = -(q - p) from (neg_sub q p).symm, inner_neg_right]
  rw [inner_sub_left]; linarith

private theorem opNorm_bilinear_le_of_quadratic_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ ξ, |B ξ ξ| ≤ M * ‖ξ‖ ^ 2) :
    ‖B‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound B hM fun v ↦
    ContinuousLinearMap.opNorm_le_bound (B v) (mul_nonneg hM (norm_nonneg v)) fun w ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  by_cases hw : w = 0
  · subst hw; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u₁ : E := (‖v‖)⁻¹ • v
  let u₂ : E := (‖w‖)⁻¹ • w
  have hu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_smul, hv_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by simp [u₂, norm_smul, hw_pos.ne']
  have hpol : B u₁ u₂ = (1 / 4 : ℝ) * (B (u₁ + u₂) (u₁ + u₂) - B (u₁ - u₂) (u₁ - u₂)) := by
    have h1 : B (u₁ + u₂) (u₁ + u₂) = B u₁ u₁ + 2 * B u₁ u₂ + B u₂ u₂ := by
      simp only [map_add, add_apply, hsymm u₂ u₁]; ring
    have h2 : B (u₁ - u₂) (u₁ - u₂) = B u₁ u₁ - 2 * B u₁ u₂ + B u₂ u₂ := by
      simp only [map_sub, sub_apply, hsymm u₂ u₁]; ring
    linarith
  have habs_u : |B u₁ u₂| ≤ M := by
    rw [hpol, abs_mul, abs_of_pos (by norm_num)]
    have htri := (abs_sub (B (u₁ + u₂) (u₁ + u₂)) (B (u₁ - u₂) (u₁ - u₂))).trans
      (add_le_add (hquad (u₁ + u₂)) (hquad (u₁ - u₂)))
    have hpar : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 = 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) :=
      parallelogram_law_with_norm ℝ u₁ u₂
    rw [hu₁, hu₂] at hpar
    have h4 : |B (u₁ + u₂) (u₁ + u₂) - B (u₁ - u₂) (u₁ - u₂)| ≤ 4 * M := by
      calc |B (u₁ + u₂) (u₁ + u₂) - B (u₁ - u₂) (u₁ - u₂)|
          ≤ M * ‖u₁ + u₂‖ ^ 2 + M * ‖u₁ - u₂‖ ^ 2 := htri
        _ = M * (‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by ring
        _ = M * (2 * (1 ^ 2 + 1 ^ 2)) := by rw [hpar]
        _ = 4 * M := by ring
    linarith
  have hscale : B v w = (‖v‖ * ‖w‖) * B u₁ u₂ := by
    simp only [u₁, u₂, map_smul, smul_apply, smul_eq_mul]
    field_simp
  rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w))]
  calc (‖v‖ * ‖w‖) * |B u₁ u₂| ≤ (‖v‖ * ‖w‖) * M :=
        mul_le_mul_of_nonneg_left habs_u (mul_nonneg (norm_nonneg v) (norm_nonneg w))
    _ = M * ‖v‖ * ‖w‖ := by ring

private theorem integral_one_add_sq_rpow_le {γ : ℝ} (hγ : 1 / 2 < γ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, (1 + s ^ 2) ^ (-γ)) ≤ (2 * γ) / (2 * γ - 1) := by
  have h2γ_pos : 0 < 2 * γ - 1 := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hint_fn : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun s : ℝ ↦ (1 + s ^ 2) ^ (-γ)) volume a b := fun a b _ ↦
    (Continuous.rpow_const (by fun_prop) fun s ↦ Or.inl (by positivity)).intervalIntegrable a b
  by_cases hr1 : r ≤ 1
  · have hle1 : ∀ s : ℝ, (1 + s ^ 2) ^ (-γ) ≤ 1 := fun s ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg s]) (by linarith)
    have h1 := intervalIntegral.integral_mono_on hr (hint_fn 0 r hr)
      intervalIntegrable_const fun s _ ↦ hle1 s
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
    have hge1 : 1 ≤ (2 * γ) / (2 * γ - 1) := by rw [one_le_div h2γ_pos]; linarith
    exact h1.trans (hr1.trans hge1)
  · push Not at hr1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 1 zero_le_one)
      (hint_fn 1 r hr1.le)]
    have hpart1 : (∫ s in (0 : ℝ)..1, (1 + s ^ 2) ^ (-γ)) ≤ 1 := by
      have h1 := intervalIntegral.integral_mono_on zero_le_one (hint_fn 0 1 zero_le_one)
        intervalIntegrable_const fun s _ ↦
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg s]) (by linarith)
      simpa using h1
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-2 * γ)) volume 1 r := by
      refine ContinuousOn.intervalIntegrable_of_Icc hr1.le ?_
      exact ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.1])
    have hpart2 : (∫ s in (1 : ℝ)..r, (1 + s ^ 2) ^ (-γ)) ≤ 1 / (2 * γ - 1) := by
      have hmono : (∫ s in (1 : ℝ)..r, (1 + s ^ 2) ^ (-γ)) ≤
          ∫ s in (1 : ℝ)..r, s ^ (-2 * γ) := by
        refine intervalIntegral.integral_mono_on hr1.le (hint_fn 1 r hr1.le) hpow_int fun s hs ↦ ?_
        have hs1 : 1 ≤ s := hs.1
        have hsq : s ^ 2 ≤ 1 + s ^ 2 := by linarith
        have hle_rpow : (1 + s ^ 2) ^ (-γ) ≤ (s ^ 2) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
        have hsq_eq : (s ^ 2) ^ (-γ) = s ^ (-2 * γ) := by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat]; ring_nf
        exact hsq_eq ▸ hle_rpow
      have hftc : (∫ s in (1 : ℝ)..r, s ^ (-2 * γ)) =
          (r ^ (-2 * γ + 1) - (1 : ℝ) ^ (-2 * γ + 1)) / (-2 * γ + 1) :=
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [Set.uIcc_of_le hr1.le] at h0; linarith [h0.1]⟩)
      have hr_pow_nonneg : 0 ≤ r ^ (-(2 * γ - 1)) := Real.rpow_nonneg (by linarith) _
      have hbound : (r ^ (-2 * γ + 1) - (1 : ℝ) ^ (-2 * γ + 1)) / (-2 * γ + 1) ≤
          1 / (2 * γ - 1) := by
        rw [Real.one_rpow, show -2 * γ + 1 = -(2 * γ - 1) by ring]
        have hdiv : (r ^ (-(2 * γ - 1)) - 1) / -(2 * γ - 1) =
            1 / (2 * γ - 1) - r ^ (-(2 * γ - 1)) / (2 * γ - 1) := by
          field_simp; ring
        rw [hdiv]
        linarith [div_nonneg hr_pow_nonneg h2γ_pos.le]
      exact hmono.trans (hftc ▸ hbound)
    have hsum_eq : (1 : ℝ) + 1 / (2 * γ - 1) = (2 * γ) / (2 * γ - 1) := by
      field_simp; ring
    linarith

private theorem norm_gradient_sub_zero_le_of_hessian_le_pow
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {Λ₀ γ : ℝ} (hΛ₀ : 0 < Λ₀) (hγ : 1 / 2 < γ)
    (hop : ∀ q : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ Λ₀ * (1 + ‖q‖ ^ 2) ^ (-γ))
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f z - ∇ f 0‖ ≤ (2 * γ * Λ₀) / (2 * γ - 1) := by
  have h2γ_pos : 0 < 2 * γ - 1 := by linarith
  by_cases hz0 : z = 0
  · subst hz0; simp only [sub_self, norm_zero]; positivity
  have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hnorm_eq : ‖∇ f z - ∇ f 0‖ = ‖fderiv ℝ f z - fderiv ℝ f 0‖ := by
    rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [hnorm_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ f (t • z) v
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ (fderiv ℝ f) (t • z) z v) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • z) z t := by simpa using (hasDerivAt_id t).smul_const z
    have hfd := ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      (t • z)).hasFDerivAt.comp_hasDerivAt t hline
    simpa [g] using hfd.clm_apply (hasDerivAt_const t v)
  have hg'_cont : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (t • z) z v) := by
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    exact ((hfd2.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hg'_cont.intervalIntegrable 0 1)
  have hg10 : g 1 - g 0 = (fderiv ℝ f z - fderiv ℝ f 0) v := by simp [g]
  rw [hg10] at hftc
  have hbound_t : ∀ t : ℝ, ‖fderiv ℝ (fderiv ℝ f) (t • z) z v‖ ≤
      (Λ₀ * ‖v‖) * ((1 + (t * ‖z‖) ^ 2) ^ (-γ) * ‖z‖) := fun t ↦ by
    have h1 : ‖fderiv ℝ (fderiv ℝ f) (t • z) z v‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) (t • z)‖ * ‖z‖ * ‖v‖ :=
      ((fderiv ℝ (fderiv ℝ f) (t • z) z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) (t • z)).le_opNorm z) (norm_nonneg v))
    have h2 := mul_le_mul_of_nonneg_right (hop (t • z)) (mul_nonneg (norm_nonneg z) (norm_nonneg v))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc] at h2
    refine h1.trans (h2.trans_eq ?_)
    rw [mul_pow]; ring
  have hint_major : IntervalIntegrable
      (fun t : ℝ ↦ (Λ₀ * ‖v‖) * ((1 + (t * ‖z‖) ^ 2) ^ (-γ) * ‖z‖)) volume 0 1 :=
    (Continuous.mul continuous_const ((Continuous.rpow_const (by fun_prop)
      fun t ↦ Or.inl (by positivity)).mul continuous_const)).intervalIntegrable 0 1
  have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (hg'_cont.norm.intervalIntegrable 0 1)
      hint_major fun t _ ↦ hbound_t t)
  have hch := intervalIntegral.integral_comp_mul_right (fun s ↦ (1 + s ^ 2) ^ (-γ)) hz_ne
    (a := 0) (b := 1)
  simp only [zero_mul, one_mul, smul_eq_mul] at hch
  rw [hftc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hch]
    at hnorm_int
  have hcancel : ‖z‖⁻¹ * (∫ s in (0 : ℝ)..‖z‖, (1 + s ^ 2) ^ (-γ)) * ‖z‖ =
      ∫ s in (0 : ℝ)..‖z‖, (1 + s ^ 2) ^ (-γ) := by field_simp
  rw [hcancel] at hnorm_int
  have hmul := mul_le_mul_of_nonneg_left (integral_one_add_sq_rpow_le hγ (norm_nonneg z))
    (mul_nonneg hΛ₀.le (norm_nonneg v))
  exact hnorm_int.trans (hmul.trans_eq (by ring))

/-- Gradient and Lagrangian growth bounds under polynomial Hessian decay (`γ > 1/2`): if `f` is
`C²` with `0 ≤ D²f(p)(ξ, ξ) ≤ Λ₀ (1 + ‖p‖²)^{-γ} ‖ξ‖²`, then
`‖∇ f p - ∇ f 0‖ ≤ (2 * γ * Λ₀) / (2 * γ - 1)` and
`|f p - f 0| ≤ (‖∇ f 0‖ + (2 * γ * Λ₀) / (2 * γ - 1)) * ‖p‖` for all `p`. -/
theorem norm_gradient_sub_le_of_hessian_le_pow {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {Λ₀ γ : ℝ} (hΛ₀ : 0 < Λ₀) (hγ : 1 / 2 < γ)
    (hnonneg : ∀ p ξ : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ f) p ξ ξ)
    (hupper : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ f) p ξ ξ ≤ Λ₀ * (1 + ‖p‖ ^ 2) ^ (-γ) * ‖ξ‖ ^ 2)
    (p : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f p - ∇ f 0‖ ≤ (2 * γ * Λ₀) / (2 * γ - 1) ∧
      |f p - f 0| ≤ (‖∇ f 0‖ + (2 * γ * Λ₀) / (2 * γ - 1)) * ‖p‖ := by
  have hop : ∀ q : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ Λ₀ * (1 + ‖q‖ ^ 2) ^ (-γ) := fun q ↦ by
    refine opNorm_bilinear_le_of_quadratic_le (fderiv ℝ (fderiv ℝ f) q)
      ((hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq) (by positivity) fun ξ ↦ ?_
    rw [abs_of_nonneg (hnonneg q ξ)]; exact hupper q ξ
  refine ⟨norm_gradient_sub_zero_le_of_hessian_le_pow hf hΛ₀ hγ hop p, ?_⟩
  let C : ℝ := ‖∇ f 0‖ + (2 * γ * Λ₀) / (2 * γ - 1)
  have hC_bound : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f z‖ ≤ C := fun z ↦ by
    rw [← norm_gradient_eq_norm_fderiv]
    have htri : ‖∇ f z‖ ≤ ‖∇ f 0‖ + ‖∇ f z - ∇ f 0‖ := by
      have h := norm_add_le (∇ f 0) (∇ f z - ∇ f 0)
      simpa using h
    have hz := norm_gradient_sub_zero_le_of_hessian_le_pow hf hΛ₀ hγ hop z
    exact htri.trans (add_le_add_right hz _)
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf.differentiable two_ne_zero z) (fun z _ ↦ hC_bound z)
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (Set.mem_univ p)
  simpa [Real.norm_eq_abs, sub_zero] using hmvt

/-- Coercive lower pairing bound under degenerate polynomial lower ellipticity: if `f` is `C²`
with `l₀ (1 + ‖p‖²)^{-β} ‖ξ‖² ≤ D²f(p)(ξ, ξ)` (`l₀ > 0`, `0 ≤ β`), then
`l₀ * ‖p‖ ^ 2 * (1 + ‖p‖ ^ 2) ^ (-β) ≤ ⟪∇ f p - ∇ f 0, p⟫_ℝ` for all `p`. -/
theorem inner_gradient_sub_ge_of_hessian_ge_pow {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {l₀ β : ℝ} (hl₀ : 0 < l₀) (hβ : 0 ≤ β)
    (hlower : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      l₀ * (1 + ‖p‖ ^ 2) ^ (-β) * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) p ξ ξ)
    (p : EuclideanSpace ℝ (Fin n)) :
    l₀ * ‖p‖ ^ 2 * (1 + ‖p‖ ^ 2) ^ (-β) ≤ ⟪∇ f p - ∇ f 0, p⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ f (t • p) p
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ (fderiv ℝ f) (t • p) p p) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • p) p t := by simpa using (hasDerivAt_id t).smul_const p
    have hfd := ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      (t • p)).hasFDerivAt.comp_hasDerivAt t hline
    simpa [g] using hfd.clm_apply (hasDerivAt_const t p)
  have hg'_cont : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (t • p) p p) := by
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    exact ((hfd2.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hg'_cont.intervalIntegrable 0 1)
  have hpair : ⟪∇ f p - ∇ f 0, p⟫_ℝ = g 1 - g 0 := by
    rw [inner_sub_left, inner_gradient_left, inner_gradient_left]; simp [g]
  rw [hpair, ← hftc]
  have hmono : (∫ _ in (0 : ℝ)..1, l₀ * ‖p‖ ^ 2 * (1 + ‖p‖ ^ 2) ^ (-β)) ≤
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (t • p) p p := by
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hg'_cont.intervalIntegrable 0 1) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hbase : 1 + ‖t • p‖ ^ 2 ≤ 1 + ‖p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht0, mul_pow]
      nlinarith [sq_nonneg ‖p‖]
    have hrpow : (1 + ‖p‖ ^ 2) ^ (-β) ≤ (1 + ‖t • p‖ ^ 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    calc l₀ * ‖p‖ ^ 2 * (1 + ‖p‖ ^ 2) ^ (-β)
        ≤ l₀ * ‖p‖ ^ 2 * (1 + ‖t • p‖ ^ 2) ^ (-β) :=
          mul_le_mul_of_nonneg_left hrpow (mul_nonneg hl₀.le (sq_nonneg ‖p‖))
      _ ≤ fderiv ℝ (fderiv ℝ f) (t • p) p p :=
          (hlower (t • p) p).trans_eq' (by ring)
  simpa using hmono

private theorem sq_le_volume_real_ball_fin2 {r : ℝ} (hr : 0 < r) :
    r ^ 2 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-(r / 2)) (r / 2)
  have hQ_sub : Q ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := fun v hv ↦ by
    simp only [Q, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left] at hv
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have h0 : (v 0) ^ 2 ≤ (r / 2) ^ 2 := sq_le_sq' (hv 0).1 (hv 0).2
    have h1 : (v 1) ^ 2 ≤ (r / 2) ^ 2 := sq_le_sq' (hv 1).1 (hv 1).2
    have hsum : ∑ i : Fin 2, ‖v i‖ ^ 2 ≤ r ^ 2 / 2 := by
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; linarith
    exact Real.sqrt_lt' hr |>.mpr (by nlinarith)
  have hQ_meas : MeasurableSet Q :=
    (MeasurableSet.univ_pi fun _ : Fin 2 ↦ measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' Q =
      Set.Icc (fun _ : Fin 2 ↦ -(r / 2)) (fun _ : Fin 2 ↦ r / 2) := by
    ext x; simp [Q, Set.mem_Icc]
  have hQ_vol : volume.real Q = r ^ 2 := by
    rw [Measure.real_def, ← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      hQ_meas.nullMeasurableSet, hpre, Real.volume_Icc_pi_toReal (fun _ ↦ by linarith)]
    simp [sub_neg_eq_add]
  rw [← hQ_vol]
  exact measureReal_mono hQ_sub
    (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := r)).ne

private noncomputable def circlePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private noncomputable def circleTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

private theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [circlePoint, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private theorem norm_circleTangent (θ : ℝ) : ‖circleTangent θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [circleTangent, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]

private theorem hasDerivAt_circlePoint (θ : ℝ) : HasDerivAt circlePoint (circleTangent θ) θ := by
  let toE2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun t : ℝ ↦ ![Real.cos t, Real.sin t]) ![-Real.sin θ, Real.cos θ] θ := by
    refine hasDerivAt_pi.2 fun i ↦ ?_; fin_cases i <;> dsimp
    · simpa using Real.hasDerivAt_cos θ
    · simpa using Real.hasDerivAt_sin θ
  exact toE2.hasFDerivAt.comp_hasDerivAt θ hpi

private theorem hasDerivAt_circleTangent (θ : ℝ) :
    HasDerivAt circleTangent (-circlePoint θ) θ := by
  let toE2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun t : ℝ ↦ ![-Real.sin t, Real.cos t])
      ![-Real.cos θ, -Real.sin θ] θ := by
    refine hasDerivAt_pi.2 fun i ↦ ?_; fin_cases i <;> dsimp
    · exact (Real.hasDerivAt_sin θ).neg
    · simpa using Real.hasDerivAt_cos θ
  have hneg : toE2 ![-Real.cos θ, -Real.sin θ] = -circlePoint θ := by
    ext i; fin_cases i <;> rfl
  rw [← hneg]; exact toE2.hasFDerivAt.comp_hasDerivAt θ hpi

private theorem circlePoint_periodic : Function.Periodic circlePoint (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem continuous_circlePoint : Continuous circlePoint :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_circlePoint θ).continuousAt

private theorem continuous_circleTangent : Continuous circleTangent :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_circleTangent θ).continuousAt

private theorem continuous_fderiv_fderiv_of_contDiff {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (fderiv ℝ (fderiv ℝ g)) :=
  (hg.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero

private theorem fderiv_fderiv_sub_clm_aux {m : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z) (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    fderiv ℝ (fderiv ℝ fun z ↦ h z - L z) x = fderiv ℝ (fderiv ℝ h) x := by
  have hev : (fderiv ℝ fun z ↦ h z - L z) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ h z - L :=
    hh.mono fun z hz ↦ by
      rw [fderiv_fun_sub hz L.differentiableAt, ContinuousLinearMap.fderiv]
  rw [hev.fderiv_eq]
  exact fderiv_sub_const L

private theorem nonneg_and_mid_of_hessian_nonneg {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : g 0 = 0) (hg_fd0 : fderiv ℝ g 0 = 0)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ g) p q q) :
    (∀ p, 0 ≤ g p) ∧ (∀ p v, g p ≤ (1 / 2 : ℝ) * g (p - v) + (1 / 2 : ℝ) * g (p + v)) := by
  have hline_conv : ∀ p v : EuclideanSpace ℝ (Fin m),
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ g (p + t • v)) := fun p v ↦ by
    let φ : ℝ → ℝ := fun t ↦ g (p + t • v)
    have hφ1 : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ g (p + t • v) v) t := fun t ↦
      hasDerivAt_comp_line hg p v t
    have hderiv_eq : deriv φ = fun t ↦ fderiv ℝ g (p + t • v) v := funext fun t ↦ (hφ1 t).deriv
    have hφ2 : ∀ t : ℝ, HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ g) (p + t • v) v v) t := fun t ↦ by
      rw [hderiv_eq]; exact hasDerivAt_fderiv_comp_line hg p v t
    refine convexOn_univ_of_deriv2_nonneg
      (fun t ↦ (hφ1 t).differentiableAt) (fun t ↦ (hφ2 t).differentiableAt) fun t ↦ ?_
    change 0 ≤ deriv (deriv φ) t; rw [(hφ2 t).deriv]; exact hnonneg (p + t • v) v
  refine ⟨fun p ↦ ?_, fun p v ↦ ?_⟩
  · let φ : ℝ → ℝ := fun t ↦ g (t • p)
    have hφ1 : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ g (t • p) p) t := fun t ↦ by
      simpa using hasDerivAt_comp_line hg 0 p t
    have hderiv_eq : deriv φ = fun t ↦ fderiv ℝ g (t • p) p := funext fun t ↦ (hφ1 t).deriv
    have hφ2 : ∀ t : ℝ, HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ g) (t • p) p p) t := fun t ↦ by
      rw [hderiv_eq]; simpa using hasDerivAt_fderiv_comp_line hg 0 p t
    have hderiv_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv φ t := fun t ht ↦ by
      have hfd2 : Continuous (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ g) (s • p)) :=
        (continuous_fderiv_fderiv_of_contDiff hg).comp (continuous_id.smul continuous_const)
      have hcont : Continuous (fun s ↦ fderiv ℝ (fderiv ℝ g) (s • p) p p) :=
        (hfd2.clm_apply continuous_const).clm_apply continuous_const
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hφ2 s) (hcont.intervalIntegrable 0 t)
      have h0 : deriv φ 0 = 0 := by simp [hderiv_eq, hg_fd0]
      rw [h0, sub_zero] at hint; rw [← hint]
      exact intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hnonneg (s • p) p
    have hfd1 : Continuous (fun t : ℝ ↦ fderiv ℝ g (t • p)) :=
      (hg.continuous_fderiv two_ne_zero).comp (continuous_id.smul continuous_const)
    have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hφ1 t) ((hfd1.clm_apply continuous_const).intervalIntegrable 0 1)
    have hφ0 : φ 0 = 0 := by simp [φ, hg0]
    have hφ1_val : φ 1 = g p := by simp [φ]
    rw [hφ0, hφ1_val, sub_zero] at hint1; rw [← hint1]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ by
      simpa [hderiv_eq] using hderiv_nonneg t ht
  · have h := (hline_conv p v).2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa [smul_eq_mul, sub_eq_add_neg] using h

private theorem hasDerivAt_circleMean {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ 2 g) (r : ℝ) :
    HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g (s • circlePoint θ))
      (r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ)) r := by
  let F : ℝ → ℝ → ℝ := fun s θ ↦ g (s • circlePoint θ)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦ fderiv ℝ g (s • circlePoint θ) (circlePoint θ)
  have hF_cont : Continuous (Function.uncurry F) :=
    hg.continuous.comp (continuous_fst.smul (continuous_circlePoint.comp continuous_snd))
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((hg.continuous_fderiv two_ne_zero).comp
      (continuous_fst.smul (continuous_circlePoint.comp continuous_snd))).clm_apply
      (continuous_circlePoint.comp continuous_snd)
  obtain ⟨⟨r₁, θ₁⟩, _, hmax⟩ := ((isCompact_closedBall r 1).prod isCompact_uIcc).exists_isMaxOn
    ⟨(r, 0), Metric.mem_closedBall_self zero_le_one, Set.left_mem_uIcc⟩ hF'_cont.norm.continuousOn
  have hderiv1 : HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F' r θ) r := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ ‖F' r₁ θ₁‖) (Metric.ball_mem_nhds r zero_lt_one)
      (Eventually.of_forall fun s ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun θ hθ s hs ↦
        hmax (Set.mk_mem_prod (Metric.ball_subset_closedBall hs) (Set.uIoc_subset_uIcc hθ)))
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ s _ ↦
        (hg.differentiable two_ne_zero (s • circlePoint θ)).hasFDerivAt.comp_hasDerivAt s
          (by simpa using (hasDerivAt_id s).smul_const (circlePoint θ)))).2
  let H : ℝ → ℝ := fun θ ↦ fderiv ℝ g (r • circlePoint θ) (-circleTangent θ)
  have hH_deriv : ∀ θ : ℝ, HasDerivAt H
      (F' r θ - r * fderiv ℝ (fderiv ℝ g) (r • circlePoint θ)
        (circleTangent θ) (circleTangent θ)) θ := fun θ ↦ by
    have hL := (hg.contDiffAt.hasFDerivAt_fderiv le_rfl).comp_hasDerivAt θ
      ((hasDerivAt_circlePoint θ).const_smul r)
    have hw : HasDerivAt (fun t ↦ -circleTangent t) (circlePoint θ) θ := by
      have hneg : (fun t ↦ -circleTangent t) = -circleTangent := rfl
      rw [hneg]; simpa using (hasDerivAt_circleTangent θ).neg
    refine (hL.clm_apply hw).congr_deriv ?_
    simp only [F', Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_smul, map_neg, smul_apply]
    ring
  have hfd2_θ : Continuous (fun θ : ℝ ↦ fderiv ℝ (fderiv ℝ g) (r • circlePoint θ)) :=
    (continuous_fderiv_fderiv_of_contDiff hg).comp
      ((continuous_const (X := ℝ) (y := r)).smul continuous_circlePoint)
  have hhes_θ : Continuous (fun θ ↦
      fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ)) :=
    (hfd2_θ.clm_apply continuous_circleTangent).clm_apply continuous_circleTangent
  have hcont_sub : Continuous (fun θ ↦ F' r θ -
      r * fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).sub (continuous_const.mul hhes_θ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hH_deriv θ) (hcont_sub.intervalIntegrable 0 (2 * Real.pi))
  have hH_per : H (2 * Real.pi) = H 0 := by
    have h1 : circlePoint (2 * Real.pi) = circlePoint 0 := by simpa using circlePoint_periodic 0
    have h2 : circleTangent (2 * Real.pi) = circleTangent 0 := by
      ext i; fin_cases i <;> simp [circleTangent]
    simp [H, h1, h2]
  rw [hH_per, sub_self] at hftc
  have hi1 : IntervalIntegrable (F' r) volume 0 (2 * Real.pi) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦
      r * fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ))
      volume 0 (2 * Real.pi) := (continuous_const.mul hhes_θ).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, sub_eq_zero,
    intervalIntegral.integral_const_mul] at hftc
  exact hderiv1.congr_deriv hftc

private theorem circleMean_le_of_hessian_bound {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0)
    {φ ψ : ℝ → ℝ} (hhess : ∀ p q, fderiv ℝ (fderiv ℝ g) p q q ≤ φ ‖p‖ * ‖q‖ ^ 2)
    (hprod : ∀ r, 0 ≤ r → r * φ r ≤ ψ r) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    {s R : ℝ} (hs0 : 0 ≤ s) (hsR : s ≤ R) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g (s • circlePoint θ)) ≤ 2 * Real.pi * s * ψ R := by
  let M' : ℝ → ℝ := fun r ↦ r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ)
  have hM_cont : Continuous M' := by
    refine continuous_id.mul ?_
    have hfd2_un : Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ (fderiv ℝ g) (p.1 • circlePoint p.2)) :=
      (continuous_fderiv_fderiv_of_contDiff hg).comp
        (continuous_fst.smul (continuous_circlePoint.comp continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hfd2_un.clm_apply (continuous_circleTangent.comp continuous_snd)).clm_apply
        (continuous_circleTangent.comp continuous_snd)) 0 (2 * Real.pi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_circleMean hg r) (hM_cont.intervalIntegrable 0 s)
  have hM0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), g ((0 : ℝ) • circlePoint θ)) = 0 := by simp [hg0]
  rw [hM0, sub_zero] at hftc; rw [← hftc]
  have hmono : (∫ r in (0 : ℝ)..s, M' r) ≤ ∫ _ in (0 : ℝ)..s, 2 * Real.pi * ψ R := by
    refine intervalIntegral.integral_mono_on hs0 (hM_cont.intervalIntegrable 0 s)
      intervalIntegrable_const fun r hr ↦ ?_
    have hr0 : 0 ≤ r := hr.1
    have hinner : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ)) ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), φ r := by
      have hfd2_θ : Continuous (fun θ : ℝ ↦ fderiv ℝ (fderiv ℝ g) (r • circlePoint θ)) :=
        (continuous_fderiv_fderiv_of_contDiff hg).comp
          ((continuous_const (X := ℝ) (y := r)).smul continuous_circlePoint)
      have hcont_θ : Continuous (fun θ ↦
          fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ)) :=
        (hfd2_θ.clm_apply continuous_circleTangent).clm_apply continuous_circleTangent
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hcont_θ.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun θ _ ↦ ?_
      have hnorm_p : ‖r • circlePoint θ‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0, norm_circlePoint, mul_one]
      simpa [hnorm_p, norm_circleTangent] using hhess (r • circlePoint θ) (circleTangent θ)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hinner
    have hψ_le : ψ r ≤ ψ R := hψ_mono hr0 (hs0.trans hsR) (hr.2.trans hsR)
    calc M' r = r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          fderiv ℝ (fderiv ℝ g) (r • circlePoint θ) (circleTangent θ) (circleTangent θ)) := rfl
      _ ≤ r * (2 * Real.pi * φ r) := mul_le_mul_of_nonneg_left hinner hr0
      _ = 2 * Real.pi * (r * φ r) := by ring
      _ ≤ 2 * Real.pi * ψ r := mul_le_mul_of_nonneg_left (hprod r hr0) Real.two_pi_pos.le
      _ ≤ 2 * Real.pi * ψ R := mul_le_mul_of_nonneg_left hψ_le Real.two_pi_pos.le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact hmono.trans_eq (by ring)

private theorem setIntegral_ball_eq_integral_circleMean
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) {R : ℝ} (hR : 0 ≤ R) :
    (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g w) =
      ∫ s in (0 : ℝ)..R, s * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (s • circlePoint θ) := by
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he2_vol : MeasurePreserving e2 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have he2_symm : ∀ s θ : ℝ, e2.symm (polarCoord.symm (s, θ)) = s • circlePoint θ := fun s θ ↦ by
    ext i; fin_cases i <;> simp [e2, circlePoint, polarCoord_symm_apply]
  have h1 : (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g w) =
      ∫ q : ℝ × ℝ, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator g (e2.symm q) := by
    rw [← integral_indicator measurableSet_ball, ← he2_vol.symm.integral_comp']
  have h2 : (∫ q : ℝ × ℝ,
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator g (e2.symm q)) =
      ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, p.1 * g (p.1 • circlePoint p.2) := by
    rw [← integral_comp_polarCoord_symm, polarCoord_target,
      ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_congr_ae (Eventually.of_forall fun ⟨s, θ⟩ ↦ ?_)
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
    · by_cases hs0 : 0 < s
      · have hnorm : ‖s • circlePoint θ‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_circlePoint, mul_one]
        have hmem : s • circlePoint θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ↔ s < R := by
          simp [Metric.mem_ball, dist_zero_right, hnorm]
        by_cases hsR : s < R
        · have hA : (s, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hs0, hθ⟩
          have hB : (s, θ) ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hs0, hsR⟩, hθ⟩
          rw [Set.indicator_of_mem hA, Set.indicator_of_mem hB, he2_symm s θ,
            Set.indicator_of_mem (hmem.mpr hsR), smul_eq_mul]
        · have hA : (s, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hs0, hθ⟩
          have hB : (s, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hsR h.1.2
          rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hB, he2_symm s θ,
            Set.indicator_of_notMem (mt hmem.mp hsR), smul_zero]
      · have hA : (s, θ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hs0 h.1
        have hB : (s, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hs0 h.1.1
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]
    · have hA : (s, θ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      have hB : (s, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]
  have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ p.1 * g (p.1 • circlePoint p.2)) :=
    continuous_fst.mul
      (hg_cont.comp (continuous_fst.smul (continuous_circlePoint.comp continuous_snd)))
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * g (p.1 • circlePoint p.2))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hcont_prod.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h3 : (∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * g (p.1 • circlePoint p.2)) =
      ∫ s in Ioo (0 : ℝ) R, s * ∫ θ in Ioo (-Real.pi) Real.pi, g (s • circlePoint θ) := by
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      integral_const_mul s (fun θ ↦ g (s • circlePoint θ))
  have h4 : ∀ s : ℝ, (∫ θ in Ioo (-Real.pi) Real.pi, g (s • circlePoint θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (s • circlePoint θ) := fun s ↦ by
    have hioo : (∫ θ in Ioo (-Real.pi) Real.pi, g (s • circlePoint θ)) =
        ∫ θ in (-Real.pi)..Real.pi, g (s • circlePoint θ) :=
      ((intervalIntegral.integral_of_le (by linarith [Real.pi_pos])).trans
        integral_Ioc_eq_integral_Ioo).symm
    have hper : Function.Periodic (fun θ ↦ g (s • circlePoint θ)) (2 * Real.pi) := fun θ ↦ by
      simp [circlePoint_periodic θ]
    have hper_eq := hper.intervalIntegral_add_eq (-Real.pi) 0
    have hpi2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h02 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    rw [hpi2, h02] at hper_eq; exact hioo.trans hper_eq
  rw [h1, h2, h3]; simp_rw [h4]
  exact ((intervalIntegral.integral_of_le hR).trans integral_Ioc_eq_integral_Ioo).symm

private theorem convex_nonneg_le_ball_integral_fin2
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ w, 0 ≤ g w)
    (hg_mid : ∀ p v, g p ≤ (1 / 2 : ℝ) * g (p - v) + (1 / 2 : ℝ) * g (p + v))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ‖p‖ ^ 2 * g p ≤ ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ‖p‖), g w := by
  set r := ‖p‖
  have hr : 0 < r := norm_pos_iff.mpr hp
  have hint_ball_2r : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r)) :=
    (hg_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * r))).mono_set
      Metric.ball_subset_closedBall
  have hint_sub : IntegrableOn (fun v ↦ g (p - v))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    ((hg_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)).mono_set
      Metric.ball_subset_closedBall
  have hint_add : IntegrableOn (fun v ↦ g (p + v))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    ((hg_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)).mono_set
      Metric.ball_subset_closedBall
  have hconst : (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) * g p =
      ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g p := by
    rw [setIntegral_const, smul_eq_mul]
  have hineq1 : (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g p) ≤
      ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ((1 / 2 : ℝ) * g (p - v) + (1 / 2 : ℝ) * g (p + v)) :=
    setIntegral_mono_on
      (integrableOn_const
        (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := r)).ne)
      ((hint_sub.const_mul _).add (hint_add.const_mul _)) measurableSet_ball fun v _ ↦ hg_mid p v
  have htrans_add : (∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g (p + v)) =
      ∫ w in Metric.ball p r, g w := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hind : (fun v ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r).indicator
        (fun x ↦ g (p + x)) v) = fun v ↦ (Metric.ball p r).indicator g (v + p) := by
      ext v
      have hmem : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ↔
          v + p ∈ Metric.ball p r := by simp [Metric.mem_ball, dist_eq_norm, add_comm]
      by_cases hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hmem.mp hv), add_comm]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt hmem.mpr hv)]
    rw [hind, integral_add_right_eq_self]
  have htrans_sub : (∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g (p - v)) =
      ∫ w in Metric.ball p r, g w := by
    let eNeg := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).toMeasurableEquiv
    have hneg_mp : MeasurePreserving eNeg volume volume :=
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).measurePreserving
    have h1 : (∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g (p - v)) =
        ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g (p + v) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← hneg_mp.integral_comp']
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      have hev : ∀ x, eNeg x = -x := fun _ ↦ rfl
      have hmem : -v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ↔
          v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
        simp [Metric.mem_ball, dist_zero_right]
      dsimp only; rw [hev v]
      by_cases hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
      · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv, sub_eq_add_neg, neg_neg]
      · rw [Set.indicator_of_notMem (mt hmem.mp hv), Set.indicator_of_notMem hv]
    exact h1.trans htrans_add
  have hrhs : (∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ((1 / 2 : ℝ) * g (p - v) + (1 / 2 : ℝ) * g (p + v))) =
      ∫ w in Metric.ball p r, g w := by
    rw [integral_add (hint_sub.const_mul _) (hint_add.const_mul _),
      integral_const_mul, integral_const_mul, htrans_sub, htrans_add]; ring
  have hsub_ball : Metric.ball p r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r) :=
    fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - p) + p‖ := by simp
      _ ≤ ‖w - p‖ + ‖p‖ := norm_add_le _ _
      _ < r + r := add_lt_add_of_lt_of_le hw le_rfl
      _ = 2 * r := by ring
  have hmono_ball : (∫ w in Metric.ball p r, g w) ≤
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r), g w :=
    setIntegral_mono_set hint_ball_2r (Eventually.of_forall hg_nonneg) hsub_ball.eventuallySubset
  have hvol : r ^ 2 * g p ≤
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) * g p :=
    mul_le_mul_of_nonneg_right (sq_le_volume_real_ball_fin2 hr) (hg_nonneg p)
  exact hvol.trans (hconst.trans_le (hineq1.trans (hrhs.trans_le hmono_ball)))

private theorem growth_fin2_of_hessian_bound
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    {φ ψ : ℝ → ℝ} (hhess : ∀ p q, fderiv ℝ (fderiv ℝ f) p q q ≤ φ ‖p‖ * ‖q‖ ^ 2)
    (hprod : ∀ r, 0 ≤ r → r * φ r ≤ ψ r) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (p : EuclideanSpace ℝ (Fin 2)) :
    |f p| ≤ |f 0| + ‖fderiv ℝ f 0‖ * ‖p‖ + 22 * ‖p‖ * ψ (2 * ‖p‖) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f y - f 0 - fderiv ℝ f 0 y
  have hg_cd : ContDiff ℝ 2 g := (hf.sub contDiff_const).sub (fderiv ℝ f 0).contDiff
  have hg0 : g 0 = 0 := by
    change f 0 - f 0 - fderiv ℝ f 0 0 = 0; rw [sub_self, map_zero, sub_zero]
  have hg_fd0 : fderiv ℝ g 0 = 0 := by
    have hsub : fderiv ℝ (fun y ↦ f y - f 0) 0 = fderiv ℝ f 0 := fderiv_add_const (-f 0)
    have hd1 : DifferentiableAt ℝ (fun y ↦ f y - f 0) 0 :=
      (hf.differentiable two_ne_zero 0).sub_const (f 0)
    change fderiv ℝ (fun y ↦ (f y - f 0) - (fderiv ℝ f 0) y) 0 = 0
    rw [fderiv_fun_sub hd1 (fderiv ℝ f 0).differentiableAt, hsub, ContinuousLinearMap.fderiv,
      sub_self]
  have hg_hess : ∀ y q, fderiv ℝ (fderiv ℝ g) y q q = fderiv ℝ (fderiv ℝ f) y q q := fun y q ↦ by
    have hev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun w ↦ f w - f 0) z :=
      Eventually.of_forall fun z ↦ (hf.differentiable two_ne_zero z).sub_const (f 0)
    have hsub_eq : (fderiv ℝ fun w ↦ f w - f 0) = fderiv ℝ f :=
      funext fun w ↦ fderiv_add_const (-f 0)
    have h1 : fderiv ℝ (fderiv ℝ (fun w ↦ f w - f 0)) y = fderiv ℝ (fderiv ℝ f) y := by
      rw [hsub_eq]
    change fderiv ℝ (fderiv ℝ fun w ↦ (f w - f 0) - (fderiv ℝ f 0) w) y q q = _
    rw [fderiv_fderiv_sub_clm_aux hev (fderiv ℝ f 0), h1]
  obtain ⟨hg_nonneg, hg_mid⟩ := nonneg_and_mid_of_hessian_nonneg hg_cd hg0 hg_fd0
    fun y q ↦ (hg_hess y q).symm ▸ hnonneg y q
  have hg_bound : g p ≤ 22 * ‖p‖ * ψ (2 * ‖p‖) := by
    by_cases hp : p = 0
    · simp [hp, hg0]
    · have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have hball_le := convex_nonneg_le_ball_integral_fin2 hg_cd.continuous hg_nonneg hg_mid hp
      rw [setIntegral_ball_eq_integral_circleMean hg_cd.continuous (by positivity)] at hball_le
      have hM_le : ∀ s ∈ Set.Icc (0 : ℝ) (2 * ‖p‖),
          (∫ θ in (0 : ℝ)..(2 * Real.pi), g (s • circlePoint θ)) ≤
            2 * Real.pi * s * ψ (2 * ‖p‖) := fun s hs ↦
        circleMean_le_of_hessian_bound hg_cd hg0
          (fun y q ↦ (hg_hess y q).symm ▸ hhess y q) hprod hψ_mono hs.1 hs.2
      have hint_disk : (∫ s in (0 : ℝ)..(2 * ‖p‖),
            s * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (s • circlePoint θ)) ≤
          ∫ s in (0 : ℝ)..(2 * ‖p‖), 2 * Real.pi * ψ (2 * ‖p‖) * s ^ 2 := by
        let M : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g (s • circlePoint θ)
        have hM_un : Continuous (fun q : ℝ × ℝ ↦ g (q.1 • circlePoint q.2)) :=
          hg_cd.continuous.comp (continuous_fst.smul (continuous_circlePoint.comp continuous_snd))
        have hM_cont : Continuous M :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            hM_un 0 (2 * Real.pi)
        have hcontL : Continuous (fun s ↦ s * M s) := continuous_id.mul hM_cont
        have hcontR : Continuous (fun s : ℝ ↦ 2 * Real.pi * ψ (2 * ‖p‖) * s ^ 2) := by fun_prop
        refine intervalIntegral.integral_mono_on (by positivity)
          (hcontL.intervalIntegrable 0 (2 * ‖p‖))
          (hcontR.intervalIntegrable 0 (2 * ‖p‖)) fun s hs ↦ ?_
        exact (mul_le_mul_of_nonneg_left (hM_le s hs) hs.1).trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul, integral_pow] at hint_disk
      have hcalc : 2 * Real.pi * ψ (2 * ‖p‖) *
          (((2 * ‖p‖) ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ)) =
          ‖p‖ ^ 2 * ((16 * Real.pi / 3) * ‖p‖ * ψ (2 * ‖p‖)) := by norm_num; ring
      rw [hcalc] at hint_disk
      have h16 : g p ≤ (16 * Real.pi / 3) * ‖p‖ * ψ (2 * ‖p‖) :=
        le_of_mul_le_mul_left (hball_le.trans hint_disk) (sq_pos_of_pos hr)
      have hψ_nonneg : 0 ≤ ψ (2 * ‖p‖) := by
        have h0 : 0 * φ 0 ≤ ψ 0 := hprod 0 le_rfl; rw [zero_mul] at h0
        exact h0.trans (hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity))
          (by positivity))
      exact h16.trans (by gcongr; linarith [Real.pi_lt_four])
  have hf_eq : f p = g p + f 0 + fderiv ℝ f 0 p := by
    change f p = (f p - f 0 - fderiv ℝ f 0 p) + f 0 + fderiv ℝ f 0 p; ring
  have h1 := abs_add_le (g p + f 0) (fderiv ℝ f 0 p)
  have h2 := abs_add_le (g p) (f 0)
  have h3 : |fderiv ℝ f 0 p| ≤ ‖fderiv ℝ f 0‖ * ‖p‖ := (fderiv ℝ f 0).le_opNorm p
  rw [abs_of_nonneg (hg_nonneg p)] at h2; rw [hf_eq]; linarith

private theorem exists_linearIsometry_fin2_mem_range {m : ℕ} (hm : 2 ≤ m)
    (p : EuclideanSpace ℝ (Fin m)) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin 2)), L y = p ∧ ‖y‖ = ‖p‖ := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i1 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he01_inner : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left, hi01.symm]
  have hpair : ∃ u0 u1 : EuclideanSpace ℝ (Fin m),
      ‖u0‖ = 1 ∧ ‖u1‖ = 1 ∧ ⟪u0, u1⟫_ℝ = 0 ∧ ‖p‖ • u0 = p := by
    by_cases hp : p = 0
    · exact ⟨e0, e1, he0_norm, he1_norm, he01_inner, by simp [hp]⟩
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      let u0 : EuclideanSpace ℝ (Fin m) := (‖p‖)⁻¹ • p
      have hu0_norm : ‖u0‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
      have hu0_smul : ‖p‖ • u0 = p := by
        dsimp [u0]; rw [smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      let w0 : EuclideanSpace ℝ (Fin m) := e0 - ⟪u0, e0⟫_ℝ • u0
      let w1 : EuclideanSpace ℝ (Fin m) := e1 - ⟪u0, e1⟫_ℝ • u0
      have hw0_orth : ⟪u0, w0⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu0_norm]; ring
      have hw1_orth : ⟪u0, w1⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu0_norm]; ring
      have hne_zero : w0 ≠ 0 ∨ w1 ≠ 0 := by
        by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
        have he0_eq : e0 = ⟪u0, e0⟫_ℝ • u0 := sub_eq_zero.mp hboth.1
        have he1_eq : e1 = ⟪u0, e1⟫_ℝ • u0 := sub_eq_zero.mp hboth.2
        have hinner0 : ⟪e0, e1⟫_ℝ = ⟪u0, e0⟫_ℝ * ⟪u0, e1⟫_ℝ := by
          conv_lhs => rw [he0_eq, he1_eq]
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu0_norm]
          ring
        rw [he01_inner, eq_comm, mul_eq_zero] at hinner0
        rcases hinner0 with h0 | h1
        · rw [h0, zero_smul] at he0_eq; simp [he0_eq] at he0_norm
        · rw [h1, zero_smul] at he1_eq; simp [he1_eq] at he1_norm
      rcases hne_zero with hw0 | hw1
      · have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0
        refine ⟨u0, (‖w0‖)⁻¹ • w0, hu0_norm, ?_, ?_, hu0_smul⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0_pos.le),
            inv_mul_cancel₀ hw0_pos.ne']
        · rw [real_inner_smul_right, hw0_orth, mul_zero]
      · have hw1_pos : 0 < ‖w1‖ := norm_pos_iff.mpr hw1
        refine ⟨u0, (‖w1‖)⁻¹ • w1, hu0_norm, ?_, ?_, hu0_smul⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw1_pos.le),
            inv_mul_cancel₀ hw1_pos.ne']
        · rw [real_inner_smul_right, hw1_orth, mul_zero]
  obtain ⟨u0, u1, hu0, hu1, hu01, hpu0⟩ := hpair
  have hcomm : ⟪u1, u0⟫_ℝ = 0 := by rw [real_inner_comm, hu01]
  let L : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun y ↦ y 0 • u0 + y 1 • u1,
      map_add' := fun y z ↦ by simp only [PiLp.add_apply, add_smul]; abel,
      map_smul' := fun c y ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul],
      norm_map' := fun y ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖y 0 • u0 + y 1 • u1‖ ^ 2 = ‖y‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu0,
          real_inner_smul_left, real_inner_smul_right, hu01,
          real_inner_smul_left, real_inner_smul_right, hcomm,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1]; ring }
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![‖p‖, 0]
  refine ⟨L, y, ?_, by rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_two]⟩
  change ‖p‖ • u0 + (0 : ℝ) • u1 = p; rw [zero_smul, add_zero]; exact hpu0

/-- Linear growth estimate for `C²` convex functions on `EuclideanSpace ℝ (Fin m)` (`m ≠ 1`)
whose Hessian satisfies `0 ≤ D²f(p)(q, q) ≤ (Λ / (1 + ‖p‖)) ‖q‖²`. Note that `m ≠ 1` is sharp:
for `m = 1`, `f(x) = (1 + |x|) log(1 + |x|) - |x|` has `f''(x) = (1 + |x|)⁻¹` and grows as
`|x| log |x|`, whereas for `m ≥ 2` spherical-mean angular integration by parts bounds the
radial mean derivative by `2π Λ r / (1 + r) ≤ 2π Λ`. -/
theorem abs_le_of_hessian_le_inv {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlow : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hupp : ∀ p q, fderiv ℝ (fderiv ℝ f) p q q ≤ Λ / (1 + ‖p‖) * ‖q‖ ^ 2)
    (hm : m ≠ 1 := by omega) :
    ∃ c > 0, ∀ p, |f p| ≤ c * (‖p‖ + 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨|f 0| + 1, by positivity, fun p ↦ ?_⟩
    have hp0 : p = 0 := Subsingleton.elim p 0; simp [hp0]
  · have hm2 : 2 ≤ m := by omega
    let c : ℝ := |f 0| + ‖fderiv ℝ f 0‖ + 22 * Λ + 1
    refine ⟨c, by positivity, fun p ↦ ?_⟩
    obtain ⟨L, y, rfl, hy_norm⟩ := exists_linearIsometry_fin2_mem_range hm2 p
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := f ∘ L
    have hg_cd : ContDiff ℝ 2 g := hf.comp L.toContinuousLinearMap.contDiff
    have hg_hess_eq : ∀ z w : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fderiv ℝ g) z w w = fderiv ℝ (fderiv ℝ f) (L z) (L w) (L w) := fun z w ↦ by
      let Ψ : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        { toFun := fun M ↦ M.comp L.toContinuousLinearMap,
          map_add' := fun M N ↦ by ext v; simp, map_smul' := fun c M ↦ by ext v; simp,
          cont := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin m)) ℝ).flip L.toContinuousLinearMap).continuous }
      have hfd' : fderiv ℝ g = Ψ ∘ fderiv ℝ f ∘ L.toContinuousLinearMap := by
        ext u v
        exact congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ M v)
          ((hf.differentiable two_ne_zero (L u)).hasFDerivAt.comp u
            L.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [hfd', (Ψ.hasFDerivAt.comp z ((hf.contDiffAt.hasFDerivAt_fderiv le_rfl).comp z
        L.toContinuousLinearMap.hasFDerivAt)).fderiv]
      simp only [ContinuousLinearMap.comp_apply]; dsimp only [Ψ]; rfl
    have hg_low : ∀ z w, 0 ≤ fderiv ℝ (fderiv ℝ g) z w w := fun z w ↦
      (hg_hess_eq z w).symm ▸ hlow (L z) (L w)
    let φ : ℝ → ℝ := fun r ↦ Λ / (1 + |r|)
    have hg_upp : ∀ z w, fderiv ℝ (fderiv ℝ g) z w w ≤ φ ‖z‖ * ‖w‖ ^ 2 := fun z w ↦ by
      rw [hg_hess_eq]; dsimp [φ]
      rw [abs_of_nonneg (norm_nonneg z), ← L.norm_map z, ← L.norm_map w]; exact hupp (L z) (L w)
    have hprod : ∀ r, 0 ≤ r → r * φ r ≤ Λ := fun r hr ↦ by
      dsimp [φ]; rw [abs_of_nonneg hr, mul_div_assoc', mul_comm r Λ, mul_div_assoc]
      exact mul_le_of_le_one_right hΛ (div_le_one_of_le₀ (by linarith) (by linarith))
    have hgrowth := growth_fin2_of_hessian_bound hg_cd hg_low hg_upp hprod monotoneOn_const y
    have hg0 : g 0 = f 0 := by simp [g]
    have hfd0 : ‖fderiv ℝ g 0‖ ≤ ‖fderiv ℝ f 0‖ := by
      have hfd : fderiv ℝ g 0 = (fderiv ℝ f (L 0)).comp L.toContinuousLinearMap :=
        ((hf.differentiable two_ne_zero (L 0)).hasFDerivAt.comp 0
          L.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [hfd, map_zero L]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) L.norm_toContinuousLinearMap_le)
    rw [hg0, hy_norm] at hgrowth
    have hp0 : 0 ≤ ‖L y‖ := norm_nonneg (L y)
    calc |f (L y)| = |g y| := rfl
      _ ≤ |f 0| + ‖fderiv ℝ g 0‖ * ‖L y‖ + 22 * ‖L y‖ * Λ := hgrowth
      _ ≤ |f 0| + ‖fderiv ℝ f 0‖ * ‖L y‖ + 22 * ‖L y‖ * Λ := by gcongr
      _ ≤ c * (‖L y‖ + 1) := by nlinarith [abs_nonneg (f 0), norm_nonneg (fderiv ℝ f 0)]

/-- Log-linear growth estimate on `EuclideanSpace ℝ (Fin m)` (`m ≠ 1`) for `C²` convex functions
whose Hessian satisfies `0 ≤ D²f(p)(q, q) ≤ lam * (log (2 + ‖p‖) / (1 + ‖p‖)) * ‖q‖²`.
Note that `m ≠ 1` is sharp: in 1D, integrating `f''(x) = log (2 + √(1 + x²)) / (1 + √(1 + x²))`
yields a smooth convex function growing at the rate `|x| * (log (1 + |x|))²`. -/
theorem abs_le_log_of_hessian_pos_of_le_log_div {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlow : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hupp : ∀ p q,
      fderiv ℝ (fderiv ℝ f) p q q ≤
        lam * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) * ‖q‖ ^ 2)
    (hm : m ≠ 1 := by omega) :
    ∃ c > 0, ∀ p, |f p| ≤ c * (‖p‖ * Real.log (1 + ‖p‖) + 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨|f 0| + 1, by positivity, fun p ↦ ?_⟩
    have hp0 : p = 0 := Subsingleton.elim p 0
    simp [hp0]
  · have hm2 : 2 ≤ m := by omega
    let φ : ℝ → ℝ := fun r ↦ lam * (Real.log (2 + |r|) / (1 + |r|))
    let ψ : ℝ → ℝ := fun r ↦ lam * Real.log (2 + |r|)
    have hprod : ∀ r, 0 ≤ r → r * φ r ≤ ψ r := fun r hr ↦ by
      dsimp [φ, ψ]; rw [abs_of_nonneg hr]
      have hlog : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
      have hfrac : r / (1 + r) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      calc r * (lam * (Real.log (2 + r) / (1 + r)))
          = (lam * Real.log (2 + r)) * (r / (1 + r)) := by ring
        _ ≤ (lam * Real.log (2 + r)) * 1 := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hlam hlog)
        _ = lam * Real.log (2 + r) := mul_one _
    have hψ_mono : MonotoneOn ψ (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
      dsimp [ψ]; rw [abs_of_nonneg hr₁, abs_of_nonneg hr₂]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith [Set.mem_Ici.mp hr₁]) (by linarith)) hlam
    let c : ℝ := |f 0| + 2 * ‖fderiv ℝ f 0‖ + 88 * lam + 1
    refine ⟨c, by positivity, fun p ↦ ?_⟩
    obtain ⟨L, y, rfl, hy_norm⟩ := exists_linearIsometry_fin2_mem_range hm2 p
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := f ∘ L
    have hg_cd : ContDiff ℝ 2 g := hf.comp L.toContinuousLinearMap.contDiff
    have hg_hess_eq : ∀ z w : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fderiv ℝ g) z w w = fderiv ℝ (fderiv ℝ f) (L z) (L w) (L w) := fun z w ↦ by
      let Ψ : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        { toFun := fun M ↦ M.comp L.toContinuousLinearMap,
          map_add' := fun M N ↦ by ext v; simp, map_smul' := fun c M ↦ by ext v; simp,
          cont := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin m)) ℝ).flip L.toContinuousLinearMap).continuous }
      have hfd' : fderiv ℝ g = Ψ ∘ fderiv ℝ f ∘ L.toContinuousLinearMap := by
        ext u v
        exact congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ M v)
          ((hf.differentiable two_ne_zero (L u)).hasFDerivAt.comp u
            L.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [hfd', (Ψ.hasFDerivAt.comp z ((hf.contDiffAt.hasFDerivAt_fderiv le_rfl).comp z
        L.toContinuousLinearMap.hasFDerivAt)).fderiv]
      simp only [ContinuousLinearMap.comp_apply]; dsimp only [Ψ]; rfl
    have hg_nonneg : ∀ z w, 0 ≤ fderiv ℝ (fderiv ℝ g) z w w := fun z w ↦
      (hg_hess_eq z w).symm ▸ hlow (L z) (L w)
    have hhess : ∀ z w, fderiv ℝ (fderiv ℝ g) z w w ≤ φ ‖z‖ * ‖w‖ ^ 2 := fun z w ↦ by
      rw [hg_hess_eq]; dsimp [φ]
      rw [abs_of_nonneg (norm_nonneg z), ← L.norm_map z, ← L.norm_map w]
      exact hupp (L z) (L w)
    have hgrowth := growth_fin2_of_hessian_bound hg_cd hg_nonneg hhess hprod hψ_mono y
    have hg0 : g 0 = f 0 := by simp [g]
    have hfd0 : ‖fderiv ℝ g 0‖ ≤ ‖fderiv ℝ f 0‖ := by
      have hfd : fderiv ℝ g 0 = (fderiv ℝ f (L 0)).comp L.toContinuousLinearMap :=
        ((hf.differentiable two_ne_zero (L 0)).hasFDerivAt.comp 0
          L.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [hfd, map_zero L]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) L.norm_toContinuousLinearMap_le)
    rw [hg0, hy_norm] at hgrowth
    set r := ‖L y‖
    have hr0 : 0 ≤ r := norm_nonneg (L y)
    have hlog1 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
    have hbase : 0 ≤ r * Real.log (1 + r) + 1 := by positivity
    have hr_le : r ≤ 2 * (r * Real.log (1 + r) + 1) := by
      by_cases hr2 : r ≤ 2
      · nlinarith [mul_nonneg hr0 hlog1]
      · push Not at hr2
        have hexp1 : Real.exp 1 ≤ 1 + r := by
          have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num); linarith
        have h1_le : 1 ≤ Real.log (1 + r) := by
          have hle := Real.log_le_log (Real.exp_pos 1) hexp1; rwa [Real.log_exp] at hle
        nlinarith
    have hrlog_le : r * Real.log (2 + 2 * r) ≤ 4 * (r * Real.log (1 + r) + 1) := by
      by_cases hr2 : r ≤ 2
      · have hlog6 : Real.log (2 + 2 * r) ≤ 2 := by
          have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
            have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (6 : ℝ) ≤ 2.7 ^ 2 := by norm_num
              _ ≤ (Real.exp 1) ^ 2 := by gcongr
              _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
          exact (Real.log_le_log (by positivity)
            ((by linarith : 2 + 2 * r ≤ 6).trans hexp2)).trans_eq (Real.log_exp 2)
        nlinarith [mul_nonneg hr0 hlog1]
      · push Not at hr2
        have hlog_sq : Real.log (2 + 2 * r) ≤ 2 * Real.log (1 + r) := by
          calc Real.log (2 + 2 * r) ≤ Real.log ((1 + r) ^ 2) :=
                Real.log_le_log (by positivity) (by nlinarith)
            _ = 2 * Real.log (1 + r) := by rw [Real.log_pow]; norm_num
        nlinarith
    have hψ_val : ψ (2 * r) = lam * Real.log (2 + 2 * r) := by
      dsimp [ψ]; rw [abs_of_nonneg (by positivity)]
    rw [hψ_val] at hgrowth
    calc |f (L y)| = |g y| := rfl
      _ ≤ |f 0| + ‖fderiv ℝ g 0‖ * r + 22 * r * (lam * Real.log (2 + 2 * r)) := hgrowth
      _ ≤ |f 0| + ‖fderiv ℝ f 0‖ * r + 22 * lam * (r * Real.log (2 + 2 * r)) := by
            have hmul : ‖fderiv ℝ g 0‖ * r ≤ ‖fderiv ℝ f 0‖ * r :=
              mul_le_mul_of_nonneg_right hfd0 hr0
            linarith [show 22 * r * (lam * Real.log (2 + 2 * r)) =
              22 * lam * (r * Real.log (2 + 2 * r)) by ring]
      _ ≤ |f 0| * (r * Real.log (1 + r) + 1) +
          ‖fderiv ℝ f 0‖ * (2 * (r * Real.log (1 + r) + 1)) +
          22 * lam * (4 * (r * Real.log (1 + r) + 1)) := by
            gcongr
            exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [mul_nonneg hr0 hlog1])
      _ ≤ c * (r * Real.log (1 + r) + 1) := by
            have hle : (|f 0| + 2 * ‖fderiv ℝ f 0‖ + 88 * lam) * (r * Real.log (1 + r) + 1) ≤
                c * (r * Real.log (1 + r) + 1) :=
              mul_le_mul_of_nonneg_right (by simp [c]) hbase
            linarith

end ConvexityAndHessianDecay

end DirectionalCaccioppoli
