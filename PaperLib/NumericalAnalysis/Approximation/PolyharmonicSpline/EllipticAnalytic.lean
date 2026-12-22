module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# Global $C^2$ Regularity, Off-Center Analyticity, and Kansa Linear Independence

This module develops the second-order differential calculus, off-center real-analyticity, center
non-analyticity, and Kansa collocation linear independence of polyharmonic spline kernels:

1. **Radial derivative profiles (`RadialBasis`)**: `polyharmonicDivR` and
   `polyharmonicSecondDiff`, capturing $\phi_\ell'(r)/r$ and $r (\phi_\ell'(r)/r)'$ across both
   odd and even orders $\ell \ge 3$.
2. **Global $C^2$ regularity and exact derivatives (`RadialBasis`)**: global $C^2$ smoothness of
   $z \mapsto \phi_\ell(\|z\|)$ and $z \mapsto \Phi_\ell(z, y)$ for $\ell \ge 3$, exact Fréchet
   derivatives, gradient, Hessian formulas (both off-diagonal and vanishing at the center), and
   closed-form evaluation of `TauCeti.PDE.nonDivergenceOp` on polyharmonic kernels.
3. **Off-center real-analyticity (`RadialBasis`)**: real-analyticity of `‖·‖` away from `0` and
   real-analyticity on `{P}ᶜ` (respectively `{Q}ᶜ`) of the Dirichlet kernel `A ↦ Φ_ℓ(P, A)`, the
   normal derivative `A ↦ ⟪∇_z Φ_ℓ(·, A)(Q), ν⟫`, and the elliptic operator evaluation
   `A ↦ ℒ(Φ_ℓ(·, A))(P)`.
4. **Elementary center non-analyticity (`RadialBasis`)**: unconditional proofs (under standard
   Lean axioms) that none of the three families is real-analytic at its collocation center
   under natural non-degeneracy hypotheses ($d \ge 1$ for Dirichlet, $\nu \ne 0$ for normal
   derivative, $d \ge 2$ and ellipticity for `nonDivergenceOp`).
5. **Kansa linear independence (`RadialBasis`)**: general linear independence criterion from
   off-center analyticity and center non-analyticity (globally and on any nonempty open domain),
   yielding unconditional linear independence of the combined interior/Dirichlet/Neumann
   polyharmonic Kansa collocation basis.

## Main declarations

* `RadialBasis.polyharmonicDivR`, `RadialBasis.polyharmonicSecondDiff`.
* `RadialBasis.hasFDerivAt_polyharmonicProfile_norm`,
  `RadialBasis.contDiff_polyharmonicProfile_norm`, `RadialBasis.contDiff_polyharmonicKernel`,
  `RadialBasis.fderiv_polyharmonicKernel_apply`, `RadialBasis.gradient_polyharmonicKernel`,
  `RadialBasis.fderiv_fderiv_polyharmonicKernel_apply`,
  `RadialBasis.fderiv_fderiv_polyharmonicKernel_self`,
  `RadialBasis.nonDivergenceOp_polyharmonicKernel`,
  `RadialBasis.nonDivergenceOp_polyharmonicKernel_self`.
* `RadialBasis.analyticAt_norm_of_ne_zero`,
  `RadialBasis.analyticOnNhd_polyharmonicKernel_center`,
  `RadialBasis.analyticOnNhd_normalDeriv_polyharmonicKernel_center`,
  `RadialBasis.analyticOnNhd_nonDivergenceOp_polyharmonicKernel_center`.
* `RadialBasis.not_analyticAt_polyharmonicKernel_center`,
  `RadialBasis.not_analyticAt_normalDeriv_polyharmonicKernel_center`,
  `RadialBasis.not_analyticAt_nonDivergenceOp_polyharmonicKernel_center`.
* `RadialBasis.linearIndependent_of_analyticOnNhd_compl_singleton_not_analyticAt`,
  `RadialBasis.linearIndependent_restrict_of_analyticOnNhd_compl_singleton_not_analyticAt`,
  `RadialBasis.linearIndependent_polyharmonicKansaBasis`,
  `RadialBasis.linearIndependent_polyharmonicKansaBasis_on_open`.

## References

* Maryam Mohammadi, Alvise Sommariva, Marco Vianello, *Unisolvence of Kansa collocation for
  elliptic equations by polyharmonic splines with random fictitious centers*, arXiv:2410.03279
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace RadialBasis

/-! ### 1. Radial Derivative Profiles -/

/-- Divided radial first derivative $\phi_\ell'(r) / r$ of the polyharmonic spline profile
$\phi_\ell$: equal to $\ell r^{\ell - 2}$ when $\ell$ is odd and
$r^{\ell - 2} (\ell \log r + 1)$ when $\ell$ is even. -/
noncomputable def polyharmonicDivR (ℓ : ℕ) (r : ℝ) : ℝ :=
  if Odd ℓ then (ℓ : ℝ) * r ^ (ℓ - 2) else r ^ (ℓ - 2) * ((ℓ : ℝ) * Real.log r + 1)

/-- Definitional formula for `RadialBasis.polyharmonicDivR`. -/
theorem polyharmonicDivR_def (ℓ : ℕ) (r : ℝ) :
    polyharmonicDivR ℓ r =
      if Odd ℓ then (ℓ : ℝ) * r ^ (ℓ - 2) else r ^ (ℓ - 2) * ((ℓ : ℝ) * Real.log r + 1) :=
  rfl

/-- Evaluation of `polyharmonicDivR` at an odd order $\ell$. -/
@[simp, grind =]
theorem polyharmonicDivR_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) (r : ℝ) :
    polyharmonicDivR ℓ r = (ℓ : ℝ) * r ^ (ℓ - 2) := by
  simp [polyharmonicDivR_def, hℓ]

/-- Evaluation of `polyharmonicDivR` at an even order $\ell$. -/
@[simp, grind =]
theorem polyharmonicDivR_of_even {ℓ : ℕ} (hℓ : Even ℓ) (r : ℝ) :
    polyharmonicDivR ℓ r = r ^ (ℓ - 2) * ((ℓ : ℝ) * Real.log r + 1) := by
  simp [polyharmonicDivR_def, Nat.not_odd_iff_even.mpr hℓ]

/-- For every order $\ell \ge 3$, `polyharmonicDivR ℓ 0 = 0`. -/
@[simp, grind =]
theorem polyharmonicDivR_zero {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    polyharmonicDivR ℓ 0 = 0 := by
  have hne : ℓ - 2 ≠ 0 := by omega
  simp [polyharmonicDivR_def, zero_pow hne]

/-- Second radial factor $r (\phi_\ell'(r) / r)'$: equal to $\ell (\ell - 2) r^{\ell - 2}$ when
$\ell$ is odd and $r^{\ell - 2} (\ell (\ell - 2) \log r + 2 \ell - 2)$ when $\ell$ is even. -/
noncomputable def polyharmonicSecondDiff (ℓ : ℕ) (r : ℝ) : ℝ :=
  if Odd ℓ then (ℓ : ℝ) * ((ℓ : ℝ) - 2) * r ^ (ℓ - 2)
  else r ^ (ℓ - 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * Real.log r + 2 * (ℓ : ℝ) - 2)

/-- Definitional formula for `RadialBasis.polyharmonicSecondDiff`. -/
theorem polyharmonicSecondDiff_def (ℓ : ℕ) (r : ℝ) :
    polyharmonicSecondDiff ℓ r =
      if Odd ℓ then (ℓ : ℝ) * ((ℓ : ℝ) - 2) * r ^ (ℓ - 2)
      else r ^ (ℓ - 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * Real.log r + 2 * (ℓ : ℝ) - 2) :=
  rfl

/-- Evaluation of `polyharmonicSecondDiff` at an odd order $\ell$. -/
@[simp, grind =]
theorem polyharmonicSecondDiff_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) (r : ℝ) :
    polyharmonicSecondDiff ℓ r = (ℓ : ℝ) * ((ℓ : ℝ) - 2) * r ^ (ℓ - 2) := by
  simp [polyharmonicSecondDiff_def, hℓ]

/-- Evaluation of `polyharmonicSecondDiff` at an even order $\ell$. -/
@[simp, grind =]
theorem polyharmonicSecondDiff_of_even {ℓ : ℕ} (hℓ : Even ℓ) (r : ℝ) :
    polyharmonicSecondDiff ℓ r =
      r ^ (ℓ - 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * Real.log r + 2 * (ℓ : ℝ) - 2) := by
  simp [polyharmonicSecondDiff_def, Nat.not_odd_iff_even.mpr hℓ]

/-- For every order $\ell \ge 3$, `polyharmonicSecondDiff ℓ 0 = 0`. -/
@[simp, grind =]
theorem polyharmonicSecondDiff_zero {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    polyharmonicSecondDiff ℓ 0 = 0 := by
  have hne : ℓ - 2 ≠ 0 := by omega
  simp [polyharmonicSecondDiff_def, zero_pow hne]

/-! ### 2. Global $C^2$ Regularity and Exact Derivatives -/

private lemma continuous_polyharmonicDivR {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Continuous (polyharmonicDivR ℓ) := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have h4 : 4 ≤ ℓ := by
      rcases hev with ⟨k, rfl⟩
      omega
    have hfun : polyharmonicDivR ℓ =
        fun r : ℝ ↦ r ^ (ℓ - 3) * ((ℓ : ℝ) * (r * Real.log r) + r) := by
      ext r
      rw [polyharmonicDivR_of_even hev,
        show ℓ - 2 = (ℓ - 3) + 1 by omega, pow_succ]
      ring
    rw [hfun]
    exact (continuous_pow (ℓ - 3)).mul
      ((continuous_const.mul Real.continuous_mul_log).add continuous_id)
  · rw [show polyharmonicDivR ℓ = fun r : ℝ ↦ (ℓ : ℝ) * r ^ (ℓ - 2) from
      funext (polyharmonicDivR_of_odd hodd)]
    exact continuous_const.mul (continuous_pow (ℓ - 2))

private lemma continuous_polyharmonicSecondDiff {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Continuous (polyharmonicSecondDiff ℓ) := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have h4 : 4 ≤ ℓ := by
      rcases hev with ⟨k, rfl⟩
      omega
    have hfun : polyharmonicSecondDiff ℓ =
        fun r : ℝ ↦
          r ^ (ℓ - 3) *
            ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * (r * Real.log r) + (2 * (ℓ : ℝ) - 2) * r) := by
      ext r
      rw [polyharmonicSecondDiff_of_even hev,
        show ℓ - 2 = (ℓ - 3) + 1 by omega, pow_succ]
      ring
    rw [hfun]
    exact (continuous_pow (ℓ - 3)).mul
      ((continuous_const.mul Real.continuous_mul_log).add (continuous_const.mul continuous_id))
  · rw [show polyharmonicSecondDiff ℓ = fun r : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) - 2) * r ^ (ℓ - 2) from
      funext (polyharmonicSecondDiff_of_odd hodd)]
    exact continuous_const.mul (continuous_pow (ℓ - 2))

private lemma hasFDerivAt_norm_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E ↦ ‖z‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hx) 2).ne').hasFDerivAt.comp x hsq
  have hfun : (fun x : ℝ ↦ Real.sqrt x) ∘ (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ ‖z‖ :=
    funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at hsqrt
  convert hsqrt using 1
  ext v
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    Real.sqrt_sq (norm_nonneg x)]
  field_simp [hx0]

private lemma hasDerivAt_polyharmonicProfile {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (polyharmonicProfile ℓ) (r * polyharmonicDivR ℓ r) r := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [show polyharmonicProfile ℓ = fun t : ℝ ↦ t ^ ℓ * Real.log t from
      funext (polyharmonicProfile_of_even hev)]
    have hmul := (hasDerivAt_pow ℓ r).mul (Real.hasDerivAt_log hr)
    convert hmul using 1
    rw [polyharmonicDivR_of_even hev]
    have h1 : r ^ (ℓ - 2) * r = r ^ (ℓ - 1) := by
      rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    have h2 : r ^ ℓ * r⁻¹ = r ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    calc
      r * (r ^ (ℓ - 2) * ((ℓ : ℝ) * Real.log r + 1))
          = (r ^ (ℓ - 2) * r) * ((ℓ : ℝ) * Real.log r + 1) := by ring
      _ = r ^ (ℓ - 1) * ((ℓ : ℝ) * Real.log r + 1) := by rw [h1]
      _ = (ℓ : ℝ) * r ^ (ℓ - 1) * Real.log r + r ^ ℓ * r⁻¹ := by rw [h2]; ring
  · rw [show polyharmonicProfile ℓ = fun t : ℝ ↦ t ^ ℓ from
      funext (polyharmonicProfile_of_odd hodd)]
    convert hasDerivAt_pow ℓ r using 1
    rw [polyharmonicDivR_of_odd hodd]
    have hpow : r * r ^ (ℓ - 2) = r ^ (ℓ - 1) := by
      rw [mul_comm, ← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    calc
      r * ((ℓ : ℝ) * r ^ (ℓ - 2)) = (ℓ : ℝ) * (r * r ^ (ℓ - 2)) := by ring
      _ = (ℓ : ℝ) * r ^ (ℓ - 1) := by rw [hpow]

private lemma hasDerivAt_polyharmonicDivR {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (polyharmonicDivR ℓ) (polyharmonicSecondDiff ℓ r * r⁻¹) r := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have h4 : 4 ≤ ℓ := by
      rcases hev with ⟨k, rfl⟩
      omega
    rw [show polyharmonicDivR ℓ = fun t : ℝ ↦ t ^ (ℓ - 2) * ((ℓ : ℝ) * Real.log t + 1) from
      funext (polyharmonicDivR_of_even hev)]
    have hd := (hasDerivAt_pow (ℓ - 2) r).mul
      (((Real.hasDerivAt_log hr).const_mul (ℓ : ℝ)).add (hasDerivAt_const r 1))
    convert hd using 1
    rw [polyharmonicSecondDiff_of_even hev]
    have hpow : r ^ (ℓ - 2) * r⁻¹ = r ^ (ℓ - 3) := by
      rw [show ℓ - 2 = (ℓ - 3) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    have hcast : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [show ℓ - 2 - 1 = ℓ - 3 by omega, hcast]
    calc
      r ^ (ℓ - 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * Real.log r + 2 * (ℓ : ℝ) - 2) * r⁻¹
          = (r ^ (ℓ - 2) * r⁻¹) *
              ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * Real.log r + 2 * (ℓ : ℝ) - 2) := by
            ring
      _ = r ^ (ℓ - 3) * ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * Real.log r + 2 * (ℓ : ℝ) - 2) := by rw [hpow]
      _ = ((ℓ : ℝ) - 2) * r ^ (ℓ - 3) * ((ℓ : ℝ) * Real.log r + 1) +
            r ^ (ℓ - 2) * ((ℓ : ℝ) * r⁻¹ + 0) := by
          rw [← hpow]; ring
  · rw [show polyharmonicDivR ℓ = fun t : ℝ ↦ (ℓ : ℝ) * t ^ (ℓ - 2) from
      funext (polyharmonicDivR_of_odd hodd)]
    have hd := (hasDerivAt_pow (ℓ - 2) r).const_mul (ℓ : ℝ)
    convert hd using 1
    rw [polyharmonicSecondDiff_of_odd hodd]
    have hpow : r ^ (ℓ - 2) * r⁻¹ = r ^ (ℓ - 3) := by
      rw [show ℓ - 2 = (ℓ - 3) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    have hcast : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [show ℓ - 2 - 1 = ℓ - 3 by omega, hcast]
    calc
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) * r ^ (ℓ - 2) * r⁻¹
          = (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (r ^ (ℓ - 2) * r⁻¹) := by ring
      _ = (ℓ : ℝ) * (((ℓ : ℝ) - 2) * r ^ (ℓ - 3)) := by rw [hpow]; ring

/-- **Exact first Fréchet derivative of `z ↦ polyharmonicProfile ℓ ‖z‖`** everywhere on a real
inner product space for $\ell \ge 3$ (including at the origin $z = 0$). -/
theorem hasFDerivAt_polyharmonicProfile_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (x : E) :
    HasFDerivAt (fun z : E ↦ polyharmonicProfile ℓ ‖z‖)
      ((polyharmonicDivR ℓ ‖x‖) • innerSL ℝ x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [norm_zero, polyharmonicProfile_zero_right (by omega : 0 < ℓ),
      polyharmonicDivR_zero hℓ, zero_smul, map_zero, zero_apply, sub_zero, zero_add]
    have htend : Tendsto (fun h : E ↦ |polyharmonicProfile ℓ ‖h‖| / ‖h‖) (𝓝 0) (𝓝 0) := by
      rcases Nat.even_or_odd ℓ with hev | hodd
      · have h4 : 4 ≤ ℓ := by
          rcases hev with ⟨k, rfl⟩
          omega
        have hlim : Tendsto (fun h : E ↦ ‖h‖ ^ (ℓ - 2) * |‖h‖ * Real.log ‖h‖|) (𝓝 0) (𝓝 0) := by
          have h0 : ‖(0 : E)‖ ^ (ℓ - 2) * |‖(0 : E)‖ * Real.log ‖(0 : E)‖| = 0 := by simp
          rw [← h0]
          have hcont : Continuous fun h : E ↦ ‖h‖ ^ (ℓ - 2) * |‖h‖ * Real.log ‖h‖| := by
            fun_prop
          exact hcont.continuousAt.tendsto (x := (0 : E))
        refine hlim.congr fun h ↦ ?_
        rw [polyharmonicProfile_of_even hev]
        by_cases hh : h = 0
        · subst hh; simp
        · have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
          rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_nonneg (pow_nonneg hn.le _)]
          have hpow : ‖h‖ ^ ℓ = ‖h‖ ^ (ℓ - 2) * (‖h‖ * ‖h‖) := by
            rw [← mul_assoc, ← pow_succ, ← pow_succ, show ℓ - 2 + 1 + 1 = ℓ by omega]
          rw [hpow]
          field_simp [hn.ne']
      · have hlim : Tendsto (fun h : E ↦ ‖h‖ ^ (ℓ - 1)) (𝓝 0) (𝓝 0) := by
          have h0 : ‖(0 : E)‖ ^ (ℓ - 1) = 0 := by simp [zero_pow (by omega : ℓ - 1 ≠ 0)]
          rw [← h0]
          have hcont : Continuous fun h : E ↦ ‖h‖ ^ (ℓ - 1) := by fun_prop
          exact hcont.continuousAt.tendsto (x := (0 : E))
        refine hlim.congr fun h ↦ ?_
        rw [polyharmonicProfile_of_odd hodd]
        by_cases hh : h = 0
        · subst hh; simp [zero_pow (by omega : ℓ - 1 ≠ 0)]
        · have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
          rw [abs_pow, abs_of_nonneg hn.le]
          have hpow : ‖h‖ ^ ℓ = ‖h‖ ^ (ℓ - 1) * ‖h‖ := by
            rw [← pow_succ, show ℓ - 1 + 1 = ℓ by omega]
          rw [hpow, mul_div_cancel_right₀ _ hn.ne']
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [htend.eventually (gt_mem_nhds hc)] with h hh
    by_cases h0 : h = 0
    · subst h0; simp [polyharmonicProfile_zero_right (by omega : 0 < ℓ)]
    · have hn : 0 < ‖h‖ := norm_pos_iff.mpr h0
      rw [Real.norm_eq_abs]
      exact (div_lt_iff₀ hn).mp hh |>.le
  · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hcomp := (hasDerivAt_polyharmonicProfile hℓ hx0).hasFDerivAt.comp x
      (hasFDerivAt_norm_real hx)
    refine hcomp.congr_fderiv ?_
    ext v
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, innerSL_apply_apply]
    field_simp [hx0]

private noncomputable def realInnerCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ

private lemma hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    HasFDerivAt (fun z : E ↦ polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z)
      (0 : E →L[ℝ] E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [norm_zero, polyharmonicDivR_zero hℓ, zero_smul, map_zero, sub_zero,
    zero_apply, zero_add]
  have htend : Tendsto (fun h : E ↦ |polyharmonicDivR ℓ ‖h‖|) (𝓝 0) (𝓝 0) := by
    have h0 : |polyharmonicDivR ℓ ‖(0 : E)‖| = 0 := by simp [polyharmonicDivR_zero hℓ]
    rw [← h0]
    exact ((continuous_polyharmonicDivR hℓ).comp continuous_norm).abs.continuousAt.tendsto
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [htend.eventually (gt_mem_nhds hc)] with h hh
  have hle : ‖polyharmonicDivR ℓ ‖h‖ • innerSL ℝ h‖ ≤ |polyharmonicDivR ℓ ‖h‖| * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun v ↦ ?_) (abs_nonneg _)
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm h v
  exact hle.trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

private lemma hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E ↦ polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z)
      (ContinuousLinearMap.smulRight
          ((polyharmonicSecondDiff ℓ ‖x‖ * ‖x‖⁻¹ ^ 2) • innerSL ℝ x) (innerSL ℝ x) +
        polyharmonicDivR ℓ ‖x‖ • realInnerCLM E) x := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : HasFDerivAt (fun z : E ↦ polyharmonicDivR ℓ ‖z‖)
      ((polyharmonicSecondDiff ℓ ‖x‖ * ‖x‖⁻¹ ^ 2) • innerSL ℝ x) x := by
    have h1 := (hasDerivAt_polyharmonicDivR hℓ hx0).hasFDerivAt.comp x (hasFDerivAt_norm_real hx)
    refine h1.congr_fderiv ?_
    ext v
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, innerSL_apply_apply]
    ring
  have hlin : HasFDerivAt (fun z : E ↦ innerSL ℝ z) (realInnerCLM E) x :=
    (realInnerCLM E).hasFDerivAt
  have hsmul := hnorm.smul hlin
  convert hsmul using 1
  ext u v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    realInnerCLM, innerSL_apply_apply]
  ring

/-- Global $C^2$ regularity of $z \mapsto \phi_\ell(\|z\|)$ on any real inner product space for
every order $\ell \ge 3$ (including at the origin $z = 0$). -/
theorem contDiff_polyharmonicProfile_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ContDiff ℝ 2 (fun z : E ↦ polyharmonicProfile ℓ ‖z‖) := by
  have hf1 : fderiv ℝ (fun z : E ↦ polyharmonicProfile ℓ ‖z‖) =
      fun z ↦ polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z :=
    funext fun z ↦ (hasFDerivAt_polyharmonicProfile_norm hℓ z).fderiv
  have hdiff1 : Differentiable ℝ (fun z : E ↦ polyharmonicProfile ℓ ‖z‖) :=
    fun z ↦ (hasFDerivAt_polyharmonicProfile_norm hℓ z).differentiableAt
  have hdiff2 : Differentiable ℝ (fun z : E ↦ polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact (hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_zero hℓ).differentiableAt
    · exact (hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_ne_zero hℓ hz).differentiableAt
  have hcont2 : Continuous (fderiv ℝ (fun z : E ↦ polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have htend :
          Tendsto (fderiv ℝ (fun z : E ↦ polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z)) (𝓝 0) (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero (f := fderiv ℝ (fun z : E ↦
          polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z))]
        have hsum_tend : Tendsto
            (fun z : E ↦ |polyharmonicSecondDiff ℓ ‖z‖| + |polyharmonicDivR ℓ ‖z‖|)
            (𝓝 0) (𝓝 0) := by
          have h0 :
              |polyharmonicSecondDiff ℓ ‖(0 : E)‖| + |polyharmonicDivR ℓ ‖(0 : E)‖| = 0 := by
            simp [polyharmonicSecondDiff_zero hℓ, polyharmonicDivR_zero hℓ]
          rw [← h0]
          exact (((continuous_polyharmonicSecondDiff hℓ).comp continuous_norm).abs.add
            ((continuous_polyharmonicDivR hℓ).comp continuous_norm).abs).continuousAt.tendsto
        refine squeeze_zero
          (fun z : E ↦ norm_nonneg (fderiv ℝ (fun w : E ↦
            polyharmonicDivR ℓ ‖w‖ • innerSL ℝ w) z - 0))
          (fun z ↦ ?_) hsum_tend
        rw [sub_zero]
        by_cases hz0 : z = 0
        · subst hz0
          rw [(hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_zero hℓ).fderiv,
            ContinuousLinearMap.opNorm_zero]
          simp [polyharmonicSecondDiff_zero hℓ, polyharmonicDivR_zero hℓ]
        · rw [(hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_ne_zero hℓ hz0).fderiv]
          have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          let t1 : E →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.smulRight
            ((polyharmonicSecondDiff ℓ ‖z‖ * ‖z‖⁻¹ ^ 2) • innerSL ℝ z) (innerSL ℝ z)
          let t2 : E →L[ℝ] E →L[ℝ] ℝ := polyharmonicDivR ℓ ‖z‖ • realInnerCLM E
          have h1 : ‖t1‖ ≤ |polyharmonicSecondDiff ℓ ‖z‖| := by
            refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u ↦ ?_
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            simp only [t1, ContinuousLinearMap.smulRight_apply, smul_apply,
              innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
            have hzu : |⟪z, u⟫_ℝ| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
            have hzv : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
            calc
              |polyharmonicSecondDiff ℓ ‖z‖| * |‖z‖⁻¹ ^ 2| * |⟪z, u⟫_ℝ| * |⟪z, v⟫_ℝ|
                  ≤ |polyharmonicSecondDiff ℓ ‖z‖| * (‖z‖⁻¹ ^ 2) * (‖z‖ * ‖u‖) *
                      (‖z‖ * ‖v‖) := by
                    rw [abs_of_nonneg (sq_nonneg ‖z‖⁻¹)]
                    gcongr
              _ = |polyharmonicSecondDiff ℓ ‖z‖| * ‖u‖ * ‖v‖ := by field_simp [hnz.ne']
          have h2 : ‖t2‖ ≤ |polyharmonicDivR ℓ ‖z‖| := by
            refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u ↦ ?_
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            simp only [t2, smul_apply, realInnerCLM, smul_eq_mul, Real.norm_eq_abs, abs_mul]
            calc
              |polyharmonicDivR ℓ ‖z‖| * |((innerSL ℝ) u) v|
                  ≤ |polyharmonicDivR ℓ ‖z‖| * (‖u‖ * ‖v‖) :=
                    mul_le_mul_of_nonneg_left
                      (by simpa [innerSL_apply_apply] using abs_real_inner_le_norm u v)
                      (abs_nonneg _)
              _ = |polyharmonicDivR ℓ ‖z‖| * ‖u‖ * ‖v‖ := by ring
          exact (norm_add_le t1 t2).trans (add_le_add h1 h2)
      rwa [ContinuousAt, (hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_zero hℓ).fderiv]
    · have hnhd : fderiv ℝ (fun z : E ↦ polyharmonicDivR ℓ ‖z‖ • innerSL ℝ z) =ᶠ[𝓝 x]
          fun z ↦ ContinuousLinearMap.smulRight
              ((polyharmonicSecondDiff ℓ ‖z‖ * ‖z‖⁻¹ ^ 2) • innerSL ℝ z) (innerSL ℝ z) +
            polyharmonicDivR ℓ ‖z‖ • realInnerCLM E := by
        filter_upwards [isOpen_ne.mem_nhds hx] with z hz
        exact (hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_ne_zero hℓ hz).fderiv
      refine ContinuousAt.congr ?_ hnhd.symm
      have hcoeff : ContinuousAt (fun z : E ↦ polyharmonicSecondDiff ℓ ‖z‖ * ‖z‖⁻¹ ^ 2) x :=
        ((continuous_polyharmonicSecondDiff hℓ).comp continuous_norm).continuousAt.mul
          ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).pow 2)
      have h1 : ContinuousAt
          (fun z : E ↦ (polyharmonicSecondDiff ℓ ‖z‖ * ‖z‖⁻¹ ^ 2) • innerSL ℝ z) x :=
        hcoeff.smul (realInnerCLM E).continuous.continuousAt
      have h2 : ContinuousAt (fun z : E ↦ innerSL ℝ z) x :=
        (realInnerCLM E).continuous.continuousAt
      have hsmulRight : ContinuousAt
          (fun z : E ↦ ContinuousLinearMap.smulRight
            ((polyharmonicSecondDiff ℓ ‖z‖ * ‖z‖⁻¹ ^ 2) • innerSL ℝ z) (innerSL ℝ z)) x := by
        let f₁ : E → StrongDual ℝ E :=
          fun z ↦ (polyharmonicSecondDiff ℓ ‖z‖ * ‖z‖⁻¹ ^ 2) • innerSL ℝ z
        let f₂ : E → StrongDual ℝ E := fun z ↦ innerSL ℝ z
        let g : E → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦ (f₁ z).smulRight (f₂ z)
        change ContinuousAt g x
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero (f := g)]
        have hb1 : ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ᶠ z in 𝓝 x, ‖f₁ z‖ ≤ M₁ := by
          refine ⟨‖f₁ x‖ + 1, by positivity, ?_⟩
          filter_upwards [h1.norm.eventually (gt_mem_nhds (lt_add_one ‖f₁ x‖))] with z hz
          exact hz.le
        obtain ⟨M₁, hM₁, hM₁_ev⟩ := hb1
        have hsum_tend : Tendsto
            (fun z ↦ M₁ * ‖f₂ z - f₂ x‖ + ‖f₁ z - f₁ x‖ * ‖f₂ x‖) (𝓝 x) (𝓝 0) := by
          have h10 : Tendsto (fun z ↦ ‖f₁ z - f₁ x‖) (𝓝 x) (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp h1
          have h20 : Tendsto (fun z ↦ ‖f₂ z - f₂ x‖) (𝓝 x) (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp h2
          simpa using (tendsto_const_nhds.mul h20).add (h10.mul tendsto_const_nhds)
        refine squeeze_zero'
          (Eventually.of_forall fun z : E ↦ norm_nonneg (g z - g x)) ?_ hsum_tend
        filter_upwards [hM₁_ev] with z hzM₁
        let s1 : E →L[ℝ] E →L[ℝ] ℝ := (f₁ z).smulRight (f₂ z - f₂ x)
        let s2 : E →L[ℝ] E →L[ℝ] ℝ := (f₁ z - f₁ x).smulRight (f₂ x)
        have hsplit : g z - g x = s1 + s2 := by
          ext u v
          simp only [g, s1, s2, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, smul_eq_mul]
          ring
        rw [hsplit]
        have hle1 : ‖s1‖ ≤ M₁ * ‖f₂ z - f₂ x‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          simp only [s1, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_mul]
          have h1u : |(f₁ z) u| ≤ M₁ * ‖u‖ :=
            (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm (f₁ z) u).trans
              (mul_le_mul_of_nonneg_right hzM₁ (norm_nonneg u))
          have h2v : |(f₂ z - f₂ x) v| ≤ ‖f₂ z - f₂ x‖ * ‖v‖ :=
            Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm (f₂ z - f₂ x) v
          calc
            |(f₁ z) u| * |(f₂ z - f₂ x) v| ≤ (M₁ * ‖u‖) * (‖f₂ z - f₂ x‖ * ‖v‖) := by gcongr
            _ = M₁ * ‖f₂ z - f₂ x‖ * ‖u‖ * ‖v‖ := by ring
        have hle2 : ‖s2‖ ≤ ‖f₁ z - f₁ x‖ * ‖f₂ x‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          simp only [s2, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_mul]
          have h1u : |(f₁ z - f₁ x) u| ≤ ‖f₁ z - f₁ x‖ * ‖u‖ :=
            Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm (f₁ z - f₁ x) u
          have h2v : |(f₂ x) v| ≤ ‖f₂ x‖ * ‖v‖ :=
            Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm (f₂ x) v
          calc
            |(f₁ z - f₁ x) u| * |(f₂ x) v|
                ≤ (‖f₁ z - f₁ x‖ * ‖u‖) * (‖f₂ x‖ * ‖v‖) := by gcongr
            _ = ‖f₁ z - f₁ x‖ * ‖f₂ x‖ * ‖u‖ * ‖v‖ := by ring
        exact (norm_add_le s1 s2).trans (add_le_add hle1 hle2)
      exact hsmulRight.add
        ((((continuous_polyharmonicDivR hℓ).comp continuous_norm).continuousAt).smul
          (continuousAt_const (y := realInnerCLM E)))
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨hdiff1, by simp, ?_⟩
  rw [hf1]
  exact contDiff_one_iff_fderiv.mpr ⟨hdiff2, hcont2⟩

/-- Global $C^2$ regularity of `z ↦ polyharmonicKernel ℓ z y` on any real inner product space for
every order $\ell \ge 3$. -/
theorem contDiff_polyharmonicKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (y : E) :
    ContDiff ℝ 2 (fun z : E ↦ polyharmonicKernel ℓ z y) := by
  have hfun : (fun z : E ↦ polyharmonicKernel ℓ z y) =
      fun z ↦ polyharmonicProfile ℓ ‖z - y‖ :=
    funext fun z ↦ polyharmonicKernel_def ℓ z y
  rw [hfun]
  exact (contDiff_polyharmonicProfile_norm hℓ).comp (contDiff_id.sub contDiff_const)

private lemma hasFDerivAt_polyharmonicKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (P A : E) :
    HasFDerivAt (fun z : E ↦ polyharmonicKernel ℓ z A)
      ((polyharmonicDivR ℓ ‖P - A‖) • innerSL ℝ (P - A)) P := by
  have hsub : HasFDerivAt (fun z : E ↦ z - A) (ContinuousLinearMap.id ℝ E) P :=
    (hasFDerivAt_id P).sub_const A
  have hcomp := (hasFDerivAt_polyharmonicProfile_norm hℓ (P - A)).comp P hsub
  simpa [Function.comp_def, polyharmonicKernel_def] using hcomp

/-- Exact first directional derivative of `z ↦ polyharmonicKernel ℓ z A` everywhere
for $\ell \ge 3$. -/
theorem fderiv_polyharmonicKernel_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (P A v : E) :
    fderiv ℝ (fun z ↦ polyharmonicKernel ℓ z A) P v =
      polyharmonicDivR ℓ ‖P - A‖ * ⟪P - A, v⟫_ℝ := by
  rw [(hasFDerivAt_polyharmonicKernel hℓ P A).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- Exact gradient of `z ↦ polyharmonicKernel ℓ z A` everywhere on `EuclideanSpace ℝ (Fin d)` for
$\ell \ge 3$. -/
theorem gradient_polyharmonicKernel {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (P A : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ polyharmonicKernel ℓ z A) P =
      polyharmonicDivR ℓ ‖P - A‖ • (P - A) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_polyharmonicKernel_apply hℓ P A v, real_inner_smul_left]

private lemma fderiv_polyharmonicKernel_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (A : E) :
    fderiv ℝ (fun z : E ↦ polyharmonicKernel ℓ z A) =
      fun z ↦ polyharmonicDivR ℓ ‖z - A‖ • innerSL ℝ (z - A) :=
  funext fun z ↦ (hasFDerivAt_polyharmonicKernel hℓ z A).fderiv

/-- Exact off-diagonal second Fréchet derivative of `z ↦ polyharmonicKernel ℓ z A` for $\ell \ge 3$
and $P \ne A$. -/
theorem fderiv_fderiv_polyharmonicKernel_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {P A : E} (hPA : P ≠ A) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ polyharmonicKernel ℓ z A)) P u v =
      polyharmonicSecondDiff ℓ ‖P - A‖ * ‖P - A‖⁻¹ ^ 2 * ⟪P - A, u⟫_ℝ * ⟪P - A, v⟫_ℝ +
        polyharmonicDivR ℓ ‖P - A‖ * ⟪u, v⟫_ℝ := by
  have hsub : HasFDerivAt (fun z : E ↦ z - A) (ContinuousLinearMap.id ℝ E) P :=
    (hasFDerivAt_id P).sub_const A
  have hd := (hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_ne_zero hℓ
    (sub_ne_zero.mpr hPA)).comp P hsub
  dsimp only [Function.comp_def] at hd
  rw [fderiv_polyharmonicKernel_eq hℓ A, hd.fderiv]
  simp only [ContinuousLinearMap.comp_id, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, realInnerCLM,
    innerSL_apply_apply]
  rfl

/-- Vanishing of the second Fréchet derivative of `z ↦ polyharmonicKernel ℓ z A` at the center
$z = A$ for $\ell \ge 3$. -/
theorem fderiv_fderiv_polyharmonicKernel_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (A : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ polyharmonicKernel ℓ z A)) A = 0 := by
  have hd : HasFDerivAt (fun z : E ↦ polyharmonicDivR ℓ ‖z - A‖ • innerSL ℝ (z - A))
      (0 : E →L[ℝ] E →L[ℝ] ℝ) A := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [sub_self, norm_zero, polyharmonicDivR_zero hℓ, zero_smul, map_zero, sub_zero,
      zero_apply, add_sub_cancel_left]
    have h0 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (hasFDerivAt_polyharmonicDivR_norm_smul_innerSL_zero (E := E) hℓ))
    simpa [norm_zero, polyharmonicDivR_zero hℓ] using h0
  rw [fderiv_polyharmonicKernel_eq hℓ A, hd.fderiv]

/-- Explicit closed-form formula for `TauCeti.PDE.nonDivergenceOp c b ρ` applied to
`z ↦ polyharmonicKernel ℓ z A` at any point `P` (including `P = A`) for $\ell \ge 3$. -/
theorem nonDivergenceOp_polyharmonicKernel {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (P A : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P =
      polyharmonicSecondDiff ℓ ‖P - A‖ * ‖P - A‖⁻¹ ^ 2 *
          (∑ i, ∑ j, c P i j * (P - A) i * (P - A) j) +
        polyharmonicDivR ℓ ‖P - A‖ * (∑ i, c P i i + ⟪P - A, b P⟫_ℝ) +
        ρ P * polyharmonicKernel ℓ P A := by
  rw [TauCeti.PDE.nonDivergenceOp_apply, fderiv_polyharmonicKernel_apply hℓ P A (b P)]
  by_cases hPA : P = A
  · subst hPA
    simp [fderiv_fderiv_polyharmonicKernel_self hℓ, polyharmonicSecondDiff_zero hℓ,
      polyharmonicDivR_zero hℓ, polyharmonicKernel_self (by omega : 0 < ℓ)]
  · have h2 : ∀ i j : Fin d,
        fderiv ℝ (fderiv ℝ (fun z ↦ polyharmonicKernel ℓ z A)) P
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          polyharmonicSecondDiff ℓ ‖P - A‖ * ‖P - A‖⁻¹ ^ 2 * (P - A) i * (P - A) j +
            polyharmonicDivR ℓ ‖P - A‖ * (if i = j then 1 else 0) := by
      intro i j
      rw [fderiv_fderiv_polyharmonicKernel_apply hℓ hPA,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_left]
      simp [PiLp.single_apply]
    have hsum :
        ∑ i : Fin d, ∑ j : Fin d, c P i j *
            fderiv ℝ (fderiv ℝ (fun z ↦ polyharmonicKernel ℓ z A)) P
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          polyharmonicSecondDiff ℓ ‖P - A‖ * ‖P - A‖⁻¹ ^ 2 *
              (∑ i, ∑ j, c P i j * (P - A) i * (P - A) j) +
            polyharmonicDivR ℓ ‖P - A‖ * ∑ i, c P i i := by
      simp_rw [h2, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_ite, mul_comm]
    rw [hsum]
    ring

/-- Vanishing of `TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A)` at the
center $P = A$ for $\ell \ge 3$. -/
theorem nonDivergenceOp_polyharmonicKernel_self {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) A = 0 := by
  rw [nonDivergenceOp_polyharmonicKernel hℓ]
  simp [polyharmonicSecondDiff_zero hℓ, polyharmonicDivR_zero hℓ,
    polyharmonicKernel_self (by omega : 0 < ℓ)]

/-! ### 3. Real-Analyticity Off the Center -/

private lemma analyticAt_sqrt_of_pos {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  have h0 : AnalyticAt ℝ (fun u : ℝ ↦ (1 + u) ^ (1 / 2 : ℝ)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hlin : AnalyticAt ℝ (fun t : ℝ ↦ (t - c) / c) c :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hc.ne'
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt c * (1 + (t - c) / c) ^ (1 / 2 : ℝ)) c :=
    analyticAt_const.mul (h0.comp_of_eq hlin (by simp))
  refine hcomp.congr ?_
  filter_upwards [Ioi_mem_nhds hc] with t ht
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc.le]
  congr 1
  field_simp [hc.ne']
  ring

/-- The Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin d)` is real-analytic at every nonzero
vector `v ≠ 0`. -/
theorem analyticAt_norm_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) v := by
  have hsq : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (x i) ^ 2) v := by
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt v).pow 2
  have hpos : 0 < ∑ i : Fin d, (v i) ^ 2 := by
    have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    exact pow_pos (norm_pos_iff.mpr hv) 2
  have hcomp : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (∑ i : Fin d, (x i) ^ 2)) v :=
    (analyticAt_sqrt_of_pos hpos).comp
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (x i) ^ 2) hsq
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

private lemma analyticAt_polyharmonicDivR {ℓ : ℕ} {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℝ (polyharmonicDivR ℓ) r := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [show polyharmonicDivR ℓ = fun t : ℝ ↦ t ^ (ℓ - 2) * ((ℓ : ℝ) * Real.log t + 1) from
      funext (polyharmonicDivR_of_even hev)]
    exact (analyticAt_id.pow (ℓ - 2)).mul
      ((analyticAt_const.mul (analyticAt_log hr)).add analyticAt_const)
  · rw [show polyharmonicDivR ℓ = fun t : ℝ ↦ (ℓ : ℝ) * t ^ (ℓ - 2) from
      funext (polyharmonicDivR_of_odd hodd)]
    exact analyticAt_const.mul (analyticAt_id.pow (ℓ - 2))

private lemma analyticAt_polyharmonicSecondDiff {ℓ : ℕ} {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℝ (polyharmonicSecondDiff ℓ) r := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [show polyharmonicSecondDiff ℓ =
        fun t : ℝ ↦ t ^ (ℓ - 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * Real.log t + 2 * (ℓ : ℝ) - 2) from
      funext (polyharmonicSecondDiff_of_even hev)]
    exact (analyticAt_id.pow (ℓ - 2)).mul
      (((analyticAt_const.mul (analyticAt_log hr)).add analyticAt_const).sub analyticAt_const)
  · rw [show polyharmonicSecondDiff ℓ = fun t : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) - 2) * t ^ (ℓ - 2) from
      funext (polyharmonicSecondDiff_of_odd hodd)]
    exact analyticAt_const.mul (analyticAt_id.pow (ℓ - 2))

private lemma analyticAt_polyharmonicProfile_of_pos {ℓ : ℕ} {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℝ (polyharmonicProfile ℓ) r := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [show polyharmonicProfile ℓ = fun t : ℝ ↦ t ^ ℓ * Real.log t from
      funext (polyharmonicProfile_of_even hev)]
    exact (analyticAt_id.pow ℓ).mul (analyticAt_log hr)
  · rw [show polyharmonicProfile ℓ = fun t : ℝ ↦ t ^ ℓ from
      funext (polyharmonicProfile_of_odd hodd)]
    exact analyticAt_id.pow ℓ

/-- Real-analyticity of `A ↦ polyharmonicKernel ℓ P A` away from the center `P`. -/
theorem analyticOnNhd_polyharmonicKernel_center (d ℓ : ℕ) (P : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun A ↦ polyharmonicKernel ℓ P A) {P}ᶜ := by
  intro A hA
  have hPA : P - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
  have hnorm_an : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖) A :=
    (analyticAt_norm_of_ne_zero hPA).comp (f := fun B : EuclideanSpace ℝ (Fin d) ↦ P - B)
      (analyticAt_const.sub analyticAt_id)
  exact (analyticAt_polyharmonicProfile_of_pos (norm_pos_iff.mpr hPA)).comp
    (f := fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖) hnorm_an

/-- Real-analyticity of the directional derivative
`A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ` away from the center `Q` for
$\ell \ge 3$. -/
theorem analyticOnNhd_normalDeriv_polyharmonicKernel_center {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (Q ν : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ) {Q}ᶜ := by
  have hfun : (fun A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ) =
      fun A ↦ polyharmonicDivR ℓ ‖Q - A‖ * ⟪ν, Q - A⟫_ℝ := by
    ext A
    rw [gradient_polyharmonicKernel hℓ Q A, real_inner_smul_left, real_inner_comm]
  rw [hfun]
  intro A hA
  have hQA : Q - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
  have hsub : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ Q - B) A :=
    analyticAt_const.sub analyticAt_id
  have hnorm_an : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ ‖Q - B‖) A :=
    (analyticAt_norm_of_ne_zero hQA).comp (f := fun B : EuclideanSpace ℝ (Fin d) ↦ Q - B) hsub
  have hdivR : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ polyharmonicDivR ℓ ‖Q - B‖) A :=
    (analyticAt_polyharmonicDivR (norm_pos_iff.mpr hQA)).comp
      (f := fun B : EuclideanSpace ℝ (Fin d) ↦ ‖Q - B‖) hnorm_an
  have hlin : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ ⟪ν, Q - B⟫_ℝ) A :=
    ((innerSL ℝ ν).analyticAt (Q - A)).comp (f := fun B : EuclideanSpace ℝ (Fin d) ↦ Q - B) hsub
  exact hdivR.mul hlin

/-- Real-analyticity of `A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P`
away from the center `P` for $\ell \ge 3$, without any regularity assumptions on `c`, `b`, `ρ`. -/
theorem analyticOnNhd_nonDivergenceOp_polyharmonicKernel_center {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ
      (fun A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P) {P}ᶜ := by
  have hfun :
      (fun A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P) =
        fun A ↦
          polyharmonicSecondDiff ℓ ‖P - A‖ * ‖P - A‖⁻¹ ^ 2 *
              (∑ i, ∑ j, c P i j * (P - A) i * (P - A) j) +
            polyharmonicDivR ℓ ‖P - A‖ * (∑ i, c P i i + ⟪b P, P - A⟫_ℝ) +
            ρ P * polyharmonicKernel ℓ P A := by
    ext A
    rw [nonDivergenceOp_polyharmonicKernel hℓ, real_inner_comm _ (b P)]
  rw [hfun]
  intro A hA
  have hPA : P - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
  have hpos : 0 < ‖P - A‖ := norm_pos_iff.mpr hPA
  have hsub : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ P - B) A :=
    analyticAt_const.sub analyticAt_id
  have hnorm_an : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖) A :=
    (analyticAt_norm_of_ne_zero hPA).comp (f := fun B : EuclideanSpace ℝ (Fin d) ↦ P - B) hsub
  have h2_an : AnalyticAt ℝ
      (fun B : EuclideanSpace ℝ (Fin d) ↦ polyharmonicSecondDiff ℓ ‖P - B‖) A :=
    (analyticAt_polyharmonicSecondDiff hpos).comp
      (f := fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖) hnorm_an
  have hinv_an : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖⁻¹ ^ 2) A :=
    (hnorm_an.inv hpos.ne').pow 2
  have hcoord_an : ∀ i : Fin d, AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ (P - B) i) A :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt (P - A)).comp
      (f := fun B : EuclideanSpace ℝ (Fin d) ↦ P - B) hsub
  have hquad_an : AnalyticAt ℝ
      (fun B : EuclideanSpace ℝ (Fin d) ↦ ∑ i, ∑ j, c P i j * (P - B) i * (P - B) j) A :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        (analyticAt_const.mul (hcoord_an i)).mul (hcoord_an j)
  have hdivR_an : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ polyharmonicDivR ℓ ‖P - B‖) A :=
    (analyticAt_polyharmonicDivR hpos).comp
      (f := fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖) hnorm_an
  have hb_an : AnalyticAt ℝ
      (fun B : EuclideanSpace ℝ (Fin d) ↦ ∑ i, c P i i + ⟪b P, P - B⟫_ℝ) A :=
    analyticAt_const.add
      (((innerSL ℝ (b P)).analyticAt (P - A)).comp
        (f := fun B : EuclideanSpace ℝ (Fin d) ↦ P - B) hsub)
  have hk_an : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ polyharmonicKernel ℓ P B) A :=
    analyticOnNhd_polyharmonicKernel_center d ℓ P A hA
  have hρk : AnalyticAt ℝ (fun B : EuclideanSpace ℝ (Fin d) ↦ ρ P * polyharmonicKernel ℓ P B) A :=
    analyticAt_const.mul hk_an
  have hsum1 : AnalyticAt ℝ
      (fun B : EuclideanSpace ℝ (Fin d) ↦
        polyharmonicSecondDiff ℓ ‖P - B‖ * ‖P - B‖⁻¹ ^ 2 *
          (∑ i, ∑ j, c P i j * (P - B) i * (P - B) j)) A :=
    (h2_an.mul hinv_an).mul hquad_an
  have hsum2 : AnalyticAt ℝ
      (fun B : EuclideanSpace ℝ (Fin d) ↦
        polyharmonicDivR ℓ ‖P - B‖ * (∑ i, c P i i + ⟪b P, P - B⟫_ℝ)) A :=
    hdivR_an.mul hb_an
  exact (hsum1.add hsum2).add hρk

/-! ### 4. Elementary Non-Analyticity at the Center -/

private lemma not_analyticAt_zero_of_odd_slice {g p : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hp : AnalyticAt ℝ p 0) (hpos : g =ᶠ[𝓝[>] 0] p) (hneg : g =ᶠ[𝓝[<] 0] -p)
    (hnonzero : ∃ᶠ t in 𝓝[>] 0, p t ≠ 0) : False := by
  have hfreq_pos : ∃ᶠ t in 𝓝[≠] 0, g t = p t :=
    hpos.frequently.filter_mono (nhdsGT_le_nhdsNE 0)
  have hev_pos : g =ᶠ[𝓝 0] p := (hg.frequently_eq_iff_eventually_eq hp).mp hfreq_pos
  have hfreq_neg : ∃ᶠ t in 𝓝[≠] 0, g t = -p t :=
    hneg.frequently.filter_mono (nhdsLT_le_nhdsNE 0)
  have hev_neg : g =ᶠ[𝓝 0] -p := (hg.frequently_eq_iff_eventually_eq hp.neg).mp hfreq_neg
  have hp_zero : p =ᶠ[𝓝 0] 0 := by
    filter_upwards [hev_pos, hev_neg] with t ht1 ht2
    simp only [Pi.neg_apply] at ht2
    simp only [Pi.zero_apply]
    linarith
  have hfalse : ∀ᶠ t in 𝓝[>] 0, p t = 0 := hp_zero.filter_mono nhdsWithin_le_nhds
  exact hnonzero (hfalse.mono fun t ht ↦ not_not.mpr ht)

private lemma not_analyticAt_zero_of_even_log_slice {g A B : ℝ → ℝ} {m : ℕ}
    {a₀ b₀ : ℝ} (hg : AnalyticAt ℝ g 0) (hA : Tendsto A (𝓝[>] 0) (𝓝 a₀)) (ha₀ : a₀ ≠ 0)
    (hB : Tendsto B (𝓝[>] 0) (𝓝 b₀))
    (heq : ∀ᶠ t in 𝓝[>] 0, g t = t ^ m * (A t * Real.log t + B t)) : False := by
  have hdiv_tend : Tendsto (fun t : ℝ ↦ |g t / t ^ m|) (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun t : ℝ ↦ |A t * Real.log t + B t|) (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun t : ℝ ↦ |A t * Real.log t|) (𝓝[>] 0) atTop := by
        have habs : Tendsto (fun t : ℝ ↦ |A t| * |Real.log t|) (𝓝[>] 0) atTop :=
          Tendsto.pos_mul_atTop (abs_pos.mpr ha₀) hA.abs
            (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
        exact habs.congr fun t ↦ (abs_mul _ _).symm
      rw [Filter.tendsto_atTop] at hmul ⊢
      intro C
      have hB_ev : ∀ᶠ t in 𝓝[>] 0, |B t| ≤ |b₀| + 1 := by
        filter_upwards [Metric.tendsto_nhds.mp hB.abs 1 zero_lt_one] with t ht
        rw [Real.dist_eq, abs_lt] at ht
        linarith
      filter_upwards [hB_ev, hmul (C + |b₀| + 1)] with t ht1 ht2
      have htri : |A t * Real.log t| - |B t| ≤ |A t * Real.log t + B t| := by
        have := abs_sub_abs_le_abs_sub (A t * Real.log t) (-B t)
        simpa [sub_neg_eq_add, abs_neg] using this
      linarith
    refine hlog.congr' ?_
    filter_upwards [heq, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have htm : t ^ m ≠ 0 := (pow_pos htpos m).ne'
    rw [ht, mul_div_cancel_left₀ _ htm]
  have hzero : ¬ ∀ᶠ t in 𝓝 0, g t = 0 := by
    intro h0
    have h0' : ∀ᶠ t in 𝓝[>] 0, |g t / t ^ m| = 0 := by
      filter_upwards [h0.filter_mono nhdsWithin_le_nhds] with t ht
      simp [ht]
    obtain ⟨t, ht0, ht1⟩ :=
      (h0'.and (hdiv_tend.eventually (Ici_mem_atTop (1 : ℝ)))).exists
    change (1 : ℝ) ≤ |g t / t ^ m| at ht1
    linarith
  obtain ⟨h, hh_an, _, hgh⟩ := hg.analyticOrderAt_ne_top.mp (analyticOrderAt_eq_top.not.mpr hzero)
  set n := analyticOrderNatAt g 0
  rcases lt_or_ge n m with hlt | hge
  · have ht_ev : ∀ᶠ t in 𝓝[>] 0, t ^ (m - n) * (A t * Real.log t + B t) = h t := by
      filter_upwards [heq, hgh.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t h1 h2 (htpos : 0 < t)
      have htn : t ^ n ≠ 0 := (pow_pos htpos n).ne'
      have hpow : t ^ m = t ^ n * t ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [h1, hpow, mul_assoc, sub_zero, smul_eq_mul] at h2
      exact mul_left_cancel₀ htn h2
    have hlim0 : Tendsto (fun t : ℝ ↦ t ^ (m - n) * (A t * Real.log t + B t)) (𝓝[>] 0) (𝓝 0) := by
      have hk : 1 ≤ m - n := by omega
      have hpow_log : Tendsto (fun t : ℝ ↦ t ^ (m - n) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
        have h1 : (fun t : ℝ ↦ t ^ (m - n) * Real.log t) =
            fun t : ℝ ↦ t ^ (m - n - 1) * (t * Real.log t) := by
          ext t
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
        rw [h1]
        have hmul_lim : Tendsto (fun t : ℝ ↦ t ^ (m - n - 1) * (t * Real.log t))
            (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (m - n - 1) * ((0 : ℝ) * Real.log (0 : ℝ)))) :=
          ((continuous_pow (m - n - 1)).continuousAt.tendsto (x := (0 : ℝ))).mul
            Real.continuous_mul_log.continuousAt.tendsto
        have h0' : (0 : ℝ) ^ (m - n - 1) * ((0 : ℝ) * Real.log (0 : ℝ)) = 0 := by simp
        rw [h0'] at hmul_lim
        exact hmul_lim.mono_left nhdsWithin_le_nhds
      have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (m - n)) (𝓝[>] 0) (𝓝 0) := by
        have hlim := (continuous_pow (m - n)).continuousAt.tendsto (x := (0 : ℝ))
        have h0' : (0 : ℝ) ^ (m - n) = 0 := zero_pow (by omega)
        rw [h0'] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      have hsum : (fun t : ℝ ↦ t ^ (m - n) * (A t * Real.log t + B t)) =
          fun t : ℝ ↦ A t * (t ^ (m - n) * Real.log t) + t ^ (m - n) * B t := by
        ext t; ring
      rw [hsum]
      simpa using (hA.mul hpow_log).add (hpow0.mul hB)
    have hh_lim : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) :=
      hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hh0 : h 0 = 0 := tendsto_nhds_unique hh_lim (hlim0.congr' ht_ev)
    contradiction
  · have hbound_lim : Tendsto (fun t : ℝ ↦ |g t / t ^ m|) (𝓝[>] 0)
        (𝓝 (|0 ^ (n - m) * h 0|)) := by
      have hev_div :
          (fun t : ℝ ↦ |g t / t ^ m|) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ |t ^ (n - m) * h t| := by
        filter_upwards [hgh.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with t ht (htpos : 0 < t)
        have htm : t ^ m ≠ 0 := (pow_pos htpos m).ne'
        have hpow : t ^ n = t ^ m * t ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hge]
        rw [ht, sub_zero, smul_eq_mul, hpow, mul_assoc, mul_div_cancel_left₀ _ htm]
      refine Tendsto.congr' hev_div.symm ?_
      have hpow_t : Tendsto (fun t : ℝ ↦ t ^ (n - m)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (n - m))) :=
        (continuous_pow (n - m)).continuousAt.tendsto
      exact (hpow_t.mul hh_an.continuousAt.tendsto).abs.mono_left nhdsWithin_le_nhds
    have hfalse := not_tendsto_nhds_of_tendsto_atTop hdiv_tend (|0 ^ (n - m) * h 0|)
    exact hfalse hbound_lim

/-- Non-analyticity of `A ↦ polyharmonicKernel ℓ Q A` at the center `Q` for $d \ge 1$ and every
$\ell \in \mathbb{N}$. -/
theorem not_analyticAt_polyharmonicKernel_center {d ℓ : ℕ} (hd : 0 < d)
    (Q : EuclideanSpace ℝ (Fin d)) :
    ¬ AnalyticAt ℝ (fun A ↦ polyharmonicKernel ℓ Q A) Q := by
  intro han
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let g : ℝ → ℝ := fun t ↦ polyharmonicKernel ℓ Q (Q - t • e)
  have hg_an : AnalyticAt ℝ g 0 := by
    have hline : AnalyticAt ℝ (fun t : ℝ ↦ Q - t • e) 0 :=
      analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    exact han.comp_of_eq hline (by simp)
  have hg_eq : ∀ t : ℝ, g t = polyharmonicProfile ℓ |t| := fun t ↦ by
    simp only [g, polyharmonicKernel_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs, he_norm,
      mul_one]
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have hpos : ∀ᶠ t in 𝓝[>] 0, g t = t ^ ℓ * ((1 : ℝ) * Real.log t + 0) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hg_eq, abs_of_pos ht, polyharmonicProfile_of_even hev]
      ring
    exact not_analyticAt_zero_of_even_log_slice hg_an tendsto_const_nhds one_ne_zero
      tendsto_const_nhds hpos
  · have hpos : g =ᶠ[𝓝[>] 0] fun t : ℝ ↦ t ^ ℓ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hg_eq, abs_of_pos ht, polyharmonicProfile_of_odd hodd]
    have hneg : g =ᶠ[𝓝[<] 0] -(fun t : ℝ ↦ t ^ ℓ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [hg_eq, abs_of_neg ht, polyharmonicProfile_of_odd hodd, Pi.neg_apply,
        show -t = (-1 : ℝ) * t by ring, mul_pow, hodd.neg_one_pow]
      ring
    have hnz : ∃ᶠ t in 𝓝[>] 0, (fun s : ℝ ↦ s ^ ℓ) t ≠ 0 := by
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (pow_pos ht ℓ).ne'
    exact not_analyticAt_zero_of_odd_slice hg_an (analyticAt_id.pow ℓ) hpos hneg hnz

/-- Non-analyticity of the normal derivative
`A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ` at the center `Q` for $\ell \ge 3$ and
$\nu \ne 0$. -/
theorem not_analyticAt_normalDeriv_polyharmonicKernel_center {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {Q ν : EuclideanSpace ℝ (Fin d)} (hν : ν ≠ 0) :
    ¬ AnalyticAt ℝ (fun A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ) Q := by
  intro han
  let g : ℝ → ℝ := fun t ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z (Q - t • ν)) Q, ν⟫_ℝ
  have hg_an : AnalyticAt ℝ g 0 := by
    have hline : AnalyticAt ℝ (fun t : ℝ ↦ Q - t • ν) 0 :=
      analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    exact han.comp_of_eq hline (by simp)
  have hνpos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hg_eq : ∀ t : ℝ, g t = polyharmonicDivR ℓ (|t| * ‖ν‖) * (t * ‖ν‖ ^ 2) := fun t ↦ by
    simp only [g, gradient_polyharmonicKernel hℓ, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have hpos : ∀ᶠ t in 𝓝[>] 0,
        g t = t ^ (ℓ - 1) *
          (((ℓ : ℝ) * ‖ν‖ ^ ℓ) * Real.log t + ‖ν‖ ^ ℓ * ((ℓ : ℝ) * Real.log ‖ν‖ + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hg_eq, abs_of_pos ht, polyharmonicDivR_of_even hev, mul_pow,
        Real.log_mul ht.ne' hνpos.ne']
      have hpow : t ^ (ℓ - 2) * t = t ^ (ℓ - 1) := by
        rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
      have hpowν : ‖ν‖ ^ (ℓ - 2) * ‖ν‖ ^ 2 = ‖ν‖ ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc
        t ^ (ℓ - 2) * ‖ν‖ ^ (ℓ - 2) * ((ℓ : ℝ) * (Real.log t + Real.log ‖ν‖) + 1) *
            (t * ‖ν‖ ^ 2)
            = (t ^ (ℓ - 2) * t) * (‖ν‖ ^ (ℓ - 2) * ‖ν‖ ^ 2) *
                ((ℓ : ℝ) * Real.log t + ((ℓ : ℝ) * Real.log ‖ν‖ + 1)) := by ring
        _ = t ^ (ℓ - 1) * (((ℓ : ℝ) * ‖ν‖ ^ ℓ) * Real.log t +
              ‖ν‖ ^ ℓ * ((ℓ : ℝ) * Real.log ‖ν‖ + 1)) := by rw [hpow, hpowν]; ring
    have ha0 : (ℓ : ℝ) * ‖ν‖ ^ ℓ ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hνpos.ne')
    exact not_analyticAt_zero_of_even_log_slice hg_an tendsto_const_nhds ha0
      tendsto_const_nhds hpos
  · let p : ℝ → ℝ := fun t ↦ (ℓ : ℝ) * ‖ν‖ ^ ℓ * t ^ (ℓ - 1)
    have hp_an : AnalyticAt ℝ p 0 := analyticAt_const.mul (analyticAt_id.pow (ℓ - 1))
    have hpow_t : ∀ t : ℝ, t ^ (ℓ - 2) * t = t ^ (ℓ - 1) := fun t ↦ by
      rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    have hpow_ν : ‖ν‖ ^ (ℓ - 2) * ‖ν‖ ^ 2 = ‖ν‖ ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpos : g =ᶠ[𝓝[>] 0] p := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hg_eq, abs_of_pos ht, polyharmonicDivR_of_odd hodd, mul_pow]
      calc
        (ℓ : ℝ) * (t ^ (ℓ - 2) * ‖ν‖ ^ (ℓ - 2)) * (t * ‖ν‖ ^ 2)
            = (ℓ : ℝ) * (‖ν‖ ^ (ℓ - 2) * ‖ν‖ ^ 2) * (t ^ (ℓ - 2) * t) := by ring
        _ = p t := by rw [hpow_t, hpow_ν]
    have hneg : g =ᶠ[𝓝[<] 0] -p := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [hg_eq, abs_of_neg ht, polyharmonicDivR_of_odd hodd, mul_pow, Pi.neg_apply]
      have hneg_pow : (-t) ^ (ℓ - 2) = -(t ^ (ℓ - 2)) := by
        have hodd2 : Odd (ℓ - 2) := by
          rcases hodd with ⟨k, rfl⟩
          exact ⟨k - 1, by omega⟩
        rw [show (-t) = (-1 : ℝ) * t by ring, mul_pow, hodd2.neg_one_pow]
        ring
      rw [hneg_pow]
      calc
        (ℓ : ℝ) * (-(t ^ (ℓ - 2)) * ‖ν‖ ^ (ℓ - 2)) * (t * ‖ν‖ ^ 2)
            = -((ℓ : ℝ) * (‖ν‖ ^ (ℓ - 2) * ‖ν‖ ^ 2) * (t ^ (ℓ - 2) * t)) := by ring
        _ = -p t := by rw [hpow_t, hpow_ν]
    have hnz : ∃ᶠ t in 𝓝[>] 0, p t ≠ 0 := by
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (pow_ne_zero _ hνpos.ne')) (pow_pos ht _).ne'
    exact not_analyticAt_zero_of_odd_slice hg_an hp_an hpos hneg hnz

private lemma trace_add_mul_diag_ne_zero_of_elliptic {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 → (∑ i, ∑ j, M i j * ξ i * ξ j) ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    (∑ i, M i i) + c * M ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
  let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ∑ i, ∑ j, M i j * ξ i * ξ j
  have hQ_cont : Continuous Q := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  have hconn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have hQ_ne : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Q ξ ≠ 0 := by
    intro ξ hξ
    refine hM ξ ?_
    intro h0
    simp [h0] at hξ
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have he_mem : ∀ i : Fin d, e i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun i ↦ by
    simp [e, PiLp.norm_single]
  have hQe : ∀ i : Fin d, Q (e i) = M i i := fun i ↦ by
    simp only [Q, e, PiLp.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro j _ hj; simp [hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hconst_sign : ∀ i : Fin d, 0 < Q (e ⟨0, by omega⟩) → 0 < Q (e i) := by
    intro i hpos
    by_contra hle
    have hneg : Q (e i) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hQ_ne (e i) (he_mem i))
    have h0_mem : (0 : ℝ) ∈ Q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      have hconn_im : IsPreconnected (Q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        hconn.isPreconnected.image Q hQ_cont.continuousOn
      have hIcc : Icc (Q (e i)) (Q (e ⟨0, by omega⟩)) ⊆
          Q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        hconn_im.Icc_subset (mem_image_of_mem Q (he_mem i))
          (mem_image_of_mem Q (he_mem ⟨0, by omega⟩))
      exact hIcc ⟨hneg.le, hpos.le⟩
    obtain ⟨ξ, hξ, hQ0⟩ := h0_mem
    exact hQ_ne ξ hξ hQ0
  have hconst_sign_neg : ∀ i : Fin d, Q (e ⟨0, by omega⟩) < 0 → Q (e i) < 0 := by
    intro i hneg
    by_contra hge
    have hpos : 0 < Q (e i) := lt_of_le_of_ne (not_lt.mp hge) (hQ_ne (e i) (he_mem i)).symm
    have h0_mem : (0 : ℝ) ∈ Q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      have hconn_im : IsPreconnected (Q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        hconn.isPreconnected.image Q hQ_cont.continuousOn
      have hIcc : Icc (Q (e ⟨0, by omega⟩)) (Q (e i)) ⊆
          Q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        hconn_im.Icc_subset (mem_image_of_mem Q (he_mem ⟨0, by omega⟩))
          (mem_image_of_mem Q (he_mem i))
      exact hIcc ⟨hneg.le, hpos.le⟩
    obtain ⟨ξ, hξ, hQ0⟩ := h0_mem
    exact hQ_ne ξ hξ hQ0
  rcases lt_trichotomy (Q (e ⟨0, by omega⟩)) 0 with hneg | h0 | hpos
  · have hall : ∀ i : Fin d, M i i < 0 := fun i ↦ by rw [← hQe]; exact hconst_sign_neg i hneg
    have htr : ∑ i : Fin d, M i i < 0 :=
      Finset.sum_neg (fun i _ ↦ hall i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hcm : c * M ⟨0, by omega⟩ ⟨0, by omega⟩ < 0 :=
      mul_neg_of_pos_of_neg hc (hall ⟨0, by omega⟩)
    linarith
  · exact (hQ_ne _ (he_mem ⟨0, by omega⟩) h0).elim
  · have hall : ∀ i : Fin d, 0 < M i i := fun i ↦ by rw [← hQe]; exact hconst_sign i hpos
    have htr : 0 < ∑ i : Fin d, M i i :=
      Finset.sum_pos (fun i _ ↦ hall i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hcm : 0 < c * M ⟨0, by omega⟩ ⟨0, by omega⟩ :=
      mul_pos hc (hall ⟨0, by omega⟩)
    linarith

/-- Non-analyticity of
`A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P` at the center `P`
for $d \ge 2$, $\ell \ge 3$, and elliptic principal matrix `c P` (under standard Lean axioms). -/
theorem not_analyticAt_nonDivergenceOp_polyharmonicKernel_center {d ℓ : ℕ} (hd : 2 ≤ d)
    (hℓ : 3 ≤ ℓ) (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d))
    (hc : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 → (∑ i, ∑ j, c P i j * ξ i * ξ j) ≠ 0) :
    ¬ AnalyticAt ℝ
      (fun A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P) P := by
  intro han
  let i₀ : Fin d := ⟨0, by omega⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let g : ℝ → ℝ := fun t ↦
    TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z (P - t • e)) P
  have hg_an : AnalyticAt ℝ g 0 := by
    have hline : AnalyticAt ℝ (fun t : ℝ ↦ P - t • e) 0 :=
      analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    exact han.comp_of_eq hline (by simp)
  let c₀ : ℝ := c P i₀ i₀
  let T₀ : ℝ := ∑ i : Fin d, c P i i
  let b₀ : ℝ := b P i₀
  let ρ₀ : ℝ := ρ P
  have hsum_quad : ∀ t : ℝ, ∑ i, ∑ j, c P i j * (t • e) i * (t • e) j = c₀ * t ^ 2 := fun t ↦ by
    simp only [e, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, c₀]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₀]
      · simp; ring
      · intro j _ hj; simp [hj]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    · intro i _ hi; simp [hi]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  have hinner_b : ∀ t : ℝ, ⟪t • e, b P⟫_ℝ = b₀ * t := fun t ↦ by
    rw [real_inner_smul_left]
    simp [e, EuclideanSpace.inner_single_left, b₀, mul_comm]
  have hg_eq : ∀ t : ℝ, t ≠ 0 →
      g t = polyharmonicSecondDiff ℓ |t| * c₀ +
        polyharmonicDivR ℓ |t| * (T₀ + b₀ * t) + ρ₀ * polyharmonicProfile ℓ |t| := by
    intro t ht
    dsimp only [g]
    rw [nonDivergenceOp_polyharmonicKernel hℓ, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      he_norm, mul_one, hsum_quad, hinner_b, polyharmonicKernel_def, sub_sub_cancel, norm_smul,
      Real.norm_eq_abs, he_norm, mul_one]
    have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
    have hcancel : |t|⁻¹ ^ 2 * (c₀ * t ^ 2) = c₀ := by
      rw [inv_pow, ← sq_abs t]
      field_simp [ht0]
    calc
      polyharmonicSecondDiff ℓ |t| * |t|⁻¹ ^ 2 * (c₀ * t ^ 2) +
          polyharmonicDivR ℓ |t| * (T₀ + b₀ * t) + ρ₀ * polyharmonicProfile ℓ |t|
          = polyharmonicSecondDiff ℓ |t| * (|t|⁻¹ ^ 2 * (c₀ * t ^ 2)) +
              polyharmonicDivR ℓ |t| * (T₀ + b₀ * t) + ρ₀ * polyharmonicProfile ℓ |t| := by ring
      _ = polyharmonicSecondDiff ℓ |t| * c₀ +
            polyharmonicDivR ℓ |t| * (T₀ + b₀ * t) + ρ₀ * polyharmonicProfile ℓ |t| := by
          rw [hcancel]
  have hc_pos : 0 < ((ℓ : ℝ) - 2) := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hlead_ne : T₀ + ((ℓ : ℝ) - 2) * c₀ ≠ 0 :=
    trace_add_mul_diag_ne_zero_of_elliptic hd hc hc_pos
  rcases Nat.even_or_odd ℓ with hev | hodd
  · let A : ℝ → ℝ := fun t ↦
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) * c₀ + (ℓ : ℝ) * (T₀ + b₀ * t) + ρ₀ * t ^ 2
    let B : ℝ → ℝ := fun t ↦
      (2 * (ℓ : ℝ) - 2) * c₀ + (T₀ + b₀ * t)
    have hpos : ∀ᶠ t in 𝓝[>] 0, g t = t ^ (ℓ - 2) * (A t * Real.log t + B t) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hg_eq t ht.ne', abs_of_pos ht, polyharmonicSecondDiff_of_even hev,
        polyharmonicDivR_of_even hev, polyharmonicProfile_of_even hev]
      have hpow : t ^ ℓ = t ^ (ℓ - 2) * t ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      simp only [A, B]
      ring
    have hA_tend : Tendsto A (𝓝[>] 0) (𝓝 ((ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀))) := by
      have hev_a : A 0 = (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) := by simp [A]; ring
      rw [← hev_a]
      exact (by unfold A; fun_prop : Continuous A).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 ((2 * (ℓ : ℝ) - 2) * c₀ + T₀)) := by
      have hev_b : B 0 = (2 * (ℓ : ℝ) - 2) * c₀ + T₀ := by simp [B]
      rw [← hev_b]
      exact (by unfold B; fun_prop : Continuous B).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have ha₀ : (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlead_ne
    exact not_analyticAt_zero_of_even_log_slice hg_an hA_tend ha₀ hB_tend hpos
  · let p : ℝ → ℝ := fun t ↦
      (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) * t ^ (ℓ - 2) +
        (ℓ : ℝ) * b₀ * t ^ (ℓ - 1) + ρ₀ * t ^ ℓ
    have hp_an : AnalyticAt ℝ p 0 := by
      unfold p
      exact ((analyticAt_const.mul (analyticAt_id.pow (ℓ - 2))).add
        (analyticAt_const.mul (analyticAt_id.pow (ℓ - 1)))).add
        (analyticAt_const.mul (analyticAt_id.pow ℓ))
    have hpow1 : ∀ t : ℝ, t ^ (ℓ - 2) * t = t ^ (ℓ - 1) := fun t ↦ by
      rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    have hpos : g =ᶠ[𝓝[>] 0] p := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hg_eq t ht.ne', abs_of_pos ht, polyharmonicSecondDiff_of_odd hodd,
        polyharmonicDivR_of_odd hodd, polyharmonicProfile_of_odd hodd]
      calc
        (ℓ : ℝ) * ((ℓ : ℝ) - 2) * t ^ (ℓ - 2) * c₀ +
            (ℓ : ℝ) * t ^ (ℓ - 2) * (T₀ + b₀ * t) + ρ₀ * t ^ ℓ
            = (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) * t ^ (ℓ - 2) +
                (ℓ : ℝ) * b₀ * (t ^ (ℓ - 2) * t) + ρ₀ * t ^ ℓ := by ring
        _ = p t := by rw [hpow1]
    have hneg : g =ᶠ[𝓝[<] 0] -p := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [hg_eq t ht.ne, abs_of_neg ht, polyharmonicSecondDiff_of_odd hodd,
        polyharmonicDivR_of_odd hodd, polyharmonicProfile_of_odd hodd, Pi.neg_apply]
      have hodd2 : Odd (ℓ - 2) := by
        rcases hodd with ⟨k, rfl⟩
        exact ⟨k - 1, by omega⟩
      have hpow_neg2 : (-t) ^ (ℓ - 2) = -(t ^ (ℓ - 2)) := by
        rw [show (-t) = (-1 : ℝ) * t by ring, mul_pow, hodd2.neg_one_pow]; ring
      have hpow_neg : (-t) ^ ℓ = -(t ^ ℓ) := by
        rw [show (-t) = (-1 : ℝ) * t by ring, mul_pow, hodd.neg_one_pow]; ring
      rw [hpow_neg2, hpow_neg]
      calc
        (ℓ : ℝ) * ((ℓ : ℝ) - 2) * -(t ^ (ℓ - 2)) * c₀ +
            (ℓ : ℝ) * -(t ^ (ℓ - 2)) * (T₀ + b₀ * t) + ρ₀ * -(t ^ ℓ)
            = -((ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) * t ^ (ℓ - 2) +
                (ℓ : ℝ) * b₀ * (t ^ (ℓ - 2) * t) + ρ₀ * t ^ ℓ) := by ring
        _ = -p t := by rw [hpow1]
    have hnz : ∃ᶠ t in 𝓝[>] 0, p t ≠ 0 := by
      have ha₀ : (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlead_ne
      have htend : Tendsto (fun t : ℝ ↦ p t / t ^ (ℓ - 2)) (𝓝[>] 0)
          (𝓝 ((ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀))) := by
        have hform : (fun t : ℝ ↦ p t / t ^ (ℓ - 2)) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦
              (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) + (ℓ : ℝ) * b₀ * t + ρ₀ * t ^ 2 := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have htn : t ^ (ℓ - 2) ≠ 0 := (pow_pos ht _).ne'
          have hpow1' : t ^ (ℓ - 1) = t ^ (ℓ - 2) * t := (hpow1 t).symm
          have hpow2' : t ^ ℓ = t ^ (ℓ - 2) * t ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          simp only [p, hpow1', hpow2']
          field_simp [htn]
        refine Tendsto.congr' hform.symm ?_
        have hlim0 :
            ((ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) + (ℓ : ℝ) * b₀ * (0 : ℝ) +
              ρ₀ * (0 : ℝ) ^ 2) =
            (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) := by ring
        have hcont : Continuous fun t : ℝ ↦
            (ℓ : ℝ) * (T₀ + ((ℓ : ℝ) - 2) * c₀) + (ℓ : ℝ) * b₀ * t + ρ₀ * t ^ 2 := by fun_prop
        have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto
        rw [hlim0] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      refine Eventually.frequently ?_
      filter_upwards [htend.eventually_ne ha₀, self_mem_nhdsWithin] with t hdiv (ht : 0 < t) hp0
      exact hdiv (by simp [hp0])
    exact not_analyticAt_zero_of_odd_slice hg_an hp_an hpos hneg hnz

/-! ### 5. Kansa Linear Independence -/

/-- **General linear-independence criterion from isolated non-analyticity**: if each basis function
`f j : E → ℝ` is real-analytic away from a distinct center `center j` while failing to be
real-analytic at `center j`, then `f` is linearly independent over `ℝ`. -/
theorem linearIndependent_of_analyticOnNhd_compl_singleton_not_analyticAt
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → ℝ} {center : ι → E} (hinj : Function.Injective center)
    (h_an : ∀ j : ι, AnalyticOnNhd ℝ (f j) {center j}ᶜ)
    (h_not : ∀ j : ι, ¬ AnalyticAt ℝ (f j) (center j)) :
    LinearIndependent ℝ f := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  have hfi : f i = (-(c i)⁻¹) • ∑ j ∈ s.erase i, c j • f j := by
    have hsplit := Finset.add_sum_erase s (fun j ↦ c j • f j) hi
    rw [hc] at hsplit
    have hsmul : c i • f i = -∑ j ∈ s.erase i, c j • f j := eq_neg_of_add_eq_zero_left hsplit
    calc
      f i = (c i)⁻¹ • (c i • f i) := by rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
      _ = (c i)⁻¹ • (-∑ j ∈ s.erase i, c j • f j) := by rw [hsmul]
      _ = (-(c i)⁻¹) • ∑ j ∈ s.erase i, c j • f j := by simp [smul_neg]
  have hsum_an : AnalyticAt ℝ (fun A ↦ ∑ j ∈ s.erase i, c j * f j A) (center i) := by
    refine Finset.analyticAt_fun_sum (s.erase i) fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : center i ≠ center j := fun heq ↦ hji (hinj heq.symm)
    exact analyticAt_const.mul (h_an j (center i) hne)
  have hfi_an : AnalyticAt ℝ (f i) (center i) := by
    have hfun : f i = fun A ↦ (-(c i)⁻¹) * ∑ j ∈ s.erase i, c j * f j A := by
      ext A
      have := congrFun hfi A
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hfun]
    exact analyticAt_const.mul hsum_an
  exact h_not i hfi_an

/-- **Domain-restricted linear-independence criterion from isolated non-analyticity**: if each
`center j` lies in an open set `Ω ⊆ E`, `f j` is real-analytic on `{center j}ᶜ` and not
real-analytic at `center j`, then the restrictions `Ω.domRestrict (f j)` are linearly independent
over `ℝ`. -/
theorem linearIndependent_restrict_of_analyticOnNhd_compl_singleton_not_analyticAt
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {f : ι → E → ℝ} {center : ι → E} (hinj : Function.Injective center)
    (hmem : ∀ j : ι, center j ∈ Ω)
    (h_an : ∀ j : ι, AnalyticOnNhd ℝ (f j) {center j}ᶜ)
    (h_not : ∀ j : ι, ¬ AnalyticAt ℝ (f j) (center j)) :
    LinearIndependent ℝ (fun j : ι ↦ Ω.domRestrict (f j)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  have hfi : Ω.domRestrict (f i) = (-(c i)⁻¹) • ∑ j ∈ s.erase i, c j • Ω.domRestrict (f j) := by
    have hsplit := Finset.add_sum_erase s (fun j ↦ c j • Ω.domRestrict (f j)) hi
    rw [hc] at hsplit
    have hsmul : c i • Ω.domRestrict (f i) = -∑ j ∈ s.erase i, c j • Ω.domRestrict (f j) :=
      eq_neg_of_add_eq_zero_left hsplit
    calc
      Ω.domRestrict (f i) = (c i)⁻¹ • (c i • Ω.domRestrict (f i)) := by
        rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
      _ = (c i)⁻¹ • (-∑ j ∈ s.erase i, c j • Ω.domRestrict (f j)) := by rw [hsmul]
      _ = (-(c i)⁻¹) • ∑ j ∈ s.erase i, c j • Ω.domRestrict (f j) := by simp [smul_neg]
  have hev : f i =ᶠ[𝓝 (center i)] fun A ↦ (-(c i)⁻¹) * ∑ j ∈ s.erase i, c j * f j A := by
    filter_upwards [hΩ.mem_nhds (hmem i)] with A hA
    have := congrFun hfi ⟨A, hA⟩
    simpa [Set.domRestrict_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hsum_an : AnalyticAt ℝ (fun A ↦ (-(c i)⁻¹) * ∑ j ∈ s.erase i, c j * f j A) (center i) := by
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum (s.erase i) fun j hj ↦ ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : center i ≠ center j := fun heq ↦ hji (hinj heq.symm)
    exact analyticAt_const.mul (h_an j (center i) hne)
  exact h_not i (hsum_an.congr hev.symm)

/-- **Unconditional linear independence of the polyharmonic Kansa collocation basis**: for any
dimension $d \ge 2$, polyharmonic order $\ell \ge 3$, pairwise distinct collocation centers across
interior, Dirichlet, and Neumann nodes, elliptic principal matrix `c`, and nonzero Neumann normals
`ν`, the combined Kansa basis functionals on `EuclideanSpace ℝ (Fin d)` are linearly independent
over `ℝ`. -/
theorem linearIndependent_polyharmonicKansaBasis {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 3 ≤ ℓ)
    {ιI ιD ιN : Type*}
    {pI : ιI → EuclideanSpace ℝ (Fin d)}
    {pD : ιD → EuclideanSpace ℝ (Fin d)}
    {pN : ιN → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective (Sum.elim pI (Sum.elim pD pN)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ i : ιI, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      (∑ a, ∑ b, c (pI i) a b * ξ a * ξ b) ≠ 0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ν : ιN → EuclideanSpace ℝ (Fin d)} (hν : ∀ k : ιN, ν k ≠ 0) :
    LinearIndependent ℝ
      (Sum.elim
        (fun i A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) (pI i))
        (Sum.elim
          (fun j A ↦ polyharmonicKernel ℓ (pD j) A)
          (fun k A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) (pN k), ν k⟫_ℝ)) :
        ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine linearIndependent_of_analyticOnNhd_compl_singleton_not_analyticAt hinj ?_ ?_
  · rintro (i | j | k)
    · exact analyticOnNhd_nonDivergenceOp_polyharmonicKernel_center hℓ c b ρ (pI i)
    · exact analyticOnNhd_polyharmonicKernel_center d ℓ (pD j)
    · exact analyticOnNhd_normalDeriv_polyharmonicKernel_center hℓ (pN k) (ν k)
  · rintro (i | j | k)
    · exact not_analyticAt_nonDivergenceOp_polyharmonicKernel_center hd hℓ c b ρ (pI i) (hc i)
    · exact not_analyticAt_polyharmonicKernel_center (by omega) (pD j)
    · exact not_analyticAt_normalDeriv_polyharmonicKernel_center hℓ (hν k)

/-- **Domain-restricted polyharmonic Kansa linear independence**: when all interior, Dirichlet, and
Neumann collocation nodes lie in an open set `Ω ⊆ EuclideanSpace ℝ (Fin d)`, the restrictions of
the polyharmonic Kansa functionals to `Ω` remain linearly independent over `ℝ`. -/
theorem linearIndependent_polyharmonicKansaBasis_on_open {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 3 ≤ ℓ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ιI ιD ιN : Type*}
    {pI : ιI → EuclideanSpace ℝ (Fin d)}
    {pD : ιD → EuclideanSpace ℝ (Fin d)}
    {pN : ιN → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective (Sum.elim pI (Sum.elim pD pN)))
    (hI : ∀ i : ιI, pI i ∈ Ω) (hD : ∀ j : ιD, pD j ∈ Ω) (hN : ∀ k : ιN, pN k ∈ Ω)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ i : ιI, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      (∑ a, ∑ b, c (pI i) a b * ξ a * ξ b) ≠ 0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ν : ιN → EuclideanSpace ℝ (Fin d)} (hν : ∀ k : ιN, ν k ≠ 0) :
    LinearIndependent ℝ
      (fun idx : ιI ⊕ (ιD ⊕ ιN) ↦
        Ω.domRestrict
          (Sum.elim
            (fun i A ↦ TauCeti.PDE.nonDivergenceOp c b ρ
              (fun z ↦ polyharmonicKernel ℓ z A) (pI i))
            (Sum.elim
              (fun j A ↦ polyharmonicKernel ℓ (pD j) A)
              (fun k A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) (pN k), ν k⟫_ℝ))
            idx)) := by
  refine linearIndependent_restrict_of_analyticOnNhd_compl_singleton_not_analyticAt hΩ hinj ?_ ?_ ?_
  · rintro (i | j | k)
    · exact hI i
    · exact hD j
    · exact hN k
  · rintro (i | j | k)
    · exact analyticOnNhd_nonDivergenceOp_polyharmonicKernel_center hℓ c b ρ (pI i)
    · exact analyticOnNhd_polyharmonicKernel_center d ℓ (pD j)
    · exact analyticOnNhd_normalDeriv_polyharmonicKernel_center hℓ (pN k) (ν k)
  · rintro (i | j | k)
    · exact not_analyticAt_nonDivergenceOp_polyharmonicKernel_center hd hℓ c b ρ (pI i) (hc i)
    · exact not_analyticAt_polyharmonicKernel_center (by omega) (pD j)
    · exact not_analyticAt_normalDeriv_polyharmonicKernel_center hℓ (hν k)

end RadialBasis
