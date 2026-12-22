module

public import PaperLib.Analysis.Fourier.RieszFourierEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Planar Logarithmic Signed-Energy Plancherel Identity and Radial Bump Helpers

Under standard Lean axioms, this module develops analytic building blocks for logarithmic potential
theory on $\mathbb{R}^2 = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$: a compactly
supported $C^1$ radial quartic bump function, signed logarithmic mutual energy of planar Borel
measures, homogeneous radial-real extensions of unit-circle trigonometric polynomials, and the
Fourier Plancherel representation and nonnegativity theorem for signed logarithmic energy.

## Main definitions

* `PaperLib.Fourier.radialQuarticBump`: compactly supported $C^1$ radial bump
  $\phi(u) = (1 - u^2)^2$ on $[-1, 1]$ and $0$ outside.
* `PaperLib.Fourier.logSignedEnergy`: signed logarithmic mutual energy
  $-\iint \log \mathrm{dist}(x,y)\,d\mu_1\,d\mu_1 + 2\iint \log \mathrm{dist}(x,y)\,d\mu_1\,d\mu_2
  - \iint \log \mathrm{dist}(x,y)\,d\mu_2\,d\mu_2$.
* `PaperLib.Fourier.trigPolyEval`: unit-circle trigonometric polynomial evaluation on $\mathbb{C}$,
  extended radially via $(z / \|z\|)^n$ for $n \ge 0$ and $(\overline{z} / \|z\|)^{-n}$ for
  $n < 0$.

## Main results

* `PaperLib.Fourier.radialQuarticBump_zero`, `PaperLib.Fourier.radialQuarticBump_nonneg`,
  `PaperLib.Fourier.radialQuarticBump_le_one`,
  `PaperLib.Fourier.radialQuarticBump_eq_zero_of_one_le`,
  `PaperLib.Fourier.one_sub_radialQuarticBump_le`, `PaperLib.Fourier.deriv_radialQuarticBump`,
  `PaperLib.Fourier.contDiff_radialQuarticBump`: pointwise bounds, compact support, explicit
  derivative, and $C^1$ regularity of `radialQuarticBump`.
* `PaperLib.Fourier.trigPolyEval_fourier_eq`, `PaperLib.Fourier.abs_trigPolyEval_le`,
  `PaperLib.Fourier.integral_trigPolyEval_unitCircle`: agreement with Fourier polynomials on
  `UnitAddCircle`, uniform coefficient-sum bound, and mean-zero property when $0 \notin S$.
* `PaperLib.Fourier.logSignedEnergy_fourier_lintegral`: Fourier Plancherel representation
  $\int_{\mathbb{R}^2} \|\xi\|^{-2} \|\widehat{\mu_1}(\xi) - \widehat{\mu_2}(\xi)\|^2\,d\xi
  = 2\pi\, I_{\log}(\mu_1 - \mu_2)$ for compactly supported atomless probability measures with
  finite logarithmic energies.
* `PaperLib.Fourier.logSignedEnergy_nonneg`: nonnegativity $0 \le I_{\log}(\mu_1 - \mu_2)$ for
  compactly supported atomless probability measures with finite logarithmic energies.

## References

* C. Favre and J. Rivera-Letelier, *Équidistribution quantitative des points de petite hauteur sur
  la droite projective*, Math. Ann. **335** (2006), 311–361.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015.
* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace PaperLib.Fourier

/-! ### 1. Compactly Supported $C^1$ Radial Quartic Bump -/

section RadialBump

/-- Compactly supported $C^1$ quartic bump function $\phi(u) = (1 - u^2)^2$ for $|u| \le 1$ and
$0$ for $|u| > 1$. -/
def radialQuarticBump (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (1 - u ^ 2) ^ 2 else 0

/-- Definitional unfolding of `PaperLib.Fourier.radialQuarticBump`. -/
theorem radialQuarticBump_def (u : ℝ) :
    radialQuarticBump u = if |u| ≤ 1 then (1 - u ^ 2) ^ 2 else 0 := by
  rfl

/-- At `u = 0`, `radialQuarticBump 0 = 1`. -/
@[simp]
theorem radialQuarticBump_zero : radialQuarticBump 0 = 1 := by
  simp [radialQuarticBump_def]

/-- `radialQuarticBump u` is always nonnegative. -/
theorem radialQuarticBump_nonneg (u : ℝ) : 0 ≤ radialQuarticBump u := by
  rw [radialQuarticBump_def]
  split_ifs <;> positivity

/-- `radialQuarticBump u ≤ 1` for all `u : ℝ`. -/
theorem radialQuarticBump_le_one (u : ℝ) : radialQuarticBump u ≤ 1 := by
  rw [radialQuarticBump_def]
  split_ifs with h
  · have hu : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
    nlinarith [sq_nonneg u]
  · exact zero_le_one

/-- `radialQuarticBump u = 0` whenever `1 ≤ |u|`. -/
theorem radialQuarticBump_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) :
    radialQuarticBump u = 0 := by
  rw [radialQuarticBump_def]
  split_ifs with h
  · have habs : |u| = 1 := le_antisymm h hu
    have hu2 : u ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    simp [hu2]
  · rfl

/-- Linear deviation bound `1 - radialQuarticBump u ≤ 2 * |u|` for all `u : ℝ`. -/
theorem one_sub_radialQuarticBump_le (u : ℝ) : 1 - radialQuarticBump u ≤ 2 * |u| := by
  rw [radialQuarticBump_def]
  split_ifs with h
  · have h1 : u ^ 2 ≤ |u| := by nlinarith [sq_abs u, abs_nonneg u]
    nlinarith [sq_nonneg u]
  · linarith [lt_of_not_ge h]

private lemma hasDerivAt_radialQuarticBump (u : ℝ) :
    HasDerivAt radialQuarticBump (if |u| ≤ 1 then -4 * u * (1 - u ^ 2) else 0) u := by
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 u := Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have hpoly : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) (-4 * u * (1 - u ^ 2)) u := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
        simpa using ((hasDerivAt_pow 2 u).const_sub 1)
      have hd2 := hd1.pow 2
      convert hd2 using 1
      ring
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    exact hpoly.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun t ht ↦ by
      rw [radialQuarticBump_def, ite_eq_left_iff.mpr]
      intro hnot
      exact (hnot (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)).elim)
  · have hu2 : u ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    rw [ite_eq_left_iff.mpr fun h ↦ (h heq.le).elim, hu2, sub_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO, radialQuarticBump_eq_zero_of_one_le heq.ge]
    simp only [sub_zero, smul_zero]
    have hsq : (fun t : ℝ ↦ (t - u) ^ 2) =o[𝓝 u] (fun t : ℝ ↦ t - u) := by
      have hd : HasDerivAt (fun t : ℝ ↦ (t - u) ^ 2) 0 u := by
        have hd1 : HasDerivAt (fun t : ℝ ↦ t - u) 1 u := (hasDerivAt_id u).sub_const u
        simpa [sq] using hd1.fun_mul hd1
      simpa [sub_zero, smul_zero] using hasDerivAt_iff_isLittleO.mp hd
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hsq
    refine Asymptotics.IsBigO.of_bound 4 (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (radialQuarticBump_nonneg t), Real.norm_eq_abs, abs_sq]
    rw [radialQuarticBump_def]
    split_ifs with ht
    · have hsub : 1 - |t| ≤ |t - u| := by
        have := abs_sub_abs_le_abs_sub u t
        rw [heq, abs_sub_comm] at this
        exact this
      have hfac : 1 - t ^ 2 = (1 - |t|) * (1 + |t|) := by rw [← sq_abs t]; ring
      have hnonneg : 0 ≤ 1 - |t| := sub_nonneg.mpr ht
      have hpos2 : 1 + |t| ≤ 2 := by linarith
      have hprod : 1 - t ^ 2 ≤ 2 * |t - u| := by
        rw [hfac]
        exact (mul_le_mul_of_nonneg_left hpos2 hnonneg).trans (by nlinarith [hsub])
      have hprod0 : 0 ≤ 1 - t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      nlinarith [hprod, hprod0]
    · positivity
  · have hnhds : {t : ℝ | 1 < |t|} ∈ 𝓝 u :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun t ht ↦ radialQuarticBump_eq_zero_of_one_le (le_of_lt ht))

/-- Exact pointwise derivative of `radialQuarticBump`. -/
theorem deriv_radialQuarticBump (u : ℝ) :
    deriv radialQuarticBump u = if |u| ≤ 1 then -4 * u * (1 - u ^ 2) else 0 :=
  (hasDerivAt_radialQuarticBump u).deriv

/-- `radialQuarticBump` is continuously differentiable (`C¹`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_radialQuarticBump : ContDiff ℝ 1 radialQuarticBump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_radialQuarticBump u).differentiableAt, ?_⟩
  have hderiv_eq : deriv radialQuarticBump = fun u : ℝ ↦ -4 * u * max 0 (1 - u ^ 2) := by
    ext u
    rw [deriv_radialQuarticBump]
    split_ifs with h
    · have hu : 0 ≤ 1 - u ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
      rw [max_eq_right hu]
    · have hu : 1 - u ^ 2 ≤ 0 := by rw [← sq_abs u]; nlinarith [not_le.mp h]
      rw [max_eq_left hu, mul_zero]
  rw [hderiv_eq]
  fun_prop

end RadialBump

/-! ### 2. Signed Logarithmic Energy -/

section LogEnergy

/-- Signed logarithmic mutual energy of two measures `μ₁, μ₂` on `EuclideanSpace ℝ (Fin 2)`:
`I_log(μ₁ - μ₂) = -∬ log d(x,y) dμ₁ dμ₁ + 2 ∬ log d(x,y) dμ₁ dμ₂ - ∬ log d(x,y) dμ₂ dμ₂`. -/
def logSignedEnergy (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  -(∫ p, Real.log (dist p.1 p.2) ∂(μ₁.prod μ₁)) +
    2 * (∫ p, Real.log (dist p.1 p.2) ∂(μ₁.prod μ₂)) -
    (∫ p, Real.log (dist p.1 p.2) ∂(μ₂.prod μ₂))

/-- Definitional unfolding of `PaperLib.Fourier.logSignedEnergy`. -/
theorem logSignedEnergy_def (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) :
    logSignedEnergy μ₁ μ₂ =
      -(∫ p, Real.log (dist p.1 p.2) ∂(μ₁.prod μ₁)) +
        2 * (∫ p, Real.log (dist p.1 p.2) ∂(μ₁.prod μ₂)) -
        (∫ p, Real.log (dist p.1 p.2) ∂(μ₂.prod μ₂)) := by
  rfl

end LogEnergy

/-! ### 3. Unit-Circle Trigonometric Polynomial Evaluation -/

section TrigPolyEval

/-- Real-part evaluation of a Laurent trigonometric polynomial `∑_{n ∈ S} c_n e^{i n θ}` on
`ℂ`, extended radially homogeneously by `(z / ‖z‖)^n` for `n ≥ 0` and `(z̄ / ‖z‖)^{-n}` for
`n < 0`. -/
def trigPolyEval (c : ℤ → ℂ) (S : Finset ℤ) (z : ℂ) : ℝ :=
  (∑ n ∈ S, c n *
    if 0 ≤ n then (z / (‖z‖ : ℂ)) ^ n.toNat
    else (starRingEnd ℂ z / (‖z‖ : ℂ)) ^ (-n).toNat).re

/-- Definitional unfolding of `PaperLib.Fourier.trigPolyEval`. -/
theorem trigPolyEval_def (c : ℤ → ℂ) (S : Finset ℤ) (z : ℂ) :
    trigPolyEval c S z =
      (∑ n ∈ S, c n *
        if 0 ≤ n then (z / (‖z‖ : ℂ)) ^ n.toNat
        else (starRingEnd ℂ z / (‖z‖ : ℂ)) ^ (-n).toNat).re := by
  rfl

private lemma circle_coe_zpow_eq_ite (u : Circle) (n : ℤ) :
    ((u ^ n : Circle) : ℂ) =
      if 0 ≤ n then ((u : ℂ) / (‖(u : ℂ)‖ : ℂ)) ^ n.toNat
      else (starRingEnd ℂ (u : ℂ) / (‖(u : ℂ)‖ : ℂ)) ^ (-n).toNat := by
  have hnorm : (‖(u : ℂ)‖ : ℂ) = 1 := by simp [Circle.norm_coe]
  rw [hnorm, div_one, div_one]
  split_ifs with hn
  · lift n to ℕ using hn
    simp [Circle.coe_pow]
  · have hneg : 0 ≤ -n := by omega
    lift -n to ℕ using hneg with k hk
    have hn_eq : n = -(k : ℤ) := by omega
    rw [hn_eq, zpow_neg, zpow_natCast, Circle.coe_inv, Circle.coe_pow]
    have hconj : starRingEnd ℂ (u : ℂ) = (u : ℂ)⁻¹ := by
      have hmul : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
          Complex.ofReal_one]
      exact (eq_inv_of_mul_eq_one_right hmul)
    rw [hconj, inv_pow]
    simp

/-- On the unit circle `fourier 1 θ`, `trigPolyEval c S (fourier 1 θ)` agrees with the real part
of the trigonometric polynomial `∑ n ∈ S, c n * fourier n θ`. -/
theorem trigPolyEval_fourier_eq (c : ℤ → ℂ) (S : Finset ℤ) (θ : UnitAddCircle) :
    trigPolyEval c S (AddCircle.fourier 1 θ) = (∑ n ∈ S, c n * AddCircle.fourier n θ).re := by
  rw [trigPolyEval_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [AddCircle.fourier_one, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow,
    ← Circle.coe_zpow θ.toCircle n, circle_coe_zpow_eq_ite]

/-- Uniform bound `|trigPolyEval c S z| ≤ ∑ n ∈ S, ‖c n‖` valid for all `z : ℂ`. -/
theorem abs_trigPolyEval_le (c : ℤ → ℂ) (S : Finset ℤ) (z : ℂ) :
    |trigPolyEval c S z| ≤ ∑ n ∈ S, ‖c n‖ := by
  rw [trigPolyEval_def]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le S _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rcases eq_or_ne z 0 with rfl | hz
  · split_ifs <;> simp [zero_pow_eq] <;> split_ifs <;> norm_num
  · have h1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
    have h2 : ‖starRingEnd ℂ z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr hz)]
    split_ifs
    · rw [norm_pow, h1, one_pow]
    · rw [norm_pow, h2, one_pow]

private lemma integral_fourier_unitAddCircle_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ θ : UnitAddCircle, (AddCircle.fourier n θ : ℂ) = 0 := by
  rw [← AddCircle.integral_preimage (1 : ℝ) 0 (fun θ : UnitAddCircle ↦ (AddCircle.fourier n θ : ℂ)),
    zero_add, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
  have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
  have heq : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) := by
    ext x; ring
  rw [heq, integral_exp_mul_complex hc]
  have h1 : Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_one, mul_one]
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    ring
  have h0 : Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by
    simp
  rw [h1, h0, sub_self, zero_div]

/-- Mean-zero property on `UnitAddCircle`: if `0 ∉ S`, then
`∫ θ : UnitAddCircle, trigPolyEval c S (fourier 1 θ) = 0`. -/
theorem integral_trigPolyEval_unitCircle (c : ℤ → ℂ) {S : Finset ℤ} (hS : (0 : ℤ) ∉ S) :
    ∫ θ : UnitAddCircle, trigPolyEval c S (AddCircle.fourier 1 θ) = 0 := by
  simp_rw [trigPolyEval_fourier_eq]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha0 : a ≠ 0 := fun h ↦ hS (h ▸ Finset.mem_insert_self a s)
    have hs0 : (0 : ℤ) ∉ s := fun h ↦ hS (Finset.mem_insert_of_mem h)
    have hint_a : Integrable (fun θ : UnitAddCircle ↦ (c a * AddCircle.fourier a θ).re) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
    have hint_s : Integrable (fun θ : UnitAddCircle ↦ (∑ n ∈ s, c n * AddCircle.fourier n θ).re) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
    simp_rw [Finset.sum_insert has, Complex.add_re]
    rw [integral_add hint_a hint_s, ih hs0, add_zero]
    have hint_ac : Integrable (fun θ : UnitAddCircle ↦ c a * AddCircle.fourier a θ) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
    change ∫ θ : UnitAddCircle, Complex.reCLM (c a * AddCircle.fourier a θ) = 0
    rw [Complex.reCLM.integral_comp_comm hint_ac, integral_const_mul,
      integral_fourier_unitAddCircle_eq_zero ha0, mul_zero, map_zero]

end TrigPolyEval

/-! ### 4. Planar Logarithmic Signed-Energy Plancherel Identity -/

section LogPlancherel

private lemma exp_sub_exp_eq_setIntegral {r R_b h : ℝ} (hR : r ≤ R_b) (hh : 0 < h) :
    h⁻¹ * (Real.exp (-r ^ 2 / (4 * h ^ 2)) - Real.exp (-R_b ^ 2 / (4 * h ^ 2))) =
      ∫ s in Set.Ioc r R_b, (s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2)) := by
  have hderiv : ∀ s ∈ Set.uIcc r R_b,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / (4 * h ^ 2)))
        ((s / (2 * h ^ 2)) * Real.exp (-s ^ 2 / (4 * h ^ 2))) s := by
    intro s _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (4 * h ^ 2)) (-s / (2 * h ^ 2)) s := by
      have hp := ((hasDerivAt_pow 2 s).neg).div_const (4 * h ^ 2)
      convert hp using 1
      ring
    have hd2 := hd1.exp.neg
    convert hd2 using 1
    ring
  have hcont : Continuous (fun s : ℝ ↦ (s / (2 * h ^ 2)) * Real.exp (-s ^ 2 / (4 * h ^ 2))) := by
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hR] at hint
  have hmul : ∫ s in Set.Ioc r R_b, (s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2)) =
      h⁻¹ * ∫ s in Set.Ioc r R_b, (s / (2 * h ^ 2)) * Real.exp (-s ^ 2 / (4 * h ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    field_simp [hh.ne']
  rw [hmul, hint]
  ring

private lemma lintegral_Ioi_frullani_inner {s : ℝ} (hs : 0 < s) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2))) =
      ENNReal.ofReal s⁻¹ := by
  let g : ℝ → ℝ := fun h ↦ s⁻¹ * Real.exp (-s ^ 2 / (4 * h ^ 2))
  let g' : ℝ → ℝ := fun h ↦ (s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2))
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have ha_pos (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hab (n : ℕ) : a n ≤ b n := by
    dsimp only [a, b]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (div_le_one (by linarith)).mpr h1 |>.trans h1
  have hderiv (n : ℕ) : ∀ h ∈ Set.uIcc (a n) (b n), HasDerivAt g (g' h) h := by
    intro h hh
    rw [Set.uIcc_of_le (hab n)] at hh
    have hh_pos : 0 < h := lt_of_lt_of_le (ha_pos n) hh.1
    have hp : HasDerivAt (fun t : ℝ ↦ -s ^ 2 / (4 * t ^ 2)) (s ^ 2 / (2 * h ^ 3)) h := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * h) h := by
        simpa using hasDerivAt_pow 2 h
      have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * h) / (h ^ 2) ^ 2) h :=
        hsq.inv (by positivity)
      have hmul : HasDerivAt (fun t : ℝ ↦ (-s ^ 2 / 4) * (t ^ 2)⁻¹)
          ((-s ^ 2 / 4) * (-(2 * h) / (h ^ 2) ^ 2)) h := hinv.const_mul (-s ^ 2 / 4)
      have heq_f : (fun t : ℝ ↦ (-s ^ 2 / 4) * (t ^ 2)⁻¹) = fun t : ℝ ↦ -s ^ 2 / (4 * t ^ 2) := by
        funext t; ring
      rw [heq_f] at hmul
      convert hmul using 1
      field_simp [hh_pos.ne']; ring
    have hg := hp.exp.const_mul s⁻¹
    convert hg using 1
    dsimp only [g']
    field_simp [hs.ne']
  have hcont (n : ℕ) : ContinuousOn g' (Set.Icc (a n) (b n)) := by
    intro h hh
    have hh_pos : 0 < h := lt_of_lt_of_le (ha_pos n) hh.1
    refine ContinuousAt.continuousWithinAt ?_
    dsimp only [g']
    fun_prop (disch := positivity)
  have hstep (n : ℕ) :
      ∫⁻ h in Set.Ioc (a n) (b n), ENNReal.ofReal (g' h) = ENNReal.ofReal (g (b n) - g (a n)) := by
    have hint : IntervalIntegrable g' volume (a n) (b n) :=
      (hcont n).intervalIntegrable_of_Icc (hab n)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv n) hint
    rw [intervalIntegral.integral_of_le (hab n)] at hval
    have hint_on : IntegrableOn g' (Set.Ioc (a n) (b n)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)]
      exact hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on ((ae_restrict_mem measurableSet_Ioc).mono
      fun h hh ↦ by
        have hh_pos : 0 < h := lt_trans (ha_pos n) hh.1
        dsimp only [g']; positivity), hval]
  let F : ℕ → ℝ → ℝ≥0∞ := fun n h ↦ if h ∈ Set.Ioc (a n) (b n) then ENNReal.ofReal (g' h) else 0
  have hF_meas (n : ℕ) : AEMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Measurable.ite measurableSet_Ioc (Measurable.ennreal_ofReal (by
      dsimp only [g']
      exact (measurable_const.div (measurable_const.mul (measurable_id.pow_const 3))).mul
        (Measurable.exp ((measurable_const.div
          (measurable_const.mul (measurable_id.pow_const 2))))))) measurable_const).aemeasurable
  have hF_mono : ∀ᵐ h ∂(volume.restrict (Set.Ioi (0 : ℝ))), Monotone (fun n ↦ F n h) := by
    refine ae_of_all _ fun h m n hmn ↦ ?_
    dsimp only [F]
    split_ifs with hm hn hn
    · exact le_rfl
    · exfalso
      have ha_mn : a n ≤ a m := by
        dsimp only [a]
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      have hb_mn : b m ≤ b n := by dsimp only [b]; gcongr
      exact hn ⟨lt_of_le_of_lt ha_mn hm.1, hm.2.trans hb_mn⟩
    · exact bot_le
    · exact le_rfl
  have hF_tend : ∀ᵐ h ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n ↦ F n h) atTop (𝓝 (ENNReal.ofReal (g' h))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun h hh ↦ ?_
    have hh_pos : 0 < h := hh
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hh_pos
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge h
    refine tendsto_atTop_of_eventually_const (i₀ := max n₁ n₂) fun n hn ↦ ?_
    have hn1 : a n < h := by
      have : a n ≤ 1 / ((n₁ : ℝ) + 1) := by
        dsimp only [a]
        exact one_div_le_one_div_of_le (by positivity)
          (by gcongr; exact le_trans (le_max_left _ _) hn)
      exact this.trans_lt hn₁
    have hn2 : h ≤ b n := by
      have : (n₂ : ℝ) ≤ (n : ℝ) + 1 := by
        have := Nat.cast_le (α := ℝ).mpr (le_trans (le_max_right n₁ n₂) hn)
        linarith
      exact hn₂.trans this
    dsimp only [F]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hn1, hn2⟩).elim
  have hlim_int := lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono hF_tend
  have hF_eq (n : ℕ) :
      ∫⁻ h in Set.Ioi (0 : ℝ), F n h = ENNReal.ofReal (g (b n) - g (a n)) := by
    have hsub : Set.Ioc (a n) (b n) ⊆ Set.Ioi (0 : ℝ) := fun h hh ↦ lt_trans (ha_pos n) hh.1
    rw [show (fun h ↦ F n h) = Set.indicator (Set.Ioc (a n) (b n)) (fun h ↦ ENNReal.ofReal (g' h))
      from funext fun h ↦ by simp only [F, Set.indicator_apply],
      lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub, hstep n]
  have hb_tend : Tendsto b atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha_tend : Tendsto (fun n ↦ -s ^ 2 / (4 * (a n) ^ 2)) atTop atBot := by
    have heq : (fun n : ℕ ↦ -s ^ 2 / (4 * (a n) ^ 2)) =
        fun n : ℕ ↦ -(s ^ 2 / 4) * ((n : ℝ) + 1) ^ 2 := by
      ext n
      dsimp only [a]
      field_simp
    rw [heq]
    refine Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) ?_
    exact (tendsto_pow_atTop (by norm_num)).comp hb_tend
  have hgb_tend : Tendsto (fun n ↦ g (b n)) atTop (𝓝 s⁻¹) := by
    have hdiv : Tendsto (fun n : ℕ ↦ -s ^ 2 / (4 * (b n) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num)).comp hb_tend).const_mul_atTop (by norm_num))
    simpa [g] using (Real.continuous_exp.continuousAt.tendsto.comp hdiv).const_mul s⁻¹
  have hga_tend : Tendsto (fun n ↦ g (a n)) atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp ha_tend).const_mul s⁻¹
  have hRHS_tend : Tendsto (fun n ↦ ENNReal.ofReal (g (b n) - g (a n))) atTop
      (𝓝 (ENNReal.ofReal s⁻¹)) := by
    simpa using ENNReal.tendsto_ofReal (hgb_tend.sub hga_tend)
  simp_rw [hF_eq] at hlim_int
  exact tendsto_nhds_unique hlim_int hRHS_tend

private lemma lintegral_Ioi_frullani_gaussian {r R_b : ℝ} (hr : 0 < r) (hR : r ≤ R_b) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (h⁻¹ * (Real.exp (-r ^ 2 / (4 * h ^ 2)) -
          Real.exp (-R_b ^ 2 / (4 * h ^ 2)))) =
      ENNReal.ofReal (Real.log (R_b / r)) := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun h s ↦
    ENNReal.ofReal ((s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2)))
  have hstep (h : ℝ) (hh : h ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal (h⁻¹ * (Real.exp (-r ^ 2 / (4 * h ^ 2)) -
          Real.exp (-R_b ^ 2 / (4 * h ^ 2)))) =
        ∫⁻ s in Set.Ioc r R_b, K h s := by
    have hh_pos : 0 < h := hh
    rw [exp_sub_exp_eq_setIntegral hR hh_pos]
    have hcont : ContinuousOn (fun s ↦ (s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2)))
        (Set.Icc r R_b) := by
      intro s _
      exact (by fun_prop : Continuous fun s : ℝ ↦
        (s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2))).continuousWithinAt
    have hint_on : IntegrableOn (fun s ↦ (s / (2 * h ^ 3)) * Real.exp (-s ^ 2 / (4 * h ^ 2)))
        (Set.Ioc r R_b) := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    exact ofReal_integral_eq_lintegral_ofReal hint_on ((ae_restrict_mem measurableSet_Ioc).mono
      fun s hs ↦ by have hs_pos : 0 < s := lt_trans hr hs.1; positivity)
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep]
  have hmeas : Measurable (Function.uncurry K) :=
    Measurable.ennreal_ofReal (((measurable_snd.div (measurable_const.mul
      (measurable_fst.pow_const 3)))).mul (Measurable.exp ((measurable_snd.pow_const 2).neg.div
        (measurable_const.mul (measurable_fst.pow_const 2)))))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner (s : ℝ) (hs : s ∈ Set.Ioc r R_b) :
      ∫⁻ h in Set.Ioi (0 : ℝ), K h s = ENNReal.ofReal s⁻¹ :=
    lintegral_Ioi_frullani_inner (lt_trans hr hs.1)
  rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
  have hint_inv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Set.Ioc r R_b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact (continuousOn_id.inv₀ fun x hx ↦ by
      rw [Set.uIcc_of_le hR] at hx
      exact (lt_of_lt_of_le hr hx.1).ne').intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal hint_inv ((ae_restrict_mem measurableSet_Ioc).mono
    fun s hs ↦ inv_nonneg.mpr (lt_trans hr hs.1).le),
    ← intervalIntegral.integral_of_le hR, integral_inv_of_pos hr (lt_of_lt_of_le hr hR)]

private lemma lintegral_Ioi_freq_gaussian {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (4 * Real.pi * h * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) =
      ENNReal.ofReal ((2 * Real.pi * ‖ξ‖ ^ 2)⁻¹) := by
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let c : ℝ := 2 * Real.pi * ‖ξ‖ ^ 2
  let F : ℝ → ℝ := fun h ↦ -c⁻¹ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)
  let F' : ℝ → ℝ := fun h ↦ 4 * Real.pi * h * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)
  have hderiv (h : ℝ) : HasDerivAt F (F' h) h := by
    have hp : HasDerivAt (fun t : ℝ ↦ -4 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2)
        (-8 * Real.pi ^ 2 * h * ‖ξ‖ ^ 2) h := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * h) h := by
        simpa using hasDerivAt_pow 2 h
      have hmul : HasDerivAt (fun t : ℝ ↦ (-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * t ^ 2)
          ((-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * (2 * h)) h := hsq.const_mul _
      have heq_f : (fun t : ℝ ↦ (-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * t ^ 2) =
          fun t : ℝ ↦ -4 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2 := by
        funext t; ring
      rw [heq_f] at hmul
      convert hmul using 1
      ring
    have hF : HasDerivAt F
        ((-c⁻¹) * (Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2) *
          (-8 * Real.pi ^ 2 * h * ‖ξ‖ ^ 2))) h :=
      hp.exp.const_mul (-c⁻¹)
    convert hF using 1
    dsimp only [F', c]
    field_simp [Real.pi_ne_zero, hnorm.ne']
    ring
  have hstep (n : ℕ) :
      ∫⁻ h in Set.Ioc (0 : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (F' h) =
        ENNReal.ofReal (F ((n : ℝ) + 1) - F 0) := by
    have hle : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hcont : Continuous F' := by dsimp only [F']; fun_prop
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hderiv h)
      (hcont.intervalIntegrable (0 : ℝ) ((n : ℝ) + 1))
    rw [intervalIntegral.integral_of_le hle] at hval
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) ((ae_restrict_mem measurableSet_Ioc).mono fun h hh ↦ by
        have : 0 < h := hh.1; dsimp only [F']; positivity), hval]
  let G : ℕ → ℝ → ℝ≥0∞ :=
    fun n h ↦ if h ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) then ENNReal.ofReal (F' h) else 0
  have hG_meas (n : ℕ) : AEMeasurable (G n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Measurable.ite measurableSet_Ioc (Measurable.ennreal_ofReal
      (by dsimp only [F']; fun_prop : Continuous F').measurable) measurable_const).aemeasurable
  have hG_mono : ∀ᵐ h ∂(volume.restrict (Set.Ioi (0 : ℝ))), Monotone (fun n ↦ G n h) := by
    refine ae_of_all _ fun h m n hmn ↦ ?_
    dsimp only [G]
    split_ifs with hm hn hn
    · exact le_rfl
    · exfalso
      exact hn ⟨hm.1, hm.2.trans (by gcongr)⟩
    · exact bot_le
    · exact le_rfl
  have hG_tend : ∀ᵐ h ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n ↦ G n h) atTop (𝓝 (ENNReal.ofReal (F' h))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun h hh ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge h
    refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ ?_
    dsimp only [G]
    have hmem : h ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) :=
      ⟨hh, hn₀.trans (by have := Nat.cast_le (α := ℝ).mpr hn; linarith)⟩
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hmem).elim
  have hlim_int := lintegral_tendsto_of_tendsto_of_monotone hG_meas hG_mono hG_tend
  have hG_eq (n : ℕ) :
      ∫⁻ h in Set.Ioi (0 : ℝ), G n h = ENNReal.ofReal (F ((n : ℝ) + 1) - F 0) := by
    have hsub : Set.Ioc (0 : ℝ) ((n : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) := fun _ hh ↦ hh.1
    rw [show (fun h ↦ G n h) = Set.indicator (Set.Ioc (0 : ℝ) ((n : ℝ) + 1))
        (fun h ↦ ENNReal.ofReal (F' h)) from funext fun h ↦ by simp only [G, Set.indicator_apply],
      lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub, hstep n]
  have hpow_tend : Tendsto (fun n : ℕ ↦ -4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ξ‖ ^ 2)
      atTop atBot := by
    have heq : (fun n : ℕ ↦ -4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ξ‖ ^ 2) =
        fun n : ℕ ↦ -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((n : ℝ) + 1) ^ 2 := by
      ext n; ring
    rw [heq]
    refine Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) ?_
    exact (tendsto_pow_atTop (by norm_num)).comp
      (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hF_tend : Tendsto (fun n : ℕ ↦ F ((n : ℝ) + 1) - F 0) atTop (𝓝 c⁻¹) := by
    have hfun : (fun n : ℕ ↦ F ((n : ℝ) + 1) - F 0) =
        fun n : ℕ ↦ (-c⁻¹) * Real.exp (-4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ξ‖ ^ 2) + c⁻¹ := by
      funext n; dsimp only [F]; simp
    rw [hfun]
    simpa using ((Real.tendsto_exp_atBot.comp hpow_tend).const_mul (-c⁻¹)).add_const c⁻¹
  simp_rw [hG_eq] at hlim_int
  exact tendsto_nhds_unique hlim_int (ENNReal.tendsto_ofReal hF_tend)

private lemma ae_ne_prod_of_noAtoms {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [MeasurableSingletonClass X] (μ ν : Measure X)
    [SFinite ν] [NoAtoms ν] : ∀ᵐ p : X × X ∂(μ.prod ν), p.1 ≠ p.2 := by
  have hdiag_meas : MeasurableSet (Set.diagonal X) := isClosed_diagonal.measurableSet
  rw [ae_iff]
  have hdiag : {p : X × X | ¬ p.1 ≠ p.2} = Set.diagonal X := by
    ext p; simp [Set.diagonal]
  rw [hdiag, Measure.prod_apply hdiag_meas]
  have hzero (x : X) : ν (Prod.mk x ⁻¹' Set.diagonal X) = 0 := by
    rw [show Prod.mk x ⁻¹' Set.diagonal X = {x} by ext y; simp [eq_comm]]
    by_contra hne
    have hpos : 0 < ν {x} := pos_iff_ne_zero.mpr hne
    refine NoAtoms.not_isAtom (μ := ν) {x} ⟨measurableSet_singleton x, hpos, fun t ht _ ↦ ?_⟩
    rcases Set.subset_singleton_iff_eq.mp ht with rfl | rfl
    · exact Or.inl measure_empty
    · exact Or.inr rfl
  simp [hzero]

private lemma ae_dist_pos_le_of_supp (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
    [SFinite ν] [NoAtoms ν] {R : ℝ}
    (hsuppμ : μ (Metric.closedBall 0 R)ᶜ = 0) (hsuppν : ν (Metric.closedBall 0 R)ᶜ = 0) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂(μ.prod ν),
      0 < dist p.1 p.2 ∧ dist p.1 p.2 ≤ 2 * R := by
  have h1 : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂(μ.prod ν),
      p.1 ∈ Metric.closedBall 0 R := Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr hsuppμ)
  have h2 : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂(μ.prod ν),
      p.2 ∈ Metric.closedBall 0 R := Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr hsuppν)
  filter_upwards [ae_ne_prod_of_noAtoms μ ν, h1, h2] with p hne hp1 hp2
  refine ⟨dist_pos.mpr hne, ?_⟩
  rw [Metric.mem_closedBall] at hp1 hp2
  linarith [dist_triangle_right p.1 p.2 0]

private lemma integrable_exp_neg_dist_sq_prod (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2))) (μ.prod ν) :=
  (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma lintegral_Ioi_space_diff_prod (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NoAtoms ν] {R : ℝ} (hR : 0 < R)
    (hsuppμ : μ (Metric.closedBall 0 R)ᶜ = 0) (hsuppν : ν (Metric.closedBall 0 R)ᶜ = 0)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ.prod ν)) :
    ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (h⁻¹ * (∫ p, Real.exp (-dist p.1 p.2 ^ 2 /
        (4 * h ^ 2)) ∂(μ.prod ν) - Real.exp (-(2 * R) ^ 2 / (4 * h ^ 2)))) =
      ENNReal.ofReal (Real.log (2 * R) - ∫ p, Real.log (dist p.1 p.2) ∂(μ.prod ν)) := by
  let Rb : ℝ := 2 * R
  have hRb : 0 < Rb := by dsimp only [Rb]; positivity
  let K : ℝ → (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ := fun h p ↦
    h⁻¹ * (Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) - Real.exp (-Rb ^ 2 / (4 * h ^ 2)))
  have hae : ∀ᵐ p ∂(μ.prod ν), 0 < dist p.1 p.2 ∧ dist p.1 p.2 ≤ Rb :=
    ae_dist_pos_le_of_supp μ ν hsuppμ hsuppν
  have hstep (h : ℝ) (hh : h ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal (h⁻¹ * (∫ p, Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) ∂(μ.prod ν) -
          Real.exp (-Rb ^ 2 / (4 * h ^ 2)))) =
        ∫⁻ p, ENNReal.ofReal (K h p) ∂(μ.prod ν) := by
    have hh_pos : 0 < h := hh
    have hint_K : Integrable (K h) (μ.prod ν) :=
      ((integrable_exp_neg_dist_sq_prod μ ν h).sub (integrable_const _)).const_mul h⁻¹
    have hprob : ∫ _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        Real.exp (-Rb ^ 2 / (4 * h ^ 2)) ∂(μ.prod ν) = Real.exp (-Rb ^ 2 / (4 * h ^ 2)) := by
      simp [integral_const, Measure.real_def]
    have hK_eq : h⁻¹ * (∫ p, Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) ∂(μ.prod ν) -
        Real.exp (-Rb ^ 2 / (4 * h ^ 2))) = ∫ p, K h p ∂(μ.prod ν) := by
      rw [← hprob, ← integral_sub (integrable_exp_neg_dist_sq_prod μ ν h) (integrable_const _),
        ← integral_const_mul]
    have hK_nonneg : 0 ≤ᵐ[μ.prod ν] K h := hae.mono fun p hp ↦ by
      dsimp only [K]
      refine mul_nonneg (inv_nonneg.mpr hh_pos.le) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      exact sq_le_sq' (by linarith [hp.1]) hp.2
    rw [hK_eq, ofReal_integral_eq_lintegral_ofReal hint_K hK_nonneg]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep]
  have hmeas_K : Measurable (Function.uncurry fun h
      (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ ENNReal.ofReal (K h p)) := by
    refine Measurable.ennreal_ofReal (measurable_fst.inv.mul ?_)
    have hdist : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dist p.1 p.2) := continuous_dist.measurable
    exact (Measurable.exp (((hdist.comp measurable_snd).pow_const 2).neg.div
      (measurable_const.mul (measurable_fst.pow_const 2)))).sub
      (Measurable.exp (measurable_const.div (measurable_const.mul (measurable_fst.pow_const 2))))
  rw [lintegral_lintegral_swap hmeas_K.aemeasurable]
  have hae_log : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (K h p)) =ᵐ[μ.prod ν]
      fun p ↦ ENNReal.ofReal (Real.log Rb - Real.log (dist p.1 p.2)) := by
    refine hae.mono fun p hp ↦ ?_
    dsimp only [K]
    rw [lintegral_Ioi_frullani_gaussian hp.1 hp.2, Real.log_div hRb.ne' hp.1.ne']
  rw [lintegral_congr_ae hae_log]
  have hint_sub : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log Rb - Real.log (dist p.1 p.2)) (μ.prod ν) := (integrable_const _).sub hint
  have hsub_nonneg : 0 ≤ᵐ[μ.prod ν] fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log Rb - Real.log (dist p.1 p.2) :=
    hae.mono fun p hp ↦ sub_nonneg.mpr (Real.log_le_log hp.1 hp.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hsub_nonneg,
    integral_sub (integrable_const _) hint, integral_const]
  simp [Measure.real_def, Rb]

private lemma integrable_norm_sq_sub_measureFourier_gaussian
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {h : ℝ} (hh : 0 < h) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2 *
        Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) := by
  have hb : 0 < ((4 * Real.pi ^ 2 * h ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have hexp_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) := by
    have hc := Complex.reCLM.integrable_comp
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin 2)) hb 0 0)
    convert hc using 1
    ext ξ
    simp only [Complex.reCLM_apply, zero_mul, add_zero, neg_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2 *
        Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) :=
    (((continuous_measureFourierTransform μ₁).sub
      (continuous_measureFourierTransform μ₂)).norm.pow 2).mul (by fun_prop)
  refine (hexp_int.const_mul 4).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hb1 : ‖measureFourierTransform μ₁ ξ‖ ≤ 1 := by
    simpa [Measure.real_def] using norm_measureFourierTransform_le μ₁ ξ
  have hb2 : ‖measureFourierTransform μ₂ ξ‖ ≤ 1 := by
    simpa [Measure.real_def] using norm_measureFourierTransform_le μ₂ ξ
  have hsub : ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2 ≤ 4 := by
    have htr : ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le

/-- Fourier representation of the signed logarithmic energy for compactly supported atomless
probability measures on `EuclideanSpace ℝ (Fin 2)` with finite logarithmic energies. -/
theorem logSignedEnergy_fourier_lintegral
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [NoAtoms μ₁] [NoAtoms μ₂]
    {R : ℝ} (hR : 0 < R)
    (hsupp₁ : μ₁ (Metric.closedBall 0 R)ᶜ = 0) (hsupp₂ : μ₂ (Metric.closedBall 0 R)ᶜ = 0)
    (hint₁₁ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₁))
    (hint₁₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₂))
    (hint₂₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₂.prod μ₂)) :
    0 ≤ logSignedEnergy μ₁ μ₂ ∧
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ) *
          ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2) =
        ENNReal.ofReal (2 * Real.pi * logSignedEnergy μ₁ μ₂) := by
  let Rb : ℝ := 2 * R
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2
  let Ifreq : ℝ → ℝ := fun h ↦
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
      4 * Real.pi * h * (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2))
  let Iprod (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2))) (h : ℝ) : ℝ :=
    h⁻¹ * (∫ p, Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) ∂(ν₁.prod ν₂) -
      Real.exp (-Rb ^ 2 / (4 * h ^ 2)))
  have hfreq_id (h : ℝ) (hh : 0 < h) :
      Ifreq h + 2 * Iprod μ₁ μ₂ h = Iprod μ₁ μ₁ h + Iprod μ₂ μ₂ h := by
    have hpl := integral_norm_sq_sub_measureFourierTransform_gaussian μ₁ μ₂ hh
    have hm11 : ∫ p, Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) ∂(μ₁.prod μ₁) =
        ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ₁ ∂μ₁ :=
      integral_prod _ (integrable_exp_neg_dist_sq_prod μ₁ μ₁ h)
    have hm12 : ∫ p, Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) ∂(μ₁.prod μ₂) =
        ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ₂ ∂μ₁ :=
      integral_prod _ (integrable_exp_neg_dist_sq_prod μ₁ μ₂ h)
    have hm22 : ∫ p, Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) ∂(μ₂.prod μ₂) =
        ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ₂ ∂μ₂ :=
      integral_prod _ (integrable_exp_neg_dist_sq_prod μ₂ μ₂ h)
    dsimp only [Ifreq, Iprod]
    rw [integral_const_mul, hpl, hm11, hm12, hm22]
    have h4pi : 4 * Real.pi * h * (4 * Real.pi * h ^ 2)⁻¹ = h⁻¹ := by
      field_simp [Real.pi_ne_zero, hh.ne']
    rw [← mul_assoc, h4pi]
    ring
  have hfreq_nonneg (h : ℝ) (hh : 0 < h) : 0 ≤ Ifreq h := by
    dsimp only [Ifreq]
    exact integral_nonneg fun ξ ↦ mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hprod_nonneg (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [NoAtoms ν₂]
      (hs₁ : ν₁ (Metric.closedBall 0 R)ᶜ = 0) (hs₂ : ν₂ (Metric.closedBall 0 R)ᶜ = 0)
      (h : ℝ) (hh : 0 < h) : 0 ≤ Iprod ν₁ ν₂ h := by
    dsimp only [Iprod]
    refine mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr ?_)
    have hprob : ∫ _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        Real.exp (-Rb ^ 2 / (4 * h ^ 2)) ∂(ν₁.prod ν₂) = Real.exp (-Rb ^ 2 / (4 * h ^ 2)) := by
      simp [integral_const, Measure.real_def]
    rw [← hprob]
    refine integral_mono_ae (integrable_const _) (integrable_exp_neg_dist_sq_prod ν₁ ν₂ h) ?_
    refine (ae_dist_pos_le_of_supp ν₁ ν₂ hs₁ hs₂).mono fun p hp ↦ Real.exp_le_exp.mpr ?_
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    exact sq_le_sq' (by linarith [hp.1]) hp.2
  have heq_enn (h : ℝ) (hh : h ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal (Ifreq h) + 2 * ENNReal.ofReal (Iprod μ₁ μ₂ h) =
        ENNReal.ofReal (Iprod μ₁ μ₁ h) + ENNReal.ofReal (Iprod μ₂ μ₂ h) := by
    have hh_pos : 0 < h := hh
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (hfreq_nonneg h hh_pos)
        (mul_nonneg zero_le_two (hprod_nonneg μ₁ μ₂ hsupp₁ hsupp₂ h hh_pos)),
      ← ENNReal.ofReal_add (hprod_nonneg μ₁ μ₁ hsupp₁ hsupp₁ h hh_pos)
        (hprod_nonneg μ₂ μ₂ hsupp₂ hsupp₂ h hh_pos),
      hfreq_id h hh_pos]
  have hfreq_meas : Measurable (Function.uncurry fun h (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      ENNReal.ofReal (4 * Real.pi * h * (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) :=
    Measurable.ennreal_ofReal ((measurable_const.mul measurable_fst).mul
      (((((continuous_measureFourierTransform μ₁).sub
        (continuous_measureFourierTransform μ₂)).norm.pow 2).comp continuous_snd).measurable.mul
        (Measurable.exp ((measurable_const.mul (measurable_fst.pow_const 2)).mul
          ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))))
  have hfreq_lint :
      ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (Ifreq h) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ) * G ξ) := by
    have h1 (h : ℝ) (hh : h ∈ Set.Ioi (0 : ℝ)) :
        ENNReal.ofReal (Ifreq h) = ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (4 * Real.pi * h *
            (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2))) := by
      have hh_pos : 0 < h := hh
      exact ofReal_integral_eq_lintegral_ofReal
        ((integrable_norm_sq_sub_measureFourier_gaussian μ₁ μ₂ hh_pos).const_mul _)
        (ae_of_all _ fun ξ ↦ mul_nonneg (by positivity)
          (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    rw [setLIntegral_congr_fun measurableSet_Ioi h1,
      lintegral_lintegral_swap hfreq_meas.aemeasurable]
    have hae_ξ : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (4 * Real.pi * h *
          (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) =ᵐ[volume]
        fun ξ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ) * G ξ) := by
      refine (by simp [ae_iff] : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0).mono fun ξ hξ ↦ ?_
      dsimp only
      have hpull : (fun h : ℝ ↦ ENNReal.ofReal (4 * Real.pi * h *
          (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) =
          fun h ↦ ENNReal.ofReal (G ξ) * ENNReal.ofReal (4 * Real.pi * h *
            Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) := by
        ext h
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
      rw [hpull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_freq_gaussian hξ,
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, mul_inv]
      ring
    rw [lintegral_congr_ae hae_ξ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let L₁₁ := Real.log Rb - ∫ p, Real.log (dist p.1 p.2) ∂(μ₁.prod μ₁)
  let L₁₂ := Real.log Rb - ∫ p, Real.log (dist p.1 p.2) ∂(μ₁.prod μ₂)
  let L₂₂ := Real.log Rb - ∫ p, Real.log (dist p.1 p.2) ∂(μ₂.prod μ₂)
  have hI_meas (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
      Measurable (fun h : ℝ ↦ ENNReal.ofReal (Iprod ν₁ ν₂ h)) := by
    have hsm : StronglyMeasurable (Function.uncurry fun (h : ℝ)
        (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
        Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2))) :=
      (Measurable.exp (((continuous_dist.measurable.comp measurable_snd).pow_const 2).neg.div
        (measurable_const.mul (measurable_fst.pow_const 2)))).stronglyMeasurable
    exact Measurable.ennreal_ofReal (measurable_id.inv.mul
      (hsm.integral_prod_right.measurable.sub
        (Measurable.exp (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))))
  have hIf_meas : Measurable (fun h : ℝ ↦ ENNReal.ofReal (Ifreq h)) := by
    have hsm : StronglyMeasurable (Function.uncurry fun (h : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
        4 * Real.pi * h * (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2))) :=
      ((measurable_const.mul measurable_fst).mul
        (((((continuous_measureFourierTransform μ₁).sub
          (continuous_measureFourierTransform μ₂)).norm.pow 2).comp continuous_snd).measurable.mul
          (Measurable.exp ((measurable_const.mul (measurable_fst.pow_const 2)).mul
            ((continuous_norm.measurable.comp measurable_snd).pow_const 2))))).stronglyMeasurable
    exact Measurable.ennreal_ofReal hsm.integral_prod_right.measurable
  have hsum_lint :
      (∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (Ifreq h)) +
          2 * ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (Iprod μ₁ μ₂ h) =
        (∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (Iprod μ₁ μ₁ h)) +
          ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (Iprod μ₂ μ₂ h) := by
    rw [← lintegral_const_mul _ (hI_meas μ₁ μ₂),
      ← lintegral_add_left hIf_meas, ← lintegral_add_left (hI_meas μ₁ μ₁)]
    exact setLIntegral_congr_fun measurableSet_Ioi heq_enn
  rw [hfreq_lint, lintegral_Ioi_space_diff_prod μ₁ μ₂ hR hsupp₁ hsupp₂ hint₁₂,
    lintegral_Ioi_space_diff_prod μ₁ μ₁ hR hsupp₁ hsupp₁ hint₁₁,
    lintegral_Ioi_space_diff_prod μ₂ μ₂ hR hsupp₂ hsupp₂ hint₂₂] at hsum_lint
  have hL_nonneg (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [NoAtoms ν₂]
      (hs₁ : ν₁ (Metric.closedBall 0 R)ᶜ = 0) (hs₂ : ν₂ (Metric.closedBall 0 R)ᶜ = 0)
      (hint : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.log (dist p.1 p.2)) (ν₁.prod ν₂)) :
      0 ≤ Real.log Rb - ∫ p, Real.log (dist p.1 p.2) ∂(ν₁.prod ν₂) := by
    have hprob : ∫ _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        Real.log Rb ∂(ν₁.prod ν₂) = Real.log Rb := by
      simp [integral_const, Measure.real_def]
    rw [← hprob, ← integral_sub (integrable_const _) hint]
    refine integral_nonneg_of_ae ((ae_dist_pos_le_of_supp ν₁ ν₂ hs₁ hs₂).mono fun p hp ↦ ?_)
    exact sub_nonneg.mpr (Real.log_le_log hp.1 hp.2)
  have hL11_nonneg : 0 ≤ L₁₁ := hL_nonneg μ₁ μ₁ hsupp₁ hsupp₁ hint₁₁
  have hL12_nonneg : 0 ≤ L₁₂ := hL_nonneg μ₁ μ₂ hsupp₁ hsupp₂ hint₁₂
  have hL22_nonneg : 0 ≤ L₂₂ := hL_nonneg μ₂ μ₂ hsupp₂ hsupp₂ hint₂₂
  have hL_diff : L₁₁ + L₂₂ - 2 * L₁₂ = logSignedEnergy μ₁ μ₂ := by
    dsimp only [L₁₁, L₁₂, L₂₂]
    rw [logSignedEnergy_def]
    ring
  have h2_mul : (2 : ℝ≥0∞) * ENNReal.ofReal L₁₂ = ENNReal.ofReal (2 * L₁₂) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  change (ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ) * G ξ)) +
      2 * ENNReal.ofReal L₁₂ = ENNReal.ofReal L₁₁ + ENNReal.ofReal L₂₂ at hsum_lint
  rw [h2_mul, ← ENNReal.ofReal_add hL11_nonneg hL22_nonneg] at hsum_lint
  have h2L_le : 2 * L₁₂ ≤ L₁₁ + L₂₂ := by
    have hle : ENNReal.ofReal (2 * L₁₂) ≤ ENNReal.ofReal (L₁₁ + L₂₂) := by
      rw [← hsum_lint]
      exact le_add_self
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hL11_nonneg hL22_nonneg)).mp hle
  have hlog_nonneg : 0 ≤ logSignedEnergy μ₁ μ₂ := by linarith
  refine ⟨hlog_nonneg, ?_⟩
  have heq_sub :
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ) * G ξ) =
        ENNReal.ofReal (logSignedEnergy μ₁ μ₂) := by
    have h1 := congrArg (· - ENNReal.ofReal (2 * L₁₂)) hsum_lint
    rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_sub _ (mul_nonneg zero_le_two hL12_nonneg), hL_diff] at h1
    exact h1
  calc ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ) * G ξ)
      = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ) * G ξ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (logSignedEnergy μ₁ μ₂) := by rw [heq_sub]
    _ = ENNReal.ofReal (2 * Real.pi * logSignedEnergy μ₁ μ₂) :=
        (ENNReal.ofReal_mul (by positivity)).symm

/-- Nonnegativity of `logSignedEnergy μ₁ μ₂` for compactly supported atomless probability
measures with finite logarithmic self- and mutual-energies. -/
theorem logSignedEnergy_nonneg
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [NoAtoms μ₁] [NoAtoms μ₂]
    {R : ℝ} (hR : 0 < R)
    (hsupp₁ : μ₁ (Metric.closedBall 0 R)ᶜ = 0) (hsupp₂ : μ₂ (Metric.closedBall 0 R)ᶜ = 0)
    (hint₁₁ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₁))
    (hint₁₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₂))
    (hint₂₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₂.prod μ₂)) :
    0 ≤ logSignedEnergy μ₁ μ₂ :=
  (logSignedEnergy_fourier_lintegral μ₁ μ₂ hR hsupp₁ hsupp₂ hint₁₁ hint₁₂ hint₂₂).1

end LogPlancherel

end PaperLib.Fourier
