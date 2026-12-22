module

public import PaperLib.Analysis.ODE.PainleveI.StokesMultipliers
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivative Estimates for Painlevé I Ray Volterra Kernels

This module provides the elementary complex, integral, and perturbative kernel estimates used to
differentiate the canonical ray Volterra operator $K(x)$ with respect to the Painlevé I variable
$x$ along a holomorphic solution $y''(x) = 6 y(x)^2 - x$.

## Main results

- `norm_cexp_sub_one_sub_le`: $\|e^z - 1 - z\| \le \|z\|^2 e^{\|z\|}$.
- `integral_Ioi_sq_mul_exp_neg_sub`: $\int_r^\infty (s - r)^2 e^{-c(s - r)}\,ds = 2 / c^3$.
- `stokesU_sq_add_norm_ge`: half-plane lower bound for $\|u_1^2 + u_2^2\|$.
- `laxPhaseDeriv_sub_identity`: exact algebraic identity for $\Phi'_x - \Phi'_{x_0}$.
- `hasDerivAt_x_gauge_defect`: exact $x$-derivative defect of $\psi = e^{-\Phi} T(u) m$.
- `stokesRay_q_diff_bounds`: Lipschitz and second-order Taylor bounds for $q_\pm(x, s)$.
- `stokesRay_phase_diff_bounds`: Lipschitz and second-order Taylor bounds for the phase
  difference $\Delta(r, s) = 2((\Phi_x(r) - \Phi_x(s)) - (\Phi_{x_0}(r) - \Phi_{x_0}(s)))$.
- `stokesRay_kernel_diff_fst_le`: integral bound for the first component of
  $K(x_0 + h) - K(x_0) - h K'$.

## References

- A. A. Kapaev, *Asymptotic behavior of the solutions of the Painlevé equation of the first
  kind*, Differential Equations **24** (1988), no. 10, 1107–1115.
- M. Jimbo, T. Miwa, and K. Ueno, *Monodromy preserving deformation of linear ordinary
  differential equations with rational coefficients. I*, Physica D **2** (1981), 306–352.
- A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov, *Painlevé Transcendents: The
  Riemann–Hilbert Approach*, Mathematical Surveys and Monographs, vol. 128, AMS, 2006.
-/

open Complex Filter MeasureTheory Set Topology

namespace PaperLib.Analysis.PainleveI

public section

/-! ### 1. Elementary Complex, Integral, and Algebraic Auxiliary Bounds -/

section AuxBounds

/-- Second-order Taylor remainder bound for the complex exponential:
$\|e^z - 1 - z\| \le \|z\|^2 e^{\|z\|}$ for all $z \in \mathbb{C}$. -/
lemma norm_cexp_sub_one_sub_le (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  have h1 : ∀ w : ℂ, ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    intro w
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := by
      intro t _
      have hlin : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_comm] using hlin.cexp
    have hcont : ContinuousOn (fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * w)) (uIcc 0 1) :=
      (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable)
    have hval : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
      simpa using hftc.symm
    rw [hval]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖ * Real.exp ‖w‖)
      (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * w))
      (fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
        calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
          _ = |t| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = t * ‖w‖ := by rw [abs_of_nonneg ht.1.le]
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
          _ = ‖w‖ := one_mul _)
    simpa using hbd
  have hd2 : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * z) - (τ : ℂ) * z)
        (z * (Complex.exp ((t : ℂ) * z) - 1)) t := by
    intro t _
    have hlin : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    refine (hlin.cexp.sub hlin).congr_deriv ?_; ring
  have hcont2 : ContinuousOn (fun t : ℝ ↦ z * (Complex.exp ((t : ℂ) * z) - 1)) (uIcc 0 1) :=
    (continuous_const.mul
      ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).continuousOn
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hcont2.intervalIntegrable
  have hval2 : Complex.exp z - 1 - z = ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) - 1) := by
    have : Complex.exp ((1 : ℝ) * z) - (1 : ℝ) * z -
        (Complex.exp ((0 : ℝ) * z) - (0 : ℝ) * z) = Complex.exp z - 1 - z := by simp; ring
    rw [← this]; exact hftc2.symm
  rw [hval2]
  have hbd2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z‖ ^ 2 * Real.exp ‖z‖)
    (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ z * (Complex.exp ((t : ℂ) * z) - 1))
    (fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      have htw : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
        exact le_trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)) (one_mul _).le
      calc ‖z‖ * ‖Complex.exp ((t : ℂ) * z) - 1‖
        _ ≤ ‖z‖ * (‖(t : ℂ) * z‖ * Real.exp ‖(t : ℂ) * z‖) :=
            mul_le_mul_of_nonneg_left (h1 _) (norm_nonneg z)
        _ ≤ ‖z‖ * (‖z‖ * Real.exp ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul htw (Real.exp_le_exp.mpr htw) (Real.exp_pos _).le (norm_nonneg z))
              (norm_nonneg z)
        _ = ‖z‖ ^ 2 * Real.exp ‖z‖ := by ring)
  simpa using hbd2

/-- Exact improper integral $\int_r^\infty (s - r)^2 e^{-c(s - r)}\,ds = 2 / c^3$ for $c > 0$. -/
lemma integral_Ioi_sq_mul_exp_neg_sub {c r : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ (s - r) ^ 2 * Real.exp (-c * (s - r))) (Ioi r) ∧
    ∫ s in Ioi r, (s - r) ^ 2 * Real.exp (-c * (s - r)) = 2 / c ^ 3 := by
  let F : ℝ → ℝ := fun t ↦
    -(c ^ 2 * (t - r) ^ 2 + 2 * c * (t - r) + 2) * Real.exp (-c * (t - r)) / c ^ 3
  have hd : ∀ s ∈ Ici r, HasDerivAt F ((s - r) ^ 2 * Real.exp (-c * (s - r))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ t - r) 1 s := (hasDerivAt_id s).sub_const r
    have hpoly : HasDerivAt (fun t : ℝ ↦ -(c ^ 2 * (t - r) ^ 2 + 2 * c * (t - r) + 2))
        (-(c ^ 2 * (2 * (s - r) ^ 1 * 1) + 2 * c * 1)) s :=
      ((((h1.pow 2).const_mul (c ^ 2)).add (h1.const_mul (2 * c))).add_const 2).neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * (t - r)))
        (Real.exp (-c * (s - r)) * (-c)) s := by
      simpa using (h1.const_mul (-c)).exp
    refine ((hpoly.mul hexp).div_const (c ^ 3)).congr_deriv ?_
    have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc.ne'
    field_simp [hc.ne', hc3]; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hpow1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hpow0 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hlin : Tendsto (fun t : ℝ ↦ c * (t - r)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-r) tendsto_id).const_mul_atTop hc
    have hcomb : Tendsto (fun u : ℝ ↦ -(u ^ 2 * Real.exp (-u) +
        2 * (u * Real.exp (-u)) + 2 * Real.exp (-u)) / c ^ 3) atTop (𝓝 0) := by
      simpa using (((hpow2.add (hpow1.const_mul 2)).add (hpow0.const_mul 2)).neg).div_const (c ^ 3)
    refine (hcomb.comp hlin).congr fun t ↦ ?_
    dsimp only [Function.comp_def, F]
    have hneg : -(c * (t - r)) = -c * (t - r) := by ring
    rw [hneg]; ring
  have hint : IntegrableOn (fun s : ℝ ↦ (s - r) ^ 2 * Real.exp (-c * (s - r))) (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' hd (fun s _ ↦ by positivity) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  dsimp [F]; simp; ring

/-- Half-plane lower bound for sums of squares of `stokesU`: if both
$e_k^{-1}(\zeta + 2 y_1)$ and $e_k^{-1}(\zeta + 2 y_2)$ lie in the right half-plane, then
$\frac{1}{2}(\|u_1^2\| + \|u_2^2\|) \le \|u_1^2 + u_2^2\|$. -/
lemma stokesU_sq_add_norm_ge (k : ℤ) {y₁ y₂ ζ : ℂ}
    (h1 : 0 < ((stokesDir k)⁻¹ * (ζ + 2 * y₁)).re)
    (h2 : 0 < ((stokesDir k)⁻¹ * (ζ + 2 * y₂)).re) :
    (1 / 2 : ℝ) * (‖stokesU k y₁ ζ ^ 2‖ + ‖stokesU k y₂ ζ ^ 2‖) ≤
      ‖stokesU k y₁ ζ ^ 2 + stokesU k y₂ ζ ^ 2‖ := by
  have hre_half : ∀ w : ℂ, 0 < w.re →
      (1 / 2 : ℝ) * ‖(w ^ (1 / 4 : ℂ)) ^ 2‖ ≤ ((w ^ (1 / 4 : ℂ)) ^ 2).re := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0] at hw; simp at hw
    have hcp : (w ^ (1 / 4 : ℂ)) ^ 2 = w ^ (1 / 2 : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.cpow_def_of_ne_zero hw_ne,
        ← exp_natCast_mul]
      congr 1; push_cast; ring
    rw [hcp]
    have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.log]
    have hre_eq : (Complex.exp ((↑(Real.log ‖w‖) + ↑w.arg * Complex.I) * (1 / 2 : ℂ))).re =
        Real.exp (Real.log ‖w‖ / 2) * Real.cos (w.arg / 2) := by
      have harg_s : ((↑(Real.log ‖w‖) + ↑w.arg * Complex.I) * (1 / 2 : ℂ)).re =
          Real.log ‖w‖ / 2 := by simp [Complex.mul_re]; ring
      have him_s : ((↑(Real.log ‖w‖) + ↑w.arg * Complex.I) * (1 / 2 : ℂ)).im =
          w.arg / 2 := by simp [Complex.mul_im]; ring
      rw [Complex.exp_re, harg_s, him_s]
    have hnorm_eq : ‖Complex.exp ((↑(Real.log ‖w‖) + ↑w.arg * Complex.I) * (1 / 2 : ℂ))‖ =
        Real.exp (Real.log ‖w‖ / 2) := by
      rw [Complex.norm_exp]
      have harg_s : ((↑(Real.log ‖w‖) + ↑w.arg * Complex.I) * (1 / 2 : ℂ)).re =
          Real.log ‖w‖ / 2 := by simp [Complex.mul_re]; ring
      rw [harg_s]
    rw [hre_eq, hnorm_eq]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (w.arg / 2) := by
      have habs : |w.arg / 2| < Real.pi / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hlt : Real.cos (Real.pi / 3) < Real.cos |w.arg / 2| :=
        Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three, Real.cos_abs] at hlt
      exact hlt.le
    calc (1 / 2 : ℝ) * Real.exp (Real.log ‖w‖ / 2)
      _ ≤ Real.cos (w.arg / 2) * Real.exp (Real.log ‖w‖ / 2) :=
          mul_le_mul_of_nonneg_right hcos_ge (Real.exp_pos _).le
      _ = Real.exp (Real.log ‖w‖ / 2) * Real.cos (w.arg / 2) := mul_comm _ _
  let w₁ : ℂ := (stokesDir k)⁻¹ * (ζ + 2 * y₁)
  let w₂ : ℂ := (stokesDir k)⁻¹ * (ζ + 2 * y₂)
  let z₁ : ℂ := (w₁ ^ (1 / 4 : ℂ)) ^ 2
  let z₂ : ℂ := (w₂ ^ (1 / 4 : ℂ)) ^ 2
  have hu1 : stokesU k y₁ ζ ^ 2 = stokesUPref k ^ 2 * z₁ := by
    rw [stokesU_def]; dsimp [z₁, w₁]; ring
  have hu2 : stokesU k y₂ ζ ^ 2 = stokesUPref k ^ 2 * z₂ := by
    rw [stokesU_def]; dsimp [z₂, w₂]; ring
  have hp : ‖stokesUPref k ^ 2‖ = 1 := by rw [norm_pow, norm_stokesUPref, one_pow]
  rw [hu1, hu2, ← mul_add, norm_mul, norm_mul, norm_mul, hp, one_mul, one_mul, one_mul]
  calc (1 / 2 : ℝ) * (‖z₁‖ + ‖z₂‖)
    _ = (1 / 2 : ℝ) * ‖z₁‖ + (1 / 2 : ℝ) * ‖z₂‖ := by ring
    _ ≤ z₁.re + z₂.re := add_le_add (hre_half w₁ h1) (hre_half w₂ h2)
    _ = (z₁ + z₂).re := (Complex.add_re z₁ z₂).symm
    _ ≤ ‖z₁ + z₂‖ := Complex.re_le_norm _

/-- Exact algebraic difference identity for `laxPhaseDeriv`: when $u^4 = \zeta + 2 y$ and
$u_0^4 = \zeta + 2 y_0$, letting $a = u^2$, $b = u_0^2$, $d = y - y_0$, and $h = x - x_0$,
$$\Phi'_{x}(\zeta) - \Phi'_{x_0}(\zeta)
  = -\frac{h}{2 a} - \frac{y''_0 (a - b)}{2 a b} - (a - b)^2 (a + 2 b)
    - \frac{3 y_0 (a - b)^2}{a} + \frac{3 d^2}{a}.$$ -/
lemma laxPhaseDeriv_sub_identity {x x₀ y y₀ ζ u u₀ : ℂ}
    (hu : u ≠ 0) (hu₀ : u₀ ≠ 0) (hu4 : u ^ 4 = ζ + 2 * y) (hu₀4 : u₀ ^ 4 = ζ + 2 * y₀) :
    let a := u ^ 2
    let b := u₀ ^ 2
    let d := y - y₀
    let h := x - x₀
    laxPhaseDeriv y (6 * y ^ 2 - x) u ζ - laxPhaseDeriv y₀ (6 * y₀ ^ 2 - x₀) u₀ ζ =
      -h / (2 * a) - (6 * y₀ ^ 2 - x₀) * (a - b) / (2 * a * b) -
        (a - b) ^ 2 * (a + 2 * b) - 3 * y₀ * (a - b) ^ 2 / a + 3 * d ^ 2 / a := by
  intro a b d h
  have ha : a ≠ 0 := pow_ne_zero 2 hu
  have hb : b ≠ 0 := pow_ne_zero 2 hu₀
  have hζ : ζ = b ^ 2 - 2 * y₀ := by
    dsimp [b]; linear_combination -hu₀4
  have hy_eq : y = y₀ + (a ^ 2 - b ^ 2) / 2 := by
    dsimp [a, b]; linear_combination -(hu4 - hu₀4) / 2
  have hd_eq : d = (a ^ 2 - b ^ 2) / 2 := by
    dsimp [d]; rw [hy_eq]; ring
  have hx_eq : x = x₀ + h := by dsimp [h]; ring
  rw [laxPhaseDeriv_def, laxPhaseDeriv_def]
  change 2 * a * (ζ - y) + (6 * y ^ 2 - x) / (2 * a) -
      (2 * b * (ζ - y₀) + (6 * y₀ ^ 2 - x₀) / (2 * b)) = _
  rw [hζ, hy_eq, hd_eq, hx_eq]
  field_simp [ha, hb]
  ring

/-- Exact gauge-transformed defect formula at a point $\zeta$ along ray $k$: if
$\psi(x) = e^{-\Phi(x)} T(u(x)) m(x)$ with $u(x)^4 = \zeta + 2 y(x)$ and $y'' = 6 y^2 - x$, then
$e^{\Phi} T(u)^{-1}(\partial_x \psi - B(y, \zeta)\psi)$ equals
$$\Bigl((2 u^2 - \tfrac{y' y''}{u^2}) m_1 + \tfrac{y'}{2 u^4} m_2 + m_1',\;
  \tfrac{y'}{2 u^4} m_1 - \tfrac{y' y''}{u^2} m_2 + m_2'\Bigr).$$ -/
lemma hasDerivAt_x_gauge_defect {y u φ : ℂ → ℂ} {m : ℂ → ℂ × ℂ} {ζ x₀ : ℂ}
    {m' : ℂ × ℂ}
    (hy1 : HasDerivAt y (deriv y x₀) x₀)
    (hy3 : HasDerivAt (fun x ↦ 6 * (y x) ^ 2 - x) (12 * y x₀ * deriv y x₀ - 1) x₀)
    (hu_ne : u x₀ ≠ 0) (hu4 : (u x₀) ^ 4 = ζ + 2 * y x₀)
    (hu : HasDerivAt u (2 * deriv y x₀ * u x₀ / (4 * (ζ + 2 * y x₀))) x₀)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x = laxPhase (y x) (6 * (y x) ^ 2 - x) (u x) ζ)
    (hm : HasDerivAt m m' x₀) :
    let ψ : ℂ → ℂ × ℂ := fun x ↦ Complex.exp (-φ x) • laxGaugeT (u x) (m x)
    let u₀ := u x₀
    let yp₀ := deriv y x₀
    let ypp₀ := 6 * (y x₀) ^ 2 - x₀
    let m₀ := m x₀
    let defVec : ℂ × ℂ :=
      ((2 * u₀ ^ 2 - yp₀ * ypp₀ / u₀ ^ 2) * m₀.1 + yp₀ / (2 * u₀ ^ 4) * m₀.2 + m'.1,
       yp₀ / (2 * u₀ ^ 4) * m₀.1 - yp₀ * ypp₀ / u₀ ^ 2 * m₀.2 + m'.2)
    HasDerivAt ψ
      (laxB (y x₀) ζ (ψ x₀) + Complex.exp (-φ x₀) • laxGaugeT u₀ defVec) x₀ := by
  intro ψ u₀ yp₀ ypp₀ m₀ defVec
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have h2ne : s2 ≠ 0 := by
    dsimp [s2]; exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hφ_d : HasDerivAt φ (-u₀ ^ 2 + yp₀ * ypp₀ / u₀ ^ 2) x₀ :=
    (hasDerivAt_laxPhase_x hy1 hy3 hu_ne hu4 hu).congr_of_eventuallyEq hφ
  have hexp_d : HasDerivAt (fun x ↦ Complex.exp (-φ x))
      (-(-u₀ ^ 2 + yp₀ * ypp₀ / u₀ ^ 2) * Complex.exp (-φ x₀)) x₀ := by
    simpa [mul_comm] using hφ_d.neg.cexp
  have hm1_d : HasDerivAt (fun x ↦ (m x).1) m'.1 x₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x₀ hm
  have hm2_d : HasDerivAt (fun x ↦ (m x).2) m'.2 x₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x₀ hm
  have hu_inv_d : HasDerivAt (fun x ↦ (u x)⁻¹)
      (-(2 * yp₀ * u₀ / (4 * (ζ + 2 * y x₀))) / u₀ ^ 2) x₀ := hu.inv hu_ne
  let u' : ℂ := 2 * yp₀ * u₀ / (4 * (ζ + 2 * y x₀))
  have hT_d : HasDerivAt (fun x ↦ laxGaugeT (u x) (m x))
      (((u' * (m₀.1 + m₀.2) + u₀ * (m'.1 + m'.2)) / s2),
       (((-u' / u₀ ^ 2) * (m₀.1 - m₀.2) + u₀⁻¹ * (m'.1 - m'.2)) / s2)) x₀ := by
    have h1 : HasDerivAt (fun x ↦ (laxGaugeT (u x) (m x)).1)
        ((u' * (m₀.1 + m₀.2) + u₀ * (m'.1 + m'.2)) / s2) x₀ := by
      have heq : (fun x ↦ (laxGaugeT (u x) (m x)).1) =
          fun x ↦ u x * ((m x).1 + (m x).2) / s2 := by
        funext x; simp [laxGaugeT_def, s2, div_eq_mul_inv]; ring
      rw [heq]; exact (hu.mul (hm1_d.add hm2_d)).div_const s2
    have h2 : HasDerivAt (fun x ↦ (laxGaugeT (u x) (m x)).2)
        (((-u' / u₀ ^ 2) * (m₀.1 - m₀.2) + u₀⁻¹ * (m'.1 - m'.2)) / s2) x₀ := by
      have heq : (fun x ↦ (laxGaugeT (u x) (m x)).2) =
          fun x ↦ (u x)⁻¹ * ((m x).1 - (m x).2) / s2 := by
        funext x; simp [laxGaugeT_def, s2, div_eq_mul_inv]; ring
      rw [heq]; exact (hu_inv_d.mul (hm1_d.sub hm2_d)).div_const s2
    exact h1.prodMk h2
  have hψ_d := hexp_d.smul hT_d
  refine hψ_d.congr_deriv ?_
  have hT_inv : laxB (y x₀) ζ (ψ x₀) =
      Complex.exp (-φ x₀) • laxGaugeT u₀ (-u₀ ^ 2 * m₀.1, u₀ ^ 2 * m₀.2) := by
    dsimp [ψ]
    rw [laxB_smul]
    congr 1
    rw [← laxGaugeTInv_laxB_laxGaugeT hu_ne hu4 m₀, laxGaugeT_inv_right hu_ne]
  rw [hT_inv]
  have h2ne' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := h2ne
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add, laxGaugeT_def]
    dsimp [defVec, u', u₀, m₀, s2]
    rw [← hu4]; field_simp [hu_ne, h2ne']; ring
  · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, laxGaugeT_def]
    dsimp [defVec, u', u₀, m₀, s2]
    rw [← hu4]; field_simp [hu_ne, h2ne']; ring

end AuxBounds

/-! ### 2. Perturbative Ray Kernel Bounds -/

section KernelBounds

/-- Geometric bounds along the ray $\gamma(r) = (R_0 + r) e_k$ whenever
`stokesRadius x y yp ≤ R₀`. -/
lemma stokesRay_geom_bounds (k : ℤ) {R₀ : ℝ} {x y yp : ℂ}
    (hR : stokesRadius x y yp ≤ R₀) {r : ℝ} (hr : 0 ≤ r) :
    let γ : ℂ := ((R₀ + r : ℝ) : ℂ) * stokesDir k
    (7 / 8 : ℝ) * (R₀ + r) ≤ ((stokesDir k)⁻¹ * (γ + 2 * y)).re ∧
    (stokesDir k)⁻¹ * (γ + 2 * y) ∈ Complex.slitPlane ∧
    γ + 2 * y ≠ 0 ∧
    (1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ) ≤ ‖stokesU k y γ ^ 2‖ ∧
    ‖stokesU k y γ ^ 2‖ ≤ 2 * (R₀ + r) ^ (1 / 2 : ℝ) := by
  intro γ
  have hR16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x y yp) hR
  have hpos : 0 < R₀ + r := by linarith
  have h16y : 16 * ‖y‖ + 1 ≤ R₀ := by
    have h1 := hR; rw [stokesRadius_def] at h1
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1
  have hw_re : (7 / 8 : ℝ) * (R₀ + r) ≤ ((stokesDir k)⁻¹ * (γ + 2 * y)).re := by
    have h1 : (stokesDir k)⁻¹ * (γ + 2 * y) =
        ((R₀ + r : ℝ) : ℂ) + (stokesDir k)⁻¹ * (2 * y) := by
      dsimp [γ]; rw [mul_add]; congr 1; field_simp [stokesDir_ne_zero k]
    rw [h1, Complex.add_re, Complex.ofReal_re]
    have hpert : |((stokesDir k)⁻¹ * (2 * y)).re| ≤ (R₀ + r) / 8 := by
      calc |((stokesDir k)⁻¹ * (2 * y)).re|
        _ ≤ ‖(stokesDir k)⁻¹ * (2 * y)‖ := Complex.abs_re_le_norm _
        _ = 2 * ‖y‖ := by
            rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul, norm_mul, Complex.norm_ofNat]
        _ ≤ (R₀ + r) / 8 := by linarith
    linarith [(abs_le.mp hpert).1]
  have hslit : (stokesDir k)⁻¹ * (γ + 2 * y) ∈ Complex.slitPlane :=
    Or.inl (lt_of_lt_of_le (by positivity) hw_re)
  have hadd_ne : γ + 2 * y ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero hslit (by simp [h0])
  have hγn : ‖γ‖ = R₀ + r := by
    dsimp [γ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_stokesDir, mul_one]
  have h2yn : ‖2 * y‖ ≤ (R₀ + r) / 8 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have hlo : (7 / 8 : ℝ) * (R₀ + r) ≤ ‖γ + 2 * y‖ := by
    have h := norm_sub_le (γ + 2 * y) (2 * y)
    rw [add_sub_cancel_right, hγn] at h; linarith
  have hhi : ‖γ + 2 * y‖ ≤ (9 / 8 : ℝ) * (R₀ + r) := by
    calc ‖γ + 2 * y‖ ≤ ‖γ‖ + ‖2 * y‖ := norm_add_le _ _
      _ ≤ (R₀ + r) + (R₀ + r) / 8 := by rw [hγn]; linarith
      _ = (9 / 8 : ℝ) * (R₀ + r) := by ring
  have hn : ‖stokesU k y γ ^ 2‖ = ‖γ + 2 * y‖ ^ (1 / 2 : ℝ) := by
    rw [norm_pow, norm_stokesU k y γ, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  refine ⟨hw_re, hslit, hadd_ne, ?_, ?_⟩
  · rw [hn]
    calc (1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ)
      _ ≤ (7 / 8 : ℝ) ^ (1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ) := by
          gcongr
          rw [← Real.sqrt_eq_rpow,
            show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
      _ = ((7 / 8 : ℝ) * (R₀ + r)) ^ (1 / 2 : ℝ) := (Real.mul_rpow (by norm_num) hpos.le).symm
      _ ≤ ‖γ + 2 * y‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hlo (by norm_num)
  · rw [hn]
    calc ‖γ + 2 * y‖ ^ (1 / 2 : ℝ)
      _ ≤ ((9 / 8 : ℝ) * (R₀ + r)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hhi (by norm_num)
      _ = (9 / 8 : ℝ) ^ (1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hpos.le
      _ ≤ 2 * (R₀ + r) ^ (1 / 2 : ℝ) := by
          gcongr
          rw [← Real.sqrt_eq_rpow,
            show (2 : ℝ) = Real.sqrt 4 by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)

/-- Difference bound on $u(x, t)^2 - u(x_0, t)^2$ along ray $k$. -/
lemma stokesRay_u2_diff_le (k : ℤ) {R₀ : ℝ} {x x₀ yx y₀ ypx yp₀ h : ℂ} {Ly : ℝ}
    (hRx : stokesRadius x yx ypx ≤ R₀) (hR₀ : stokesRadius x₀ y₀ yp₀ ≤ R₀)
    (hyl : ‖yx - y₀‖ ≤ Ly * ‖h‖) (hLy : 0 ≤ Ly) {t : ℝ} (ht : 0 ≤ t) :
    let γ : ℂ := ((R₀ + t : ℝ) : ℂ) * stokesDir k
    ‖stokesU k yx γ ^ 2 - stokesU k y₀ γ ^ 2‖ ≤ 4 * Ly * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
  intro γ
  have hR16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x₀ y₀ yp₀) hR₀
  have hpos_t : 0 < R₀ + t := by linarith
  have gx := stokesRay_geom_bounds k hRx ht
  have g0 := stokesRay_geom_bounds k hR₀ ht
  set a := stokesU k yx γ ^ 2
  set b := stokesU k y₀ γ ^ 2
  have ha4 : a ^ 2 = γ + 2 * yx := by
    dsimp [a]; rw [← pow_mul]; exact stokesU_pow_four k gx.2.2.1
  have hb4 : b ^ 2 = γ + 2 * y₀ := by
    dsimp [b]; rw [← pow_mul]; exact stokesU_pow_four k g0.2.2.1
  have hsum_lo : (1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ) ≤ ‖a + b‖ := by
    have h1 := stokesU_sq_add_norm_ge k (lt_of_lt_of_le (by positivity) gx.1)
      (lt_of_lt_of_le (by positivity) g0.1)
    linarith [gx.2.2.2.1, g0.2.2.2.1]
  have hsum_ne : a + b ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hsum_lo; linarith [Real.rpow_pos_of_pos hpos_t (1 / 2 : ℝ)]
  have hdiff_eq : a - b = 2 * (yx - y₀) / (a + b) := by
    rw [eq_div_iff hsum_ne]; linear_combination ha4 - hb4
  rw [hdiff_eq, norm_div, norm_mul, Complex.norm_ofNat, Real.rpow_neg hpos_t.le, ← div_eq_mul_inv]
  calc 2 * ‖yx - y₀‖ / ‖a + b‖
    _ ≤ 2 * (Ly * ‖h‖) / ((1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ)) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) hsum_lo
    _ = 4 * Ly * ‖h‖ / (R₀ + t) ^ (1 / 2 : ℝ) := by ring

/-- Pointwise Lipschitz and second-order Taylor remainder bounds for the ray potentials
$q_\pm(x, s)$ along ray $k$. -/
lemma stokesRay_q_diff_bounds (k : ℤ) {R₀ : ℝ} {x x₀ yx y₀ ypx yp₀ yppp₀ h : ℂ}
    {Ly Lyp Lypp η : ℝ}
    (hRx : stokesRadius x yx ypx ≤ R₀) (hR₀ : stokesRadius x₀ y₀ yp₀ ≤ R₀)
    (hLy : 0 ≤ Ly) (hη : 0 < η) (hhη : ‖h‖ ≤ η)
    (hyl : ‖yx - y₀‖ ≤ Ly * ‖h‖) (hypl : ‖ypx - yp₀‖ ≤ Lyp * ‖h‖)
    (hyppl : ‖(6 * yx ^ 2 - x) - (6 * y₀ ^ 2 - x₀)‖ ≤ Lypp * ‖h‖)
    (hyo : ‖yx - y₀ - h * yp₀‖ ≤ η * ‖h‖)
    (hypo : ‖ypx - yp₀ - h * (6 * y₀ ^ 2 - x₀)‖ ≤ η * ‖h‖)
    (hyppo : ‖(6 * yx ^ 2 - x) - (6 * y₀ ^ 2 - x₀) - h * yppp₀‖ ≤ η * ‖h‖)
    {s : ℝ} (hs : 0 ≤ s) :
    let γ : ℂ := ((R₀ + s : ℝ) : ℂ) * stokesDir k
    let ypp₀ : ℂ := 6 * y₀ ^ 2 - x₀
    let ux := stokesU k yx γ
    let u₀ := stokesU k y₀ γ
    let q₁x := stokesDir k * laxQPlus yx ypx (6 * yx ^ 2 - x) ux γ
    let q₁₀ := stokesDir k * laxQPlus y₀ yp₀ ypp₀ u₀ γ
    let q₂x := stokesDir k * laxQMinus yx ypx (6 * yx ^ 2 - x) ux γ
    let q₂₀ := stokesDir k * laxQMinus y₀ yp₀ ypp₀ u₀ γ
    let q₁' := stokesDir k * (ypp₀ - yppp₀ / (2 * u₀ ^ 2) +
      ypp₀ * yp₀ / (2 * u₀ ^ 6) + yp₀ / (2 * (γ + 2 * y₀) ^ 2))
    let q₂' := stokesDir k * (ypp₀ + yppp₀ / (2 * u₀ ^ 2) -
      ypp₀ * yp₀ / (2 * u₀ ^ 6) + yp₀ / (2 * (γ + 2 * y₀) ^ 2))
    let Q_rem : ℝ := 2 + 2 * ‖yppp₀‖ * Ly + 4 * ‖ypp₀‖ +
      16 * ‖ypp₀‖ * ‖yp₀‖ * Ly + 4 * ‖yp₀‖ * Ly
    ‖q₁x - q₁₀‖ ≤ (Lyp + Lypp + 4 * ‖ypp₀‖ * Ly + Ly) * ‖h‖ ∧
    ‖q₁x - q₁₀ - h * q₁'‖ ≤ Q_rem * η * ‖h‖ ∧
    ‖q₂x - q₂₀ - h * q₂'‖ ≤ Q_rem * η * ‖h‖ := by
  intro γ ypp₀ ux u₀ q₁x q₁₀ q₂x q₂₀ q₁' q₂' Q_rem
  have hR16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x₀ y₀ yp₀) hR₀
  have hpos_s : 0 < R₀ + s := by linarith
  have gx := stokesRay_geom_bounds k hRx hs
  have g0 := stokesRay_geom_bounds k hR₀ hs
  set a := ux ^ 2
  set b := u₀ ^ 2
  set d := yx - y₀
  have ha_ne : a ≠ 0 := pow_ne_zero 2 (stokesU_ne_zero k gx.2.2.1)
  have hb_ne : b ≠ 0 := pow_ne_zero 2 (stokesU_ne_zero k g0.2.2.1)
  have ha2 : a ^ 2 = γ + 2 * yx := by
    dsimp [a, ux]; rw [← pow_mul]; exact stokesU_pow_four k gx.2.2.1
  have hb2 : b ^ 2 = γ + 2 * y₀ := by
    dsimp [b, u₀]; rw [← pow_mul]; exact stokesU_pow_four k g0.2.2.1
  have hsq_ge4 : (4 : ℝ) ≤ (R₀ + s) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow,
      show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha_ge2 : (2 : ℝ) ≤ ‖a‖ := by linarith [gx.2.2.2.1]
  have hb_ge2 : (2 : ℝ) ≤ ‖b‖ := by linarith [g0.2.2.2.1]
  have hsum_lo : (1 / 2 : ℝ) * (R₀ + s) ^ (1 / 2 : ℝ) ≤ ‖a + b‖ := by
    have h1 := stokesU_sq_add_norm_ge k (lt_of_lt_of_le (by positivity) gx.1)
      (lt_of_lt_of_le (by positivity) g0.1)
    linarith [gx.2.2.2.1, g0.2.2.2.1]
  have hsum_ge2 : (2 : ℝ) ≤ ‖a + b‖ := by linarith
  have hsum_ne : a + b ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum_ge2; linarith
  have hab_s : ‖a - b‖ ≤ Ly * ‖h‖ := by
    have h1 := stokesRay_u2_diff_le k hRx hR₀ hyl hLy hs
    have hle : (R₀ + s) ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hpos_s.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hsq_ge4
    have : 4 * Ly * ‖h‖ * (R₀ + s) ^ (-(1 / 2 : ℝ)) ≤ 4 * Ly * ‖h‖ * (1 / 4) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hB2_lip : ‖(6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)‖ ≤
      (Lypp + 4 * ‖ypp₀‖ * Ly) * ‖h‖ := by
    have heq : (6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b) =
        ((6 * yx ^ 2 - x) - ypp₀) / (2 * a) - ypp₀ * (a - b) / (2 * a * b) := by
      field_simp [ha_ne, hb_ne]; ring
    rw [heq]
    calc ‖((6 * yx ^ 2 - x) - ypp₀) / (2 * a) - ypp₀ * (a - b) / (2 * a * b)‖
      _ ≤ ‖((6 * yx ^ 2 - x) - ypp₀) / (2 * a)‖ + ‖ypp₀ * (a - b) / (2 * a * b)‖ :=
          norm_sub_le _ _
      _ ≤ Lypp * ‖h‖ + ‖ypp₀‖ * (Ly * ‖h‖) := by
          rw [norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
          have h1 : ‖6 * yx ^ 2 - x - ypp₀‖ / (2 * ‖a‖) ≤ Lypp * ‖h‖ :=
            le_trans (div_le_self (norm_nonneg _) (by linarith)) hyppl
          have h2 : ‖ypp₀‖ * ‖a - b‖ / (2 * ‖a‖ * ‖b‖) ≤ ‖ypp₀‖ * (Ly * ‖h‖) :=
            le_trans (div_le_self (by positivity) (by nlinarith))
              (mul_le_mul_of_nonneg_left hab_s (norm_nonneg _))
          linarith
      _ ≤ (Lypp + 4 * ‖ypp₀‖ * Ly) * ‖h‖ := by
          have hnn : 0 ≤ ‖ypp₀‖ * Ly * ‖h‖ := by positivity
          linarith
  have hna2 : ‖a ^ 2‖ = ‖a‖ ^ 2 := norm_pow a 2
  have hnb2 : ‖b ^ 2‖ = ‖b‖ ^ 2 := norm_pow b 2
  have hnb3 : ‖b ^ 3‖ = ‖b‖ ^ 3 := norm_pow b 3
  have hnb4 : ‖b ^ 4‖ = ‖b‖ ^ 4 := norm_pow b 4
  have hB3_lip : ‖1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀))‖ ≤ Ly * ‖h‖ := by
    have heq : 1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀)) = -d / (2 * a ^ 2 * b ^ 2) := by
      rw [← ha2, ← hb2]; field_simp [ha_ne, hb_ne]
      rw [ha2, hb2]; dsimp [d]; ring
    rw [heq, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, hna2, hnb2]
    have ha4 : (4 : ℝ) ≤ ‖a‖ ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) ha_ge2 2
    have hb4 : (4 : ℝ) ≤ ‖b‖ ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hb_ge2 2
    have hden : (1 : ℝ) ≤ 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      linarith [mul_le_mul ha4 hb4 (by norm_num) (by positivity)]
    exact le_trans (div_le_self (norm_nonneg d) hden) hyl
  have hB2_o : ‖((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
        h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3))‖ ≤
      (1 / 2 + 2 * ‖yppp₀‖ * Ly + 4 * ‖ypp₀‖ + 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly) * η * ‖h‖ := by
    have hdiff_eq : a - b = 2 * d / (a + b) := by
      rw [eq_div_iff hsum_ne, show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, ha2, hb2]
      dsimp [d]; ring
    have hrem_eq : ((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
          h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3)) =
        ((6 * yx ^ 2 - x) - ypp₀ - h * yppp₀) / (2 * a) -
        h * yppp₀ * (a - b) / (2 * a * b) -
        ypp₀ * (d - h * yp₀) / (a * b * (a + b)) -
        h * ypp₀ * yp₀ * (2 * b ^ 2 - a * (a + b)) / (2 * a * b ^ 3 * (a + b)) := by
      have h1 : (a - b) / (2 * a * b) = d / (a * b * (a + b)) := by
        rw [hdiff_eq]; field_simp [ha_ne, hb_ne, hsum_ne]
      have h2 : (6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b) =
          ((6 * yx ^ 2 - x) - ypp₀) / (2 * a) - ypp₀ * d / (a * b * (a + b)) := by
        have := congrArg (fun z ↦ ypp₀ * z) h1
        field_simp [ha_ne, hb_ne, hsum_ne] at this ⊢; linear_combination -this
      rw [h2]; field_simp [ha_ne, hb_ne, hsum_ne]; ring
    rw [hrem_eq]
    have h2b2 : ‖2 * b ^ 2 - a * (a + b)‖ ≤ 3 * ‖a - b‖ * (‖a‖ + ‖b‖) := by
      rw [show 2 * b ^ 2 - a * (a + b) = -(a - b) * (a + 2 * b) by ring, norm_mul, norm_neg]
      have hle : ‖a + 2 * b‖ ≤ 3 * (‖a‖ + ‖b‖) := by
        calc ‖a + 2 * b‖ ≤ ‖a‖ + ‖2 * b‖ := norm_add_le _ _
          _ = ‖a‖ + 2 * ‖b‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 3 * (‖a‖ + ‖b‖) := by linarith [norm_nonneg a, norm_nonneg b]
      calc ‖a - b‖ * ‖a + 2 * b‖ ≤ ‖a - b‖ * (3 * (‖a‖ + ‖b‖)) :=
            mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = 3 * ‖a - b‖ * (‖a‖ + ‖b‖) := by ring
    have ht1 : ‖((6 * yx ^ 2 - x) - ypp₀ - h * yppp₀) / (2 * a)‖ ≤ (1 / 2 : ℝ) * η * ‖h‖ := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      calc ‖6 * yx ^ 2 - x - ypp₀ - h * yppp₀‖ / (2 * ‖a‖)
        _ ≤ (η * ‖h‖) / 2 := div_le_div₀ (by positivity) hyppo (by norm_num) (by linarith)
        _ = (1 / 2 : ℝ) * η * ‖h‖ := by ring
    have hab4 : (4 : ℝ) ≤ ‖a‖ * ‖b‖ := by
      linarith [mul_le_mul ha_ge2 hb_ge2 (by norm_num) (norm_nonneg a)]
    have ht2 : ‖h * yppp₀ * (a - b) / (2 * a * b)‖ ≤ 2 * ‖yppp₀‖ * Ly * η * ‖h‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      have hnum : ‖h‖ * ‖yppp₀‖ * ‖a - b‖ ≤ ‖yppp₀‖ * Ly * η * ‖h‖ := by
        calc ‖h‖ * ‖yppp₀‖ * ‖a - b‖ ≤ ‖h‖ * ‖yppp₀‖ * (Ly * ‖h‖) := by gcongr
          _ ≤ ‖h‖ * ‖yppp₀‖ * (Ly * η) := by gcongr
          _ = ‖yppp₀‖ * Ly * η * ‖h‖ := by ring
      have hnn : 0 ≤ ‖yppp₀‖ * Ly * η * ‖h‖ := by positivity
      exact le_trans (div_le_self (by positivity) (by linarith)) (by linarith)
    have ht3 : ‖ypp₀ * (d - h * yp₀) / (a * b * (a + b))‖ ≤ 4 * ‖ypp₀‖ * η * ‖h‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul]
      have hden : (1 : ℝ) ≤ ‖a‖ * ‖b‖ * ‖a + b‖ := by
        linarith [mul_le_mul hab4 hsum_ge2 (by norm_num) (by positivity)]
      have hnn : 0 ≤ ‖ypp₀‖ * η * ‖h‖ := by positivity
      calc ‖ypp₀‖ * ‖d - h * yp₀‖ / (‖a‖ * ‖b‖ * ‖a + b‖)
        _ ≤ ‖ypp₀‖ * ‖d - h * yp₀‖ := div_le_self (by positivity) hden
        _ ≤ ‖ypp₀‖ * (η * ‖h‖) := mul_le_mul_of_nonneg_left hyo (norm_nonneg _)
        _ ≤ 4 * ‖ypp₀‖ * η * ‖h‖ := by linarith
    have ht4 : ‖h * ypp₀ * yp₀ * (2 * b ^ 2 - a * (a + b)) / (2 * a * b ^ 3 * (a + b))‖ ≤
        16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, hnb3]
      have hrat : (‖a‖ + ‖b‖) / (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hb3 : (8 : ℝ) ≤ ‖b‖ ^ 3 := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ ‖b‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hb_ge2 3
        have hb2 : (4 : ℝ) ≤ ‖b‖ ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hb_ge2 2
        have hba : ‖b‖ ≤ ‖b‖ ^ 3 := by
          calc ‖b‖ = ‖b‖ * 1 := (mul_one _).symm
            _ ≤ ‖b‖ * ‖b‖ ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg b)
            _ = ‖b‖ ^ 3 := by ring
        have ha1 : ‖a‖ ≤ ‖a‖ * ‖b‖ ^ 3 := le_mul_of_one_le_right (norm_nonneg a) (by linarith)
        have hb1 : ‖b‖ ≤ ‖a‖ * ‖b‖ ^ 3 :=
          le_trans hba (le_mul_of_one_le_left (by positivity) (by linarith))
        calc ‖a‖ + ‖b‖ ≤ 2 * (‖a‖ * ‖b‖ ^ 3) := by linarith
          _ = 2 * ‖a‖ * ‖b‖ ^ 3 * 1 := by ring
          _ ≤ 2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖ :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnum : ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖) ≤
          16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ := by
        have hnn : 0 ≤ ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ := by positivity
        calc ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖)
          _ ≤ ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * (Ly * ‖h‖)) := by gcongr
          _ ≤ ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * (Ly * η)) := by gcongr
          _ = 3 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ := by ring
          _ ≤ 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ := by linarith
      calc ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * ‖2 * b ^ 2 - a * (a + b)‖ / (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖)
        _ ≤ ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖ * (‖a‖ + ‖b‖)) /
            (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖) := by gcongr
        _ = (‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖)) *
            ((‖a‖ + ‖b‖) / (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖)) := by ring
        _ ≤ (‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖)) * 1 :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖) := mul_one _
        _ ≤ 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ := hnum
    refine le_trans (norm_sub_le _ _) ?_
    refine le_trans (add_le_add (le_trans (norm_sub_le _ _)
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl) ?_
    calc _ ≤ (((1 / 2 : ℝ) * η * ‖h‖ + 2 * ‖yppp₀‖ * Ly * η * ‖h‖) + 4 * ‖ypp₀‖ * η * ‖h‖) +
          16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ :=
          add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
      _ = (1 / 2 + 2 * ‖yppp₀‖ * Ly + 4 * ‖ypp₀‖ + 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly) * η * ‖h‖ := by ring
  have hB3_o : ‖-(1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀))) -
        h * (yp₀ / (2 * (γ + 2 * y₀) ^ 2))‖ ≤ (1 / 2 + 4 * ‖yp₀‖ * Ly) * η * ‖h‖ := by
    have heq' : -(1 / (4 * a ^ 2) - 1 / (4 * b ^ 2)) - h * (yp₀ / (2 * (b ^ 2) ^ 2)) =
        (d - h * yp₀) / (2 * a ^ 2 * b ^ 2) - h * yp₀ * d / (a ^ 2 * b ^ 4) := by
      have hd2 : a ^ 2 - b ^ 2 = 2 * d := by rw [ha2, hb2]; dsimp [d]; ring
      field_simp [ha_ne, hb_ne]
      linear_combination (2 * b ^ 2 - 4 * h * yp₀) * hd2
    rw [← ha2, ← hb2, heq']
    have ha4 : (4 : ℝ) ≤ ‖a‖ ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) ha_ge2 2
    have hb4 : (4 : ℝ) ≤ ‖b‖ ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hb_ge2 2
    have hb16 : (16 : ℝ) ≤ ‖b‖ ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ‖b‖ ^ 4 := pow_le_pow_left₀ (by norm_num) hb_ge2 4
    have hden1 : (2 : ℝ) ≤ 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      linarith [mul_le_mul ha4 hb4 (by norm_num) (by positivity)]
    have hden2 : (1 : ℝ) ≤ ‖a‖ ^ 2 * ‖b‖ ^ 4 := by
      linarith [mul_le_mul ha4 hb16 (by norm_num) (by positivity)]
    have h1 : ‖(d - h * yp₀) / (2 * a ^ 2 * b ^ 2)‖ ≤ (1 / 2 : ℝ) * η * ‖h‖ := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hna2, hnb2]
      calc ‖d - h * yp₀‖ / (2 * ‖a‖ ^ 2 * ‖b‖ ^ 2)
        _ ≤ (η * ‖h‖) / 2 := div_le_div₀ (by positivity) hyo (by norm_num) hden1
        _ = (1 / 2 : ℝ) * η * ‖h‖ := by ring
    have h2 : ‖h * yp₀ * d / (a ^ 2 * b ^ 4)‖ ≤ ‖yp₀‖ * Ly * η * ‖h‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, hna2, hnb4]
      calc ‖h‖ * ‖yp₀‖ * ‖d‖ / (‖a‖ ^ 2 * ‖b‖ ^ 4)
        _ ≤ ‖h‖ * ‖yp₀‖ * ‖d‖ := div_le_self (by positivity) hden2
        _ ≤ ‖h‖ * ‖yp₀‖ * (Ly * ‖h‖) := by gcongr
        _ ≤ ‖h‖ * ‖yp₀‖ * (Ly * η) := by gcongr
        _ = ‖yp₀‖ * Ly * η * ‖h‖ := by ring
    have hnn : 0 ≤ ‖yp₀‖ * Ly * η * ‖h‖ := by positivity
    calc ‖(d - h * yp₀) / (2 * a ^ 2 * b ^ 2) - h * yp₀ * d / (a ^ 2 * b ^ 4)‖
      _ ≤ ‖(d - h * yp₀) / (2 * a ^ 2 * b ^ 2)‖ + ‖h * yp₀ * d / (a ^ 2 * b ^ 4)‖ := norm_sub_le _ _
      _ ≤ (1 / 2 : ℝ) * η * ‖h‖ + ‖yp₀‖ * Ly * η * ‖h‖ := add_le_add h1 h2
      _ ≤ (1 / 2 + 4 * ‖yp₀‖ * Ly) * η * ‖h‖ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [q₁x, q₁₀]
    rw [← mul_sub, norm_mul, norm_stokesDir, one_mul, laxQPlus_def, laxQPlus_def]
    have heq : (ypx - (6 * yx ^ 2 - x) / (2 * ux ^ 2) - 1 / (4 * (γ + 2 * yx))) -
          (yp₀ - ypp₀ / (2 * u₀ ^ 2) - 1 / (4 * (γ + 2 * y₀))) =
        (ypx - yp₀) - ((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
          (1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀))) := by
      dsimp [a, b]; ring
    rw [heq]
    have h1 := norm_sub_le ((ypx - yp₀) - ((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)))
      (1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀)))
    have h2 := norm_sub_le (ypx - yp₀) ((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b))
    linarith
  · dsimp [q₁x, q₁₀, q₁', Q_rem]
    have heq : stokesDir k * laxQPlus yx ypx (6 * yx ^ 2 - x) ux γ -
          stokesDir k * laxQPlus y₀ yp₀ ypp₀ u₀ γ -
          h * (stokesDir k * (ypp₀ - yppp₀ / (2 * u₀ ^ 2) +
            ypp₀ * yp₀ / (2 * u₀ ^ 6) + yp₀ / (2 * (γ + 2 * y₀) ^ 2))) =
        stokesDir k * ((ypx - yp₀ - h * ypp₀) -
          (((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
            h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3))) +
          (-(1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀))) -
            h * (yp₀ / (2 * (γ + 2 * y₀) ^ 2)))) := by
      rw [laxQPlus_def, laxQPlus_def]; dsimp [a, b]; ring
    rw [heq, norm_mul, norm_stokesDir, one_mul]
    have h1 := norm_add_le
      ((ypx - yp₀ - h * ypp₀) -
        (((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
          h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3))))
      (-(1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀))) -
        h * (yp₀ / (2 * (γ + 2 * y₀) ^ 2)))
    have h2 := norm_sub_le (ypx - yp₀ - h * ypp₀)
      (((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
        h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3)))
    linarith
  · dsimp [q₂x, q₂₀, q₂', Q_rem]
    have heq : stokesDir k * laxQMinus yx ypx (6 * yx ^ 2 - x) ux γ -
          stokesDir k * laxQMinus y₀ yp₀ ypp₀ u₀ γ -
          h * (stokesDir k * (ypp₀ + yppp₀ / (2 * u₀ ^ 2) -
            ypp₀ * yp₀ / (2 * u₀ ^ 6) + yp₀ / (2 * (γ + 2 * y₀) ^ 2))) =
        stokesDir k * ((ypx - yp₀ - h * ypp₀) +
          (((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
            h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3))) +
          (-(1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀))) -
            h * (yp₀ / (2 * (γ + 2 * y₀) ^ 2)))) := by
      rw [laxQMinus_def, laxQMinus_def]; dsimp [a, b]; ring
    rw [heq, norm_mul, norm_stokesDir, one_mul]
    have h1 := norm_add_le
      ((ypx - yp₀ - h * ypp₀) +
        (((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
          h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3))))
      (-(1 / (4 * (γ + 2 * yx)) - 1 / (4 * (γ + 2 * y₀))) -
        h * (yp₀ / (2 * (γ + 2 * y₀) ^ 2)))
    have h2 := norm_add_le (ypx - yp₀ - h * ypp₀)
      (((6 * yx ^ 2 - x) / (2 * a) - ypp₀ / (2 * b)) -
        h * (yppp₀ / (2 * b) - ypp₀ * yp₀ / (2 * b ^ 3)))
    linarith

private lemma stokesRay_phase_rem_pt_le (k : ℤ) {R₀ : ℝ} {x x₀ yx y₀ ypx yp₀ h : ℂ} {Ly η : ℝ}
    (hx : x = x₀ + h) (hRx : stokesRadius x yx ypx ≤ R₀) (hR₀ : stokesRadius x₀ y₀ yp₀ ≤ R₀)
    (hLy : 0 ≤ Ly) (hη : 0 < η) (hhη : ‖h‖ ≤ η)
    (hyl : ‖yx - y₀‖ ≤ Ly * ‖h‖) (hyo : ‖yx - y₀ - h * yp₀‖ ≤ η * ‖h‖)
    {t : ℝ} (ht0 : 0 ≤ t) :
    let γt : ℂ := ((R₀ + t : ℝ) : ℂ) * stokesDir k
    let ypp₀ : ℂ := 6 * y₀ ^ 2 - x₀
    let C_rem : ℝ := 2 * Ly + 4 * ‖ypp₀‖ + 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly +
      64 * Ly ^ 2 + 12 * ‖y₀‖ * Ly ^ 2 + 6 * Ly ^ 2
    ‖stokesDir k * (laxPhaseDeriv yx (6 * yx ^ 2 - x) (stokesU k yx γt) γt -
        laxPhaseDeriv y₀ ypp₀ (stokesU k y₀ γt) γt) -
      h * (stokesDir k * (-(1 / (2 * stokesU k y₀ γt ^ 2)) -
        yp₀ * ypp₀ / (2 * stokesU k y₀ γt ^ 6)))‖ ≤
      C_rem * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
  intro γt ypp₀ C_rem
  have hR16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x₀ y₀ yp₀) hR₀
  have hpos_t : 0 < R₀ + t := by linarith
  have hx_sub : x - x₀ = h := by rw [hx]; ring
  have gx := stokesRay_geom_bounds k hRx ht0
  have g0 := stokesRay_geom_bounds k hR₀ ht0
  set a := stokesU k yx γt ^ 2
  set b := stokesU k y₀ γt ^ 2
  set d := yx - y₀
  have ha_ne : a ≠ 0 := pow_ne_zero 2 (stokesU_ne_zero k gx.2.2.1)
  have hb_ne : b ≠ 0 := pow_ne_zero 2 (stokesU_ne_zero k g0.2.2.1)
  have ha2 : a ^ 2 = γt + 2 * yx := by
    dsimp [a]; rw [← pow_mul]; exact stokesU_pow_four k gx.2.2.1
  have hb2 : b ^ 2 = γt + 2 * y₀ := by
    dsimp [b]; rw [← pow_mul]; exact stokesU_pow_four k g0.2.2.1
  have ha_lo := gx.2.2.2.1; have ha_hi := gx.2.2.2.2
  have hb_lo := g0.2.2.2.1; have hb_hi := g0.2.2.2.2
  have hsq_ge4 : (4 : ℝ) ≤ (R₀ + t) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow,
      show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha_ge2 : (2 : ℝ) ≤ ‖a‖ := by linarith
  have hb_ge2 : (2 : ℝ) ≤ ‖b‖ := by linarith
  have hsum_ab : (1 / 2 : ℝ) * (‖a‖ + ‖b‖) ≤ ‖a + b‖ :=
    stokesU_sq_add_norm_ge k (lt_of_lt_of_le (by positivity) gx.1)
      (lt_of_lt_of_le (by positivity) g0.1)
  have hsum_lo : (1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ) ≤ ‖a + b‖ := by linarith
  have hsum_ge2 : (2 : ℝ) ≤ ‖a + b‖ := by linarith
  have hsum_ne : a + b ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum_ge2; linarith
  have hab_t := stokesRay_u2_diff_le k hRx hR₀ hyl hLy ht0
  have hid := laxPhaseDeriv_sub_identity (x := x) (x₀ := x₀) (y := yx) (y₀ := y₀)
    (ζ := γt) (stokesU_ne_zero k gx.2.2.1) (stokesU_ne_zero k g0.2.2.1)
    (stokesU_pow_four k gx.2.2.1) (stokesU_pow_four k g0.2.2.1)
  have hdiff_eq : a - b = 2 * d / (a + b) := by
    rw [eq_div_iff hsum_ne, show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, ha2, hb2]
    dsimp [d]; ring
  have halg : stokesDir k * (laxPhaseDeriv yx (6 * yx ^ 2 - x) (stokesU k yx γt) γt -
        laxPhaseDeriv y₀ ypp₀ (stokesU k y₀ γt) γt) -
      h * (stokesDir k * (-(1 / (2 * stokesU k y₀ γt ^ 2)) -
        yp₀ * ypp₀ / (2 * stokesU k y₀ γt ^ 6))) = stokesDir k *
      (h * (a - b) / (2 * a * b) -
       ypp₀ * (d - h * yp₀) / (a * b * (a + b)) -
       h * ypp₀ * yp₀ * (2 * b ^ 2 - a * (a + b)) / (2 * a * b ^ 3 * (a + b)) -
       (a - b) ^ 2 * (a + 2 * b) - 3 * y₀ * (a - b) ^ 2 / a + 3 * d ^ 2 / a) := by
    rw [hid, hx_sub]
    have h1 : (a - b) / (2 * a * b) = d / (a * b * (a + b)) := by
      rw [hdiff_eq]; field_simp [ha_ne, hb_ne, hsum_ne]
    have hb3 : stokesU k y₀ γt ^ 6 = b ^ 3 := by dsimp [b]; ring
    rw [hb3]
    change stokesDir k * (-h / (2 * a) - ypp₀ * (a - b) / (2 * a * b) -
      (a - b) ^ 2 * (a + 2 * b) - 3 * y₀ * (a - b) ^ 2 / a + 3 * d ^ 2 / a) -
      h * (stokesDir k * (-(1 / (2 * b)) - yp₀ * ypp₀ / (2 * b ^ 3))) = _
    have h1' : ypp₀ * (a - b) / (2 * a * b) = ypp₀ * d / (a * b * (a + b)) := by
      rw [mul_div_assoc, h1]; ring
    rw [h1']; field_simp [ha_ne, hb_ne, hsum_ne]; ring
  rw [halg, norm_mul, norm_stokesDir, one_mul]
  have hsq_hh : ‖h‖ ^ 2 ≤ η * ‖h‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hhη (norm_nonneg h)
  have hab_s : ‖a - b‖ ≤ Ly * ‖h‖ := by
    have hle : (R₀ + t) ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hsq_ge4
    linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * Ly * ‖h‖)]
  have h1 : ‖h * (a - b) / (2 * a * b)‖ ≤ 2 * Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : (1 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ) ≤ 2 * ‖a‖ * ‖b‖ := by
      linarith [mul_le_mul ha_lo hb_ge2 (by norm_num) (by positivity)]
    have hnn1 : 0 ≤ Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
    calc ‖h‖ * ‖a - b‖ / (2 * ‖a‖ * ‖b‖)
      _ ≤ ‖h‖ * (Ly * ‖h‖) / (1 * (R₀ + t) ^ (1 / 2 : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hab_s (norm_nonneg _))
            (by positivity) hden
      _ = Ly * ‖h‖ ^ 2 * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]; ring
      _ ≤ Ly * (η * ‖h‖) * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ 2 * Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by linarith
  have h2 : ‖ypp₀ * (d - h * yp₀) / (a * b * (a + b))‖ ≤
      4 * ‖ypp₀‖ * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul]
    have hab4 : (4 : ℝ) ≤ ‖a‖ * ‖b‖ := by
      linarith [mul_le_mul ha_ge2 hb_ge2 (by norm_num) (norm_nonneg a)]
    have hden : (1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ) ≤ ‖a‖ * ‖b‖ * ‖a + b‖ := by
      linarith [mul_le_mul hab4 hsum_lo (by positivity) (by positivity)]
    have hnn2 : 0 ≤ ‖ypp₀‖ * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
    calc ‖ypp₀‖ * ‖d - h * yp₀‖ / (‖a‖ * ‖b‖ * ‖a + b‖)
      _ ≤ ‖ypp₀‖ * (η * ‖h‖) / ((1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hyo (norm_nonneg _))
            (by positivity) hden
      _ = 2 * ‖ypp₀‖ * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]; ring
      _ ≤ 4 * ‖ypp₀‖ * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by linarith
  have h3 : ‖h * ypp₀ * yp₀ * (2 * b ^ 2 - a * (a + b)) / (2 * a * b ^ 3 * (a + b))‖ ≤
      16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
    have h2b2 : ‖2 * b ^ 2 - a * (a + b)‖ ≤ 3 * ‖a - b‖ * (‖a‖ + ‖b‖) := by
      rw [show 2 * b ^ 2 - a * (a + b) = -(a - b) * (a + 2 * b) by ring, norm_mul, norm_neg]
      have hle : ‖a + 2 * b‖ ≤ 3 * (‖a‖ + ‖b‖) := by
        calc ‖a + 2 * b‖ ≤ ‖a‖ + ‖2 * b‖ := norm_add_le _ _
          _ = ‖a‖ + 2 * ‖b‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 3 * (‖a‖ + ‖b‖) := by linarith [norm_nonneg a, norm_nonneg b]
      calc ‖a - b‖ * ‖a + 2 * b‖ ≤ ‖a - b‖ * (3 * (‖a‖ + ‖b‖)) :=
            mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = 3 * ‖a - b‖ * (‖a‖ + ‖b‖) := by ring
    have hnb3 : ‖b ^ 3‖ = ‖b‖ ^ 3 := norm_pow b 3
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, hnb3]
    have hrat : (‖a‖ + ‖b‖) / (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖) ≤ (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hpos_t.le, inv_eq_one_div, div_le_div_iff₀ (by positivity)
        (by positivity), one_mul]
      have h1' : ‖a‖ + ‖b‖ ≤ 4 * (R₀ + t) ^ (1 / 2 : ℝ) := by linarith
      have hb3 : (8 : ℝ) ≤ ‖b‖ ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ ‖b‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hb_ge2 3
      have hab_sq_lo : (1 / 4 : ℝ) * ((R₀ + t) ^ (1 / 2 : ℝ)) ^ 2 ≤ ‖a‖ * ‖a + b‖ := by
        linarith [mul_le_mul ha_lo hsum_lo (by positivity) (norm_nonneg a)]
      calc (‖a‖ + ‖b‖) * (R₀ + t) ^ (1 / 2 : ℝ)
        _ ≤ (4 * (R₀ + t) ^ (1 / 2 : ℝ)) * (R₀ + t) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = 16 * ((1 / 4 : ℝ) * ((R₀ + t) ^ (1 / 2 : ℝ)) ^ 2) := by ring
        _ ≤ (2 * ‖b‖ ^ 3) * (‖a‖ * ‖a + b‖) :=
            mul_le_mul (by linarith) hab_sq_lo (by positivity) (by positivity)
        _ = 2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖ := by ring
    have hnn3 : 0 ≤ ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
    calc ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * ‖2 * b ^ 2 - a * (a + b)‖ / (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖)
      _ ≤ ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖ * (‖a‖ + ‖b‖)) /
          (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖) := by gcongr
      _ = (‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖)) *
          ((‖a‖ + ‖b‖) / (2 * ‖a‖ * ‖b‖ ^ 3 * ‖a + b‖)) := by ring
      _ ≤ (3 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖) * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          refine mul_le_mul ?_ hrat (by positivity) (by positivity)
          calc ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * ‖a - b‖)
            _ ≤ ‖h‖ * ‖ypp₀‖ * ‖yp₀‖ * (3 * (Ly * ‖h‖)) := by gcongr
            _ = 3 * ‖ypp₀‖ * ‖yp₀‖ * Ly * ‖h‖ ^ 2 := by ring
            _ ≤ 3 * ‖ypp₀‖ * ‖yp₀‖ * Ly * (η * ‖h‖) := by gcongr
            _ = 3 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ := by ring
      _ ≤ 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by linarith
  have h4 : ‖(a - b) ^ 2 * (a + 2 * b)‖ ≤ 64 * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, norm_pow]
    have hne : ‖a‖ + ‖b‖ ≠ 0 := by linarith
    have hsharp : ‖a - b‖ ≤ 4 * Ly * ‖h‖ / (‖a‖ + ‖b‖) := by
      rw [hdiff_eq, norm_div, norm_mul, Complex.norm_ofNat]
      calc 2 * ‖d‖ / ‖a + b‖
        _ ≤ 2 * (Ly * ‖h‖) / ((1 / 2 : ℝ) * (‖a‖ + ‖b‖)) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hsum_ab
        _ = 4 * Ly * ‖h‖ / (‖a‖ + ‖b‖) := by field_simp [hne]; ring
    have ha2b' : ‖a + 2 * b‖ ≤ 2 * (‖a‖ + ‖b‖) := by
      calc ‖a + 2 * b‖ ≤ ‖a‖ + ‖2 * b‖ := norm_add_le _ _
        _ = ‖a‖ + 2 * ‖b‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ 2 * (‖a‖ + ‖b‖) := by linarith [norm_nonneg a, norm_nonneg b]
    have hab_lo : (R₀ + t) ^ (1 / 2 : ℝ) ≤ ‖a‖ + ‖b‖ := by linarith
    have hnn4 : 0 ≤ Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
    calc ‖a - b‖ ^ 2 * ‖a + 2 * b‖
      _ ≤ (4 * Ly * ‖h‖ / (‖a‖ + ‖b‖)) ^ 2 * (2 * (‖a‖ + ‖b‖)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsharp 2)
            ha2b' (norm_nonneg _) (by positivity)
      _ = 32 * Ly ^ 2 * ‖h‖ ^ 2 / (‖a‖ + ‖b‖) := by field_simp [hne]; ring
      _ ≤ 32 * Ly ^ 2 * (η * ‖h‖) / (R₀ + t) ^ (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hab_lo
      _ = 32 * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]; ring
      _ ≤ 64 * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by linarith
  have h5 : ‖3 * y₀ * (a - b) ^ 2 / a‖ ≤
      12 * ‖y₀‖ * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have hnn5 : 0 ≤ ‖y₀‖ * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
    calc 3 * ‖y₀‖ * ‖a - b‖ ^ 2 / ‖a‖
      _ ≤ 3 * ‖y₀‖ * (Ly * ‖h‖) ^ 2 / ((1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hab_s 2) (by positivity))
            (by positivity) ha_lo
      _ = 6 * ‖y₀‖ * Ly ^ 2 * ‖h‖ ^ 2 * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]; ring
      _ ≤ 6 * ‖y₀‖ * Ly ^ 2 * (η * ‖h‖) * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ 12 * ‖y₀‖ * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by linarith
  have h6 : ‖3 * d ^ 2 / a‖ ≤ 6 * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
    calc 3 * ‖d‖ ^ 2 / ‖a‖
      _ ≤ 3 * (Ly * ‖h‖) ^ 2 / ((1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyl 2) (by norm_num))
            (by positivity) ha_lo
      _ = 6 * Ly ^ 2 * ‖h‖ ^ 2 * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]; ring
      _ ≤ 6 * Ly ^ 2 * (η * ‖h‖) * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = 6 * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by ring
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (le_trans (norm_sub_le _ _)
    (add_le_add (le_trans (norm_sub_le _ _) (add_le_add (le_trans (norm_sub_le _ _)
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl) ?_
  calc _ ≤ ((((2 * Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) +
            4 * ‖ypp₀‖ * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) +
          16 * ‖ypp₀‖ * ‖yp₀‖ * Ly * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) +
          64 * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) +
          12 * ‖y₀‖ * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) +
          6 * Ly ^ 2 * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6
    _ = C_rem * η * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by dsimp [C_rem]; ring

/-- Pointwise Lipschitz and second-order Taylor bounds for the ray phase difference
$\Delta(r, s) = 2((\Phi_x(r) - \Phi_x(s)) - (\Phi_{x_0}(r) - \Phi_{x_0}(s)))$ and its
linearization $h D(r, s) = 2 h (\Phi'(r) - \Phi'(s))$. -/
lemma stokesRay_phase_diff_bounds (k : ℤ) {R₀ : ℝ} {x x₀ yx y₀ ypx yp₀ h : ℂ} {Ly η : ℝ}
    (hx : x = x₀ + h) (hRx : stokesRadius x yx ypx ≤ R₀) (hR₀ : stokesRadius x₀ y₀ yp₀ ≤ R₀)
    (hLy : 0 ≤ Ly) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hh1 : ‖h‖ ≤ 1) (hhη : ‖h‖ ≤ η)
    (hyl : ‖yx - y₀‖ ≤ Ly * ‖h‖) (hyo : ‖yx - y₀ - h * yp₀‖ ≤ η * ‖h‖)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    let γ : ℝ → ℂ := fun t ↦ ((R₀ + t : ℝ) : ℂ) * stokesDir k
    let ypp₀ : ℂ := 6 * y₀ ^ 2 - x₀
    let φx : ℝ → ℂ := fun t ↦ laxPhase yx (6 * yx ^ 2 - x) (stokesU k yx (γ t)) (γ t)
    let φ₀ : ℝ → ℂ := fun t ↦ laxPhase y₀ ypp₀ (stokesU k y₀ (γ t)) (γ t)
    let φ' : ℝ → ℂ := fun t ↦ -(stokesU k y₀ (γ t)) ^ 2 + yp₀ * ypp₀ / (stokesU k y₀ (γ t)) ^ 2
    let C_Δ : ℝ := 2 + 4 * ‖ypp₀‖ * Ly + 64 * Ly ^ 2 + 12 * ‖y₀‖ * Ly ^ 2 + 6 * Ly ^ 2
    let C_rem : ℝ := 2 * Ly + 4 * ‖ypp₀‖ + 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly +
      64 * Ly ^ 2 + 12 * ‖y₀‖ * Ly ^ 2 + 6 * Ly ^ 2
    let Δ := 2 * ((φx r - φx s) - (φ₀ r - φ₀ s))
    let D := 2 * (φ' r - φ' s)
    ‖Δ‖ ≤ 2 * C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) ∧
    ‖Δ - h * D‖ ≤ 2 * C_rem * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) := by
  intro γ ypp₀ φx φ₀ φ' C_Δ C_rem Δ D
  have hR16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x₀ y₀ yp₀) hR₀
  have hpos_r : 0 < R₀ + r := by linarith
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (stokesDir k) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ ((R₀ + τ : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id' t).const_add R₀).ofReal_comp
    simpa [γ] using h1.mul_const (stokesDir k)
  have hγ_c : ContinuousOn γ (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      continuous_const).continuousOn
  have hu_c : ∀ (x' y' yp' : ℂ), stokesRadius x' y' yp' ≤ R₀ →
      ContinuousOn (fun t ↦ stokesU k y' (γ t)) (Ici 0) := fun x' y' yp' hR' ↦ by
    have heq : (fun t ↦ stokesU k y' (γ t)) =
        fun t ↦ stokesUPref k * ((stokesDir k)⁻¹ * (γ t + 2 * y')) ^ (1 / 4 : ℂ) := by
      funext t; exact stokesU_def k y' (γ t)
    rw [heq]
    refine continuousOn_const.mul ?_
    intro t ht
    have hw0 : ContinuousWithinAt (fun τ : ℝ ↦ (stokesDir k)⁻¹ * (γ τ + 2 * y')) (Ici 0) t :=
      (continuousOn_const.mul (hγ_c.add continuousOn_const)) t ht
    exact (continuousAt_cpow_const (stokesRay_geom_bounds k hR' ht).2.1).tendsto.comp hw0
  have hφx_d : ∀ t ∈ uIcc r s, HasDerivAt φx
      (stokesDir k * laxPhaseDeriv yx (6 * yx ^ 2 - x) (stokesU k yx (γ t)) (γ t)) t := by
    intro t ht; rw [uIcc_of_le hrs] at ht
    have ht0 : 0 ≤ t := le_trans hr ht.1
    have gt := stokesRay_geom_bounds k hRx ht0
    have hu := hasDerivAt_stokesU_comp k yx (hγ_d t) gt.2.1
    exact hasDerivAt_laxPhase_lambda (ypp := 6 * yx ^ 2 - x) (γ := γ)
      (u := fun τ ↦ stokesU k yx (γ τ))
      (stokesU_ne_zero k gt.2.2.1) (stokesU_pow_four k gt.2.2.1) (hγ_d t) hu
  have hφ₀_d : ∀ t ∈ uIcc r s, HasDerivAt φ₀
      (stokesDir k * laxPhaseDeriv y₀ ypp₀ (stokesU k y₀ (γ t)) (γ t)) t := by
    intro t ht; rw [uIcc_of_le hrs] at ht
    have ht0 : 0 ≤ t := le_trans hr ht.1
    have gt := stokesRay_geom_bounds k hR₀ ht0
    have hu := hasDerivAt_stokesU_comp k y₀ (hγ_d t) gt.2.1
    exact hasDerivAt_laxPhase_lambda (ypp := ypp₀) (γ := γ)
      (u := fun τ ↦ stokesU k y₀ (γ τ))
      (stokesU_ne_zero k gt.2.2.1) (stokesU_pow_four k gt.2.2.1) (hγ_d t) hu
  have hφ'_d : ∀ t ∈ uIcc r s, HasDerivAt φ'
      (stokesDir k * (-(1 / (2 * stokesU k y₀ (γ t) ^ 2)) -
        yp₀ * ypp₀ / (2 * stokesU k y₀ (γ t) ^ 6))) t := by
    intro t ht; rw [uIcc_of_le hrs] at ht
    have ht0 : 0 ≤ t := le_trans hr ht.1
    have gt := stokesRay_geom_bounds k hR₀ ht0
    have hu := hasDerivAt_stokesU_comp k y₀ (hγ_d t) gt.2.1
    have hune : stokesU k y₀ (γ t) ≠ 0 := stokesU_ne_zero k gt.2.2.1
    have hu4 : stokesU k y₀ (γ t) ^ 4 = γ t + 2 * y₀ := stokesU_pow_four k gt.2.2.1
    have hu2_d : HasDerivAt (fun τ ↦ stokesU k y₀ (γ τ) ^ 2)
        (stokesDir k / (2 * stokesU k y₀ (γ t) ^ 2)) t := by
      refine (hu.pow 2).congr_deriv ?_
      rw [← hu4]; field_simp [hune]; ring
    have hinv_d : HasDerivAt (fun τ ↦ yp₀ * ypp₀ / stokesU k y₀ (γ τ) ^ 2)
        (-(yp₀ * ypp₀ * (stokesDir k / (2 * stokesU k y₀ (γ t) ^ 2))) /
          (stokesU k y₀ (γ t) ^ 2) ^ 2) t := by
      have h1 := (hu2_d.inv (pow_ne_zero 2 hune)).const_mul (yp₀ * ypp₀)
      have heq : (fun τ ↦ yp₀ * ypp₀ / stokesU k y₀ (γ τ) ^ 2) =
          fun τ ↦ yp₀ * ypp₀ * (stokesU k y₀ (γ τ) ^ 2)⁻¹ := by
        funext τ; rw [div_eq_mul_inv]
      rw [heq]; refine h1.congr_deriv ?_; field_simp [hune]
    refine (hu2_d.neg.add hinv_d).congr_deriv ?_; field_simp [hune]; ring
  let g_diff : ℝ → ℂ := fun t ↦ stokesDir k *
    (laxPhaseDeriv yx (6 * yx ^ 2 - x) (stokesU k yx (γ t)) (γ t) -
      laxPhaseDeriv y₀ ypp₀ (stokesU k y₀ (γ t)) (γ t))
  let g_lin : ℝ → ℂ := fun t ↦ stokesDir k *
    (-(1 / (2 * stokesU k y₀ (γ t) ^ 2)) - yp₀ * ypp₀ / (2 * stokesU k y₀ (γ t) ^ 6))
  have hg_diff_c : ContinuousOn g_diff (uIcc r s) := by
    rw [uIcc_of_le hrs]
    have hsub : Icc r s ⊆ Ici (0 : ℝ) := fun t ht ↦ le_trans hr ht.1
    have h1 : ContinuousOn (fun t ↦
        laxPhaseDeriv yx (6 * yx ^ 2 - x) (stokesU k yx (γ t)) (γ t)) (Ici 0) := by
      have heq : (fun t ↦ laxPhaseDeriv yx (6 * yx ^ 2 - x) (stokesU k yx (γ t)) (γ t)) =
          fun t ↦ 2 * stokesU k yx (γ t) ^ 2 * (γ t - yx) +
            (6 * yx ^ 2 - x) / (2 * stokesU k yx (γ t) ^ 2) := by
        funext t; exact laxPhaseDeriv_def _ _ _ _
      rw [heq]
      exact ((continuousOn_const.mul ((hu_c x yx ypx hRx).pow 2)).mul
        (hγ_c.sub continuousOn_const)).add
        (continuousOn_const.div (continuousOn_const.mul ((hu_c x yx ypx hRx).pow 2))
          fun t ht ↦ mul_ne_zero two_ne_zero
            (pow_ne_zero 2 (stokesU_ne_zero k (stokesRay_geom_bounds k hRx ht).2.2.1)))
    have h2 : ContinuousOn (fun t ↦ laxPhaseDeriv y₀ ypp₀ (stokesU k y₀ (γ t)) (γ t)) (Ici 0) := by
      have heq : (fun t ↦ laxPhaseDeriv y₀ ypp₀ (stokesU k y₀ (γ t)) (γ t)) =
          fun t ↦ 2 * stokesU k y₀ (γ t) ^ 2 * (γ t - y₀) +
            ypp₀ / (2 * stokesU k y₀ (γ t) ^ 2) := by
        funext t; exact laxPhaseDeriv_def _ _ _ _
      rw [heq]
      exact ((continuousOn_const.mul ((hu_c x₀ y₀ yp₀ hR₀).pow 2)).mul
        (hγ_c.sub continuousOn_const)).add
        (continuousOn_const.div (continuousOn_const.mul ((hu_c x₀ y₀ yp₀ hR₀).pow 2))
          fun t ht ↦ mul_ne_zero two_ne_zero
            (pow_ne_zero 2 (stokesU_ne_zero k (stokesRay_geom_bounds k hR₀ ht).2.2.1)))
    exact (continuousOn_const.mul (h1.sub h2)).mono hsub
  have hg_lin_c : ContinuousOn g_lin (uIcc r s) := by
    rw [uIcc_of_le hrs]
    have hsub : Icc r s ⊆ Ici (0 : ℝ) := fun t ht ↦ le_trans hr ht.1
    exact (continuousOn_const.mul
      (((continuousOn_const.div (continuousOn_const.mul ((hu_c x₀ y₀ yp₀ hR₀).pow 2))
          fun t ht ↦ mul_ne_zero two_ne_zero
            (pow_ne_zero 2 (stokesU_ne_zero k (stokesRay_geom_bounds k hR₀ ht).2.2.1))).neg).sub
        (continuousOn_const.div (continuousOn_const.mul ((hu_c x₀ y₀ yp₀ hR₀).pow 6))
          fun t ht ↦ mul_ne_zero two_ne_zero
            (pow_ne_zero 6 (stokesU_ne_zero k (stokesRay_geom_bounds k hR₀ ht).2.2.1))))).mono hsub
  have hftc_Δ : Δ = -2 * ∫ t in r..s, g_diff t := by
    have hd : ∀ t ∈ uIcc r s, HasDerivAt (fun τ ↦ φx τ - φ₀ τ) (g_diff t) t := fun t ht ↦ by
      refine ((hφx_d t ht).sub (hφ₀_d t ht)).congr_deriv ?_; dsimp [g_diff]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg_diff_c.intervalIntegrable]
    dsimp [Δ]; ring
  have hftc_rem : Δ - h * D = -2 * ∫ t in r..s, (g_diff t - h * g_lin t) := by
    have hd : ∀ t ∈ uIcc r s, HasDerivAt (fun τ ↦ (φx τ - φ₀ τ) - h * φ' τ)
        (g_diff t - h * g_lin t) t := fun t ht ↦ by
      refine (((hφx_d t ht).sub (hφ₀_d t ht)).sub ((hφ'_d t ht).const_mul h)).congr_deriv ?_
      dsimp [g_diff, g_lin]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hg_diff_c.sub (continuousOn_const.mul hg_lin_c)).intervalIntegrable]
    dsimp [Δ, D]; ring
  have hx_sub : x - x₀ = h := by rw [hx]; ring
  refine ⟨?_, ?_⟩
  · rw [hftc_Δ, norm_mul, norm_neg, Complex.norm_ofNat]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ))) (a := r) (b := s) (f := g_diff)
      (fun t ht ↦ by
        rw [uIoc_of_le hrs] at ht
        have ht0 : 0 ≤ t := le_trans hr ht.1.le
        have hpos_t : 0 < R₀ + t := by linarith
        have htr : R₀ + r ≤ R₀ + t := by linarith [ht.1]
        have gx := stokesRay_geom_bounds k hRx ht0
        have g0 := stokesRay_geom_bounds k hR₀ ht0
        set a := stokesU k yx (γ t) ^ 2
        set b := stokesU k y₀ (γ t) ^ 2
        have ha_lo := gx.2.2.2.1; have ha_hi := gx.2.2.2.2
        have hb_lo := g0.2.2.2.1; have hb_hi := g0.2.2.2.2
        have hsq_ge4 : (4 : ℝ) ≤ (R₀ + t) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow,
            show (4 : ℝ) = Real.sqrt 16 by
              rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith)
        have hab_t := stokesRay_u2_diff_le k hRx hR₀ hyl hLy ht0
        have hid := laxPhaseDeriv_sub_identity (x := x) (x₀ := x₀) (y := yx) (y₀ := y₀)
          (ζ := γ t) (stokesU_ne_zero k gx.2.2.1) (stokesU_ne_zero k g0.2.2.1)
          (stokesU_pow_four k gx.2.2.1) (stokesU_pow_four k g0.2.2.1)
        dsimp [g_diff]
        rw [norm_mul, norm_stokesDir, one_mul, hid, hx_sub]
        have hinv_le : (R₀ + t) ^ (-(1 / 2 : ℝ)) ≤ (R₀ + r) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos_r htr (by norm_num)
        have h1 : ‖-h / (2 * a)‖ ≤ ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Real.rpow_neg hpos_t.le,
            ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (norm_nonneg h) (by positivity) (by linarith)
        have h2 : ‖ypp₀ * (a - b) / (2 * a * b)‖ ≤
            4 * ‖ypp₀‖ * Ly * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
          have ha2 : (2 : ℝ) ≤ ‖a‖ := by linarith
          have hb2 : (2 : ℝ) ≤ ‖b‖ := by linarith
          have hden1 : (1 : ℝ) ≤ 2 * ‖a‖ * ‖b‖ := by
            linarith [mul_le_mul ha2 hb2 (by norm_num) (norm_nonneg a)]
          calc ‖ypp₀‖ * ‖a - b‖ / (2 * ‖a‖ * ‖b‖)
            _ ≤ ‖ypp₀‖ * ‖a - b‖ := div_le_self (by positivity) hden1
            _ ≤ ‖ypp₀‖ * (4 * Ly * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hab_t (norm_nonneg _)
            _ = 4 * ‖ypp₀‖ * Ly * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by ring
        have h3 : ‖(a - b) ^ 2 * (a + 2 * b)‖ ≤
            64 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [norm_mul, norm_pow]
          have ha2b : ‖a + 2 * b‖ ≤ 6 * (R₀ + t) ^ (1 / 2 : ℝ) := by
            calc ‖a + 2 * b‖ ≤ ‖a‖ + ‖2 * b‖ := norm_add_le _ _
              _ = ‖a‖ + 2 * ‖b‖ := by rw [norm_mul, Complex.norm_ofNat]
              _ ≤ 6 * (R₀ + t) ^ (1 / 2 : ℝ) := by linarith
          have hle_eta : ‖h‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖h‖ := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (le_trans hhη hη4) (norm_nonneg h)
          have hab_sq : ‖a - b‖ ^ 2 ≤ 4 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 : ℝ)) := by
            have hpow2 : ((R₀ + t) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = (R₀ + t) ^ (-(1 : ℝ)) := by
              rw [← Real.rpow_natCast ((R₀ + t) ^ _) 2, ← Real.rpow_mul hpos_t.le]; norm_num
            calc ‖a - b‖ ^ 2
              _ ≤ (4 * Ly * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hab_t 2
              _ = 16 * Ly ^ 2 * ‖h‖ ^ 2 * ((R₀ + t) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
              _ = 16 * Ly ^ 2 * ‖h‖ ^ 2 * (R₀ + t) ^ (-(1 : ℝ)) := by rw [hpow2]
              _ ≤ 16 * Ly ^ 2 * ((1 / 4 : ℝ) * ‖h‖) * (R₀ + t) ^ (-(1 : ℝ)) := by gcongr
              _ = 4 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 : ℝ)) := by ring
          have hpow_comb : (R₀ + t) ^ (-(1 : ℝ)) * (R₀ + t) ^ (1 / 2 : ℝ) =
              (R₀ + t) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hpos_t]; norm_num
          have hnn3 : 0 ≤ Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
          calc ‖a - b‖ ^ 2 * ‖a + 2 * b‖
            _ ≤ (4 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 : ℝ))) * (6 * (R₀ + t) ^ (1 / 2 : ℝ)) :=
                mul_le_mul hab_sq ha2b (norm_nonneg _) (by positivity)
            _ = 24 * Ly ^ 2 * ‖h‖ * ((R₀ + t) ^ (-(1 : ℝ)) * (R₀ + t) ^ (1 / 2 : ℝ)) := by ring
            _ = 24 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by rw [hpow_comb]
            _ ≤ 64 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by linarith
        have hab_s : ‖a - b‖ ≤ Ly * ‖h‖ := by
          have hle : (R₀ + t) ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
            rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) hsq_ge4
          linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * Ly * ‖h‖)]
        have hh_sq_le : ‖h‖ ^ 2 ≤ ‖h‖ := by
          rw [sq]; exact mul_le_of_le_one_left (norm_nonneg h) hh1
        have h4 : ‖3 * y₀ * (a - b) ^ 2 / a‖ ≤
            12 * ‖y₀‖ * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
          have hnn4 : 0 ≤ ‖y₀‖ * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
          calc 3 * ‖y₀‖ * ‖a - b‖ ^ 2 / ‖a‖
            _ ≤ 3 * ‖y₀‖ * (Ly * ‖h‖) ^ 2 / ((1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ)) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hab_s 2)
                    (by positivity)) (by positivity) ha_lo
            _ = 6 * ‖y₀‖ * Ly ^ 2 * ‖h‖ ^ 2 * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]; ring
            _ ≤ 6 * ‖y₀‖ * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by gcongr
            _ ≤ 12 * ‖y₀‖ * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by linarith
        have h5 : ‖3 * (yx - y₀) ^ 2 / a‖ ≤ 6 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
          calc 3 * ‖yx - y₀‖ ^ 2 / ‖a‖
            _ ≤ 3 * (Ly * ‖h‖) ^ 2 / ((1 / 2 : ℝ) * (R₀ + t) ^ (1 / 2 : ℝ)) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyl 2)
                    (by norm_num)) (by positivity) ha_lo
            _ = 6 * Ly ^ 2 * ‖h‖ ^ 2 * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_neg hpos_t.le, inv_eq_one_div]; ring
            _ ≤ 6 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by gcongr
        have hnn0 : 0 ≤ ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by positivity
        have htot : ‖-h / (2 * a) - ypp₀ * (a - b) / (2 * a * b) -
            (a - b) ^ 2 * (a + 2 * b) - 3 * y₀ * (a - b) ^ 2 / a + 3 * (yx - y₀) ^ 2 / a‖ ≤
            C_Δ * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by
          refine le_trans (norm_add_le _ _) ?_
          refine le_trans (add_le_add (le_trans (norm_sub_le _ _)
            (add_le_add (le_trans (norm_sub_le _ _) (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
              le_rfl) ?_
          calc _ ≤ (((‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) +
                  4 * ‖ypp₀‖ * Ly * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) +
                  64 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) +
                  12 * ‖y₀‖ * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ))) +
                  6 * Ly ^ 2 * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) :=
                add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
            _ ≤ C_Δ * ‖h‖ * (R₀ + t) ^ (-(1 / 2 : ℝ)) := by dsimp [C_Δ]; linarith
        exact le_trans htot (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
    calc 2 * ‖∫ t in r..s, g_diff t‖
      _ ≤ 2 * (C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * |s - r|) := by gcongr
      _ = 2 * C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hrs)]; ring
  · rw [hftc_rem, norm_mul, norm_neg, Complex.norm_ofNat]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_rem * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ))) (a := r) (b := s)
      (f := fun t ↦ g_diff t - h * g_lin t)
      (fun t ht ↦ by
        rw [uIoc_of_le hrs] at ht
        have ht0 : 0 ≤ t := le_trans hr ht.1.le
        have hinv_le : (R₀ + t) ^ (-(1 / 2 : ℝ)) ≤ (R₀ + r) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos_r (by linarith [ht.1]) (by norm_num)
        exact le_trans (stokesRay_phase_rem_pt_le k hx hRx hR₀ hLy hη hhη hyl hyo ht0)
          (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
    calc 2 * ‖∫ t in r..s, (g_diff t - h * g_lin t)‖
      _ ≤ 2 * (C_rem * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * |s - r|) := by gcongr
      _ = 2 * C_rem * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hrs)]; ring

/-- Abstract integral estimate for the first component of the operator remainder
$K(x_0 + h) - K(x_0) - h K'$. -/
lemma stokesRay_kernel_diff_fst_le {R₀ r : ℝ} (hR16 : 16 ≤ R₀) (hr : 0 ≤ r)
    {h : ℂ} {η C_Δ C_rem C_φ' M_x L_q Q_rem G : ℝ}
    (hη : 0 < η) (hη_bd : η ≤ 1 / (4 * C_Δ + 4)) (hhη : ‖h‖ ≤ η)
    (hC_Δ : 0 ≤ C_Δ) (hC_rem : 0 ≤ C_rem) (hC_φ' : 0 ≤ C_φ')
    (hM_x : 0 ≤ M_x) (hL_q : 0 ≤ L_q) (hQ_rem : 0 ≤ Q_rem) (hG : 0 ≤ G)
    {φx φ₀ φ' q₁x q₁₀ q₁' g₂ : ℝ → ℂ}
    (hre : ∀ s ≥ r, (φ₀ r).re - (φ₀ s).re ≤ -(R₀ + r) ^ (3 / 2 : ℝ) * (s - r))
    (hΔ : ∀ s ≥ r, ‖2 * ((φx r - φx s) - (φ₀ r - φ₀ s))‖ ≤
      2 * C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r))
    (hΔ_rem : ∀ s ≥ r, ‖2 * ((φx r - φx s) - (φ₀ r - φ₀ s)) - h * (2 * (φ' r - φ' s))‖ ≤
      2 * C_rem * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r))
    (hD : ∀ s ≥ r, ‖2 * (φ' r - φ' s)‖ ≤ 4 * C_φ' * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r))
    (hqx : ∀ s ≥ r, ‖q₁x s‖ ≤ M_x)
    (hq_lip : ∀ s ≥ r, ‖q₁x s - q₁₀ s‖ ≤ L_q * ‖h‖)
    (hq_rem : ∀ s ≥ r, ‖q₁x s - q₁₀ s - h * q₁' s‖ ≤ Q_rem * η * ‖h‖)
    (hg₂ : ∀ s ≥ r, ‖g₂ s‖ ≤ G)
    (hint : IntegrableOn (fun s ↦
      (Complex.exp (2 * (φx r - φx s)) * q₁x s -
       Complex.exp (2 * (φ₀ r - φ₀ s)) * q₁₀ s -
       h * Complex.exp (2 * (φ₀ r - φ₀ s)) * (2 * (φ' r - φ' s) * q₁₀ s + q₁' s)) * g₂ s)
      (Ioi r)) :
    (R₀ + r) ^ (5 / 4 : ℝ) * ‖∫ s in Ioi r,
        (Complex.exp (2 * (φx r - φx s)) * q₁x s -
         Complex.exp (2 * (φ₀ r - φ₀ s)) * q₁₀ s -
         h * Complex.exp (2 * (φ₀ r - φ₀ s)) * (2 * (φ' r - φ' s) * q₁₀ s + q₁' s)) * g₂ s‖ ≤
      (8 * C_Δ ^ 2 * M_x + C_rem * M_x + C_φ' * L_q + Q_rem) * η * ‖h‖ * G := by
  have hpos_r : 0 < R₀ + r := by linarith
  have hge1 : (1 : ℝ) ≤ R₀ + r := by linarith
  let c : ℝ := 2 * (R₀ + r) ^ (3 / 2 : ℝ)
  let c2 : ℝ := (R₀ + r) ^ (3 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc2_pos : 0 < c2 := by positivity
  have hsq2 := integral_Ioi_sq_mul_exp_neg_sub (r := r) hc2_pos
  have hmul1 := integral_Ioi_mul_exp_neg_sub (r := r) hc_pos
  have hexp0 := integral_Ioi_exp_neg_sub (r := r) hc_pos
  let A₁ : ℝ := 4 * C_Δ ^ 2 * M_x * η * ‖h‖ * (R₀ + r) ^ (-(1 : ℝ)) * G
  let A₂ : ℝ := (2 * C_rem * M_x + 4 * C_φ' * L_q) * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * G
  let A₃ : ℝ := Q_rem * η * ‖h‖ * G
  let dom : ℝ → ℝ := fun s ↦
    A₁ * ((s - r) ^ 2 * Real.exp (-c2 * (s - r))) +
    A₂ * ((s - r) * Real.exp (-c * (s - r))) +
    A₃ * Real.exp (-c * (s - r))
  have hdom_int : IntegrableOn dom (Ioi r) :=
    ((hsq2.1.const_mul A₁).add (hmul1.1.const_mul A₂)).add (hexp0.1.const_mul A₃)
  have hpt : ∀ s ∈ Ioi r,
      ‖(Complex.exp (2 * (φx r - φx s)) * q₁x s -
        Complex.exp (2 * (φ₀ r - φ₀ s)) * q₁₀ s -
        h * Complex.exp (2 * (φ₀ r - φ₀ s)) * (2 * (φ' r - φ' s) * q₁₀ s + q₁' s)) * g₂ s‖ ≤
      dom s := by
    intro s hs
    have hrs : r ≤ s := hs.out.le
    set E₀ := Complex.exp (2 * (φ₀ r - φ₀ s))
    set Δ := 2 * ((φx r - φx s) - (φ₀ r - φ₀ s))
    set D := 2 * (φ' r - φ' s)
    have hsplit : Complex.exp (2 * (φx r - φx s)) * q₁x s -
          Complex.exp (2 * (φ₀ r - φ₀ s)) * q₁₀ s -
          h * Complex.exp (2 * (φ₀ r - φ₀ s)) * (D * q₁₀ s + q₁' s) =
        E₀ * ((Complex.exp Δ - 1 - Δ) * q₁x s +
          (Δ - h * D) * q₁x s +
          h * D * (q₁x s - q₁₀ s) +
          (q₁x s - q₁₀ s - h * q₁' s)) := by
      have hexp_eq : Complex.exp (2 * (φx r - φx s)) = E₀ * Complex.exp Δ := by
        dsimp [E₀, Δ]; rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_eq]; ring
    rw [hsplit, norm_mul, norm_mul]
    have hE₀ : ‖E₀‖ ≤ Real.exp (-c * (s - r)) := by
      dsimp [E₀, c]; rw [Complex.norm_exp, show (2 * (φ₀ r - φ₀ s)).re =
        2 * ((φ₀ r).re - (φ₀ s).re) by simp]
      exact Real.exp_le_exp.mpr (by linarith [hre s hrs])
    have hΔ_le := hΔ s hrs
    have hΔ_exp : Real.exp (-c * (s - r)) * Real.exp ‖Δ‖ ≤ Real.exp (-c2 * (s - r)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : 2 * C_Δ * ‖h‖ ≤ 1 := by
        have hle : ‖h‖ ≤ 1 / (4 * C_Δ + 4) := le_trans hhη hη_bd
        have hpos : 0 < 4 * C_Δ + 4 := by linarith
        have hmul := (le_div_iff₀ hpos).mp hle
        have : 2 * C_Δ * ‖h‖ ≤ ‖h‖ * (4 * C_Δ + 4) := by
          have : 0 ≤ ‖h‖ * (2 * C_Δ + 4) := by positivity
          linarith
        linarith
      have h2 : (R₀ + r) ^ (-(1 / 2 : ℝ)) ≤ c2 := by
        calc (R₀ + r) ^ (-(1 / 2 : ℝ)) ≤ (R₀ + r) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
          _ = c2 := rfl
      have h3 : ‖Δ‖ ≤ c2 * (s - r) := by
        calc ‖Δ‖ ≤ 2 * C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) := hΔ_le
          _ ≤ 1 * c2 * (s - r) := by
              have : 2 * C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) ≤ 1 * c2 :=
                mul_le_mul h1 h2 (by positivity) (by norm_num)
              exact mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hrs)
          _ = c2 * (s - r) := by ring
      dsimp [c, c2] at h3 ⊢; linarith
    have hT1 : ‖E₀‖ * ‖(Complex.exp Δ - 1 - Δ) * q₁x s‖ ≤
        4 * C_Δ ^ 2 * M_x * η * ‖h‖ * (R₀ + r) ^ (-(1 : ℝ)) *
          ((s - r) ^ 2 * Real.exp (-c2 * (s - r))) := by
      rw [norm_mul]
      have hΔ2 : ‖Δ‖ ^ 2 ≤ 4 * C_Δ ^ 2 * η * ‖h‖ * (R₀ + r) ^ (-(1 : ℝ)) * (s - r) ^ 2 := by
        have hpow2 : ((R₀ + r) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = (R₀ + r) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_natCast ((R₀ + r) ^ _) 2, ← Real.rpow_mul hpos_r.le]; norm_num
        calc ‖Δ‖ ^ 2
          _ ≤ (2 * C_Δ * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hΔ_le 2
          _ = 4 * C_Δ ^ 2 * ‖h‖ ^ 2 * ((R₀ + r) ^ (-(1 / 2 : ℝ))) ^ 2 * (s - r) ^ 2 := by ring
          _ = 4 * C_Δ ^ 2 * ‖h‖ ^ 2 * (R₀ + r) ^ (-(1 : ℝ)) * (s - r) ^ 2 := by rw [hpow2]
          _ ≤ 4 * C_Δ ^ 2 * (η * ‖h‖) * (R₀ + r) ^ (-(1 : ℝ)) * (s - r) ^ 2 := by
              have : ‖h‖ ^ 2 ≤ η * ‖h‖ := by nlinarith [norm_nonneg h]
              gcongr
          _ = 4 * C_Δ ^ 2 * η * ‖h‖ * (R₀ + r) ^ (-(1 : ℝ)) * (s - r) ^ 2 := by ring
      calc ‖E₀‖ * (‖Complex.exp Δ - 1 - Δ‖ * ‖q₁x s‖)
        _ ≤ Real.exp (-c * (s - r)) * ((‖Δ‖ ^ 2 * Real.exp ‖Δ‖) * M_x) := by
            refine mul_le_mul hE₀ (mul_le_mul (norm_cexp_sub_one_sub_le Δ) (hqx s hrs)
              (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = (Real.exp (-c * (s - r)) * Real.exp ‖Δ‖) * (‖Δ‖ ^ 2 * M_x) := by ring
        _ ≤ Real.exp (-c2 * (s - r)) *
              ((4 * C_Δ ^ 2 * η * ‖h‖ * (R₀ + r) ^ (-(1 : ℝ)) * (s - r) ^ 2) * M_x) :=
            mul_le_mul hΔ_exp (mul_le_mul_of_nonneg_right hΔ2 hM_x) (by positivity) (by positivity)
        _ = _ := by ring
    have hT2 : ‖E₀‖ * ‖(Δ - h * D) * q₁x s‖ ≤
        2 * C_rem * M_x * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) *
          ((s - r) * Real.exp (-c * (s - r))) := by
      rw [norm_mul]
      calc ‖E₀‖ * (‖Δ - h * D‖ * ‖q₁x s‖)
        _ ≤ Real.exp (-c * (s - r)) *
              ((2 * C_rem * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r)) * M_x) :=
            mul_le_mul hE₀ (mul_le_mul (hΔ_rem s hrs) (hqx s hrs) (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = _ := by ring
    have hT3 : ‖E₀‖ * ‖h * D * (q₁x s - q₁₀ s)‖ ≤
        4 * C_φ' * L_q * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) *
          ((s - r) * Real.exp (-c * (s - r))) := by
      rw [norm_mul, norm_mul]
      have hsq : ‖h‖ ^ 2 ≤ η * ‖h‖ := by nlinarith [norm_nonneg h]
      calc ‖E₀‖ * (‖h‖ * ‖D‖ * ‖q₁x s - q₁₀ s‖)
        _ ≤ Real.exp (-c * (s - r)) *
              (‖h‖ * (4 * C_φ' * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r)) * (L_q * ‖h‖)) := by
            refine mul_le_mul hE₀ ?_ (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hD s hrs) (norm_nonneg h))
              (hq_lip s hrs) (norm_nonneg _) (by positivity)
        _ = 4 * C_φ' * L_q * ‖h‖ ^ 2 * (R₀ + r) ^ (-(1 / 2 : ℝ)) *
              ((s - r) * Real.exp (-c * (s - r))) := by ring
        _ ≤ 4 * C_φ' * L_q * (η * ‖h‖) * (R₀ + r) ^ (-(1 / 2 : ℝ)) *
              ((s - r) * Real.exp (-c * (s - r))) := by
            have hsr : 0 ≤ s - r := sub_nonneg.mpr hrs
            gcongr
        _ = _ := by ring
    have hT4 : ‖E₀‖ * ‖q₁x s - q₁₀ s - h * q₁' s‖ ≤ Q_rem * η * ‖h‖ * Real.exp (-c * (s - r)) := by
      calc ‖E₀‖ * ‖q₁x s - q₁₀ s - h * q₁' s‖
        _ ≤ Real.exp (-c * (s - r)) * (Q_rem * η * ‖h‖) :=
            mul_le_mul hE₀ (hq_rem s hrs) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have htri : ‖(Complex.exp Δ - 1 - Δ) * q₁x s + (Δ - h * D) * q₁x s +
          h * D * (q₁x s - q₁₀ s) + (q₁x s - q₁₀ s - h * q₁' s)‖ ≤
        ‖(Complex.exp Δ - 1 - Δ) * q₁x s‖ + ‖(Δ - h * D) * q₁x s‖ +
          ‖h * D * (q₁x s - q₁₀ s)‖ + ‖q₁x s - q₁₀ s - h * q₁' s‖ := by
      have ha := norm_add_le ((Complex.exp Δ - 1 - Δ) * q₁x s + (Δ - h * D) * q₁x s +
        h * D * (q₁x s - q₁₀ s)) (q₁x s - q₁₀ s - h * q₁' s)
      have hb := norm_add_le ((Complex.exp Δ - 1 - Δ) * q₁x s + (Δ - h * D) * q₁x s)
        (h * D * (q₁x s - q₁₀ s))
      have hc := norm_add_le ((Complex.exp Δ - 1 - Δ) * q₁x s) ((Δ - h * D) * q₁x s)
      linarith
    have hsum_bd : ‖E₀‖ * ‖(Complex.exp Δ - 1 - Δ) * q₁x s + (Δ - h * D) * q₁x s +
          h * D * (q₁x s - q₁₀ s) + (q₁x s - q₁₀ s - h * q₁' s)‖ ≤
        4 * C_Δ ^ 2 * M_x * η * ‖h‖ * (R₀ + r) ^ (-(1 : ℝ)) *
          ((s - r) ^ 2 * Real.exp (-c2 * (s - r))) +
        (2 * C_rem * M_x + 4 * C_φ' * L_q) * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) *
          ((s - r) * Real.exp (-c * (s - r))) +
        Q_rem * η * ‖h‖ * Real.exp (-c * (s - r)) := by
      have h1 := mul_le_mul_of_nonneg_left htri (norm_nonneg E₀)
      linarith
    calc ‖E₀‖ * ‖(Complex.exp Δ - 1 - Δ) * q₁x s + (Δ - h * D) * q₁x s +
            h * D * (q₁x s - q₁₀ s) + (q₁x s - q₁₀ s - h * q₁' s)‖ * ‖g₂ s‖
      _ ≤ (4 * C_Δ ^ 2 * M_x * η * ‖h‖ * (R₀ + r) ^ (-(1 : ℝ)) *
              ((s - r) ^ 2 * Real.exp (-c2 * (s - r))) +
            (2 * C_rem * M_x + 4 * C_φ' * L_q) * η * ‖h‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) *
              ((s - r) * Real.exp (-c * (s - r))) +
            Q_rem * η * ‖h‖ * Real.exp (-c * (s - r))) * G :=
          mul_le_mul hsum_bd (hg₂ s hrs) (norm_nonneg _) (by positivity)
      _ = dom s := by dsimp [dom, A₁, A₂, A₃]; ring
  have hint_le : ‖∫ s in Ioi r,
      (Complex.exp (2 * (φx r - φx s)) * q₁x s -
       Complex.exp (2 * (φ₀ r - φ₀ s)) * q₁₀ s -
       h * Complex.exp (2 * (φ₀ r - φ₀ s)) * (2 * (φ' r - φ' s) * q₁₀ s + q₁' s)) * g₂ s‖ ≤
      ∫ s in Ioi r, dom s := by
    calc ‖∫ s in Ioi r, _‖
      _ ≤ ∫ s in Ioi r, ‖(Complex.exp (2 * (φx r - φx s)) * q₁x s -
          Complex.exp (2 * (φ₀ r - φ₀ s)) * q₁₀ s -
          h * Complex.exp (2 * (φ₀ r - φ₀ s)) * (2 * (φ' r - φ' s) * q₁₀ s + q₁' s)) * g₂ s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi r, dom s := setIntegral_mono_on hint.norm hdom_int measurableSet_Ioi hpt
  have hdom_eval : ∫ s in Ioi r, dom s = A₁ * (2 / c2 ^ 3) + A₂ * (1 / c ^ 2) + A₃ * (1 / c) := by
    have h12 : IntegrableOn (fun s ↦ A₁ * ((s - r) ^ 2 * Real.exp (-c2 * (s - r))) +
        A₂ * ((s - r) * Real.exp (-c * (s - r)))) (Ioi r) :=
      (hsq2.1.const_mul A₁).add (hmul1.1.const_mul A₂)
    dsimp [dom]
    rw [integral_add h12 (hexp0.1.const_mul A₃),
      integral_add (hsq2.1.const_mul A₁) (hmul1.1.const_mul A₂),
      integral_const_mul, integral_const_mul, integral_const_mul, hsq2.2, hmul1.2, hexp0.2]
  have hterm1 : (R₀ + r) ^ (5 / 4 : ℝ) * (A₁ * (2 / c2 ^ 3)) ≤ 8 * C_Δ ^ 2 * M_x * η * ‖h‖ * G := by
    have hc23 : c2 ^ 3 = (R₀ + r) ^ (9 / 2 : ℝ) := by
      dsimp [c2]; rw [← Real.rpow_natCast ((R₀ + r) ^ _) 3, ← Real.rpow_mul hpos_r.le]; norm_num
    rw [hc23]
    have hpow : (R₀ + r) ^ (5 / 4 : ℝ) * (R₀ + r) ^ (-(1 : ℝ)) / (R₀ + r) ^ (9 / 2 : ℝ) =
        (R₀ + r) ^ (-(17 / 4 : ℝ)) := by
      rw [← Real.rpow_add hpos_r, ← Real.rpow_sub hpos_r]; norm_num
    have hle1 : (R₀ + r) ^ (-(17 / 4 : ℝ)) ≤ 1 := by
      calc (R₀ + r) ^ (-(17 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(17 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by norm_num)
        _ = 1 := Real.one_rpow _
    have heq : (R₀ + r) ^ (5 / 4 : ℝ) * (A₁ * (2 / (R₀ + r) ^ (9 / 2 : ℝ))) =
        (8 * C_Δ ^ 2 * M_x * η * ‖h‖ * G) *
          ((R₀ + r) ^ (5 / 4 : ℝ) * (R₀ + r) ^ (-(1 : ℝ)) / (R₀ + r) ^ (9 / 2 : ℝ)) := by
      dsimp [A₁]; ring
    rw [heq, hpow]
    exact le_trans (mul_le_mul_of_nonneg_left hle1 (by positivity)) (mul_one _).le
  have hterm2 : (R₀ + r) ^ (5 / 4 : ℝ) * (A₂ * (1 / c ^ 2)) ≤
      (C_rem * M_x + C_φ' * L_q) * η * ‖h‖ * G := by
    have hc2 : c ^ 2 = 4 * (R₀ + r) ^ (3 : ℝ) := by
      dsimp [c]
      rw [mul_pow, ← Real.rpow_natCast ((R₀ + r) ^ _) 2, ← Real.rpow_mul hpos_r.le]; norm_num
    rw [hc2]
    have hpow : (R₀ + r) ^ (5 / 4 : ℝ) * (R₀ + r) ^ (-(1 / 2 : ℝ)) / (R₀ + r) ^ (3 : ℝ) =
        (R₀ + r) ^ (-(9 / 4 : ℝ)) := by
      rw [← Real.rpow_add hpos_r, ← Real.rpow_sub hpos_r]; norm_num
    have hle1 : (R₀ + r) ^ (-(9 / 4 : ℝ)) ≤ 1 := by
      calc (R₀ + r) ^ (-(9 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(9 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by norm_num)
        _ = 1 := Real.one_rpow _
    have heq : (R₀ + r) ^ (5 / 4 : ℝ) * (A₂ * (1 / (4 * (R₀ + r) ^ (3 : ℝ)))) =
        ((C_rem * M_x / 2 + C_φ' * L_q) * η * ‖h‖ * G) *
          ((R₀ + r) ^ (5 / 4 : ℝ) * (R₀ + r) ^ (-(1 / 2 : ℝ)) / (R₀ + r) ^ (3 : ℝ)) := by
      dsimp [A₂]; ring
    rw [heq, hpow]
    have h1 : ((C_rem * M_x / 2 + C_φ' * L_q) * η * ‖h‖ * G) * (R₀ + r) ^ (-(9 / 4 : ℝ)) ≤
        (C_rem * M_x / 2 + C_φ' * L_q) * η * ‖h‖ * G :=
      le_trans (mul_le_mul_of_nonneg_left hle1 (by positivity)) (mul_one _).le
    have h2 : 0 ≤ C_rem * M_x / 2 * η * ‖h‖ * G := by positivity
    linarith
  have hterm3 : (R₀ + r) ^ (5 / 4 : ℝ) * (A₃ * (1 / c)) ≤ Q_rem * η * ‖h‖ * G := by
    have hpow : (R₀ + r) ^ (5 / 4 : ℝ) / (R₀ + r) ^ (3 / 2 : ℝ) = (R₀ + r) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_sub hpos_r]; norm_num
    have hle1 : (R₀ + r) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      calc (R₀ + r) ^ (-(1 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by norm_num)
        _ = 1 := Real.one_rpow _
    have heq : (R₀ + r) ^ (5 / 4 : ℝ) * (A₃ * (1 / c)) =
        (Q_rem * η * ‖h‖ * G / 2) * ((R₀ + r) ^ (5 / 4 : ℝ) / (R₀ + r) ^ (3 / 2 : ℝ)) := by
      dsimp [A₃, c]; ring
    rw [heq, hpow]
    have h1 : (Q_rem * η * ‖h‖ * G / 2) * (R₀ + r) ^ (-(1 / 4 : ℝ)) ≤ Q_rem * η * ‖h‖ * G / 2 :=
      le_trans (mul_le_mul_of_nonneg_left hle1 (by positivity)) (mul_one _).le
    have h2 : 0 ≤ Q_rem * η * ‖h‖ * G := by positivity
    linarith
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hpos_r.le (5 / 4 : ℝ))
  rw [hdom_eval] at hmul_le
  linarith [mul_add ((R₀ + r) ^ (5 / 4 : ℝ)) (A₁ * (2 / c2 ^ 3) + A₂ * (1 / c ^ 2)) (A₃ * (1 / c)),
    mul_add ((R₀ + r) ^ (5 / 4 : ℝ)) (A₁ * (2 / c2 ^ 3)) (A₂ * (1 / c ^ 2))]

end KernelBounds

end

end PaperLib.Analysis.PainleveI
