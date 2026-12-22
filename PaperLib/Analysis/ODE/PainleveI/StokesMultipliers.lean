module

public import PaperLib.Analysis.ODE.PainleveI.CanonicalStokes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stokes Multipliers for the Painlevé I Lax Pair

This module develops the monodromy invariants of the canonical subdominant solutions
`stokesSolution` constructed in `CanonicalStokes`. Using large-radius arc transport across the
sector half-angle $\pi / 5$ to the midline ray $\arg \lambda = \theta_k + \pi / 5$, we prove the
exact adjacent Wronskian $W(\psi_k, \psi_{k+1}) = i$ (`laxDet_stokesSolution_succ`), define the
Stokes multipliers $s_k := -i W(\psi_{k-1}, \psi_{k+1})$ (`stokesMult`), and establish
periodicity $s_{k+5} = s_k$, the cyclic Plücker relation $s_{k+3} = s_k s_{k+1} - 1$, and
five-fold rotational covariance $s_k(x, \omega^2 y, \omega^3 y') = s_{k-2}(\omega x, y, y')$.

## References

* A. A. Kapaev, *Asymptotic behavior of the solutions of the Painlevé equation of the first
  kind*, *Differential Equations* **24** (1988), no. 10, 1107–1115.
* A. A. Kapaev and A. V. Kitaev, *Connection formulae for the first Painlevé transcendent in
  the complex domain*, *Lett. Math. Phys.* **27** (1993), no. 4, 243–252 (MR1223209).
* A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  *J. Phys. A: Math. Gen.* **37** (2004), no. 46, 11149–11167,
  DOI: 10.1088/0305-4470/37/46/005 (MR2101869).
* A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov, *Painlevé Transcendents:
  The Riemann–Hilbert Approach*, Mathematical Surveys and Monographs **128**, AMS,
  Providence, RI, 2006, ISBN 978-0-8218-3651-4 (MR2264522).
-/

public section

namespace PaperLib.Analysis.PainleveI

open Complex Filter MeasureTheory Set
open scoped Topology Interval BoundedContinuousFunction

/-! ### 1. Large-Radius Arc Transport, Adjacent Wronskian, and Stokes Multipliers -/

section StokesMultipliers

/-- Evaluation of `stokesSolution k x y yp` along any ray starting at `R₀ ≥ stokesRadius x y yp`
via the weighted Volterra fixed point `exists_stokesRay_fixedPoint`. -/
lemma stokesSolution_eq_ray_fixedPoint (k : ℤ) (x y yp : ℂ) {R₀ : ℝ}
    (hR₀ : stokesRadius x y yp ≤ R₀) :
    let w : ℝ → ℝ := fun r ↦ (R₀ + r) ^ (5 / 4 : ℝ)
    let γ : ℝ → ℂ := fun r ↦ ((R₀ + r : ℝ) : ℂ) * stokesDir k
    let φ : ℝ → ℂ := fun r ↦ laxPhase y (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)
    ∀ (K : RaySpace →L[ℂ] RaySpace) (hK : ‖K‖ ≤ 1 / 2),
      let g := linResolvent K hK rayConstOne
      let m : ℝ → ℂ × ℂ := fun r ↦ ((w r : ℂ)⁻¹ * (g (clampNonneg r)).1, (g (clampNonneg r)).2)
      (∀ r > 0, HasDerivAt (fun t ↦ (m t).1)
        (2 * (stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)) *
          (m r).1 +
          (stokesDir k * laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)) * (m r).2) r ∧
        HasDerivAt (fun t ↦ (m t).2)
          ((stokesDir k * laxQMinus y yp (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)) * (m r).1) r) →
      Tendsto m atTop (𝓝 (0, 1)) →
      ∀ r ≥ 1, stokesSolution k x y yp (γ r) =
        Complex.exp (-φ r) • laxGaugeT (stokesU k y (γ r)) (m r) := by
  intro w γ φ K hK g m hode hlim
  have h16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x y yp) hR₀
  have h16y : 16 * ‖y‖ + 1 ≤ R₀ := by
    have h1 := hR₀; rw [stokesRadius_def] at h1
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1
  have hslit : ∀ r ≥ 0, (stokesDir k)⁻¹ * (γ r + 2 * y) ∈ Complex.slitPlane := by
    intro r hr; left
    have hre : ((stokesDir k)⁻¹ * (γ r + 2 * y)).re =
        (R₀ + r) + ((stokesDir k)⁻¹ * (2 * y)).re := by
      dsimp [γ]; have hd := stokesDir_ne_zero k
      rw [mul_add, ← mul_assoc, mul_comm (stokesDir k)⁻¹, mul_assoc, inv_mul_cancel₀ hd, mul_one,
        Complex.add_re, Complex.ofReal_re]
    rw [hre]
    have h1 := neg_abs_le ((stokesDir k)⁻¹ * (2 * y)).re
    have h2 := Complex.abs_re_le_norm ((stokesDir k)⁻¹ * (2 * y))
    have h3 : ‖(stokesDir k)⁻¹ * (2 * y)‖ = 2 * ‖y‖ := by
      rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have hadd_ne : ∀ r ≥ 0, γ r + 2 * y ≠ 0 := fun r hr h0 ↦
    Complex.slitPlane_ne_zero (hslit r hr) (by simp [h0])
  let v₀ : ℂ × ℂ := Complex.exp (-φ 1) • laxGaugeT (stokesU k y (γ 1)) (m 1)
  let ψ : ℂ → ℂ × ℂ := laxFlow x y yp (γ 1) v₀
  have hmatch : ∀ r : ℝ, 1 ≤ r →
      ψ (γ r) = Complex.exp (-φ r) • laxGaugeT (stokesU k y (γ r)) (m r) := by
    intro r hr
    by_cases heq : r = 1
    · subst heq; exact laxFlow_eval_self x y yp (γ 1) v₀
    · have hr1 : 1 < r := lt_of_le_of_ne hr (Ne.symm heq)
      let seg : ℝ → ℝ := fun t ↦ 1 + t * (r - 1)
      have hseg_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ seg t := fun t ht ↦ by
        dsimp [seg]; nlinarith [ht.1]
      have hseg_γ : ∀ t : ℝ, γ (seg t) = γ 1 + (t : ℂ) * (γ r - γ 1) := fun t ↦ by
        dsimp [γ, seg]; push_cast; ring
      let lhs : ℝ → ℂ × ℂ := fun t ↦ ψ (γ (seg t))
      let rhs : ℝ → ℂ × ℂ := fun t ↦
        Complex.exp (-φ (seg t)) • laxGaugeT (stokesU k y (γ (seg t))) (m (seg t))
      have hseg_d : ∀ t : ℝ, HasDerivAt seg (r - 1) t := fun t ↦ by
        simpa [seg] using ((hasDerivAt_id t).mul_const (r - 1)).const_add 1
      have hγ_seg_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ γ (seg τ)) (γ r - γ 1) t := fun t ↦ by
        have h1 : HasDerivAt (fun τ : ℝ ↦ γ 1 + (τ : ℂ) * (γ r - γ 1)) (γ r - γ 1) t := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (γ r - γ 1)).const_add (γ 1)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall hseg_γ)
      have hlhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt lhs ((γ r - γ 1) • laxA x y yp (γ (seg t)) (lhs t)) t := fun t _ ↦ by
        have h := ((hasDerivAt_laxFlow x y yp (γ 1) v₀ (γ (seg t))).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt t (hγ_seg_d t)
        simpa [lhs, Function.comp_def, smul_eq_mul] using h
      have hrhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt rhs ((γ r - γ 1) • laxA x y yp (γ (seg t)) (rhs t)) t := fun t ht ↦ by
        have hs1 : 0 < seg t := lt_of_lt_of_le zero_lt_one (hseg_ge t ht)
        have hu_d : HasDerivAt (fun τ ↦ stokesU k y (γ (seg τ)))
            ((γ r - γ 1) * stokesU k y (γ (seg t)) / (4 * (γ (seg t) + 2 * y))) t :=
          hasDerivAt_stokesU_comp k y (hγ_seg_d t) (hslit (seg t) hs1.le)
        have hφ_d : HasDerivAt (fun τ ↦ φ (seg τ))
            ((γ r - γ 1) * laxPhaseDeriv y (6 * y ^ 2 - x)
              (stokesU k y (γ (seg t))) (γ (seg t))) t :=
          hasDerivAt_laxPhase_lambda (γ := fun τ ↦ γ (seg τ))
            (u := fun τ ↦ stokesU k y (γ (seg τ)))
            (stokesU_ne_zero k (hadd_ne (seg t) hs1.le))
            (stokesU_pow_four k (hadd_ne (seg t) hs1.le)) (hγ_seg_d t) hu_d
        have hdiff_eq : γ r - γ 1 = ((r - 1 : ℝ) : ℂ) * stokesDir k := by
          dsimp [γ]; push_cast; ring
        have hm1_d : HasDerivAt (fun τ ↦ (m (seg τ)).1)
            ((γ r - γ 1) * (2 * laxPhaseDeriv y (6 * y ^ 2 - x)
              (stokesU k y (γ (seg t))) (γ (seg t)) * (m (seg t)).1 +
              laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y (γ (seg t))) (γ (seg t)) *
              (m (seg t)).2)) t := by
          have hcomp := (hode (seg t) hs1).1.scomp t (hseg_d t)
          refine hcomp.congr_deriv ?_
          rw [hdiff_eq, Complex.real_smul]; ring
        have hm2_d : HasDerivAt (fun τ ↦ (m (seg τ)).2)
            ((γ r - γ 1) * (laxQMinus y yp (6 * y ^ 2 - x)
              (stokesU k y (γ (seg t))) (γ (seg t)) * (m (seg t)).1)) t := by
          have hcomp := (hode (seg t) hs1).2.scomp t (hseg_d t)
          refine hcomp.congr_deriv ?_
          rw [hdiff_eq, Complex.real_smul]; ring
        exact hasDerivAt_lax_gauge_ode (x := x) (y := y) (yp := yp)
          (γ := fun τ ↦ γ (seg τ)) (u := fun τ ↦ stokesU k y (γ (seg τ)))
          (φ := fun τ ↦ φ (seg τ)) (m := fun τ ↦ m (seg τ)) rfl
          (stokesU_ne_zero k (hadd_ne (seg t) hs1.le))
          (stokesU_pow_four k (hadd_ne (seg t) hs1.le)) hu_d hφ_d hm1_d hm2_d
      have huniq := lax_ode_unique_segment (x := x) (y := y) (yp := yp) (ζ₀ := γ 1) (ζ₁ := γ r)
        (fun t ht ↦ (hlhs_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hrhs_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by simpa [hseg_γ] using (hlhs_d t ht).hasDerivWithinAt)
        (fun t ht ↦ by simpa [hseg_γ] using (hrhs_d t ht).hasDerivWithinAt)
        (by dsimp [lhs, rhs, seg]; simp [ψ, laxFlow_eval_self, v₀])
      have h1 := huniq 1 (right_mem_Icc.mpr zero_le_one)
      dsimp [lhs, rhs, seg] at h1
      simpa using h1
  have hψ_eq : ψ = stokesSolution k x y yp := by
    refine stokesSolution_eq_of_asymp k (R := R₀) (hasDerivAt_laxFlow x y yp (γ 1) v₀) ?_
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    dsimp only
    change m r = Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r))
    rw [hmatch r hr]
    have hexp : Complex.exp (φ r) * Complex.exp (-φ r) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hinv := laxGaugeT_inv_left (stokesU_ne_zero k (hadd_ne r (by linarith))) (m r)
    have hlin : laxGaugeTInv (stokesU k y (γ r))
        (Complex.exp (-φ r) • laxGaugeT (stokesU k y (γ r)) (m r)) =
        Complex.exp (-φ r) • m r := by
      have hsm : laxGaugeTInv (stokesU k y (γ r))
          (Complex.exp (-φ r) • laxGaugeT (stokesU k y (γ r)) (m r)) =
          Complex.exp (-φ r) • laxGaugeTInv (stokesU k y (γ r))
            (laxGaugeT (stokesU k y (γ r)) (m r)) := by
        ext <;> simp [laxGaugeTInv_def] <;> ring
      rw [hsm, hinv]
    rw [hlin, smul_smul, hexp, one_smul]
  intro r hr
  rw [← hψ_eq]
  exact hmatch r hr

/-- Elementary upper bound on the arc phase-derivative real part:
along $\gamma_R(t) = R e^{i(\theta_j + \sigma t)}$ with $\sigma \in \{1, -1\}$ and
$t \in [0, \pi/5]$, for $R \ge \max(16, 16\|y\| + 1)$,
$$\mathrm{Re}\bigl(\gamma_R'(t)\,\Phi'(\tilde u_j(\gamma_R(t)), \gamma_R(t))\bigr)
\le -3 R^{5/2} t + (16 \|y\|^2 + \|6y^2 - x\| + 1) R^{1/2}.$$ -/
private lemma stokes_arc_phaseDeriv_re_le (j : ℤ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {x y : ℂ} {R : ℝ} (h16 : 16 ≤ R) (h16y : 16 * ‖y‖ + 1 ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (Real.pi / 5)) :
    let ζ : ℂ := (R : ℂ) * stokesDir j * Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I)
    let γ' : ℂ := (sgn : ℂ) * Complex.I * ζ
    (γ' * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU j y ζ) ζ).re ≤
      -3 * R ^ (5 / 2 : ℝ) * t + (16 * ‖y‖ ^ 2 + ‖6 * y ^ 2 - x‖ + 1) * R ^ (1 / 2 : ℝ) := by
  intro ζ γ'
  have hR_pos : 0 < R := by linarith
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
  have he_ne : Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hζ_ne : ζ ≠ 0 := mul_ne_zero (mul_ne_zero hR_ne (stokesDir_ne_zero j)) he_ne
  have hζ_norm : ‖ζ‖ = R := by
    dsimp [ζ]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      norm_stokesDir, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
  let δ : ℂ := 2 * y / ζ
  have hδ_norm : ‖δ‖ = 2 * ‖y‖ / R := by
    dsimp [δ]; rw [norm_div, norm_mul, Complex.norm_ofNat, hζ_norm]
  have hδ_le : ‖δ‖ ≤ 1 / 8 := by
    rw [hδ_norm, div_le_iff₀ hR_pos]; linarith
  have h1δ_re : (7 / 8 : ℝ) ≤ (1 + δ).re := by
    rw [Complex.add_re, Complex.one_re]
    have := neg_abs_le δ.re
    have := Complex.abs_re_le_norm δ
    linarith
  have h1δ_ne : 1 + δ ≠ 0 := fun h0 ↦ by simp [h0] at h1δ_re; linarith
  have hw_eq : (stokesDir j)⁻¹ * (ζ + 2 * y) =
      (R : ℂ) * (Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) * (1 + δ)) := by
    dsimp [ζ, δ]
    have hdne := stokesDir_ne_zero j
    field_simp [hdne, hR_ne, he_ne]
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hst_bd : |sgn * t| ≤ Real.pi / 5 := by
    rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg ht.1]; exact ht.2
  have harg_e : (Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I)).arg = sgn * t := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [(abs_le.mp hst_bd).1, Real.pi_pos],
      by linarith [(abs_le.mp hst_bd).2, Real.pi_pos]⟩
  have harg_1δ : |(1 + δ).arg| < Real.pi / 2 := abs_lt.mpr
    ⟨by linarith [Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith : 0 < (1 + δ).re))],
     Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith : 0 < (1 + δ).re))⟩
  have hlog_prod : Complex.log ((R : ℂ) *
        (Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) * (1 + δ))) =
      (Real.log R : ℂ) + (((sgn * t : ℝ) : ℂ) * Complex.I) + Complex.log (1 + δ) := by
    rw [Complex.log_ofReal_mul hR_pos (mul_ne_zero he_ne h1δ_ne)]
    rw [Complex.log_mul he_ne h1δ_ne
      ⟨by rw [harg_e]; linarith [(abs_le.mp hst_bd).1, (abs_lt.mp harg_1δ).1, Real.pi_pos],
       by rw [harg_e]; linarith [(abs_le.mp hst_bd).2, (abs_lt.mp harg_1δ).2, Real.pi_pos]⟩]
    have hle : Complex.log (Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I)) =
        ((sgn * t : ℝ) : ℂ) * Complex.I :=
      Complex.log_exp (by simp; linarith [(abs_le.mp hst_bd).1, Real.pi_pos])
        (by simp; linarith [(abs_le.mp hst_bd).2, Real.pi_pos])
    rw [hle, add_assoc]
  set s : ℂ := (1 + δ) ^ (1 / 2 : ℂ)
  have hu2_eq : (stokesU j y ζ) ^ 2 =
      (stokesUPref j) ^ 2 * ((R ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((sgn * t / 2 : ℝ) : ℂ) * Complex.I) * s := by
    rw [stokesU_def, mul_pow, hw_eq]
    have hprod_ne : (R : ℂ) * (Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) * (1 + δ)) ≠ 0 :=
      mul_ne_zero hR_ne (mul_ne_zero he_ne h1δ_ne)
    have hpow2 : (((R : ℂ) * (Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) * (1 + δ))) ^
        (1 / 4 : ℂ)) ^ (2 : ℕ) =
        ((R ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((sgn * t / 2 : ℝ) : ℂ) * Complex.I) * s := by
      rw [Complex.cpow_def_of_ne_zero hprod_ne, ← exp_natCast_mul, hlog_prod]
      have h1 : (2 : ℕ) * (((Real.log R : ℂ) + (((sgn * t : ℝ) : ℂ) * Complex.I) +
            Complex.log (1 + δ)) * (1 / 4 : ℂ)) =
          ((Real.log R : ℂ) * (1 / 2 : ℂ)) + (((sgn * t / 2 : ℝ) : ℂ) * Complex.I) +
            (Complex.log (1 + δ) * (1 / 2 : ℂ)) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_add, ← Complex.cpow_def_of_ne_zero h1δ_ne]
      have hR12 : Complex.exp ((Real.log R : ℂ) * (1 / 2 : ℂ)) = ((R ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [show (Real.log R : ℂ) * (1 / 2 : ℂ) = ((Real.log R * (1 / 2 : ℝ) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hR_pos]
      rw [hR12]
    rw [hpow2]; ring
  have hs_sq : s ^ 2 = 1 + δ := by
    dsimp [s]
    rw [Complex.cpow_def_of_ne_zero h1δ_ne, ← exp_natCast_mul]
    have : (2 : ℕ) * (Complex.log (1 + δ) * (1 / 2 : ℂ)) = Complex.log (1 + δ) := by
      push_cast; ring
    rw [this, Complex.exp_log h1δ_ne]
  have hs_re_pos : 0 < s.re := by
    dsimp [s]
    rw [Complex.cpow_def_of_ne_zero h1δ_ne, Complex.log, add_mul, Complex.exp_add, Complex.mul_re]
    have h1 : (Complex.exp ((Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ))).im = 0 := by
      rw [show (Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ) = ((Real.log ‖1 + δ‖ / 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_im]
    have h2 : 0 < (Complex.exp ((Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ))).re := by
      rw [show (Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ) = ((Real.log ‖1 + δ‖ / 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
      exact Real.exp_pos _
    have h3 : 0 < (Complex.exp (((1 + δ).arg : ℂ) * Complex.I * (1 / 2 : ℂ))).re := by
      rw [show ((1 + δ).arg : ℂ) * Complex.I * (1 / 2 : ℂ) =
          ((((1 + δ).arg / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg_1δ).1, Real.pi_pos],
        by linarith [(abs_lt.mp harg_1δ).2, Real.pi_pos]⟩
    rw [h1, zero_mul, sub_zero]; exact mul_pos h2 h3
  have hs_sub : ‖s - 1‖ ≤ ‖δ‖ := by
    have hprod : (s - 1) * (s + 1) = δ := by linear_combination hs_sq
    have hge1 : (1 : ℝ) ≤ ‖s + 1‖ := by
      have hre : (1 : ℝ) ≤ (s + 1).re := by simp; linarith
      exact hre.trans (Complex.re_le_norm _)
    have hnorm := congrArg norm hprod
    rw [norm_mul] at hnorm
    have : ‖s - 1‖ * 1 ≤ ‖δ‖ := by
      rw [← hnorm]; exact mul_le_mul_of_nonneg_left hge1 (norm_nonneg _)
    linarith
  have hs_norm : ‖s‖ ≤ 2 := by
    have := norm_sub_norm_le s 1
    rw [norm_one] at this; linarith
  have hcancel_err : ‖s * (1 - δ / 2) - 1‖ ≤ 8 * ‖y‖ ^ 2 / R ^ 2 := by
    have hid : s * (1 - δ / 2) - 1 = -(s - 1) ^ 2 * (s + 2) / 2 := by
      linear_combination (s / 2) * hs_sq
    rw [hid, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat]
    have hs2 : ‖s + 2‖ ≤ 4 := by
      calc ‖s + 2‖ ≤ ‖s‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 + 2 := by rw [Complex.norm_ofNat]; linarith
        _ = 4 := by norm_num
    calc ‖s - 1‖ ^ 2 * ‖s + 2‖ / 2
      _ ≤ ‖δ‖ ^ 2 * 4 / 2 := by gcongr
      _ = 2 * (2 * ‖y‖ / R) ^ 2 := by rw [hδ_norm]; ring
      _ = 8 * ‖y‖ ^ 2 / R ^ 2 := by ring
  -- Leading term: γ' * (2 u^2 (ζ - y)) = 2 i sgn R^(5/2) e^{5 i sgn t / 2} * (s (1 - δ/2))
  have hlead_eq : γ' * (2 * (stokesU j y ζ) ^ 2 * (ζ - y)) =
      (2 * (sgn : ℂ) * Complex.I * ((R ^ (5 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((5 * sgn * t / 2 : ℝ) : ℂ) * Complex.I)) * (s * (1 - δ / 2)) := by
    have hζy : ζ - y = ζ * (1 - δ / 2) := by
      dsimp [δ]; field_simp [hζ_ne]
    have hpow52 : ((R : ℂ) * ((R ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (R : ℂ)) =
        ((R ^ (5 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      calc R * R ^ (1 / 2 : ℝ) * R = R ^ (1 : ℝ) * R ^ (1 / 2 : ℝ) * R ^ (1 : ℝ) := by
            simp [Real.rpow_one]
        _ = R ^ (1 + 1 / 2 + 1 : ℝ) := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
        _ = R ^ (5 / 2 : ℝ) := by norm_num
    have hexp52 : Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((sgn * t / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((5 * sgn * t / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hpref := stokesUPref_sq_mul_stokesDir_sq j
    rw [hζy, hu2_eq]
    dsimp [γ', ζ]
    calc (sgn : ℂ) * Complex.I * ((R : ℂ) * stokesDir j *
            Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I)) *
          (2 * ((stokesUPref j) ^ 2 * ((R ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            Complex.exp (((sgn * t / 2 : ℝ) : ℂ) * Complex.I) * s) *
            ((R : ℂ) * stokesDir j * Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) *
              (1 - δ / 2)))
      _ = 2 * (sgn : ℂ) * Complex.I * ((stokesUPref j) ^ 2 * (stokesDir j) ^ 2) *
            ((R : ℂ) * ((R ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (R : ℂ)) *
            (Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((sgn * t / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I)) *
            (s * (1 - δ / 2)) := by ring
      _ = _ := by rw [hpref, mul_one, hpow52, hexp52]
  set P : ℂ := 2 * (sgn : ℂ) * Complex.I * ((R ^ (5 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((5 * sgn * t / 2 : ℝ) : ℂ) * Complex.I)
  have hP_norm : ‖P‖ = 2 * R ^ (5 / 2 : ℝ) := by
    dsimp [P]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, hsgn_abs, mul_one, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hR_pos _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hP_re : P.re ≤ -3 * R ^ (5 / 2 : ℝ) * t := by
    have hre : P.re = -2 * R ^ (5 / 2 : ℝ) * Real.sin (5 * t / 2) := by
      dsimp [P]
      have h1 : (2 * (sgn : ℂ) * Complex.I * ((R ^ (5 / 2 : ℝ) : ℝ) : ℂ)) =
          ((2 * sgn * R ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.mul_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rcases hsgn with rfl | rfl
      · ring_nf
      · have hsn : Real.sin (5 * -1 * t / 2) = -Real.sin (5 * t / 2) := by
          rw [show 5 * -1 * t / 2 = -(5 * t / 2) by ring, Real.sin_neg]
        rw [hsn]; ring
    rw [hre]
    have hsin : 2 / Real.pi * (5 * t / 2) ≤ Real.sin (5 * t / 2) :=
      Real.mul_le_sin (by linarith [ht.1]) (by linarith [ht.2])
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hcoeff : (3 : ℝ) ≤ 2 * (2 / Real.pi * (5 / 2)) := by
      have : 2 * (2 / Real.pi * (5 / 2)) = 10 / Real.pi := by ring
      rw [this, le_div_iff₀ Real.pi_pos]; linarith
    have hR52 : 0 ≤ R ^ (5 / 2 : ℝ) := (Real.rpow_pos_of_pos hR_pos _).le
    have hmul : (3 : ℝ) * t ≤ 2 * Real.sin (5 * t / 2) := by
      calc 3 * t ≤ (2 * (2 / Real.pi * (5 / 2))) * t :=
            mul_le_mul_of_nonneg_right hcoeff ht.1
        _ = 2 * (2 / Real.pi * (5 * t / 2)) := by ring
        _ ≤ 2 * Real.sin (5 * t / 2) := by linarith
    nlinarith
  have hlead_re : (γ' * (2 * (stokesU j y ζ) ^ 2 * (ζ - y))).re ≤
      -3 * R ^ (5 / 2 : ℝ) * t + 16 * ‖y‖ ^ 2 * R ^ (1 / 2 : ℝ) := by
    rw [hlead_eq, show P * (s * (1 - δ / 2)) = P + P * (s * (1 - δ / 2) - 1) by ring,
      Complex.add_re]
    have herr : (P * (s * (1 - δ / 2) - 1)).re ≤ 16 * ‖y‖ ^ 2 * R ^ (1 / 2 : ℝ) := by
      calc (P * (s * (1 - δ / 2) - 1)).re
        _ ≤ ‖P * (s * (1 - δ / 2) - 1)‖ := Complex.re_le_norm _
        _ = ‖P‖ * ‖s * (1 - δ / 2) - 1‖ := norm_mul _ _
        _ ≤ (2 * R ^ (5 / 2 : ℝ)) * (8 * ‖y‖ ^ 2 / R ^ 2) := by
            rw [hP_norm]; exact mul_le_mul_of_nonneg_left hcancel_err (by positivity)
        _ = 16 * ‖y‖ ^ 2 * (R ^ (5 / 2 : ℝ) / R ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring
        _ = 16 * ‖y‖ ^ 2 * R ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_sub hR_pos]; norm_num
    linarith
  -- Second term: γ' * ((6y^2 - x) / (2 u^2))
  have hsec_re : (γ' * ((6 * y ^ 2 - x) / (2 * (stokesU j y ζ) ^ 2))).re ≤
      ‖6 * y ^ 2 - x‖ * R ^ (1 / 2 : ℝ) := by
    have hadd_ge : R / 2 ≤ ‖ζ + 2 * y‖ := by
      have h1 := norm_sub_norm_le ζ (-(2 * y))
      rw [sub_neg_eq_add, hζ_norm, norm_neg, norm_mul, Complex.norm_ofNat] at h1
      linarith
    have hu2_ge : (R / 2) ^ (1 / 2 : ℝ) ≤ ‖(stokesU j y ζ) ^ 2‖ := by
      rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      exact Real.rpow_le_rpow (by linarith) hadd_ge (by norm_num)
    have hsqrt2 : R ^ (1 / 2 : ℝ) ≤ 2 * (R / 2) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hR_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
      have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      nlinarith [Real.rpow_pos_of_pos hR_pos (1 / 2 : ℝ)]
    have hγ'_norm : ‖γ'‖ = R := by
      dsimp [γ']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, Complex.norm_I,
        mul_one, one_mul, hζ_norm]
    calc (γ' * ((6 * y ^ 2 - x) / (2 * (stokesU j y ζ) ^ 2))).re
      _ ≤ ‖γ' * ((6 * y ^ 2 - x) / (2 * (stokesU j y ζ) ^ 2))‖ := Complex.re_le_norm _
      _ = R * (‖6 * y ^ 2 - x‖ / (2 * ‖(stokesU j y ζ) ^ 2‖)) := by
          rw [norm_mul, hγ'_norm, norm_div, norm_mul, Complex.norm_ofNat]
      _ ≤ R * (‖6 * y ^ 2 - x‖ / R ^ (1 / 2 : ℝ)) := by
          gcongr
          linarith
      _ = ‖6 * y ^ 2 - x‖ * (R / R ^ (1 / 2 : ℝ)) := by ring
      _ = ‖6 * y ^ 2 - x‖ * R ^ (1 / 2 : ℝ) := by
          congr 1; conv_lhs => lhs; rw [← Real.rpow_one R]
          rw [← Real.rpow_sub hR_pos]; norm_num
  rw [laxPhaseDeriv_def, mul_add, Complex.add_re]
  have hR12 : 0 ≤ R ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hR_pos _).le
  linarith

/-- Integrated arc phase bound: for $R \ge \max(16, 16\|y\| + 1, B^2)$ with
$B = 16\|y\|^2 + \|6y^2 - x\| + 1$, and all $0 \le s \le t \le \pi/5$,
$$2(\mathrm{Re}\varphi_R(t) - \mathrm{Re}\varphi_R(s)) \le 1 - R^{5/2}(t^2 - s^2).$$ -/
private lemma stokes_arc_phase_re_sub_le (j : ℤ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {x y : ℂ} {R : ℝ} (h16 : 16 ≤ R) (h16y : 16 * ‖y‖ + 1 ≤ R)
    (hB : (16 * ‖y‖ ^ 2 + ‖6 * y ^ 2 - x‖ + 1) ^ 2 ≤ R)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi / 5) :
    let γ : ℝ → ℂ := fun τ ↦
      (R : ℂ) * stokesDir j * Complex.exp (((sgn * τ : ℝ) : ℂ) * Complex.I)
    let φ : ℝ → ℂ := fun τ ↦ laxPhase y (6 * y ^ 2 - x) (stokesU j y (γ τ)) (γ τ)
    2 * ((φ t).re - (φ s).re) ≤ 1 - R ^ (5 / 2 : ℝ) * (t ^ 2 - s ^ 2) := by
  intro γ φ
  set B : ℝ := 16 * ‖y‖ ^ 2 + ‖6 * y ^ 2 - x‖ + 1
  have hR_pos : 0 < R := by linarith
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hslit : ∀ τ ∈ Icc (0 : ℝ) (Real.pi / 5),
      (stokesDir j)⁻¹ * (γ τ + 2 * y) ∈ Complex.slitPlane := by
    intro τ hτ; left
    have hre : ((stokesDir j)⁻¹ * (γ τ + 2 * y)).re =
        R * Real.cos (sgn * τ) + ((stokesDir j)⁻¹ * (2 * y)).re := by
      have h1 : (stokesDir j)⁻¹ * (γ τ + 2 * y) =
          (R : ℂ) * Complex.exp (((sgn * τ : ℝ) : ℂ) * Complex.I) +
            (stokesDir j)⁻¹ * (2 * y) := by
        dsimp [γ]; rw [mul_add]; congr 1; field_simp [stokesDir_ne_zero j]
      rw [h1, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [hre]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (sgn * τ) := by
      have hst : |sgn * τ| ≤ Real.pi / 3 := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg hτ.1]; linarith [hτ.2, Real.pi_pos]
      have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |sgn * τ| :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, (hst.trans (by linarith [Real.pi_pos]))⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hst
      rw [Real.cos_abs, Real.cos_pi_div_three] at h1; exact h1
    have h1 := neg_abs_le ((stokesDir j)⁻¹ * (2 * y)).re
    have h2 := Complex.abs_re_le_norm ((stokesDir j)⁻¹ * (2 * y))
    have h3 : ‖(stokesDir j)⁻¹ * (2 * y)‖ = 2 * ‖y‖ := by
      rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul, norm_mul, Complex.norm_ofNat]
    nlinarith
  have hd : ∀ τ ∈ Icc s t,
      HasDerivAt (fun u : ℝ ↦ (φ u).re)
        (((sgn : ℂ) * Complex.I * γ τ *
          laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU j y (γ τ)) (γ τ)).re) τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Icc (0 : ℝ) (Real.pi / 5) := ⟨le_trans hs hτ.1, le_trans hτ.2 ht⟩
    have hγd : HasDerivAt γ ((sgn : ℂ) * Complex.I * γ τ) τ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ ((sgn * u : ℝ) : ℂ) * Complex.I)
          ((sgn : ℂ) * Complex.I) τ := by
        have hlin : HasDerivAt (fun u : ℝ ↦ ((sgn * u : ℝ) : ℂ)) (sgn : ℂ) τ := by
          simpa using ((hasDerivAt_id τ).const_mul sgn).ofReal_comp
        simpa using hlin.mul_const Complex.I
      have h2 := (h1.cexp).const_mul ((R : ℂ) * stokesDir j)
      refine h2.congr_deriv ?_; dsimp [γ]; ring
    have hadd_ne : γ τ + 2 * y ≠ 0 := fun h0 ↦
      Complex.slitPlane_ne_zero (hslit τ hτ_mem) (by simp [h0])
    have hu := hasDerivAt_stokesU_comp j y hγd (hslit τ hτ_mem)
    have hφc := hasDerivAt_laxPhase_lambda (ypp := 6 * y ^ 2 - x) (γ := γ)
      (u := fun u ↦ stokesU j y (γ u))
      (stokesU_ne_zero j hadd_ne) (stokesU_pow_four j hadd_ne) hγd hu
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hφc
  -- Apply MVT to g(τ) = (-3/2 R^(5/2) τ^2 + B R^(1/2) τ) - (φ τ).re
  let g : ℝ → ℝ := fun τ ↦ -(3 / 2 : ℝ) * R ^ (5 / 2 : ℝ) * τ ^ 2 +
      B * R ^ (1 / 2 : ℝ) * τ - (φ τ).re
  have hg_mono : MonotoneOn g (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) ?_ ?_ ?_
    · exact fun τ hτ ↦
        (((continuous_const.mul (continuous_pow 2)).add
          (continuous_const.mul continuous_id)).continuousOn.continuousWithinAt hτ).sub
          (hd τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      have hτ' := interior_subset hτ
      have hd1 : HasDerivAt (fun u : ℝ ↦ -(3 / 2 : ℝ) * R ^ (5 / 2 : ℝ) * u ^ 2 +
            B * R ^ (1 / 2 : ℝ) * u)
          (-3 * R ^ (5 / 2 : ℝ) * τ + B * R ^ (1 / 2 : ℝ)) τ := by
        have hp := ((hasDerivAt_pow 2 τ).const_mul (-(3 / 2 : ℝ) * R ^ (5 / 2 : ℝ))).add
          ((hasDerivAt_id τ).const_mul (B * R ^ (1 / 2 : ℝ)))
        refine hp.congr_deriv ?_; ring
      exact (hd1.sub (hd τ hτ')).differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hτ' := interior_subset hτ
      have hτ_mem : τ ∈ Icc (0 : ℝ) (Real.pi / 5) := ⟨le_trans hs hτ'.1, le_trans hτ'.2 ht⟩
      have hd1 : HasDerivAt (fun u : ℝ ↦ -(3 / 2 : ℝ) * R ^ (5 / 2 : ℝ) * u ^ 2 +
            B * R ^ (1 / 2 : ℝ) * u)
          (-3 * R ^ (5 / 2 : ℝ) * τ + B * R ^ (1 / 2 : ℝ)) τ := by
        have hp := ((hasDerivAt_pow 2 τ).const_mul (-(3 / 2 : ℝ) * R ^ (5 / 2 : ℝ))).add
          ((hasDerivAt_id τ).const_mul (B * R ^ (1 / 2 : ℝ)))
        refine hp.congr_deriv ?_; ring
      have hgd : HasDerivAt g (-3 * R ^ (5 / 2 : ℝ) * τ + B * R ^ (1 / 2 : ℝ) -
          ((sgn : ℂ) * Complex.I * γ τ *
            laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU j y (γ τ)) (γ τ)).re) τ :=
        hd1.sub (hd τ hτ')
      rw [hgd.deriv]
      linarith [stokes_arc_phaseDeriv_re_le (x := x) j hsgn h16 h16y hτ_mem]
  have hle := hg_mono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  dsimp [g] at hle
  -- 2((φ t).re - (φ s).re) ≤ -3 R^(5/2)(t^2 - s^2) + 2 B R^(1/2)(t - s)
  -- Split -3 = -1 - 2 and bound -2 R^(5/2)(t^2 - s^2) + 2 B R^(1/2)(t - s) ≤ 1
  have hsq_le : (t - s) ^ 2 ≤ t ^ 2 - s ^ 2 := by nlinarith
  have hR52_pos : 0 < R ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  have hquad : -2 * R ^ (5 / 2 : ℝ) * (t - s) ^ 2 + 2 * B * R ^ (1 / 2 : ℝ) * (t - s) ≤ 1 := by
    have hpow_rel : R ^ (1 : ℝ) = (R ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (R ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hR_pos.le]; norm_num
    have hR32 : B ^ 2 * R ^ (1 : ℝ) ≤ 2 * R ^ (5 / 2 : ℝ) := by
      have hR32_eq : R ^ (5 / 2 : ℝ) = R ^ (3 / 2 : ℝ) * R ^ (1 : ℝ) := by
        rw [← Real.rpow_add hR_pos]; norm_num
      have hB_le_R32 : B ^ 2 ≤ 2 * R ^ (3 / 2 : ℝ) := by
        have : R ≤ R ^ (3 / 2 : ℝ) := by
          calc R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
            _ ≤ R ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      rw [hR32_eq]
      have hmul := mul_le_mul_of_nonneg_right hB_le_R32 (Real.rpow_pos_of_pos hR_pos (1 : ℝ)).le
      linarith
    have hfrac : B ^ 2 * (R ^ (1 / 2 : ℝ)) ^ 2 ≤ 2 * R ^ (5 / 2 : ℝ) := by
      rw [← hpow_rel]; exact hR32
    have hkey : 0 ≤ 2 * R ^ (5 / 2 : ℝ) *
        (1 - (-2 * R ^ (5 / 2 : ℝ) * (t - s) ^ 2 + 2 * B * R ^ (1 / 2 : ℝ) * (t - s))) := by
      have hsq := sq_nonneg (2 * R ^ (5 / 2 : ℝ) * (t - s) - B * R ^ (1 / 2 : ℝ))
      linarith
    nlinarith
  nlinarith

/-- Elementary bound $\int_0^t e^{-a(t^2 - s^2)}\,ds \le \frac{2}{\sqrt{a} + a t}$ for $a > 0$,
$t \ge 0$. -/
private lemma integral_arc_exp_bound {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-a * (t ^ 2 - s ^ 2)) ≤ 2 / (Real.sqrt a + a * t) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-a * (t ^ 2 - s ^ 2))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (continuous_pow 2)))
  have hden : 0 < Real.sqrt a + a * t := by positivity
  by_cases hsmall : t ≤ 1 / Real.sqrt a
  · have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-a * (t ^ 2 - s ^ 2)) ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun s hs ↦ ?_
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith [hs.1, hs.2]))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
    have h2 : t ≤ 2 / (Real.sqrt a + a * t) := by
      rw [le_div_iff₀ hden]
      have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      have hta : a * t ≤ Real.sqrt a := by
        have := (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mp hsmall
        nlinarith [Real.sqrt_pos.mpr ha]
      have hts : t * Real.sqrt a ≤ 1 := (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mp hsmall
      nlinarith
    exact h1.trans h2
  · push Not at hsmall
    have ht_pos : 0 < t := lt_trans (by positivity) hsmall
    have hat_pos : 0 < a * t := mul_pos ha ht_pos
    have hcont2 : Continuous (fun s : ℝ ↦ Real.exp (-a * t * (t - s))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-a * (t ^ 2 - s ^ 2)) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-a * t * (t - s)) := by
      refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
        (hcont2.intervalIntegrable 0 t) fun s hs ↦ ?_
      apply Real.exp_le_exp.mpr
      have hts : 0 ≤ t - s := by linarith [hs.2]
      have hdiff : -a * t * (t - s) - (-a * (t ^ 2 - s ^ 2)) = a * s * (t - s) := by ring
      have : 0 ≤ a * s * (t - s) := mul_nonneg (mul_nonneg ha.le hs.1) hts
      linarith
    have hftc : ∫ s in (0 : ℝ)..t, Real.exp (-a * t * (t - s)) =
        (1 - Real.exp (-a * t ^ 2)) / (a * t) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ ↦ Real.exp (-a * t * (t - u)) / (a * t))
            (Real.exp (-a * t * (t - s))) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -a * t * (t - u)) (a * t) s := by
          have := ((hasDerivAt_id s).const_sub t).const_mul (-a * t)
          refine this.congr_deriv ?_; ring
        have h := (hlin.exp).div_const (a * t)
        refine h.congr_deriv ?_; field_simp [hat_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont2.intervalIntegrable 0 t)]
      have h0 : -a * t * (t - t) = 0 := by ring
      have h1' : -a * t * (t - 0) = -a * t ^ 2 := by ring
      rw [h0, Real.exp_zero, h1']; ring
    rw [hftc] at h1
    have h2 : (1 - Real.exp (-a * t ^ 2)) / (a * t) ≤ 1 / (a * t) := by
      gcongr; linarith [Real.exp_pos (-a * t ^ 2)]
    have h3 : 1 / (a * t) ≤ 2 / (Real.sqrt a + a * t) := by
      rw [div_le_div_iff₀ hat_pos hden]
      have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      have hle : Real.sqrt a ≤ a * t := by
        have := (div_lt_iff₀ (Real.sqrt_pos.mpr ha)).mp hsmall
        nlinarith [Real.sqrt_pos.mpr ha]
      linarith
    exact (h1.trans h2).trans h3

/-- Integrated bound for $\int_0^{\pi/5} \frac{2}{R^{5/4} + R^{5/2} t}\,dt \le 20 R^{-9/4}$
for $R \ge 1$. -/
private lemma integral_arc_inv_bound {R : ℝ} (hR : 1 ≤ R) :
    ∫ t in (0 : ℝ)..(Real.pi / 5), 2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * t) ≤
      20 * R ^ (-(9 / 4 : ℝ)) := by
  have hR_pos : 0 < R := by linarith
  set c : ℝ := R ^ (5 / 4 : ℝ)
  set d : ℝ := R ^ (5 / 2 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hR_pos _
  have hd : 0 < d := Real.rpow_pos_of_pos hR_pos _
  have hpos : ∀ t ∈ uIcc (0 : ℝ) (Real.pi / 5), 0 < c + d * t := fun t ht ↦ by
    rw [uIcc_of_le (by positivity)] at ht; nlinarith [ht.1]
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 / (c + d * t)) (uIcc 0 (Real.pi / 5)) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ (hpos t ht).ne'
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (Real.pi / 5),
      HasDerivAt (fun u : ℝ ↦ (2 / d) * Real.log (c + d * u)) (2 / (c + d * t)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ c + d * u) d t := by
      simpa using ((hasDerivAt_id t).const_mul d).const_add c
    have hlog := (hlin.log (hpos t ht).ne').const_mul (2 / d)
    refine hlog.congr_deriv ?_; field_simp [hd.ne', (hpos t ht).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := volume))]
  rw [mul_zero, add_zero, ← mul_sub, ← Real.log_div (by positivity) hc.ne']
  have harg_le : (c + d * (Real.pi / 5)) / c ≤ 2 * R ^ (5 / 4 : ℝ) := by
    have hdc : d / c = R ^ (5 / 4 : ℝ) := by
      dsimp [c, d]; rw [← Real.rpow_sub hR_pos]; norm_num
    rw [add_div, div_self hc.ne', mul_div_right_comm, hdc]
    have hpi5 : Real.pi / 5 ≤ 1 := by linarith [Real.pi_lt_d2]
    have hR54 : 1 ≤ R ^ (5 / 4 : ℝ) := Real.one_le_rpow hR (by norm_num)
    nlinarith
  have hlog_le : Real.log ((c + d * (Real.pi / 5)) / c) ≤ 10 * R ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_log (by positivity) harg_le
    have h2 : Real.log (2 * R ^ (5 / 4 : ℝ)) =
        5 * Real.log ((2 * R ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ)) := by
      rw [Real.log_rpow (by positivity)]; ring
    have h3 : Real.log ((2 * R ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ)) ≤
        (2 * R ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h4 : (2 * R ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ) ≤ 2 * R ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le]
      norm_num
      have h2le : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hR_pos.le _)
    linarith
  calc (2 / d) * Real.log ((c + d * (Real.pi / 5)) / c)
    _ ≤ (2 / d) * (10 * R ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 20 * (R ^ (1 / 4 : ℝ) / R ^ (5 / 2 : ℝ)) := by dsimp [d]; ring
    _ = 20 * R ^ (-(9 / 4 : ℝ)) := by
        congr 1; rw [← Real.rpow_sub hR_pos]; norm_num

/-- Uniform arc integral estimates for the gauge-transformed Stokes solution
$m(t) = e^{\Phi(\gamma(t))} T(\tilde u_j(\gamma(t)))^{-1} \psi_j(\gamma(t))$ on $[0, \pi/5]$. -/
private lemma stokesSolution_arc_estimates (j : ℤ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x y yp : ℂ) {R : ℝ}
    (hR_rad : stokesRadius x y yp ≤ R - 1) (h16y : 16 * ‖y‖ + 1 ≤ R)
    (hB : (16 * ‖y‖ ^ 2 + ‖6 * y ^ 2 - x‖ + 1) ^ 2 ≤ R)
    (hR14_ge : 80 * Real.exp 1 * (‖yp‖ + ‖6 * y ^ 2 - x‖ + 2) ^ 2 + 1 ≤ R ^ (1 / 4 : ℝ)) :
    let M : ℝ := ‖yp‖ + ‖6 * y ^ 2 - x‖ + 2
    let ζ : ℂ := (R : ℂ) * stokesDir j *
      Complex.exp (((sgn * (Real.pi / 5) : ℝ) : ℂ) * Complex.I)
    let mend : ℂ × ℂ := Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU j y ζ) ζ) •
      laxGaugeTInv (stokesU j y ζ) (stokesSolution j x y yp ζ)
    ∃ S : ℝ, 0 ≤ S ∧
      S ≤ 2 + (2 * Real.exp 1 * M + 20 * Real.exp 1 * M ^ 2 * S) * R ^ (-(1 / 4 : ℝ)) ∧
      ‖mend.1‖ ≤ Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) +
        Real.exp 1 * (R * M * S) *
          (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * (Real.pi / 5))) ∧
      ‖mend.2 - 1‖ ≤ (2 * Real.exp 1 * M + 20 * Real.exp 1 * M ^ 2 * S) * R ^ (-(1 / 4 : ℝ)) +
        8 * M * R ^ (-(1 / 4 : ℝ)) := by
  intro M ζ mend
  have hM_ge2 : 2 ≤ M := by dsimp [M]; linarith [norm_nonneg yp, norm_nonneg (6 * y ^ 2 - x)]
  have h16 : 16 ≤ R := by linarith [stokesRadius_ge_16 x y yp]
  have hR_pos : 0 < R := by linarith
  have hR14_pos : 0 < R ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let γ : ℝ → ℂ := fun t ↦
    (R : ℂ) * stokesDir j * Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I)
  let φ : ℝ → ℂ := fun t ↦ laxPhase y (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)
  let m : ℝ → ℂ × ℂ := fun t ↦
    Complex.exp (φ t) • laxGaugeTInv (stokesU j y (γ t)) (stokesSolution j x y yp (γ t))
  have hslit : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 5),
      (stokesDir j)⁻¹ * (γ t + 2 * y) ∈ Complex.slitPlane := by
    intro t ht; left
    have hre : ((stokesDir j)⁻¹ * (γ t + 2 * y)).re =
        R * Real.cos (sgn * t) + ((stokesDir j)⁻¹ * (2 * y)).re := by
      have h1 : (stokesDir j)⁻¹ * (γ t + 2 * y) =
          (R : ℂ) * Complex.exp (((sgn * t : ℝ) : ℂ) * Complex.I) +
            (stokesDir j)⁻¹ * (2 * y) := by
        dsimp [γ]; rw [mul_add]; congr 1; field_simp [stokesDir_ne_zero j]
      rw [h1, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [hre]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (sgn * t) := by
      have hst : |sgn * t| ≤ Real.pi / 3 := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg ht.1]; linarith [ht.2, Real.pi_pos]
      have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |sgn * t| :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, (hst.trans (by linarith [Real.pi_pos]))⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hst
      rw [Real.cos_abs, Real.cos_pi_div_three] at h1; exact h1
    have h1 := neg_abs_le ((stokesDir j)⁻¹ * (2 * y)).re
    have h2 := Complex.abs_re_le_norm ((stokesDir j)⁻¹ * (2 * y))
    have h3 : ‖(stokesDir j)⁻¹ * (2 * y)‖ = 2 * ‖y‖ := by
      rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul, norm_mul, Complex.norm_ofNat]
    nlinarith
  have hadd_ne : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 5), γ t + 2 * y ≠ 0 := fun t ht h0 ↦
    Complex.slitPlane_ne_zero (hslit t ht) (by simp [h0])
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = R := fun t ↦ by
    dsimp [γ]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      norm_stokesDir, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hm0_bd : ‖(m 0).1‖ ≤ 2 * R ^ (-(5 / 4 : ℝ)) ∧
      ‖(m 0).2 - 1‖ ≤ 8 * M * R ^ (-(1 / 4 : ℝ)) := by
    obtain ⟨K, hK, _, hode, hlim, hbd⟩ := exists_stokesRay_fixedPoint j x y yp hR_rad
    have hmatch := stokesSolution_eq_ray_fixedPoint j x y yp hR_rad K hK hode hlim 1 le_rfl
    have hγ0 : γ 0 = ((R - 1 + 1 : ℝ) : ℂ) * stokesDir j := by
      dsimp [γ]; simp [sub_add_cancel]
    have hm0_eq : m 0 = (((((R - 1 + 1) ^ (5 / 4 : ℝ) : ℝ) : ℂ)⁻¹ *
        (linResolvent K hK rayConstOne (clampNonneg 1)).1),
        (linResolvent K hK rayConstOne (clampNonneg 1)).2) := by
      dsimp [m, φ]
      rw [hγ0, hmatch]
      have h0 : ((R - 1 + 1 : ℝ) : ℂ) * stokesDir j + 2 * y ≠ 0 := by
        rw [← hγ0]; exact hadd_ne 0 ⟨le_rfl, by positivity⟩
      have hu_ne := stokesU_ne_zero j h0
      have hexp : Complex.exp (laxPhase y (6 * y ^ 2 - x)
            (stokesU j y (((R - 1 + 1 : ℝ) : ℂ) * stokesDir j))
            (((R - 1 + 1 : ℝ) : ℂ) * stokesDir j)) *
          Complex.exp (-laxPhase y (6 * y ^ 2 - x)
            (stokesU j y (((R - 1 + 1 : ℝ) : ℂ) * stokesDir j))
            (((R - 1 + 1 : ℝ) : ℂ) * stokesDir j)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hinv := laxGaugeT_inv_left hu_ne
        (((((R - 1 + 1) ^ (5 / 4 : ℝ) : ℝ) : ℂ)⁻¹ *
          (linResolvent K hK rayConstOne (clampNonneg 1)).1),
          (linResolvent K hK rayConstOne (clampNonneg 1)).2)
      have hlin : ∀ (c : ℂ) (v : ℂ × ℂ),
          laxGaugeTInv (stokesU j y (((R - 1 + 1 : ℝ) : ℂ) * stokesDir j)) (c • v) =
            c • laxGaugeTInv (stokesU j y (((R - 1 + 1 : ℝ) : ℂ) * stokesDir j)) v := fun c v ↦ by
        ext <;> simp [laxGaugeTInv_def] <;> ring
      rw [hlin, hinv, smul_smul, hexp, one_smul]
    have h1 := hbd 1 zero_le_one
    rw [sub_add_cancel] at h1
    rw [hm0_eq]
    simpa [sub_add_cancel] using h1
  have hm0_2_le : ‖(m 0).2‖ ≤ 2 := by
    have h1 : 8 * M * R ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hR_pos.le, mul_inv_le_iff₀ hR14_pos]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [sq_nonneg (M - 1)]
    have := norm_sub_norm_le (m 0).2 1
    rw [norm_one] at this; linarith [hm0_bd.2]
  have hγd : ∀ t : ℝ, HasDerivAt γ ((sgn : ℂ) * Complex.I * γ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ ((sgn * u : ℝ) : ℂ) * Complex.I)
        ((sgn : ℂ) * Complex.I) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ ((sgn * u : ℝ) : ℂ)) (sgn : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul sgn).ofReal_comp
      simpa using hlin.mul_const Complex.I
    have h2 := (h1.cexp).const_mul ((R : ℂ) * stokesDir j)
    refine h2.congr_deriv ?_; dsimp [γ]; ring
  have hode_arc : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 5),
      HasDerivAt (fun τ ↦ (m τ).1)
        ((sgn : ℂ) * Complex.I * γ t *
          (2 * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t) * (m t).1 +
            laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t) * (m t).2)) t ∧
      HasDerivAt (fun τ ↦ (m τ).2)
        ((sgn : ℂ) * Complex.I * γ t *
          (laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t) * (m t).1)) t ∧
      HasDerivAt φ
        ((sgn : ℂ) * Complex.I * γ t *
          laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)) t := by
    intro t ht
    have hu_d := hasDerivAt_stokesU_comp j y (hγd t) (hslit t ht)
    have hφ_d := hasDerivAt_laxPhase_lambda (ypp := 6 * y ^ 2 - x) (γ := γ)
      (u := fun u ↦ stokesU j y (γ u))
      (stokesU_ne_zero j (hadd_ne t ht)) (stokesU_pow_four j (hadd_ne t ht)) (hγd t) hu_d
    have hψ_d : HasDerivAt (fun τ ↦ stokesSolution j x y yp (γ τ))
        (((sgn : ℂ) * Complex.I * γ t) •
          laxA x y yp (γ t) (stokesSolution j x y yp (γ t))) t := by
      have h := ((hasDerivAt_stokesSolution j x y yp (γ t)).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt t (hγd t)
      simpa [Function.comp_def, smul_eq_mul] using h
    have hinv := hasDerivAt_lax_gauge_ode_inv (γ := γ) (u := fun τ ↦ stokesU j y (γ τ)) (φ := φ)
      rfl (stokesU_ne_zero j (hadd_ne t ht)) (stokesU_pow_four j (hadd_ne t ht)) hu_d hφ_d hψ_d
    exact ⟨hinv.1, hinv.2, hφ_d⟩
  have hm1_cont : ContinuousOn (fun t ↦ (m t).1) (Icc (0 : ℝ) (Real.pi / 5)) :=
    fun t ht ↦ (hode_arc t ht).1.continuousAt.continuousWithinAt
  have hm2_cont : ContinuousOn (fun t ↦ (m t).2) (Icc (0 : ℝ) (Real.pi / 5)) :=
    fun t ht ↦ (hode_arc t ht).2.1.continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) (Real.pi / 5)) :=
    fun t ht ↦ (hode_arc t ht).2.2.continuousAt.continuousWithinAt
  have hγ_cont : Continuous γ :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  have hu_cont : ContinuousOn (fun t ↦ stokesU j y (γ t)) (Icc (0 : ℝ) (Real.pi / 5)) :=
    fun t ht ↦ (hasDerivAt_stokesU_comp j y (hγd t) (hslit t ht)).continuousAt.continuousWithinAt
  have hq_bd : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 5),
      ‖(sgn : ℂ) * Complex.I * γ t *
        laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)‖ ≤ R * M ∧
      ‖(sgn : ℂ) * Complex.I * γ t *
        laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)‖ ≤ R * M := by
    intro t ht
    have hγ'_norm : ‖(sgn : ℂ) * Complex.I * γ t‖ = R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, Complex.norm_I,
        mul_one, one_mul, hγ_norm]
    have hadd_ge : (1 : ℝ) ≤ ‖γ t + 2 * y‖ := by
      have h1 := norm_sub_norm_le (γ t) (-(2 * y))
      rw [sub_neg_eq_add, hγ_norm, norm_neg, norm_mul, Complex.norm_ofNat] at h1; linarith
    have hu2_ge : (1 : ℝ) ≤ ‖(stokesU j y (γ t)) ^ 2‖ := by
      rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      exact Real.one_le_rpow hadd_ge (by norm_num)
    have hq2 : ‖(6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2)‖ ≤ ‖6 * y ^ 2 - x‖ := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      exact div_le_self (norm_nonneg _) (by linarith)
    have hq3 : ‖(1 : ℂ) / (4 * (γ t + 2 * y))‖ ≤ 2 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
      exact (div_le_one (by linarith)).mpr (by linarith) |>.trans (by norm_num)
    constructor
    · rw [norm_mul, hγ'_norm, laxQPlus_def]
      refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
      calc ‖yp - (6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2) - 1 / (4 * (γ t + 2 * y))‖
        _ ≤ ‖yp - (6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2)‖ +
            ‖(1 : ℂ) / (4 * (γ t + 2 * y))‖ := norm_sub_le _ _
        _ ≤ ‖yp‖ + ‖(6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2)‖ +
            ‖(1 : ℂ) / (4 * (γ t + 2 * y))‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ M := by dsimp [M]; linarith
    · rw [norm_mul, hγ'_norm, laxQMinus_def]
      refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
      calc ‖yp + (6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2) - 1 / (4 * (γ t + 2 * y))‖
        _ ≤ ‖yp + (6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2)‖ +
            ‖(1 : ℂ) / (4 * (γ t + 2 * y))‖ := norm_sub_le _ _
        _ ≤ ‖yp‖ + ‖(6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2)‖ +
            ‖(1 : ℂ) / (4 * (γ t + 2 * y))‖ := by gcongr; exact norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
  have hq1_cont : ContinuousOn (fun t ↦
      laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)) (Icc (0 : ℝ) (Real.pi / 5)) := by
    have heq : (fun t ↦ laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)) =
        fun t ↦ yp - (6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2) -
          1 / (4 * (γ t + 2 * y)) := by funext t; exact laxQPlus_def _ _ _ _ _
    rw [heq]
    exact (continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul (hu_cont.pow 2)) fun t ht ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (stokesU_ne_zero j (hadd_ne t ht))))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.continuousOn.add continuousOn_const))
        fun t ht ↦ mul_ne_zero (by norm_num) (hadd_ne t ht))
  have hq2_cont : ContinuousOn (fun t ↦
      laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)) (Icc (0 : ℝ) (Real.pi / 5)) := by
    have heq : (fun t ↦ laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ t)) (γ t)) =
        fun t ↦ yp + (6 * y ^ 2 - x) / (2 * (stokesU j y (γ t)) ^ 2) -
          1 / (4 * (γ t + 2 * y)) := by funext t; exact laxQMinus_def _ _ _ _ _
    rw [heq]
    exact (continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul (hu_cont.pow 2)) fun t ht ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (stokesU_ne_zero j (hadd_ne t ht))))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.continuousOn.add continuousOn_const))
        fun t ht ↦ mul_ne_zero (by norm_num) (hadd_ne t ht))
  obtain ⟨t_max, ht_max, hS_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr (by positivity : (0 : ℝ) ≤ Real.pi / 5)⟩ hm2_cont.norm
  set S : ℝ := ‖(m t_max).2‖
  have hS_ge : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 5), ‖(m t).2‖ ≤ S := fun t ht ↦ hS_max ht
  have hS_nn : 0 ≤ S := norm_nonneg _
  have hm1_bd : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 5),
      ‖(m t).1‖ ≤ Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) +
        Real.exp 1 * (R * M * S) * (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * t)) := by
    intro t ht
    have hftc1 : Complex.exp (-2 * φ t) * (m t).1 - Complex.exp (-2 * φ 0) * (m 0).1 =
        ∫ s in (0 : ℝ)..t, Complex.exp (-2 * φ s) *
          ((sgn : ℂ) * Complex.I * γ s *
            laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).2) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun τ ↦ Complex.exp (-2 * φ τ) * (m τ).1)
            (Complex.exp (-2 * φ s) * ((sgn : ℂ) * Complex.I * γ s *
              laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).2)) s := by
        intro s hs; rw [uIcc_of_le ht.1] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) (Real.pi / 5) := ⟨hs.1, hs.2.trans ht.2⟩
        have h1 := (((hode_arc s hs_mem).2.2.const_mul (-2 : ℂ)).cexp).mul (hode_arc s hs_mem).1
        refine h1.congr_deriv ?_; ring
      have hc : ContinuousOn (fun s ↦ Complex.exp (-2 * φ s) * ((sgn : ℂ) * Complex.I * γ s *
            laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).2)) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        have hsub : Icc 0 t ⊆ Icc 0 (Real.pi / 5) := Icc_subset_Icc le_rfl ht.2
        exact ((Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (hφ_cont.mono hsub))).mul
          ((((continuousOn_const.mul hγ_cont.continuousOn).mul (hq1_cont.mono hsub)).mul
            (hm2_cont.mono hsub))))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable (μ := volume))).symm
    have hm1_eq : (m t).1 = Complex.exp (2 * (φ t - φ 0)) * (m 0).1 +
        Complex.exp (2 * φ t) * ∫ s in (0 : ℝ)..t, Complex.exp (-2 * φ s) *
          ((sgn : ℂ) * Complex.I * γ s *
            laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).2) := by
      have hmul := congrArg (fun z : ℂ ↦ Complex.exp (2 * φ t) * z) hftc1
      have h1 : Complex.exp (2 * φ t) * (Complex.exp (-2 * φ t) * (m t).1) = (m t).1 := by
        rw [← mul_assoc, ← Complex.exp_add, show 2 * φ t + -2 * φ t = 0 by ring,
          Complex.exp_zero, one_mul]
      have h2 : Complex.exp (2 * φ t) * (Complex.exp (-2 * φ 0) * (m 0).1) =
          Complex.exp (2 * (φ t - φ 0)) * (m 0).1 := by
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
      rw [mul_sub, h1, h2] at hmul
      linear_combination hmul
    rw [hm1_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_exp, show (2 * (φ t - φ 0)).re = 2 * ((φ t).re - (φ 0).re) by
        simp]
      have hph0 := stokes_arc_phase_re_sub_le j hsgn h16 h16y hB le_rfl ht.1 ht.2
      have hexp_le : Real.exp (2 * ((φ t).re - (φ 0).re)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by nlinarith [Real.rpow_pos_of_pos hR_pos (5 / 2 : ℝ), sq_nonneg t])
      exact mul_le_mul hexp_le hm0_bd.1 (norm_nonneg _) (Real.exp_pos 1).le
    · rw [← intervalIntegral.integral_const_mul]
      have hcont_rhs : Continuous (fun s : ℝ ↦
          Real.exp 1 * (R * M * S) * Real.exp (-R ^ (5 / 2 : ℝ) * (t ^ 2 - s ^ 2))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub (continuous_pow 2))))
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s ↦ Complex.exp (2 * φ t) *
          (Complex.exp (-2 * φ s) * ((sgn : ℂ) * Complex.I * γ s *
            laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).2)))
        (g := fun s ↦ Real.exp 1 * (R * M * S) * Real.exp (-R ^ (5 / 2 : ℝ) * (t ^ 2 - s ^ 2)))
        ht.1 (Eventually.of_forall fun s hs ↦ ?_) (hcont_rhs.intervalIntegrable (μ := volume) 0 t)
      · rw [intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnorm_int
        have hsqrt : Real.sqrt (R ^ (5 / 2 : ℝ)) = R ^ (5 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR_pos.le]; norm_num
        have hbd_e := integral_arc_exp_bound (Real.rpow_pos_of_pos hR_pos (5 / 2 : ℝ)) ht.1
        rw [hsqrt] at hbd_e
        have hM_nn : 0 ≤ M := by linarith [hM_ge2]
        have hconst_nn : 0 ≤ Real.exp 1 * (R * M * S) := by positivity
        exact hnorm_int.trans (mul_le_mul_of_nonneg_left hbd_e hconst_nn)
      · have hs_mem : s ∈ Icc 0 (Real.pi / 5) := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hcomb : Complex.exp (2 * φ t) * (Complex.exp (-2 * φ s) *
              ((sgn : ℂ) * Complex.I * γ s *
                laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).2)) =
            Complex.exp (2 * (φ t - φ s)) *
              (((sgn : ℂ) * Complex.I * γ s *
                laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s)) * (m s).2) := by
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
        rw [hcomb, norm_mul, norm_mul, Complex.norm_exp,
          show (2 * (φ t - φ s)).re = 2 * ((φ t).re - (φ s).re) by simp]
        have hph := stokes_arc_phase_re_sub_le j hsgn h16 h16y hB hs.1.le hs.2 ht.2
        have hexp : Real.exp (2 * ((φ t).re - (φ s).re)) ≤
            Real.exp 1 * Real.exp (-R ^ (5 / 2 : ℝ) * (t ^ 2 - s ^ 2)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hq := (hq_bd s hs_mem).1
        have hm2s := hS_ge s hs_mem
        calc Real.exp (2 * ((φ t).re - (φ s).re)) *
              (‖(sgn : ℂ) * Complex.I * γ s *
                laxQPlus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s)‖ * ‖(m s).2‖)
          _ ≤ (Real.exp 1 * Real.exp (-R ^ (5 / 2 : ℝ) * (t ^ 2 - s ^ 2))) * ((R * M) * S) := by
              exact mul_le_mul hexp (mul_le_mul hq hm2s (norm_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = Real.exp 1 * (R * M * S) * Real.exp (-R ^ (5 / 2 : ℝ) * (t ^ 2 - s ^ 2)) := by ring
  have hm2_diff : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 5),
      ‖(m t).2 - (m 0).2‖ ≤
        (2 * Real.exp 1 * M + 20 * Real.exp 1 * M ^ 2 * S) * R ^ (-(1 / 4 : ℝ)) := by
    intro t ht
    have hftc2 : (m t).2 - (m 0).2 =
        ∫ s in (0 : ℝ)..t, (sgn : ℂ) * Complex.I * γ s *
          (laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).1) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun τ ↦ (m τ).2)
            ((sgn : ℂ) * Complex.I * γ s *
              (laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).1)) s := by
        intro s hs; rw [uIcc_of_le ht.1] at hs
        exact (hode_arc s ⟨hs.1, hs.2.trans ht.2⟩).2.1
      have hc : ContinuousOn (fun s ↦ (sgn : ℂ) * Complex.I * γ s *
            (laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).1)) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        have hsub : Icc 0 t ⊆ Icc 0 (Real.pi / 5) := Icc_subset_Icc le_rfl ht.2
        exact (continuousOn_const.mul hγ_cont.continuousOn).mul
          ((hq2_cont.mono hsub).mul (hm1_cont.mono hsub))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable (μ := volume))).symm
    rw [hftc2]
    let G : ℝ → ℝ := fun s ↦ R * M * (Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) +
        Real.exp 1 * (R * M * S) * (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s)))
    have hG_cont : ContinuousOn G (Icc 0 (Real.pi / 5)) := by
      refine continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.div
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun s hs ↦ ?_)))
      have : 0 < R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s := by
        have h1 : 0 < R ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
        have h2 : 0 ≤ R ^ (5 / 2 : ℝ) * s := mul_nonneg (Real.rpow_pos_of_pos hR_pos _).le hs.1
        linarith
      exact this.ne'
    have hG_int_t : IntervalIntegrable G volume 0 t :=
      (hG_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
        (μ := volume)
    have hnorm2 : ‖∫ s in (0 : ℝ)..t, (sgn : ℂ) * Complex.I * γ s *
          (laxQMinus y yp (6 * y ^ 2 - x) (stokesU j y (γ s)) (γ s) * (m s).1)‖ ≤
        ∫ s in (0 : ℝ)..t, G s := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs ↦ ?_) hG_int_t
      have hs_mem : s ∈ Icc 0 (Real.pi / 5) := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [← mul_assoc, norm_mul]
      exact mul_le_mul (hq_bd s hs_mem).2 (hm1_bd s hs_mem) (norm_nonneg _) (by positivity)
    have hmono_t : ∫ s in (0 : ℝ)..t, G s ≤ ∫ s in (0 : ℝ)..(Real.pi / 5), G s := by
      have hG_int_rem : IntervalIntegrable G volume t (Real.pi / 5) := by
        have hsub : uIcc t (Real.pi / 5) ⊆ Icc 0 (Real.pi / 5) := by
          rw [uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl
        exact (hG_cont.mono hsub).intervalIntegrable (μ := volume)
      rw [← intervalIntegral.integral_add_adjacent_intervals hG_int_t hG_int_rem]
      have hrem_nn : 0 ≤ ∫ s in t..(Real.pi / 5), G s :=
        intervalIntegral.integral_nonneg ht.2 fun s hs ↦ by
          dsimp [G]
          have h1 : 0 ≤ R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s := by
            have := Real.rpow_pos_of_pos hR_pos (5 / 4 : ℝ)
            have := Real.rpow_pos_of_pos hR_pos (5 / 2 : ℝ)
            nlinarith [ht.1, hs.1]
          positivity
      linarith
    have hG_eval : ∫ s in (0 : ℝ)..(Real.pi / 5), G s ≤
        (2 * Real.exp 1 * M + 20 * Real.exp 1 * M ^ 2 * S) * R ^ (-(1 / 4 : ℝ)) := by
      have hinv_cont : ContinuousOn (fun s : ℝ ↦ 2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s))
          (Icc 0 (Real.pi / 5)) :=
        continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun s hs ↦ (by
            have := Real.rpow_pos_of_pos hR_pos (5 / 4 : ℝ)
            have := Real.rpow_pos_of_pos hR_pos (5 / 2 : ℝ)
            nlinarith [hs.1] : 0 < R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s).ne'
      have hinv_int : IntervalIntegrable (fun s : ℝ ↦ 2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s))
          volume 0 (Real.pi / 5) :=
        (hinv_cont.mono (by rw [uIcc_of_le (by positivity)])).intervalIntegrable (μ := volume)
      have hsplit : ∫ s in (0 : ℝ)..(Real.pi / 5), G s =
          R * M * (Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) * (Real.pi / 5) +
            Real.exp 1 * (R * M * S) *
              ∫ s in (0 : ℝ)..(Real.pi / 5), 2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s)) := by
        dsimp [G]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
            (hinv_int.const_mul _),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul]
        ring
      rw [hsplit]
      have hinv_bd := integral_arc_inv_bound (by linarith : 1 ≤ R)
      have hpi5 : Real.pi / 5 ≤ 1 := by linarith [Real.pi_lt_d2]
      have hpow1 : R * R ^ (-(5 / 4 : ℝ)) = R ^ (-(1 / 4 : ℝ)) := by
        calc R * R ^ (-(5 / 4 : ℝ)) = R ^ (1 : ℝ) * R ^ (-(5 / 4 : ℝ)) := by rw [Real.rpow_one]
          _ = R ^ (1 + -(5 / 4) : ℝ) := (Real.rpow_add hR_pos _ _).symm
          _ = R ^ (-(1 / 4 : ℝ)) := by norm_num
      have hpow2 : R * R * R ^ (-(9 / 4 : ℝ)) = R ^ (-(1 / 4 : ℝ)) := by
        calc R * R * R ^ (-(9 / 4 : ℝ)) = R ^ (1 : ℝ) * R ^ (1 : ℝ) * R ^ (-(9 / 4 : ℝ)) := by
              simp [Real.rpow_one]
          _ = R ^ (1 + 1 + -(9 / 4) : ℝ) := by
              rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
          _ = R ^ (-(1 / 4 : ℝ)) := by norm_num
      have hstep : R * M * (Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) * (Real.pi / 5) +
            Real.exp 1 * (R * M * S) *
              ∫ s in (0 : ℝ)..(Real.pi / 5), 2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s)) ≤
          R * M * (Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) * 1 +
            Real.exp 1 * (R * M * S) * (20 * R ^ (-(9 / 4 : ℝ)))) := by
        gcongr
      calc R * M * (Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) * (Real.pi / 5) +
              Real.exp 1 * (R * M * S) *
                ∫ s in (0 : ℝ)..(Real.pi / 5), 2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * s))
        _ ≤ R * M * (Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) * 1 +
              Real.exp 1 * (R * M * S) * (20 * R ^ (-(9 / 4 : ℝ)))) := hstep
        _ = 2 * Real.exp 1 * M * (R * R ^ (-(5 / 4 : ℝ))) +
              20 * Real.exp 1 * M ^ 2 * S * (R * R * R ^ (-(9 / 4 : ℝ))) := by ring
        _ = (2 * Real.exp 1 * M + 20 * Real.exp 1 * M ^ 2 * S) * R ^ (-(1 / 4 : ℝ)) := by
            rw [hpow1, hpow2]; ring
    exact (hnorm2.trans hmono_t).trans hG_eval
  have hpi5_mem : Real.pi / 5 ∈ Icc (0 : ℝ) (Real.pi / 5) := ⟨by positivity, le_rfl⟩
  refine ⟨S, hS_nn, ?_, hm1_bd (Real.pi / 5) hpi5_mem, ?_⟩
  · have htri : S ≤ ‖(m 0).2‖ + ‖(m t_max).2 - (m 0).2‖ := by
      have h := norm_sub_norm_le (m t_max).2 (m 0).2; linarith
    linarith [htri, hm0_2_le, hm2_diff t_max ht_max]
  · have htri : ‖(m (Real.pi / 5)).2 - 1‖ ≤
        ‖(m (Real.pi / 5)).2 - (m 0).2‖ + ‖(m 0).2 - 1‖ :=
      norm_sub_le_norm_sub_add_norm_sub (m (Real.pi / 5)).2 (m 0).2 1
    linarith [htri, hm2_diff (Real.pi / 5) hpi5_mem, hm0_bd.2]

/-- Arc transport to the midline ray $\arg \lambda = \theta_j + \sigma \pi / 5$:
for any $j \in \mathbb{Z}$, $\sigma \in \{1, -1\}$, and $(x, y, y') \in \mathbb{C}^3$,
$$e^{\Phi(\tilde u_j(\zeta_R), \zeta_R)} T(\tilde u_j(\zeta_R))^{-1} \psi_j(\zeta_R) \to (0, 1)$$
as $R \to \infty$, where $\zeta_R = R e^{i(\theta_j + \sigma \pi / 5)}$. -/
private lemma stokesSolution_arc_midline_tendsto (j : ℤ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x y yp : ℂ) :
    Tendsto (fun R : ℝ ↦
      let ζ : ℂ := (R : ℂ) * stokesDir j *
        Complex.exp (((sgn * (Real.pi / 5) : ℝ) : ℂ) * Complex.I)
      Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU j y ζ) ζ) •
        laxGaugeTInv (stokesU j y ζ) (stokesSolution j x y yp ζ)) atTop (𝓝 (0, 1)) := by
  set M : ℝ := ‖yp‖ + ‖6 * y ^ 2 - x‖ + 2
  have hM_ge2 : 2 ≤ M := by dsimp [M]; linarith [norm_nonneg yp, norm_nonneg (6 * y ^ 2 - x)]
  have hM_pos : 0 < M := by linarith
  set B : ℝ := 16 * ‖y‖ ^ 2 + ‖6 * y ^ 2 - x‖ + 1
  set C₀ : ℝ := max (stokesRadius x y yp + 1) (max (16 * ‖y‖ + 1)
    (max (B ^ 2) ((80 * Real.exp 1 * M ^ 2 + 1) ^ (4 : ℕ))))
  set K_bd : ℝ := 2 * Real.exp 1 + 10 * Real.exp 1 * M * (5 / Real.pi) +
      8 * M + 2 * Real.exp 1 * M + 100 * Real.exp 1 * M ^ 2 + 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max C₀ ((K_bd / ε + 1) ^ (4 : ℕ)), fun R hR ↦ ?_⟩
  have hRC₀ : C₀ ≤ R := le_trans (le_max_left _ _) hR
  have hR_rad : stokesRadius x y yp ≤ R - 1 := by
    have : stokesRadius x y yp + 1 ≤ R := le_trans (le_max_left _ _) hRC₀; linarith
  have h16 : 16 ≤ R := by linarith [stokesRadius_ge_16 x y yp]
  have hR_pos : 0 < R := by linarith
  have h16y : 16 * ‖y‖ + 1 ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRC₀
  have hB : B ^ 2 ≤ R :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hRC₀
  have hR14_ge : 80 * Real.exp 1 * M ^ 2 + 1 ≤ R ^ (1 / 4 : ℝ) := by
    have h4 : (80 * Real.exp 1 * M ^ 2 + 1) ^ (4 : ℕ) ≤ R :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hRC₀
    have hnn : 0 ≤ 80 * Real.exp 1 * M ^ 2 + 1 := by positivity
    calc 80 * Real.exp 1 * M ^ 2 + 1
      _ = ((80 * Real.exp 1 * M ^ 2 + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]; norm_num
      _ ≤ R ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have hR14_eps : K_bd / ε + 1 ≤ R ^ (1 / 4 : ℝ) := by
    have h4 : (K_bd / ε + 1) ^ (4 : ℕ) ≤ R := le_trans (le_max_right _ _) hR
    have hnn : 0 ≤ K_bd / ε + 1 := by positivity
    calc K_bd / ε + 1
      _ = ((K_bd / ε + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]; norm_num
      _ ≤ R ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have hR14_pos : 0 < R ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  obtain ⟨S, hS_nn, hS_boot, hm1_pi5, hm2_pi5⟩ :=
    stokesSolution_arc_estimates j hsgn x y yp hR_rad h16y hB hR14_ge
  have hS_le5 : S ≤ 5 := by
    have h20 : 20 * Real.exp 1 * M ^ 2 * R ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hR_pos.le, mul_inv_le_iff₀ hR14_pos]
      have h1 : 40 * Real.exp 1 * M ^ 2 ≤ 80 * Real.exp 1 * M ^ 2 + 1 := by
        have := mul_nonneg (Real.exp_pos 1).le (sq_nonneg M); linarith
      linarith [h1, hR14_ge]
    have h2 : 2 * Real.exp 1 * M * R ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      have hM_le : M ≤ M ^ 2 := by
        have : 0 ≤ M * (M - 1) := mul_nonneg hM_pos.le (by linarith [hM_ge2]); linarith
      have h1 : 2 * Real.exp 1 * M ≤ 20 * Real.exp 1 * M ^ 2 := by
        have := mul_le_mul_of_nonneg_left hM_le (Real.exp_pos 1).le
        have := mul_nonneg (Real.exp_pos 1).le (sq_nonneg M); linarith
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hR_pos.le _)).trans h20
    have hS_prod : 20 * Real.exp 1 * M ^ 2 * S * R ^ (-(1 / 4 : ℝ)) ≤ S / 2 := by
      have h1 := mul_le_mul_of_nonneg_right h20 hS_nn
      calc 20 * Real.exp 1 * M ^ 2 * S * R ^ (-(1 / 4 : ℝ))
        _ = 20 * Real.exp 1 * M ^ 2 * R ^ (-(1 / 4 : ℝ)) * S := by ring
        _ ≤ 1 / 2 * S := h1
        _ = S / 2 := by ring
    have hexp_eq : (2 * Real.exp 1 * M + 20 * Real.exp 1 * M ^ 2 * S) * R ^ (-(1 / 4 : ℝ)) =
        2 * Real.exp 1 * M * R ^ (-(1 / 4 : ℝ)) +
          20 * Real.exp 1 * M ^ 2 * S * R ^ (-(1 / 4 : ℝ)) := by ring
    linarith [hS_boot, hexp_eq, h2, hS_prod]
  let ζ : ℂ := (R : ℂ) * stokesDir j *
    Complex.exp (((sgn * (Real.pi / 5) : ℝ) : ℂ) * Complex.I)
  let mend : ℂ × ℂ := Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU j y ζ) ζ) •
    laxGaugeTInv (stokesU j y ζ) (stokesSolution j x y yp ζ)
  have hm1_end : ‖mend.1‖ ≤ K_bd * R ^ (-(1 / 4 : ℝ)) := by
    have hpow_le : R ^ (-(5 / 4 : ℝ)) ≤ R ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hfrac_le : R * (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * (Real.pi / 5))) ≤
        2 * (5 / Real.pi) * R ^ (-(1 / 4 : ℝ)) := by
      have hden1 : 0 < R ^ (5 / 2 : ℝ) * (Real.pi / 5) := by
        have := Real.rpow_pos_of_pos hR_pos (5 / 2 : ℝ); positivity
      have hden2 : R ^ (5 / 2 : ℝ) * (Real.pi / 5) ≤
          R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * (Real.pi / 5) := by
        linarith [Real.rpow_pos_of_pos hR_pos (5 / 4 : ℝ)]
      calc R * (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * (Real.pi / 5)))
        _ ≤ R * (2 / (R ^ (5 / 2 : ℝ) * (Real.pi / 5))) := by gcongr
        _ = 2 * (5 / Real.pi) * (R / R ^ (5 / 2 : ℝ)) := by field_simp [Real.pi_pos.ne']
        _ = 2 * (5 / Real.pi) * R ^ (-(3 / 2 : ℝ)) := by
            congr 1; conv_lhs => lhs; rw [← Real.rpow_one R]
            rw [← Real.rpow_sub hR_pos]; norm_num
        _ ≤ 2 * (5 / Real.pi) * R ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
    have hterm2 : Real.exp 1 * (R * M * S) *
          (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * (Real.pi / 5))) ≤
        10 * Real.exp 1 * M * (5 / Real.pi) * R ^ (-(1 / 4 : ℝ)) := by
      calc Real.exp 1 * (R * M * S) *
            (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * (Real.pi / 5)))
        _ = Real.exp 1 * M * S *
              (R * (2 / (R ^ (5 / 4 : ℝ) + R ^ (5 / 2 : ℝ) * (Real.pi / 5)))) := by ring
        _ ≤ Real.exp 1 * M * 5 * (2 * (5 / Real.pi) * R ^ (-(1 / 4 : ℝ))) := by gcongr
        _ = 10 * Real.exp 1 * M * (5 / Real.pi) * R ^ (-(1 / 4 : ℝ)) := by ring
    have hterm1 : Real.exp 1 * (2 * R ^ (-(5 / 4 : ℝ))) ≤
        2 * Real.exp 1 * R ^ (-(1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
      linarith
    have hrest : 0 ≤ (8 * M + 2 * Real.exp 1 * M + 100 * Real.exp 1 * M ^ 2 + 1) *
        R ^ (-(1 / 4 : ℝ)) := by positivity
    have hK_eq : K_bd * R ^ (-(1 / 4 : ℝ)) =
        2 * Real.exp 1 * R ^ (-(1 / 4 : ℝ)) +
          10 * Real.exp 1 * M * (5 / Real.pi) * R ^ (-(1 / 4 : ℝ)) +
          (8 * M + 2 * Real.exp 1 * M + 100 * Real.exp 1 * M ^ 2 + 1) * R ^ (-(1 / 4 : ℝ)) := by
      dsimp [K_bd]; ring
    linarith [hm1_pi5, hterm1, hterm2, hrest, hK_eq]
  have hm2_end : ‖mend.2 - 1‖ ≤ K_bd * R ^ (-(1 / 4 : ℝ)) := by
    have h2 : (2 * Real.exp 1 * M + 20 * Real.exp 1 * M ^ 2 * S) * R ^ (-(1 / 4 : ℝ)) ≤
        (2 * Real.exp 1 * M + 100 * Real.exp 1 * M ^ 2) * R ^ (-(1 / 4 : ℝ)) := by
      have hS5 : 20 * Real.exp 1 * M ^ 2 * S ≤ 100 * Real.exp 1 * M ^ 2 := by
        have := mul_le_mul_of_nonneg_left hS_le5 (by positivity : 0 ≤ 20 * Real.exp 1 * M ^ 2)
        linarith
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR_pos.le _)
    have hrest : 0 ≤ (2 * Real.exp 1 + 10 * Real.exp 1 * M * (5 / Real.pi) + 1) *
        R ^ (-(1 / 4 : ℝ)) := by positivity
    have hK_eq : K_bd * R ^ (-(1 / 4 : ℝ)) =
        (2 * Real.exp 1 * M + 100 * Real.exp 1 * M ^ 2) * R ^ (-(1 / 4 : ℝ)) +
          8 * M * R ^ (-(1 / 4 : ℝ)) +
          (2 * Real.exp 1 + 10 * Real.exp 1 * M * (5 / Real.pi) + 1) * R ^ (-(1 / 4 : ℝ)) := by
      dsimp [K_bd]; ring
    linarith [hm2_pi5, h2, hrest, hK_eq]
  have hK_lt : K_bd * R ^ (-(1 / 4 : ℝ)) < ε := by
    rw [Real.rpow_neg hR_pos.le, mul_inv_lt_iff₀ hR14_pos]
    have := mul_lt_mul_of_pos_left (show K_bd / ε < R ^ (1 / 4 : ℝ) by linarith) hε
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  change dist mend (0, 1) < ε
  rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
  exact max_lt (lt_of_le_of_lt hm1_end hK_lt) (lt_of_le_of_lt hm2_end hK_lt)

/-- Exact adjacent Wronskian identity:
$W(\psi_k(\cdot; x, y, y'), \psi_{k+1}(\cdot; x, y, y')) = i$ for all $k \in \mathbb{Z}$
and all $(x, y, y') \in \mathbb{C}^3$. -/
theorem laxDet_stokesSolution_succ (k : ℤ) (x y yp : ℂ) :
    laxDet (stokesSolution k x y yp 0) (stokesSolution (k + 1) x y yp 0) = Complex.I := by
  let ζ : ℝ → ℂ := fun R ↦
    (R : ℂ) * Complex.exp (((stokesAngle k + Real.pi / 5 : ℝ) : ℂ) * Complex.I)
  have hζ_k : ∀ R : ℝ, ζ R = (R : ℂ) * stokesDir k *
      Complex.exp (((1 * (Real.pi / 5) : ℝ) : ℂ) * Complex.I) := fun R ↦ by
    dsimp [ζ]; rw [stokesDir_def, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hζ_k1 : ∀ R : ℝ, ζ R = (R : ℂ) * stokesDir (k + 1) *
      Complex.exp (((-1 * (Real.pi / 5) : ℝ) : ℂ) * Complex.I) := fun R ↦ by
    dsimp [ζ]; simp only [stokesDir_def, stokesAngle_def]
    rw [mul_assoc (R : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
  have hlim_k : Tendsto (fun R : ℝ ↦
      Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU k y (ζ R)) (ζ R)) •
        laxGaugeTInv (stokesU k y (ζ R)) (stokesSolution k x y yp (ζ R))) atTop (𝓝 (0, 1)) := by
    simpa only [hζ_k] using stokesSolution_arc_midline_tendsto k (Or.inl rfl) x y yp
  have hlim_k1 : Tendsto (fun R : ℝ ↦
      Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU (k + 1) y (ζ R)) (ζ R)) •
        laxGaugeTInv (stokesU (k + 1) y (ζ R)) (stokesSolution (k + 1) x y yp (ζ R)))
      atTop (𝓝 (0, 1)) := by
    simpa only [hζ_k1] using stokesSolution_arc_midline_tendsto (k + 1) (Or.inr rfl) x y yp
  have hlim_swap : Tendsto (fun R : ℝ ↦
      let n := Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU (k + 1) y (ζ R)) (ζ R)) •
        laxGaugeTInv (stokesU (k + 1) y (ζ R)) (stokesSolution (k + 1) x y yp (ζ R))
      (n.2, n.1)) atTop (𝓝 (1, 0)) :=
    (continuous_snd.prodMk continuous_fst).continuousAt.tendsto.comp hlim_k1
  have hlim_det : Tendsto (fun R : ℝ ↦
      -Complex.I * laxDet
        (Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU k y (ζ R)) (ζ R)) •
          laxGaugeTInv (stokesU k y (ζ R)) (stokesSolution k x y yp (ζ R)))
        (let n := Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU (k + 1) y (ζ R)) (ζ R)) •
          laxGaugeTInv (stokesU (k + 1) y (ζ R)) (stokesSolution (k + 1) x y yp (ζ R))
         (n.2, n.1))) atTop (𝓝 Complex.I) := by
    have h1 := ((continuous_fst.tendsto (0, 1)).comp hlim_k).mul
      ((continuous_snd.tendsto (1, 0)).comp hlim_swap)
    have h2 := ((continuous_snd.tendsto (0, 1)).comp hlim_k).mul
      ((continuous_fst.tendsto (1, 0)).comp hlim_swap)
    have h3 := (h1.sub h2).const_mul (-Complex.I)
    have hval : -Complex.I * ((0 : ℂ) * 0 - 1 * 1) = Complex.I := by ring
    rw [hval] at h3
    exact h3.congr fun R ↦ by simp only [Function.comp_def, laxDet_def]
  have hconst_lim : Tendsto (fun R : ℝ ↦
      laxDet (stokesSolution k x y yp (ζ R)) (stokesSolution (k + 1) x y yp (ζ R)))
      atTop (𝓝 (laxDet (stokesSolution k x y yp 0) (stokesSolution (k + 1) x y yp 0))) := by
    have hconst : ∀ R : ℝ,
        laxDet (stokesSolution k x y yp (ζ R)) (stokesSolution (k + 1) x y yp (ζ R)) =
        laxDet (stokesSolution k x y yp 0) (stokesSolution (k + 1) x y yp 0) :=
      fun R ↦ laxDet_const_of_lax_ode (hasDerivAt_stokesSolution k x y yp)
        (hasDerivAt_stokesSolution (k + 1) x y yp) (ζ R) 0
    simp [hconst]
  have hev : (fun R : ℝ ↦
        laxDet (stokesSolution k x y yp (ζ R)) (stokesSolution (k + 1) x y yp (ζ R))) =ᶠ[atTop]
      fun R : ℝ ↦
        -Complex.I * laxDet
          (Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU k y (ζ R)) (ζ R)) •
            laxGaugeTInv (stokesU k y (ζ R)) (stokesSolution k x y yp (ζ R)))
          (let n := Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU (k + 1) y (ζ R)) (ζ R)) •
            laxGaugeTInv (stokesU (k + 1) y (ζ R)) (stokesSolution (k + 1) x y yp (ζ R))
           (n.2, n.1)) := by
    filter_upwards [eventually_ge_atTop (max 16 (16 * ‖y‖ + 1))] with R hR
    have h16 : 16 ≤ R := le_trans (le_max_left _ _) hR
    have h16y : 16 * ‖y‖ + 1 ≤ R := le_trans (le_max_right _ _) hR
    have hR_pos : 0 < R := by linarith
    have hy_lt : ‖2 * y‖ < R / 4 := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    have hu_mid : stokesU (k + 1) y (ζ R) = Complex.I * stokesU k y (ζ R) :=
      stokesU_midline k hR_pos hy_lt
    have hadd_ne : ζ R + 2 * y ≠ 0 := by
      intro h0
      have hζ_norm : ‖ζ R‖ = R := by
        dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 := norm_sub_norm_le (ζ R) (-(2 * y))
      rw [sub_neg_eq_add, h0, norm_zero, hζ_norm, norm_neg, norm_mul, Complex.norm_ofNat] at h1
      linarith
    have hu_ne : stokesU k y (ζ R) ≠ 0 := stokesU_ne_zero k hadd_ne
    have hu1_ne : stokesU (k + 1) y (ζ R) ≠ 0 := stokesU_ne_zero (k + 1) hadd_ne
    set φk := laxPhase y (6 * y ^ 2 - x) (stokesU k y (ζ R)) (ζ R)
    have hφ1 : laxPhase y (6 * y ^ 2 - x) (stokesU (k + 1) y (ζ R)) (ζ R) = -φk := by
      dsimp [φk]; rw [hu_mid, laxPhase_def, laxPhase_def, mul_pow, Complex.I_sq]; ring
    set mk := Complex.exp φk • laxGaugeTInv (stokesU k y (ζ R)) (stokesSolution k x y yp (ζ R))
    set nk := Complex.exp (-φk) •
      laxGaugeTInv (stokesU (k + 1) y (ζ R)) (stokesSolution (k + 1) x y yp (ζ R))
    have hψk : stokesSolution k x y yp (ζ R) =
        Complex.exp (-φk) • laxGaugeT (stokesU k y (ζ R)) mk := by
      dsimp [mk]
      rw [laxGaugeT_smul, laxGaugeT_inv_right hu_ne, smul_smul, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, one_smul]
    have hψk1 : stokesSolution (k + 1) x y yp (ζ R) =
        (Complex.exp φk * Complex.I) • laxGaugeT (stokesU k y (ζ R)) (nk.2, nk.1) := by
      have h1 : stokesSolution (k + 1) x y yp (ζ R) =
          Complex.exp φk • laxGaugeT (stokesU (k + 1) y (ζ R)) nk := by
        dsimp [nk]
        rw [laxGaugeT_smul, laxGaugeT_inv_right hu1_ne, smul_smul, ← Complex.exp_add,
          add_neg_cancel, Complex.exp_zero, one_smul]
      rw [h1, hu_mid, laxGaugeT_I_mul, smul_smul]
    dsimp only
    rw [hφ1]
    change laxDet (stokesSolution k x y yp (ζ R)) (stokesSolution (k + 1) x y yp (ζ R)) =
      -Complex.I * laxDet mk (nk.2, nk.1)
    rw [hψk, hψk1, laxDet_smul_left, laxDet_smul_right, laxDet_laxGaugeT hu_ne]
    have hexp_c : Complex.exp (-φk) * (Complex.exp φk * Complex.I) = Complex.I := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [← mul_assoc, hexp_c]; ring
  exact tendsto_nhds_unique (hconst_lim.congr' hev) hlim_det

/-- The $k$-th Stokes multiplier $s_k(x, y, y') := -i \, W(\psi_{k-1}, \psi_{k+1})$. -/
noncomputable def stokesMult (k : ℤ) (x y yp : ℂ) : ℂ :=
  -Complex.I * laxDet (stokesSolution (k - 1) x y yp 0) (stokesSolution (k + 1) x y yp 0)

lemma stokesMult_def (k : ℤ) (x y yp : ℂ) :
    stokesMult k x y yp =
      -Complex.I * laxDet (stokesSolution (k - 1) x y yp 0)
        (stokesSolution (k + 1) x y yp 0) := by rfl

lemma laxDet_stokesSolution_skip (k : ℤ) (x y yp : ℂ) :
    laxDet (stokesSolution (k - 1) x y yp 0) (stokesSolution (k + 1) x y yp 0) =
      Complex.I * stokesMult k x y yp := by
  rw [stokesMult_def]; ring_nf; rw [Complex.I_sq]; ring

/-- Five-fold periodicity of Stokes multipliers: $s_{k+5} = s_k$. -/
lemma stokesMult_add_five (k : ℤ) (x y yp : ℂ) :
    stokesMult (k + 5) x y yp = stokesMult k x y yp := by
  rw [stokesMult_def, stokesMult_def]
  have h1 : k + 5 - 1 = (k - 1) + 5 := by omega
  have h2 : k + 5 + 1 = (k + 1) + 5 := by omega
  rw [h1, h2, stokesSolution_add_five, stokesSolution_add_five]
  dsimp only
  simp [laxDet_def]

/-- Cyclic Plücker relation for Painlevé I Stokes multipliers:
$s_{k+3} = s_k s_{k+1} - 1$ for all $k \in \mathbb{Z}$ and $(x, y, y') \in \mathbb{C}^3$. -/
theorem stokesMult_plucker (k : ℤ) (x y yp : ℂ) :
    stokesMult (k + 3) x y yp = stokesMult k x y yp * stokesMult (k + 1) x y yp - 1 := by
  set a := stokesSolution (k - 1) x y yp 0
  set b := stokesSolution k x y yp 0
  set c := stokesSolution (k + 1) x y yp 0
  set d := stokesSolution (k + 2) x y yp 0
  have hpl : laxDet a b * laxDet c d - laxDet a c * laxDet b d + laxDet a d * laxDet b c = 0 := by
    simp only [laxDet_def]; ring
  have hab : laxDet a b = Complex.I := by
    have h := laxDet_stokesSolution_succ (k - 1) x y yp
    have hk : k - 1 + 1 = k := by omega
    rwa [hk] at h
  have hbc : laxDet b c = Complex.I := laxDet_stokesSolution_succ k x y yp
  have hcd : laxDet c d = Complex.I := by
    have h := laxDet_stokesSolution_succ (k + 1) x y yp
    have hk : k + 1 + 1 = k + 2 := by omega
    rwa [hk] at h
  have hac : laxDet a c = Complex.I * stokesMult k x y yp :=
    laxDet_stokesSolution_skip k x y yp
  have hbd : laxDet b d = Complex.I * stokesMult (k + 1) x y yp := by
    have h := laxDet_stokesSolution_skip (k + 1) x y yp
    have hk1 : k + 1 - 1 = k := by omega
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rwa [hk1, hk2] at h
  have had : laxDet a d = Complex.I * stokesMult (k + 3) x y yp := by
    have hd_eq : d = -stokesSolution (k - 3) x y yp 0 := by
      have hk : k + 2 = (k - 3) + 5 := by omega
      dsimp [d]; rw [hk, stokesSolution_add_five]
    have hsk : laxDet (stokesSolution (k - 3) x y yp 0) a =
        Complex.I * stokesMult (k - 2) x y yp := by
      have h := laxDet_stokesSolution_skip (k - 2) x y yp
      have hk1 : k - 2 - 1 = k - 3 := by omega
      have hk2 : k - 2 + 1 = k - 1 := by omega
      rwa [hk1, hk2] at h
    have hper : stokesMult (k + 3) x y yp = stokesMult (k - 2) x y yp := by
      have hk : k + 3 = (k - 2) + 5 := by omega
      rw [hk, stokesMult_add_five]
    rw [hd_eq, hper, ← hsk]
    simp only [laxDet_def, Prod.fst_neg, Prod.snd_neg]; ring
  rw [hab, hbc, hcd, hac, hbd, had] at hpl
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -hpl + (1 + stokesMult (k + 3) x y yp -
    stokesMult k x y yp * stokesMult (k + 1) x y yp) * hI2

/-- Five-fold rotational covariance of Stokes multipliers:
$s_k(x, \omega^2 y, \omega^3 y') = s_{k-2}(\omega x, y, y')$. -/
theorem stokesMult_rot (k : ℤ) (x y yp : ℂ) :
    stokesMult k x (rotOmega ^ 2 * y) (rotOmega ^ 3 * yp) =
      stokesMult (k - 2) (rotOmega * x) y yp := by
  rw [stokesMult_def, stokesMult_def]
  rw [stokesSolution_rot (k - 1), stokesSolution_rot (k + 1)]
  simp only [mul_zero]
  have hdet_neg : ∀ u v : ℂ × ℂ, laxDet (-u) (-v) = laxDet u v := fun u v ↦ by
    simp [laxDet_def]
  rw [hdet_neg, laxDet_laxRotGauge rotAlpha_ne_zero]
  have h1 : k - 1 - 2 = k - 2 - 1 := by omega
  have h2 : k + 1 - 2 = k - 2 + 1 := by omega
  rw [h1, h2]

end StokesMultipliers

end PaperLib.Analysis.PainleveI

end
