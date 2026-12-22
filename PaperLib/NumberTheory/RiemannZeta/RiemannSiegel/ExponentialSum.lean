module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Van der Corput $(1/6, 2/3)$ Exponential Sum Bounds for Riemann--Siegel Dirichlet Polynomials

This module establishes the van der Corput $(1/6, 2/3)$ bound for oscillatory sums $\sum n^{-it}$
and derives the resulting $\mathcal{O}(T^{1/6}\ln^2 T)$ bound for the weighted Dirichlet polynomial
$Z_1(t)$ appearing in the Riemann--Siegel derivative approximation:

- **Phase bridge** (`PaperLib.RiemannSiegel.cpow_neg_mul_I_eq_stdExp`): expresses $n^{-it}$ for
  $n \ge 1$ as the standard $1$-periodic additive character $e(-(t/(2\pi))\log n)$.
- **Dyadic and prefix exponential sum bounds**
  (`PaperLib.RiemannSiegel.exists_norm_sum_Ioc_cpow_neg_mul_I_le`,
  `PaperLib.RiemannSiegel.exists_norm_sum_Icc_cpow_neg_mul_I_le`): combines Weyl--van der Corput
  differencing (`CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput`) with van der Corput's
  $(1/2, 1/2)$ smooth derivative-scale estimate
  (`CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale`) to prove
  $\bigl|\sum_{N < n \le 2N} n^{-it}\bigr| \ll t^{1/6} N^{1/2}$ on $[t^{1/3}, \sqrt{t/(2\pi)}]$
  and $\bigl|\sum_{1 \le n \le K} n^{-it}\bigr| \ll t^{1/6} K^{1/2}$ for $K \le \sqrt{t/(2\pi)}$.
- **Weighted Riemann--Siegel Dirichlet polynomial bounds**
  (`PaperLib.RiemannSiegel.exists_norm_sum_Ico_log_div_cpow_le`,
  `PaperLib.RiemannSiegel.exists_abs_sum_cos_phase_le`): applies Abel summation to the antitone
  weight $n^{-1/2}\log(P/n)$ ($P = \sqrt{T/(2\pi)}$) to obtain the $\mathcal{O}(T^{1/6}\ln^2 T)$
  bound for both the complex Dirichlet polynomial and its cosine specialization $Z_1(t)$ on
  $[T, T + \sqrt{T}]$.

## Main results

- `PaperLib.RiemannSiegel.cpow_neg_mul_I_eq_stdExp`: rewrites $n^{-it}$ as `CircleMethod.stdExp`.
- `PaperLib.RiemannSiegel.exists_norm_sum_Ioc_cpow_neg_mul_I_le`: van der Corput $(1/6, 2/3)$
  dyadic bound for $\sum_{N < n \le 2N} n^{-it}$.
- `PaperLib.RiemannSiegel.exists_norm_sum_Icc_cpow_neg_mul_I_le`: prefix bound
  $\bigl|\sum_{1 \le n \le K} n^{-it}\bigr| \le C t^{1/6} K^{1/2}$ for $K \le \sqrt{t/(2\pi)}$.
- `PaperLib.RiemannSiegel.exists_norm_sum_Ico_log_div_cpow_le`: $\mathcal{O}(T^{1/6}\ln^2 T)$ norm
  bound on the weighted Dirichlet polynomial $\sum_{1 \le n < P} n^{-1/2}\log(P/n) n^{-it}$.
- `PaperLib.RiemannSiegel.exists_abs_sum_cos_phase_le`: $\mathcal{O}(T^{1/6}\ln^2 T)$ real cosine
  bound for $2\sum_{1 \le n < P} n^{-1/2}\log(P/n)\cos(\theta - t\log n)$.

## References

- S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, Cambridge University
  Press, 1991, `doi:10.1017/cbo9780511661976`.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Oxford University Press, 1987.
- G. H. Hardy and J. E. Littlewood, "The Approximate Functional Equation in the Theory of the
  Zeta-Function, with Applications to the Divisor-Problems of Dirichlet and Piltz", *Proceedings of
  the London Mathematical Society* `s2-21` (1923), 39--74, `doi:10.1112/plms/s2-21.1.39`.
- M. N. Huxley, "On the difference between consecutive primes", *Inventiones Mathematicae* `15`
  (1971), 164--170, `doi:10.1007/bf01418933`.
* Jan Moser, *On statistical arc length of the Riemann $Z(t)$-curve*, arXiv:1506.02395 (2015)
  (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib.RiemannSiegel

/-! ### Phase Bridge to `CircleMethod.stdExp` -/

/-- For $n \ge 1$ and $t \in \mathbb{R}$, $n^{-it} = e\!\left(-\frac{t}{2\pi}\log n\right)$. -/
theorem cpow_neg_mul_I_eq_stdExp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      CircleMethod.stdExp (-(t / (2 * Real.pi)) * Real.log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [Complex.cpow_def_of_ne_zero hn_ne, CircleMethod.stdExp_def]
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    simp [Complex.ofReal_log hn_pos.le]
  rw [hlog]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

private lemma norm_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [cpow_neg_mul_I_eq_stdExp hn t, CircleMethod.norm_stdExp]

/-! ### Smooth Derivative Scale for the Shifted Logarithmic Phase -/

private noncomputable def shiftLowerScale (j : ℕ) : ℝ :=
  (j.factorial : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (j + 1))

private noncomputable def shiftUpperScale (j : ℕ) : ℝ :=
  (j.factorial : ℝ) / (2 * Real.pi)

private lemma iteratedDeriv_log_of_pos :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv (k + 1) Real.log x =
        (-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-((k + 1 : ℕ) : ℤ))
  | 0, x, _ => by simp [iteratedDeriv_succ, Real.deriv_log]
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (k + 1) Real.log =ᶠ[nhds x]
        fun t : ℝ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * t ^ (-((k + 1 : ℕ) : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_log_of_pos k ht
    rw [hev.deriv_eq,
      ((hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) x (Or.inl hx.ne')).const_mul _).deriv,
      Nat.factorial_succ, show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by omega,
      ← mul_assoc]
    congr 1
    push_cast
    ring

private lemma exists_zpow_sub_add_eq (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ∃ c ∈ Set.Ioo x (x + h),
      x ^ (-((k + 1 : ℕ) : ℤ)) - (x + h) ^ (-((k + 1 : ℕ) : ℤ)) =
        ((k + 1 : ℕ) : ℝ) * h * c ^ (-((k + 2 : ℕ) : ℤ)) := by
  let m : ℤ := -((k + 1 : ℕ) : ℤ)
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ m) (Set.Icc x (x + h)) :=
    (continuousOn_zpow₀ m).mono fun u hu ↦ ne_of_gt (lt_of_lt_of_le hx hu.1)
  have hderiv : ∀ u ∈ Set.Ioo x (x + h),
      HasDerivAt (fun z : ℝ ↦ z ^ m) ((m : ℝ) * u ^ (m - 1)) u := fun u hu ↦
    hasDerivAt_zpow m u (Or.inl (lt_trans hx hu.1).ne')
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ m) (fun u : ℝ ↦ (m : ℝ) * u ^ (m - 1))
      (by linarith : x < x + h) hcont hderiv
  refine ⟨c, hc, ?_⟩
  have hsub : (x + h) - x = h := by ring
  rw [hsub, eq_div_iff hh.ne'] at hslope
  have hm1 : m - 1 = -((k + 2 : ℕ) : ℤ) := by dsimp [m]; omega
  have hm_cast : (m : ℝ) = -(((k + 1 : ℕ) : ℝ)) := by dsimp [m]; push_cast; ring
  rw [hm1, hm_cast] at hslope
  linarith

private lemma hasSmoothDerivScale_logShift {t : ℝ} {N h : ℕ}
    (ht : 4 ≤ t) (hN : 2 ≤ N) (hh1 : 1 ≤ h) (hhN : h < N) :
    CircleMethod.HasSmoothDerivScale
      (fun x : ℝ ↦ -(t / (2 * Real.pi)) * (Real.log (x + h) - Real.log x))
      (N : ℝ) ((N - h : ℕ) : ℝ) (t * (h : ℝ) / (N : ℝ) ^ 2)
      shiftLowerScale shiftUpperScale := by
  rw [CircleMethod.hasSmoothDerivScale_iff]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hcd : ContDiffOn ℝ ⊤
      (fun x : ℝ ↦ -(t / (2 * Real.pi)) * (Real.log (x + h) - Real.log x))
      (Set.Icc (N : ℝ) ((N : ℝ) + ((N - h : ℕ) : ℝ))) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hxh_pos : 0 < x + (h : ℝ) := by linarith
    have h1 : ContDiffAt ℝ ⊤ (fun y : ℝ ↦ Real.log (y + (h : ℝ))) x :=
      (Real.contDiffAt_log.mpr hxh_pos.ne').comp x (contDiffAt_id.add contDiffAt_const)
    have h2 : ContDiffAt ℝ ⊤ Real.log x := Real.contDiffAt_log.mpr hx_pos.ne'
    exact (contDiffAt_const.mul (h1.sub h2)).contDiffWithinAt
  refine ⟨hcd, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hlow_pos : 0 < shiftLowerScale (k + 1) := by dsimp [shiftLowerScale]; positivity
  have hlow_le : shiftLowerScale (k + 1) ≤ shiftUpperScale (k + 1) := by
    dsimp [shiftLowerScale, shiftUpperScale]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨hlow_pos, hlow_le, fun x hx ↦ ?_⟩
  have hxN : (N : ℝ) ≤ x := hx.1
  have hx_pos : 0 < x := lt_of_lt_of_le hN_pos hxN
  have hxh_pos : 0 < x + (h : ℝ) := by linarith
  have hxh_le : x + (h : ℝ) ≤ 2 * (N : ℝ) := by
    have hNh : ((N - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hhN.le
    linarith [hx.2]
  have h1 : ContDiffAt ℝ (k + 1) (fun y : ℝ ↦ Real.log (y + (h : ℝ))) x :=
    ((Real.contDiffAt_log.mpr hxh_pos.ne').comp x
      (contDiffAt_id.add contDiffAt_const)).of_le le_top
  have h2 : ContDiffAt ℝ (k + 1) Real.log x :=
    (Real.contDiffAt_log.mpr hx_pos.ne').of_le le_top
  have hderiv_eq :
      iteratedDeriv (k + 1)
          (fun y : ℝ ↦ -(t / (2 * Real.pi)) * (Real.log (y + h) - Real.log y)) x =
        -(t / (2 * Real.pi)) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((x + (h : ℝ)) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)))) := by
    rw [iteratedDeriv_const_mul_field (-(t / (2 * Real.pi)))
      (fun y : ℝ ↦ Real.log (y + (h : ℝ)) - Real.log y)]
    congr 1
    rw [iteratedDeriv_fun_sub h1 h2]
    have hshift : iteratedDeriv (k + 1) (fun y : ℝ ↦ Real.log (y + (h : ℝ))) x =
        iteratedDeriv (k + 1) Real.log (x + (h : ℝ)) := by
      rw [iteratedDeriv_comp_add_const (k + 1) Real.log (h : ℝ)]
    rw [hshift, iteratedDeriv_log_of_pos k hxh_pos, iteratedDeriv_log_of_pos k hx_pos]
    ring
  have hdiff_nonneg :
      0 ≤ x ^ (-((k + 1 : ℕ) : ℤ)) - (x + (h : ℝ)) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [sub_nonneg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hx_pos _) (pow_le_pow_left₀ hx_pos.le (by linarith) (k + 1))
  have habs_eq :
      |iteratedDeriv (k + 1)
          (fun y : ℝ ↦ -(t / (2 * Real.pi)) * (Real.log (y + h) - Real.log y)) x| =
        (t / (2 * Real.pi)) * (k.factorial : ℝ) *
          (x ^ (-((k + 1 : ℕ) : ℤ)) - (x + (h : ℝ)) ^ (-((k + 1 : ℕ) : ℤ))) := by
    rw [hderiv_eq, show -(t / (2 * Real.pi)) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((x + (h : ℝ)) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)))) =
        (-1 : ℝ) ^ k * ((t / (2 * Real.pi)) * (k.factorial : ℝ) *
          (x ^ (-((k + 1 : ℕ) : ℤ)) - (x + (h : ℝ)) ^ (-((k + 1 : ℕ) : ℤ)))) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hdiff_nonneg)]
  obtain ⟨c, hc, hceq⟩ := exists_zpow_sub_add_eq k hx_pos hh_pos
  have hcN_lo : (N : ℝ) ≤ c := hxN.trans hc.1.le
  have hcN_hi : c ≤ 2 * (N : ℝ) := hc.2.le.trans hxh_le
  have hc_pos : 0 < c := lt_of_lt_of_le hN_pos hcN_lo
  have hfac_eq : (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have habs_mvt :
      |iteratedDeriv (k + 1)
          (fun y : ℝ ↦ -(t / (2 * Real.pi)) * (Real.log (y + h) - Real.log y)) x| =
        (t * (h : ℝ) / (2 * Real.pi)) * ((k + 1).factorial : ℝ) *
          c ^ (-((k + 2 : ℕ) : ℤ)) := by
    rw [habs_eq, hceq]
    linear_combination (t * (h : ℝ) / (2 * Real.pi)) * c ^ (-((k + 2 : ℕ) : ℤ)) * hfac_eq
  have hpow_lo : (2 * (N : ℝ)) ^ (-((k + 2 : ℕ) : ℤ)) ≤ c ^ (-((k + 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hc_pos _) (pow_le_pow_left₀ hc_pos.le hcN_hi (k + 2))
  have hpow_hi : c ^ (-((k + 2 : ℕ) : ℤ)) ≤ (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hN_pos _) (pow_le_pow_left₀ hN_pos.le hcN_lo (k + 2))
  have hN_split : (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) =
      ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)) := by
    rw [show ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℤ) by rw [← zpow_natCast, ← zpow_neg]; norm_num,
      ← zpow_add₀ hN_pos.ne']
    congr 1
    omega
  have h2N_split : (2 * (N : ℝ)) ^ (-((k + 2 : ℕ) : ℤ)) =
      ((2 : ℝ) ^ (k + 2))⁻¹ * ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)) := by
    rw [mul_zpow, zpow_neg (2 : ℝ), zpow_natCast, hN_split, mul_assoc]
  have hcoeff_nn : 0 ≤ (t * (h : ℝ) / (2 * Real.pi)) * ((k + 1).factorial : ℝ) := by positivity
  rw [habs_mvt]
  refine ⟨?_, ?_⟩
  · calc shiftLowerScale (k + 1) *
            (t * (h : ℝ) / (N : ℝ) ^ 2 * (N : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)))
        = (t * (h : ℝ) / (2 * Real.pi)) * ((k + 1).factorial : ℝ) *
            (((2 : ℝ) ^ (k + 2))⁻¹ * ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ))) := by
          dsimp [shiftLowerScale]; ring
      _ ≤ (t * (h : ℝ) / (2 * Real.pi)) * ((k + 1).factorial : ℝ) * c ^ (-((k + 2 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left (h2N_split ▸ hpow_lo) hcoeff_nn
  · calc (t * (h : ℝ) / (2 * Real.pi)) * ((k + 1).factorial : ℝ) * c ^ (-((k + 2 : ℕ) : ℤ))
        ≤ (t * (h : ℝ) / (2 * Real.pi)) * ((k + 1).factorial : ℝ) *
            (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hpow_hi hcoeff_nn
      _ = shiftUpperScale (k + 1) *
            (t * (h : ℝ) / (N : ℝ) ^ 2 * (N : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ))) := by
          rw [hN_split]; dsimp [shiftUpperScale]; ring

/-! ### Van der Corput $(1/6, 2/3)$ Dyadic and Prefix Exponential Sum Bounds -/

/-- **Van der Corput $(1/6, 2/3)$ dyadic exponential sum bound**: there exists an absolute
constant $C > 0$ such that for all $t \ge 4$ and $N \in \mathbb{N}$ with
$t^{1/3} \le N \le \sqrt{t/(2\pi)}$,
$$\left|\sum_{N < n \le 2N} n^{-it}\right| \le C\, t^{1/6} N^{1/2}.$$ -/
theorem exists_norm_sum_Ioc_cpow_neg_mul_I_le :
    ∃ C > 0, ∀ t : ℝ, 4 ≤ t → ∀ N : ℕ, t ^ (1 / 3 : ℝ) ≤ N →
      (N : ℝ) ≤ Real.sqrt (t / (2 * Real.pi)) →
      ‖∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C * t ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
  let C_vdc : ℝ := (18 * shiftUpperScale 2 + 112 * shiftUpperScale 1) /
    Real.sqrt (shiftLowerScale 2) + 1 / shiftLowerScale 1 + 3
  have hCvdc_pos : 0 < C_vdc := by
    have hs1 : 0 < shiftLowerScale 1 := by dsimp [shiftLowerScale]; positivity
    have hs2 : 0 < shiftLowerScale 2 := by dsimp [shiftLowerScale]; positivity
    have hu1 : 0 < shiftUpperScale 1 := by dsimp [shiftUpperScale]; positivity
    have hu2 : 0 < shiftUpperScale 2 := by dsimp [shiftUpperScale]; positivity
    positivity
  refine ⟨Real.sqrt (4 + 8 * C_vdc), Real.sqrt_pos.mpr (by linarith), fun t ht N hNt hNP ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 < t := by linarith
  have _ht13_pos : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ht13_gt1 : 1 < t ^ (1 / 3 : ℝ) := Real.one_lt_rpow ht1 (by norm_num)
  have hN_ge2 : 2 ≤ N := by
    have h1ltN : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le ht13_gt1 hNt
    exact_mod_cast (show 1 < N by exact_mod_cast h1ltN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let H : ℕ := max 1 ⌊(N : ℝ) * t ^ (-(1 / 3 : ℝ))⌋₊
  have hH1 : 1 ≤ H := le_max_left _ _
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hNt_ge1 : 1 ≤ (N : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
    calc (1 : ℝ) = t ^ (1 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ (N : ℝ) * t ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hNt (Real.rpow_nonneg ht_pos.le _)
  have hH_eq : H = ⌊(N : ℝ) * t ^ (-(1 / 3 : ℝ))⌋₊ :=
    max_eq_right (Nat.floor_pos.mpr hNt_ge1)
  have hH_le : (H : ℝ) ≤ (N : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
    rw [hH_eq]
    exact Nat.floor_le (by positivity)
  have hH_ge_half : (1 / 2 : ℝ) * ((N : ℝ) * t ^ (-(1 / 3 : ℝ))) ≤ (H : ℝ) := by
    have hlt : (N : ℝ) * t ^ (-(1 / 3 : ℝ)) < (H : ℝ) + 1 := by
      rw [hH_eq]
      exact Nat.lt_floor_add_one _
    have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    linarith
  have hH_lt_N : H < N := by
    rw [hH_eq]
    refine Nat.floor_lt (by positivity) |>.mpr ?_
    have ht_neg_lt1 : t ^ (-(1 / 3 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg ht1 (by norm_num)
    exact mul_lt_of_lt_one_right hN_pos ht_neg_lt1
  have hN2_le_t : (N : ℝ) ^ 2 ≤ t := by
    have hsq : (N : ℝ) ^ 2 ≤ (Real.sqrt (t / (2 * Real.pi))) ^ 2 :=
      pow_le_pow_left₀ hN_pos.le hNP 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact hsq.trans (div_le_self ht_pos.le h2pi)
  let ξ : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hvdc := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := N) (M₂ := 2 * N)
    (ξ := ξ) hH1
  rw [show 2 * N - N = N by omega] at hvdc
  have hNH_div : (((N + H : ℕ) : ℝ) / H) ≤ 2 * (N : ℝ) / H := by
    push_cast
    exact div_le_div_of_nonneg_right
      (by linarith [show (H : ℝ) ≤ (N : ℝ) by exact_mod_cast hH_lt_N.le]) hH_pos.le
  have hdiag_sum : ∑ m ∈ Finset.Ioc N (2 * N), ‖ξ m‖ ^ 2 = (N : ℝ) := by
    have hterm : ∀ m ∈ Finset.Ioc N (2 * N), ‖ξ m‖ ^ 2 = (1 : ℝ) := fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm
      dsimp [ξ]
      rw [norm_cpow_neg_mul_I (by omega) t, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc,
      show 2 * N - N = N by omega, nsmul_eq_mul, mul_one]
  have hdiag_le : (((N + H : ℕ) : ℝ) / H) * ∑ m ∈ Finset.Ioc N (2 * N), ‖ξ m‖ ^ 2 ≤
      4 * t ^ (1 / 3 : ℝ) * (N : ℝ) := by
    rw [hdiag_sum]
    calc (((N + H : ℕ) : ℝ) / H) * (N : ℝ)
        ≤ (2 * (N : ℝ) / H) * (N : ℝ) := mul_le_mul_of_nonneg_right hNH_div hN_pos.le
      _ = 2 * (N : ℝ) ^ 2 / (H : ℝ) := by ring
      _ ≤ 2 * (N : ℝ) ^ 2 / ((1 / 2 : ℝ) * ((N : ℝ) * t ^ (-(1 / 3 : ℝ)))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hH_ge_half
      _ = 4 * t ^ (1 / 3 : ℝ) * (N : ℝ) := by
          rw [div_mul_eq_div_div, div_mul_eq_div_div, Real.rpow_neg ht_pos.le, div_inv_eq_mul]
          field_simp [hN_pos.ne']
          norm_num
  have hoff_term : ∀ h ∈ Finset.Ico 1 H,
      (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m)).re ≤
        C_vdc * (Real.sqrt (t * (H : ℝ) / (N : ℝ)) + (N : ℝ) ^ 2 / t) := fun h hh ↦ by
    rw [Finset.mem_Ico] at hh
    have hh1 : 1 ≤ h := hh.1
    have hhH : h < H := hh.2
    have hhN : h < N := hhH.trans hH_lt_N
    have h1sub_nn : 0 ≤ 1 - (h : ℝ) / H :=
      sub_nonneg.mpr ((div_le_one hH_pos).mpr (by exact_mod_cast hhH.le))
    have h1sub_le : 1 - (h : ℝ) / H ≤ 1 := by linarith [show (0 : ℝ) ≤ (h : ℝ) / H by positivity]
    let g : ℝ → ℝ := fun x ↦ -(t / (2 * Real.pi)) * (Real.log (x + h) - Real.log x)
    have hsum_eq :
        ∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m) =
          ∑ m ∈ Finset.Ioc ⌊(N : ℝ)⌋₊ ⌊(N : ℝ) + ((N - h : ℕ) : ℝ)⌋₊,
            CircleMethod.stdExp (g m) := by
      have hfl1 : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
      have hfl2 : ⌊(N : ℝ) + ((N - h : ℕ) : ℝ)⌋₊ = 2 * N - h := by
        rw [← Nat.cast_add, Nat.floor_natCast]; omega
      rw [hfl1, hfl2]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ioc] at hm
      dsimp [ξ, g]
      rw [cpow_neg_mul_I_eq_stdExp (by omega) t, cpow_neg_mul_I_eq_stdExp (by omega) t,
        ← Complex.star_def, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    have hscale := hasSmoothDerivScale_logShift ht hN_ge2 hh1 hhN
    have hvdc_h := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
      (g := g) (B := (N : ℝ)) (h := ((N - h : ℕ) : ℝ)) (A := t * (h : ℝ) / (N : ℝ) ^ 2)
      (by exact_mod_cast (by omega : 1 ≤ N))
      (by exact_mod_cast (by omega : 1 ≤ N - h))
      (by exact_mod_cast Nat.sub_le N h)
      (by positivity)
      hscale
    have hre_le : (∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m)).re ≤
        C_vdc * (Real.sqrt (t * (H : ℝ) / (N : ℝ)) + (N : ℝ) ^ 2 / t) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [hsum_eq]
      refine hvdc_h.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCvdc_pos.le
      have hterm1 : (t * (h : ℝ) / (N : ℝ) ^ 2) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤
          Real.sqrt (t * (H : ℝ) / (N : ℝ)) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        rw [show t * (h : ℝ) / (N : ℝ) ^ 2 * (N : ℝ) = t * (h : ℝ) / (N : ℝ) by
          field_simp [hN_pos.ne']]
        gcongr
      have hterm2 : (t * (h : ℝ) / (N : ℝ) ^ 2)⁻¹ ≤ (N : ℝ) ^ 2 / t := by
        rw [inv_div]
        refine div_le_div_of_nonneg_left (by positivity) ht_pos ?_
        exact le_mul_of_one_le_right ht_pos.le (by exact_mod_cast hh1)
      exact add_le_add hterm1 hterm2
    have hre_le' : (1 - (h : ℝ) / H) *
          (∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m)).re ≤
        1 * (C_vdc * (Real.sqrt (t * (H : ℝ) / (N : ℝ)) + (N : ℝ) ^ 2 / t)) := by
      rcases le_or_gt 0 (∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m)).re with
        hnn | hneg
      · exact mul_le_mul h1sub_le hre_le hnn zero_le_one
      · exact (mul_nonpos_of_nonneg_of_nonpos h1sub_nn hneg.le).trans (by positivity)
    linarith
  have hoff_le : (2 * ((N + H : ℕ) : ℝ) / H) *
        ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m)).re ≤
      8 * C_vdc * t ^ (1 / 3 : ℝ) * (N : ℝ) := by
    have hcard : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
    have hsum_bd :
        ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m)).re ≤
          (H : ℝ) * (C_vdc * (Real.sqrt (t * (H : ℝ) / (N : ℝ)) + (N : ℝ) ^ 2 / t)) :=
      (Finset.sum_le_sum hoff_term).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (by positivity))
    have hfac_bd : 2 * ((N + H : ℕ) : ℝ) / H ≤ 4 * (N : ℝ) / H := by
      rw [show 2 * ((N + H : ℕ) : ℝ) / H = 2 * (((N + H : ℕ) : ℝ) / H) by ring,
        show 4 * (N : ℝ) / H = 2 * (2 * (N : ℝ) / H) by ring]
      exact mul_le_mul_of_nonneg_left hNH_div zero_le_two
    have hsqrt_bd : Real.sqrt (t * (H : ℝ) / (N : ℝ)) * (N : ℝ) ≤
        t ^ (1 / 3 : ℝ) * (N : ℝ) := by
      calc Real.sqrt (t * (H : ℝ) / (N : ℝ)) * (N : ℝ)
          = Real.sqrt (t * (H : ℝ) / (N : ℝ)) * Real.sqrt ((N : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hN_pos.le]
        _ = Real.sqrt (t * (H : ℝ) / (N : ℝ) * (N : ℝ) ^ 2) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (t * (H : ℝ) * (N : ℝ)) := by
            congr 1; field_simp [hN_pos.ne']
        _ ≤ Real.sqrt (t ^ (2 / 3 : ℝ) * (N : ℝ) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            calc t * (H : ℝ) * (N : ℝ)
                ≤ t * ((N : ℝ) * t ^ (-(1 / 3 : ℝ))) * (N : ℝ) := by gcongr
              _ = (t * t ^ (-(1 / 3 : ℝ))) * (N : ℝ) ^ 2 := by ring
              _ = t ^ (2 / 3 : ℝ) * (N : ℝ) ^ 2 := by
                  conv_lhs => lhs; lhs; rw [← Real.rpow_one t]
                  rw [← Real.rpow_add ht_pos]
                  norm_num
        _ = t ^ (1 / 3 : ℝ) * (N : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN_pos.le, Real.sqrt_eq_rpow,
              ← Real.rpow_mul ht_pos.le]
            norm_num
    have hN3_bd : (N : ℝ) * ((N : ℝ) ^ 2 / t) ≤ t ^ (1 / 3 : ℝ) * (N : ℝ) := by
      have hdiv1 : (N : ℝ) ^ 2 / t ≤ 1 := (div_le_one ht_pos).mpr hN2_le_t
      have ht13_ge1 : 1 ≤ t ^ (1 / 3 : ℝ) := ht13_gt1.le
      calc (N : ℝ) * ((N : ℝ) ^ 2 / t)
          ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiv1 hN_pos.le
        _ ≤ (N : ℝ) * t ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left ht13_ge1 hN_pos.le
        _ = t ^ (1 / 3 : ℝ) * (N : ℝ) := by ring
    calc (2 * ((N + H : ℕ) : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc N (2 * N - h), ξ (m + h) * star (ξ m)).re
        ≤ (2 * ((N + H : ℕ) : ℝ) / H) *
            ((H : ℝ) * (C_vdc * (Real.sqrt (t * (H : ℝ) / (N : ℝ)) + (N : ℝ) ^ 2 / t))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ ≤ (4 * (N : ℝ) / H) *
            ((H : ℝ) * (C_vdc * (Real.sqrt (t * (H : ℝ) / (N : ℝ)) + (N : ℝ) ^ 2 / t))) :=
          mul_le_mul_of_nonneg_right hfac_bd (by positivity)
      _ = 4 * C_vdc * (Real.sqrt (t * (H : ℝ) / (N : ℝ)) * (N : ℝ) +
            (N : ℝ) * ((N : ℝ) ^ 2 / t)) := by
          field_simp [hH_pos.ne']
      _ ≤ 4 * C_vdc * (t ^ (1 / 3 : ℝ) * (N : ℝ) + t ^ (1 / 3 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsqrt_bd hN3_bd) (by positivity)
      _ = 8 * C_vdc * t ^ (1 / 3 : ℝ) * (N : ℝ) := by ring
  have hsq_le : ‖∑ m ∈ Finset.Ioc N (2 * N), ξ m‖ ^ 2 ≤
      (4 + 8 * C_vdc) * t ^ (1 / 3 : ℝ) * (N : ℝ) := by
    push_cast at hdiag_le hoff_le
    linarith [hvdc, hdiag_le, hoff_le]
  have hsqrt_le : ‖∑ m ∈ Finset.Ioc N (2 * N), ξ m‖ ≤
      Real.sqrt ((4 + 8 * C_vdc) * t ^ (1 / 3 : ℝ) * (N : ℝ)) :=
    Real.le_sqrt_of_sq_le hsq_le
  refine hsqrt_le.trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by linarith),
    Real.sqrt_eq_rpow (t ^ (1 / 3 : ℝ)), Real.sqrt_eq_rpow (N : ℝ),
    ← Real.rpow_mul ht_pos.le]
  norm_num

/-- **Van der Corput $(1/6, 2/3)$ prefix exponential sum bound**: there exists an absolute
constant $C > 0$ such that for all $t \ge 4$ and $K \in \mathbb{N}$ with
$K \le \sqrt{t/(2\pi)}$,
$$\left|\sum_{1 \le n \le K} n^{-it}\right| \le C\, t^{1/6} K^{1/2}.$$ -/
theorem exists_norm_sum_Icc_cpow_neg_mul_I_le :
    ∃ C > 0, ∀ t : ℝ, 4 ≤ t → ∀ K : ℕ, (K : ℝ) ≤ Real.sqrt (t / (2 * Real.pi)) →
      ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C * t ^ (1 / 6 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hIoc⟩ := exists_norm_sum_Ioc_cpow_neg_mul_I_le
  refine ⟨4 * C₀ + 4, by linarith, fun t ht K hKP ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht13_ge1 : 1 ≤ t ^ (1 / 3 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  have ht16_ge1 : 1 ≤ t ^ (1 / 6 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    by_cases hK_small : (K : ℝ) < 3 * t ^ (1 / 3 : ℝ)
    · by_cases hK0 : K = 0
      · subst hK0; simp
      · have _hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
        have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
        have htriv : ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ (K : ℝ) := by
          calc ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
              ≤ ∑ n ∈ Finset.Icc 1 K, ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := norm_sum_le _ _
            _ = ∑ _n ∈ Finset.Icc 1 K, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                rw [Finset.mem_Icc] at hn
                exact norm_cpow_neg_mul_I hn.1 t
            _ = (K : ℝ) := by simp
        have hK_half : (K : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt 3 * t ^ (1 / 6 : ℝ) := by
          calc (K : ℝ) ^ (1 / 2 : ℝ)
              ≤ (3 * t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hK_pos.le hK_small.le (by norm_num)
            _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht_pos.le _)
            _ = Real.sqrt 3 * t ^ (1 / 6 : ℝ) := by
                rw [← Real.sqrt_eq_rpow 3, ← Real.rpow_mul ht_pos.le]; norm_num
        have hsqrt3_le : Real.sqrt 3 ≤ 4 * C₀ + 4 := by
          have h1 : Real.sqrt 3 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          rw [Real.sqrt_sq (by norm_num)] at h1
          linarith
        calc ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
            ≤ (K : ℝ) := htriv
          _ = (K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hK_pos]; norm_num
          _ ≤ (Real.sqrt 3 * t ^ (1 / 6 : ℝ)) * (K : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hK_half (Real.rpow_nonneg hK_pos.le _)
          _ ≤ (4 * C₀ + 4) * t ^ (1 / 6 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    · push Not at hK_small
      set N : ℕ := K / 2
      have hK_ge3 : 3 ≤ K := by
        have h3 : (3 : ℝ) ≤ (K : ℝ) := (by linarith : (3 : ℝ) ≤ 3 * t ^ (1 / 3 : ℝ)).trans hK_small
        exact_mod_cast h3
      have hN1 : 1 ≤ N := by dsimp [N]; omega
      have hNK : N < K := by dsimp [N]; omega
      have h2N_le : 2 * N ≤ K := by dsimp [N]; omega
      have hK_le_2N1 : K ≤ 2 * N + 1 := by dsimp [N]; omega
      have hNt : t ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
        have _h1 : 2 * t ^ (1 / 3 : ℝ) + 1 ≤ 3 * t ^ (1 / 3 : ℝ) := by linarith
        have h2 : (K : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hK_le_2N1
        linarith
      have hNP : (N : ℝ) ≤ Real.sqrt (t / (2 * Real.pi)) :=
        (show (N : ℝ) ≤ (K : ℝ) by exact_mod_cast (by omega : N ≤ K)).trans hKP
      have h_ih := ih N hNK hNP
      have h_dyad := hIoc t ht N hNt hNP
      have hsplit :
          ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
            ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ +
              ‖∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ + 1 := by
        have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N (2 * N)) :=
          Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
            rw [Finset.mem_Icc] at hm1; rw [Finset.mem_Ioc] at hm2; omega
        have heq_even : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Ioc N (2 * N) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        rcases show K = 2 * N ∨ K = 2 * N + 1 by omega with hKeven | hKodd
        · rw [hKeven, heq_even, Finset.sum_union hdisj]
          linarith [norm_add_le
            (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(t : ℂ) * Complex.I))
            (∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-(t : ℂ) * Complex.I))]
        · have hins : Finset.Icc 1 (2 * N + 1) = insert (2 * N + 1) (Finset.Icc 1 (2 * N)) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : 2 * N + 1 ∉ Finset.Icc 1 (2 * N) := by simp
          rw [hKodd, hins, Finset.sum_insert hnot, heq_even, Finset.sum_union hdisj]
          have hlast : ‖((2 * N + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 :=
            norm_cpow_neg_mul_I (by omega) t
          have h1 := norm_add_le
            (((2 * N + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I))
            ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) +
              ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-(t : ℂ) * Complex.I))
          have h2 := norm_add_le
            (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(t : ℂ) * Complex.I))
            (∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-(t : ℂ) * Complex.I))
          linarith
      have hN_half_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by
        have hNK_le : (N : ℝ) ≤ (3 / 4 : ℝ) ^ 2 * (K : ℝ) := by
          have h2N : 2 * (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2N_le
          linarith
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        calc Real.sqrt (N : ℝ)
            ≤ Real.sqrt ((3 / 4 : ℝ) ^ 2 * (K : ℝ)) := Real.sqrt_le_sqrt hNK_le
          _ = (3 / 4 : ℝ) * Real.sqrt (K : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have h1_le : 1 ≤ t ^ (1 / 6 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le ht16_ge1
          (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ K)) (by norm_num))
      have h_ih' : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
          (3 / 4 : ℝ) * (4 * C₀ + 4) * t ^ (1 / 6 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by
        calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
            ≤ (4 * C₀ + 4) * t ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := h_ih
          _ ≤ (4 * C₀ + 4) * t ^ (1 / 6 : ℝ) * ((3 / 4 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
          _ = (3 / 4 : ℝ) * (4 * C₀ + 4) * t ^ (1 / 6 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by ring
      have h_dyad' : ‖∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C₀ * t ^ (1 / 6 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by
        calc ‖∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
            ≤ C₀ * t ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := h_dyad
          _ ≤ C₀ * t ^ (1 / 6 : ℝ) * ((3 / 4 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
          _ ≤ C₀ * t ^ (1 / 6 : ℝ) * (1 * (K : ℝ) ^ (1 / 2 : ℝ)) := by gcongr; norm_num
          _ = C₀ * t ^ (1 / 6 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by ring
      linarith

/-! ### Abel Summation and Weighted Riemann--Siegel Dirichlet Polynomial Bounds -/

private lemma sum_Icc_mul_eq_by_parts {R : Type*} [CommRing R] (a w : ℕ → R) {M : ℕ}
    (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, w n * a n =
      ∑ n ∈ Finset.Ico 1 M, (w n - w (n + 1)) * (∑ k ∈ Finset.Icc 1 n, a k) +
        w M * (∑ k ∈ Finset.Icc 1 M, a k) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm,
      Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma sum_Icc_sqrt_sub_pred (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) = Real.sqrt n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp

private lemma sqrt_sub_pred_mul_sqrt_le_one {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt n ≤ 1 := by
  rw [sub_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 : ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
    calc ((n - 1 : ℕ) : ℝ)
        = Real.sqrt (((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) :=
          (Real.sqrt_mul_self (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          exact_mod_cast Nat.sub_le n 1
  have hcast : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
    have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hn).symm
    linarith
  linarith

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ ≤ 1 + Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hid : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- **Weighted Riemann--Siegel Dirichlet polynomial bound** ($\mathcal{O}(T^{1/6}\ln^2 T)$):
there exists an absolute constant $C > 0$ such that for all $T \ge 16$ and
$t \in [T, T + \sqrt{T}]$, setting $P = \sqrt{T/(2\pi)}$,
$$\left|\sum_{1 \le n < P} \frac{1}{\sqrt{n}}\log\Bigl(\frac{P}{n}\Bigr)\, n^{-it}\right| \le
C\, T^{1/6} (\ln T)^2.$$ -/
theorem exists_norm_sum_Ico_log_div_cpow_le :
    ∃ C > 0, ∀ T t : ℝ, 16 ≤ T → T ≤ t → t ≤ T + Real.sqrt T →
      ‖∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.log (Real.sqrt (T / (2 * Real.pi)) / n) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ C * T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hIcc⟩ := exists_norm_sum_Icc_cpow_neg_mul_I_le
  refine ⟨4 * C₁, by positivity, fun T t hT hTt htT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have ht_ge4 : 4 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  let P : ℝ := Real.sqrt (T / (2 * Real.pi))
  have hP_gt1 : 1 < P := by
    have h2pi_lt8 : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have hT_div : 2 < T / (2 * Real.pi) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (T / (2 * Real.pi)) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hP_pos : 0 < P := lt_trans zero_lt_one hP_gt1
  have hP_le_T : P ≤ T := by
    have h2pi_ge1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc P = Real.sqrt (T / (2 * Real.pi)) := rfl
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (div_le_self hT_pos.le h2pi_ge1)
      _ ≤ T := by
          calc Real.sqrt T ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = T := Real.sqrt_sq hT_pos.le
  have hceil_gt1 : 1 < ⌈P⌉₊ := Nat.lt_ceil.mpr (by simpa using hP_gt1)
  let M : ℕ := ⌈P⌉₊ - 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hIco_eq : Finset.Ico 1 ⌈P⌉₊ = Finset.Icc 1 M := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; dsimp [M]; omega
  have hMP : (M : ℝ) < P := Nat.lt_ceil.mp (by dsimp [M]; omega)
  have hP_le_t : P ≤ Real.sqrt (t / (2 * Real.pi)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hTt (by positivity))
  let ξ : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (P / n)
  let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, ξ k
  have hw_nonneg : ∀ n ∈ Finset.Icc 1 M, 0 ≤ w n := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
    have hn_le_P : (n : ℝ) ≤ P := (show (n : ℝ) ≤ (M : ℝ) by exact_mod_cast hn.2).trans hMP.le
    exact mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le_P))
  have hw_anti : ∀ n ∈ Finset.Ico 1 M, 0 ≤ w n - w (n + 1) := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn1_le_P : ((n + 1 : ℕ) : ℝ) ≤ P :=
      (show ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) by exact_mod_cast hn.2).trans hMP.le
    have hlog1 : Real.log (P / ((n + 1 : ℕ) : ℝ)) ≤ Real.log (P / (n : ℝ)) :=
      Real.log_le_log (div_pos hP_pos hn1_pos)
        (div_le_div_of_nonneg_left hP_pos.le hn_pos (by exact_mod_cast Nat.le_succ n))
    have hlog1_nn : 0 ≤ Real.log (P / ((n + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg ((one_le_div hn1_pos).mpr hn1_le_P)
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n) (by norm_num)
    have hmul : w (n + 1) ≤ w n :=
      mul_le_mul hrpow hlog1 hlog1_nn (Real.rpow_nonneg hn_pos.le _)
    linarith
  have hS_bd : ∀ n ∈ Finset.Icc 1 M, ‖S n‖ ≤ C₁ * t ^ (1 / 6 : ℝ) * Real.sqrt n := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    have hnP : (n : ℝ) ≤ Real.sqrt (t / (2 * Real.pi)) :=
      ((show (n : ℝ) ≤ (M : ℝ) by exact_mod_cast hn.2).trans hMP.le).trans hP_le_t
    simpa only [Real.sqrt_eq_rpow] using hIcc t ht_ge4 n hnP
  have hparts := sum_Icc_mul_eq_by_parts ξ (fun n ↦ (w n : ℂ)) hM1
  have hnorm_parts :
      ‖∑ n ∈ Finset.Icc 1 M, (w n : ℂ) * ξ n‖ ≤
        C₁ * t ^ (1 / 6 : ℝ) *
          (∑ n ∈ Finset.Ico 1 M, (w n - w (n + 1)) * Real.sqrt n + w M * Real.sqrt M) := by
    rw [hparts]
    calc ‖∑ n ∈ Finset.Ico 1 M, ((w n : ℂ) - (w (n + 1) : ℂ)) * S n + (w M : ℂ) * S M‖
        ≤ ∑ n ∈ Finset.Ico 1 M, ‖((w n - w (n + 1) : ℝ) : ℂ) * S n‖ +
            ‖(w M : ℂ) * S M‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by push_cast; rfl)
      _ = ∑ n ∈ Finset.Ico 1 M, (w n - w (n + 1)) * ‖S n‖ + w M * ‖S M‖ := by
          congr 1
          · refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_anti n hn)]
          · rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hw_nonneg M (Finset.mem_Icc.mpr ⟨hM1, le_rfl⟩))]
      _ ≤ ∑ n ∈ Finset.Ico 1 M, (w n - w (n + 1)) * (C₁ * t ^ (1 / 6 : ℝ) * Real.sqrt n) +
            w M * (C₁ * t ^ (1 / 6 : ℝ) * Real.sqrt M) := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun n hn ↦ ?_
            have hnm : n ∈ Finset.Ico 1 M := hn
            rw [Finset.mem_Ico] at hn
            exact mul_le_mul_of_nonneg_left
              (hS_bd n (Finset.mem_Icc.mpr ⟨hn.1, hn.2.le⟩)) (hw_anti n hnm)
          · exact mul_le_mul_of_nonneg_left (hS_bd M (Finset.mem_Icc.mpr ⟨hM1, le_rfl⟩))
              (hw_nonneg M (Finset.mem_Icc.mpr ⟨hM1, le_rfl⟩))
      _ = C₁ * t ^ (1 / 6 : ℝ) *
            (∑ n ∈ Finset.Ico 1 M, (w n - w (n + 1)) * Real.sqrt n + w M * Real.sqrt M) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · ring
  let a : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)
  have hrev := sum_Icc_mul_eq_by_parts a w hM1
  have hrev_eq :
      ∑ n ∈ Finset.Ico 1 M, (w n - w (n + 1)) * Real.sqrt n + w M * Real.sqrt M =
        ∑ n ∈ Finset.Icc 1 M, w n * a n := by
    rw [hrev]
    dsimp [a]
    simp_rw [sum_Icc_sqrt_sub_pred]
  have hterm_le : ∀ n ∈ Finset.Icc 1 M, w n * a n ≤ Real.log P * (n : ℝ)⁻¹ := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have ha_nn : 0 ≤ a n := sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1))
    have ha_le : a n ≤ (Real.sqrt n)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hsqrt_pos]
      exact sqrt_sub_pred_mul_sqrt_le_one hn.1
    have hw_le : w n ≤ (Real.sqrt n)⁻¹ * Real.log P := by
      dsimp [w]
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
      exact Real.log_le_log (div_pos hP_pos hn_pos)
        (div_le_self hP_pos.le (by exact_mod_cast hn.1))
    calc w n * a n
        ≤ ((Real.sqrt n)⁻¹ * Real.log P) * (Real.sqrt n)⁻¹ :=
          mul_le_mul hw_le ha_le ha_nn
            (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (Real.log_pos hP_gt1).le)
      _ = Real.log P * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) := by ring
      _ = Real.log P * (n : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have _hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  have hsum_wa_le : ∑ n ∈ Finset.Icc 1 M, w n * a n ≤ Real.log P * (1 + Real.log M) := by
    calc ∑ n ∈ Finset.Icc 1 M, w n * a n
        ≤ ∑ n ∈ Finset.Icc 1 M, Real.log P * (n : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
      _ = Real.log P * ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log P * (1 + Real.log M) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hM1) (Real.log_pos hP_gt1).le
  have ht_le_2T : t ≤ 2 * T := by
    have hsqrt_le : Real.sqrt T ≤ T := by
      calc Real.sqrt T ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = T := Real.sqrt_sq hT_pos.le
    linarith
  have ht16_le : t ^ (1 / 6 : ℝ) ≤ 2 * T ^ (1 / 6 : ℝ) := by
    calc t ^ (1 / 6 : ℝ)
        ≤ (2 * T) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow ht_pos.le ht_le_2T (by norm_num)
      _ = (2 : ℝ) ^ (1 / 6 : ℝ) * T ^ (1 / 6 : ℝ) := Real.mul_rpow (by norm_num) hT_pos.le
      _ ≤ 2 * T ^ (1 / 6 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT_pos.le _)
          calc (2 : ℝ) ^ (1 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hlog_T_gt1 : 1 < Real.log T := by
    have hexp_lt : Real.exp 1 < T := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hT
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlogP_le : Real.log P ≤ Real.log T := Real.log_le_log hP_pos hP_le_T
  have hlogM_le : Real.log M ≤ Real.log T :=
    Real.log_le_log (by positivity) (hMP.le.trans hP_le_T)
  have hlog_prod : Real.log P * (1 + Real.log M) ≤ 2 * (Real.log T) ^ 2 := by
    have h1 : 1 + Real.log M ≤ 2 * Real.log T := by linarith
    calc Real.log P * (1 + Real.log M)
        ≤ Real.log T * (2 * Real.log T) :=
          mul_le_mul hlogP_le h1 (by positivity) (by positivity)
      _ = 2 * (Real.log T) ^ 2 := by ring
  rw [show ⌈Real.sqrt (T / (2 * Real.pi))⌉₊ = ⌈P⌉₊ by rfl, hIco_eq]
  calc ‖∑ n ∈ Finset.Icc 1 M, (w n : ℂ) * ξ n‖
      ≤ C₁ * t ^ (1 / 6 : ℝ) * (Real.log P * (1 + Real.log M)) := by
        refine hnorm_parts.trans ?_
        rw [hrev_eq]
        exact mul_le_mul_of_nonneg_left hsum_wa_le (by positivity)
    _ ≤ C₁ * (2 * T ^ (1 / 6 : ℝ)) * (2 * (Real.log T) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht16_le hC₁_pos.le) hlog_prod
          (mul_nonneg (Real.log_pos hP_gt1).le (by positivity)) (by positivity)
    _ = 4 * C₁ * T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by ring

/-- **Real cosine specialization for the weighted Riemann--Siegel sum $Z_1(t)$**:
there exists an absolute constant $C > 0$ such that for all $T \ge 16$, $t \in [T, T + \sqrt{T}]$,
and $\theta \in \mathbb{R}$, setting $P = \sqrt{T/(2\pi)}$,
$$\left|2\sum_{1 \le n < P} \frac{1}{\sqrt{n}}\log\Bigl(\frac{P}{n}\Bigr)
\cos(\theta - t\log n)\right| \le C\, T^{1/6} (\ln T)^2.$$ -/
theorem exists_abs_sum_cos_phase_le :
    ∃ C > 0, ∀ T t θ : ℝ, 16 ≤ T → T ≤ t → t ≤ T + Real.sqrt T →
      |2 * ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
          Real.cos (θ - t * Real.log n)| ≤ C * T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_norm_sum_Ico_log_div_cpow_le
  refine ⟨2 * C, by positivity, fun T t θ hT hTt htT ↦ ?_⟩
  let P : ℝ := Real.sqrt (T / (2 * Real.pi))
  let S : ℂ := ∑ n ∈ Finset.Ico 1 ⌈P⌉₊,
    (((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (P / n) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hcos_eq :
      ∑ n ∈ Finset.Ico 1 ⌈P⌉₊,
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (P / n) * Real.cos (θ - t * Real.log n) =
        (Complex.exp ((θ : ℂ) * Complex.I) * S).re := by
    rw [show Complex.exp ((θ : ℂ) * Complex.I) * S =
        ∑ n ∈ Finset.Ico 1 ⌈P⌉₊,
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (P / n) : ℝ) : ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) by
      dsimp [S]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn.1)
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      simp [Complex.ofReal_log hn_pos.le]
    have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
        Complex.exp (((θ - t * Real.log n : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hn_ne, hlog, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hnorm_exp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I θ
  calc |2 * ∑ n ∈ Finset.Ico 1 ⌈P⌉₊,
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (P / n) * Real.cos (θ - t * Real.log n)|
      = 2 * |(Complex.exp ((θ : ℂ) * Complex.I) * S).re| := by
        rw [hcos_eq, abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) * S‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
    _ = 2 * ‖S‖ := by rw [norm_mul, hnorm_exp, one_mul]
    _ ≤ 2 * (C * T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound T t hT hTt htT) zero_le_two
    _ = (2 * C) * T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by ring

end PaperLib.RiemannSiegel
