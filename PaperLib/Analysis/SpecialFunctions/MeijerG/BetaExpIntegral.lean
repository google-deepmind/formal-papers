module

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.AffineKernel
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.ShiftedProduct
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Mellin–Barnes Exponential-Beta Integral for the Meijer $G$-Function

This module evaluates the Mellin–Barnes Meijer $G$-function
$G^{m+1,1}_{1,m+1}(w \mid 1 - 2/m ; -1/m, 0, 1/m, \dots, (m-1)/m)$ along any vertical
contour $\mathrm{Re}(s) = c$ with $-2/m < c < -1/m$, for every positive integer $m \ge 1$
and $w > 0$, in closed form as an improper exponential-beta integral on $(0, \infty)$
(Prudnikov, Brychkov, and Marichev, *Integrals and Series, Vol. 3*, 2.24.2.4):
$$G^{m+1,1}_{1,m+1}\!\left(w \;\middle|\;
  \begin{matrix} 1 - 2/m \\[2pt] -1/m, 0, 1/m, \dots, (m-1)/m \end{matrix}\right)
  = \frac{(2\pi)^{(m-1)/2}\,\Gamma(1/m)}{\sqrt{m}}
    \int_0^\infty \frac{u^{2/m - 1}}{(u + 1)^{1/m}}\,
      \exp\!\bigl(-m\,w^{1/m}\,u^{1/m}\bigr)\,\mathrm{d}u.$$

All results are proved under standard Lean axioms.

## Main declarations

* `Real.integrableOn_rpow_div_one_add_mul_exp_neg_rpow`: Lebesgue integrability on $(0, \infty)$
  of $u \mapsto u^{2/m - 1} (u + 1)^{-1/m} \exp(-m x^{1/m} u^{1/m})$ for $m \ge 1$ and $x > 0$.
* `Complex.meijerG_beta_exp_integral`: exact closed-form identity expressing
  `Complex.meijerG 1 (m + 1) (m + 1) 1 ![1 - 2 / (m : ℂ)]` at
  `Fin.cons (-1 / (m : ℂ)) (fun k : Fin m ↦ (k : ℂ) / (m : ℂ))` with contour abscissa
  $-2/m < c < -1/m$ and $w > 0$ as the weighted exponential-beta integral.
* `Complex.meijerG_beta_exp_integral_re_pos`: strict positivity of the real part of this
  Meijer $G$-function for $m \ge 1$, $-2/m < c < -1/m$, and $w > 0$.
* `Complex.meijerG_beta_exp_integral_one`: concrete specialization at $m = 1$,
  $G^{2,1}_{1,2}(w \mid -1 ; -1, 0) = \int_0^\infty \frac{u}{u + 1} e^{-w u}\,\mathrm{d}u$
  for $-2 < c < -1$ and $w > 0$.

## References

* Ioannis Krikidis, Constantinos Psomas, *Estimation-Energy Tradeoff for Scalar Gauss-Markov
  Signals with Kalman Filtering*, arXiv:2110.13458 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

section Helpers

private def betaExpIntegrand (m : ℕ) (x u : ℝ) : ℝ :=
  (u ^ (2 / (m : ℝ) - 1) / (u + 1) ^ (1 / (m : ℝ))) *
    Real.exp (-((m : ℝ) * x ^ (1 / (m : ℝ)) * u ^ (1 / (m : ℝ))))

private lemma betaExpIntegrand_eq_mellinCorr_integrand {m : ℕ} {x u : ℝ}
    (hx : 0 < x) (hu : 0 < u) :
    ((betaExpIntegrand m x u : ℝ) : ℂ) =
      (u : ℂ) ^ (2 / (m : ℂ) - 1) • ContinuousLinearMap.mul ℂ ℂ
        (Real.exp (-((m : ℝ) * (x * u) ^ (1 / (m : ℝ)))) : ℂ)
        ((1 + (u : ℂ)) ^ (-(1 / (m : ℂ)))) := by
  have h1u : 0 < u + 1 := by linarith
  simp only [betaExpIntegrand, ContinuousLinearMap.mul_apply', smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_div]
  rw [show (2 / (m : ℂ) - 1) = (((2 / (m : ℝ) - 1 : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_cpow hu.le,
    show -(1 / (m : ℂ)) = ((-(1 / (m : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_one, ← Complex.ofReal_add, add_comm (1 : ℝ) u, ← Complex.ofReal_cpow h1u.le,
    Real.rpow_neg h1u.le, Real.mul_rpow hx.le hu.le, mul_assoc]
  push_cast; ring

private lemma hasMellin_exp_neg_rpow_root {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ (Real.exp (-((m : ℝ) * t ^ (1 / (m : ℝ)))) : ℂ)) s
      ((m : ℂ) ^ (1 - (m : ℂ) * s) * Complex.Gamma ((m : ℂ) * s)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hms_re : 0 < ((m : ℂ) * s).re := by
    rw [show ((m : ℂ) * s).re = (m : ℝ) * s.re by simp]; exact mul_pos hm_pos hs
  have he : HasMellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) ((m : ℂ) * s)
      (Complex.Gamma ((m : ℂ) * s)) :=
    ⟨(Complex.GammaIntegral_convergent hms_re).congr_fun
      (fun _ _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi,
      by rw [← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral hms_re]⟩
  have hdiv : s / ((1 / (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * s := by push_cast; field_simp [hm_ne]
  have hmul : MellinConvergent (fun u : ℝ ↦ (Real.exp (-((m : ℝ) * u)) : ℂ)) ((m : ℂ) * s) :=
    (MellinConvergent.comp_mul_left (f := fun u : ℝ ↦ (Real.exp (-u) : ℂ)) hm_pos).mpr he.1
  refine ⟨(MellinConvergent.comp_rpow (f := fun u : ℝ ↦ (Real.exp (-((m : ℝ) * u)) : ℂ))
      (a := 1 / (m : ℝ)) (by positivity)).mpr (hdiv ▸ hmul), ?_⟩
  rw [mellin_comp_rpow (fun u : ℝ ↦ (Real.exp (-((m : ℝ) * u)) : ℂ)) s (1 / (m : ℝ)), hdiv,
    mellin_comp_mul_left (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) _ hm_pos, he.2,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ)), one_div, inv_inv, Complex.real_smul,
    smul_eq_mul, ← mul_assoc]
  congr 1; push_cast
  conv_lhs => arg 1; rw [← Complex.cpow_one (m : ℂ)]
  rw [← Complex.cpow_add _ _ hm_ne, sub_eq_add_neg]

private lemma prod_cpow_eq_cpow_sum {ι : Type*} (t : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (f : ι → ℂ) : ∏ i ∈ t, z ^ f i = z ^ (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Complex.cpow_add _ _ hz]

private lemma sum_range_add_div {m : ℕ} (hm : 1 ≤ m) (s : ℂ) :
    (∑ k ∈ Finset.range m, (s + (k : ℂ) / (m : ℂ))) = (m : ℂ) * s + ((m : ℂ) - 1) / 2 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
  have hsum : (∑ k ∈ Finset.range m, (k : ℂ)) = (m : ℂ) * ((m : ℂ) - 1) / 2 := by
    have hnat : 2 * ∑ k ∈ Finset.range m, k = m * (m - 1) := by
      rw [mul_comm]; exact Finset.sum_range_id_mul_two m
    have hcast : (2 : ℂ) * (∑ k ∈ Finset.range m, (k : ℂ)) = (m : ℂ) * ((m : ℂ) - 1) := by
      have := congrArg (Nat.cast (R := ℂ)) hnat
      push_cast [Nat.cast_sub hm] at this
      exact this
    linear_combination hcast / 2
  rw [hsum]
  field_simp [hm_ne]

private lemma prod_range_mul_shift {m : ℕ} (s : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range m, ∏ j ∈ Finset.range n, (s + ((m * j + k : ℕ) : ℂ))) =
      ∏ r ∈ Finset.range (m * n), (s + (r : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.prod_range_succ, Finset.prod_mul_distrib]
    rw [ih, mul_add, mul_one, Finset.prod_range_add]

private lemma prod_range_GammaSeq_denom {m : ℕ} (hm : 1 ≤ m) (s : ℂ) (N : ℕ) :
    (∏ k ∈ Finset.range m, ∏ j ∈ Finset.range (N + 1), (s + (k : ℂ) / (m : ℂ) + (j : ℂ))) =
      ((m : ℂ) ^ (m * (N + 1)))⁻¹ * ∏ r ∈ Finset.range (m * (N + 1)), ((m : ℂ) * s + (r : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ (k j : ℕ),
      s + (k : ℂ) / (m : ℂ) + (j : ℂ) = (m : ℂ)⁻¹ * ((m : ℂ) * s + ((m * j + k : ℕ) : ℂ)) := by
    intro k j; push_cast; field_simp [hm_ne]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul,
    inv_pow, prod_range_mul_shift]
  rw [mul_comm (N + 1) m]

private lemma tendsto_stirling_ratio {m : ℕ} (hm : 1 ≤ m) :
    Tendsto
      (fun N : ℕ ↦ ((N.factorial : ℝ) ^ m * (N : ℝ) ^ (((m : ℝ) - 1) / 2) *
          (m : ℝ) ^ (m * (N + 1))) / (((m * (N + 1) - 1).factorial : ℝ)))
      atTop (𝓝 ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let M : ℕ → ℕ := fun N ↦ m * (N + 1) - 1
  let e : ℕ → ℝ := fun n ↦
    Real.log (n.factorial : ℝ) -
      (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) + Real.log (2 * Real.pi) / 2)
  let A : ℕ → ℝ := fun N ↦
    ((N.factorial : ℝ) ^ m * (N : ℝ) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ (m * (N + 1))) /
      ((M N).factorial : ℝ)
  have hM_tendsto : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ ?_⟩
    have h1 : 1 * (N + 1) ≤ m * (N + 1) := Nat.mul_le_mul_right (N + 1) hm
    dsimp only [M]; omega
  have he_tendsto : Tendsto e atTop (𝓝 0) := Stirling.tendsto_log_factorial_sub_stirling
  have heM_tendsto : Tendsto (fun N ↦ e (M N)) atTop (𝓝 0) := he_tendsto.comp hM_tendsto
  have hdiv_tendsto : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_atTop.mpr ⟨1, fun N _ ↦ ?_⟩)
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hN1]
    ring
  have hlog_div_tendsto :
      Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv_tendsto
    simpa only [Function.comp_def, Real.log_one] using h
  let L : ℝ := ((m : ℝ) - 1) / 2 * Real.log (2 * Real.pi) + (1 / 2) * Real.log (m : ℝ)
  have hlog_A_tendsto : Tendsto (fun N ↦ Real.log (A N)) atTop (𝓝 L) := by
    have hlim : Tendsto (fun N : ℕ ↦
        L + ((m : ℝ) - 1) / 2 * Real.log ((N : ℝ) / ((N : ℝ) + 1)) +
          (m : ℝ) * e N - e (M N)) atTop (𝓝 (L + ((m : ℝ) - 1) / 2 * 0 + (m : ℝ) * 0 - 0)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_div_tendsto)).add
        (tendsto_const_nhds.mul he_tendsto)).sub heM_tendsto
    simp only [mul_zero, add_zero, sub_zero] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    dsimp only
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hM_succ : M N + 1 = m * (N + 1) := Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos N))
    have hM_cast : (M N : ℝ) + 1 = (m : ℝ) * ((N : ℝ) + 1) := by
      exact_mod_cast hM_succ
    have hM_half : (M N : ℝ) + 1 / 2 = (m : ℝ) * ((N : ℝ) + 1) - 1 / 2 := by linarith
    have hlog_M1 : Real.log ((M N : ℝ) + 1) = Real.log (m : ℝ) + Real.log ((N : ℝ) + 1) := by
      rw [hM_cast, Real.log_mul hm_pos.ne' hN1_pos.ne']
    have hlog_A : Real.log (A N) =
        (m : ℝ) * Real.log (N.factorial : ℝ) +
          (((m : ℝ) - 1) / 2) * Real.log (N : ℝ) +
          ((m * (N + 1) : ℕ) : ℝ) * Real.log (m : ℝ) -
          Real.log ((M N).factorial : ℝ) := by
      dsimp only [A]
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hN_pos, Real.log_pow]
    have hlog_Nf : Real.log (N.factorial : ℝ) =
        e N + (((N : ℝ) + 1 / 2) * Real.log ((N : ℝ) + 1) - ((N : ℝ) + 1) +
          Real.log (2 * Real.pi) / 2) := by dsimp only [e]; ring
    have hlog_Mf : Real.log ((M N).factorial : ℝ) =
        e (M N) + (((M N : ℝ) + 1 / 2) * Real.log ((M N : ℝ) + 1) - ((M N : ℝ) + 1) +
          Real.log (2 * Real.pi) / 2) := by dsimp only [e]; ring
    have hlog_div : Real.log ((N : ℝ) / ((N : ℝ) + 1)) =
        Real.log (N : ℝ) - Real.log ((N : ℝ) + 1) :=
      Real.log_div hN_pos.ne' hN1_pos.ne'
    rw [hlog_A, hlog_Nf, hlog_Mf, hM_half, hlog_M1, hM_cast, hlog_div]
    push_cast
    dsimp only [L]
    ring
  have hexp_tendsto : Tendsto (fun N ↦ Real.exp (Real.log (A N))) atTop (𝓝 (Real.exp L)) :=
    (Real.continuous_exp.continuousAt.tendsto).comp hlog_A_tendsto
  have hexp_L : Real.exp L = (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp only [L]
    rw [Real.exp_add, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      Real.rpow_def_of_pos hm_pos]
    ring_nf
  rw [hexp_L] at hexp_tendsto
  refine hexp_tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact Real.exp_log (by dsimp only [A]; positivity)

private lemma tendsto_finset_prod_complex {ι α : Type*} {l : Filter α} (t : Finset ι)
    {f : ι → α → ℂ} {b : ι → ℂ} (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ t, f i x) l (𝓝 (∏ i ∈ t, b i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_range_Gamma_add_div {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    ∏ k ∈ Finset.range m, Complex.Gamma (s + (k : ℂ) / (m : ℂ)) =
      (2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ ((1 : ℂ) / 2 - (m : ℂ) * s) *
        Complex.Gamma ((m : ℂ) * s) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M : ℕ → ℕ := fun N ↦ m * (N + 1) - 1
  let A : ℕ → ℝ := fun N ↦
    ((N.factorial : ℝ) ^ m * (N : ℝ) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ (m * (N + 1))) /
      ((M N).factorial : ℝ)
  have hM_tendsto : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ ?_⟩
    have h1 : 1 * (N + 1) ≤ m * (N + 1) := Nat.mul_le_mul_right (N + 1) hm
    dsimp only [M]; omega
  have hlhs : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range m,
      Complex.GammaSeq (s + (k : ℂ) / (m : ℂ)) N) atTop
      (𝓝 (∏ k ∈ Finset.range m, Complex.Gamma (s + (k : ℂ) / (m : ℂ)))) :=
    tendsto_finset_prod_complex _ fun k _ ↦ Complex.GammaSeq_tendsto_Gamma _
  have hA_lim : Tendsto (fun N : ℕ ↦ (A N : ℂ)) atTop
      (𝓝 ((2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ ((1 : ℂ) / 2))) := by
    have h : Tendsto (fun N : ℕ ↦ (A N : ℂ)) atTop
        (𝓝 ((((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp (tendsto_stirling_ratio hm)
    rwa [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow hm_pos.le,
      show (((((m : ℝ) - 1) / 2 : ℝ) : ℂ)) = ((m : ℂ) - 1) / 2 by push_cast; rfl,
      show ((((1 : ℝ) / 2 : ℝ) : ℂ)) = (1 : ℂ) / 2 by push_cast; rfl,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at h
  have hratio_real : Tendsto (fun N : ℕ ↦ (N : ℝ) / (M N : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hdenom : Tendsto (fun N : ℕ ↦ (m : ℝ) + ((m : ℝ) - 1) * (1 / (N : ℝ))) atTop
        (𝓝 ((m : ℝ) + ((m : ℝ) - 1) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    simp only [mul_zero, add_zero] at hdenom
    have hq := (tendsto_const_nhds (x := (1 : ℝ))).div hdenom hm_pos.ne'
    refine hq.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hM_succ : M N + 1 = m * (N + 1) := Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos N))
    have hM_eq : (M N : ℝ) = (m : ℝ) * (N : ℝ) + ((m : ℝ) - 1) := by
      have : (M N : ℝ) + 1 = (m : ℝ) * ((N : ℝ) + 1) := by exact_mod_cast hM_succ
      linarith
    simp only [Pi.div_apply, hM_eq]
    have hM_ne : (m : ℝ) * (N : ℝ) + ((m : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    field_simp [hN_pos.ne', hM_ne]
  have hcpow_lim : Tendsto
      (fun N : ℕ ↦ (((N : ℝ) / (M N : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) * s)) atTop
      (𝓝 ((m : ℂ) ^ (-((m : ℂ) * s)))) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ ((m : ℂ) * s)) (1 / (m : ℝ)) :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by positivity))
    have h : Tendsto (fun N : ℕ ↦ (((N : ℝ) / (M N : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) * s)) atTop
        (𝓝 ((((1 / (m : ℝ) : ℝ) : ℂ)) ^ ((m : ℂ) * s))) :=
      hcont.tendsto.comp hratio_real
    have hlim_eq : (((1 / (m : ℝ) : ℝ) : ℂ)) ^ ((m : ℂ) * s) = (m : ℂ) ^ (-((m : ℂ) * s)) := by
      rw [show (((1 / (m : ℝ) : ℝ) : ℂ)) = (m : ℂ)⁻¹ by push_cast; simp [one_div],
        Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦ False.elim (by
          rw [show (m : ℂ).arg = 0 from Complex.arg_ofReal_of_nonneg hm_pos.le] at harg
          exact Real.pi_ne_zero harg.symm), ← Complex.cpow_neg]
    rwa [hlim_eq] at h
  have hG_lim : Tendsto (fun N : ℕ ↦ Complex.GammaSeq ((m : ℂ) * s) (M N)) atTop
      (𝓝 (Complex.Gamma ((m : ℂ) * s))) :=
    (Complex.GammaSeq_tendsto_Gamma _).comp hM_tendsto
  have hrhs : Tendsto
      (fun N : ℕ ↦ (A N : ℂ) * (((N : ℝ) / (M N : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) * s) *
        Complex.GammaSeq ((m : ℂ) * s) (M N)) atTop
      (𝓝 ((2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ ((1 : ℂ) / 2 - (m : ℂ) * s) *
        Complex.Gamma ((m : ℂ) * s))) := by
    have h := (hA_lim.mul hcpow_lim).mul hG_lim
    have hlim_eq :
        ((2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ ((1 : ℂ) / 2) *
          (m : ℂ) ^ (-((m : ℂ) * s)) * Complex.Gamma ((m : ℂ) * s)) =
        (2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ ((1 : ℂ) / 2 - (m : ℂ) * s) *
          Complex.Gamma ((m : ℂ) * s) := by
      rw [mul_assoc ((2 * Real.pi : ℂ) ^ _), ← Complex.cpow_add _ _ hm_ne, ← sub_eq_add_neg]
    rwa [hlim_eq] at h
  have heq : ∀ᶠ N : ℕ in atTop,
      (∏ k ∈ Finset.range m, Complex.GammaSeq (s + (k : ℂ) / (m : ℂ)) N) =
        (A N : ℂ) * (((N : ℝ) / (M N : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) * s) *
          Complex.GammaSeq ((m : ℂ) * s) (M N) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM_succ : M N + 1 = m * (N + 1) := Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos N))
    have hM_pos : 0 < M N := by
      have : 2 ≤ m * (N + 1) := by nlinarith
      dsimp only [M]; omega
    have hM_rpos : (0 : ℝ) < M N := Nat.cast_pos.mpr hM_pos
    have hM_ne : (M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hMf_ne : ((M N).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hMpow_ne : (M N : ℂ) ^ ((m : ℂ) * s) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hM_ne)
    have hprod_ne : (∏ r ∈ Finset.range (M N + 1), ((m : ℂ) * s + (r : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r _ h0 ↦ ?_
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, Complex.zero_re] at hre
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have : (0 : ℝ) < (m : ℝ) * s.re := mul_pos hm_pos hs
      linarith
    have hdiv_cpow : (((N : ℝ) / (M N : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) * s) =
        (N : ℂ) ^ ((m : ℂ) * s) / (M N : ℂ) ^ ((m : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hN_pos hM_rpos).ne'),
        Complex.cpow_def_of_ne_zero hN_ne, Complex.cpow_def_of_ne_zero hM_ne,
        ← Complex.exp_sub, ← Complex.ofReal_log (div_pos hN_pos hM_rpos).le,
        Real.log_div hN_pos.ne' hM_rpos.ne', Complex.ofReal_sub,
        Complex.ofReal_log hN_pos.le, Complex.ofReal_log hM_rpos.le,
        Complex.ofReal_natCast, Complex.ofReal_natCast, sub_mul]
    have hA_cast : (A N : ℂ) =
        ((N.factorial : ℂ) ^ m * (N : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ (m * (N + 1))) /
          ((M N).factorial : ℂ) := by
      dsimp only [A]
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_cpow hN_pos.le]
      push_cast; rfl
    simp_rw [Complex.GammaSeq]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_cpow_eq_cpow_sum _ hN_ne,
      sum_range_add_div hm s, Complex.cpow_add _ _ hN_ne, Finset.prod_const, Finset.card_range,
      prod_range_GammaSeq_denom hm s N, ← hM_succ, hA_cast, hdiv_cpow]
    have hmpow_ne : (m : ℂ) ^ (m * (N + 1)) ≠ 0 := pow_ne_zero _ hm_ne
    rw [hM_succ]
    field_simp [hMf_ne, hMpow_ne, hprod_ne, hmpow_ne]
  exact tendsto_nhds_unique hlhs (hrhs.congr' (heq.mono fun _ h ↦ h.symm))

end Helpers

namespace Real

/-- Lebesgue integrability on $(0, \infty)$ of the weighted exponential-beta integrand
$u \mapsto u^{2/m - 1} (u + 1)^{-1/m} \exp(-m x^{1/m} u^{1/m})$ for every $m \ge 1$ and
$x > 0$. -/
theorem integrableOn_rpow_div_one_add_mul_exp_neg_rpow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ (u ^ (2 / (m : ℝ) - 1) / (u + 1) ^ (1 / (m : ℝ))) *
      Real.exp (-((m : ℝ) * x ^ (1 / (m : ℝ)) * u ^ (1 / (m : ℝ))))) (Set.Ioi 0) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m_re : (2 / (m : ℂ)).re = 2 / (m : ℝ) := by
    rw [show (2 / (m : ℂ)) = (((2 / (m : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.ofReal_re]
  have hmc : MellinConvergent
      (fun u : ℝ ↦ (Real.exp (-((m : ℝ) * (x * u) ^ (1 / (m : ℝ)))) : ℂ)) (2 / (m : ℂ)) :=
    (MellinConvergent.comp_mul_left hx).mpr
      (hasMellin_exp_neg_rpow_root hm (s := 2 / (m : ℂ)) (by rw [h2m_re]; positivity)).1
  have hnorm : IntegrableOn (fun u : ℝ ↦
      ‖(u : ℂ) ^ (2 / (m : ℂ) - 1) •
        (Real.exp (-((m : ℝ) * (x * u) ^ (1 / (m : ℝ)))) : ℂ)‖) (Set.Ioi 0) :=
    hmc.norm
  have hmeas : AEStronglyMeasurable (betaExpIntegrand m x) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    have h1 : ContinuousAt (fun t : ℝ ↦ t ^ (2 / (m : ℝ) - 1)) u :=
      Real.continuousAt_rpow_const _ _ (Or.inl hu.ne')
    have h2 : ContinuousAt (fun t : ℝ ↦ (t + 1) ^ (1 / (m : ℝ))) u :=
      (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))).continuousAt.comp
        (continuousAt_id.add continuousAt_const)
    have h3 : ContinuousAt (fun t : ℝ ↦
        Real.exp (-((m : ℝ) * x ^ (1 / (m : ℝ)) * t ^ (1 / (m : ℝ))))) u :=
      Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul ((Real.continuous_rpow_const
          (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))).continuousAt)).neg)
    exact ((h1.div h2 (Real.rpow_pos_of_pos (by linarith) _).ne').mul h3).continuousWithinAt
  change IntegrableOn (betaExpIntegrand m x) (Set.Ioi 0)
  refine hnorm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have h1u : 0 < 1 + u := by linarith
  rw [← Complex.norm_real, betaExpIntegrand_eq_mellinCorr_integrand hx hu,
    ContinuousLinearMap.mul_apply', smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul]
  have hg_le : ‖(1 + (u : ℂ)) ^ (-(1 / (m : ℂ)))‖ ≤ 1 := by
    have hg_eq : (1 + (u : ℂ)) ^ (-(1 / (m : ℂ))) = (((1 + u) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) := by
      rw [show -(1 / (m : ℂ)) = ((-(1 / (m : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow h1u.le]
    rw [hg_eq, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1u.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity])
  calc ‖(u : ℂ) ^ (2 / (m : ℂ) - 1)‖ *
        (‖(Real.exp (-((m : ℝ) * (x * u) ^ (1 / (m : ℝ)))) : ℂ)‖ *
          ‖(1 + (u : ℂ)) ^ (-(1 / (m : ℂ)))‖)
      ≤ ‖(u : ℂ) ^ (2 / (m : ℂ) - 1)‖ *
          (‖(Real.exp (-((m : ℝ) * (x * u) ^ (1 / (m : ℝ)))) : ℂ)‖ * 1) := by gcongr
    _ = ‖(u : ℂ) ^ (2 / (m : ℂ) - 1)‖ *
          ‖(Real.exp (-((m : ℝ) * (x * u) ^ (1 / (m : ℝ)))) : ℂ)‖ := by rw [mul_one]

end Real

namespace Complex

private def betaExpKernel (m : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma (s - 1 / (m : ℂ)) *
    (∏ k ∈ Finset.range m, Complex.Gamma (s + (k : ℂ) / (m : ℂ))) *
    Complex.Gamma (2 / (m : ℂ) - s)

private lemma mellinBarnesKernel_betaExp_neg {m : ℕ} (s : ℂ) :
    Complex.mellinBarnesKernel 1 (m + 1) (m + 1) 1
        (fun i ↦ (![1 - 2 / (m : ℂ)] i, (1 : ℝ)))
        (fun j ↦ ((Fin.cons (-1 / (m : ℂ)) (fun k : Fin m ↦ (k : ℂ) / (m : ℂ)) :
          Fin (m + 1) → ℂ) j, (1 : ℝ)))
        (-s) = betaExpKernel m s := by
  rw [Complex.mellinBarnesKernel_self_m_self_n, Fin.prod_univ_one, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Complex.ofReal_one, one_mul,
    sub_neg_eq_add]
  rw [show -1 / (m : ℂ) + s = s - 1 / (m : ℂ) by ring,
    show 1 - (1 - 2 / (m : ℂ)) + -s = 2 / (m : ℂ) - s by ring,
    Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ Complex.Gamma ((k : ℂ) / (m : ℂ) + s)) m]
  dsimp only [betaExpKernel]
  congr 2
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [add_comm]

private lemma meijerG_betaExp_eq_mellinInv {m : ℕ} (c w : ℝ) :
    Complex.meijerG 1 (m + 1) (m + 1) 1 ![1 - 2 / (m : ℂ)]
        (Fin.cons (-1 / (m : ℂ)) (fun k : Fin m ↦ (k : ℂ) / (m : ℂ))) c (w : ℂ) =
      mellinInv (-c) (betaExpKernel m) w := by
  rw [Complex.meijerG_eq_integral, mellinInv, one_div, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hneg : (c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = -(((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hneg, mellinBarnesKernel_betaExp_neg, smul_eq_mul, mul_comm]

private lemma continuous_finset_prod_complex {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ t, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma verticalIntegrable_betaExpKernel {m : ℕ} (hm : 1 ≤ m) {σ : ℝ}
    (hσ_gt : 1 / (m : ℝ) < σ) (hσ_lt : σ < 2 / (m : ℝ)) :
    Complex.VerticalIntegrable (betaExpKernel m) σ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ_pos : 0 < σ := lt_trans (by positivity) hσ_gt
  have hσ1_pos : 0 < σ - 1 / (m : ℝ) := sub_pos.mpr hσ_gt
  have h2σ_pos : 0 < 2 / (m : ℝ) - σ := sub_pos.mpr hσ_lt
  have h1 : Integrable (fun t : ℝ ↦
      Complex.Gamma (((σ - 1 / (m : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let C : ℝ := (∏ k ∈ Finset.range m, Real.Gamma (σ + (k : ℝ) / (m : ℝ))) *
    Real.Gamma (2 / (m : ℝ) - σ)
  have hcont : Continuous (fun t : ℝ ↦ betaExpKernel m ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hc0 : Continuous (fun t : ℝ ↦
        Complex.Gamma (((σ : ℂ) + (t : ℂ) * Complex.I) - 1 / (m : ℂ))) :=
      (Complex.continuous_Gamma_add_vertical hσ1_pos).congr fun t ↦
        congrArg Complex.Gamma (by push_cast; ring)
    have hck : Continuous (fun t : ℝ ↦ ∏ k ∈ Finset.range m,
        Complex.Gamma (((σ : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ) / (m : ℂ))) :=
      continuous_finset_prod_complex (Finset.range m) fun k _ ↦
        (Complex.continuous_Gamma_add_vertical
            (show 0 < σ + (k : ℝ) / (m : ℝ) by positivity)).congr
          fun t ↦ congrArg Complex.Gamma (by push_cast; ring)
    have hc2 : Continuous (fun t : ℝ ↦
        Complex.Gamma (2 / (m : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
      ((Complex.continuous_Gamma_add_vertical h2σ_pos).comp continuous_neg).congr fun t ↦
        congrArg Complex.Gamma (by push_cast; ring)
    exact (hc0.mul hck).mul hc2
  refine (h1.norm.mul_const C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  set u : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  dsimp only [betaExpKernel]
  rw [norm_mul, norm_mul, norm_prod]
  have hn0 : ‖Complex.Gamma (u - 1 / (m : ℂ))‖ =
      ‖Complex.Gamma (((σ - 1 / (m : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
    congr 2; dsimp only [u]; push_cast; ring
  have hnk : ∏ k ∈ Finset.range m, ‖Complex.Gamma (u + (k : ℂ) / (m : ℂ))‖ ≤
      ∏ k ∈ Finset.range m, Real.Gamma (σ + (k : ℝ) / (m : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    have hre : 0 < (u + (k : ℂ) / (m : ℂ)).re := by
      rw [show (u + (k : ℂ) / (m : ℂ)).re = σ + (k : ℝ) / (m : ℝ) by
        dsimp only [u]; rw [Complex.add_re, show ((k : ℂ) / (m : ℂ)) =
          (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; simp]
      positivity
    simpa [u] using Complex.norm_Gamma_le_Gamma_re hre
  have hn2 : ‖Complex.Gamma (2 / (m : ℂ) - u)‖ ≤ Real.Gamma (2 / (m : ℝ) - σ) := by
    have hre : 0 < (2 / (m : ℂ) - u).re := by
      rw [show (2 / (m : ℂ) - u).re = 2 / (m : ℝ) - σ by
        dsimp only [u]; rw [Complex.sub_re, show (2 / (m : ℂ)) =
          (((2 / (m : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.ofReal_re]; simp]
      exact h2σ_pos
    simpa [u] using Complex.norm_Gamma_le_Gamma_re hre
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range m, Real.Gamma (σ + (k : ℝ) / (m : ℝ)) :=
    Finset.prod_nonneg fun k _ ↦ (Real.Gamma_pos_of_pos (by positivity)).le
  rw [hn0]
  calc ‖Complex.Gamma (((σ - 1 / (m : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        (∏ k ∈ Finset.range m, ‖Complex.Gamma (u + (k : ℂ) / (m : ℂ))‖) *
        ‖Complex.Gamma (2 / (m : ℂ) - u)‖
      ≤ ‖Complex.Gamma (((σ - 1 / (m : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          (∏ k ∈ Finset.range m, Real.Gamma (σ + (k : ℝ) / (m : ℝ))) *
          Real.Gamma (2 / (m : ℝ) - σ) := by
        gcongr
    _ = ‖Complex.Gamma (((σ - 1 / (m : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ * C := by
        dsimp only [C]; ring

/-- **Prudnikov–Brychkov–Marichev 2.24.2.4 Mellin–Barnes evaluation**: for every positive integer
$m \ge 1$, vertical contour abscissa $-2/m < c < -1/m$, and $w > 0$,
$G^{m+1,1}_{1,m+1}(w \mid 1 - 2/m ; -1/m, 0, 1/m, \dots, (m-1)/m) =
 \frac{(2\pi)^{(m-1)/2}\,\Gamma(1/m)}{\sqrt{m}}
 \int_0^\infty \frac{u^{2/m - 1}}{(u + 1)^{1/m}}\,\exp(-m\,w^{1/m}\,u^{1/m})\,\mathrm{d}u$. -/
theorem meijerG_beta_exp_integral {m : ℕ} (hm : 1 ≤ m) {c w : ℝ}
    (hc_gt : -(2 / (m : ℝ)) < c) (hc_lt : c < -(1 / (m : ℝ))) (hw : 0 < w) :
    Complex.meijerG 1 (m + 1) (m + 1) 1 ![1 - 2 / (m : ℂ)]
        (Fin.cons (-1 / (m : ℂ)) (fun k : Fin m ↦ (k : ℂ) / (m : ℂ))) c (w : ℂ) =
      (((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * Real.Gamma (1 / (m : ℝ)) / Real.sqrt (m : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ),
          (u ^ (2 / (m : ℝ) - 1) / (u + 1) ^ (1 / (m : ℝ))) *
            Real.exp (-((m : ℝ) * w ^ (1 / (m : ℝ)) * u ^ (1 / (m : ℝ)))) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set σ : ℝ := -c
  have hσ_gt : 1 / (m : ℝ) < σ := by linarith
  have hσ_lt : σ < 2 / (m : ℝ) := by linarith
  have hσ_pos : 0 < σ := lt_trans (by positivity) hσ_gt
  have h2m_re : (2 / (m : ℂ)).re = 2 / (m : ℝ) := by
    rw [show (2 / (m : ℂ)) = (((2 / (m : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.ofReal_re]
  have h1m_re : (1 / (m : ℂ)).re = 1 / (m : ℝ) := by
    rw [show (1 / (m : ℂ)) = (((1 / (m : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.ofReal_re]
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-((m : ℝ) * t ^ (1 / (m : ℝ)))) : ℂ)
  let g : ℝ → ℂ := fun u ↦ (1 + (u : ℂ)) ^ (-(1 / (m : ℂ)))
  let c₀ : ℝ := (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * Real.Gamma (1 / (m : ℝ)) / Real.sqrt (m : ℝ)
  let H : ℝ → ℂ := fun x ↦
    (c₀ : ℂ) * MeasureTheory.mellinCorr (ContinuousLinearMap.mul ℂ ℂ) (2 / (m : ℂ)) f g x
  have hH_mellin : ∀ t : ℝ,
      HasMellin H ((σ : ℂ) + (t : ℂ) * Complex.I)
        (betaExpKernel m ((σ : ℂ) + (t : ℂ) * Complex.I)) := fun t ↦ by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hf_m := hasMellin_exp_neg_rpow_root hm (hs_re.symm ▸ hσ_pos)
    have hg_m := Complex.hasMellin_one_add_cpow_neg (s := 2 / (m : ℂ) - s)
      (a := 1 / (m : ℂ)) (by rw [Complex.sub_re, h2m_re, hs_re]; linarith)
      (by
        rw [Complex.sub_re, h2m_re, h1m_re, hs_re]
        linarith [show (2 : ℝ) / m = 1 / m + 1 / m by ring])
    have hcorr :=
      MeasureTheory.hasMellin_mellinCorr (B := ContinuousLinearMap.mul ℂ ℂ) hf_m.1 hg_m.1
    rw [ContinuousLinearMap.mul_apply', hf_m.2, hg_m.2] at hcorr
    refine ⟨(hcorr.1.const_smul (c₀ : ℂ)), ?_⟩
    have hm_eq : mellin H s = (c₀ : ℂ) *
        ((m : ℂ) ^ (1 - (m : ℂ) * s) * Complex.Gamma ((m : ℂ) * s) *
          (Complex.Gamma (2 / (m : ℂ) - s) * Complex.Gamma (1 / (m : ℂ) - (2 / (m : ℂ) - s)) /
            Complex.Gamma (1 / (m : ℂ)))) := by
      have hsc := mellin_const_smul (MeasureTheory.mellinCorr (ContinuousLinearMap.mul ℂ ℂ)
        (2 / (m : ℂ)) f g) s (c₀ : ℂ)
      rw [hcorr.2] at hsc
      simpa only [H, smul_eq_mul] using hsc
    rw [hm_eq]
    dsimp only [betaExpKernel]
    rw [prod_range_Gamma_add_div hm (hs_re.symm ▸ hσ_pos)]
    have hΓ_ne : Complex.Gamma (1 / (m : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by rw [h1m_re]; positivity)
    have hC_eq : (c₀ : ℂ) = (2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) * Complex.Gamma (1 / (m : ℂ)) /
        (m : ℂ) ^ ((1 : ℂ) / 2) := by
      dsimp only [c₀]
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
        ← Complex.Gamma_ofReal, Real.sqrt_eq_rpow, Complex.ofReal_cpow hm_pos.le]
      push_cast; rfl
    have hmpow : (m : ℂ) ^ (1 - (m : ℂ) * s) / (m : ℂ) ^ ((1 : ℂ) / 2) =
        (m : ℂ) ^ ((1 : ℂ) / 2 - (m : ℂ) * s) := by
      rw [← Complex.cpow_sub _ _ hm_ne]; congr 1; ring
    rw [hC_eq, show 1 / (m : ℂ) - (2 / (m : ℂ) - s) = s - 1 / (m : ℂ) by ring]
    calc (2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) * Complex.Gamma (1 / (m : ℂ)) /
            (m : ℂ) ^ ((1 : ℂ) / 2) *
          ((m : ℂ) ^ (1 - (m : ℂ) * s) * Complex.Gamma ((m : ℂ) * s) *
            (Complex.Gamma (2 / (m : ℂ) - s) * Complex.Gamma (s - 1 / (m : ℂ)) /
              Complex.Gamma (1 / (m : ℂ))))
        = Complex.Gamma (s - 1 / (m : ℂ)) * ((2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) *
            ((m : ℂ) ^ (1 - (m : ℂ) * s) / (m : ℂ) ^ ((1 : ℂ) / 2)) *
            Complex.Gamma ((m : ℂ) * s)) * Complex.Gamma (2 / (m : ℂ) - s) := by
          field_simp [hΓ_ne, (Complex.cpow_ne_zero_iff.mpr (Or.inl hm_ne))]
      _ = _ := by rw [hmpow]
  have hcont_H : ContinuousAt H w := by
    refine continuousAt_const.mul ?_
    let F : ℝ → ℝ → ℂ := fun x u ↦
      (u : ℂ) ^ (2 / (m : ℂ) - 1) • (ContinuousLinearMap.mul ℂ ℂ (f (x * u)) (g u))
    have hF_eq : MeasureTheory.mellinCorr (ContinuousLinearMap.mul ℂ ℂ) (2 / (m : ℂ)) f g =
        fun x ↦ ∫ u in Set.Ioi (0 : ℝ), F x u := by ext x; rw [MeasureTheory.mellinCorr_def]
    rw [hF_eq]
    have hdom_mc : MellinConvergent (fun u : ℝ ↦ f ((w / 2) * u)) (2 / (m : ℂ)) :=
      (MellinConvergent.comp_mul_left (half_pos hw)).mpr
        (hasMellin_exp_neg_rpow_root hm (s := 2 / (m : ℂ)) (by rw [h2m_re]; positivity)).1
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun u ↦ ‖(u : ℂ) ^ (2 / (m : ℂ) - 1) • f ((w / 2) * u)‖) ?_ ?_ hdom_mc.norm ?_
    · refine Filter.Eventually.of_forall fun x ↦
        ContinuousOn.aestronglyMeasurable (fun u (hu0 : 0 < u) ↦ ?_) measurableSet_Ioi
      have h1 : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (2 / (m : ℂ) - 1)) u :=
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne')
      have h2 : ContinuousAt (fun u : ℝ ↦ f (x * u)) u :=
        (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.comp
          ((continuousAt_const.mul ((Real.continuous_rpow_const
            (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))).continuousAt.comp
            (continuousAt_const.mul continuousAt_id))).neg)
      have h3 : ContinuousAt g u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-(1 / (m : ℂ))))
          (f := fun t : ℝ ↦ (1 : ℂ) + (t : ℂ))
          (continuousAt_cpow_const (Or.inl (by simp; linarith)))
          (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
      exact (h1.smul (h2.mul h3)).continuousWithinAt
    · filter_upwards [eventually_gt_nhds (half_lt_self hw)] with x hx
      refine (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun u (hu0 : 0 < u) ↦ ?_)
      have h1u : (0 : ℝ) < 1 + u := by linarith
      simp only [F, ContinuousLinearMap.mul_apply', smul_eq_mul, norm_mul]
      have hg_le : ‖g u‖ ≤ 1 := by
        have hg_eq : g u = (((1 + u) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) := by
          dsimp only [g]
          rw [show -(1 / (m : ℂ)) = ((-(1 / (m : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow h1u.le]
        rw [hg_eq, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1u.le _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          (by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity])
      have hf_le : ‖f (x * u)‖ ≤ ‖f (w / 2 * u)‖ := by
        simp only [f, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hm_pos.le))
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right hx.le hu0.le) (by positivity)
      calc ‖(u : ℂ) ^ (2 / (m : ℂ) - 1)‖ * (‖f (x * u)‖ * ‖g u‖)
          ≤ ‖(u : ℂ) ^ (2 / (m : ℂ) - 1)‖ * (‖f (w / 2 * u)‖ * 1) := by gcongr
        _ = ‖(u : ℂ) ^ (2 / (m : ℂ) - 1)‖ * ‖f (w / 2 * u)‖ := by rw [mul_one]
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u _ ↦ ?_)
      simp only [F, ContinuousLinearMap.mul_apply', smul_eq_mul]
      exact continuousAt_const.mul
        (((Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.comp
          ((continuousAt_const.mul ((Real.continuous_rpow_const
            (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))).continuousAt.comp
            (continuousAt_id.mul continuousAt_const))).neg)).mul continuousAt_const)
  have hH_val : H w = ((c₀ * ∫ u in Set.Ioi (0 : ℝ), betaExpIntegrand m w u : ℝ) : ℂ) := by
    have hmc_eq : MeasureTheory.mellinCorr (ContinuousLinearMap.mul ℂ ℂ) (2 / (m : ℂ)) f g w =
        ((∫ u in Set.Ioi (0 : ℝ), betaExpIntegrand m w u : ℝ) : ℂ) := by
      rw [MeasureTheory.mellinCorr_def, ← Complex.integral_ofReal_set]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
        (betaExpIntegrand_eq_mellinCorr_integrand hw hu).symm
    simp only [H, hmc_eq, Complex.ofReal_mul]
  have hconv0 : MellinConvergent H σ := by
    simpa using (hH_mellin 0).1
  have hvi_K : Complex.VerticalIntegrable (betaExpKernel m) σ :=
    verticalIntegrable_betaExpKernel hm hσ_gt hσ_lt
  have hvi_H : Complex.VerticalIntegrable (mellin H) σ :=
    hvi_K.congr (Filter.Eventually.of_forall fun t ↦ (hH_mellin t).2.symm)
  have hinv_eq : mellinInv σ (betaExpKernel m) w = mellinInv σ (mellin H) w := by
    dsimp only [mellinInv]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [(hH_mellin t).2]
  rw [meijerG_betaExp_eq_mellinInv, hinv_eq, mellinInv_mellin_eq σ H hw hconv0 hvi_H hcont_H]
  exact hH_val

/-- Strict positivity of the real part of the Mellin–Barnes exponential-beta Meijer $G$-function
for all $m \ge 1$, $-2/m < c < -1/m$, and $w > 0$. -/
theorem meijerG_beta_exp_integral_re_pos {m : ℕ} (hm : 1 ≤ m) {c w : ℝ}
    (hc_gt : -(2 / (m : ℝ)) < c) (hc_lt : c < -(1 / (m : ℝ))) (hw : 0 < w) :
    0 < (Complex.meijerG 1 (m + 1) (m + 1) 1 ![1 - 2 / (m : ℂ)]
      (Fin.cons (-1 / (m : ℂ)) (fun k : Fin m ↦ (k : ℂ) / (m : ℂ))) c (w : ℂ)).re := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hf_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < betaExpIntegrand m w u :=
    fun u (hu : 0 < u) ↦ mul_pos
      (div_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos (by linarith) _))
      (Real.exp_pos _)
  have hint_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), betaExpIntegrand m w u := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (Real.integrableOn_rpow_div_one_add_mul_exp_neg_rpow hm hw)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hf_pos u hu).le
    · change 0 < volume (Function.support (betaExpIntegrand m w) ∩ Set.Ioi (0 : ℝ))
      rw [show Function.support (betaExpIntegrand m w) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) from
          Set.ext fun u ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos u h).ne', h⟩⟩, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  rw [meijerG_beta_exp_integral hm hc_gt hc_lt hw, Complex.ofReal_re]
  exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by positivity))) (Real.sqrt_pos.mpr hm_pos)) hint_pos

/-- Concrete specialization of `Complex.meijerG_beta_exp_integral` at $m = 1$:
$G^{2,1}_{1,2}(w \mid -1 ; -1, 0) = \int_0^\infty \frac{u}{u + 1} e^{-w u}\,\mathrm{d}u$ for all
$-2 < c < -1$ and $w > 0$. -/
theorem meijerG_beta_exp_integral_one {c w : ℝ} (hc_gt : -2 < c) (hc_lt : c < -1) (hw : 0 < w) :
    Complex.meijerG 1 2 2 1 ![-1] ![-1, 0] c (w : ℂ) =
      (∫ u in Set.Ioi (0 : ℝ), (u / (u + 1)) * Real.exp (-(w * u)) : ℝ) := by
  have h := meijerG_beta_exp_integral (m := 1) le_rfl (by simpa using hc_gt)
    (by simpa using hc_lt) hw
  have ha : (![1 - 2 / ((1 : ℕ) : ℂ)] : Fin 1 → ℂ) = ![-1] := by
    ext j; fin_cases j; simp; norm_num
  have hb : (Fin.cons (-1 / ((1 : ℕ) : ℂ)) (fun k : Fin 1 ↦ (k : ℂ) / ((1 : ℕ) : ℂ))) =
      ![-1, 0] := by
    ext k; fin_cases k <;> simp
  rw [ha, hb] at h
  simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, Real.Gamma_one,
    mul_one, one_mul, Real.sqrt_one, div_one, Real.rpow_one] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  norm_num

end Complex
