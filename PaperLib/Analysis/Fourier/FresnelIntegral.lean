module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Improper One-Dimensional and Multidimensional Fresnel Integrals

This module proves improper Riemann–Lebesgue convergence for one-dimensional and multidimensional
oscillatory quadratic Fresnel integrals under standard Lean axioms:

* `MeasureTheory.tendsto_intervalIntegral_cexp_I_mul_sq`: for $\lambda > 0$,
  $\lim_{R \to +\infty} \int_{-R}^R e^{i \lambda x^2}\,\mathrm{d}x =
  e^{i \pi / 4} \sqrt{\pi / \lambda}$, proved via Abel–Gaussian damping and integration by parts on
  $[R, M]$.
* `MeasureTheory.tendsto_setIntegral_cexp_I_mul_quadratic_of_orthonormalBasis` and
  `MeasureTheory.tendsto_setIntegral_cexp_I_mul_quadratic`: for a real positive definite
  $m \times m$ matrix $A$ and any orthonormal eigenbasis $\{v_1, \dots, v_m\}$ of $A$ in
  $\mathbb{R}^m$, along the principal-axis cubes
  $S(R) = \{x \in \mathbb{R}^m : \forall j,\, |\langle x, v_j\rangle| \le R\}$,
  $\lim_{R \to +\infty} \int_{S(R)} e^{i \langle x, A x\rangle}\,\mathrm{d}x =
  e^{i \pi m / 4} \sqrt{\pi^m / \det A}$.
* `MeasureTheory.fresnel_phase_sharpness_witness`: non-vacuity and phase sharpness at $m = 1$,
  $A = 1$, distinguishing $e^{i \pi / 4} \sqrt{\pi}$ from $e^{i / 4} \sqrt{\pi}$.

## References

* Nicola Garofalo, Alessandra Lunardi, *Schrödinger semigroups and the Hörmander hypoellipticity
  condition*, arXiv:2406.04441 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology intervalIntegral
open scoped InnerProductSpace Matrix ComplexOrder

namespace MeasureTheory

private lemma tendsto_finset_prod {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma dotProduct_mulVec_orthonormalBasis {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (B : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ)
    (hB : ∀ j : Fin m, B.mulVec (b j).ofLp = (μ j) • (b j).ofLp)
    (x : EuclideanSpace ℝ (Fin m)) :
    star x.ofLp ⬝ᵥ B.mulVec x.ofLp = ∑ j : Fin m, μ j * ⟪x, b j⟫_ℝ ^ 2 := by
  have hx_eq : x = ∑ j : Fin m, ⟪x, b j⟫_ℝ • b j := by
    apply b.repr.injective; ext j; simp [b.repr_apply_apply, real_inner_comm, Pi.single_apply]
  have hmul : B.mulVec x.ofLp = ∑ j : Fin m, (⟪x, b j⟫_ℝ * μ j) • (b j).ofLp := by
    nth_rw 1 [hx_eq]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hB, mul_smul]
  rw [hmul]; nth_rw 1 [hx_eq]; rw [WithLp.ofLp_sum, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [WithLp.ofLp_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow]; simp only [smul_eq_mul]; ring
  · intro j _ hji
    rw [WithLp.ofLp_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      b.orthonormal.inner_eq_zero hji.symm]; simp only [smul_eq_mul, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma cpow_half_pi_div_neg_I :
    ((Real.pi : ℂ) / -Complex.I) ^ (1 / 2 : ℂ) =
      Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ) := by
  have hdiv : (Real.pi : ℂ) / -Complex.I = (Real.pi : ℂ) * Complex.I := by
    rw [div_neg, div_I]; ring
  rw [hdiv, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)]
  have hlog : Complex.log ((Real.pi : ℂ) * Complex.I) =
      (Real.log Real.pi : ℂ) + Complex.I * (Real.pi / 2) := by
    rw [Complex.log_mul (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero,
      Complex.ofReal_log Real.pi_pos.le, Complex.log_I]
    · ring
    · simp only [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Complex.arg_I, zero_add]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hlog, add_mul, Complex.exp_add, mul_comm]
  congr 1
  · congr 1; ring
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1; push_cast; ring

private lemma tendsto_cpow_half_pi_div_sub_I :
    Tendsto (fun eps : ℝ ↦ ((Real.pi : ℂ) / ((eps : ℂ) - Complex.I)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ))) := by
  rw [← cpow_half_pi_div_neg_I]
  have hcont : ContinuousAt (fun z : ℂ ↦ ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ)) (-Complex.I) := by
    refine (continuousAt_cpow_const (Or.inr ?_)).comp
      (continuousAt_const.div continuousAt_id (neg_ne_zero.mpr I_ne_zero))
    simp [div_neg, div_I, Real.pi_ne_zero]
  have heps : Tendsto (fun eps : ℝ ↦ (eps : ℂ) - Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I)) := by
    have h0 : Tendsto (fun eps : ℝ ↦ (eps : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.sub (tendsto_const_nhds (x := Complex.I))
  exact hcont.tendsto.comp heps

private lemma norm_integral_cexp_damped_tail_le {eps R M : ℝ}
    (heps : 0 < eps) (hR : 1 ≤ R) (hRM : R ≤ M) :
    ‖∫ x in R..M, Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)‖ ≤
      3 / (2 * R) + (Real.pi * eps).sqrt / 2 := by
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-(eps * x ^ 2 : ℝ)) / (2 * Complex.I * (x : ℂ))
  let u' : ℝ → ℂ := fun x ↦
    -(eps : ℂ) / Complex.I * Complex.exp (-(eps * x ^ 2 : ℝ)) -
      Complex.exp (-(eps * x ^ 2 : ℝ)) / (2 * Complex.I * (x : ℂ) ^ 2)
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ) ^ 2)
  let v' : ℝ → ℂ := fun x ↦ 2 * Complex.I * (x : ℂ) * Complex.exp (Complex.I * (x : ℂ) ^ 2)
  have hu : ∀ x ∈ uIcc R M, HasDerivAt u (u' x) x := by
    intro x hx
    rw [uIcc_of_le hRM] at hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hx.1])
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(eps * t ^ 2 : ℝ)))
        (Complex.exp (-(eps * x ^ 2 : ℝ)) * ((-(eps * (2 * x)) : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(eps * t ^ 2)) (-(eps * (2 * x))) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact (hp.const_mul eps).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ -((eps * t ^ 2 : ℝ) : ℂ))
          ((-(eps * (2 * x)) : ℝ) : ℂ) x := by simpa using h1.ofReal_comp
      exact (Complex.hasDerivAt_exp _).comp x h2
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * Complex.I * (t : ℂ)) (2 * Complex.I * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul (2 * Complex.I)
    convert hexp.div hden (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hx0) using 1
    dsimp only [u']
    push_cast
    field_simp [hx0, I_ne_zero]
  have hv : ∀ x ∈ uIcc R M, HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) ((2 : ℂ) * (x : ℂ)) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      simpa using hp.ofReal_comp
    convert (Complex.hasDerivAt_exp _).comp x (h1.const_mul Complex.I) using 1
    · rfl
    · ring
  have hu'_cont : ContinuousOn u' (uIcc R M) := by
    rw [uIcc_of_le hRM]
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hx.1])
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero 2 hx0)
  have hv'_cont : ContinuousOn v' (uIcc R M) := by dsimp only [v']; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
  have heq_int : (∫ x in R..M, Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)) =
      ∫ x in R..M, u x * v' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hRM] at hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hx.1])
    have hden0 : 2 * Complex.I * (x : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hx0
    dsimp only [u, v']
    calc Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)
        = Complex.exp (-(eps * x ^ 2 : ℝ)) * Complex.exp (Complex.I * (x : ℂ) ^ 2) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = (Complex.exp (-(eps * x ^ 2 : ℝ)) / (2 * Complex.I * (x : ℂ))) *
            (2 * Complex.I * (x : ℂ) * Complex.exp (Complex.I * (x : ℂ) ^ 2)) := by
          field_simp [hden0]
  rw [heq_int, hibp]
  have hI_re : ∀ t : ℝ, (Complex.I * (t : ℂ) ^ 2).re = 0 := fun t ↦ by simp [sq, mul_re]
  have huM : ‖u M * v M‖ ≤ 1 / (2 * R) := by
    dsimp only [u, v]
    rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp, hI_re, Real.exp_zero, mul_one,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hM_pos]
    have hexp_le : Real.exp (-(eps * M ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc Real.exp (-(eps * M ^ 2)) / (2 * M) ≤ 1 / (2 * M) := by gcongr
      _ ≤ 1 / (2 * R) := by gcongr
  have huR : ‖u R * v R‖ ≤ 1 / (2 * R) := by
    dsimp only [u, v]
    rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp, hI_re, Real.exp_zero, mul_one,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR_pos, Complex.neg_re, Complex.ofReal_re]
    have hexp_le : Real.exp (-(eps * R ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    gcongr
  have hint_bound : ‖∫ x in R..M, u' x * v x‖ ≤ (Real.pi * eps).sqrt / 2 + 1 / (2 * R) := by
    have h1 : ‖∫ x in R..M, u' x * v x‖ ≤
        ∫ x in R..M, (eps * Real.exp (-eps * x ^ 2) + 1 / (2 * x ^ 2)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hRM ?_ ?_
      · filter_upwards with x hx
        have hx_pos : 0 < x := by linarith [hx.1]
        dsimp only [u', v]
        rw [norm_mul, Complex.norm_exp, hI_re, Real.exp_zero, mul_one]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos heps, Complex.norm_I, div_one, Complex.norm_exp, Complex.neg_re,
            Complex.ofReal_re, neg_mul]
        · rw [norm_div, Complex.norm_exp, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
            norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos, mul_one,
            Complex.neg_re, Complex.ofReal_re]
          have hexp_le : Real.exp (-(eps * x ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          exact div_le_div_of_nonneg_right hexp_le (by positivity)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hRM]
        refine ContinuousOn.add (by fun_prop) (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
        intro x hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        positivity
    refine h1.trans ?_
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hRM]
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_
        have hx0 : x ≠ 0 := by linarith [hx.1]
        positivity))]
    refine add_le_add ?_ ?_
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hRM]
      have h_le_Ioi : (∫ x in Ioc R M, Real.exp (-eps * x ^ 2)) ≤
          ∫ x in Ioi (0 : ℝ), Real.exp (-eps * x ^ 2) := by
        refine setIntegral_mono_set (integrable_exp_neg_mul_sq heps).integrableOn
          (ae_of_all _ fun x ↦ (Real.exp_pos _).le) ?_
        exact Eventually.of_forall fun x hx ↦ hx.1.trans' hR_pos
      calc eps * (∫ x in Ioc R M, Real.exp (-eps * x ^ 2))
          ≤ eps * (∫ x in Ioi (0 : ℝ), Real.exp (-eps * x ^ 2)) := by gcongr
        _ = eps * ((Real.pi / eps).sqrt / 2) := by rw [integral_gaussian_Ioi]
        _ = (Real.pi * eps).sqrt / 2 := by
          rw [mul_div_assoc']
          congr 1
          calc eps * (Real.pi / eps).sqrt
              = (eps ^ 2).sqrt * (Real.pi / eps).sqrt := by rw [Real.sqrt_sq heps.le]
            _ = (eps ^ 2 * (Real.pi / eps)).sqrt := (Real.sqrt_mul (sq_nonneg eps) _).symm
            _ = (Real.pi * eps).sqrt := by congr 1; field_simp [heps.ne']
    · have hderiv : ∀ x ∈ uIcc R M,
          HasDerivAt (fun t : ℝ ↦ -(1 / (2 * t))) (1 / (2 * x ^ 2)) x := by
        intro x hx
        rw [uIcc_of_le hRM] at hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul 2
        convert (h2x.inv (mul_ne_zero two_ne_zero hx0)).neg using 1
        · ext t; simp [one_div]
        · field_simp [hx0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hRM]
          refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_
          have hx0 : x ≠ 0 := by linarith [hx.1]
          positivity))]
      have hM_nonneg : 0 ≤ 1 / (2 * M) := by positivity
      linarith
  calc ‖u M * v M - u R * v R - ∫ x in R..M, u' x * v x‖
      ≤ ‖u M * v M - u R * v R‖ + ‖∫ x in R..M, u' x * v x‖ := norm_sub_le _ _
    _ ≤ ‖u M * v M‖ + ‖u R * v R‖ + ‖∫ x in R..M, u' x * v x‖ := by
      gcongr; exact norm_sub_le _ _
    _ ≤ 1 / (2 * R) + 1 / (2 * R) + ((Real.pi * eps).sqrt / 2 + 1 / (2 * R)) := by gcongr
    _ = 3 / (2 * R) + (Real.pi * eps).sqrt / 2 := by ring

private lemma norm_sub_fresnel_unit_le {eps R : ℝ} (heps : 0 < eps) (hR : 1 ≤ R) :
    ‖((Real.pi : ℂ) / ((eps : ℂ) - Complex.I)) ^ (1 / 2 : ℂ) -
        ∫ x in (-R)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2)‖ ≤
      2 * (eps * R ^ 3 / 3 + 3 / (2 * R) + (Real.pi * eps).sqrt / 2) := by
  have hR_pos : 0 < R := by linarith
  have hb_re : 0 < ((eps : ℂ) - Complex.I).re := by simp [heps]
  have hint_full : Integrable (fun x : ℝ ↦ Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq hb_re
  have h_half_gauss :
      ((Real.pi : ℂ) / ((eps : ℂ) - Complex.I)) ^ (1 / 2 : ℂ) =
        2 * ∫ x in Ioi (0 : ℝ), Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2) := by
    rw [integral_gaussian_complex_Ioi hb_re]
    ring
  have h_symm_fresnel :
      (∫ x in (-R)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2)) =
        2 * ∫ x in (0 : ℝ)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2) := by
    have heven : (∫ x in (-R)..(0 : ℝ), Complex.exp (Complex.I * (x : ℂ) ^ 2)) =
        ∫ x in (0 : ℝ)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2) := by
      rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) (-R) 0)
      (Continuous.intervalIntegrable (by fun_prop) 0 R), heven, two_mul]
  rw [h_half_gauss, h_symm_fresnel, ← mul_sub, norm_mul, Complex.norm_ofNat]
  gcongr
  have hsplit : (∫ x in Ioi (0 : ℝ), Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)) =
      (∫ x in Ioc (0 : ℝ) R, Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)) +
        ∫ x in Ioi R, Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_full.integrableOn hint_full.integrableOn]
  rw [hsplit, ← intervalIntegral.integral_of_le hR_pos.le, add_sub_right_comm,
    ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 R)
      (Continuous.intervalIntegrable (by fun_prop) 0 R), add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hbound : ‖∫ x in (0 : ℝ)..R,
        (Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2) -
          Complex.exp (Complex.I * (x : ℂ) ^ 2))‖ ≤ ∫ x in (0 : ℝ)..R, eps * x ^ 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hR_pos.le ?_
        (Continuous.intervalIntegrable (by fun_prop) 0 R)
      filter_upwards with x _
      have hdiff : Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2) -
          Complex.exp (Complex.I * (x : ℂ) ^ 2) =
          Complex.exp (Complex.I * (x : ℂ) ^ 2) *
            ((Real.exp (-(eps * x ^ 2)) - 1 : ℝ) : ℂ) := by
        rw [ofReal_sub, ofReal_one, ofReal_exp, mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_exp, show (Complex.I * (x : ℂ) ^ 2).re = 0 by
        simp [sq, mul_re], Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))),
        neg_sub]
      have h1 : 1 - eps * x ^ 2 ≤ Real.exp (-(eps * x ^ 2)) := by
        linarith [Real.add_one_le_exp (-(eps * x ^ 2))]
      linarith
    refine hbound.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
    have hpow : (∫ x in (0 : ℝ)..R, x ^ 2) = R ^ 3 / 3 := by
      simp [integral_pow]; norm_num
    rw [hpow]; ring_nf
  · have ht : Tendsto (fun M : ℝ ↦
        ‖∫ x in R..M, Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)‖)
        atTop (𝓝 ‖∫ x in Ioi R, Complex.exp (-((eps : ℂ) - Complex.I) * (x : ℂ) ^ 2)‖) :=
      (intervalIntegral_tendsto_integral_Ioi R hint_full.integrableOn tendsto_id).norm
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop R] with M hRM
    exact norm_integral_cexp_damped_tail_le heps hR hRM

private lemma tendsto_intervalIntegral_cexp_I_mul_sq_one :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2))
      atTop (𝓝 (Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ))) := by
  let g : ℝ → ℂ := fun R ↦ ((Real.pi : ℂ) / (((R ^ (-4 : ℝ) : ℝ) : ℂ) - Complex.I)) ^ (1 / 2 : ℂ)
  have hg : Tendsto g atTop (𝓝 (Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ))) := by
    refine tendsto_cpow_half_pi_div_sub_I.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4), ?_⟩)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using Real.rpow_pos_of_pos hR _
  have hdiff : Tendsto (fun R : ℝ ↦ ‖g R -
      ∫ x in (-R)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2)‖) atTop (𝓝 0) := by
    let bound : ℝ → ℝ := fun R ↦ if 1 ≤ R then 2 * R⁻¹ / 3 + 3 * R⁻¹ + Real.pi.sqrt * (R ^ 2)⁻¹
      else ‖g R - ∫ x in (-R)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2)‖
    refine squeeze_zero (g := bound) (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) ?_
    · dsimp only [bound]
      split_ifs with hR
      · have hR_pos : 0 < R := by linarith
        refine (norm_sub_fresnel_unit_le (Real.rpow_pos_of_pos hR_pos _) hR).trans_eq ?_
        have h1 : R ^ (-4 : ℝ) * R ^ 3 = R⁻¹ := by
          rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR_pos,
            show (-4 : ℝ) + (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        have h2 : (Real.pi * R ^ (-4 : ℝ)).sqrt = Real.pi.sqrt * (R ^ 2)⁻¹ := by
          rw [Real.sqrt_mul Real.pi_pos.le, show (-4 : ℝ) = (-2 : ℝ) * 2 by norm_num,
            Real.rpow_mul hR_pos.le, Real.rpow_two,
            Real.sqrt_sq (Real.rpow_nonneg hR_pos.le (-2 : ℝ)),
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le,
            Real.rpow_natCast]
        rw [h1, h2]; ring
      · exact le_rfl
    · have ht1 : Tendsto (fun R : ℝ ↦ 2 * R⁻¹ / 3) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.const_mul (2 : ℝ)).div_const 3
      have ht2 : Tendsto (fun R : ℝ ↦ 3 * R⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (3 : ℝ)
      have ht3 : Tendsto (fun R : ℝ ↦ Real.pi.sqrt * (R ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul
            Real.pi.sqrt
      have ht_sum : Tendsto (fun R : ℝ ↦ 2 * R⁻¹ / 3 + 3 * R⁻¹ + Real.pi.sqrt * (R ^ 2)⁻¹)
          atTop (𝓝 0) := by simpa using (ht1.add ht2).add ht3
      refine ht_sum.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      simp [bound, hR]
  simpa using hg.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff)

/-- One-dimensional improper Fresnel integral: for `0 < lam`,
`∫ x in (-R)..R, exp (I * (lam * x ^ 2))` converges as `R → +∞` to
`exp (I * (π / 4)) * √(π / lam)`. -/
theorem tendsto_intervalIntegral_cexp_I_mul_sq {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * x ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.pi / lam).sqrt : ℂ))) := by
  let s : ℝ := lam.sqrt
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam
  have hchange : ∀ R : ℝ,
      (∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * x ^ 2 : ℝ) : ℂ))) =
        ((s⁻¹ : ℝ) : ℂ) * ∫ u in (-(s * R))..(s * R), Complex.exp (Complex.I * (u : ℂ) ^ 2) := by
    intro R
    have hcomp : (∫ x in (-R)..R, Complex.exp (Complex.I * ((s * x : ℝ) : ℂ) ^ 2)) =
        ((s⁻¹ : ℝ) : ℂ) * ∫ u in (-(s * R))..(s * R), Complex.exp (Complex.I * (u : ℂ) ^ 2) := by
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) ^ 2)) hs_pos.ne' (a := -R) (b := R)
      rwa [Complex.real_smul, mul_neg] at h1
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 2; push_cast
    have hs_sq : (s : ℂ) ^ 2 = (lam : ℂ) := by exact_mod_cast Real.sq_sqrt hlam.le
    calc (lam : ℂ) * (x : ℂ) ^ 2 = (s : ℂ) ^ 2 * (x : ℂ) ^ 2 := by rw [hs_sq]
      _ = ((s : ℂ) * (x : ℂ)) ^ 2 := by ring
  simp_rw [hchange]
  have hlim : Tendsto (fun R : ℝ ↦
      ((s⁻¹ : ℝ) : ℂ) * ∫ u in (-(s * R))..(s * R), Complex.exp (Complex.I * (u : ℂ) ^ 2))
      atTop (𝓝 (((s⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ)))) :=
    (tendsto_intervalIntegral_cexp_I_mul_sq_one.comp
      (tendsto_id.const_mul_atTop hs_pos)).const_mul _
  convert hlim using 2
  rw [← mul_assoc, mul_comm ((s⁻¹ : ℝ) : ℂ), mul_assoc]
  congr 1
  rw [← ofReal_mul, mul_comm, Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv]

/-- Multidimensional improper Fresnel integral along the principal-axis cubes of any orthonormal
eigenbasis `b` of a real positive definite matrix `A`:
`∫ x in {x | ∀ j, |⟪x, b j⟫_ℝ| ≤ R}, exp (I * ⟪x, A x⟫)` converges as `R → +∞` to
`exp (I * (π * m / 4)) * √(π ^ m / A.det)`. -/
theorem tendsto_setIntegral_cexp_I_mul_quadratic_of_orthonormalBasis {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (lam : Fin m → ℝ) (hA_eig : ∀ j : Fin m, A.mulVec (b j).ofLp = (lam j) • (b j).ofLp) :
    Tendsto (fun R : ℝ ↦
      ∫ x in {x : EuclideanSpace ℝ (Fin m) | ∀ j, |⟪x, b j⟫_ℝ| ≤ R},
        Complex.exp (Complex.I * ((star x.ofLp ⬝ᵥ A.mulVec x.ofLp : ℝ) : ℂ)))
      atTop
      (𝓝 (Complex.exp (Complex.I * (Real.pi * m / 4)) * ((Real.pi ^ m / A.det).sqrt : ℂ))) := by
  have hlam_pos : ∀ j : Fin m, 0 < lam j := fun j ↦ by
    have hbj_ne : (b j).ofLp ≠ 0 := by
      intro h0
      have hb1 : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
      have hb0 : b j = 0 := by ext i; exact congrFun h0 i
      rw [hb0, norm_zero] at hb1; exact zero_ne_one hb1
    have hpos := hA.dotProduct_mulVec_pos hbj_ne
    rw [hA_eig j, dotProduct_smul, smul_eq_mul, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow, mul_one] at hpos
    exact hpos
  have hdet_eq : A.det = ∏ j : Fin m, lam j := by
    let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
    have hPtP : Pᵀ * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      have hinner : ∑ k : Fin m, (b i).ofLp k * (b j).ofLp k = ⟪b i, b j⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [mul_comm]
      rw [hinner]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
        simp
      · rw [b.orthonormal.inner_eq_zero hij]
        simp [hij]
    have hPdet_ne : P.det ≠ 0 := by
      intro h0
      have h1 : (Pᵀ * P).det = 1 := by rw [hPtP, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hAP : A * P = P * Matrix.diagonal lam := by
      ext i j
      have hij := congrFun (hA_eig j) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hij
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      simp only [P, Matrix.of_apply]
      rw [hij, mul_comm]
    have hdet_mul := congrArg Matrix.det hAP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm A.det P.det] at hdet_mul
    exact mul_left_cancel₀ hPdet_ne hdet_mul
  let φ : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
    b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hφ_mp : MeasurePreserving φ volume volume :=
    b.repr.measurePreserving.trans (PiLp.volume_preserving_toLp (Fin m)).symm
  have hφ_apply : ∀ (x : EuclideanSpace ℝ (Fin m)) (j : Fin m), φ x j = ⟪x, b j⟫_ℝ := by
    intro x j; simp [φ, b.repr_apply_apply, real_inner_comm]
  have hφ_symm_quad : ∀ y : Fin m → ℝ,
      star (φ.symm y).ofLp ⬝ᵥ A.mulVec (φ.symm y).ofLp = ∑ j : Fin m, lam j * (y j) ^ 2 := by
    intro y
    rw [dotProduct_mulVec_orthonormalBasis b A lam hA_eig]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : φ (φ.symm y) j = y j := congr_fun (φ.apply_symm_apply y) j
    rw [hφ_apply] at h1; rw [h1]
  have hint_eq : ∀ {R : ℝ}, 0 ≤ R →
      (∫ x in {x : EuclideanSpace ℝ (Fin m) | ∀ j, |⟪x, b j⟫_ℝ| ≤ R},
        Complex.exp (Complex.I * ((star x.ofLp ⬝ᵥ A.mulVec x.ofLp : ℝ) : ℂ))) =
        ∏ j : Fin m, ∫ t in (-R)..R, Complex.exp (Complex.I * ((lam j * t ^ 2 : ℝ) : ℂ)) := by
    intro R hR0
    let S : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ j, |⟪x, b j⟫_ℝ| ≤ R}
    let Q : Set (Fin m → ℝ) := Set.pi univ (fun _ ↦ Set.Icc (-R) R)
    have hpre : φ ⁻¹' Q = S := by
      ext x
      simp only [Set.mem_preimage, Q, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left,
        S, Set.mem_ofPred_eq, abs_le, hφ_apply]
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hS_meas : MeasurableSet S := hpre ▸ φ.measurable hQ_meas
    rw [← integral_indicator hS_meas]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin m) ↦
        S.indicator
          (fun z ↦ Complex.exp (Complex.I * ((star z.ofLp ⬝ᵥ A.mulVec z.ofLp : ℝ) : ℂ))) x) =
        fun x ↦ Q.indicator (fun z ↦
          Complex.exp (Complex.I * ((star (φ.symm z).ofLp ⬝ᵥ A.mulVec (φ.symm z).ofLp : ℝ) : ℂ)))
          (φ x) := by
      ext x
      by_cases hx : x ∈ S
      · have hxQ : φ x ∈ Q := by rwa [← hpre] at hx
        simp [hx, hxQ]
      · have hxQ : φ x ∉ Q := by rwa [← hpre] at hx
        simp [hx, hxQ]
    rw [hcongr, hφ_mp.integral_comp'
      (fun y : Fin m → ℝ ↦ Q.indicator (fun z ↦
        Complex.exp (Complex.I * ((star (φ.symm z).ofLp ⬝ᵥ A.mulVec (φ.symm z).ofLp : ℝ) : ℂ))) y)]
    have hprod_fn : ∀ y : Fin m → ℝ,
        Q.indicator (fun z ↦ Complex.exp (Complex.I * ((∑ j, lam j * (z j) ^ 2 : ℝ) : ℂ))) y =
          ∏ j : Fin m, (Set.Icc (-R) R).indicator
            (fun t : ℝ ↦ Complex.exp (Complex.I * ((lam j * t ^ 2 : ℝ) : ℂ))) (y j) := by
      intro y
      by_cases hy : y ∈ Q
      · have hyj : ∀ j, y j ∈ Set.Icc (-R) R := fun j ↦ hy j trivial
        simp only [hy, indicator_of_mem, hyj, ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      · simp only [Q, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
        obtain ⟨j₀, hj₀⟩ := hy
        have hyQ : y ∉ Q := fun h ↦ hj₀ (h j₀ trivial)
        rw [indicator_of_notMem hyQ, Finset.prod_eq_zero (Finset.mem_univ j₀)
          (indicator_of_notMem hj₀ _)]
    simp_rw [hφ_symm_quad, hprod_fn]
    rw [integral_fintype_prod_volume_eq_prod]
    simp_rw [integral_indicator measurableSet_Icc]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hprod_lim : Tendsto (fun R : ℝ ↦
      ∏ j : Fin m, ∫ t in (-R)..R, Complex.exp (Complex.I * ((lam j * t ^ 2 : ℝ) : ℂ))) atTop
      (𝓝 (∏ j : Fin m,
        Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.pi / lam j).sqrt : ℂ))) :=
    tendsto_finset_prod Finset.univ fun j _ ↦
      tendsto_intervalIntegral_cexp_I_mul_sq (hlam_pos j)
  have hlim_eq : Tendsto (fun R : ℝ ↦
      ∏ j : Fin m, ∫ t in (-R)..R, Complex.exp (Complex.I * ((lam j * t ^ 2 : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (Complex.I * (Real.pi * m / 4)) * ((Real.pi ^ m / A.det).sqrt : ℂ))) := by
    convert hprod_lim using 2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_natCast_mul, ← Complex.ofReal_prod,
      ← Real.sqrt_prod _ fun j _ ↦ (div_pos Real.pi_pos (hlam_pos j)).le]
    congr 2
    · ring
    · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← hdet_eq]
  refine hlim_eq.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (hint_eq hR).symm

/-- Multidimensional improper Fresnel integral for a real positive definite matrix `A` along its
spectral orthonormal eigenbasis cubes `S(R) = {x | ∀ j, |⟪x, hA.1.eigenvectorBasis j⟫_ℝ| ≤ R}`:
`∫ x in S(R), exp (I * ⟪x, A x⟫)` converges as `R → +∞` to
`exp (I * (π * m / 4)) * √(π ^ m / A.det)`. -/
theorem tendsto_setIntegral_cexp_I_mul_quadratic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    Tendsto (fun R : ℝ ↦
      ∫ x in {x : EuclideanSpace ℝ (Fin m) | ∀ j, |⟪x, hA.1.eigenvectorBasis j⟫_ℝ| ≤ R},
        Complex.exp (Complex.I * ((star x.ofLp ⬝ᵥ A.mulVec x.ofLp : ℝ) : ℂ)))
      atTop
      (𝓝 (Complex.exp (Complex.I * (Real.pi * m / 4)) * ((Real.pi ^ m / A.det).sqrt : ℂ))) :=
  tendsto_setIntegral_cexp_I_mul_quadratic_of_orthonormalBasis hA
    hA.1.eigenvectorBasis hA.1.eigenvalues hA.1.mulVec_eigenvectorBasis

/-- Non-vacuity and phase sharpness witness for `tendsto_setIntegral_cexp_I_mul_quadratic` at
`m = 1` and `A = 1`, distinguishing `exp (I * (π / 4))` from `exp (I * (1 / 4))`. -/
theorem fresnel_phase_sharpness_witness :
    Complex.exp (Complex.I * (1 / 4)) * (Real.pi.sqrt : ℂ) ≠
      Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ) ∧
    ∃ h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef,
      Tendsto (fun R : ℝ ↦
        ∫ x in {x : EuclideanSpace ℝ (Fin 1) | ∀ j, |⟪x, h1.1.eigenvectorBasis j⟫_ℝ| ≤ R},
          Complex.exp (Complex.I *
            ((star x.ofLp ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x.ofLp : ℝ) : ℂ)))
        atTop (𝓝 (Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ))) := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨fun heq ↦ ?_, h1, by simpa using tendsto_setIntegral_cexp_I_mul_quadratic h1⟩
  have hsqrt0 : (Real.pi.sqrt : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_right_cancel₀ hsqrt0 heq)
  have hIm := congr_arg Complex.im hk
  simp only [mul_im, mul_re, I_re, I_im, add_im, one_mul, zero_mul, zero_add, ofReal_re, ofReal_im,
    div_ofNat_re, div_ofNat_im, one_re, one_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at hIm
  have hre : (1 : ℝ) / 4 = Real.pi / 4 + 2 * Real.pi * (k : ℝ) := by linarith
  have hpi : Real.pi * (1 + 8 * (k : ℝ)) = 1 := by linarith
  rcases le_or_gt (0 : ℤ) k with hk0 | hk0
  · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have : Real.pi * (1 + 8 * (k : ℝ)) ≥ 2 := by nlinarith [Real.two_le_pi]
    linarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    have : Real.pi * (1 + 8 * (k : ℝ)) < 0 := mul_neg_of_pos_of_neg Real.pi_pos (by linarith)
    linarith

end MeasureTheory
