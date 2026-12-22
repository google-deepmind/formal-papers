module

public import PaperLib.Probability.TreeHeatKernel.HelgasonFourier
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Plancherel Measure, Helgason–Fourier Inversion, and Unitary Equivalence on Regular Trees

Plancherel spectral measure `ProbabilityTheory.plancherelMeasure` on
$[0, \pi / \log q]$, orthogonality of real spherical functions
`ProbabilityTheory.sphericalFun`, boundary–spectral kernel `SimpleGraph.helgasonKernel`
and its $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ orthogonality, exact
Helgason–Fourier inversion for finitely supported and exponentially weighted $\ell^1$
functions, $L^1$-annihilator vanishing via Stone–Weierstrass and cylinder $\pi$-system
uniqueness, and the unitary Plancherel equivalence `SimpleGraph.helgasonEquiv` between
$\ell^2(V)$ and $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ on $(q + 1)$-regular
homogeneous trees ($q \ge 2$).

## Main declarations

* `ProbabilityTheory.plancherelMeasure`, `ProbabilityTheory.plancherelMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_plancherelMeasure`,
  `ProbabilityTheory.integral_plancherelMeasure_sphericalFun`.
* `SimpleGraph.helgasonKernel`, `SimpleGraph.helgasonKernel_def`,
  `SimpleGraph.measurable_helgasonKernel`, `SimpleGraph.norm_helgasonKernel_le`,
  `SimpleGraph.integrable_helgasonKernel_conj_mul`,
  `SimpleGraph.integral_helgasonKernel_conj_mul`.
* `SimpleGraph.helgasonTransform_inversion_of_finsupp`,
  `SimpleGraph.helgasonTransform_inversion_of_summable`,
  `SimpleGraph.eq_zero_ae_of_integral_helgasonKernel_eq_zero`.
* `SimpleGraph.helgasonKernelLp`, `SimpleGraph.orthonormal_helgasonKernelLp`,
  `SimpleGraph.orthogonal_span_helgasonKernelLp_eq_bot`,
  `SimpleGraph.helgasonHilbertBasis`, `SimpleGraph.helgasonEquiv`,
  `SimpleGraph.helgasonEquiv_single`, `SimpleGraph.helgasonEquiv_apply_ae_of_finsupp`,
  `SimpleGraph.helgasonEquiv_symm_apply`, `SimpleGraph.inner_helgasonEquiv`,
  `SimpleGraph.norm_helgasonEquiv`, `SimpleGraph.cubicTree_helgasonEquiv_witness`.

## Source correspondence

* Classical harmonic analysis on homogeneous trees:
  - A. Figà-Talamanca and C. Nebbia, *Harmonic Analysis and Representation Theory for Groups
    Acting on Homogeneous Trees*, London Math. Soc. Lecture Note Ser. 162, Cambridge Univ.
    Press, 1991, Chapter 3 (Plancherel measure, spherical inversion, and $L^2$
    Helgason–Fourier isometry).
  - M. G. Cowling, S. Meda, and A. G. Setti, *Estimates for functions of the Laplace operator
    on homogeneous trees*, Trans. Amer. Math. Soc. 352 (2000), 4271–4293 (spectral density
    normalization).
  - M. G. Cowling and A. G. Setti, *The range of the Helgason–Fourier transformation on
    homogeneous trees*, Bull. Austral. Math. Soc. 59 (1999), 237–246.

## References

* Shyam Swarup Mondal, *Boundedness and Nuclearity of pseudo-differential operators on
  Homogeneous Trees*, arXiv:2111.11685 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Real BigOperators Polynomial InnerProductSpace

namespace ProbabilityTheory

private lemma q_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)

private lemma one_lt_q {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)

private lemma log_q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log q := Real.log_pos (one_lt_q hq)

private lemma q_rpow_neg_nat {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (q : ℝ) ^ (-(k : ℝ)) = ((q : ℝ)⁻¹) ^ k := by
  rw [Real.rpow_neg (q_pos hq).le, Real.rpow_natCast, inv_pow]

private abbrev eI (α : ℝ) : ℂ := Complex.exp ((α : ℂ) * Complex.I)

private lemma eI_add (α β : ℝ) : eI α * eI β = eI (α + β) := by
  simp only [eI, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma eI_conj (α : ℝ) : starRingEnd ℂ (eI α) = eI (-α) := by
  simp only [eI, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

private def plancherelWeight (q : ℕ) (s : ℝ) : ℝ :=
  ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) * plancherelDensity q s

private lemma continuous_plancherelDensity {q : ℕ} (hq : 2 ≤ q) :
    Continuous (plancherelDensity q) := by
  have hden : ∀ s : ℝ, (q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * s * Real.log q) ≠ 0 := fun s ↦ by
    have hp := (plancherelDenom_pos hq (s * Real.log q)).ne'; rwa [← mul_assoc] at hp
  have heq : plancherelDensity q = fun s : ℝ ↦
      4 * (q + 1 : ℝ) ^ 2 * (Real.sin (s * Real.log q)) ^ 2 /
        ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * s * Real.log q)) :=
    funext (plancherelDensity_def q)
  rw [heq]; fun_prop (disch := assumption)

private lemma continuous_plancherelWeight {q : ℕ} (hq : 2 ≤ q) :
    Continuous (plancherelWeight q) :=
  continuous_const.mul (continuous_plancherelDensity hq)

private lemma plancherelWeight_nonneg {q : ℕ} (hq : 2 ≤ q) (s : ℝ) :
    0 ≤ plancherelWeight q s := by
  have hq0 := q_pos hq; have hlog := log_q_pos hq; have hpi := Real.pi_pos
  exact mul_nonneg (by positivity) (plancherelDensity_nonneg hq s)

/-- The Plancherel spectral measure on `ℝ` supported on `[0, π / log q]` for a `(q + 1)`-regular
homogeneous tree (`q ≥ 2`), with density `(q log q / (2 π (q + 1))) |c(λ)|^{-2}`. -/
def plancherelMeasure (q : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / Real.log q))).withDensity
    (fun s ↦ ENNReal.ofReal
      (((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) * plancherelDensity q s))

/-- Definitional unfolding of `ProbabilityTheory.plancherelMeasure`. -/
theorem plancherelMeasure_def (q : ℕ) :
    plancherelMeasure q =
      (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / Real.log q))).withDensity
        (fun s ↦ ENNReal.ofReal
          (((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) * plancherelDensity q s)) := by
  unfold plancherelMeasure; rfl

private lemma plancherelMeasure_eq_withDensity_nnreal {q : ℕ} (hq : 2 ≤ q) :
    plancherelMeasure q =
      (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / Real.log q))).withDensity
        (fun s ↦ ENNReal.ofNNReal ⟨plancherelWeight q s, plancherelWeight_nonneg hq s⟩) := by
  rw [plancherelMeasure_def]; congr 1; ext s
  exact ENNReal.ofReal_eq_coe_nnreal (plancherelWeight_nonneg hq s)

private lemma integral_plancherelMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℕ} (hq : 2 ≤ q) (g : ℝ → E) :
    ∫ s, g s ∂(plancherelMeasure q) =
      ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) •
        ∫ s in (0 : ℝ)..(Real.pi / Real.log q), (plancherelDensity q s) • g s := by
  let wNN : ℝ → ℝ≥0 := fun s ↦ ⟨plancherelWeight q s, plancherelWeight_nonneg hq s⟩
  have hwNN_meas : Measurable wNN := ((continuous_plancherelWeight hq).measurable).nnreal_mk
  have hb_nonneg : 0 ≤ Real.pi / Real.log q := div_nonneg Real.pi_pos.le (log_q_pos hq).le
  rw [plancherelMeasure_eq_withDensity_nnreal hq, integral_withDensity_eq_integral_smul hwNN_meas,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb_nonneg,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change plancherelWeight q s • g s =
    ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) • (plancherelDensity q s • g s)
  unfold plancherelWeight; rw [smul_smul]

private lemma fourier_kernel_hasSum {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ (q : ℝ) ^ (-(k : ℝ)) *
        (Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) - Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)))
      ((q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2) *
        sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q)) := by
  have hq0 := q_pos hq; have hlog := (log_q_pos hq).ne'; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  set rC : ℂ := (((q : ℝ)⁻¹ : ℝ) : ℂ); set z : ℂ := rC * eI (2 * θ)
  have hznorm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0),
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact inv_lt_one_of_one_lt₀ (one_lt_q hq)
  set w : ℂ := eI ((n : ℝ) * θ) - eI (((n + 2 : ℕ) : ℝ) * θ)
  have hre : HasSum (fun k : ℕ ↦ (w * z ^ k).re) (w * (1 - z)⁻¹).re :=
    Complex.reCLM.hasSum ((hasSum_geometric_of_norm_lt_one hznorm).mul_left w)
  have hterm : ∀ k : ℕ, (q : ℝ) ^ (-(k : ℝ)) * (Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) -
      Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)) = (w * z ^ k).re := fun k ↦ by
    have hzk : z ^ k = (((q : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * eI (((2 * k : ℕ) : ℝ) * θ) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]; congr 1
      · simp only [rC, ← Complex.ofReal_pow, q_rpow_neg_nat hq]
      · congr 1; push_cast; ring
    have hexpand : w * z ^ k = (((q : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) *
        (eI (((n + 2 * k : ℕ) : ℝ) * θ) - eI (((n + 2 * k + 2 : ℕ) : ℝ) * θ)) := by
      rw [hzk]; simp only [w, sub_mul, mul_left_comm _ ((((q : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ)), eI_add]
      congr 2 <;> congr 1 <;> push_cast <;> ring
    rw [hexpand, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have hrhs : (w * (1 - z)⁻¹).re = (q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2) *
        sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q) := by
    have hdiv : θ / Real.log q * Real.log q = θ := div_mul_cancel₀ θ hlog
    have hden_pos := plancherelDenom_pos hq θ
    have h1mz : Complex.normSq (1 - z) =
        ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * θ)) / (q : ℝ) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [z, rC, eI, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      field_simp [hq0.ne']; nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
    rw [Complex.inv_def, ← mul_assoc, mul_comm (w * starRingEnd ℂ (1 - z)),
      Complex.re_ofReal_mul, inv_mul_eq_div, h1mz]
    have hnum : (w * starRingEnd ℂ (1 - z)).re = 2 * Real.sin θ *
        (Real.sin (((n + 1 : ℕ) : ℝ) * θ) - (q : ℝ)⁻¹ * Real.sin (((n - 1 : ℤ) : ℝ) * θ)) := by
      have hprod : w * starRingEnd ℂ (1 - z) = (eI ((n : ℝ) * θ) - eI (((n + 2 : ℕ) : ℝ) * θ)) -
          rC * (eI (((n - 2 : ℤ) : ℝ) * θ) - eI ((n : ℝ) * θ)) := by
        simp only [z, rC, map_sub, map_one, map_mul, Complex.conj_ofReal, eI_conj, w]
        have h1 : eI ((n : ℝ) * θ) * eI (-(2 * θ)) = eI (((n - 2 : ℤ) : ℝ) * θ) := by
          rw [eI_add]; congr 1; push_cast; ring
        have h2 : eI (((n + 2 : ℕ) : ℝ) * θ) * eI (-(2 * θ)) = eI ((n : ℝ) * θ) := by
          rw [eI_add]; congr 1; push_cast; ring
        linear_combination -(((q : ℝ)⁻¹ : ℝ) : ℂ) * (h1 - h2)
      rw [hprod, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.sub_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
      have hcd : ∀ α : ℝ, Real.cos (α - θ) - Real.cos (α + θ) = 2 * Real.sin θ * Real.sin α :=
        fun α ↦ by linarith [Real.cos_sub α θ, Real.cos_add α θ]
      rw [show Real.cos ((n : ℝ) * θ) - Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
            2 * Real.sin θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) by
            rw [← hcd (((n + 1 : ℕ) : ℝ) * θ)]; congr 2 <;> push_cast <;> ring,
        show Real.cos (((n - 2 : ℤ) : ℝ) * θ) - Real.cos ((n : ℝ) * θ) =
            2 * Real.sin θ * Real.sin (((n - 1 : ℤ) : ℝ) * θ) by
            rw [← hcd (((n - 1 : ℤ) : ℝ) * θ)]; congr 2 <;> push_cast <;> ring]; ring
    rw [hnum, plancherelDensity_def,
      show 2 * (θ / Real.log q) * Real.log q = 2 * θ by rw [mul_assoc, hdiv], hdiv]
    by_cases hsin : Real.sin θ = 0
    · simp [hsin]
    · rw [sphericalFun_def, hdiv, ite_eq_right hsin,
        show ((n + 1 : ℕ) : ℝ) * (θ / Real.log q) * Real.log q = ((n + 1 : ℕ) : ℝ) * θ by
          rw [mul_assoc, hdiv],
        show ((n - 1 : ℤ) : ℝ) * (θ / Real.log q) * Real.log q = ((n - 1 : ℤ) : ℝ) * θ by
          rw [mul_assoc, hdiv]]
      have hpow : (q : ℝ) ^ ((n : ℝ) / 2) * (q : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hq0, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc _ = 1 * ((q : ℝ) / (2 * ((q : ℝ) + 1)) *
              (((q : ℝ) / ((q : ℝ) + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ -
                1 / ((q : ℝ) + 1) * Real.sin (((n - 1 : ℤ) : ℝ) * θ) / Real.sin θ) *
              (4 * ((q : ℝ) + 1) ^ 2 * Real.sin θ ^ 2 /
                ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * θ))))) := by
            field_simp [hq0.ne', hq1, hsin, hden_pos.ne']; ring
        _ = _ := by rw [← hpow]; ring
  rw [← hrhs]; exact hre.congr_fun hterm

private lemma integral_zero_pi_cos_nat_mul (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then Real.pi else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := Real.cos) (a := (0 : ℝ)) (b := Real.pi) (Nat.cast_ne_zero.mpr hm)
    rw [mul_zero, smul_eq_mul, integral_cos, Real.sin_nat_mul_pi, Real.sin_zero, sub_self,
      mul_zero] at hcomp
    exact hcomp

private lemma intervalIntegral_tsum_of_bound {a b : ℝ} (hab : a ≤ b) {F : ℕ → ℝ → ℝ}
    {M : ℕ → ℝ} (hcont : ∀ k, Continuous (F k))
    (hbound : ∀ k, ∀ x ∈ Set.Ioc a b, ‖F k x‖ ≤ M k) (hsum : Summable M) :
    (∫ x in a..b, ∑' k : ℕ, F k x) = ∑' k : ℕ, ∫ x in a..b, F k x := by
  rw [intervalIntegral.integral_of_le hab]; simp_rw [intervalIntegral.integral_of_le hab]
  refine (MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun k ↦ (hcont k).integrableOn_Ioc) ?_).symm
  refine (hsum.mul_left (b - a)).of_nonneg_of_le
    (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      (MeasureTheory.setIntegral_mono_on ((hcont k).norm.integrableOn_Ioc)
        (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc (hbound k)).trans_eq (by
          rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]))

/-- Orthogonality of real spherical functions against the Plancherel measure:
$\int_0^{\pi/\log q} \varphi_\lambda(n)\,d\mu(\lambda) = \delta_{n, 0}$. -/
theorem integral_plancherelMeasure_sphericalFun {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∫ s, sphericalFun q s n ∂(plancherelMeasure q) = if n = 0 then 1 else 0 := by
  have hq0 := q_pos hq; have hlog := log_q_pos hq; have hpi := Real.pi_pos
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [integral_plancherelMeasure_eq_intervalIntegral hq (sphericalFun q · n), smul_eq_mul]
  have hcov : (∫ s in (0 : ℝ)..(Real.pi / Real.log q),
        plancherelDensity q s • sphericalFun q s n) = (Real.log q)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi,
        sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q) := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun s : ℝ ↦ plancherelDensity q s * sphericalFun q s n)
      (a := (0 : ℝ)) (b := Real.pi) hlog.ne'
    rw [zero_div, smul_eq_mul] at hcomp
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
          plancherelDensity q (θ / Real.log q) * sphericalFun q (θ / Real.log q) n) =
        ∫ θ in (0 : ℝ)..Real.pi,
          sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q) :=
      intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
    simp_rw [smul_eq_mul]; rw [← hcongr, hcomp, inv_mul_cancel_left₀ hlog.ne']
  set F : ℕ → ℝ → ℝ := fun k θ ↦ (q : ℝ) ^ (-(k : ℝ)) *
    (Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) - Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ))
  have htsum_int : (∫ θ in (0 : ℝ)..Real.pi, ∑' k : ℕ, F k θ) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ := by
    refine intervalIntegral_tsum_of_bound hpi.le (fun k ↦ by simp only [F]; fun_prop)
      (M := fun k ↦ 2 * ((q : ℝ)⁻¹) ^ k) (fun k θ _ ↦ ?_)
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
        (inv_lt_one_of_one_lt₀ (one_lt_q hq))).mul_left _)
    simp only [F, Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (Real.rpow_pos_of_pos hq0 _), q_rpow_neg_nat hq]
    have h3 : |Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) -
        Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)| ≤ 2 := (abs_sub _ _).trans
      ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq (by norm_num))
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  have hF_eval : ∀ k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ =
      if n = 0 ∧ k = 0 then Real.pi else 0 := fun k ↦ by
    have hrw : ∀ θ, F k θ = (q : ℝ) ^ (-(k : ℝ)) *
        (Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) - Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)) :=
      fun _ ↦ rfl
    simp_rw [hrw, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ ↦
          Real.cos (((n + 2 * k : ℕ) : ℝ) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ ↦
          Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)).intervalIntegrable _ _),
      integral_zero_pi_cos_nat_mul (n + 2 * k), integral_zero_pi_cos_nat_mul (n + 2 * k + 2)]
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [ite_eq_right (by omega : ¬ (0 + 2 * k = 0)),
          ite_eq_right (by omega : ¬ (0 + 2 * k + 2 = 0)),
          ite_eq_right (by omega : ¬ (0 = 0 ∧ k = 0))]; ring
    · rw [ite_eq_right (by omega : ¬ (n + 2 * k = 0)),
        ite_eq_right (by omega : ¬ (n + 2 * k + 2 = 0)),
        ite_eq_right (by omega : ¬ (n = 0 ∧ k = 0))]; ring
  have htsum_eval : (∑' k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ) =
      if n = 0 then Real.pi else 0 := by
    simp_rw [hF_eval]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [true_and, ↓reduceIte]; rw [tsum_eq_single 0]; · simp
      · intro k hk; simp [hk]
    · simp [hn]
  have hmul_int : (∫ θ in (0 : ℝ)..Real.pi, ∑' k : ℕ, F k θ) =
      ((q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      have hs := (fourier_kernel_hasSum hq n θ).tsum_eq; dsimp only [F]; linarith
  have hcoeff_ne : (q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have hint_eq : (∫ θ in (0 : ℝ)..Real.pi,
        sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q)) =
      (if n = 0 then Real.pi else 0) /
        ((q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2)) := by
    rw [eq_div_iff hcoeff_ne, mul_comm, ← hmul_int, htsum_int, htsum_eval]
  rw [hcov, hint_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, CharP.cast_eq_zero, zero_div, Real.rpow_zero, mul_one]
    field_simp [hq0.ne', hlog.ne', hpi.ne', hq1.ne']
  · simp [hn]

/-- For `q ≥ 2`, `ProbabilityTheory.plancherelMeasure q` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_plancherelMeasure {q : ℕ} (hq : 2 ≤ q) :
    IsProbabilityMeasure (plancherelMeasure q) := by
  refine ⟨?_⟩
  rw [plancherelMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ]
  have hw_int : IntegrableOn (plancherelWeight q)
      (Set.Icc (0 : ℝ) (Real.pi / Real.log q)) volume :=
    (continuous_plancherelWeight hq).integrableOn_Icc
  have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) (Real.pi / Real.log q))]
      plancherelWeight q :=
    Filter.Eventually.of_forall (plancherelWeight_nonneg hq)
  have hlint : (∫⁻ s in Set.univ, ENNReal.ofReal (plancherelWeight q s)
        ∂(volume.restrict (Set.Icc (0 : ℝ) (Real.pi / Real.log q)))) =
      ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) (Real.pi / Real.log q), plancherelWeight q s) := by
    rw [MeasureTheory.setLIntegral_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hw_int hnonneg]
  have hint_one : (∫ s in Set.Icc (0 : ℝ) (Real.pi / Real.log q), plancherelWeight q s) = 1 := by
    have h0 := integral_plancherelMeasure_sphericalFun hq 0
    simp only [sphericalFun_zero_dist, ↓reduceIte] at h0
    let wNN : ℝ → ℝ≥0 := fun s ↦ ⟨plancherelWeight q s, plancherelWeight_nonneg hq s⟩
    have hwNN_meas : Measurable wNN := ((continuous_plancherelWeight hq).measurable).nnreal_mk
    rw [plancherelMeasure_eq_withDensity_nnreal hq,
      @integral_withDensity_eq_integral_smul ℝ ℝ _ _ _ _ wNN hwNN_meas (fun _ ↦ (1 : ℝ))] at h0
    convert h0 using 3
    change plancherelWeight q _ = plancherelWeight q _ * 1; ring
  change (∫⁻ s in Set.univ, ENNReal.ofReal (plancherelWeight q s)
    ∂(volume.restrict (Set.Icc (0 : ℝ) (Real.pi / Real.log q)))) = 1
  rw [hlint, hint_one, ENNReal.ofReal_one]

private lemma cos_pow_mem_span_sphericalFun {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (fun s : ℝ ↦ (Real.cos (s * Real.log q)) ^ m) ∈
      Submodule.span ℝ (Set.range fun n : ℕ ↦ fun s : ℝ ↦ sphericalFun q s n) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h2sq : 2 * Real.sqrt q ≠ 0 := by positivity
  induction m with
  | zero =>
    refine Submodule.subset_span ⟨0, funext fun s ↦ ?_⟩
    simp [sphericalFun_zero_dist]
  | succ m ih =>
    have hmul : ∀ g ∈ Submodule.span ℝ (Set.range fun n : ℕ ↦ fun s : ℝ ↦ sphericalFun q s n),
        (fun s : ℝ ↦ Real.cos (s * Real.log q) * g s) ∈
          Submodule.span ℝ (Set.range fun n : ℕ ↦ fun s : ℝ ↦ sphericalFun q s n) := by
      intro g hg
      refine Submodule.span_induction
        (p := fun g _ ↦ (fun s : ℝ ↦ Real.cos (s * Real.log q) * g s) ∈
          Submodule.span ℝ (Set.range fun n : ℕ ↦ fun s : ℝ ↦ sphericalFun q s n))
        (fun _ hmem ↦ ?_)
        (by
          have hz : (fun s : ℝ ↦ Real.cos (s * Real.log q) * (0 : ℝ → ℝ) s) = 0 :=
            funext fun _ ↦ mul_zero _
          rw [hz]; exact Submodule.zero_mem _)
        (fun f₁ f₂ _ _ h1 h2 ↦ by
          have hadd : (fun s : ℝ ↦ Real.cos (s * Real.log q) * (f₁ + f₂) s) =
              (fun s ↦ Real.cos (s * Real.log q) * f₁ s) +
                (fun s ↦ Real.cos (s * Real.log q) * f₂ s) := funext fun s ↦ by simp; ring
          rw [hadd]; exact Submodule.add_mem _ h1 h2)
        (fun a f _ hf ↦ by
          have hsmul : (fun s : ℝ ↦ Real.cos (s * Real.log q) * (a • f) s) =
              a • (fun s ↦ Real.cos (s * Real.log q) * f s) := funext fun s ↦ by simp; ring
          rw [hsmul]; exact Submodule.smul_mem _ a hf) hg
      rcases hmem with ⟨n, rfl⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · have h0 : (fun s : ℝ ↦ Real.cos (s * Real.log q) * sphericalFun q s 0) =
            (((q : ℝ) + 1) / (2 * Real.sqrt q)) • (fun s : ℝ ↦ sphericalFun q s 1) := by
          ext s; simp only [sphericalFun_zero_dist, mul_one, Pi.smul_apply, smul_eq_mul,
            sphericalFun_one (by omega : 1 ≤ q), realSphericalEigenvalue_def]
          field_simp [h2sq]
        rw [h0]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hrec : (fun s : ℝ ↦ Real.cos (s * Real.log q) * sphericalFun q s n) =
            ((q : ℝ) / (2 * Real.sqrt q)) • (fun s : ℝ ↦ sphericalFun q s (n + 1)) +
              (1 / (2 * Real.sqrt q)) • (fun s : ℝ ↦ sphericalFun q s (n - 1)) := by
          ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hr := sphericalFun_recurrence (by omega : 1 ≤ q) s hn1
          rw [realSphericalEigenvalue_def] at hr
          have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
          calc Real.cos (s * Real.log q) * sphericalFun q s n
            _ = (((q : ℝ) + 1) / (2 * Real.sqrt q)) *
                  ((2 * Real.sqrt q / ((q : ℝ) + 1)) * Real.cos (s * Real.log q) *
                    sphericalFun q s n) := by field_simp [h2sq, hq1]
            _ = (((q : ℝ) + 1) / (2 * Real.sqrt q)) *
                  ((q : ℝ) / ((q : ℝ) + 1) * sphericalFun q s (n + 1) +
                    1 / ((q : ℝ) + 1) * sphericalFun q s (n - 1)) := by rw [hr]
            _ = _ := by field_simp [h2sq, hq1]
        rw [hrec]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n + 1, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n - 1, rfl⟩))
    have hpow : (fun s : ℝ ↦ Real.cos (s * Real.log q) ^ (m + 1)) =
        fun s : ℝ ↦ Real.cos (s * Real.log q) * Real.cos (s * Real.log q) ^ m :=
      funext fun s ↦ pow_succ' _ m
    rw [hpow]; exact hmul _ ih

end ProbabilityTheory

namespace SimpleGraph

private lemma cpow_q_eq_exp {q : ℕ} (hq : 2 ≤ q) (w : ℂ) :
    (q : ℂ) ^ w = Complex.exp (w * (Real.log q : ℂ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), mul_comm]
  congr 2; rw [← Complex.ofReal_natCast, Complex.ofReal_log hq0.le]

private lemma integrable_mul_bdd {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedField 𝕜] {f g : α → 𝕜} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hbound : ∀ x, ‖g x‖ ≤ C) : Integrable (fun x ↦ f x * g x) μ := by
  refine MeasureTheory.Integrable.mono' (hf.norm.mul_const C) (hf.aestronglyMeasurable.mul hg)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)

/-- Boundary–spectral Helgason kernel
$\psi_{x,\omega,s} = q^{(1/2 - i s) h_\omega(x)}$ on `T.TreeBoundary × ℝ`. -/
def helgasonKernel {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V) (x : V)
    (p : T.TreeBoundary × ℝ) : ℂ :=
  (q : ℂ) ^ ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))

/-- Definitional unfolding of `SimpleGraph.helgasonKernel`. -/
theorem helgasonKernel_def {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V) (x : V)
    (p : T.TreeBoundary × ℝ) :
    T.helgasonKernel q o x p =
      (q : ℂ) ^ ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) := by
  unfold helgasonKernel; rfl

/-- Measurability of `SimpleGraph.helgasonKernel` on `T.TreeBoundary × ℝ`. -/
theorem measurable_helgasonKernel {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (q : ℕ) (o x : V) : Measurable (T.helgasonKernel q o x) := by
  classical
  have hexp : Measurable (fun p : T.TreeBoundary × ℝ ↦
      (1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) := by
    have hb : Measurable (fun p : T.TreeBoundary × ℝ ↦ (T.treeBusemann o p.1 x : ℂ)) :=
      measurable_from_top.comp ((T.measurable_treeBusemann hTree o x).comp measurable_fst)
    have hs : Measurable (fun p : T.TreeBoundary × ℝ ↦ (p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_snd
    exact (measurable_const.sub (measurable_const.mul hs)).mul hb
  have hpow : Measurable (fun w : ℂ ↦ (q : ℂ) ^ w) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp only [Nat.cast_zero]
      have heq : (fun w : ℂ ↦ (0 : ℂ) ^ w) = ({0} : Set ℂ).indicator (fun _ ↦ (1 : ℂ)) := by
        ext w; rw [Set.indicator_apply]; by_cases hw : w = 0 <;> simp [hw]
      rw [heq]; exact measurable_const.indicator (measurableSet_singleton 0)
    · have hne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      have heq : (fun w : ℂ ↦ (q : ℂ) ^ w) =
          fun w : ℂ ↦ Complex.exp (Complex.log (q : ℂ) * w) :=
        funext (Complex.cpow_def_of_ne_zero hne)
      rw [heq]; exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hcomp : T.helgasonKernel q o x = (fun w : ℂ ↦ (q : ℂ) ^ w) ∘
      (fun p : T.TreeBoundary × ℝ ↦
        (1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) :=
    funext (helgasonKernel_def T q o x)
  rw [hcomp]; exact hpow.comp hexp

/-- Uniform pointwise norm bound $\| \psi_{x,\omega,s} \| \le q^{d(o, x)/2}$ for `q ≥ 1`. -/
theorem norm_helgasonKernel_le {V : Type*} (T : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (o x : V) (p : T.TreeBoundary × ℝ) :
    ‖T.helgasonKernel q o x p‖ ≤ (q : ℝ) ^ ((T.dist o x : ℝ) / 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [helgasonKernel_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'),
    Complex.norm_exp]
  have hre : (Complex.log (q : ℂ) *
      ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))).re =
      Real.log q * ((T.treeBusemann o p.1 x : ℝ) / 2) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le, Complex.re_ofReal_mul]
    congr 1
    have h1 : (1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ) =
        (((T.treeBusemann o p.1 x : ℝ) / 2 : ℝ) : ℂ) +
          ((-(p.2 * (T.treeBusemann o p.1 x : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre, ← Real.rpow_def_of_pos hq0]
  refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
  have hb : (T.treeBusemann o p.1 x : ℝ) ≤ (T.dist o x : ℝ) := by
    exact_mod_cast (abs_le.mp (T.abs_treeBusemann_le o p.1 x)).2
  linarith

/-- Product-measure integrability of $\psi_{x,\omega,s}\overline{\psi_{y,\omega,s}}$. -/
theorem integrable_helgasonKernel_conj_mul {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x y : V) :
    Integrable (fun p : T.TreeBoundary × ℝ ↦
      T.helgasonKernel q o x p * starRingEnd ℂ (T.helgasonKernel q o y p))
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg o
  have := ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq
  refine Integrable.of_bound
    (((T.measurable_helgasonKernel hTree q o x).mul
      (continuous_star.measurable.comp
        (T.measurable_helgasonKernel hTree q o y))).aestronglyMeasurable)
    ((q : ℝ) ^ ((T.dist o x : ℝ) / 2) * (q : ℝ) ^ ((T.dist o y : ℝ) / 2))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, starRingEnd_apply, norm_star]
  exact mul_le_mul (T.norm_helgasonKernel_le (by omega) o x p)
    (T.norm_helgasonKernel_le (by omega) o y p) (norm_nonneg _) (by positivity)

private lemma conj_helgasonKernel_exponent (s : ℝ) (b : ℤ) :
    starRingEnd ℂ ((1 / 2 - Complex.I * (s : ℂ)) * (b : ℂ)) =
      (1 / 2 + Complex.I * (s : ℂ)) * (b : ℂ) := by
  rw [map_mul, map_sub, map_intCast, map_div₀, map_one, map_ofNat, map_mul,
    Complex.conj_I, Complex.conj_ofReal]; ring

private lemma helgasonKernel_conj_mul_eq_cocycle {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) {q : ℕ} (hq : 2 ≤ q) (o x y : V) (ω : T.TreeBoundary) (s : ℝ) :
    T.helgasonKernel q o x (ω, s) * starRingEnd ℂ (T.helgasonKernel q o y (ω, s)) =
      (((q : ℝ) ^ (T.treeBusemann o ω y : ℝ) : ℝ) : ℂ) *
        (q : ℂ) ^ ((1 / 2 + Complex.I * ((-s : ℝ) : ℂ)) * (T.treeBusemann y ω x : ℂ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hcoc : (T.treeBusemann o ω x : ℂ) =
      (T.treeBusemann o ω y : ℂ) + (T.treeBusemann y ω x : ℂ) := by
    exact_mod_cast (T.treeBusemann_add_cocycle hTree o y x ω).symm
  rw [helgasonKernel_def, helgasonKernel_def, cpow_q_eq_exp hq, cpow_q_eq_exp hq,
    cpow_q_eq_exp hq, ← Complex.exp_conj, ← Complex.exp_add, Real.rpow_def_of_pos hq0,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; rw [map_mul, conj_helgasonKernel_exponent, Complex.conj_ofReal, hcoc]; push_cast; ring

/-- $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ orthonormality of the Helgason kernel:
$\int \psi_{x,\omega,s}\overline{\psi_{y,\omega,s}}\,d(\nu_o \otimes \mu) = \delta_{x, y}$. -/
theorem integral_helgasonKernel_conj_mul {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] [DecidableEq V] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x y : V) :
    ∫ p : T.TreeBoundary × ℝ,
      T.helgasonKernel q o x p * starRingEnd ℂ (T.helgasonKernel q o y p)
      ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) =
    if x = y then 1 else 0 := by
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg o
  have := ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq
  rw [MeasureTheory.integral_prod _ (T.integrable_helgasonKernel_conj_mul hq hTree hReg o x y),
    MeasureTheory.integral_integral_swap (T.integrable_helgasonKernel_conj_mul hq hTree hReg o x y)]
  have hinner (s : ℝ) : (∫ ω : T.TreeBoundary,
        T.helgasonKernel q o x (ω, s) * starRingEnd ℂ (T.helgasonKernel q o y (ω, s))
          ∂(T.harmonicMeasure o)) = (sphericalFun q s (T.dist x y) : ℂ) := by
    simp_rw [helgasonKernel_conj_mul_eq_cocycle hTree hq o x y _ s, ← Complex.real_smul]
    rw [T.integral_busemann_basepoint_change (by omega : 1 ≤ q) hTree hReg o y x
      (fun b : ℤ ↦ (q : ℂ) ^ ((1 / 2 + Complex.I * ((-s : ℝ) : ℂ)) * (b : ℂ))),
      ← T.sphericalFun_eq_integral_busemann hq hTree hReg y x (-s),
      sphericalFun_neg, T.dist_comm (u := y) (v := x)]
  simp_rw [hinner]
  have hint_real : (∫ s : ℝ, (sphericalFun q s (T.dist x y) : ℂ)
      ∂(ProbabilityTheory.plancherelMeasure q)) =
      ((∫ s : ℝ, sphericalFun q s (T.dist x y)
        ∂(ProbabilityTheory.plancherelMeasure q) : ℝ) : ℂ) :=
    ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (Integrable.of_bound (continuous_sphericalFun q (T.dist x y)).aestronglyMeasurable
        (sphericalFun q 0 (T.dist x y)) (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; exact abs_sphericalFun_le (by omega) s (T.dist x y)))
  rw [hint_real, ProbabilityTheory.integral_plancherelMeasure_sphericalFun hq (T.dist x y)]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hdist : T.dist x y ≠ 0 := fun hd ↦ hxy (hTree.connected.dist_eq_zero_iff.mp hd)
    simp [hxy, hdist]

/-- Exact Helgason–Fourier inversion for functions with finite exponentially weighted $\ell^1$
norm $\sum_{y} \|f(y)\| q^{d(o, y)/2} < \infty$. -/
theorem helgasonTransform_inversion_of_summable {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {f : V → ℂ}
    (hsum : Summable fun y : V ↦ ‖f y‖ * (q : ℝ) ^ ((T.dist o y : ℝ) / 2)) (x : V) :
    f x = ∫ p : T.TreeBoundary × ℝ,
      T.helgasonKernel q o x p * T.helgasonTransform q o f p.2 p.1
      ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
  classical
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg o
  have := ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq
  obtain ⟨φ, _⟩ := T.exists_iso_regularTreeBranchGraph hTree hReg o
  have : Countable V := Function.Injective.countable φ.symm.injective
  have hconj (y : V) (p : T.TreeBoundary × ℝ) :
      starRingEnd ℂ (T.helgasonKernel q o y p) =
        (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ)) := by
    rw [helgasonKernel_def, cpow_q_eq_exp hq, cpow_q_eq_exp hq, ← Complex.exp_conj]
    congr 1; rw [map_mul, conj_helgasonKernel_exponent, Complex.conj_ofReal]
  have hsum_p (p : T.TreeBoundary × ℝ) :
      Summable fun y : V ↦
        f y * (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ)) := by
    refine Summable.of_norm_bounded hsum fun y ↦ ?_
    rw [← hconj y p, norm_mul, starRingEnd_apply, norm_star]
    exact mul_le_mul_of_nonneg_left (T.norm_helgasonKernel_le (by omega) o y p) (norm_nonneg _)
  have hterm (p : T.TreeBoundary × ℝ) :
      T.helgasonKernel q o x p * T.helgasonTransform q o f p.2 p.1 =
        ∑' y : V, f y *
          (T.helgasonKernel q o x p * starRingEnd ℂ (T.helgasonKernel q o y p)) := by
    rw [T.helgasonTransform_def, ← (hsum_p p).tsum_mul_left]
    exact tsum_congr fun y ↦ by rw [← hconj y p]; ring
  simp_rw [hterm]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun y ↦ (T.integrable_helgasonKernel_conj_mul hq hTree hReg o x y).const_mul (f y))]
  · simp_rw [MeasureTheory.integral_const_mul,
      T.integral_helgasonKernel_conj_mul hq hTree hReg o x]
    rw [tsum_eq_single x]; · simp
    · intro y hyx; simp [Ne.symm hyx]
  · refine (hsum.mul_left ((q : ℝ) ^ ((T.dist o x : ℝ) / 2))).of_nonneg_of_le
      (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) fun y ↦ ?_
    have hb : ∀ p : T.TreeBoundary × ℝ,
        ‖f y * (T.helgasonKernel q o x p * starRingEnd ℂ (T.helgasonKernel q o y p))‖ ≤
          (q : ℝ) ^ ((T.dist o x : ℝ) / 2) * (‖f y‖ * (q : ℝ) ^ ((T.dist o y : ℝ) / 2)) :=
      fun p ↦ by
      rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
      calc ‖f y‖ * (‖T.helgasonKernel q o x p‖ * ‖T.helgasonKernel q o y p‖)
        _ ≤ ‖f y‖ * ((q : ℝ) ^ ((T.dist o x : ℝ) / 2) * (q : ℝ) ^ ((T.dist o y : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (T.norm_helgasonKernel_le (by omega) o x p)
                (T.norm_helgasonKernel_le (by omega) o y p) (norm_nonneg _) (by positivity))
              (norm_nonneg _)
        _ = _ := by ring
    exact (MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall hb)).trans_eq (by simp)

/-- Exact Helgason–Fourier inversion for finitely supported functions on a regular tree. -/
theorem helgasonTransform_inversion_of_finsupp {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : V →₀ ℂ) (x : V) :
    f x = ∫ p : T.TreeBoundary × ℝ,
      T.helgasonKernel q o x p * T.helgasonTransform q o f p.2 p.1
      ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
  refine T.helgasonTransform_inversion_of_summable hq hTree hReg o ?_ x
  exact summable_of_ne_finset_zero (s := f.support) fun y hy ↦ by
    simp [Finsupp.notMem_support_iff.mp hy]

private lemma sum_levelFinset_helgasonKernel {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o u : V) (n : ℕ) (ω : T.TreeBoundary) (s : ℝ) :
    (∑ x ∈ hTree.levelFinset u n, T.helgasonKernel q o x (ω, s)) =
      ((hTree.levelFinset u n).card : ℂ) * (sphericalFun q s n : ℂ) *
        T.helgasonKernel q o u (ω, s) := by
  classical
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg u
  have hsplit (x : V) : T.helgasonKernel q o x (ω, s) =
      T.helgasonKernel q o u (ω, s) * T.helgasonKernel q u x (ω, s) := by
    rw [helgasonKernel_def, helgasonKernel_def, helgasonKernel_def,
      cpow_q_eq_exp hq, cpow_q_eq_exp hq, cpow_q_eq_exp hq, ← Complex.exp_add]
    congr 1
    have hcoc : (T.treeBusemann o ω x : ℂ) =
        (T.treeBusemann o ω u : ℂ) + (T.treeBusemann u ω x : ℂ) := by
      exact_mod_cast (T.treeBusemann_add_cocycle hTree o u x ω).symm
    rw [hcoc]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, ← Finset.mul_sum,
    mul_comm (T.helgasonKernel q o u (ω, s))]
  congr 1
  let x₀ := T.rayFrom u ω n
  have hx₀ : T.dist u x₀ = n := T.dist_rayFrom hTree u ω n
  have hωx₀ : ω ∈ T.treeCylinder u x₀ := by rw [T.mem_treeCylinder_iff, hx₀]
  have hs_eq := T.sphericalFun_eq_integral_busemann hq hTree hReg u x₀ (-s)
  rw [sphericalFun_neg, hx₀] at hs_eq
  have hpart (ω' : T.TreeBoundary) :
      ∃! x, x ∈ hTree.levelFinset u n ∧ ω' ∈ T.treeCylinder u x :=
    ⟨T.rayFrom u ω' n, ⟨hTree.mem_levelFinset_iff.mpr (T.dist_rayFrom hTree u ω' n),
      by rw [T.mem_treeCylinder_iff, T.dist_rayFrom hTree]⟩, fun x ⟨hxS, hω'x⟩ ↦ by
        rw [T.mem_treeCylinder_iff, hTree.mem_levelFinset_iff.mp hxS] at hω'x; exact hω'x.symm⟩
  have hdecomp : (fun ω' : T.TreeBoundary ↦
      (q : ℂ) ^ ((1 / 2 + Complex.I * ((-s : ℝ) : ℂ)) * (T.treeBusemann u ω' x₀ : ℂ))) =
      fun ω' ↦ ∑ x ∈ hTree.levelFinset u n, (T.treeCylinder u x).indicator
        (fun _ ↦ T.helgasonKernel q u x (ω, s)) ω' := funext fun ω' ↦ by
    obtain ⟨z₀, ⟨hz₀, hω'₀⟩, huniq⟩ := hpart ω'
    rw [Finset.sum_eq_single z₀, Set.indicator_of_mem hω'₀]
    · rw [helgasonKernel_def]
      have hdz₀ : T.dist u z₀ = n := hTree.mem_levelFinset_iff.mp hz₀
      rw [T.treeBusemann_eq_of_mem_treeCylinder hTree (by omega : T.dist u x₀ ≤ T.dist u z₀) hω'₀,
        T.treeBusemann_eq_of_mem_treeCylinder hTree (by omega : T.dist u z₀ ≤ T.dist u x₀) hωx₀,
        hx₀, hdz₀, T.dist_comm (u := z₀) (v := x₀)]
      congr 1; push_cast; ring
    · exact fun x hx hne ↦ Set.indicator_of_notMem (fun hω' ↦ hne (huniq x ⟨hx, hω'⟩)) _
    · exact fun hnot ↦ (hnot hz₀).elim
  rw [hdecomp, MeasureTheory.integral_finsetSum _
    (fun _ _ ↦ (integrable_const _).indicator (T.measurableSet_treeCylinder u _))] at hs_eq
  simp_rw [MeasureTheory.integral_indicator (T.measurableSet_treeCylinder u _), setIntegral_const,
    Complex.real_smul] at hs_eq
  have hcard_ne : ((hTree.levelFinset u n).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [T.card_treeSphere hTree hReg u n]; split_ifs <;> positivity)
  have hmeas_eq : ∀ x ∈ hTree.levelFinset u n,
      ((T.harmonicMeasure u).real (T.treeCylinder u x) : ℂ) =
        (((hTree.levelFinset u n).card : ℂ))⁻¹ := fun x hx ↦ by
    have hdx : T.dist u x = n := hTree.mem_levelFinset_iff.mp hx
    rw [T.card_treeSphere hTree hReg u n, Measure.real]
    rcases eq_zero_or_pos n with rfl | hn
    · obtain rfl : u = x := hTree.connected.dist_eq_zero_iff.mp hdx
      rw [T.treeCylinder_self hTree, measure_univ]; simp
    · have hxu : x ≠ u := fun h ↦ by rw [h, T.dist_self] at hdx; omega
      rw [ite_eq_right hn.ne', T.harmonicMeasure_treeCylinder (by omega : 1 ≤ q) hTree hReg u hxu,
        hdx, ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; rfl
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hmeas_eq x hx], ← Finset.mul_sum] at hs_eq
  exact (inv_mul_eq_iff_eq_mul₀ hcard_ne).mp hs_eq.symm

private lemma ae_eq_zero_of_forall_continuousMap_integral_eq_zero {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
    {ψ : α → ℝ} (hψ : Integrable ψ μ) (horth : ∀ g : C(α, ℝ), ∫ x, ψ x * g x ∂μ = 0) :
    ψ =ᵐ[μ] 0 := by
  refine hψ.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦ ?_
  refine MeasurableSpace.induction_on_inter BorelSpace.measurable_eq isPiSystem_isOpen
    (by simp) (fun U hU ↦ ?_) (fun T hT hTint ↦ ?_)
    (fun f hdisj hfm hfint ↦ ?_) S hS
  · rcases eq_or_ne U Set.univ with rfl | hne
    · simpa using horth 1
    · have hUc_ne : (Uᶜ).Nonempty := Set.nonempty_compl.mpr hne
      let g : ℕ → C(α, ℝ) := fun n ↦ ⟨fun x ↦ min 1 ((n : ℝ) * Metric.infDist x Uᶜ), by fun_prop⟩
      have htend : Tendsto (fun n : ℕ ↦ ∫ x, ψ x * g n x ∂μ) atTop
          (𝓝 (∫ x, ψ x * U.indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ |ψ x|)
          (fun n ↦ (integrable_mul_bdd hψ (g n).continuous.aestronglyMeasurable
            (C := 1) fun x ↦ by
              simp only [g, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_of_nonneg
                (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))]
              exact min_le_left _ _).aestronglyMeasurable)
          hψ.norm ?_ ?_
        · intro n; refine Filter.Eventually.of_forall fun x ↦ ?_
          simp only [g, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul, abs_of_nonneg
            (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))]
          exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
        · refine Filter.Eventually.of_forall fun x ↦ ?_
          by_cases hx : x ∈ U
          · rw [Set.indicator_of_mem hx, mul_one]
            have hpos : 0 < Metric.infDist x Uᶜ := by
              have hne0 : Metric.infDist x Uᶜ ≠ 0 := by
                rw [ne_eq, ← hU.isClosed_compl.mem_iff_infDist_zero hUc_ne]
                exact notMem_compl_iff.mpr hx
              exact lt_of_le_of_ne Metric.infDist_nonneg hne0.symm
            have hlim : Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 1) := by
              rw [Metric.tendsto_atTop]; intro ε hε
              obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
              refine ⟨N, fun n hn ↦ ?_⟩
              have hge : 1 ≤ (n : ℝ) * Metric.infDist x Uᶜ := by
                have hn' : (Metric.infDist x Uᶜ)⁻¹ ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
                calc (1 : ℝ) = (Metric.infDist x Uᶜ)⁻¹ * Metric.infDist x Uᶜ :=
                      (inv_mul_cancel₀ hpos.ne').symm
                  _ ≤ (n : ℝ) * Metric.infDist x Uᶜ := mul_le_mul_of_nonneg_right hn' hpos.le
              have hmin : g n x = 1 := min_eq_left hge
              simpa [hmin] using hε
            simpa using hlim.const_mul (ψ x)
          · rw [Set.indicator_of_notMem hx, mul_zero]
            have h0 : Metric.infDist x Uᶜ = 0 :=
              (hU.isClosed_compl.mem_iff_infDist_zero hUc_ne).mp hx
            have hg0 : ∀ n : ℕ, ψ x * g n x = 0 := fun n ↦ by simp [g, h0]
            simp_rw [hg0]; exact tendsto_const_nhds
      have h0 : ∀ n : ℕ, ∫ x, ψ x * g n x ∂μ = 0 := fun n ↦ horth (g n)
      simp_rw [h0] at htend
      have heq := tendsto_nhds_unique htend tendsto_const_nhds
      have hind : (fun x ↦ ψ x * U.indicator (fun _ ↦ (1 : ℝ)) x) =
          U.indicator ψ := funext fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]
      rw [hind, MeasureTheory.integral_indicator hU.measurableSet] at heq
      exact heq
  · have hcompl : ∫ x in Tᶜ, ψ x ∂μ = (∫ x, ψ x ∂μ) - ∫ x in T, ψ x ∂μ := by
      rw [← MeasureTheory.integral_add_compl hT hψ]; ring
    have huniv : ∫ x, ψ x ∂μ = 0 := by simpa using horth 1
    rw [hcompl, huniv, hTint, sub_zero]
  · rw [MeasureTheory.integral_iUnion hfm hdisj hψ.integrableOn]; simp [hfint]

private lemma ae_eq_zero_of_integral_sphericalFun_mul_eq_zero {q : ℕ} (hq : 2 ≤ q)
    {Φ : ℝ → ℂ} (hΦ : Integrable Φ (ProbabilityTheory.plancherelMeasure q))
    (horth : ∀ n : ℕ,
      ∫ s, Φ s * (sphericalFun q s n : ℂ) ∂(ProbabilityTheory.plancherelMeasure q) = 0) :
    Φ =ᵐ[ProbabilityTheory.plancherelMeasure q] 0 := by
  have := ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  let K := Set.Icc (0 : ℝ) (Real.pi / Real.log q)
  have hK_meas : MeasurableSet K := measurableSet_Icc
  have hK_compl : ProbabilityTheory.plancherelMeasure q Kᶜ = 0 := by
    rw [ProbabilityTheory.plancherelMeasure_def, MeasureTheory.withDensity_apply _ hK_meas.compl]
    have h0 : (volume.restrict K) Kᶜ = 0 := by
      rw [Measure.restrict_apply hK_meas.compl, Set.compl_inter_self, measure_empty]
    change ∫⁻ _ in Kᶜ, _ ∂(volume.restrict K) = 0
    exact MeasureTheory.setLIntegral_measure_zero _ _ h0
  have hspan : ∀ g : ℝ → ℝ,
      g ∈ Submodule.span ℝ (Set.range fun n : ℕ ↦ fun s : ℝ ↦ sphericalFun q s n) →
        Integrable (fun s ↦ Φ s * (g s : ℂ)) (ProbabilityTheory.plancherelMeasure q) ∧
          ∫ s, Φ s * (g s : ℂ) ∂(ProbabilityTheory.plancherelMeasure q) = 0 := by
    intro g hg
    refine Submodule.span_induction
      (fun _ hmem ↦ by
        rcases hmem with ⟨n, rfl⟩
        exact ⟨integrable_mul_bdd hΦ
          (Complex.continuous_ofReal.measurable.comp
            (continuous_sphericalFun q n).measurable).aestronglyMeasurable
          (C := sphericalFun q 0 n) fun s ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_sphericalFun_le (by omega) s n,
          horth n⟩)
      ⟨by
        have hz : (fun s : ℝ ↦ Φ s * (((0 : ℝ → ℝ) s : ℝ) : ℂ)) = 0 := funext fun _ ↦ by simp
        rw [hz]; exact integrable_zero _ _ _, by simp⟩
      (fun g₁ g₂ _ _ h1 h2 ↦ by
        have hadd : (fun s : ℝ ↦ Φ s * (((g₁ + g₂) s : ℝ) : ℂ)) =
            fun s ↦ Φ s * (g₁ s : ℂ) + Φ s * (g₂ s : ℂ) := funext fun s ↦ by simp; ring
        rw [hadd]
        exact ⟨h1.1.add h2.1, by rw [MeasureTheory.integral_add h1.1 h2.1, h1.2, h2.2, add_zero]⟩)
      (fun a g₁ _ h1 ↦ by
        have hsmul : (fun s : ℝ ↦ Φ s * (((a • g₁) s : ℝ) : ℂ)) =
            fun s ↦ (a : ℂ) * (Φ s * (g₁ s : ℂ)) := funext fun s ↦ by simp; ring
        rw [hsmul]
        exact ⟨h1.1.const_mul (a : ℂ),
          by rw [MeasureTheory.integral_const_mul, h1.2, mul_zero]⟩) hg
  let μK : Measure K := (ProbabilityTheory.plancherelMeasure q).comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : K → ℝ) := MeasurableEmbedding.subtypeVal hK_meas
  have hμK_map : μK.map Subtype.val = ProbabilityTheory.plancherelMeasure q := by
    rw [hemb.map_comap, Subtype.range_val]
    exact Measure.restrict_eq_self_of_ae_mem
      (MeasureTheory.mem_ae_iff.mpr (by simpa using hK_compl))
  have hΦK : Integrable (fun t : K ↦ Φ t.val) μK := hemb.integrable_map_iff.mp (by rwa [hμK_map])
  have hpolyK : ∀ P : Polynomial ℝ,
      ∫ t : K, Φ t.val * ((P.eval (Real.cos (t.val * Real.log q)) : ℝ) : ℂ) ∂μK = 0 := by
    intro P
    rw [← hemb.integral_map (fun s : ℝ ↦ Φ s * ((P.eval (Real.cos (s * Real.log q)) : ℝ) : ℂ)),
      hμK_map]
    refine (hspan _ ?_).2
    have heq : (fun s : ℝ ↦ P.eval (Real.cos (s * Real.log q))) =
        ∑ m ∈ Finset.range (P.natDegree + 1),
          P.coeff m • (fun s : ℝ ↦ (Real.cos (s * Real.log q)) ^ m) := by
      ext s; rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]; rfl
    rw [heq]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (ProbabilityTheory.cos_pow_mem_span_sphericalFun hq m)
  let c : C(K, ℝ) := ⟨fun t : K ↦ Real.cos (t.val * Real.log q), by fun_prop⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ ({c} : Set C(K, ℝ))
  have hsep : A.SeparatesPoints := by
    intro t₁ t₂ hne
    refine ⟨c, ⟨c, Algebra.subset_adjoin rfl, rfl⟩, fun heq ↦ hne (Subtype.ext ?_)⟩
    have hmul : t₁.val * Real.log q = t₂.val * Real.log q :=
      Real.strictAntiOn_cos.injOn
        ⟨mul_nonneg t₁.property.1 hlog.le, (le_div_iff₀ hlog).mp t₁.property.2⟩
        ⟨mul_nonneg t₂.property.1 hlog.le, (le_div_iff₀ hlog).mp t₂.property.2⟩ heq
    exact mul_right_cancel₀ hlog.ne' hmul
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hcontK : ∀ g : C(K, ℝ), ∫ t : K, Φ t.val * (g t : ℂ) ∂μK = 0 := by
    have hA : ∀ g ∈ A, ∫ t : K, Φ t.val * (g t : ℂ) ∂μK = 0 := by
      intro g hg
      dsimp only [A] at hg
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
      obtain ⟨P, rfl⟩ := hg
      have heval : ∀ t : K, (((Polynomial.aeval c).toRingHom P) t : ℝ) =
          P.eval (Real.cos (t.val * Real.log q)) := fun t ↦ by simp [c]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by rw [heval t])]
      exact hpolyK P
    intro g
    have hmem : g ∈ closure (A : Set C(K, ℝ)) := by
      have htop : g ∈ A.topologicalClosure := by rw [hdense]; exact Algebra.mem_top
      exact htop
    have hcont_lin : Continuous (fun f : C(K, ℝ) ↦ ∫ t : K, Φ t.val * (f t : ℂ) ∂μK) := by
      refine continuous_iff_continuousAt.mpr fun f₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      let M : ℝ := ∫ t : K, ‖Φ t.val‖ ∂μK
      have hM : 0 ≤ M := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
      refine Metric.eventually_nhds_iff.mpr ⟨ε / (M + 1), by positivity, fun {f} hf ↦ ?_⟩
      rw [dist_eq_norm, ← MeasureTheory.integral_sub
        (integrable_mul_bdd hΦK
          (by fun_prop : Continuous fun t : K ↦ (f t : ℂ)).aestronglyMeasurable
          (C := ‖f‖) fun t ↦ by rw [Complex.norm_real]; exact f.norm_coe_le_norm t)
        (integrable_mul_bdd hΦK
          (by fun_prop : Continuous fun t : K ↦ (f₀ t : ℂ)).aestronglyMeasurable
          (C := ‖f₀‖) fun t ↦ by rw [Complex.norm_real]; exact f₀.norm_coe_le_norm t)]
      have hsub : ∀ t : K,
          ‖Φ t.val * (f t : ℂ) - Φ t.val * (f₀ t : ℂ)‖ ≤ ‖Φ t.val‖ * Dist.dist f f₀ := fun t ↦ by
        rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) (norm_nonneg _)
      calc ‖∫ t : K, (Φ t.val * (f t : ℂ) - Φ t.val * (f₀ t : ℂ)) ∂μK‖
        _ ≤ ∫ t : K, ‖Φ t.val * (f t : ℂ) - Φ t.val * (f₀ t : ℂ)‖ ∂μK :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : K, ‖Φ t.val‖ * Dist.dist f f₀ ∂μK :=
            MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hΦK.norm.mul_const _) (Filter.Eventually.of_forall hsub)
        _ = M * Dist.dist f f₀ := by rw [MeasureTheory.integral_mul_const]
        _ < (M + 1) * (ε / (M + 1)) := by nlinarith [dist_nonneg (x := f) (y := f₀)]
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact (isClosed_singleton.preimage hcont_lin).closure_subset_iff.mpr (fun f hf ↦ hA f hf) hmem
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ), (fun t : K ↦ L (Φ t.val)) =ᵐ[μK] 0 := fun L ↦ by
    refine ae_eq_zero_of_forall_continuousMap_integral_eq_zero (L.integrable_comp hΦK) fun g ↦ ?_
    have heq : (fun t : K ↦ L (Φ t.val) * g t) = fun t ↦ L (Φ t.val * (g t : ℂ)) :=
        funext fun t ↦ by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Complex.real_smul, mul_comm]
    have hg_int : Integrable (fun t : K ↦ Φ t.val * (g t : ℂ)) μK :=
      integrable_mul_bdd hΦK
        (Complex.continuous_ofReal.measurable.comp g.continuous.measurable).aestronglyMeasurable
        (C := ‖g‖) fun t ↦ by rw [Complex.norm_real]; exact g.norm_coe_le_norm t
    rw [heq, ContinuousLinearMap.integral_comp_comm L hg_int, hcontK g]; simp
  have hΦK_zero : (fun t : K ↦ Φ t.val) =ᵐ[μK] 0 := by
    filter_upwards [hpart Complex.reCLM, hpart Complex.imCLM] with t hr hi
    exact Complex.ext hr hi
  rw [← hμK_map]
  change ∀ᵐ s ∂μK.map Subtype.val, Φ s = 0
  rw [hemb.ae_map_iff]; exact hΦK_zero

private lemma helgasonKernel_sub_parent_eq_indicator {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) {q : ℕ} (hq : 2 ≤ q) (o : V) {u : V} (hu : u ≠ o)
    (ω : T.TreeBoundary) (s : ℝ) :
    T.helgasonKernel q o u (ω, s) -
      (q : ℂ) ^ (-(1 / 2 - Complex.I * (s : ℂ))) *
        T.helgasonKernel q o (hTree.treeParent o u) (ω, s) =
      (T.treeCylinder o u).indicator (fun _ ↦
        (((q : ℝ) ^ ((T.dist o u : ℝ) / 2) : ℝ) : ℂ) *
          (1 - (q : ℂ) ^ ((-1 : ℂ) + (2 : ℝ) * Complex.I * (s : ℂ))) *
          Complex.exp (-Complex.I * (T.dist o u : ℂ) * (s : ℂ) * (Real.log q : ℂ))) ω := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let u' := hTree.treeParent o u
  have hpar_dist : T.dist o u' + 1 = T.dist o u := by
    simpa [T.vertexLength_def] using hTree.vertexLength_treeParent_add_one hu
  by_cases hω : ω ∈ T.treeCylinder o u
  · rw [Set.indicator_of_mem hω]
    have hω' : ω ∈ T.treeCylinder o u' :=
      T.treeCylinder_subset_of_isAncestor hTree (hTree.treeParent_isAncestor hu) hω
    have hbu : (T.treeBusemann o ω u : ℂ) = (T.dist o u : ℂ) := by
      have hb : T.treeBusemann o ω u = (T.dist o u : ℤ) := by
        rw [T.treeBusemann_def]; have := T.rayConfluence_le_dist o ω u
        have := (T.mem_treeCylinder_iff_le_rayConfluence hTree o u ω).mp hω; omega
      exact_mod_cast hb
    have hbu' : (T.treeBusemann o ω u' : ℂ) = (T.dist o u : ℂ) - 1 := by
      have hb : T.treeBusemann o ω u' = (T.dist o u : ℤ) - 1 := by
        rw [T.treeBusemann_def]; have := T.rayConfluence_le_dist o ω u'
        have := (T.mem_treeCylinder_iff_le_rayConfluence hTree o u' ω).mp hω'; omega
      exact_mod_cast hb
    rw [helgasonKernel_def, helgasonKernel_def, cpow_q_eq_exp hq, cpow_q_eq_exp hq,
      cpow_q_eq_exp hq, cpow_q_eq_exp hq, ← Complex.exp_add, hbu, hbu',
      Real.rpow_def_of_pos hq0, Complex.ofReal_exp]
    have h1 : Complex.exp ((1 / 2 - Complex.I * (s : ℂ)) * (T.dist o u : ℂ) * (Real.log q : ℂ)) =
        Complex.exp (((T.dist o u : ℝ) / 2 * Real.log q : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (T.dist o u : ℂ) * (s : ℂ) * (Real.log q : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(1 / 2 - Complex.I * (s : ℂ)) * (Real.log q : ℂ) +
        (1 / 2 - Complex.I * (s : ℂ)) * ((T.dist o u : ℂ) - 1) * (Real.log q : ℂ)) =
        Complex.exp (((T.dist o u : ℝ) / 2 * Real.log q : ℝ) : ℂ) *
          Complex.exp (((-1 : ℂ) + (2 : ℝ) * Complex.I * (s : ℂ)) * (Real.log q : ℂ)) *
          Complex.exp (-Complex.I * (T.dist o u : ℂ) * (s : ℂ) * (Real.log q : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]; ring
  · rw [Set.indicator_of_notMem hω, sub_eq_zero]
    have hbu_eq : (T.treeBusemann o ω u : ℂ) = (T.treeBusemann o ω u' : ℂ) - 1 := by
      have hc_le : T.rayConfluence o ω u ≤ T.rayConfluence o ω u' := by
        have hlt : T.rayConfluence o ω u < T.dist o u := by
          by_contra hge
          exact hω ((T.mem_treeCylinder_iff_le_rayConfluence hTree o u ω).mpr (not_lt.mp hge))
        refine (T.le_rayConfluence_iff_isAncestor hTree o ω u' _).mpr ?_
        refine hTree.isAncestor_of_isAncestor_of_dist_le
          ((T.le_rayConfluence_iff_isAncestor hTree o ω u _).mp le_rfl)
          (hTree.treeParent_isAncestor hu) ?_
        rw [T.dist_rayFrom hTree]; omega
      have hcoc := T.treeBusemann_cocycle hTree o u u' ω
      have hadj := T.treeBusemann_adj_eq hTree o ω (hTree.adj_treeParent hu)
      rcases hadj with ⟨_, hplus⟩ | ⟨_, hminus⟩
      · exfalso; dsimp only [u'] at hc_le hpar_dist
        rw [T.treeBusemann_def, T.treeBusemann_def] at hplus; omega
      · exact_mod_cast hminus
    rw [helgasonKernel_def, helgasonKernel_def, cpow_q_eq_exp hq, cpow_q_eq_exp hq,
      cpow_q_eq_exp hq, ← Complex.exp_add, hbu_eq]
    congr 1; ring

private lemma isPiSystem_treeCylinder {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V) :
    IsPiSystem {s : Set (T.TreeBoundary) | ∃ u : V, s = T.treeCylinder o u} := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ⟨ω, hωu, hωv⟩
  rw [T.mem_treeCylinder_iff] at hωu hωv
  rcases le_total (T.dist o u) (T.dist o v) with huv | hvu
  · refine ⟨v, Set.inter_eq_right.mpr (T.treeCylinder_subset_of_isAncestor hTree ?_)⟩
    rw [← hωu, ← hωv]; exact (T.isDownray_rayFrom hTree o ω).isAncestor_of_le huv
  · refine ⟨u, Set.inter_eq_left.mpr (T.treeCylinder_subset_of_isAncestor hTree ?_)⟩
    rw [← hωu, ← hωv]; exact (T.isDownray_rayFrom hTree o ω).isAncestor_of_le hvu

private lemma treeCylinder_eq_of_dist_le {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o x z : V} (hoz : T.dist o x ≤ T.dist o z) (hxz : T.dist x o ≤ T.dist x z) :
    T.treeCylinder o z = T.treeCylinder x z := by
  have hdir : ∀ {a b : V} {ω : T.TreeBoundary},
      T.dist a b ≤ T.dist a z → ω ∈ T.treeCylinder a z → ω ∈ T.treeCylinder b z := by
    intro a b ω hab hω
    have h1 : T.treeBusemann a ω z = (T.dist a z : ℤ) := by
      rw [T.treeBusemann_def]; have := T.rayConfluence_le_dist a ω z
      have := (T.mem_treeCylinder_iff_le_rayConfluence hTree a z ω).mp hω; omega
    have h2 := T.treeBusemann_eq_of_mem_treeCylinder hTree hab hω
    have h3 := T.treeBusemann_cocycle hTree a z b ω
    rw [T.mem_treeCylinder_iff_le_rayConfluence hTree]
    have hb := T.treeBusemann_def b ω z; have := T.rayConfluence_le_dist b ω z; omega
  exact Set.Subset.antisymm (fun _ h ↦ hdir hoz h) (fun _ h ↦ hdir hxz h)

private lemma measurableSpace_treeBoundary_eq_generateFrom_root {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    SimpleGraph.instMeasurableSpaceTreeBoundary T =
      MeasurableSpace.generateFrom
        {s : Set (T.TreeBoundary) | ∃ u : V, s = T.treeCylinder o u} := by
  obtain ⟨φ, _⟩ := T.exists_iso_regularTreeBranchGraph hTree hReg o
  have : Countable V := Function.Injective.countable φ.symm.injective
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨o', x, rfl⟩
    let S := {z : V // T.treeCylinder o z ⊆ T.treeCylinder o' x}
    have heq : T.treeCylinder o' x = ⋃ z : S, T.treeCylinder o z.val := by
      ext ω; refine ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
      · let N := T.dist o' x + 2 * T.dist o' o + 1
        let z := T.rayFrom o' ω N
        have hdz : T.dist o' z = N := T.dist_rayFrom hTree o' ω N
        have htri := hTree.connected.dist_triangle (u := o') (v := o) (w := z)
        have hcomm := T.dist_comm (u := o') (v := o)
        dsimp only [N] at hdz
        have hcyl_eq : T.treeCylinder o' z = T.treeCylinder o z :=
          treeCylinder_eq_of_dist_le hTree (by omega) (by omega)
        have hsub : T.treeCylinder o z ⊆ T.treeCylinder o' x := by
          rw [← hcyl_eq]
          refine T.treeCylinder_subset_of_isAncestor hTree ?_
          rw [← (T.mem_treeCylinder_iff o' x ω).mp hω]
          exact (T.isDownray_rayFrom hTree o' ω).isAncestor_of_le (by omega)
        refine Set.mem_iUnion.mpr ⟨⟨z, hsub⟩, ?_⟩
        rw [← hcyl_eq, T.mem_treeCylinder_iff, hdz]
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hω; exact z.property hz
    rw [heq]
    exact MeasurableSet.iUnion fun z ↦ MeasurableSpace.measurableSet_generateFrom ⟨z.val, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨u, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨o, u, rfl⟩

private lemma eq_zero_ae_of_integral_helgasonKernel_on_treeBoundary_eq_zero {V : Type*}
    (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (s : ℝ) {f : T.TreeBoundary → ℂ}
    (hf : Integrable f (T.harmonicMeasure o))
    (horth : ∀ u : V, ∫ ω, f ω * T.helgasonKernel q o u (ω, s) ∂(T.harmonicMeasure o) = 0) :
    f =ᵐ[T.harmonicMeasure o] 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hcyl : ∀ u : V, ∫ ω in T.treeCylinder o u, f ω ∂(T.harmonicMeasure o) = 0 := by
    intro u
    rcases eq_or_ne u o with hu_eq | hu
    · rw [hu_eq, T.treeCylinder_self hTree, MeasureTheory.setIntegral_univ]
      have hk0 : ∀ ω, T.helgasonKernel q o o (ω, s) = 1 := fun ω ↦ by simp [helgasonKernel_def]
      simpa [hk0] using horth o
    · let u' := hTree.treeParent o u
      let α : ℂ := (q : ℂ) ^ (-(1 / 2 - Complex.I * (s : ℂ)))
      let c : ℂ := (((q : ℝ) ^ ((T.dist o u : ℝ) / 2) : ℝ) : ℂ) *
        (1 - (q : ℂ) ^ ((-1 : ℂ) + (2 : ℝ) * Complex.I * (s : ℂ))) *
        Complex.exp (-Complex.I * (T.dist o u : ℂ) * (s : ℂ) * (Real.log q : ℂ))
      have hc_ne : c ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
        · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq0 _).ne'
        · rw [sub_ne_zero, ne_comm]; intro heq
          have hnorm : ‖(q : ℂ) ^ ((-1 : ℂ) + (2 : ℝ) * Complex.I * (s : ℂ))‖ < 1 := by
            rw [cpow_q_eq_exp hq, Complex.norm_exp]
            have hre : (((-1 : ℂ) + (2 : ℝ) * Complex.I * (s : ℂ)) * (Real.log q : ℂ)).re =
                -(Real.log q) := by
              simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.one_re,
                Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
              ring
            rw [hre, Real.exp_lt_one_iff]
            linarith [Real.log_pos (by exact_mod_cast (show 1 < q by omega) : (1 : ℝ) < q)]
          rw [heq, norm_one] at hnorm; exact lt_irrefl 1 hnorm
      have hint_u : Integrable (fun ω ↦ f ω * T.helgasonKernel q o u (ω, s))
          (T.harmonicMeasure o) :=
        integrable_mul_bdd hf
          ((T.measurable_helgasonKernel hTree q o u).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (fun ω ↦ T.norm_helgasonKernel_le (by omega) o u (ω, s))
      have hint_u' : Integrable (fun ω ↦ α * (f ω * T.helgasonKernel q o u' (ω, s)))
          (T.harmonicMeasure o) :=
        (integrable_mul_bdd hf
          ((T.measurable_helgasonKernel hTree q o u').comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (fun ω ↦ T.norm_helgasonKernel_le (by omega) o u' (ω, s))).const_mul α
      have hsub : (∫ ω, f ω * T.helgasonKernel q o u (ω, s) ∂(T.harmonicMeasure o)) -
          (∫ ω, α * (f ω * T.helgasonKernel q o u' (ω, s)) ∂(T.harmonicMeasure o)) =
          c * ∫ ω in T.treeCylinder o u, f ω ∂(T.harmonicMeasure o) := by
        rw [← MeasureTheory.integral_sub hint_u hint_u']
        have heq : (fun ω ↦ f ω * T.helgasonKernel q o u (ω, s) -
            α * (f ω * T.helgasonKernel q o u' (ω, s))) =
            fun ω ↦ (T.treeCylinder o u).indicator (fun ω' ↦ c * f ω') ω := funext fun ω ↦ by
          have hdiff := helgasonKernel_sub_parent_eq_indicator hTree hq o hu ω s
          have hfac : f ω * T.helgasonKernel q o u (ω, s) -
              α * (f ω * T.helgasonKernel q o u' (ω, s)) =
              f ω * (T.helgasonKernel q o u (ω, s) - α * T.helgasonKernel q o u' (ω, s)) := by
            ring
          rw [hfac, hdiff]
          by_cases hω : ω ∈ T.treeCylinder o u
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; dsimp only [c]; ring
          · simp [hω]
        rw [heq, MeasureTheory.integral_indicator (T.measurableSet_treeCylinder o u),
          MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_const_mul, horth u, horth u', mul_zero, sub_zero] at hsub
      exact (mul_eq_zero.mp hsub.symm).resolve_left hc_ne
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ ↦ ?_
  refine MeasurableSpace.induction_on_inter
    (measurableSpace_treeBoundary_eq_generateFrom_root T hTree hReg o)
    (isPiSystem_treeCylinder hTree o) (by simp)
    (fun t ⟨u, hu⟩ ↦ hu ▸ hcyl u)
    (fun A hA hAint ↦ by
      have hcompl : ∫ ω in Aᶜ, f ω ∂(T.harmonicMeasure o) =
          (∫ ω, f ω ∂(T.harmonicMeasure o)) - ∫ ω in A, f ω ∂(T.harmonicMeasure o) := by
        rw [← MeasureTheory.integral_add_compl hA hf]; ring
      have huniv : ∫ ω, f ω ∂(T.harmonicMeasure o) = 0 := by
        simpa [T.treeCylinder_self hTree] using hcyl o
      rw [hcompl, huniv, hAint, sub_zero])
    (fun g hdisj hgm hgint ↦ by
      rw [MeasureTheory.integral_iUnion hgm hdisj hf.integrableOn]; simp [hgint]) E hE

/-- $L^1$-annihilator uniqueness for the Helgason kernel on
`(T.harmonicMeasure o).prod (plancherelMeasure q)`: if
$\int_{\Omega \times \mathbb{R}} F(\omega, s)\,\psi_{x,\omega,s}\,d(\nu_o \otimes \mu) = 0$
for all vertices $x \in V$, then $F = 0$ almost everywhere. -/
theorem eq_zero_ae_of_integral_helgasonKernel_eq_zero {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {F : T.TreeBoundary × ℝ → ℂ}
    (hF : Integrable F ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)))
    (horth : ∀ x : V, ∫ p, F p * T.helgasonKernel q o x p
      ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) = 0) :
    (F =ᵐ[(T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)] 0) := by
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg o
  have := ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq
  have hsfΩ : SFinite (T.harmonicMeasure o) := inferInstance
  obtain ⟨φ, _⟩ := T.exists_iso_regularTreeBranchGraph hTree hReg o
  have : Countable V := Function.Injective.countable φ.symm.injective
  have hmarg : ∀ u : V, (fun s : ℝ ↦
      ∫ ω, F (ω, s) * T.helgasonKernel q o u (ω, s) ∂(T.harmonicMeasure o)) =ᵐ[
        ProbabilityTheory.plancherelMeasure q] 0 := by
    intro u
    have hprod_int : Integrable (fun p : T.TreeBoundary × ℝ ↦ F p * T.helgasonKernel q o u p)
        ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
      integrable_mul_bdd hF (T.measurable_helgasonKernel hTree q o u).aestronglyMeasurable
        (T.norm_helgasonKernel_le (by omega) o u)
    refine ae_eq_zero_of_integral_sphericalFun_mul_eq_zero hq hprod_int.integral_prod_right
      fun n ↦ ?_
    have hcard_ne : ((hTree.levelFinset u n).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [T.card_treeSphere hTree hReg u n]; split_ifs <;> positivity)
    have hsum_zero : ∑ x ∈ hTree.levelFinset u n,
        ∫ p, F p * T.helgasonKernel q o x p
          ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ horth x
    rw [← MeasureTheory.integral_finsetSum _ (fun x _ ↦
      integrable_mul_bdd hF (T.measurable_helgasonKernel hTree q o x).aestronglyMeasurable
        (T.norm_helgasonKernel_le (by omega) o x))] at hsum_zero
    have hrew : (fun p : T.TreeBoundary × ℝ ↦ ∑ x ∈ hTree.levelFinset u n,
          F p * T.helgasonKernel q o x p) =
        fun p ↦ ((hTree.levelFinset u n).card : ℂ) *
          ((F p * T.helgasonKernel q o u p) * (sphericalFun q p.2 n : ℂ)) := funext fun p ↦ by
      rw [← Finset.mul_sum, sum_levelFinset_helgasonKernel T hq hTree hReg o u n p.1 p.2]; ring
    have hsph_int : Integrable
        (fun p : T.TreeBoundary × ℝ ↦ (F p * T.helgasonKernel q o u p) * (sphericalFun q p.2 n : ℂ))
        ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
      integrable_mul_bdd hprod_int
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_sphericalFun q n).measurable.comp measurable_snd)).aestronglyMeasurable
        (C := sphericalFun q 0 n) fun p ↦ by
          simp only [Complex.norm_real, Real.norm_eq_abs]
          exact abs_sphericalFun_le (by omega) p.2 n
    rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_prod _ hsph_int] at hsum_zero
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun ω s ↦ (F (ω, s) * T.helgasonKernel q o u (ω, s)) * (sphericalFun q s n : ℂ))
      hsph_int
    simp_rw [MeasureTheory.integral_mul_const] at hswap
    rw [hswap] at hsum_zero
    exact (mul_eq_zero.mp hsum_zero).resolve_left hcard_ne
  have hs_all : ∀ᵐ s ∂(ProbabilityTheory.plancherelMeasure q),
      (fun ω ↦ F (ω, s)) =ᵐ[T.harmonicMeasure o] 0 := by
    filter_upwards [hF.prod_left_ae, ae_all_iff.mpr hmarg] with s hFs horth_s
    exact eq_zero_ae_of_integral_helgasonKernel_on_treeBoundary_eq_zero T hq hTree hReg o s
      hFs horth_s
  let F' : T.TreeBoundary × ℝ → ℂ := hF.aestronglyMeasurable.mk F
  have hFF' : (F =ᵐ[(T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)] F') :=
    hF.aestronglyMeasurable.ae_eq_mk
  let G : T.TreeBoundary × ℝ → ℂ := fun p ↦ F' p - F p
  have hG : Integrable G ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
    (hF.congr hFF').sub hF
  have hG_int : ∫ s, (∫ ω, ‖G (ω, s)‖ ∂(T.harmonicMeasure o))
      ∂(ProbabilityTheory.plancherelMeasure q) = 0 := by
    rw [← MeasureTheory.integral_prod_symm _ hG.norm]
    exact MeasureTheory.integral_eq_zero_of_ae (hFF'.mono fun p hp ↦ by simp [G, hp])
  have hF'_slice : ∀ᵐ s ∂(ProbabilityTheory.plancherelMeasure q),
      (fun ω ↦ F' (ω, s)) =ᵐ[T.harmonicMeasure o] 0 := by
    have h1 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hG.norm.integral_prod_right).mp hG_int
    filter_upwards [hs_all, h1, hG.prod_left_ae] with s hs1 hs hGs
    have h2 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hGs.norm).mp hs
    filter_upwards [hs1, h2] with ω h1 h2
    have hsub : F' (ω, s) - F (ω, s) = 0 := norm_eq_zero.mp h2
    linear_combination hsub + h1
  have hF'_zero :
      (F' =ᵐ[(T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)] 0) := by
    have hmeas : MeasurableSet {p : T.TreeBoundary × ℝ | F' p = 0} :=
      hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
    have hswap_meas : MeasurableSet {z : ℝ × T.TreeBoundary | F' (z.2, z.1) = 0} :=
      (measurable_snd.prodMk measurable_fst) hmeas
    have hprod_swap : (∀ᵐ z ∂((ProbabilityTheory.plancherelMeasure q).prod
        (T.harmonicMeasure o)), F' (z.2, z.1) = 0) :=
      (@MeasureTheory.Measure.ae_prod_iff_ae_ae _ _ _ _
        (ProbabilityTheory.plancherelMeasure q) (T.harmonicMeasure o) hsfΩ _ hswap_meas).mpr
        hF'_slice
    rw [← MeasureTheory.Measure.prod_swap (μ := T.harmonicMeasure o)
      (ν := ProbabilityTheory.plancherelMeasure q)] at hprod_swap
    exact MeasureTheory.ae_of_ae_map measurable_swap.aemeasurable hprod_swap
  exact hFF'.trans hF'_zero

/-- The Helgason kernel $p \mapsto q^{(1/2 - i p_2) h_{p_1}(x)}$ as an element of
$L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu; \mathbb{C})$. -/
def helgasonKernelLp {V : Type*} (T : SimpleGraph V) (q : ℕ) (o x : V) :
    MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
  classical
  exact if h : MemLp (T.helgasonKernel q o x) 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) then
    h.toLp (T.helgasonKernel q o x)
  else 0

/-- Definitional unfolding of `SimpleGraph.helgasonKernelLp`. -/
theorem helgasonKernelLp_def {V : Type*} (T : SimpleGraph V) (q : ℕ) (o x : V) :
    T.helgasonKernelLp q o x =
      @dite _ (MemLp (T.helgasonKernel q o x) 2
          ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)))
        (Classical.propDecidable _)
        (fun h ↦ h.toLp (T.helgasonKernel q o x)) (fun _ ↦ 0) := by
  classical
  unfold helgasonKernelLp; congr

private lemma memLp_helgasonKernel {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) :
    MemLp (T.helgasonKernel q o x) 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg o
  have := ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq
  exact MemLp.of_bound (T.measurable_helgasonKernel hTree q o x).aestronglyMeasurable
    ((q : ℝ) ^ ((T.dist o x : ℝ) / 2))
    (Filter.Eventually.of_forall (T.norm_helgasonKernel_le (by omega) o x))

private lemma helgasonKernelLp_coeFn_ae {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) :
    ((T.helgasonKernelLp q o x : T.TreeBoundary × ℝ → ℂ) =ᵐ[
      (T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)]
      T.helgasonKernel q o x) := by
  have hmem := memLp_helgasonKernel T hq hTree hReg o x
  rw [helgasonKernelLp_def]; split_ifs; exact hmem.coeFn_toLp

private lemma inner_helgasonKernelLp {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] [DecidableEq V] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x y : V) :
    ⟪T.helgasonKernelLp q o x, T.helgasonKernelLp q o y⟫_ℂ = if x = y then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : ((fun p : T.TreeBoundary × ℝ ↦
        ⟪(T.helgasonKernelLp q o x : T.TreeBoundary × ℝ → ℂ) p,
          (T.helgasonKernelLp q o y : T.TreeBoundary × ℝ → ℂ) p⟫_ℂ) =ᵐ[
        (T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)]
      fun p ↦ starRingEnd ℂ
        (T.helgasonKernel q o x p * starRingEnd ℂ (T.helgasonKernel q o y p))) := by
    filter_upwards [helgasonKernelLp_coeFn_ae T hq hTree hReg o x,
      helgasonKernelLp_coeFn_ae T hq hTree hReg o y] with p hx hy
    rw [hx, hy, RCLike.inner_apply, map_mul, starRingEnd_self_apply, mul_comm]
  have hconj_int : (∫ a : T.TreeBoundary × ℝ,
        starRingEnd ℂ (T.helgasonKernel q o x a * starRingEnd ℂ (T.helgasonKernel q o y a))
          ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) =
      starRingEnd ℂ (∫ a : T.TreeBoundary × ℝ,
        T.helgasonKernel q o x a * starRingEnd ℂ (T.helgasonKernel q o y a)
          ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) :=
    ContinuousLinearMap.integral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (T.integrable_helgasonKernel_conj_mul hq hTree hReg o x y)
  rw [MeasureTheory.integral_congr_ae hcongr, hconj_int,
    T.integral_helgasonKernel_conj_mul hq hTree hReg o x y]
  by_cases hxy : x = y <;> simp [hxy]

/-- Orthonormality of $\{ \psi_{x,\cdot,\cdot} \}_{x \in V}$ in
$L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu; \mathbb{C})$. -/
theorem orthonormal_helgasonKernelLp {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    Orthonormal ℂ (T.helgasonKernelLp q o) := by
  classical
  rw [orthonormal_iff_ite]; exact fun x y ↦ inner_helgasonKernelLp T hq hTree hReg o x y

/-- Completeness of $\{ \psi_{x,\cdot,\cdot} \}_{x \in V}$ in
$L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu; \mathbb{C})$: the orthogonal complement of
its linear span is trivial. -/
theorem orthogonal_span_helgasonKernelLp_eq_bot {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    (Submodule.span ℂ (Set.range (T.helgasonKernelLp q o)))ᗮ = ⊥ := by
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg o
  have := ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq
  refine le_antisymm ?_ bot_le
  intro F hF
  rw [Submodule.mem_bot]
  have horth : ∀ x : V, ∫ p, starRingEnd ℂ ((F : T.TreeBoundary × ℝ → ℂ) p) *
      T.helgasonKernel q o x p
      ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) = 0 := by
    intro x
    have h0 : ⟪F, T.helgasonKernelLp q o x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ F).mp hF _ (Submodule.subset_span ⟨x, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0
    have hcongr : ((fun p : T.TreeBoundary × ℝ ↦
          ⟪(F : T.TreeBoundary × ℝ → ℂ) p,
            (T.helgasonKernelLp q o x : T.TreeBoundary × ℝ → ℂ) p⟫_ℂ) =ᵐ[
          (T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)]
        fun p ↦ starRingEnd ℂ ((F : T.TreeBoundary × ℝ → ℂ) p) * T.helgasonKernel q o x p) := by
      filter_upwards [helgasonKernelLp_coeFn_ae T hq hTree hReg o x] with p hx
      rw [hx, RCLike.inner_apply, mul_comm]
    rwa [MeasureTheory.integral_congr_ae hcongr] at h0
  have hF_int : Integrable (fun p : T.TreeBoundary × ℝ ↦
      starRingEnd ℂ ((F : T.TreeBoundary × ℝ → ℂ) p))
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp ((Lp.memLp F).integrable one_le_two)
  have hae := T.eq_zero_ae_of_integral_helgasonKernel_eq_zero hq hTree hReg o hF_int horth
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hae, Lp.coeFn_zero ℂ 2
    ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))] with p hp h0
  rw [h0]; exact star_eq_zero.mp (by simpa using hp)

/-- Complete orthonormal Hilbert basis $\{ \psi_{x,\cdot,\cdot} \}_{x \in V}$ of
$L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu; \mathbb{C})$ on a $(q + 1)$-regular tree
(`q ≥ 2`). -/
def helgasonHilbertBasis {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    HilbertBasis V ℂ (MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) :=
  HilbertBasis.mkOfOrthogonalEqBot (T.orthonormal_helgasonKernelLp hq hTree hReg o)
    (T.orthogonal_span_helgasonKernelLp_eq_bot hq hTree hReg o)

/-- Definitional unfolding of `SimpleGraph.helgasonHilbertBasis`. -/
theorem helgasonHilbertBasis_def {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    T.helgasonHilbertBasis hq hTree hReg o =
      HilbertBasis.mkOfOrthogonalEqBot (T.orthonormal_helgasonKernelLp hq hTree hReg o)
        (T.orthogonal_span_helgasonKernelLp_eq_bot hq hTree hReg o) := by
  unfold helgasonHilbertBasis; rfl

/-- Evaluation of `SimpleGraph.helgasonHilbertBasis` at a vertex `x` gives
`SimpleGraph.helgasonKernelLp`. -/
@[simp, grind =]
theorem helgasonHilbertBasis_apply {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) :
    T.helgasonHilbertBasis hq hTree hReg o x = T.helgasonKernelLp q o x := by
  rw [helgasonHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Unitary Plancherel equivalence
$\ell^2(V; \mathbb{C}) \simeq_{\mathrm{li}}
L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu; \mathbb{C})$
induced by the Helgason kernel on a $(q + 1)$-regular homogeneous tree (`q ≥ 2`). -/
def helgasonEquiv {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    lp (fun _ : V ↦ ℂ) 2 ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
  (T.helgasonHilbertBasis hq hTree hReg o).repr.symm

/-- Definitional unfolding of `SimpleGraph.helgasonEquiv`. -/
theorem helgasonEquiv_def {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    T.helgasonEquiv hq hTree hReg o =
      (T.helgasonHilbertBasis hq hTree hReg o).repr.symm := by
  unfold helgasonEquiv; rfl

/-- Action of `SimpleGraph.helgasonEquiv` on a single-vertex Dirac element `lp.single 2 x c`. -/
theorem helgasonEquiv_single {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] [DecidableEq V] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (c : ℂ) :
    T.helgasonEquiv hq hTree hReg o (lp.single 2 x c) = c • T.helgasonKernelLp q o x := by
  have hsingle : lp.single (E := fun _ : V ↦ ℂ) 2 x c = c • lp.single 2 x 1 := by
    ext y; by_cases hy : y = x <;> simp [hy]
  rw [helgasonEquiv_def, hsingle, map_smul, HilbertBasis.repr_symm_single,
    helgasonHilbertBasis_apply]

/-- On finitely supported vectors $g \in \ell^2(V)$ agreeing with $f : V \to_0 \mathbb{C}$,
`SimpleGraph.helgasonEquiv` agrees almost everywhere with
$(\omega, s) \mapsto \widehat{f}(-s, \omega)$. -/
theorem helgasonEquiv_apply_ae_of_finsupp {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : V →₀ ℂ)
    (g : lp (fun _ : V ↦ ℂ) 2) (hg : ∀ x : V, g x = f x) :
    (((T.helgasonEquiv hq hTree hReg o g : MeasureTheory.Lp ℂ 2
        ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) :
        T.TreeBoundary × ℝ → ℂ) =ᵐ[(T.harmonicMeasure o).prod
          (ProbabilityTheory.plancherelMeasure q)]
      fun p ↦ T.helgasonTransform q o f (-p.2) p.1) := by
  classical
  have hg_sum : g = ∑ x ∈ f.support, lp.single 2 x (f x) := by
    ext y; rw [hg y]
    have hsum_apply : ∀ s : Finset V,
        (∑ x ∈ s, lp.single (E := fun _ : V ↦ ℂ) 2 x (f x)) y =
          ∑ x ∈ s, (lp.single (E := fun _ : V ↦ ℂ) 2 x (f x)) y := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    rw [hsum_apply]
    by_cases hy : y ∈ f.support
    · rw [Finset.sum_eq_single y (fun _ _ hxy ↦ by simp [hxy]) (fun h ↦ (h hy).elim)]; simp
    · rw [Finsupp.notMem_support_iff.mp hy, Finset.sum_eq_zero]
      exact fun x hx ↦ by simp [show y ≠ x from fun h ↦ hy (h ▸ hx)]
  rw [hg_sum, map_sum]; simp_rw [T.helgasonEquiv_single hq hTree hReg o]
  have hsum_ae : ∀ s : Finset V, (((∑ x ∈ s, f x • T.helgasonKernelLp q o x :
        MeasureTheory.Lp ℂ 2
          ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) :
        T.TreeBoundary × ℝ → ℂ) =ᵐ[
      (T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)]
      fun p ↦ ∑ x ∈ s, f x * T.helgasonKernel q o x p) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero _ _ _
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a • T.helgasonKernelLp q o a)
          (∑ x ∈ s, f x • T.helgasonKernelLp q o x),
        Lp.coeFn_smul (f a) (T.helgasonKernelLp q o a),
        helgasonKernelLp_coeFn_ae T hq hTree hReg o a, ih] with p hadd hsmul hka hs
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hka, hs, smul_eq_mul]
  filter_upwards [hsum_ae f.support] with p hp
  rw [hp, T.helgasonTransform_def, tsum_eq_sum (s := f.support)
    (fun y hy ↦ by simp [Finsupp.notMem_support_iff.mp hy])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [helgasonKernel_def]; congr 2; ring

/-- Coordinate formula for the inverse Plancherel map `(T.helgasonEquiv ...).symm Φ x`. -/
theorem helgasonEquiv_symm_apply {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    (Φ : MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) (x : V) :
    (T.helgasonEquiv hq hTree hReg o).symm Φ x =
      ∫ p, starRingEnd ℂ (T.helgasonKernel q o x p) * Φ p
        ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
  rw [helgasonEquiv_def, LinearIsometryEquiv.symm_symm, HilbertBasis.repr_apply_apply,
    helgasonHilbertBasis_apply, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [helgasonKernelLp_coeFn_ae T hq hTree hReg o x] with p hp
  rw [hp, RCLike.inner_apply, mul_comm]

/-- Inner-product preservation (Plancherel identity) for `SimpleGraph.helgasonEquiv`. -/
theorem inner_helgasonEquiv {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f g : lp (fun _ : V ↦ ℂ) 2) :
    ⟪T.helgasonEquiv hq hTree hReg o f, T.helgasonEquiv hq hTree hReg o g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (T.helgasonEquiv hq hTree hReg o).inner_map_map f g

/-- Norm preservation (Parseval identity) for `SimpleGraph.helgasonEquiv`. -/
theorem norm_helgasonEquiv {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖T.helgasonEquiv hq hTree hReg o f‖ = ‖f‖ :=
  (T.helgasonEquiv hq hTree hReg o).norm_map f

/-- Non-vacuity witness instantiating the Plancherel probability measure and the unitary
equivalence `SimpleGraph.helgasonEquiv` on the cubic tree `SimpleGraph.regularTreeGraph 3`
(`q = 2`). -/
theorem cubicTree_helgasonEquiv_witness :
    IsProbabilityMeasure (ProbabilityTheory.plancherelMeasure 2) ∧
      ∀ f : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2,
        ‖(regularTreeGraph 3).helgasonEquiv le_rfl (isTree_regularTreeGraph 3)
          (isRegularOfDegree_regularTreeGraph 3) (regularTreeRoot 3) f‖ = ‖f‖ :=
  ⟨ProbabilityTheory.isProbabilityMeasure_plancherelMeasure le_rfl,
    fun f ↦ (regularTreeGraph 3).norm_helgasonEquiv le_rfl (isTree_regularTreeGraph 3)
      (isRegularOfDegree_regularTreeGraph 3) (regularTreeRoot 3) f⟩

end SimpleGraph

end
