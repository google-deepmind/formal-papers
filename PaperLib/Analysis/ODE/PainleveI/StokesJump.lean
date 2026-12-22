module

public import PaperLib.Analysis.ODE.PainleveI.ComplexTritronquee

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

/-!
# Five-Fold Rotational Symmetry and 1D Liouville–Green Stokes Jump for Painlevé I

Starting from the holomorphic Boutroux tritronquée solution $y_0$ constructed in
`PaperLib.Analysis.ODE.PainleveI.ComplexTritronquee`, this module constructs the rotated branches
$y_{\pm 1}$ and establishes the exact exponential Stokes jump asymptotics along $(x_0, \infty)$:

1. **Five-fold rotational symmetry (`rotOmega`, `rotTritronquee`, `rotTritronqueeConj`)**:
   defining $\omega = e^{2\pi i / 5}$, $y_1(z) = \omega^2 y_0(\omega z)$, and
   $y_{-1}(z) = \bar{\omega}^2 y_0(\bar{\omega} z)$, both $y_{\pm 1}$ solve $y'' = 6 y^2 - z$
   on a sector containing $(x_0, \infty)$, satisfy $y_{-1}(x) = \overline{y_1(x)}$ on
   $(x_0, \infty)$, and share the all-orders positive-branch expansion $Y_N^{(+1)}(x)$.
2. **Elementary 1D Liouville–Green asymptotics (`liouville_green_real_ode`)**:
   the purely imaginary difference $d(x) = y_1(x) - y_{-1}(x)$ transforms in the Boutroux variable
   $t = \frac{4}{5} 24^{1/4} x^{5/4}$ to a real solution $a''(t) = (1 + q(t)) a(t)$ with
   $|q(t)| \le C / t^2$ and $a(t) \to 0$, yielding a purely imaginary Stokes amplitude
   $c \in i\mathbb{R}$ with $x^{1/8} e^{t(x)} (y_1(x) - y_{-1}(x)) \to c$ and
   $x^{-1/8} e^{t(x)} (y_1'(x) - y_{-1}'(x)) \to -24^{1/4} c$.

## References

* O. Costin, *On Borel summation and Stokes phenomena for rank-$1$ nonlinear systems of ordinary
  differential equations*, *Duke Math. J.* **93** (1998), no. 2, 289–344,
  DOI: 10.1215/S0012-7094-98-09311-5.
* N. Joshi and A. V. Kitaev, *On Boutroux's tritronquée solutions of the first Painlevé equation*,
  *Stud. Appl. Math.* **107** (2001), no. 3, 253–291, DOI: 10.1111/1467-9590.00187 (MR1854431).
-/

public section

namespace PaperLib.Analysis.PainleveI

open Complex Filter MeasureTheory Set PaperLib.Analysis.ODE.PainleveI
open scoped Topology Interval

/-! ### 1. Five-Fold Rotation and Positive-Branch Tritronquée Pair -/

section FiveFoldRotation

/-- Primitive fifth root of unity $\omega = e^{2\pi i / 5}$. -/
noncomputable def rotOmega : ℂ := Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)

/-- First rotated tritronquée branch $y_1(z) = \omega^2 y_0(\omega z)$. -/
noncomputable def rotTritronquee (y₀ : ℂ → ℂ) (z : ℂ) : ℂ :=
  rotOmega ^ 2 * y₀ (rotOmega * z)

/-- Conjugate rotated tritronquée branch $y_{-1}(z) = \bar{\omega}^2 y_0(\bar{\omega} z)$. -/
noncomputable def rotTritronqueeConj (y₀ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (starRingEnd ℂ rotOmega) ^ 2 * y₀ (starRingEnd ℂ rotOmega * z)

lemma rotOmega_def :
    rotOmega = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by rfl

lemma rotTritronquee_def (y₀ : ℂ → ℂ) (z : ℂ) :
    rotTritronquee y₀ z = rotOmega ^ 2 * y₀ (rotOmega * z) := by rfl

lemma rotTritronqueeConj_def (y₀ : ℂ → ℂ) (z : ℂ) :
    rotTritronqueeConj y₀ z = (starRingEnd ℂ rotOmega) ^ 2 * y₀ (starRingEnd ℂ rotOmega * z) := by
  rfl

lemma norm_rotOmega : ‖rotOmega‖ = 1 := by
  rw [rotOmega_def, Complex.norm_exp_ofReal_mul_I]

lemma rotOmega_ne_zero : rotOmega ≠ 0 := by
  rw [rotOmega_def]; exact Complex.exp_ne_zero _

@[simp] lemma rotOmega_pow_five : rotOmega ^ 5 = 1 := by
  rw [rotOmega_def, ← exp_natCast_mul]
  have h : (5 : ℕ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma conj_rotOmega : starRingEnd ℂ rotOmega =
    Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
  rw [rotOmega_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

lemma conj_rotOmega_mul_rotOmega : starRingEnd ℂ rotOmega * rotOmega = 1 := by
  rw [conj_rotOmega, rotOmega_def, ← Complex.exp_add]
  have h : ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h, Complex.exp_zero]

lemma rotOmega_mul_conj_rotOmega : rotOmega * starRingEnd ℂ rotOmega = 1 := by
  rw [mul_comm, conj_rotOmega_mul_rotOmega]

lemma norm_conj_rotOmega : ‖starRingEnd ℂ rotOmega‖ = 1 := by
  rw [Complex.norm_conj, norm_rotOmega]

lemma conj_rotOmega_pow_five : (starRingEnd ℂ rotOmega) ^ 5 = 1 := by
  rw [← map_pow, rotOmega_pow_five, map_one]

/-- Rotating a holomorphic Painlevé I solution by any 5th root of unity $\zeta$ via
$z \mapsto \zeta^2 y(\zeta z)$ preserves the Painlevé I ODE. -/
lemma isComplexPainleveIOn_rot {y : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hy : IsComplexPainleveIOn y U) {ζ : ℂ} (hζ5 : ζ ^ 5 = 1)
    (hmap : ∀ z ∈ V, ζ * z ∈ U) :
    IsComplexPainleveIOn (fun z ↦ ζ ^ 2 * y (ζ * z)) V := by
  have hdiff : DifferentiableOn ℂ (fun z ↦ ζ ^ 2 * y (ζ * z)) V := by
    intro z hz
    have hd : HasDerivAt (fun w ↦ y (ζ * w)) (deriv y (ζ * z) * (ζ * 1)) z := by
      have hy' := (hy.differentiableOn.differentiableAt (hU.mem_nhds (hmap z hz))).hasDerivAt
      exact hy'.comp z ((hasDerivAt_id z).const_mul ζ)
    exact (hd.const_mul (ζ ^ 2)).differentiableAt.differentiableWithinAt
  rw [isComplexPainleveIOn_iff]
  refine ⟨hdiff, fun z hz ↦ ?_⟩
  have h1 : ∀ w ∈ V, deriv (fun u ↦ ζ ^ 2 * y (ζ * u)) w = ζ ^ 3 * deriv y (ζ * w) := by
    intro w hw
    have hy' := (hy.differentiableOn.differentiableAt (hU.mem_nhds (hmap w hw))).hasDerivAt
    have hd : HasDerivAt (fun u ↦ ζ ^ 2 * y (ζ * u)) (ζ ^ 2 * (deriv y (ζ * w) * (ζ * 1))) w :=
      (hy'.comp w ((hasDerivAt_id w).const_mul ζ)).const_mul (ζ ^ 2)
    rw [hd.deriv]; ring
  have hev : deriv (fun u ↦ ζ ^ 2 * y (ζ * u)) =ᶠ[𝓝 z] fun w ↦ ζ ^ 3 * deriv y (ζ * w) := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact h1 w hw
  have hy'' : HasDerivAt (deriv y) (deriv (deriv y) (ζ * z)) (ζ * z) :=
    ((hy.differentiableOn.deriv hU).differentiableAt (hU.mem_nhds (hmap z hz))).hasDerivAt
  have hd2 : HasDerivAt (fun w ↦ ζ ^ 3 * deriv y (ζ * w))
      (ζ ^ 3 * (deriv (deriv y) (ζ * z) * (ζ * 1))) z :=
    (hy''.comp z ((hasDerivAt_id z).const_mul ζ)).const_mul (ζ ^ 3)
  rw [hev.deriv_eq, hd2.deriv, hy.deriv_deriv_eq (hmap z hz)]
  calc ζ ^ 3 * ((6 * y (ζ * z) ^ 2 - ζ * z) * (ζ * 1))
    _ = 6 * (ζ ^ 2 * y (ζ * z)) ^ 2 - ζ ^ 5 * z := by ring
    _ = 6 * (ζ ^ 2 * y (ζ * z)) ^ 2 - z := by rw [hζ5, one_mul]

/-- Exact transformation of the $k$-th formal Painlevé I term under the rotation
$z \mapsto \omega z$ for positive real $x > 0$: negative-branch terms map to positive-branch
terms. -/
lemma rotOmega_sq_mul_complexBranchTerm_neg (k : ℕ) {x : ℝ} (hx : 0 < x) :
    rotOmega ^ 2 * complexBranchTerm (-1) k (rotOmega * (x : ℂ)) =
      complexBranchTerm 1 k (x : ℂ) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hwx : rotOmega * (x : ℂ) =
      Complex.exp (((Real.log x : ℝ) : ℂ) + ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx, rotOmega_def, mul_comm]
  have hlog : Complex.log (rotOmega * (x : ℂ)) =
      ((Real.log x : ℝ) : ℂ) + ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    rw [hwx]
    apply Complex.log_exp
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
      linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
      linarith [Real.pi_pos]
  set r : ℝ := -((5 * (k : ℝ) - 1) / 2)
  have hpow : (rotOmega * (x : ℂ)) ^ (r : ℂ) =
      (x : ℂ) ^ (r : ℂ) * Complex.exp (((2 * Real.pi / 5 * r : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero rotOmega_ne_zero hx_ne), hlog,
      add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
    congr 2; push_cast; ring
  have hphase : rotOmega ^ 2 * Complex.exp (((2 * Real.pi / 5 * r : ℝ) : ℂ) * Complex.I) =
      ((-1 : ℂ) ^ (k + 1)) := by
    rw [rotOmega_def, ← exp_natCast_mul, ← Complex.exp_add]
    have harg : (2 : ℕ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) +
        (((2 * Real.pi / 5 * r : ℝ) : ℂ) * Complex.I) =
        (((1 - (k : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I := by
      dsimp only [r]; push_cast; ring
    rw [harg]
    have hsplit : (((1 - (k : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + -((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg,
      exp_natCast_mul, Complex.exp_pi_mul_I]
    have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [hinv, pow_succ]; ring
  rw [complexBranchTerm_def, complexBranchTerm_def, hpow]
  have hcoeff : complexBranchCoeff (-1) k * ((-1 : ℂ) ^ (k + 1)) = complexBranchCoeff 1 k := by
    rw [complexBranchCoeff_def, complexBranchCoeff_def]
    push_cast
    have hsq : ((-1 : ℂ) ^ (k + 1)) * ((-1 : ℂ) ^ (k + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    calc -(2 / (Real.sqrt 6 : ℂ)) *
          ((-1 : ℂ) ^ (k + 1) * (ODE.painleveIAlpha k : ℂ) *
            (25 / (8 * (Real.sqrt 6 : ℂ))) ^ k) * (-1 : ℂ) ^ (k + 1)
      _ = -(2 / (Real.sqrt 6 : ℂ)) *
            (((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) * (ODE.painleveIAlpha k : ℂ) *
              (25 / (8 * (Real.sqrt 6 : ℂ))) ^ k) := by ring
      _ = -(2 / (Real.sqrt 6 : ℂ)) *
            ((1 : ℂ) ^ (k + 1) * (ODE.painleveIAlpha k : ℂ) *
              (25 / (8 * (Real.sqrt 6 : ℂ))) ^ k) := by rw [hsq, one_pow]
  calc rotOmega ^ 2 * (complexBranchCoeff (-1) k *
        ((x : ℂ) ^ (r : ℂ) * Complex.exp (((2 * Real.pi / 5 * r : ℝ) : ℂ) * Complex.I)))
    _ = (complexBranchCoeff (-1) k *
          (rotOmega ^ 2 * Complex.exp (((2 * Real.pi / 5 * r : ℝ) : ℂ) * Complex.I))) *
          (x : ℂ) ^ (r : ℂ) := by ring
    _ = complexBranchCoeff 1 k * (x : ℂ) ^ (r : ℂ) := by rw [hphase, hcoeff]

lemma rotOmega_sq_mul_complexFormalSum_neg (N : ℕ) {x : ℝ} (hx : 0 < x) :
    rotOmega ^ 2 * complexFormalSum (-1) N (rotOmega * (x : ℂ)) =
      complexFormalSum 1 N (x : ℂ) := by
  simp only [complexFormalSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ rotOmega_sq_mul_complexBranchTerm_neg k hx

lemma conj_rotTritronquee {y₀ : ℂ → ℂ} {U : Set ℂ}
    (hconj : ∀ z ∈ U, y₀ (starRingEnd ℂ z) = starRingEnd ℂ (y₀ z))
    {x : ℝ} (hx : rotOmega * (x : ℂ) ∈ U) :
    rotTritronqueeConj y₀ (x : ℂ) = starRingEnd ℂ (rotTritronquee y₀ (x : ℂ)) := by
  rw [rotTritronqueeConj_def, rotTritronquee_def, map_mul, map_pow]
  congr 1
  have h1 : starRingEnd ℂ rotOmega * (x : ℂ) = starRingEnd ℂ (rotOmega * (x : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal]
  rw [h1, hconj _ hx]

/-- Open wedge $\{z \in \mathbb{C} : r < \|z\| \wedge |\arg z| < \pi / 15\}$ inside which both
$\omega z$ and $\bar{\omega} z$ lie in $\{|\arg w| \le 7\pi / 15\}$. -/
def posAxisWedge (r : ℝ) : Set ℂ :=
  {z : ℂ | r < ‖z‖ ∧ |z.arg| < Real.pi / 15}

lemma isOpen_posAxisWedge {r : ℝ} (hr : 0 ≤ r) : IsOpen (posAxisWedge r) := by
  have h1 : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hsub : {z : ℂ | r < ‖z‖} ∩ {z : ℂ | |z.arg| < Real.pi / 15} = posAxisWedge r := rfl
  rw [← hsub]
  refine isOpen_iff_mem_nhds.mpr fun z ⟨hzr, hza⟩ ↦ ?_
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hr hzr)
  have hzs : z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    have hpi : z.arg = Real.pi := by
      rw [Complex.arg_eq_pi_iff]
      exact ⟨lt_of_le_of_ne h.1 (fun hre ↦ hz_ne (Complex.ext hre h.2)), h.2⟩
    have hlt : z.arg < Real.pi / 15 := (abs_lt.mp hza).2
    linarith [Real.pi_pos]
  have hcont_arg : ContinuousAt Complex.arg z := Complex.continuousAt_arg hzs
  have hopen_a : {w : ℂ | |w.arg| < Real.pi / 15} ∈ 𝓝 z :=
    (continuous_abs.continuousAt.comp hcont_arg).preimage_mem_nhds (Iio_mem_nhds hza)
  exact Filter.inter_mem (h1.mem_nhds hzr) hopen_a

lemma rotOmega_mul_mem_tritronqueeSector {R r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hsec : ∀ w : ℂ, r₀ ≤ ‖w‖ → |w.arg| ≤ 7 * Real.pi / 15 → w ∈ tritronqueeSector R)
    {z : ℂ} (hz : z ∈ posAxisWedge r₀) :
    rotOmega * z ∈ tritronqueeSector R ∧ starRingEnd ℂ rotOmega * z ∈ tritronqueeSector R := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hz.1.le
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hnorm1 : r₀ ≤ ‖rotOmega * z‖ := by rw [norm_mul, norm_rotOmega, one_mul]; exact hz.1.le
  have hnorm2 : r₀ ≤ ‖starRingEnd ℂ rotOmega * z‖ := by
    rw [norm_mul, norm_conj_rotOmega, one_mul]; exact hz.1.le
  have hz_polar : z = Complex.exp ((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz_pos, Complex.norm_mul_exp_arg_mul_I]
  have harg1 : (rotOmega * z).arg = 2 * Real.pi / 5 + z.arg := by
    have hmul : rotOmega * z =
        Complex.exp ((Real.log ‖z‖ : ℂ) + ((2 * Real.pi / 5 + z.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [rotOmega_def, hz_polar]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hmul, Complex.arg_exp]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr
      ⟨by linarith [(abs_lt.mp hz.2).1, Real.pi_pos],
       by linarith [(abs_lt.mp hz.2).2, Real.pi_pos]⟩
  have harg2 : (starRingEnd ℂ rotOmega * z).arg = -(2 * Real.pi / 5) + z.arg := by
    have hmul : starRingEnd ℂ rotOmega * z =
        Complex.exp ((Real.log ‖z‖ : ℂ) +
          ((-(2 * Real.pi / 5) + z.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [conj_rotOmega, hz_polar]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hmul, Complex.arg_exp]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr
      ⟨by linarith [(abs_lt.mp hz.2).1, Real.pi_pos],
       by linarith [(abs_lt.mp hz.2).2, Real.pi_pos]⟩
  refine ⟨hsec _ hnorm1 ?_, hsec _ hnorm2 ?_⟩
  · rw [harg1, abs_le]
    exact ⟨by linarith [(abs_lt.mp hz.2).1, Real.pi_pos],
      by linarith [(abs_lt.mp hz.2).2, Real.pi_pos]⟩
  · rw [harg2, abs_le]
    exact ⟨by linarith [(abs_lt.mp hz.2).1, Real.pi_pos],
      by linarith [(abs_lt.mp hz.2).2, Real.pi_pos]⟩

end FiveFoldRotation

/-! ### 2. Elementary 1D Liouville–Green Asymptotics -/

section LiouvilleGreen

/-- Elementary 1D Liouville–Green theorem for $a''(t) = (1 + q(t)) a(t)$ on $(t_0, \infty)$:
if $a$ is $C^2$ on $(t_0, \infty)$ with $|q(t)| \le C / t^2$ and $a(t) \to 0$ as $t \to \infty$,
then there exists $L \in \mathbb{R}$ such that $e^t a(t) \to L$ and $e^t a'(t) \to -L$. -/
theorem liouville_green_real_ode {t₀ C : ℝ} (ht₀ : 1 ≤ t₀) (hC : 0 ≤ C)
    {a q : ℝ → ℝ} (ha_cd : ContDiffOn ℝ 2 a (Ioi t₀))
    (hq_cont : ContinuousOn q (Ioi t₀))
    (hode : ∀ t ∈ Ioi t₀, deriv (deriv a) t = (1 + q t) * a t)
    (hq_bound : ∀ t ∈ Ioi t₀, |q t| ≤ C / t ^ 2)
    (ha_zero : Tendsto a atTop (𝓝 0)) :
    ∃ L : ℝ,
      Tendsto (fun t ↦ Real.exp t * a t) atTop (𝓝 L) ∧
      Tendsto (fun t ↦ Real.exp t * deriv a t) atTop (𝓝 (-L)) := by
  let T₁ : ℝ := max (t₀ + 1) (max (2 * C + 2) 4)
  have hT₁_gt : t₀ < T₁ := by
    have : t₀ + 1 ≤ T₁ := le_max_left _ _
    linarith
  have hT₁_4 : 4 ≤ T₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT₁_C : 2 * C + 2 ≤ T₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT₁_pos : 0 < T₁ := by linarith
  -- Step 1: Exponential decay |a t| ≤ M * exp(-t) for all t ≥ T₁ via maximum principle
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t - 2 * C / t)
  have hh_pos : ∀ t : ℝ, 0 < h t := fun t ↦ Real.exp_pos _
  have hh_d1 : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt h ((-1 + 2 * C / t ^ 2) * h t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ -s - 2 * C / s) (-1 + 2 * C / t ^ 2) t := by
      have ha' := (hasDerivAt_id t).neg
      have hb' := (hasDerivAt_inv ht).const_mul (2 * C)
      have hsub := ha'.sub hb'
      refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      ring
    simpa [h, mul_comm] using h1.exp
  have hh_d2 : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (deriv h)
        ((1 - 4 * C / t ^ 2 - 4 * C / t ^ 3 + 4 * C ^ 2 / t ^ 4) * h t) t := by
    intro t ht
    have hev : deriv h =ᶠ[𝓝 t] fun s ↦ (-1 + 2 * C / s ^ 2) * h s := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      exact (hh_d1 s hs).deriv
    have hcoeff : HasDerivAt (fun s ↦ -1 + 2 * C / s ^ 2) (-(4 * C / t ^ 3)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
        hsq.inv (pow_ne_zero 2 ht)
      have hmul := (hinv.const_mul (2 * C)).const_add (-1 : ℝ)
      refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      field_simp; ring
    have hprod := (hcoeff.mul (hh_d1 t ht)).congr_of_eventuallyEq hev
    refine hprod.congr_deriv ?_
    field_simp; ring
  have hh_ineq : ∀ t : ℝ, T₁ ≤ t →
      deriv (deriv h) t ≤ (1 + q t) * h t ∧ 0 < 1 + q t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht
    have ht_mem : t ∈ Ioi t₀ := lt_of_lt_of_le hT₁_gt ht
    have hq := hq_bound t ht_mem
    have hCt2 : C / t ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (pow_pos ht_pos 2)]
      nlinarith
    have hq_ge : 1 - C / t ^ 2 ≤ 1 + q t := by linarith [(abs_le.mp hq).1]
    have h1q_pos : 0 < 1 + q t := by linarith
    refine ⟨?_, h1q_pos⟩
    rw [(hh_d2 t ht_pos.ne').deriv]
    have h4 : 4 * C ^ 2 / t ^ 4 ≤ 2 * C / t ^ 2 := by
      have hrewrite : 4 * C ^ 2 / t ^ 4 = (4 * C / t ^ 2) * (C / t ^ 2) := by ring
      rw [hrewrite]
      have hnn : 0 ≤ 4 * C / t ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hCt2 hnn
      linarith [show 4 * C / t ^ 2 * (1 / 2) = 2 * C / t ^ 2 by ring]
    have h3nn : 0 ≤ 4 * C / t ^ 3 := by positivity
    have hCnn : 0 ≤ C / t ^ 2 := by positivity
    have hfactor : 1 - 4 * C / t ^ 2 - 4 * C / t ^ 3 + 4 * C ^ 2 / t ^ 4 ≤ 1 + q t := by
      have h2C : 4 * C / t ^ 2 - 2 * C / t ^ 2 = 2 * C / t ^ 2 := by ring
      have h1C : C / t ^ 2 ≤ 2 * C / t ^ 2 := by
        rw [show 2 * C / t ^ 2 = 2 * (C / t ^ 2) by ring]; linarith
      linarith
    exact mul_le_mul_of_nonneg_right hfactor (hh_pos t).le
  have hmax_princ : ∀ (u : ℝ → ℝ) (M : ℝ), 0 < M →
      ContDiffOn ℝ 2 u (Ioi t₀) →
      (∀ t ∈ Ioi t₀, deriv (deriv u) t = (1 + q t) * u t) →
      Tendsto u atTop (𝓝 0) →
      u T₁ < M * h T₁ →
      ∀ t : ℝ, T₁ ≤ t → u t ≤ M * h t := by
    intro u M hM hu_cd hu_ode hu_zero huT₁
    let g : ℝ → ℝ := fun t ↦ u t - M * h t
    have hg_zero : Tendsto g atTop (𝓝 0) := by
      have hh0 : Tendsto h atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ -t - 2 * C / t) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ ↦ -t) atTop atBot := tendsto_neg_atTop_atBot
          have h2 : Tendsto (fun t : ℝ ↦ 2 * C / t) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h3 := h1.atBot_add (h2.neg)
          simpa [sub_eq_add_neg] using h3
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using hu_zero.sub (hh0.const_mul M)
    intro t₁ ht₁
    by_contra hgt
    push Not at hgt
    have hg1_pos : 0 < g t₁ := by dsimp [g]; linarith
    have ht₁_gt : T₁ < t₁ := lt_of_le_of_ne ht₁ fun heq ↦ by
      subst heq; linarith
    obtain ⟨T₂, hT₂_gt, hT₂_lt⟩ : ∃ T₂ : ℝ, t₁ < T₂ ∧ g T₂ < g t₁ := by
      have hev := hg_zero.eventually (Iio_mem_nhds hg1_pos)
      obtain ⟨B, hB⟩ := eventually_atTop.mp hev
      exact ⟨max B (t₁ + 1), by linarith [le_max_right B (t₁ + 1)], hB _ (le_max_left _ _)⟩
    have hg_cont : ContinuousOn g (Icc T₁ T₂) := by
      have hsub : Icc T₁ T₂ ⊆ Ioi t₀ := fun s hs ↦ lt_of_lt_of_le hT₁_gt hs.1
      have hh_cont : ContinuousOn h (Icc T₁ T₂) := fun s hs ↦
        (hh_d1 s (lt_of_lt_of_le hT₁_pos hs.1).ne').continuousAt.continuousWithinAt
      exact (hu_cd.continuousOn.mono hsub).sub (hh_cont.const_mul M)
    obtain ⟨ts, hts_mem, hts_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨t₁, ht₁, hT₂_gt.le⟩ hg_cont
    have hgts_pos : 0 < g ts := lt_of_lt_of_le hg1_pos (hts_max ⟨ht₁, hT₂_gt.le⟩)
    have hts_gt : T₁ < ts := lt_of_le_of_ne hts_mem.1 fun heq ↦ by
      rw [← heq] at hgts_pos; dsimp [g] at hgts_pos; linarith
    have hts_lt : ts < T₂ := lt_of_le_of_ne hts_mem.2 fun heq ↦ by
      have hle : g t₁ ≤ g ts := hts_max ⟨ht₁, hT₂_gt.le⟩
      rw [heq] at hle; linarith [hT₂_lt, hle]
    have hts_ioi : ts ∈ Ioi t₀ := lt_trans hT₁_gt hts_gt
    have hts_pos : 0 < ts := lt_trans hT₁_pos hts_gt
    have hu_d1 : ∀ s ∈ Ioi t₀, HasDerivAt u (deriv u s) s := fun s hs ↦
      ((hu_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hs)).hasDerivAt
    have hu_cd1 : ContDiffOn ℝ 1 (deriv u) (Ioi t₀) :=
      hu_cd.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)
    have hu_d2 : HasDerivAt (deriv u) (deriv (deriv u) ts) ts :=
      ((hu_cd1.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hts_ioi)).hasDerivAt
    have hg_d1 : ∀ s ∈ Ioi t₀, HasDerivAt g (deriv u s - M * deriv h s) s := fun s hs ↦ by
      have hs_pos : 0 < s := lt_trans (lt_of_lt_of_le zero_lt_one ht₀) hs
      have hhd := hh_d1 s hs_pos.ne'
      rw [← hhd.deriv] at hhd
      exact (hu_d1 s hs).sub (hhd.const_mul M)
    have hg_d1_zero : deriv g ts = 0 := by
      have hloc : IsLocalMax g ts := hts_max.isLocalMax (Icc_mem_nhds hts_gt hts_lt)
      exact hloc.deriv_eq_zero
    have hev_dg : deriv g =ᶠ[𝓝 ts] fun s ↦ deriv u s - M * deriv h s := by
      filter_upwards [isOpen_Ioi.mem_nhds hts_ioi] with s hs
      exact (hg_d1 s hs).deriv
    have hg_d2 : HasDerivAt (deriv g) (deriv (deriv u) ts - M * deriv (deriv h) ts) ts := by
      have hhd2 := hh_d2 ts hts_pos.ne'
      rw [← hhd2.deriv] at hhd2
      exact (hu_d2.sub (hhd2.const_mul M)).congr_of_eventuallyEq hev_dg
    have hg_d2_pos : 0 < deriv (deriv u) ts - M * deriv (deriv h) ts := by
      have hineq := hh_ineq ts hts_gt.le
      rw [hu_ode ts hts_ioi]
      have : M * deriv (deriv h) ts ≤ M * ((1 + q ts) * h ts) :=
        mul_le_mul_of_nonneg_left hineq.1 hM.le
      have hpos : 0 < (1 + q ts) * g ts := mul_pos hineq.2 hgts_pos
      dsimp [g] at hpos
      linarith
    have hgt_ev : ∀ᶠ s in 𝓝[>] ts, 0 < deriv g s := by
      have h1 := hg_d2.tendsto_slope_zero_right
      rw [hg_d1_zero] at h1
      have h2 := h1.eventually (Ioi_mem_nhds hg_d2_pos)
      rw [eventually_nhdsWithin_iff] at h2 ⊢
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h2
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun s hs hgt_ts ↦ ?_⟩
      have hpos_d : 0 < s - ts := sub_pos.mpr hgt_ts
      have hdist : dist (s - ts) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos_d]
        simpa [Real.dist_eq, abs_of_pos hpos_d] using hs
      have hslope := hδ hdist hpos_d
      simp only [smul_eq_mul, add_sub_cancel, sub_zero] at hslope
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hpos_d)).mp hslope
    rw [eventually_nhdsWithin_iff] at hgt_ev
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hgt_ev
    let δ' : ℝ := min (δ / 2) ((T₂ - ts) / 2)
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
    have hts_add_mem : ts + δ' ∈ Icc T₁ T₂ :=
      ⟨by linarith, by linarith [min_le_right (δ / 2) ((T₂ - ts) / 2)]⟩
    have hmono : StrictMonoOn g (Icc ts (ts + δ')) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · exact hg_cont.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hts_add_mem.2]⟩
      · intro s hs
        rw [interior_Icc] at hs
        refine hδ ?_ hs.1
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2, min_le_left (δ / 2) ((T₂ - ts) / 2)]
    have hlt : g ts < g (ts + δ') := hmono (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith)) (by linarith)
    have hle_max : g (ts + δ') ≤ g ts := hts_max hts_add_mem
    linarith
  let M : ℝ := (|a T₁| + 1) / h T₁
  have hM_pos : 0 < M := div_pos (by positivity) (hh_pos T₁)
  have hM_mul : M * h T₁ = |a T₁| + 1 := div_mul_cancel₀ _ (hh_pos T₁).ne'
  have ha_le : ∀ t : ℝ, T₁ ≤ t → a t ≤ M * h t :=
    hmax_princ a M hM_pos ha_cd hode ha_zero (by rw [hM_mul]; linarith [le_abs_self (a T₁)])
  have hnega_le : ∀ t : ℝ, T₁ ≤ t → -a t ≤ M * h t :=
    hmax_princ (fun t ↦ -a t) M hM_pos ha_cd.neg
      (fun t ht ↦ by
        have hev : deriv (fun s ↦ -a s) =ᶠ[𝓝 t] fun s ↦ -deriv a s :=
          Filter.Eventually.of_forall fun s ↦ deriv.neg
        rw [hev.deriv_eq, show (fun s ↦ -deriv a s) = -(deriv a) by rfl, deriv.neg, hode t ht]
        ring)
      (by simpa using ha_zero.neg)
      (by rw [hM_mul]; linarith [neg_le_abs (a T₁)])
  have ha_exp_bound : ∀ t : ℝ, T₁ ≤ t → |a t| ≤ M * Real.exp (-t) := fun t ht ↦ by
    have hle : |a t| ≤ M * h t := abs_le.mpr ⟨by linarith [hnega_le t ht], ha_le t ht⟩
    have hh_le : h t ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ 2 * C / t := div_nonneg (by linarith) (lt_of_lt_of_le hT₁_pos ht).le
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_left hh_le hM_pos.le)
  -- Step 2: Variation of parameters p(t) = e^t (a - a') / 2, r(t) = e^{-t} (a + a') / 2
  let p : ℝ → ℝ := fun t ↦ Real.exp t * (a t - deriv a t) / 2
  let r : ℝ → ℝ := fun t ↦ Real.exp (-t) * (a t + deriv a t) / 2
  let dp : ℝ → ℝ := fun t ↦ -(1 / 2) * Real.exp t * q t * a t
  let dr : ℝ → ℝ := fun t ↦ (1 / 2) * Real.exp (-t) * q t * a t
  have ha_cd1 : ContDiffOn ℝ 1 (deriv a) (Ioi t₀) :=
    ha_cd.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)
  have hp_deriv : ∀ t ∈ Ioi t₀, HasDerivAt p (dp t) t := by
    intro t ht
    have hd1 : HasDerivAt a (deriv a t) t :=
      ((ha_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hd2 : HasDerivAt (deriv a) (deriv (deriv a) t) t :=
      ((ha_cd1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hprod := ((Real.hasDerivAt_exp t).mul (hd1.sub hd2)).div_const 2
    refine hprod.congr_deriv ?_
    rw [hode t ht]; dsimp [dp]; ring
  have hr_deriv : ∀ t ∈ Ioi t₀, HasDerivAt r (dr t) t := by
    intro t ht
    have hd1 : HasDerivAt a (deriv a t) t :=
      ((ha_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hd2 : HasDerivAt (deriv a) (deriv (deriv a) t) t :=
      ((ha_cd1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hprod := (hexp.mul (hd1.add hd2)).div_const 2
    refine hprod.congr_deriv ?_
    rw [hode t ht]; dsimp [dr]; ring
  have hdp_cont : ContinuousOn dp (Ici T₁) := by
    have hsub : Ici T₁ ⊆ Ioi t₀ := fun s hs ↦ lt_of_lt_of_le hT₁_gt hs
    exact (((continuousOn_const.mul Real.continuous_exp.continuousOn).mul
      (hq_cont.mono hsub)).mul (ha_cd.continuousOn.mono hsub))
  have hdr_cont : ContinuousOn dr (Ici T₁) := by
    have hsub : Ici T₁ ⊆ Ioi t₀ := fun s hs ↦ lt_of_lt_of_le hT₁_gt hs
    exact (((continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (hq_cont.mono hsub)).mul (ha_cd.continuousOn.mono hsub))
  have hdp_bound : ∀ t ∈ Ici T₁, ‖dp t‖ ≤ (C * M / 2) * t ^ (-2 : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht
    have ht_ioi : t ∈ Ioi t₀ := lt_of_lt_of_le hT₁_gt ht
    rw [Real.norm_eq_abs]
    dsimp [dp]
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos t)]
    have h1 := hq_bound t ht_ioi
    have h2 := ha_exp_bound t ht
    have hexp_cancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        pow_two]
    rw [hpow]
    calc 1 / 2 * Real.exp t * |q t| * |a t|
      _ ≤ 1 / 2 * Real.exp t * (C / t ^ 2) * (M * Real.exp (-t)) := by gcongr
      _ = (C * M / 2) * (t ^ 2)⁻¹ * (Real.exp t * Real.exp (-t)) := by ring
      _ = (C * M / 2) * (t ^ 2)⁻¹ := by rw [hexp_cancel, mul_one]
  have hdp_int : IntegrableOn dp (Ioi T₁) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (C * M / 2) * t ^ (-2 : ℝ)) (Ioi T₁) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT₁_pos).const_mul _
    refine hdom.mono'
      ((hdp_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hdp_bound t (Ioi_subset_Ici_self ht)
  let L : ℝ := p T₁ + ∫ s in Ioi T₁, dp s
  have hp_lim : Tendsto p atTop (𝓝 L) := by
    have hint := intervalIntegral_tendsto_integral_Ioi T₁ hdp_int tendsto_id
    have hadd := hint.const_add (p T₁)
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop T₁] with t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hp_deriv s (lt_of_lt_of_le hT₁_gt (by rw [Set.uIcc_of_le ht] at hs; exact hs.1)))
      ((hdp_cont.mono (by rw [Set.uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable)
    dsimp only [id_eq]
    linarith
  -- Step 3: Show r(t) → 0 and |e^{2t} r(t)| ≤ (C * M / 4) / t² → 0
  have ha_eq_pr : ∀ t : ℝ, a t = Real.exp (-t) * p t + Real.exp t * r t := fun t ↦ by
    dsimp [p, r]
    have h1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc a t = 1 * (a t - deriv a t) / 2 + 1 * (a t + deriv a t) / 2 := by ring
      _ = Real.exp (-t) * (Real.exp t * (a t - deriv a t) / 2) +
            Real.exp t * (Real.exp (-t) * (a t + deriv a t) / 2) := by
        have : Real.exp (-t) * (Real.exp t * (a t - deriv a t) / 2) =
            (Real.exp (-t) * Real.exp t) * (a t - deriv a t) / 2 := by ring
        have : Real.exp t * (Real.exp (-t) * (a t + deriv a t) / 2) =
            (Real.exp t * Real.exp (-t)) * (a t + deriv a t) / 2 := by ring
        rw [‹Real.exp (-t) * _ = _›, ‹Real.exp t * _ = _›, h1, h2]
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.exp (-t) * a t) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul ha_zero
    have h2 : Tendsto (fun t ↦ Real.exp (-2 * t) * p t) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ -2 * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.mul hp_lim
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr fun t ↦ ?_
    have h := congrArg (fun x ↦ Real.exp (-t) * x) (ha_eq_pr t)
    have h1' : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2' : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-t) * a t = Real.exp (-2 * t) * p t + r t := by
      calc Real.exp (-t) * a t
        _ = (Real.exp (-t) * Real.exp (-t)) * p t + (Real.exp (-t) * Real.exp t) * r t := by
          rw [h]; ring
        _ = Real.exp (-2 * t) * p t + r t := by rw [h1', h2', one_mul]
    linarith
  have he2r_bound : ∀ t : ℝ, T₁ ≤ t → |Real.exp (2 * t) * r t| ≤ C * M / (4 * t ^ 2) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht
    have hr_le : |r t| ≤ C * M / (4 * t ^ 2) * Real.exp (-2 * t) := by
      have hT_le : ∀ T : ℝ, t ≤ T →
          |r T - r t| ≤ C * M / (4 * t ^ 2) * Real.exp (-2 * t) := by
        intro T hT
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hr_deriv s (lt_of_lt_of_le hT₁_gt
            (ht.trans (by rw [Set.uIcc_of_le hT] at hs; exact hs.1))))
          ((hdr_cont.mono (by
            rw [Set.uIcc_of_le hT]; exact fun s hs ↦ ht.trans hs.1)).intervalIntegrable)
        rw [← hftc]
        have hpt : ∀ s ∈ Icc t T,
            ‖dr s‖ ≤ (C * M / (2 * t ^ 2)) * Real.exp (-2 * s) := by
          intro s hs
          have hs_ge : T₁ ≤ s := ht.trans hs.1
          have hs_ioi : s ∈ Ioi t₀ := lt_of_lt_of_le hT₁_gt hs_ge
          rw [Real.norm_eq_abs]
          dsimp [dr]
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos (-s))]
          have hq := hq_bound s hs_ioi
          have ha := ha_exp_bound s hs_ge
          have hs2 : t ^ 2 ≤ s ^ 2 := by nlinarith [hs.1, ht_pos]
          have hinv : C / s ^ 2 ≤ C / t ^ 2 := div_le_div_of_nonneg_left hC (pow_pos ht_pos 2) hs2
          have hexp2 : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
            rw [← Real.exp_add]; congr 1; ring
          calc 1 / 2 * Real.exp (-s) * |q s| * |a s|
            _ ≤ 1 / 2 * Real.exp (-s) * (C / t ^ 2) * (M * Real.exp (-s)) := by
              have hq' := hq.trans hinv
              gcongr
            _ = (C * M / (2 * t ^ 2)) * (Real.exp (-s) * Real.exp (-s)) := by ring
            _ = (C * M / (2 * t ^ 2)) * Real.exp (-2 * s) := by rw [hexp2]
        have hint_exp : IntervalIntegrable
            (fun s ↦ (C * M / (2 * t ^ 2)) * Real.exp (-2 * s)) volume t T :=
          (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable t T
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hT
          (Filter.Eventually.of_forall fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩) hint_exp
        rw [Real.norm_eq_abs] at hnorm_le
        have heval : ∫ s in t..T, (C * M / (2 * t ^ 2)) * Real.exp (-2 * s) =
            (C * M / (4 * t ^ 2)) * (Real.exp (-2 * t) - Real.exp (-2 * T)) := by
          have hF : ∀ s ∈ Set.uIcc t T,
              HasDerivAt (fun u ↦ -(C * M / (4 * t ^ 2)) * Real.exp (-2 * u))
                ((C * M / (2 * t ^ 2)) * Real.exp (-2 * s)) s := fun s _ ↦ by
            have h1 : HasDerivAt (fun u ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s := by
              simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
            refine (h1.const_mul (-(C * M / (4 * t ^ 2)))).congr_deriv ?_
            ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_exp]; ring
        rw [heval] at hnorm_le
        have hnn : 0 ≤ C * M / (4 * t ^ 2) := by positivity
        have hexp_pos : 0 < Real.exp (-2 * T) := Real.exp_pos _
        nlinarith
      have htend : Tendsto (fun T ↦ |r T - r t|) atTop (𝓝 |r t|) := by
        have h1 := (hr_zero.sub_const (r t)).abs
        simpa [zero_sub, abs_neg] using h1
      exact le_of_tendsto htend (eventually_atTop.mpr ⟨t, hT_le⟩)
    rw [abs_mul, abs_of_pos (Real.exp_pos (2 * t))]
    have hexp_c : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (2 * t) * |r t|
      _ ≤ Real.exp (2 * t) * (C * M / (4 * t ^ 2) * Real.exp (-2 * t)) :=
        mul_le_mul_of_nonneg_left hr_le (Real.exp_pos _).le
      _ = C * M / (4 * t ^ 2) * (Real.exp (2 * t) * Real.exp (-2 * t)) := by ring
      _ = C * M / (4 * t ^ 2) := by rw [hexp_c, mul_one]
  have he2r_zero : Tendsto (fun t ↦ Real.exp (2 * t) * r t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ C * M / (4 * t ^ 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop T₁] with t ht
      rw [Real.norm_eq_abs]; exact he2r_bound t ht
    · have h1 : Tendsto (fun t : ℝ ↦ (4 : ℝ) * t ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop h1
  refine ⟨L, ?_, ?_⟩
  · have hsum := hp_lim.add he2r_zero
    rw [add_zero] at hsum
    refine hsum.congr fun t ↦ ?_
    dsimp [p, r]
    have h1 : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp t * (a t - deriv a t) / 2 +
          Real.exp (2 * t) * (Real.exp (-t) * (a t + deriv a t) / 2)
      _ = Real.exp t * (a t - deriv a t) / 2 +
            (Real.exp (2 * t) * Real.exp (-t)) * (a t + deriv a t) / 2 := by ring
      _ = Real.exp t * a t := by rw [h1]; ring
  · have hsub := he2r_zero.sub hp_lim
    rw [zero_sub] at hsub
    refine hsub.congr fun t ↦ ?_
    dsimp [p, r]
    have h1 : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * t) * (Real.exp (-t) * (a t + deriv a t) / 2) -
          Real.exp t * (a t - deriv a t) / 2
      _ = (Real.exp (2 * t) * Real.exp (-t)) * (a t + deriv a t) / 2 -
            Real.exp t * (a t - deriv a t) / 2 := by ring
      _ = Real.exp t * deriv a t := by rw [h1]; ring

/-- Applying 1D Liouville–Green to the purely imaginary jump $d(x) = y_1(x) - y_{-1}(x)$
between the conjugate rotated tritronquée branches produces a purely imaginary Stokes amplitude
$c \in i\mathbb{R}$ governing both $d(x)$ and $d'(x)$. -/
theorem exists_stokesJump_amplitude {R₀ : ℝ} {y₀ : ℂ → ℂ} (hR₀ : 2 ≤ R₀)
    (hy₀_pi : IsComplexPainleveIOn y₀ (tritronqueeSector R₀))
    (hy₀_conj : ∀ z ∈ tritronqueeSector R₀, y₀ (starRingEnd ℂ z) = starRingEnd ℂ (y₀ z))
    (hy₀_rem : ∀ N : ℕ, ∃ (R_N C_N : ℝ), R₀ ≤ R_N ∧ 0 < C_N ∧
      ∀ z ∈ tritronqueeSector R_N,
        ‖y₀ z - complexFormalSum (-1) N z‖ ≤ C_N * ‖z‖ ^ (-((5 * (N : ℝ) + 4) / 2))) :
    ∃ c : ℂ, c.re = 0 ∧
      Tendsto (fun x : ℝ ↦ ((x ^ (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) *
        (rotTritronquee y₀ (x : ℂ) - rotTritronqueeConj y₀ (x : ℂ))) atTop (𝓝 c) ∧
      Tendsto (fun x : ℝ ↦ ((x ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) *
        (deriv (rotTritronquee y₀) (x : ℂ) - deriv (rotTritronqueeConj y₀) (x : ℂ)))
        atTop (𝓝 (-(ODE.boutrouxScale : ℂ) * c)) := by
  obtain ⟨R₁, C₁, hR₁, hC₁_pos, hrem₁⟩ := hy₀_rem 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by norm_num) (hR₀.trans hR₁)
  obtain ⟨r₁, hr₁_1, hr₁⟩ := mem_tritronqueeSector_of_abs_arg_le hR₁_pos
  have hsub₁ : tritronqueeSector R₁ ⊆ tritronqueeSector R₀ := tritronqueeSector_mono hR₁
  let y₁ := rotTritronquee y₀
  let ym1 := rotTritronqueeConj y₀
  have hopen_W : IsOpen (posAxisWedge r₁) := isOpen_posAxisWedge (by linarith)
  have hmap1 : ∀ z ∈ posAxisWedge r₁, rotOmega * z ∈ tritronqueeSector R₁ := fun z hz ↦
    (rotOmega_mul_mem_tritronqueeSector hr₁_1 hr₁ hz).1
  have hmap2 : ∀ z ∈ posAxisWedge r₁, starRingEnd ℂ rotOmega * z ∈ tritronqueeSector R₁ :=
    fun z hz ↦ (rotOmega_mul_mem_tritronqueeSector hr₁_1 hr₁ hz).2
  have hy₁_pi : IsComplexPainleveIOn y₁ (posAxisWedge r₁) :=
    isComplexPainleveIOn_rot (isOpen_tritronqueeSector R₀) hopen_W hy₀_pi rotOmega_pow_five
      (fun z hz ↦ hsub₁ (hmap1 z hz))
  have hym1_pi : IsComplexPainleveIOn ym1 (posAxisWedge r₁) :=
    isComplexPainleveIOn_rot (isOpen_tritronqueeSector R₀) hopen_W hy₀_pi conj_rotOmega_pow_five
      (fun z hz ↦ hsub₁ (hmap2 z hz))
  let x₀ : ℝ := max r₁ (ODE.boutrouxInv 1 + 1)
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx₀_ge1 : 1 ≤ x₀ := le_trans hr₁_1 (le_max_left _ _)
  have hx_mem : ∀ x ∈ Ioi x₀, (x : ℂ) ∈ posAxisWedge r₁ := fun x hx ↦ by
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (le_max_left _ _) hx
    · rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]; positivity
  -- Real imaginary part v(x) = (y₁(x) - ym1(x)).im = 2 * (y₁(x)).im
  let v : ℝ → ℝ := fun x ↦ (y₁ (x : ℂ) - ym1 (x : ℂ)).im
  have hy_conj_x : ∀ x ∈ Ioi x₀, ym1 (x : ℂ) = starRingEnd ℂ (y₁ (x : ℂ)) := fun x hx ↦
    conj_rotTritronquee hy₀_conj (hsub₁ (hmap1 _ (hx_mem x hx)))
  have hdiff_eq_v : ∀ x ∈ Ioi x₀, y₁ (x : ℂ) - ym1 (x : ℂ) = (v x : ℂ) * Complex.I := fun x hx ↦ by
    apply Complex.ext
    · simp [hy_conj_x x hx]
    · simp [v]
  have hd_diff : DifferentiableOn ℂ (fun z ↦ y₁ z - ym1 z) (posAxisWedge r₁) :=
    hy₁_pi.differentiableOn.sub hym1_pi.differentiableOn
  have hv_d1 : ∀ x ∈ Ioi x₀, HasDerivAt v (deriv (fun z ↦ y₁ z - ym1 z) (x : ℂ)).im x := by
    intro x hx
    have hc := (hd_diff.differentiableAt (hopen_W.mem_nhds (hx_mem x hx))).hasDerivAt
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hc.comp_ofReal
  have hv_d2 : ∀ x ∈ Ioi x₀,
      HasDerivAt (deriv v) (deriv (deriv (fun z ↦ y₁ z - ym1 z)) (x : ℂ)).im x := by
    intro x hx
    have hev : deriv v =ᶠ[𝓝 x] fun s ↦ (deriv (fun z ↦ y₁ z - ym1 z) (s : ℂ)).im := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
      exact (hv_d1 s hs).deriv
    have hc2 := ((hd_diff.deriv hopen_W).differentiableAt
      (hopen_W.mem_nhds (hx_mem x hx))).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hc2.comp_ofReal).congr_of_eventuallyEq hev
  have hv_ode : ∀ x ∈ Ioi x₀, deriv (deriv v) x = 12 * (y₁ (x : ℂ)).re * v x := by
    intro x hx
    rw [(hv_d2 x hx).deriv]
    have hmem := hx_mem x hx
    have hev1 : deriv (fun z ↦ y₁ z - ym1 z) =ᶠ[𝓝 (x : ℂ)] fun z ↦ deriv y₁ z - deriv ym1 z := by
      filter_upwards [hopen_W.mem_nhds hmem] with z hz
      exact ((hy₁_pi.differentiableOn.differentiableAt (hopen_W.mem_nhds hz)).hasDerivAt.fun_sub
        (hym1_pi.differentiableOn.differentiableAt (hopen_W.mem_nhds hz)).hasDerivAt).deriv
    have hd2_1 := ((hy₁_pi.differentiableOn.deriv hopen_W).differentiableAt
      (hopen_W.mem_nhds hmem)).hasDerivAt
    have hd2_2 := ((hym1_pi.differentiableOn.deriv hopen_W).differentiableAt
      (hopen_W.mem_nhds hmem)).hasDerivAt
    rw [hev1.deriv_eq, (hd2_1.fun_sub hd2_2).deriv, hy₁_pi.deriv_deriv_eq hmem,
      hym1_pi.deriv_deriv_eq hmem]
    have hsum : y₁ (x : ℂ) + ym1 (x : ℂ) = ((2 * (y₁ (x : ℂ)).re : ℝ) : ℂ) := by
      rw [hy_conj_x x hx]; apply Complex.ext <;> simp; ring
    have hfac : (6 * y₁ (x : ℂ) ^ 2 - (x : ℂ)) - (6 * ym1 (x : ℂ) ^ 2 - (x : ℂ)) =
        6 * (y₁ (x : ℂ) + ym1 (x : ℂ)) * (y₁ (x : ℂ) - ym1 (x : ℂ)) := by ring
    rw [hfac, hsum, hdiff_eq_v x hx]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hv_cd : ContDiffOn ℝ 2 v (Ioi x₀) := by
    change ContDiffOn ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) v (Ioi x₀)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hv_d1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    change ContDiffOn ℝ ((0 : ℕ) + 1 : WithTop ℕ∞) (deriv v) (Ioi x₀)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hv_d2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    simp only [Nat.cast_zero, contDiffOn_zero]
    have hy1_re_cont : ContinuousOn (fun x : ℝ ↦ (y₁ (x : ℂ)).re) (Ioi x₀) :=
      Complex.continuous_re.comp_continuousOn
        (hy₁_pi.differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun x hx ↦ hx_mem x hx))
    have hv_cont : ContinuousOn v (Ioi x₀) :=
      Complex.continuous_im.comp_continuousOn
        (hd_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun x hx ↦ hx_mem x hx))
    exact ((continuousOn_const.mul hy1_re_cont).mul hv_cont).congr fun x hx ↦ hv_ode x hx
  -- Asymptotic bound for y₁(x) - √(x/6) = O(x^{-2}) on (x₀, ∞)
  obtain ⟨D₁, hD₁_nn, hD₁⟩ := exists_norm_complexFormalTail_le 1 1
  have hy₁_asymp : ∀ x ∈ Ioi x₀,
      ‖y₁ (x : ℂ) - (Real.sqrt (x / 6) : ℂ)‖ ≤ (C₁ + D₁) * x ^ (-2 : ℝ) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    have hx_ge1 : 1 ≤ x := (le_trans hx₀_ge1 hx.le)
    have hrem := hrem₁ (rotOmega * (x : ℂ)) (hmap1 _ (hx_mem x hx))
    have hnorm_wx : ‖rotOmega * (x : ℂ)‖ = x := by
      rw [norm_mul, norm_rotOmega, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
    rw [hnorm_wx] at hrem
    have h1 : ‖y₁ (x : ℂ) - complexFormalSum 1 1 (x : ℂ)‖ ≤ C₁ * x ^ (-2 : ℝ) := by
      have hfactor : y₁ (x : ℂ) - complexFormalSum 1 1 (x : ℂ) =
          rotOmega ^ 2 *
            (y₀ (rotOmega * (x : ℂ)) - complexFormalSum (-1) 1 (rotOmega * (x : ℂ))) := by
        dsimp [y₁]; rw [rotTritronquee_def, mul_sub, rotOmega_sq_mul_complexFormalSum_neg 1 hx_pos]
      rw [hfactor, norm_mul, norm_pow, norm_rotOmega, one_pow, one_mul]
      have hexp : x ^ (-((5 * (1 : ℝ) + 4) / 2)) ≤ x ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      simp only [Nat.cast_one] at hrem
      exact hrem.trans (mul_le_mul_of_nonneg_left hexp hC₁_pos.le)
    have h0 : complexBranchTerm 1 0 (x : ℂ) = (Real.sqrt (x / 6) : ℂ) := by
      rw [complexBranchTerm_zero, ← Complex.ofReal_cpow hx_pos.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_div hx_pos.le]
      push_cast; ring
    have h2 : ‖complexFormalSum 1 1 (x : ℂ) - (Real.sqrt (x / 6) : ℂ)‖ ≤ D₁ * x ^ (-2 : ℝ) := by
      rw [← h0]
      have hxs : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx_pos
      have h := hD₁ (x : ℂ) hxs (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]; exact hx_ge1)
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos] using h
    have hsplit : y₁ (x : ℂ) - (Real.sqrt (x / 6) : ℂ) =
        (y₁ (x : ℂ) - complexFormalSum 1 1 (x : ℂ)) +
          (complexFormalSum 1 1 (x : ℂ) - (Real.sqrt (x / 6) : ℂ)) := by ring
    rw [hsplit]
    calc ‖(y₁ (x : ℂ) - complexFormalSum 1 1 (x : ℂ)) +
          (complexFormalSum 1 1 (x : ℂ) - (Real.sqrt (x / 6) : ℂ))‖
      _ ≤ C₁ * x ^ (-2 : ℝ) + D₁ * x ^ (-2 : ℝ) := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (C₁ + D₁) * x ^ (-2 : ℝ) := by ring
  -- Transform to Boutroux variable t = ODE.boutrouxVar x, a(t) = x(t)^{1/8} * v(x(t))
  let t₀ : ℝ := ODE.boutrouxVar x₀
  have ht₀_ge1 : 1 ≤ t₀ := by
    have hlt : ODE.boutrouxInv 1 < x₀ := by linarith [le_max_right r₁ (ODE.boutrouxInv 1 + 1)]
    have := ODE.boutrouxVar_lt_boutrouxVar (ODE.boutrouxInv_pos zero_lt_one).le hlt
    rw [ODE.boutrouxVar_boutrouxInv zero_le_one] at this
    exact this.le
  let bx : ℝ → ℝ := ODE.boutrouxInv
  have hbx_gt : ∀ t ∈ Ioi t₀, x₀ < bx t := fun t ht ↦ by
    have hsc_pos : 0 < 5 / (4 * ODE.boutrouxScale) :=
      div_pos (by norm_num) (mul_pos (by norm_num) ODE.boutrouxScale_pos)
    have hx₀_eq : x₀ = bx t₀ := (ODE.boutrouxInv_boutrouxVar hx₀_pos.le).symm
    rw [hx₀_eq]
    dsimp [bx]
    rw [ODE.boutrouxInv_def, ODE.boutrouxInv_def]
    exact Real.rpow_lt_rpow (mul_nonneg hsc_pos.le (by linarith))
      (mul_lt_mul_of_pos_left ht hsc_pos) (by norm_num)
  have hbx_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt bx (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))) t := by
    intro t ht
    have hbt_pos : 0 < bx t := ODE.boutrouxInv_pos ht
    have hinv : HasDerivAt ODE.boutrouxVar (ODE.boutrouxScale * (bx t) ^ (1 / 4 : ℝ)) (bx t) :=
      ODE.hasDerivAt_boutrouxVar hbt_pos
    have hcont_bx : ContinuousAt bx t :=
      (ODE.contDiffOn_boutrouxInv.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht))
    have hloc : ODE.boutrouxVar ∘ bx =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact ODE.boutrouxVar_boutrouxInv hs.le
    have hd := hinv.of_local_left_inverse hcont_bx
      (by have := ODE.boutrouxScale_pos; positivity) hloc
    refine hd.congr_deriv ?_
    rw [mul_inv, Real.rpow_neg hbt_pos.le]
  let a : ℝ → ℝ := fun t ↦ (bx t) ^ (1 / 8 : ℝ) * v (bx t)
  let q : ℝ → ℝ := fun t ↦
    (12 * (y₁ (bx t : ℂ)).re - ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)) /
      (ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)) -
    (9 / 64 : ℝ) / (ODE.boutrouxScale ^ 2 * (bx t) ^ (5 / 2 : ℝ))
  have ha_d1 : ∀ t ∈ Ioi t₀, HasDerivAt a
      (ODE.boutrouxScale⁻¹ * ((1 / 8 : ℝ) * (bx t) ^ (-(9 / 8 : ℝ)) * v (bx t) +
        (bx t) ^ (-(1 / 8 : ℝ)) * deriv v (bx t))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.le
    have hx_gt : x₀ < bx t := hbx_gt t ht
    have hx_pos : 0 < bx t := lt_trans hx₀_pos hx_gt
    have hdbx := hbx_deriv t ht_pos
    have hp1 : HasDerivAt (fun s ↦ (bx s) ^ (1 / 8 : ℝ))
        ((1 / 8 : ℝ) * (bx t) ^ ((1 / 8 : ℝ) - 1) *
          (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).comp t hdbx
    have hv1 : HasDerivAt (fun s ↦ v (bx s))
        (deriv v (bx t) * (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) t := by
      have hd := hv_d1 (bx t) hx_gt
      rw [← hd.deriv] at hd
      exact hd.comp t hdbx
    refine (hp1.mul hv1).congr_deriv ?_
    have he1 : (bx t) ^ ((1 / 8 : ℝ) - 1) * (bx t) ^ (-(1 / 4 : ℝ)) =
        (bx t) ^ (-(9 / 8 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have he2 : (bx t) ^ (1 / 8 : ℝ) * (bx t) ^ (-(1 / 4 : ℝ)) =
        (bx t) ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    calc (1 / 8 : ℝ) * (bx t) ^ ((1 / 8 : ℝ) - 1) *
          (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))) * v (bx t) +
          (bx t) ^ (1 / 8 : ℝ) *
          (deriv v (bx t) * (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))))
      _ = ODE.boutrouxScale⁻¹ * ((1 / 8 : ℝ) *
            ((bx t) ^ ((1 / 8 : ℝ) - 1) * (bx t) ^ (-(1 / 4 : ℝ))) * v (bx t) +
            ((bx t) ^ (1 / 8 : ℝ) * (bx t) ^ (-(1 / 4 : ℝ))) * deriv v (bx t)) := by ring
      _ = _ := by rw [he1, he2]
  have ha_d2 : ∀ t ∈ Ioi t₀, HasDerivAt (deriv a) ((1 + q t) * a t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.le
    have hx_gt : x₀ < bx t := hbx_gt t ht
    have hx_pos : 0 < bx t := lt_trans hx₀_pos hx_gt
    have hdbx := hbx_deriv t ht_pos
    have hev : deriv a =ᶠ[𝓝 t] fun s ↦ ODE.boutrouxScale⁻¹ *
        ((1 / 8 : ℝ) * (bx s) ^ (-(9 / 8 : ℝ)) * v (bx s) +
          (bx s) ^ (-(1 / 8 : ℝ)) * deriv v (bx s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact (ha_d1 s hs).deriv
    have hp1 : HasDerivAt (fun s ↦ (bx s) ^ (-(9 / 8 : ℝ)))
        ((-(9 / 8 : ℝ)) * (bx t) ^ (-(9 / 8 : ℝ) - 1) *
          (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).comp t hdbx
    have hp2 : HasDerivAt (fun s ↦ (bx s) ^ (-(1 / 8 : ℝ)))
        ((-(1 / 8 : ℝ)) * (bx t) ^ (-(1 / 8 : ℝ) - 1) *
          (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).comp t hdbx
    have hv1 : HasDerivAt (fun s ↦ v (bx s))
        (deriv v (bx t) * (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) t := by
      have hd := hv_d1 (bx t) hx_gt; rw [← hd.deriv] at hd; exact hd.comp t hdbx
    have hv2 : HasDerivAt (fun s ↦ deriv v (bx s))
        (deriv (deriv v) (bx t) * (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) t := by
      have hd := hv_d2 (bx t) hx_gt; rw [← hd.deriv] at hd; exact hd.comp t hdbx
    have hcomb := (((hp1.const_mul (1 / 8 : ℝ)).mul hv1).add (hp2.mul hv2)).const_mul
      ODE.boutrouxScale⁻¹
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hv_ode (bx t) hx_gt]
    have he1 : (bx t) ^ (-(9 / 8 : ℝ) - 1) * (bx t) ^ (-(1 / 4 : ℝ)) =
        (bx t) ^ (-(19 / 8 : ℝ)) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have he2 : (bx t) ^ (-(9 / 8 : ℝ)) * (bx t) ^ (-(1 / 4 : ℝ)) =
        (bx t) ^ (-(11 / 8 : ℝ)) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have he3 : (bx t) ^ (-(1 / 8 : ℝ) - 1) * (bx t) ^ (-(1 / 4 : ℝ)) =
        (bx t) ^ (-(11 / 8 : ℝ)) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have he4 : (bx t) ^ (-(1 / 8 : ℝ)) * (bx t) ^ (-(1 / 4 : ℝ)) =
        (bx t) ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have he5 : (bx t) ^ (-(3 / 8 : ℝ)) = (bx t) ^ (-(1 / 2 : ℝ)) * (bx t) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have he6 : (bx t) ^ (-(19 / 8 : ℝ)) = (bx t) ^ (-(5 / 2 : ℝ)) * (bx t) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have hsc_ne : ODE.boutrouxScale ≠ 0 := ODE.boutrouxScale_pos.ne'
    have hxp1 : (bx t) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have hxp2 : (bx t) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    dsimp [q, a]
    have hneg1 : (bx t) ^ (-(1 / 2 : ℝ)) = ((bx t) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx_pos.le _
    have hneg2 : (bx t) ^ (-(5 / 2 : ℝ)) = ((bx t) ^ (5 / 2 : ℝ))⁻¹ := Real.rpow_neg hx_pos.le _
    have hsimp : ODE.boutrouxScale⁻¹ *
        ((1 / 8 * (-(9 / 8) * (bx t) ^ (-(9 / 8 : ℝ) - 1) *
            (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) * v (bx t) +
          1 / 8 * (bx t) ^ (-(9 / 8 : ℝ)) *
            (deriv v (bx t) * (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))))) +
         (-(1 / 8) * (bx t) ^ (-(1 / 8 : ℝ) - 1) *
            (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))) * deriv v (bx t) +
          (bx t) ^ (-(1 / 8 : ℝ)) *
            (12 * (y₁ ↑(bx t)).re * v (bx t) *
              (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))))) =
        (ODE.boutrouxScale ^ 2)⁻¹ * (-(9 / 64) * (bx t) ^ (-(19 / 8 : ℝ)) +
          12 * (y₁ ↑(bx t)).re * (bx t) ^ (-(3 / 8 : ℝ))) * v (bx t) := by
      calc ODE.boutrouxScale⁻¹ *
            ((1 / 8 * (-(9 / 8) * (bx t) ^ (-(9 / 8 : ℝ) - 1) *
                (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ)))) * v (bx t) +
              1 / 8 * (bx t) ^ (-(9 / 8 : ℝ)) *
                (deriv v (bx t) * (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))))) +
             (-(1 / 8) * (bx t) ^ (-(1 / 8 : ℝ) - 1) *
                (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))) * deriv v (bx t) +
              (bx t) ^ (-(1 / 8 : ℝ)) *
                (12 * (y₁ ↑(bx t)).re * v (bx t) *
                  (ODE.boutrouxScale⁻¹ * (bx t) ^ (-(1 / 4 : ℝ))))))
        _ = (ODE.boutrouxScale ^ 2)⁻¹ *
            (-(9 / 64) * ((bx t) ^ (-(9 / 8 : ℝ) - 1) * (bx t) ^ (-(1 / 4 : ℝ))) * v (bx t) +
             1 / 8 * ((bx t) ^ (-(9 / 8 : ℝ)) * (bx t) ^ (-(1 / 4 : ℝ))) * deriv v (bx t) -
             1 / 8 * ((bx t) ^ (-(1 / 8 : ℝ) - 1) * (bx t) ^ (-(1 / 4 : ℝ))) * deriv v (bx t) +
             12 * (y₁ ↑(bx t)).re * ((bx t) ^ (-(1 / 8 : ℝ)) * (bx t) ^ (-(1 / 4 : ℝ))) *
               v (bx t)) := by ring
        _ = (ODE.boutrouxScale ^ 2)⁻¹ * (-(9 / 64) * (bx t) ^ (-(19 / 8 : ℝ)) +
              12 * (y₁ ↑(bx t)).re * (bx t) ^ (-(3 / 8 : ℝ))) * v (bx t) := by
          rw [he1, he2, he3, he4]; ring
    rw [hsimp, he5, he6, hneg1, hneg2]
    field_simp; ring
  have hbx_cont : ContinuousOn bx (Ioi t₀) :=
    ODE.contDiffOn_boutrouxInv.continuousOn.mono fun t ht ↦ lt_of_lt_of_le (by linarith) ht.le
  have hq_cont : ContinuousOn q (Ioi t₀) := by
    have hy1_re_cont : ContinuousOn (fun t ↦ (y₁ (bx t : ℂ)).re) (Ioi t₀) :=
      Complex.continuous_re.comp_continuousOn
        (hy₁_pi.differentiableOn.continuousOn.comp
          (Complex.continuous_ofReal.comp_continuousOn hbx_cont)
          (fun t ht ↦ hx_mem _ (hbx_gt t ht)))
    have hp1 : ContinuousOn (fun t ↦ (bx t) ^ (1 / 2 : ℝ)) (Ioi t₀) :=
      hbx_cont.rpow_const fun t ht ↦ Or.inl (lt_trans hx₀_pos (hbx_gt t ht)).ne'
    have hp2 : ContinuousOn (fun t ↦ (bx t) ^ (5 / 2 : ℝ)) (Ioi t₀) :=
      hbx_cont.rpow_const fun t ht ↦ Or.inl (lt_trans hx₀_pos (hbx_gt t ht)).ne'
    have hsc2 : ODE.boutrouxScale ^ 2 ≠ 0 := pow_ne_zero 2 ODE.boutrouxScale_pos.ne'
    exact (((continuousOn_const.mul hy1_re_cont).sub (continuousOn_const.mul hp1)).div
      (continuousOn_const.mul hp1)
      (fun t ht ↦ mul_ne_zero hsc2
        (Real.rpow_pos_of_pos (lt_trans hx₀_pos (hbx_gt t ht)) _).ne')).sub
      (continuousOn_const.div (continuousOn_const.mul hp2)
        (fun t ht ↦ mul_ne_zero hsc2
          (Real.rpow_pos_of_pos (lt_trans hx₀_pos (hbx_gt t ht)) _).ne'))
  have ha_cd : ContDiffOn ℝ 2 a (Ioi t₀) := by
    change ContDiffOn ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) a (Ioi t₀)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (ha_d1 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    change ContDiffOn ℝ ((0 : ℕ) + 1 : WithTop ℕ∞) (deriv a) (Ioi t₀)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (ha_d2 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    simp only [Nat.cast_zero, contDiffOn_zero]
    have ha_cont : ContinuousOn a (Ioi t₀) :=
      (hbx_cont.rpow_const fun t ht ↦ Or.inl (lt_trans hx₀_pos (hbx_gt t ht)).ne').mul
        (hv_cd.continuousOn.comp hbx_cont fun t ht ↦ hbx_gt t ht)
    exact ((continuousOn_const.add hq_cont).mul ha_cont).congr fun t ht ↦ (ha_d2 t ht).deriv
  have hq_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioi t₀, |q t| ≤ C / t ^ 2 := by
    let Cq : ℝ := (16 / 25 : ℝ) * (12 * (C₁ + D₁) + 9 / 64)
    refine ⟨Cq, by dsimp [Cq]; positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.le
    have hx_gt : x₀ < bx t := hbx_gt t ht
    have hx_pos : 0 < bx t := lt_trans hx₀_pos hx_gt
    have ht_sq : t ^ 2 = (16 / 25 : ℝ) * ODE.boutrouxScale ^ 2 * (bx t) ^ (5 / 2 : ℝ) := by
      have h := ODE.boutrouxVar_boutrouxInv ht_pos.le
      rw [ODE.boutrouxVar_def] at h
      calc t ^ 2 = (4 / 5 * ODE.boutrouxScale * (bx t) ^ (5 / 4 : ℝ)) ^ 2 := by rw [h]
        _ = (16 / 25 : ℝ) * ODE.boutrouxScale ^ 2 * ((bx t) ^ (5 / 4 : ℝ)) ^ 2 := by ring
        _ = (16 / 25 : ℝ) * ODE.boutrouxScale ^ 2 * (bx t) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((bx t) ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
    have h12 : 12 * Real.sqrt (bx t / 6) = ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ) := by
      rw [ODE.boutrouxScale_sq, Real.sqrt_div hx_pos.le, Real.sqrt_eq_rpow]
      have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp; nlinarith
    have hre_diff : |12 * (y₁ (bx t : ℂ)).re - ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)| ≤
        12 * (C₁ + D₁) * (bx t) ^ (-2 : ℝ) := by
      rw [← h12, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      have hle := (Complex.abs_re_le_norm (y₁ (bx t : ℂ) - (Real.sqrt (bx t / 6) : ℂ))).trans
        (hy₁_asymp (bx t) hx_gt)
      simp only [Complex.sub_re, Complex.ofReal_re] at hle
      nlinarith
    have hsc2_pos : 0 < ODE.boutrouxScale ^ 2 := pow_pos ODE.boutrouxScale_pos 2
    have hx52_pos : 0 < (bx t) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hx12_pos : 0 < (bx t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hcomb_pow : (bx t) ^ (-2 : ℝ) / (bx t) ^ (1 / 2 : ℝ) = ((bx t) ^ (5 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub hx_pos, ← Real.rpow_neg hx_pos.le]; congr 1; norm_num
    dsimp [q]
    calc |(12 * (y₁ ↑(bx t)).re - ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)) /
            (ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)) -
          (9 / 64 : ℝ) / (ODE.boutrouxScale ^ 2 * (bx t) ^ (5 / 2 : ℝ))|
      _ ≤ |12 * (y₁ ↑(bx t)).re - ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)| /
            (ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)) +
          (9 / 64 : ℝ) / (ODE.boutrouxScale ^ 2 * (bx t) ^ (5 / 2 : ℝ)) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos (mul_pos hsc2_pos hx12_pos)]
        · rw [abs_of_pos (by positivity)]
      _ ≤ (12 * (C₁ + D₁) * (bx t) ^ (-2 : ℝ)) /
            (ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)) +
          (9 / 64 : ℝ) / (ODE.boutrouxScale ^ 2 * (bx t) ^ (5 / 2 : ℝ)) := by
        gcongr
      _ = (12 * (C₁ + D₁) + 9 / 64) / (ODE.boutrouxScale ^ 2 * (bx t) ^ (5 / 2 : ℝ)) := by
        have h1 : 12 * (C₁ + D₁) * (bx t) ^ (-2 : ℝ) /
            (ODE.boutrouxScale ^ 2 * (bx t) ^ (1 / 2 : ℝ)) =
            12 * (C₁ + D₁) / ODE.boutrouxScale ^ 2 *
              ((bx t) ^ (-2 : ℝ) / (bx t) ^ (1 / 2 : ℝ)) := by
          ring
        rw [h1, hcomb_pow]; ring
      _ = Cq / t ^ 2 := by
        rw [ht_sq]; dsimp [Cq]; field_simp
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have hbx_atTop : Tendsto bx atTop atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ (5 / (4 * ODE.boutrouxScale)) * t) atTop atTop :=
        tendsto_id.const_mul_atTop
          (div_pos (by norm_num) (mul_pos (by norm_num) ODE.boutrouxScale_pos))
      have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp h1
      exact h2.congr fun t ↦ by dsimp [bx]; rw [ODE.boutrouxInv_def]
    have hdom : ∀ᶠ t : ℝ in atTop, ‖a t‖ ≤ (2 * (C₁ + D₁)) * (bx t) ^ (-(15 / 8 : ℝ)) := by
      filter_upwards [eventually_gt_atTop t₀] with t ht
      have hx_gt : x₀ < bx t := hbx_gt t ht
      have hx_pos : 0 < bx t := lt_trans hx₀_pos hx_gt
      have hv_le : |v (bx t)| ≤ 2 * (C₁ + D₁) * (bx t) ^ (-2 : ℝ) := by
        have h1 : v (bx t) = 2 * (y₁ (bx t : ℂ)).im := by
          dsimp [v]; rw [hy_conj_x (bx t) hx_gt]; simp; ring
        have h2 : |(y₁ (bx t : ℂ)).im| ≤ (C₁ + D₁) * (bx t) ^ (-2 : ℝ) := by
          have := (Complex.abs_im_le_norm (y₁ (bx t : ℂ) - (Real.sqrt (bx t / 6) : ℂ))).trans
            (hy₁_asymp (bx t) hx_gt)
          simpa using this
        rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [Real.norm_eq_abs]
      dsimp [a]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      calc (bx t) ^ (1 / 8 : ℝ) * |v (bx t)|
        _ ≤ (bx t) ^ (1 / 8 : ℝ) * (2 * (C₁ + D₁) * (bx t) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hv_le (Real.rpow_nonneg hx_pos.le _)
        _ = (2 * (C₁ + D₁)) * ((bx t) ^ (1 / 8 : ℝ) * (bx t) ^ (-2 : ℝ)) := by ring
        _ = (2 * (C₁ + D₁)) * (bx t) ^ (-(15 / 8 : ℝ)) := by
          rw [← Real.rpow_add hx_pos]; congr 2; norm_num
    refine squeeze_zero_norm' hdom ?_
    have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 8)).comp hbx_atTop
    simpa using h0.const_mul (2 * (C₁ + D₁))
  obtain ⟨Cq, hCq_nn, hCq⟩ := hq_bound
  obtain ⟨L, hL_a, hL_da⟩ := liouville_green_real_ode ht₀_ge1 hCq_nn ha_cd hq_cont
    (fun t ht ↦ (ha_d2 t ht).deriv) hCq ha_zero
  -- Pull back from t = ODE.boutrouxVar x to x
  have hbv_atTop : Tendsto ODE.boutrouxVar atTop atTop := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul_atTop
      (mul_pos (by norm_num : (0 : ℝ) < 4 / 5) ODE.boutrouxScale_pos)
    exact h1.congr fun x ↦ by rw [ODE.boutrouxVar_def]
  let c : ℂ := (L : ℂ) * Complex.I
  refine ⟨c, by simp [c], ?_, ?_⟩
  · have hreal : Tendsto (fun x : ℝ ↦ Real.exp (ODE.boutrouxVar x) * a (ODE.boutrouxVar x))
        atTop (𝓝 L) := hL_a.comp hbv_atTop
    have hcomp : Tendsto
        (fun x : ℝ ↦ ((Real.exp (ODE.boutrouxVar x) * a (ODE.boutrouxVar x) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 c) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).mul_const Complex.I
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    rw [hdiff_eq_v x hx]
    dsimp [a, bx]
    rw [ODE.boutrouxInv_boutrouxVar hx_pos.le, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_exp]
    ring
  · -- Derivative limit: x^{-1/8} e^{t(x)} (y₁'(x) - ym1'(x)) → -boutrouxScale * c
    have h1 : Tendsto (fun x : ℝ ↦ ODE.boutrouxScale *
        (Real.exp (ODE.boutrouxVar x) * deriv a (ODE.boutrouxVar x)))
        atTop (𝓝 (-(ODE.boutrouxScale * L))) := by
      simpa [mul_neg] using (hL_da.comp hbv_atTop).const_mul ODE.boutrouxScale
    have h2 : Tendsto (fun x : ℝ ↦ (1 / 8 : ℝ) * x ^ (-(5 / 4 : ℝ)) *
        (Real.exp (ODE.boutrouxVar x) * a (ODE.boutrouxVar x))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun x : ℝ ↦ (1 / 8 : ℝ) * x ^ (-(5 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul (1 / 8 : ℝ)
      simpa using hinv.mul (hL_a.comp hbv_atTop)
    have hreal : Tendsto (fun x : ℝ ↦
        ODE.boutrouxScale * (Real.exp (ODE.boutrouxVar x) * deriv a (ODE.boutrouxVar x)) -
        (1 / 8 : ℝ) * x ^ (-(5 / 4 : ℝ)) * (Real.exp (ODE.boutrouxVar x) * a (ODE.boutrouxVar x)))
        atTop (𝓝 (-(ODE.boutrouxScale * L))) := by
      simpa using h1.sub h2
    have hcomp : Tendsto (fun x : ℝ ↦
        (((ODE.boutrouxScale * (Real.exp (ODE.boutrouxVar x) * deriv a (ODE.boutrouxVar x)) -
          (1 / 8 : ℝ) * x ^ (-(5 / 4 : ℝ)) *
            (Real.exp (ODE.boutrouxVar x) * a (ODE.boutrouxVar x)) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (-(ODE.boutrouxScale : ℂ) * c)) := by
      have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).mul_const Complex.I
      have hlim : ((-(ODE.boutrouxScale * L) : ℝ) : ℂ) * Complex.I =
          -(ODE.boutrouxScale : ℂ) * c := by dsimp [c]; push_cast; ring
      rwa [hlim] at h
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    have htx_gt : t₀ < ODE.boutrouxVar x := ODE.boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
    have hbx_eq : bx (ODE.boutrouxVar x) = x := ODE.boutrouxInv_boutrouxVar hx_pos.le
    have hda := (ha_d1 (ODE.boutrouxVar x) htx_gt).deriv
    rw [hbx_eq] at hda
    have hdv_eq : deriv y₁ (x : ℂ) - deriv ym1 (x : ℂ) = ((deriv v x : ℝ) : ℂ) * Complex.I := by
      have hmem := hx_mem x hx
      have hd1c := (hy₁_pi.differentiableOn.differentiableAt (hopen_W.mem_nhds hmem)).hasDerivAt
      have hd2c := (hym1_pi.differentiableOn.differentiableAt (hopen_W.mem_nhds hmem)).hasDerivAt
      have hsub := hd1c.fun_sub hd2c
      have hre0 : (deriv (fun z ↦ y₁ z - ym1 z) (x : ℂ)).re = 0 := by
        have hd_re : HasDerivAt (fun s : ℝ ↦ (y₁ (s : ℂ) - ym1 (s : ℂ)).re)
            (deriv y₁ (x : ℂ) - deriv ym1 (x : ℂ)).re x :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsub.comp_ofReal
        have hev0 : (fun s : ℝ ↦ (y₁ (s : ℂ) - ym1 (s : ℂ)).re) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
          rw [hdiff_eq_v s hs]; simp
        have h0 := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev0
        rw [hsub.deriv]
        exact hd_re.unique h0
      have him : (deriv (fun z ↦ y₁ z - ym1 z) (x : ℂ)).im = deriv v x := (hv_d1 x hx).deriv.symm
      rw [← hsub.deriv]
      exact Complex.ext (by simp [hre0]) (by simp [him])
    rw [hdv_eq, hda]
    dsimp [a]
    rw [hbx_eq]
    have hsc_ne : ODE.boutrouxScale ≠ 0 := ODE.boutrouxScale_pos.ne'
    have hpow : x ^ (-(5 / 4 : ℝ)) * x ^ (1 / 8 : ℝ) = x ^ (-(9 / 8 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have hreal_eq :
        ODE.boutrouxScale *
            (Real.exp (ODE.boutrouxVar x) *
              (ODE.boutrouxScale⁻¹ *
                (1 / 8 * x ^ (-(9 / 8 : ℝ)) * v x + x ^ (-(1 / 8 : ℝ)) * deriv v x))) -
          1 / 8 * x ^ (-(5 / 4 : ℝ)) *
            (Real.exp (ODE.boutrouxVar x) * (x ^ (1 / 8 : ℝ) * v x)) =
        x ^ (-(1 / 8 : ℝ)) * Real.exp (ODE.boutrouxVar x) * deriv v x := by
      have hmul : ODE.boutrouxScale * ODE.boutrouxScale⁻¹ = 1 := mul_inv_cancel₀ hsc_ne
      calc ODE.boutrouxScale *
              (Real.exp (ODE.boutrouxVar x) *
                (ODE.boutrouxScale⁻¹ *
                  (1 / 8 * x ^ (-(9 / 8 : ℝ)) * v x + x ^ (-(1 / 8 : ℝ)) * deriv v x))) -
            1 / 8 * x ^ (-(5 / 4 : ℝ)) *
              (Real.exp (ODE.boutrouxVar x) * (x ^ (1 / 8 : ℝ) * v x))
        _ = (ODE.boutrouxScale * ODE.boutrouxScale⁻¹) * Real.exp (ODE.boutrouxVar x) *
              (1 / 8 * x ^ (-(9 / 8 : ℝ)) * v x + x ^ (-(1 / 8 : ℝ)) * deriv v x) -
            1 / 8 * Real.exp (ODE.boutrouxVar x) *
              (x ^ (-(5 / 4 : ℝ)) * x ^ (1 / 8 : ℝ)) * v x := by ring
        _ = x ^ (-(1 / 8 : ℝ)) * Real.exp (ODE.boutrouxVar x) * deriv v x := by
          rw [hmul, hpow]; ring
    rw [hreal_eq, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    ring

end LiouvilleGreen


end PaperLib.Analysis.PainleveI

end
