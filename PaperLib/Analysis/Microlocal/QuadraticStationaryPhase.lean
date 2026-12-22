module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Decay

/-!
# Split-Signature Quadratic Stationary Phase on Finite-Dimensional Inner Product Spaces

This module develops the exact Plancherel--Fresnel Fourier representation and quantitative
leading-term stationary phase asymptotics for split-signature quadratic forms
$q(u, w) = \frac{1}{2}(\|w\|^2 - \|u\|^2)$ on the Hilbert direct sum `WithLp 2 (Em × Ep)` of two
finite-dimensional real inner product spaces.

## Main declarations

- `Microlocal.splitQuadraticPhase`, `Microlocal.splitQuadraticIntegral`: the split-signature
  quadratic phase $q(u, w) = (\|w\|^2 - \|u\|^2) / 2$ on `WithLp 2 (Em × Ep)` and its oscillatory
  integral $\int e^{i \lambda q(z)} f(z)\,dz$, with basic algebraic and $L^1$ triangle bounds.
- `Microlocal.splitQuadraticIntegral_eq_fourier_of_integrable`,
  `Microlocal.splitQuadraticIntegral_eq_fourier`: exact Fresnel--Fourier dual representation of
  `splitQuadraticIntegral f lam` for $\lambda > 0$ when $f$ is continuous with $f, \mathcal{F} f$
  integrable, and in particular for Schwartz amplitudes
  $f \in \mathcal{S}(E_- \oplus_2 E_+, \mathbb{C})$.
- `Microlocal.exists_norm_splitQuadraticIntegral_sub_leading_le`: uniform $O(\lambda^{-(N+1)/2})$
  remainder bound around the leading stationary-phase term
  $(2\pi / \lambda)^{N/2} e^{i \pi (d_+ - d_-) / 4} f(0)$ for compactly supported $C^{N+2}$
  amplitudes ($N = \dim E_- + \dim E_+$), linear in the $C^{N+2}$ jet norm bound $A$.
- `Microlocal.exists_splitQuadraticIntegral_bump_asymptotics`: smooth compactly supported bump
  witness with $f(0) = 1$ exhibiting exact non-vanishing $\lambda^{-N/2}$ leading decay.

## References

* Maxim N. Demchenko, *Asymptotic properties of solutions to the characteristic problem for the
  ultrahyperbolic equation*, arXiv:2605.05839 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Microlocal

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Nat SchwartzMap Topology

/-! ### Split-signature quadratic phase and oscillatory integral -/

section PhaseAPI

/-- The split-signature quadratic phase $q(u, w) = \frac{1}{2}(\|w\|^2 - \|u\|^2)$ on the $\ell^2$
product `WithLp 2 (Em × Ep)`. -/
noncomputable def splitQuadraticPhase {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [SeminormedAddCommGroup Ep]
    (z : WithLp 2 (Em × Ep)) : ℝ :=
  (‖z.ofLp.2‖ ^ 2 - ‖z.ofLp.1‖ ^ 2) / 2

lemma splitQuadraticPhase_def {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [SeminormedAddCommGroup Ep] (z : WithLp 2 (Em × Ep)) :
    splitQuadraticPhase z = (‖z.ofLp.2‖ ^ 2 - ‖z.ofLp.1‖ ^ 2) / 2 := by rfl

@[simp, grind =]
lemma splitQuadraticPhase_toLp {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [SeminormedAddCommGroup Ep] (u : Em) (w : Ep) :
    splitQuadraticPhase (WithLp.toLp 2 (u, w)) = (‖w‖ ^ 2 - ‖u‖ ^ 2) / 2 := by rfl

@[simp, grind =]
lemma splitQuadraticPhase_zero {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [SeminormedAddCommGroup Ep] :
    splitQuadraticPhase (0 : WithLp 2 (Em × Ep)) = 0 := by simp [splitQuadraticPhase]

@[simp, grind =]
lemma splitQuadraticPhase_neg {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [SeminormedAddCommGroup Ep] (z : WithLp 2 (Em × Ep)) :
    splitQuadraticPhase (-z) = splitQuadraticPhase z := by simp [splitQuadraticPhase]

/-- `splitQuadraticPhase` is homogeneous of degree $2$ under real scalar multiplication. -/
lemma splitQuadraticPhase_smul {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [NormedSpace ℝ Em]
    [SeminormedAddCommGroup Ep] [NormedSpace ℝ Ep] (c : ℝ) (z : WithLp 2 (Em × Ep)) :
    splitQuadraticPhase (c • z) = c ^ 2 * splitQuadraticPhase z := by
  simp only [splitQuadraticPhase, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Swapping the negative and positive factors negates `splitQuadraticPhase`. -/
lemma splitQuadraticPhase_neg_swap {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [SeminormedAddCommGroup Ep] (u : Em) (w : Ep) :
    splitQuadraticPhase (WithLp.toLp 2 (w, u)) =
      -splitQuadraticPhase (WithLp.toLp 2 (u, w)) := by
  simp only [splitQuadraticPhase_toLp]; ring

/-- `splitQuadraticPhase` is continuous on `WithLp 2 (Em × Ep)`. -/
@[fun_prop]
theorem continuous_splitQuadraticPhase {Em Ep : Type*}
    [SeminormedAddCommGroup Em] [SeminormedAddCommGroup Ep] :
    Continuous (splitQuadraticPhase : WithLp 2 (Em × Ep) → ℝ) := by
  unfold splitQuadraticPhase
  have hc : Continuous (WithLp.ofLp : WithLp 2 (Em × Ep) → Em × Ep) :=
    WithLp.prod_continuous_ofLp 2 Em Ep
  exact (((continuous_snd.comp hc).norm.pow 2).sub
    ((continuous_fst.comp hc).norm.pow 2)).div_const 2

end PhaseAPI

section IntegralAPI

variable {Em Ep : Type*}
  [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [FiniteDimensional ℝ Em]
  [MeasurableSpace Em] [BorelSpace Em]
  [NormedAddCommGroup Ep] [InnerProductSpace ℝ Ep] [FiniteDimensional ℝ Ep]
  [MeasurableSpace Ep] [BorelSpace Ep]

/-- The oscillatory integral $\int_{E_- \oplus_2 E_+} e^{i \lambda q(z)} f(z)\,dz$ associated with
`splitQuadraticPhase` at real frequency parameter `lam`. -/
noncomputable def splitQuadraticIntegral (f : WithLp 2 (Em × Ep) → ℂ) (lam : ℝ) : ℂ :=
  ∫ z : WithLp 2 (Em × Ep),
    Complex.exp (Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ)) * f z

lemma splitQuadraticIntegral_def (f : WithLp 2 (Em × Ep) → ℂ) (lam : ℝ) :
    splitQuadraticIntegral f lam =
      ∫ z : WithLp 2 (Em × Ep),
        Complex.exp (Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ)) * f z := by rfl

@[simp, grind =]
lemma splitQuadraticIntegral_zero_freq (f : WithLp 2 (Em × Ep) → ℂ) :
    splitQuadraticIntegral f 0 = ∫ z : WithLp 2 (Em × Ep), f z := by simp [splitQuadraticIntegral]

@[simp, grind =]
lemma splitQuadraticIntegral_zero_amp (lam : ℝ) :
    splitQuadraticIntegral (0 : WithLp 2 (Em × Ep) → ℂ) lam = 0 := by simp [splitQuadraticIntegral]

@[simp, grind =]
lemma splitQuadraticIntegral_const_smul (c : ℂ) (f : WithLp 2 (Em × Ep) → ℂ) (lam : ℝ) :
    splitQuadraticIntegral (c • f) lam = c * splitQuadraticIntegral f lam := by
  simp only [splitQuadraticIntegral, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1 with z; ring

/-- Pointwise $L^1$ triangle inequality for `splitQuadraticIntegral`. -/
theorem norm_splitQuadraticIntegral_le_integral_norm
    (f : WithLp 2 (Em × Ep) → ℂ) (lam : ℝ) :
    ‖splitQuadraticIntegral f lam‖ ≤ ∫ z : WithLp 2 (Em × Ep), ‖f z‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with z
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

end IntegralAPI

/-! ### Exact Fresnel--Fourier duality via Gaussian regularization -/

section FourierDuality

private lemma finrank_withLp_prod (Em Ep : Type*)
    [NormedAddCommGroup Em] [NormedSpace ℝ Em] [FiniteDimensional ℝ Em]
    [NormedAddCommGroup Ep] [NormedSpace ℝ Ep] [FiniteDimensional ℝ Ep] :
    Module.finrank ℝ (WithLp 2 (Em × Ep)) = Module.finrank ℝ Em + Module.finrank ℝ Ep :=
  (WithLp.linearEquiv 2 ℝ (Em × Ep)).finrank_eq.trans Module.finrank_prod

private lemma cpow_two_pi_div_I_sign {lam : ℝ} (hlam : 0 < lam) (s : ℝ) (d : ℕ)
    (hs : s = 1 ∨ s = -1) :
    ((2 * Real.pi : ℂ) / ((s : ℂ) * Complex.I * lam)) ^ ((d : ℂ) / 2) =
      (((2 * Real.pi / lam) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-s * Complex.I * ((Real.pi * (d : ℝ) / 4 : ℝ) : ℂ)) := by
  set r : ℝ := 2 * Real.pi / lam
  have hr : 0 < r := by positivity
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsi : ((s : ℂ) * Complex.I)⁻¹ = (-s : ℂ) * Complex.I := by
    rcases hs with rfl | rfl <;> simp
  have hz : (2 * Real.pi : ℂ) / ((s : ℂ) * Complex.I * lam) = (r : ℂ) * ((-s : ℂ) * Complex.I) := by
    simp only [r, ofReal_div, ofReal_mul, ofReal_ofNat]
    rw [mul_comm ((s : ℂ) * Complex.I) ↑lam, div_mul_eq_div_mul_one_div, one_div, hsi]
  have hne : ((r : ℂ) * ((-s : ℂ) * Complex.I)) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hr.ne')
      (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hs_ne)) I_ne_zero)
  have hnorm_si : ‖(-s : ℂ) * Complex.I‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have harg_si : ((-s : ℂ) * Complex.I).arg = -s * (Real.pi / 2) := by
    rcases hs with rfl | rfl <;> simp [arg_neg_I, arg_I]
  rw [hz, cpow_def_of_ne_zero hne, Complex.log, norm_mul, Complex.norm_of_nonneg hr.le,
    hnorm_si, mul_one, arg_ofReal_mul hr _, harg_si]
  have hexp : ((Real.log r : ℂ) + ↑(-s * (Real.pi / 2)) * Complex.I) * ((d : ℂ) / 2) =
      (((Real.log r * ((d : ℝ) / 2) : ℝ) : ℂ) +
        (-s * Complex.I * ((Real.pi * (d : ℝ) / 4 : ℝ) : ℂ))) := by push_cast; ring
  rw [hexp, Complex.exp_add, ← ofReal_exp, Real.rpow_def_of_pos hr]

private lemma tendsto_prefactor_nhdsWithin_zero {lam : ℝ} (hlam : 0 < lam) (dm dp : ℕ) :
    Tendsto (fun ε : ℝ ↦
      ((2 * Real.pi : ℂ) / ((ε : ℂ) + Complex.I * lam)) ^ ((dm : ℂ) / 2) *
        ((2 * Real.pi : ℂ) / ((ε : ℂ) - Complex.I * lam)) ^ ((dp : ℂ) / 2))
      (𝓝[>] 0)
      (𝓝 ((((2 * Real.pi / lam) ^ (((dm + dp : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((dp : ℝ) - (dm : ℝ)) / 4 : ℝ) : ℂ)))) := by
  have h1_slit : ((2 * Real.pi : ℂ) / ((0 : ℂ) + Complex.I * lam)) ∈ slitPlane := by
    rw [zero_add, mem_slitPlane_iff]; right
    have h : (2 * Real.pi : ℂ) / (Complex.I * lam) =
        ((2 * Real.pi / lam : ℝ) : ℂ) * (-Complex.I) := by
      push_cast; rw [mul_comm Complex.I ↑lam, div_mul_eq_div_mul_one_div, one_div, inv_I]
    rw [h]; simp [hlam.ne']
  have h2_slit : ((2 * Real.pi : ℂ) / ((0 : ℂ) - Complex.I * lam)) ∈ slitPlane := by
    rw [zero_sub, mem_slitPlane_iff]; right
    have h : (2 * Real.pi : ℂ) / (-(Complex.I * lam)) =
        ((2 * Real.pi / lam : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [← neg_mul, mul_comm (-Complex.I) ↑lam, div_mul_eq_div_mul_one_div,
        one_div, inv_neg, inv_I, neg_neg]
    rw [h]; simp [hlam.ne']
  have ht1 : Tendsto (fun ε : ℝ ↦
      ((2 * Real.pi : ℂ) / ((ε : ℂ) + Complex.I * lam)) ^ ((dm : ℂ) / 2)) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) / ((0 : ℂ) + Complex.I * lam)) ^ ((dm : ℂ) / 2))) :=
    ((continuousAt_cpow_const h1_slit).tendsto.comp
      ((ContinuousAt.div continuousAt_const (by fun_prop) (by simp [hlam.ne'])).tendsto.trans
        (by simp))).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun ε : ℝ ↦
      ((2 * Real.pi : ℂ) / ((ε : ℂ) - Complex.I * lam)) ^ ((dp : ℂ) / 2)) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) / ((0 : ℂ) - Complex.I * lam)) ^ ((dp : ℂ) / 2))) :=
    ((continuousAt_cpow_const h2_slit).tendsto.comp
      ((ContinuousAt.div continuousAt_const (by fun_prop) (by simp [hlam.ne'])).tendsto.trans
        (by simp))).mono_left nhdsWithin_le_nhds
  refine (ht1.mul ht2).trans ?_
  have h1 := cpow_two_pi_div_I_sign hlam 1 dm (Or.inl rfl)
  have h2 := cpow_two_pi_div_I_sign hlam (-1) dp (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, neg_neg] at h1 h2
  rw [zero_add, zero_sub, h1, ← neg_mul, h2]
  have hr : 0 < 2 * Real.pi / lam := by positivity
  have hrpow : (2 * Real.pi / lam) ^ ((dm : ℝ) / 2) * (2 * Real.pi / lam) ^ ((dp : ℝ) / 2) =
      (2 * Real.pi / lam) ^ (((dm + dp : ℝ) / 2)) := by rw [← Real.rpow_add hr, add_div]
  have hprod :
      (((2 * Real.pi / lam) ^ ((dm : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi * (dm : ℝ) / 4 : ℝ) : ℂ)) *
        ((((2 * Real.pi / lam) ^ ((dp : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi * (dp : ℝ) / 4 : ℝ) : ℂ))) =
      (((2 * Real.pi / lam) ^ (((dm + dp : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((dp : ℝ) - (dm : ℝ)) / 4 : ℝ) : ℂ)) := by
    calc _ = ((((2 * Real.pi / lam) ^ ((dm : ℝ) / 2) *
            (2 * Real.pi / lam) ^ ((dp : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((Real.pi * (dm : ℝ) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi * (dp : ℝ) / 4 : ℝ) : ℂ))) := by push_cast; ring
      _ = _ := by rw [hrpow, ← Complex.exp_add]; congr 2; push_cast; ring
  exact le_of_eq (congr_arg 𝓝 hprod)

private lemma re_neg_div_add_I_nonpos {a ε lam : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ((-a : ℂ) / ((ε : ℂ) + Complex.I * lam)).re ≤ 0 := by
  have hden : 0 < ε ^ 2 + lam ^ 2 := by positivity
  have hre : ((-a : ℂ) / ((ε : ℂ) + Complex.I * lam)).re = -(a * ε) / (ε ^ 2 + lam ^ 2) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    have hns : normSq ((ε : ℂ) + Complex.I * lam) = ε ^ 2 + lam ^ 2 := by
      rw [normSq_apply]; simp [sq]
    rw [hns]
    simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero,
      conj_re, add_re, mul_im, I_re, I_im, one_mul, add_zero]
    ring
  rw [hre]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ha hε.le)) hden.le

private lemma inner_gaussian_split_integral {Em Ep : Type*}
    [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [FiniteDimensional ℝ Em]
    [MeasurableSpace Em] [BorelSpace Em]
    [NormedAddCommGroup Ep] [InnerProductSpace ℝ Ep] [FiniteDimensional ℝ Ep]
    [MeasurableSpace Ep] [BorelSpace Ep]
    {ε lam : ℝ} (hε : 0 < ε) (η : WithLp 2 (Em × Ep)) :
    (∫ z : WithLp 2 (Em × Ep),
        Complex.exp (-((ε : ℂ) / 2) * (‖z‖ : ℂ) ^ 2 +
          Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (⟪z, η⟫_ℝ : ℂ))) =
      (((2 * Real.pi : ℂ) / ((ε : ℂ) + Complex.I * lam)) ^ ((Module.finrank ℝ Em : ℂ) / 2) *
        ((2 * Real.pi : ℂ) / ((ε : ℂ) - Complex.I * lam)) ^ ((Module.finrank ℝ Ep : ℂ) / 2)) *
      Complex.exp ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
          ((ε : ℂ) + Complex.I * lam) +
        (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
          ((ε : ℂ) - Complex.I * lam)) := by
  rw [← (WithLp.volume_preserving_toLp Em Ep).integral_comp
    (MeasurableEquiv.toLp 2 (Em × Ep)).measurableEmbedding]
  set bm : ℂ := ((ε : ℂ) + Complex.I * lam) / 2
  set bp : ℂ := ((ε : ℂ) - Complex.I * lam) / 2
  have hbm : 0 < bm.re := by simp [bm, hε]
  have hbp : 0 < bp.re := by simp [bp, hε]
  have hsplit : ∀ p : Em × Ep,
      Complex.exp (-((ε : ℂ) / 2) * (‖WithLp.toLp 2 p‖ : ℂ) ^ 2 +
          Complex.I * ((lam * splitQuadraticPhase (WithLp.toLp 2 p) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 p, η⟫_ℝ : ℂ)) =
        Complex.exp (-bm * (‖p.1‖ : ℂ) ^ 2 +
            (2 * Real.pi * Complex.I) * (⟪η.ofLp.1, p.1⟫_ℝ : ℂ)) *
          Complex.exp (-bp * (‖p.2‖ : ℂ) ^ 2 +
            (2 * Real.pi * Complex.I) * (⟪η.ofLp.2, p.2⟫_ℝ : ℂ)) := fun p ↦ by
    rw [← Complex.exp_add]; congr 1
    have hnorm : (‖WithLp.toLp 2 p‖ : ℂ) ^ 2 = (‖p.1‖ : ℂ) ^ 2 + (‖p.2‖ : ℂ) ^ 2 := by
      exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
    rw [hnorm, splitQuadraticPhase_toLp, WithLp.prod_inner_apply]
    simp only [real_inner_comm _ η.ofLp.1, real_inner_comm _ η.ofLp.2, bm, bp]
    push_cast; ring
  simp_rw [hsplit]
  change ∫ p : Em × Ep, _ ∂((volume : Measure Em).prod (volume : Measure Ep)) = _
  rw [integral_prod_mul
      (fun u : Em ↦ Complex.exp (-bm * (‖u‖ : ℂ) ^ 2 +
        (2 * Real.pi * Complex.I) * (⟪η.ofLp.1, u⟫_ℝ : ℂ)))
      (fun w : Ep ↦ Complex.exp (-bp * (‖w‖ : ℂ) ^ 2 +
        (2 * Real.pi * Complex.I) * (⟪η.ofLp.2, w⟫_ℝ : ℂ))),
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add hbm (2 * Real.pi * Complex.I) η.ofLp.1,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add hbp (2 * Real.pi * Complex.I) η.ofLp.2]
  have hpim : (Real.pi : ℂ) / bm = (2 * Real.pi : ℂ) / ((ε : ℂ) + Complex.I * lam) := by
    simp only [bm, div_div_eq_mul_div, mul_comm (Real.pi : ℂ) 2]
  have hpip : (Real.pi : ℂ) / bp = (2 * Real.pi : ℂ) / ((ε : ℂ) - Complex.I * lam) := by
    simp only [bp, div_div_eq_mul_div, mul_comm (Real.pi : ℂ) 2]
  have hexp_fn : ∀ (z : ℂ) (x : ℝ),
      (2 * Real.pi * Complex.I) ^ 2 * (x : ℂ) ^ 2 / (4 * (z / 2)) =
        (-2 * (Real.pi : ℂ) ^ 2 * (x : ℂ) ^ 2) / z := fun z x ↦ by
    have h4 : 4 * (z / 2) = 2 * z := by ring
    rw [h4, mul_pow, mul_pow, I_sq,
      show (2 ^ 2 * (Real.pi : ℂ) ^ 2 * -1) * (x : ℂ) ^ 2 =
        2 * (-2 * (Real.pi : ℂ) ^ 2 * (x : ℂ) ^ 2) by ring]
    exact mul_div_mul_left _ _ two_ne_zero
  rw [hpim, hpip, hexp_fn ((ε : ℂ) + Complex.I * lam) ‖η.ofLp.1‖,
    hexp_fn ((ε : ℂ) - Complex.I * lam) ‖η.ofLp.2‖, Complex.exp_add]
  ring

/-- **Exact Fresnel--Fourier representation for integrable Fourier pairs**: if
$f \colon E_- \oplus_2 E_+ \to \mathbb{C}$ is continuous and both $f$ and $\mathcal{F} f$ are
integrable, then for every $\lambda > 0$, `splitQuadraticIntegral f lam` equals the dual quadratic
oscillatory integral against $\mathcal{F} f$. -/
theorem splitQuadraticIntegral_eq_fourier_of_integrable {Em Ep : Type*}
    [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [FiniteDimensional ℝ Em]
    [MeasurableSpace Em] [BorelSpace Em]
    [NormedAddCommGroup Ep] [InnerProductSpace ℝ Ep] [FiniteDimensional ℝ Ep]
    [MeasurableSpace Ep] [BorelSpace Ep]
    {f : WithLp 2 (Em × Ep) → ℂ} (hf_cont : Continuous f) (hf_int : Integrable f)
    (hFf_int : Integrable (𝓕 f)) {lam : ℝ} (hlam : 0 < lam) :
    splitQuadraticIntegral f lam =
      (((2 * Real.pi / lam) ^
          (((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ)) *
        ∫ η : WithLp 2 (Em × Ep),
          Complex.exp (Complex.I *
            ((2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam : ℝ) : ℂ)) *
            𝓕 f η := by
  let regL (ε : ℝ) : ℂ := ∫ z : WithLp 2 (Em × Ep),
    Complex.exp (-((ε : ℂ) / 2) * (‖z‖ : ℂ) ^ 2) *
      (Complex.exp (Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ)) * f z)
  have hLHS : Tendsto regL (𝓝[>] 0) (𝓝 (splitQuadraticIntegral f lam)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖) ?_ ?_ hf_int.norm ?_
    · exact Eventually.of_forall fun ε ↦
        ((by fun_prop : Continuous fun z : WithLp 2 (Em × Ep) ↦
          Complex.exp (-((ε : ℂ) / 2) * (‖z‖ : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ))
          ).aestronglyMeasurable.mul
          hf_int.aestronglyMeasurable).congr (ae_of_all _ fun z ↦ mul_assoc _ _ _)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_of_all _ fun z ↦ ?_
      rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hre : (-((ε : ℂ) / 2) * (‖z‖ : ℂ) ^ 2).re ≤ 0 := by
        rw [show (-((ε : ℂ) / 2) * (‖z‖ : ℂ) ^ 2) = ((-(ε / 2 * ‖z‖ ^ 2) : ℝ) : ℂ) by
          push_cast; ring, ofReal_re]
        exact neg_nonpos.mpr (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre)
    · refine ae_of_all _ fun z ↦ ?_
      have hc : ContinuousAt (fun ε : ℝ ↦
          Complex.exp (-((ε : ℂ) / 2) * (‖z‖ : ℂ) ^ 2) *
            (Complex.exp (Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ)) * f z)) 0 := by
        fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfinv : ∀ z : WithLp 2 (Em × Ep), f z = ∫ η : WithLp 2 (Em × Ep),
      Complex.exp (2 * Real.pi * Complex.I * (⟪z, η⟫_ℝ : ℂ)) * 𝓕 f η := fun z ↦ by
    rw [← congr_fun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) z, Real.fourierInv_eq']
    congr 1 with η; rw [smul_eq_mul, real_inner_comm]; congr 2; push_cast; ring
  have hEq : ∀ ε : ℝ, 0 < ε → regL ε =
      (((2 * Real.pi : ℂ) / ((ε : ℂ) + Complex.I * lam)) ^ ((Module.finrank ℝ Em : ℂ) / 2) *
        ((2 * Real.pi : ℂ) / ((ε : ℂ) - Complex.I * lam)) ^ ((Module.finrank ℝ Ep : ℂ) / 2)) *
      ∫ η : WithLp 2 (Em × Ep),
        Complex.exp ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
            ((ε : ℂ) + Complex.I * lam) +
          (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
            ((ε : ℂ) - Complex.I * lam)) * 𝓕 f η := fun ε hε ↦ by
    have hg_int : Integrable (fun z : WithLp 2 (Em × Ep) ↦ Real.exp (-(ε / 2) * ‖z‖ ^ 2)) :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := WithLp 2 (Em × Ep))
        (b := ((ε / 2 : ℝ) : ℂ)) (by simp [hε]) 0 0).norm.congr <| ae_of_all _ fun z ↦ by
          dsimp only
          rw [show -(((ε / 2 : ℝ) : ℂ)) * (‖z‖ : ℂ) ^ 2 +
              0 * (⟪(0 : WithLp 2 (Em × Ep)), z⟫_ℝ : ℂ) =
            ((-(ε / 2) * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp, ofReal_re]
    let K : WithLp 2 (Em × Ep) → WithLp 2 (Em × Ep) → ℂ := fun z η ↦
      Complex.exp (-((ε : ℂ) / 2) * (‖z‖ : ℂ) ^ 2 +
        Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * (⟪z, η⟫_ℝ : ℂ)) * 𝓕 f η
    have hK_int : Integrable (Function.uncurry K)
        ((volume : Measure (WithLp 2 (Em × Ep))).prod volume) := by
      refine (hg_int.mul_prod hFf_int.norm).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hFf_int.aestronglyMeasurable.comp_snd)
        (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry, K]
      rw [norm_mul, Complex.exp_add, Complex.exp_add, norm_mul, norm_mul,
        show ‖Complex.exp (-((ε : ℂ) / 2) * (‖p.1‖ : ℂ) ^ 2)‖ = Real.exp (-(ε / 2) * ‖p.1‖ ^ 2) by
          rw [show -((ε : ℂ) / 2) * (‖p.1‖ : ℂ) ^ 2 = ((-(ε / 2) * ‖p.1‖ ^ 2 : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_exp, ofReal_re],
        show ‖Complex.exp (Complex.I * ((lam * splitQuadraticPhase p.1 : ℝ) : ℂ))‖ = 1 by
          rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _,
        show ‖Complex.exp (2 * Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))‖ = 1 by
          rw [show 2 * Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) =
            ((2 * Real.pi * ⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _,
        mul_one, mul_one]
    have hreg : regL ε = ∫ z, ∫ η, K z η := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [hfinv z, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [K]; rw [Complex.exp_add, Complex.exp_add]; ring
    rw [hreg, integral_integral_swap hK_int]
    have hinner : (∫ η : WithLp 2 (Em × Ep), ∫ z : WithLp 2 (Em × Ep), K z η) =
        ∫ η : WithLp 2 (Em × Ep),
          (((2 * Real.pi : ℂ) / ((ε : ℂ) + Complex.I * lam)) ^ ((Module.finrank ℝ Em : ℂ) / 2) *
            ((2 * Real.pi : ℂ) / ((ε : ℂ) - Complex.I * lam)) ^ ((Module.finrank ℝ Ep : ℂ) / 2)) *
          (Complex.exp ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
              ((ε : ℂ) + Complex.I * lam) +
            (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
              ((ε : ℂ) - Complex.I * lam)) * 𝓕 f η) :=
      integral_congr_ae (ae_of_all _ fun η ↦ by
        dsimp only [K]; rw [integral_mul_const, inner_gaussian_split_integral hε η, mul_assoc])
    rw [hinner, integral_const_mul]
  have hRHS_int : Tendsto (fun ε : ℝ ↦
      ∫ η : WithLp 2 (Em × Ep),
        Complex.exp ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
            ((ε : ℂ) + Complex.I * lam) +
          (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
            ((ε : ℂ) - Complex.I * lam)) * 𝓕 f η)
      (𝓝[>] 0)
      (𝓝 (∫ η : WithLp 2 (Em × Ep), Complex.exp (Complex.I *
          ((2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam : ℝ) : ℂ)) * 𝓕 f η)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun η ↦ ‖𝓕 f η‖) ?_ ?_
      hFf_int.norm ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      have hc : Continuous fun η : WithLp 2 (Em × Ep) ↦
          Complex.exp ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
              ((ε : ℂ) + Complex.I * lam) +
            (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
              ((ε : ℂ) - Complex.I * lam)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hFf_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_of_all _ fun η ↦ ?_
      rw [norm_mul, Complex.norm_exp, add_re]
      have hr1 : ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
          ((ε : ℂ) + Complex.I * lam)).re ≤ 0 := by
        convert re_neg_div_add_I_nonpos (a := 2 * Real.pi ^ 2 * ‖η.ofLp.1‖ ^ 2)
          (lam := lam) (by positivity) hε using 2; push_cast; ring
      have hr2 : ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
          ((ε : ℂ) - Complex.I * lam)).re ≤ 0 := by
        convert re_neg_div_add_I_nonpos (a := 2 * Real.pi ^ 2 * ‖η.ofLp.2‖ ^ 2)
          (lam := -lam) (by positivity) hε using 2; push_cast; ring
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (add_nonpos hr1 hr2))
    · refine ae_of_all _ fun η ↦ ?_
      have hc : ContinuousAt (fun ε : ℝ ↦
          Complex.exp ((-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
              ((ε : ℂ) + Complex.I * lam) +
            (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
              ((ε : ℂ) - Complex.I * lam)) * 𝓕 f η) 0 := by
        refine (ContinuousAt.cexp (ContinuousAt.add ?_ ?_)).mul continuousAt_const <;>
          exact ContinuousAt.div continuousAt_const (by fun_prop) (by simp [hlam.ne'])
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).trans (le_of_eq ?_)
      have hlamC : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
      have hexp : (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.1‖ : ℂ) ^ 2) /
            (((0 : ℝ) : ℂ) + Complex.I * lam) +
          (-2 * (Real.pi : ℂ) ^ 2 * (‖η.ofLp.2‖ : ℂ) ^ 2) /
            (((0 : ℝ) : ℂ) - Complex.I * lam) =
          Complex.I * ((2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam : ℝ) : ℂ) := by
        simp only [ofReal_zero, zero_add, zero_sub]; push_cast
        field_simp [hlamC, I_ne_zero]; rw [I_sq]; ring
      rw [hexp]
  have hRHS : Tendsto regL (𝓝[>] 0)
      (𝓝 ((((2 * Real.pi / lam) ^
            (((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ)) *
          ∫ η : WithLp 2 (Em × Ep), Complex.exp (Complex.I *
            ((2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam : ℝ) : ℂ)) * 𝓕 f η)) := by
    refine ((tendsto_prefactor_nhdsWithin_zero hlam (Module.finrank ℝ Em)
      (Module.finrank ℝ Ep)).mul hRHS_int).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hEq ε hε).symm
  exact tendsto_nhds_unique hLHS hRHS

/-- **Exact Fresnel--Fourier representation on Schwartz space**: for every
$f \in \mathcal{S}(E_- \oplus_2 E_+, \mathbb{C})$ and every $\lambda > 0$,
`splitQuadraticIntegral f lam` equals $(2\pi / \lambda)^{N/2} e^{i \pi (d_+ - d_-) / 4}$ times the
dual quadratic oscillatory integral against $\mathcal{F} f$. -/
theorem splitQuadraticIntegral_eq_fourier {Em Ep : Type*}
    [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [FiniteDimensional ℝ Em]
    [MeasurableSpace Em] [BorelSpace Em]
    [NormedAddCommGroup Ep] [InnerProductSpace ℝ Ep] [FiniteDimensional ℝ Ep]
    [MeasurableSpace Ep] [BorelSpace Ep]
    (f : 𝓢(WithLp 2 (Em × Ep), ℂ)) {lam : ℝ} (hlam : 0 < lam) :
    splitQuadraticIntegral f lam =
      (((2 * Real.pi / lam) ^
          (((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ)) *
        ∫ η : WithLp 2 (Em × Ep),
          Complex.exp (Complex.I *
            ((2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam : ℝ) : ℂ)) *
            (𝓕 (f : WithLp 2 (Em × Ep) → ℂ) η) := by
  have hF : (𝓕 (f : WithLp 2 (Em × Ep) → ℂ)) = ⇑(𝓕 f : 𝓢(WithLp 2 (Em × Ep), ℂ)) :=
    (SchwartzMap.fourier_coe f).symm
  refine splitQuadraticIntegral_eq_fourier_of_integrable f.continuous f.integrable ?_ hlam
  rw [hF]
  exact (𝓕 f : 𝓢(WithLp 2 (Em × Ep), ℂ)).integrable

end FourierDuality

/-! ### Quantitative leading-term stationary phase asymptotics -/

section LeadingAsymptotics

private lemma norm_cexp_I_mul_sub_one_le_two_rpow_half (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * |θ| ^ (1 / 2 : ℝ) := by
  rcases le_total |θ| 1 with hθ | hθ
  · have hle_abs : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
      simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    have hsq : |θ| = |θ| ^ (1 / 2 : ℝ) * |θ| ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg θ) (by positivity) (by positivity)]; norm_num
    have hhalf_le : |θ| ^ (1 / 2 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow (abs_nonneg θ) hθ (by positivity)).trans_eq (Real.one_rpow _)
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := hle_abs
      _ = |θ| ^ (1 / 2 : ℝ) * |θ| ^ (1 / 2 : ℝ) := hsq
      _ ≤ 1 * |θ| ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ 2 * |θ| ^ (1 / 2 : ℝ) := by linarith [Real.rpow_nonneg (abs_nonneg θ) (1 / 2 : ℝ)]
  · have h1_le : (1 : ℝ) ≤ |θ| ^ (1 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow zero_le_one hθ (by positivity : (0 : ℝ) ≤ 1 / 2)
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      _ ≤ 2 * |θ| ^ (1 / 2 : ℝ) := by linarith

private lemma one_add_norm_rpow_neg_le_japanese {E : Type*} [SeminormedAddCommGroup E]
    {m : ℕ} (η : E) :
    ((1 + ‖η‖ : ℝ) ^ (m : ℕ))⁻¹ ≤ (1 + ‖η‖ ^ 2) ^ (-(m : ℝ) / 2) := by
  have h1 : 1 + ‖η‖ ^ 2 ≤ (1 + ‖η‖) ^ 2 := by nlinarith [norm_nonneg η]
  have h2 : (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + ‖η‖ := by
    calc (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((1 + ‖η‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_two]; exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 1 + ‖η‖ := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have h3 : ((1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (m : ℕ) ≤ (1 + ‖η‖) ^ (m : ℕ) :=
    pow_le_pow_left₀ (by positivity) h2 m
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * m = (m : ℝ) / 2 by ring] at h3
  rw [show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) h3

/-- **Quantitative stationary phase for split-signature quadratic forms**: on
`WithLp 2 (Em × Ep)` of total dimension $N = \dim_{\mathbb{R}} E_- + \dim_{\mathbb{R}} E_+$,
for every radius $R > 0$ there exists $C > 0$ such that for every amplitude
$f \in C^{N+2}(E_- \oplus_2 E_+, \mathbb{C})$ supported in $\overline{B}_R(0)$ with
$\|D^k f\| \le A$ ($0 \le k \le N + 2$) and every $\lambda > 0$, `splitQuadraticIntegral f lam`
differs from $(2\pi / \lambda)^{N/2} e^{i \pi (\dim E_+ - \dim E_-) / 4} f(0)$ by at most
$C A \lambda^{-(N + 1)/2}$. -/
theorem exists_norm_splitQuadraticIntegral_sub_leading_le (Em Ep : Type*)
    [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [FiniteDimensional ℝ Em]
    [MeasurableSpace Em] [BorelSpace Em]
    [NormedAddCommGroup Ep] [InnerProductSpace ℝ Ep] [FiniteDimensional ℝ Ep]
    [MeasurableSpace Ep] [BorelSpace Ep]
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {f : WithLp 2 (Em × Ep) → ℂ} {A : ℝ},
      0 ≤ A →
      ContDiff ℝ (Module.finrank ℝ Em + Module.finrank ℝ Ep + 2 : ℕ) f →
      tsupport f ⊆ closedBall 0 R →
      (∀ k ≤ Module.finrank ℝ Em + Module.finrank ℝ Ep + 2, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ A) →
      ∀ {lam : ℝ}, 0 < lam →
        ‖splitQuadraticIntegral f lam -
          (((2 * Real.pi / lam) ^
              (((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ)) *
            f 0‖ ≤
          C * A * lam ^ (-(((Module.finrank ℝ Em + Module.finrank ℝ Ep + 1 : ℝ) / 2))) := by
  let N : ℕ := Module.finrank ℝ Em + Module.finrank ℝ Ep
  have hfinP : Module.finrank ℝ (WithLp 2 (Em × Ep)) = N := finrank_withLp_prod Em Ep
  let g₀ : WithLp 2 (Em × Ep) → ℝ := fun η ↦ (1 + ‖η‖ ^ 2) ^ (-((N + 1 : ℝ)) / 2)
  have hg₀_int : Integrable g₀ :=
    integrable_rpow_neg_one_add_norm_sq (by rw [hfinP]; exact_mod_cast Nat.lt_succ_self N)
  have hball_pos : 0 < volume (ball (0 : WithLp 2 (Em × Ep)) R) :=
    measure_ball_pos volume _ hR
  have hS_fin : volume (closedBall (0 : WithLp 2 (Em × Ep)) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : WithLp 2 (Em × Ep)) R).measure_lt_top.ne
  have hg₀_int_pos : 0 < ∫ η, g₀ η := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hg₀_int]
    have hsupp_univ : support g₀ = univ := eq_univ_of_forall fun η ↦ (by positivity : 0 < g₀ η).ne'
    rw [hsupp_univ]
    exact hball_pos.trans_le (measure_mono (subset_univ _))
  let K_R : ℝ := (2 : ℝ) ^ (N + 2) * volume.real (closedBall (0 : WithLp 2 (Em × Ep)) R)
  have hK_R_pos : 0 < K_R :=
    mul_pos (by positivity)
      (ENNReal.toReal_pos (hball_pos.trans_le (measure_mono ball_subset_closedBall)).ne' hS_fin)
  let C_main : ℝ :=
    (2 * Real.pi) ^ ((N : ℝ) / 2) * (2 * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi) *
      K_R * (∫ η, g₀ η)
  refine ⟨C_main, by positivity, fun {f A} hA hf hsupp hfA {lam} hlam ↦ ?_⟩
  have hdecay : ∀ η : WithLp 2 (Em × Ep), (1 + ‖η‖) ^ (N + 2) * ‖𝓕 f η‖ ≤ K_R * A := fun η ↦ by
    simpa [K_R, mul_assoc, mul_left_comm, mul_comm] using
      TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS_fin hsupp hfA η
  have hf_cont : Continuous f := hf.continuous
  have hf_int : Integrable f :=
    hf_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : WithLp 2 (Em × Ep)) R) ((subset_tsupport f).trans hsupp))
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf_int
  have hFf_int : Integrable (𝓕 f) :=
    (hg₀_int.const_mul (K_R * A)).mono' hFf_cont.aestronglyMeasurable (ae_of_all _ fun η ↦ by
      have h1 : ‖𝓕 f η‖ ≤ K_R * A * ((1 + ‖η‖) ^ (N + 2))⁻¹ :=
        (le_div_iff₀' (by positivity)).mpr (hdecay η) |>.trans_eq (div_eq_mul_inv _ _)
      have h2 : ((1 + ‖η‖) ^ (N + 2))⁻¹ ≤ ((1 + ‖η‖) ^ (N + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg η]) (by omega))
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (by simpa [g₀] using one_add_norm_rpow_neg_le_japanese (m := N + 1) η))
        (by positivity)))
  have hweight_bound : ∀ η, ‖η‖ * ‖𝓕 f η‖ ≤ K_R * A * g₀ η := fun η ↦ by
    have h1 : (1 + ‖η‖) * ‖𝓕 f η‖ ≤ K_R * A * ((1 + ‖η‖) ^ (N + 1))⁻¹ :=
      ((le_div_iff₀' (by positivity)).mpr
        (by simpa [pow_succ, mul_assoc] using hdecay η)).trans_eq (div_eq_mul_inv _ _)
    exact ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h1).trans
      (mul_le_mul_of_nonneg_left
        (by simpa [g₀] using one_add_norm_rpow_neg_le_japanese (m := N + 1) η) (by positivity))
  have hf0 : f 0 = ∫ η : WithLp 2 (Em × Ep), 𝓕 f η := by
    rw [← congr_fun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) 0, Real.fourierInv_eq']; simp
  rw [splitQuadraticIntegral_eq_fourier_of_integrable hf_cont hf_int hFf_int hlam, hf0]
  set pref : ℂ :=
    (((2 * Real.pi / lam) ^ (((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ))
  have hN_cast : (Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) = (N : ℝ) := by
    dsimp [N]; push_cast; rfl
  have hpref_norm : ‖pref‖ = (2 * Real.pi) ^ ((N : ℝ) / 2) * lam ^ (-((N : ℝ) / 2)) := by
    simp only [pref, hN_cast, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.div_rpow (by positivity) hlam.le, div_eq_mul_inv, Real.rpow_neg hlam.le]
  let phase (η : WithLp 2 (Em × Ep)) : ℂ :=
    Complex.exp (Complex.I *
      ((2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam : ℝ) : ℂ))
  have hphase_int : Integrable (fun η ↦ phase η * 𝓕 f η) :=
    hFf_int.norm.mono' ((by fun_prop : Continuous phase).aestronglyMeasurable.mul
      hFf_int.aestronglyMeasurable) (ae_of_all _ fun η ↦ by
        dsimp only [phase]
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hsub : pref * (∫ η, phase η * 𝓕 f η) - pref * (∫ η, 𝓕 f η) =
      pref * ∫ η, (phase η - 1) * 𝓕 f η := by
    rw [← mul_sub, ← integral_sub hphase_int hFf_int]; congr 2 with η; ring
  change ‖pref * (∫ η, phase η * 𝓕 f η) - pref * (∫ η, 𝓕 f η)‖ ≤ _
  rw [hsub, norm_mul, hpref_norm]
  have hpnt : ∀ η, ‖(phase η - 1) * 𝓕 f η‖ ≤
      (2 * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * lam ^ (-(1 / 2 : ℝ))) * (K_R * A * g₀ η) :=
    fun η ↦ by
      rw [norm_mul]
      have hθ : |2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam| ≤
          2 * Real.pi ^ 2 * ‖η‖ ^ 2 / lam := by
        rw [abs_div, abs_of_pos hlam, div_le_div_iff_of_pos_right hlam, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2)]
        gcongr
        have hn : ‖η‖ ^ 2 = ‖η.ofLp.1‖ ^ 2 + ‖η.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
        rw [hn, abs_le]
        constructor <;> nlinarith [sq_nonneg ‖η.ofLp.1‖, sq_nonneg ‖η.ofLp.2‖]
      have hph : ‖phase η - 1‖ ≤
          2 * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * lam ^ (-(1 / 2 : ℝ)) * ‖η‖ := by
        calc ‖phase η - 1‖
            ≤ 2 * |2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam| ^ (1 / 2 : ℝ) :=
              norm_cexp_I_mul_sub_one_le_two_rpow_half _
          _ ≤ 2 * (2 * Real.pi ^ 2 * ‖η‖ ^ 2 / lam) ^ (1 / 2 : ℝ) := by gcongr
          _ = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * lam ^ (-(1 / 2 : ℝ)) * ‖η‖ := by
              rw [Real.div_rpow (by positivity) hlam.le,
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow two_pos.le (by positivity),
                ← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le,
                ← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η),
                div_eq_mul_inv, ← Real.rpow_neg hlam.le]
              norm_num; ring
      exact ((mul_le_mul_of_nonneg_right hph (norm_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (hweight_bound η) (by positivity))
  have hint_le : ‖∫ η, (phase η - 1) * 𝓕 f η‖ ≤
      (2 * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * lam ^ (-(1 / 2 : ℝ))) *
        (K_R * A * ∫ η, g₀ η) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono ((hphase_int.sub hFf_int).norm.congr (ae_of_all _ fun η ↦ by
      simp [sub_mul])) ((hg₀_int.const_mul (K_R * A)).const_mul _) hpnt).trans_eq ?_
    rw [integral_const_mul, integral_const_mul]
  calc (2 * Real.pi) ^ ((N : ℝ) / 2) * lam ^ (-((N : ℝ) / 2)) *
        ‖∫ η, (phase η - 1) * 𝓕 f η‖
      ≤ (2 * Real.pi) ^ ((N : ℝ) / 2) * lam ^ (-((N : ℝ) / 2)) *
          ((2 * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * lam ^ (-(1 / 2 : ℝ))) *
            (K_R * A * ∫ η, g₀ η)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C_main * A * (lam ^ (-((N : ℝ) / 2)) * lam ^ (-(1 / 2 : ℝ))) := by
        dsimp only [C_main]; ring
    _ = C_main * A *
          lam ^ (-(((Module.finrank ℝ Em + Module.finrank ℝ Ep + 1 : ℝ) / 2))) := by
        rw [← Real.rpow_add hlam, show -((N : ℝ) / 2) + -(1 / 2 : ℝ) =
          -(((Module.finrank ℝ Em + Module.finrank ℝ Ep + 1 : ℝ) / 2)) by
          dsimp [N]; push_cast; ring]

/-- **Non-vacuity and $\lambda^{-N/2}$ sharpness witness**: there exists a smooth amplitude
$f \in C^\infty_c(E_- \oplus_2 E_+, \mathbb{C})$ supported in $\overline{B}_1(0)$ with $f(0) = 1$
such that `‖splitQuadraticIntegral f lam‖` is bounded below by $c_0 \lambda^{-N/2}$ for all
sufficiently large $\lambda > 0$. -/
theorem exists_splitQuadraticIntegral_bump_asymptotics (Em Ep : Type*)
    [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [FiniteDimensional ℝ Em]
    [MeasurableSpace Em] [BorelSpace Em]
    [NormedAddCommGroup Ep] [InnerProductSpace ℝ Ep] [FiniteDimensional ℝ Ep]
    [MeasurableSpace Ep] [BorelSpace Ep] :
    ∃ (f : WithLp 2 (Em × Ep) → ℂ) (c₀ Λ : ℝ),
      0 < c₀ ∧ 0 < Λ ∧ ContDiff ℝ ∞ f ∧
      tsupport f ⊆ closedBall 0 1 ∧ f 0 = 1 ∧
      ∀ lam ≥ Λ,
        c₀ * lam ^ (-(((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2))) ≤
          ‖splitQuadraticIntegral f lam‖ := by
  let N : ℕ := Module.finrank ℝ Em + Module.finrank ℝ Ep
  let b : ContDiffBump (0 : WithLp 2 (Em × Ep)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : WithLp 2 (Em × Ep) → ℂ := fun z ↦ (b z : ℂ)
  have hf_smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp : tsupport f ⊆ closedBall (0 : WithLp 2 (Em × Ep)) 1 :=
    (closure_mono fun z hz ↦ by simpa [f] using hz).trans b.tsupport_eq.le
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      ((subset_tsupport f).trans hsupp)
  have hf0 : f 0 = 1 := by simp [f, b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
  have hf_fin : ContDiff ℝ (Module.finrank ℝ Em + Module.finrank ℝ Ep + 2 : ℕ) f :=
    hf_smooth.of_le (by simp)
  obtain ⟨A, hA0, hA⟩ := hcs.exists_bound_iteratedFDeriv_of_contDiff
    (n := Module.finrank ℝ Em + Module.finrank ℝ Ep + 2) hf_fin
  obtain ⟨C, _, hC⟩ := exists_norm_splitQuadraticIntegral_sub_leading_le Em Ep (R := 1) zero_lt_one
  let L₀ : ℝ := (2 * Real.pi) ^ ((N : ℝ) / 2)
  have hL₀_pos : 0 < L₀ := by positivity
  let Λ : ℝ := max 1 (((2 * (C * A + 1)) / L₀) ^ (2 : ℝ))
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨f, L₀ / 2, Λ, by positivity, hΛ_pos, hf_smooth, hsupp, hf0, fun lam hlam_ge ↦ ?_⟩
  have hlam : 0 < lam := hΛ_pos.trans_le hlam_ge
  have hrem := hC hA0 hf_fin hsupp hA hlam
  set lead : ℂ :=
    (((2 * Real.pi / lam) ^ (((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ))
  have hN_cast : (Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) = (N : ℝ) := by
    dsimp [N]; push_cast; rfl
  have hlead_norm : ‖lead‖ = L₀ * lam ^ (-((N : ℝ) / 2)) := by
    simp only [lead, hN_cast, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one, L₀]
    rw [Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.div_rpow (by positivity) hlam.le, div_eq_mul_inv, Real.rpow_neg hlam.le]
  have hrem' : ‖splitQuadraticIntegral f lam - lead‖ ≤
      C * A * (lam ^ (-((N : ℝ) / 2)) * lam ^ (-(1 / 2 : ℝ))) := by
    have hexp : -(((Module.finrank ℝ Em + Module.finrank ℝ Ep + 1 : ℝ) / 2)) =
        -((N : ℝ) / 2) + -(1 / 2 : ℝ) := by dsimp [N]; push_cast; ring
    rw [hf0, mul_one] at hrem
    simpa [lead, hexp, Real.rpow_add hlam, mul_assoc] using hrem
  have hlam_half : C * A * lam ^ (-(1 / 2 : ℝ)) ≤ L₀ / 2 := by
    have hsqrt : (2 * (C * A + 1)) / L₀ ≤ lam ^ (1 / 2 : ℝ) := by
      calc (2 * (C * A + 1)) / L₀
          = (((2 * (C * A + 1)) / L₀) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ lam ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity)
            ((le_max_right _ _).trans hlam_ge) (by positivity)
    rw [Real.rpow_neg hlam.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hL₀_pos).mp hsqrt
    nlinarith [hL₀_pos]
  have htri : ‖lead‖ - ‖splitQuadraticIntegral f lam - lead‖ ≤ ‖splitQuadraticIntegral f lam‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le lead (lead - splitQuadraticIntegral f lam)
  have hsmall : ‖splitQuadraticIntegral f lam - lead‖ ≤ (L₀ / 2) * lam ^ (-((N : ℝ) / 2)) :=
    hrem'.trans ((mul_le_mul_of_nonneg_right hlam_half (by positivity)).trans_eq' (by ring))
  rw [hN_cast]; linarith

end LeadingAsymptotics

end Microlocal
