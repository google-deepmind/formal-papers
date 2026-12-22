module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.Recurrence

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Azimuthal Fourier Series and Cohl–Dominici Expansions

This module develops azimuthal Fourier cosine expansions of logarithmic, reciprocal, and arbitrary
complex/real power-law kernels $(\cosh\eta - \cos\psi)^\nu$ and $(z - \cos\psi)^p$,
$(z - \cos\psi)^{-q}$ in terms of associated Legendre functions of the first kind
`Complex.assocLegendreFirst` and `Real.assocLegendreFirst`, together with Fourier cosine
coefficient uniqueness on $\mathbb{R}$.

## Main declarations

* `Real.neumannFactor`: the Neumann factor $\varepsilon_n = 1$ ($n = 0$) and $2$ ($n \ge 1$),
  with `neumannFactor_def`, `neumannFactor_zero`, `neumannFactor_succ`, `neumannFactor_of_pos`,
  and `neumannFactor_eq_two_sub`.
* `Real.cosh_sub_cos_pos`, `Real.hasSum_log_cosh_sub_cos`, `Real.summable_log_cosh_sub_cos_norm`,
  `Real.hasSum_inv_cosh_sub_cos`: positivity of $\cosh\eta - \cos\psi$ for $\eta > 0$ and the
  azimuthal Fourier series of $\log(\cosh\eta - \cos\psi)$ and $(\cosh\eta - \cos\psi)^{-1}$
  with uniform majorant summability.
* `Complex.hasSum_cosh_sub_cos_cpow`, `Complex.norm_cosh_sub_cos_cpow_term_le`,
  `Complex.summable_cosh_sub_cos_cpow_majorant`, `Complex.hasSum_deriv_cosh_sub_cos_cpow_degree`,
  `Real.hasSum_cosh_sub_cos_rpow`: Cohl–Dominici azimuthal Fourier expansion for arbitrary complex
  degree $\nu \notin \{-1, -2, \dots\}$ and real degree $\nu$, together with locally uniform
  geometric majorant bounds and termwise degree differentiation.
* `Real.cosh_sub_cos_pow`, `Real.sub_cos_pow`: finite azimuthal cosine expansions for positive
  integer powers $(\cosh\eta - \cos\psi)^p$ and $(z - \cos\psi)^p$ ($z > 1$).
* `Real.hasSum_inv_cosh_sub_cos_pow`, `Real.hasSum_inv_sub_cos_pow`: azimuthal Fourier cosine
  expansions for negative integer powers $(\cosh\eta - \cos\psi)^{-q}$ and $(z - \cos\psi)^{-q}$
  ($q \ge 1$, $z > 1$) via Euler's hypergeometric transformation.
* `Real.eq_of_hasSum_cos_mul`: uniqueness of absolutely summable Fourier cosine coefficients.

## References

* Howard S. Cohl, *Fourier expansions for a logarithmic fundamental solution of the polyharmonic
  equation*, arXiv:1202.1811 (2012) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Real Topology

namespace Real

/-! ### 1. The Neumann Factor -/

/-- The Neumann factor $\varepsilon_n$, taking the value `1` at `n = 0` and `2` for `n ≥ 1`. -/
def neumannFactor (n : ℕ) : ℝ :=
  if n = 0 then 1 else 2

/-- Definitional unfolding of `Real.neumannFactor`. -/
theorem neumannFactor_def (n : ℕ) : neumannFactor n = if n = 0 then 1 else 2 :=
  (rfl)

/-- At `n = 0`, the Neumann factor equals `1`. -/
@[simp, grind =]
theorem neumannFactor_zero : neumannFactor 0 = 1 := by
  simp [neumannFactor_def]

/-- At successor indices `n + 1`, the Neumann factor equals `2`. -/
@[simp, grind =]
theorem neumannFactor_succ (n : ℕ) : neumannFactor (n + 1) = 2 := by
  simp [neumannFactor_def]

/-- For every positive natural number `n`, `Real.neumannFactor n = 2`. -/
@[simp, grind =]
theorem neumannFactor_of_pos {n : ℕ} (hn : 0 < n) : neumannFactor n = 2 := by
  simp [neumannFactor_def, hn.ne']

/-- Difference representation `Real.neumannFactor n = 2 - (if n = 0 then 1 else 0)`. -/
theorem neumannFactor_eq_two_sub (n : ℕ) :
    neumannFactor n = 2 - if n = 0 then (1 : ℝ) else 0 := by
  cases n <;> simp [neumannFactor_def]; norm_num

/-- Strict positivity of `Real.neumannFactor n`. -/
theorem neumannFactor_pos (n : ℕ) : 0 < neumannFactor n := by
  cases n <;> simp

/-- Upper bound `Real.neumannFactor n ≤ 2`. -/
theorem neumannFactor_le_two (n : ℕ) : neumannFactor n ≤ 2 := by
  cases n <;> simp

/-! ### 2. Azimuthal Fourier Series of $\log(\cosh\eta - \cos\psi)$ and
$(\cosh\eta - \cos\psi)^{-1}$ -/

/-- For `0 < η`, `Real.cosh η - Real.cos ψ` is strictly positive for every `ψ : ℝ`. -/
theorem cosh_sub_cos_pos {η : ℝ} (hη : 0 < η) (ψ : ℝ) : 0 < cosh η - cos ψ := by
  have h1 : 1 < cosh η := one_lt_cosh.mpr hη.ne'
  have h2 : cos ψ ≤ 1 := cos_le_one ψ
  linarith

private lemma exp_neg_lt_one {η : ℝ} (hη : 0 < η) : exp (-η) < 1 :=
  exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)

private lemma norm_exp_neg_add_I_mul {η : ℝ} (ψ : ℝ) :
    ‖Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I)‖ = exp (-η) := by
  rw [Complex.norm_exp]
  simp [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]

private lemma exp_neg_add_I_mul_eq (η ψ : ℝ) :
    Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I) =
      ((exp (-η) * cos ψ : ℝ) : ℂ) + ((exp (-η) * sin ψ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  push_cast
  ring

private lemma exp_neg_add_I_mul_pow (η ψ : ℝ) (k : ℕ) :
    (Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I)) ^ k =
      ((exp (-(k : ℝ) * η) * cos ((k : ℝ) * ψ) : ℝ) : ℂ) +
      ((exp (-(k : ℝ) * η) * sin ((k : ℝ) * ψ) : ℝ) : ℂ) * Complex.I := by
  rw [← Complex.exp_natCast_mul]
  have hexp : (k : ℂ) * (-(η : ℂ) + (ψ : ℂ) * Complex.I) =
      ((-(k : ℝ) * η : ℝ) : ℂ) + (((k : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  push_cast; ring

private lemma cosh_sub_cos_eq_exp_mul_norm_sq (η ψ : ℝ) :
    cosh η - cos ψ =
      (exp η / 2) * ‖1 - Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I)‖ ^ 2 := by
  let w : ℂ := Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I)
  have hns : ‖1 - w‖ ^ 2 = 1 - 2 * exp (-η) * cos ψ + exp (-2 * η) := by
    rw [← Complex.normSq_eq_norm_sq, show w =
        ((exp (-η) * cos ψ : ℝ) : ℂ) + ((exp (-η) * sin ψ : ℝ) : ℂ) * Complex.I from
      exp_neg_add_I_mul_eq η ψ]
    have hre : (1 - (((exp (-η) * cos ψ : ℝ) : ℂ) +
        ((exp (-η) * sin ψ : ℝ) : ℂ) * Complex.I)).re = 1 - exp (-η) * cos ψ := by
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    have him : (1 - (((exp (-η) * cos ψ : ℝ) : ℂ) +
        ((exp (-η) * sin ψ : ℝ) : ℂ) * Complex.I)).im = -(exp (-η) * sin ψ) := by
      simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_I_im, Complex.ofReal_re, zero_add, zero_sub]
    rw [Complex.normSq_apply, hre, him]
    have hsc : sin ψ ^ 2 + cos ψ ^ 2 = 1 := sin_sq_add_cos_sq ψ
    have he2 : exp (-η) * exp (-η) = exp (-2 * η) := by rw [← exp_add]; ring_nf
    calc (1 - exp (-η) * cos ψ) * (1 - exp (-η) * cos ψ) +
          (-(exp (-η) * sin ψ)) * (-(exp (-η) * sin ψ))
        = 1 - 2 * exp (-η) * cos ψ + exp (-η) * exp (-η) * (sin ψ ^ 2 + cos ψ ^ 2) := by ring
      _ = 1 - 2 * exp (-η) * cos ψ + exp (-2 * η) := by rw [hsc, mul_one, he2]
  rw [hns, cosh_eq]
  have he_cancel : exp η * exp (-η) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have he_2 : exp η * exp (-2 * η) = exp (-η) := by rw [← exp_add]; ring_nf
  calc (exp η + exp (-η)) / 2 - cos ψ
      = (exp η + exp η * exp (-2 * η)) / 2 - (exp η * exp (-η)) * cos ψ := by
        rw [he_cancel, he_2, one_mul]
    _ = (exp η / 2) * (1 - 2 * exp (-η) * cos ψ + exp (-2 * η)) := by ring

/-- Azimuthal Fourier cosine series of $\log(\cosh\eta - \cos\psi)$ for `0 < η`:
$$\sum_{n=0}^{\infty} \frac{-2 e^{-(n + 1)\eta}}{n + 1} \cos((n + 1)\psi)
  = \log(\cosh\eta - \cos\psi) - (\eta - \log 2).$$ -/
theorem hasSum_log_cosh_sub_cos {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ -(2 : ℝ) * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) *
        cos (((n + 1 : ℕ) : ℝ) * ψ))
      (log (cosh η - cos ψ) - (η - log 2)) := by
  let w : ℂ := Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ < 1 := by rw [norm_exp_neg_add_I_mul]; exact exp_neg_lt_one hη
  have h1mw_ne : 1 - w ≠ 0 := fun h ↦ by
    have hw1 : w = 1 := (sub_eq_zero.mp h).symm
    rw [hw1, norm_one] at hw_norm
    exact lt_irrefl 1 hw_norm
  have hnorm_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1mw_ne
  have hlog_lhs : (-2 * (-Complex.log (1 - w))).re = log (cosh η - cos ψ) - (η - log 2) := by
    have h1 : (-2 * (-Complex.log (1 - w))).re = 2 * (Complex.log (1 - w)).re := by
      have h2 : (-2 : ℂ) * (-Complex.log (1 - w)) = ((2 : ℝ) : ℂ) * Complex.log (1 - w) := by
        push_cast; ring
      rw [h2, Complex.re_ofReal_mul]
    rw [h1, Complex.log_re, cosh_sub_cos_eq_exp_mul_norm_sq η ψ,
      log_mul (div_pos (exp_pos η) two_pos).ne' (sq_pos_of_pos hnorm_pos).ne',
      log_div (exp_pos η).ne' two_ne_zero, log_exp, log_pow, Nat.cast_ofNat]
    ring
  have hs := Complex.hasSum_re ((Complex.hasSum_taylorSeries_neg_log' hw_norm).mul_left (-2 : ℂ))
  rw [hlog_lhs] at hs
  refine hs.congr_fun fun n ↦ Eq.symm ?_
  have hpow := exp_neg_add_I_mul_pow η ψ (n + 1)
  have hterm : (-2 : ℂ) * (w ^ (n + 1) / ((n : ℂ) + 1)) =
      ((-(2 : ℝ) * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) *
        cos (((n + 1 : ℕ) : ℝ) * ψ) : ℝ) : ℂ) +
      ((-(2 : ℝ) * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) *
        sin (((n + 1 : ℕ) : ℝ) * ψ) : ℝ) : ℂ) * Complex.I := by
    dsimp [w]; rw [hpow]; push_cast; ring
  rw [hterm, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

/-- Pointwise `ψ`-uniform norm bound for the terms of `Real.hasSum_log_cosh_sub_cos`. -/
theorem norm_log_cosh_sub_cos_term_le (η ψ : ℝ) (n : ℕ) :
    ‖-(2 : ℝ) * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) *
        cos (((n + 1 : ℕ) : ℝ) * ψ)‖ ≤
      2 * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg, abs_two,
    abs_of_pos (exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  calc 2 * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) * |cos (((n + 1 : ℕ) : ℝ) * ψ)|
      ≤ (2 * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ)) * 1 := by
        gcongr; exact abs_cos_le_one _
    _ = 2 * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) := mul_one _

/-- Summability of the `ψ`-uniform majorant for `Real.hasSum_log_cosh_sub_cos`. -/
theorem summable_log_cosh_sub_cos_majorant {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ ↦ 2 * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ)) := by
  refine (hasSum_log_cosh_sub_cos hη 0).summable.neg.congr fun n ↦ ?_
  simp only [mul_zero, cos_zero, mul_one]
  ring

/-- Absolute summability of the azimuthal Fourier series of `log (cosh η - cos ψ)`, uniform in `ψ`
via `Real.norm_log_cosh_sub_cos_term_le` and `Real.summable_log_cosh_sub_cos_majorant`. -/
theorem summable_log_cosh_sub_cos_norm {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    Summable (fun n : ℕ ↦ ‖-(2 : ℝ) * exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) *
      cos (((n + 1 : ℕ) : ℝ) * ψ)‖) :=
  (summable_log_cosh_sub_cos_majorant hη).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_log_cosh_sub_cos_term_le η ψ)

/-- Azimuthal Fourier cosine series of $(\cosh\eta - \cos\psi)^{-1}$ for `0 < η`:
$$\sum_{n=0}^{\infty} \varepsilon_n \cos(n\psi) \frac{e^{-n\eta}}{\sinh\eta}
  = \frac{1}{\cosh\eta - \cos\psi}.$$ -/
theorem hasSum_inv_cosh_sub_cos {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ neumannFactor n * cos ((n : ℝ) * ψ) * exp (-(n : ℝ) * η) / sinh η)
      (1 / (cosh η - cos ψ)) := by
  let w : ℂ := Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ < 1 := by rw [norm_exp_neg_add_I_mul]; exact exp_neg_lt_one hη
  have h1mw_ne : 1 - w ≠ 0 := fun h ↦ by
    have hw1 : w = 1 := (sub_eq_zero.mp h).symm
    rw [hw1, norm_one] at hw_norm
    exact lt_irrefl 1 hw_norm
  have hgeom : HasSum (fun n : ℕ ↦ w ^ n) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw_norm
  have hgeom2 : HasSum (fun n : ℕ ↦ (neumannFactor n : ℂ) * w ^ n) (2 * (1 - w)⁻¹ - 1) := by
    refine ((hgeom.mul_left 2).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun fun n ↦ ?_
    cases n <;> simp; ring
  have hre := Complex.hasSum_re (hgeom2.div_const (sinh η : ℂ))
  have hrhs : ((2 * (1 - w)⁻¹ - 1) / (sinh η : ℂ)).re = 1 / (cosh η - cos ψ) := by
    have hinv_re : (2 * (1 - w)⁻¹ - 1).re = sinh η / (cosh η - cos ψ) := by
      have hns : ((‖1 - w‖ ^ 2 : ℝ) : ℂ) = (1 - w) * (1 - starRingEnd ℂ w) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]
      have hns_ne : ((‖1 - w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1mw_ne))
      have hratio : 2 * (1 - w)⁻¹ - 1 = (1 + w) * (1 - starRingEnd ℂ w) /
          ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
        field_simp [h1mw_ne, hns_ne]; rw [hns]; ring
      have hnum_re : ((1 + w) * (1 - starRingEnd ℂ w)).re = 1 - exp (-2 * η) := by
        have hw_re : w.re = exp (-η) * cos ψ := by
          dsimp only [w]; rw [exp_neg_add_I_mul_eq]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
            neg_zero, add_zero]
        have hw_im : w.im = exp (-η) * sin ψ := by
          dsimp only [w]; rw [exp_neg_add_I_mul_eq]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
            zero_add]
        have hsc : cos ψ ^ 2 + sin ψ ^ 2 = 1 := cos_sq_add_sin_sq ψ
        have he2 : exp (-η) ^ 2 = exp (-2 * η) := by rw [sq, ← exp_add]; ring_nf
        simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.one_re,
          Complex.add_im, Complex.sub_im, Complex.one_im, Complex.conj_re, Complex.conj_im,
          hw_re, hw_im]
        calc (1 + exp (-η) * cos ψ) * (1 - exp (-η) * cos ψ) -
              (0 + exp (-η) * sin ψ) * (0 - -(exp (-η) * sin ψ))
            = 1 - exp (-η) ^ 2 * (cos ψ ^ 2 + sin ψ ^ 2) := by ring
          _ = 1 - exp (-2 * η) := by rw [hsc, mul_one, he2]
      rw [hratio, Complex.div_ofReal_re, hnum_re]
      have hden : ‖1 - w‖ ^ 2 = (cosh η - cos ψ) / (exp η / 2) := by
        rw [cosh_sub_cos_eq_exp_mul_norm_sq η ψ,
          mul_div_cancel_left₀ _ (div_pos (exp_pos η) two_pos).ne']
      rw [hden, div_div_eq_mul_div, sinh_eq]
      have he_2 : exp η * exp (-2 * η) = exp (-η) := by rw [← exp_add]; ring_nf
      calc (1 - exp (-2 * η)) * (exp η / 2) / (cosh η - cos ψ)
          = (exp η - exp η * exp (-2 * η)) / 2 / (cosh η - cos ψ) := by ring
        _ = (exp η - exp (-η)) / 2 / (cosh η - cos ψ) := by rw [he_2]
    rw [Complex.div_ofReal_re, hinv_re, div_div, mul_comm (cosh η - cos ψ) (sinh η), ← div_div,
      div_self (sinh_pos_iff.mpr hη).ne']
  rw [hrhs] at hre
  refine hre.congr_fun fun n ↦ Eq.symm ?_
  have hpow := exp_neg_add_I_mul_pow η ψ n
  have hrew : ((neumannFactor n : ℂ) * w ^ n) / (sinh η : ℂ) =
      (((neumannFactor n * cos ((n : ℝ) * ψ) * exp (-(n : ℝ) * η) / sinh η : ℝ) : ℂ) +
        ((neumannFactor n * sin ((n : ℝ) * ψ) * exp (-(n : ℝ) * η) / sinh η : ℝ) : ℂ) *
          Complex.I) := by
    dsimp [w]; rw [hpow]; push_cast; ring
  rw [hrew, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

/-- Absolute summability of the azimuthal Fourier series of `(cosh η - cos ψ)⁻¹`. -/
theorem summable_inv_cosh_sub_cos_norm {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    Summable (fun n : ℕ ↦
      ‖neumannFactor n * cos ((n : ℝ) * ψ) * exp (-(n : ℝ) * η) / sinh η‖) := by
  have hsh : 0 < sinh η := sinh_pos_iff.mpr hη
  refine ((summable_geometric_of_lt_one (exp_pos (-η)).le
    (exp_neg_lt_one hη)).mul_left (2 / sinh η)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (neumannFactor_pos n),
    abs_of_pos (exp_pos _), abs_of_pos hsh, ← exp_natCast_mul,
    show (n : ℝ) * -η = -(n : ℝ) * η by ring]
  calc neumannFactor n * |cos ((n : ℝ) * ψ)| * exp (-(n : ℝ) * η) / sinh η
      ≤ (2 * 1 * exp (-(n : ℝ) * η)) / sinh η := by
        gcongr
        · exact neumannFactor_le_two n
        · exact abs_cos_le_one _
    _ = 2 / sinh η * exp (-(n : ℝ) * η) := by ring

end Real

/-! ### 3. Binomial Double-Series Core and Cohl–Dominici Expansions -/

section CohlDominiciHelpers

private lemma ascPochhammer_ofReal_eq (n : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma ascPochhammer_eval_eq_prod_aux {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval a = ∏ j ∈ range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_nonneg_aux (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (ascPochhammer ℝ n).eval r := by
  rw [ascPochhammer_eval_eq_prod_aux]; exact prod_nonneg fun j _ ↦ by positivity

private lemma ascPochhammer_eval_mono_aux (n : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (ascPochhammer ℝ n).eval r ≤ (ascPochhammer ℝ n).eval R := by
  rw [ascPochhammer_eval_eq_prod_aux, ascPochhammer_eval_eq_prod_aux]; gcongr with j _

private lemma norm_ascPochhammer_eval_le_aux (n : ℕ) (a : ℂ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval ‖a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hnorm : ‖a + (n : ℂ)‖ ≤ ‖a‖ + n := by
      simpa [Complex.norm_natCast] using norm_add_le a (n : ℂ)
    exact mul_le_mul ih hnorm (norm_nonneg _) (ascPochhammer_eval_nonneg_aux n (norm_nonneg a))

private lemma ascPochhammer_eval_add_nat_aux {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_neg_sub_nat (ν : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (-ν - n) = (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (ν + 1) := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer ℂ (-(ν + 1)) n
  rw [neg_neg, descPochhammer_eval_eq_ascPochhammer,
    show -(ν + 1) - (n : ℂ) + 1 = -ν - n by ring] at h1
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← pow_add, ← two_mul]; simp
  rw [h1, ← mul_assoc, hsq, one_mul]

private lemma ascPochhammer_natCast_succ_mul_factorial_real (p j : ℕ) :
    (ascPochhammer ℝ j).eval ((p : ℝ) + 1) * (p ! : ℝ) = ((p + j)! : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, mul_assoc, mul_comm ((p : ℝ) + 1 + j), ← mul_assoc, ih,
      show p + (j + 1) = (p + j) + 1 by ring, Nat.factorial_succ]
    push_cast; ring

private lemma ascPochhammer_neg_natCast_mul_add_real (p j : ℕ) (hjp : j ≤ p) :
    (ascPochhammer ℝ j).eval (-(p : ℝ)) * (((p - j)! : ℕ) : ℝ) = (-1 : ℝ) ^ j * (p ! : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjp' : j ≤ p := Nat.le_of_succ_le hjp
    have hfac : ((p - j)! : ℝ) = ((p - j : ℕ) : ℝ) * (((p - (j + 1))! : ℕ) : ℝ) := by
      have hsub : p - j = (p - (j + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    rw [ascPochhammer_succ_eval, mul_assoc,
      show (-(p : ℝ) + (j : ℝ)) * (((p - (j + 1))! : ℕ) : ℝ) = -(((p - j)! : ℕ) : ℝ) by
        rw [hfac, Nat.cast_sub hjp']; ring]
    calc (ascPochhammer ℝ j).eval (-(p : ℝ)) * -(((p - j)! : ℕ) : ℝ)
        = -((ascPochhammer ℝ j).eval (-(p : ℝ)) * (((p - j)! : ℕ) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (j + 1) * (p ! : ℝ) := by rw [ih hjp', pow_succ]; ring

private lemma binomial_one_sub_hasSum_cpow (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval (-s) / (k ! : ℂ) * w ^ k) ((1 - w) ^ s) := by
  have hbin := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := s)
  have hw_mem : (-w) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have hs := hbin.hasSum hw_mem
  rw [show (1 + (0 + -w) : ℂ) = 1 - w by ring] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [binomialSeries_apply]
  have hprod : (List.ofFn (fun _ : Fin k ↦ -w)).prod = (-w) ^ k := by simp
  have hdesc : (descPochhammer ℂ k).eval s = (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-s) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, ← mul_assoc, ← pow_add, ← two_mul]; simp
  rw [hprod, smul_eq_mul, Ring.choose_eq_smul,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    ← descPochhammer_eval_eq_ascPochhammer, hdesc]
  have hneg : (-w) ^ k = (-1 : ℂ) ^ k * w ^ k := by rw [← mul_pow]; ring
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul]; simp
  rw [hneg, smul_eq_mul]
  simp only [div_eq_mul_inv]
  linear_combination -(((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-s) * w ^ k)) * hsq

private lemma hasSum_real_binomial_neg (R : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval R / (k ! : ℝ) * r ^ k) ((1 - r) ^ (-R)) := by
  have hw : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg hr0] using hr1
  have hC := Complex.hasSum_re (binomial_one_sub_hasSum_cpow (-(R : ℂ)) hw)
  have hrhs : ((1 - (r : ℂ)) ^ (-(R : ℂ))).re = (1 - r) ^ (-R) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by linarith), Complex.ofReal_re]
  rw [hrhs] at hC
  refine hC.congr_fun fun k ↦ ?_
  rw [neg_neg, ← ascPochhammer_ofReal_eq k R, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma cpow_mul_cpow_conj_of_re_pos {z : ℂ} (hz : 0 < z.re) (ν : ℂ) :
    z ^ ν * (starRingEnd ℂ z) ^ ν = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ ν := by
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hconj_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz_ne
  have hnorm_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mpr hz_ne).ne')
  have harg_ne_pi : z.arg ≠ π := fun hpi ↦ by
    have hre := Complex.norm_mul_cos_arg z
    rw [hpi, Real.cos_pi, mul_neg_one] at hre
    linarith [Complex.norm_nonneg z]
  have hlog : Complex.log z + Complex.log (starRingEnd ℂ z) =
      Complex.log ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.log_conj z harg_ne_pi, Complex.add_conj,
      ← Complex.ofReal_log (sq_pos_of_pos (norm_pos_iff.mpr hz_ne)).le,
      Complex.log_re, Real.log_pow, Nat.cast_ofNat]
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.cpow_def_of_ne_zero hconj_ne,
    Complex.cpow_def_of_ne_zero hnorm_ne, ← Complex.exp_add, ← add_mul, hlog]

private lemma cpow_ofReal_mul_ofReal {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (ν : ℂ) :
    (a : ℂ) ^ ν * (b : ℂ) ^ ν = ((a * b : ℝ) : ℂ) ^ ν := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow ha.le]

private lemma cpow_two_mul_half_nat (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ((a ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2) = (a : ℂ) ^ n := by
  have h1 : (a ^ 2 : ℝ) ^ ((n : ℝ) / 2) = a ^ n := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le,
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = n by ring, Real.rpow_natCast]
  rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (sq_nonneg a), h1, Complex.ofReal_pow]

private def diagFiberEquiv : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ ≃ ℕ × ℕ where
  toFun
    | Sum.inl (n, m) => (m + n + 1, m)
    | Sum.inr (Sum.inl (n, m)) => (m, m + n + 1)
    | Sum.inr (Sum.inr m) => (m, m)
  invFun p :=
    if _ : p.2 < p.1 then Sum.inl (p.1 - p.2 - 1, p.2)
    else if _ : p.1 < p.2 then Sum.inr (Sum.inl (p.2 - p.1 - 1, p.1))
    else Sum.inr (Sum.inr p.1)
  left_inv x := by
    rcases x with ⟨n, m⟩ | (⟨n, m⟩ | m) <;> dsimp <;> split_ifs <;>
      first | exact congrArg Sum.inl (Prod.ext (by omega) rfl)
            | exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (by omega) rfl)
            | rfl
            | omega
  right_inv := fun ⟨j, k⟩ ↦ by
    dsimp; split_ifs <;> dsimp only <;> exact Prod.ext (by omega) (by omega)

private def binomTerm (ν : ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval (-ν) / (k ! : ℂ) * (r : ℂ) ^ k

private def doubleBinomTerm (ν : ℂ) (r : ℝ) (n m : ℕ) : ℂ :=
  (ascPochhammer ℂ (n + m)).eval (-ν) / ((n + m)! : ℂ) *
    ((ascPochhammer ℂ m).eval (-ν) / (m ! : ℂ)) * (r : ℂ) ^ (n + 2 * m)

private lemma binomTerm_mul (ν : ℂ) (r : ℝ) (n m : ℕ) :
    binomTerm ν r (n + m) * binomTerm ν r m = doubleBinomTerm ν r n m := by
  dsimp only [binomTerm, doubleBinomTerm]
  rw [show n + 2 * m = (n + m) + m by omega, pow_add]
  ring

private lemma summable_binomTerm_norm (ν : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖binomTerm ν r k‖) := by
  refine ((hasSum_real_binomial_neg ‖ν‖ hr0 hr1).summable).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  dsimp only [binomTerm]
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hr0]
  have hle : ‖(ascPochhammer ℂ k).eval (-ν)‖ ≤ (ascPochhammer ℝ k).eval ‖ν‖ := by
    simpa [norm_neg] using norm_ascPochhammer_eval_le_aux k (-ν)
  gcongr

private lemma tsum_doubleBinom_pair (ν : ℂ) (r ψ : ℝ) (n : ℕ) :
    (∑' m : ℕ, binomTerm ν r (m + n + 1) * Complex.exp ((m + n + 1 : ℕ) * (ψ : ℂ) * Complex.I) *
        (binomTerm ν r m * Complex.exp (-((m : ℂ) * (ψ : ℂ) * Complex.I)))) +
      (∑' m : ℕ, binomTerm ν r m * Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I) *
        (binomTerm ν r (m + n + 1) *
          Complex.exp (-((m + n + 1 : ℕ) * (ψ : ℂ) * Complex.I)))) =
      (Real.neumannFactor (n + 1) : ℂ) * (Real.cos (((n + 1 : ℕ) : ℝ) * ψ) : ℂ) *
        ∑' m : ℕ, doubleBinomTerm ν r (n + 1) m := by
  let ePos : ℂ := Complex.exp ((((n + 1 : ℕ) : ℝ) * ψ : ℝ) * Complex.I)
  let eNeg : ℂ := Complex.exp (-(((((n + 1 : ℕ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I))
  have h1 : ∀ m : ℕ,
      binomTerm ν r (m + n + 1) * Complex.exp ((m + n + 1 : ℕ) * (ψ : ℂ) * Complex.I) *
        (binomTerm ν r m * Complex.exp (-((m : ℂ) * (ψ : ℂ) * Complex.I))) =
      ePos * doubleBinomTerm ν r (n + 1) m := fun m ↦ by
    dsimp only [ePos]
    rw [← binomTerm_mul, show m + n + 1 = n + 1 + m by omega]
    have hexp : Complex.exp ((n + 1 + m : ℕ) * (ψ : ℂ) * Complex.I) *
        Complex.exp (-((m : ℂ) * (ψ : ℂ) * Complex.I)) =
        Complex.exp ((((n + 1 : ℕ) : ℝ) * ψ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc binomTerm ν r (n + 1 + m) * Complex.exp ((n + 1 + m : ℕ) * (ψ : ℂ) * Complex.I) *
          (binomTerm ν r m * Complex.exp (-((m : ℂ) * (ψ : ℂ) * Complex.I)))
        = (Complex.exp ((n + 1 + m : ℕ) * (ψ : ℂ) * Complex.I) *
            Complex.exp (-((m : ℂ) * (ψ : ℂ) * Complex.I))) *
            (binomTerm ν r (n + 1 + m) * binomTerm ν r m) := by ring
      _ = _ := by rw [hexp]
  have h2 : ∀ m : ℕ,
      binomTerm ν r m * Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I) *
        (binomTerm ν r (m + n + 1) *
          Complex.exp (-((m + n + 1 : ℕ) * (ψ : ℂ) * Complex.I))) =
      eNeg * doubleBinomTerm ν r (n + 1) m := fun m ↦ by
    dsimp only [eNeg]
    rw [← binomTerm_mul, show m + n + 1 = n + 1 + m by omega]
    have hexp : Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I) *
        Complex.exp (-((n + 1 + m : ℕ) * (ψ : ℂ) * Complex.I)) =
        Complex.exp (-(((((n + 1 : ℕ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc binomTerm ν r m * Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I) *
          (binomTerm ν r (n + 1 + m) *
            Complex.exp (-((n + 1 + m : ℕ) * (ψ : ℂ) * Complex.I)))
        = (Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I) *
            Complex.exp (-((n + 1 + m : ℕ) * (ψ : ℂ) * Complex.I))) *
            (binomTerm ν r (n + 1 + m) * binomTerm ν r m) := by ring
      _ = _ := by rw [hexp]
  simp_rw [h1, h2, tsum_mul_left]
  rw [← add_mul, Real.neumannFactor_succ]
  have hcos : ePos + eNeg = (2 : ℂ) * (Real.cos (((n + 1 : ℕ) : ℝ) * ψ) : ℂ) := by
    dsimp only [ePos, eNeg]
    rw [show -(((((n + 1 : ℕ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I) =
        ((-(((n + 1 : ℕ) : ℝ) * ψ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hcos]; norm_num

private lemma summable_diagFiber_add (F : ℕ × ℕ → ℂ) (hF : Summable F) :
    Summable (fun n : ℕ ↦ (∑' m : ℕ, F (m + n + 1, m)) + ∑' m : ℕ, F (m, m + n + 1)) := by
  have hcomp : Summable (fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ ↦ F (diagFiberEquiv x)) :=
    diagFiberEquiv.summable_iff.mpr hF
  have h1 : Summable (fun p : ℕ × ℕ ↦ F (p.2 + p.1 + 1, p.2)) :=
    hcomp.comp_injective Sum.inl_injective
  have h2 : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.2 + p.1 + 1)) :=
    hcomp.comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  exact h1.prod.add h2.prod

private lemma tsum_prod_diagFiber (F : ℕ × ℕ → ℂ) (hF : Summable F) :
    ∑' p : ℕ × ℕ, F p =
      (∑' m : ℕ, F (m, m)) +
        ∑' n : ℕ, ((∑' m : ℕ, F (m + n + 1, m)) + ∑' m : ℕ, F (m, m + n + 1)) := by
  have hcomp : Summable (fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ ↦ F (diagFiberEquiv x)) :=
    diagFiberEquiv.summable_iff.mpr hF
  have h1 : Summable (fun p : ℕ × ℕ ↦ F (p.2 + p.1 + 1, p.2)) :=
    hcomp.comp_injective Sum.inl_injective
  have h2 : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.2 + p.1 + 1)) :=
    hcomp.comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  have h3 : Summable (fun m : ℕ ↦ F (m, m)) :=
    hcomp.comp_injective (Sum.inr_injective.comp Sum.inr_injective)
  have hsum23 : HasSum (fun x : (ℕ × ℕ) ⊕ ℕ ↦ F (diagFiberEquiv (Sum.inr x)))
      ((∑' p : ℕ × ℕ, F (p.2, p.2 + p.1 + 1)) + ∑' m : ℕ, F (m, m)) :=
    HasSum.sum (f := fun x : (ℕ × ℕ) ⊕ ℕ ↦ F (diagFiberEquiv (Sum.inr x)))
      h2.hasSum h3.hasSum
  have hsum123 : HasSum (fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ ↦ F (diagFiberEquiv x))
      ((∑' p : ℕ × ℕ, F (p.2 + p.1 + 1, p.2)) +
        ((∑' p : ℕ × ℕ, F (p.2, p.2 + p.1 + 1)) + ∑' m : ℕ, F (m, m))) :=
    HasSum.sum (f := fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ ↦ F (diagFiberEquiv x))
      h1.hasSum hsum23
  rw [← diagFiberEquiv.tsum_eq F, hsum123.tsum_eq, h1.tsum_prod, h2.tsum_prod]
  dsimp only
  rw [← add_assoc, add_comm _ (∑' m : ℕ, F (m, m)), ← h1.prod.tsum_add h2.prod]

private lemma hasSum_cosh_sub_cos_cpow_binomial (ν : ℂ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦
        ((Real.exp η / 2 : ℝ) : ℂ) ^ ν * (Real.neumannFactor n : ℂ) *
          (Real.cos ((n : ℝ) * ψ) : ℂ) * ∑' m : ℕ, doubleBinomTerm ν (Real.exp (-η)) n m)
      (((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ ν) := by
  let r : ℝ := Real.exp (-η)
  have hr_pos : 0 < r := Real.exp_pos (-η)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  let w : ℂ := Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ < 1 := by rw [Real.norm_exp_neg_add_I_mul]; exact hr_lt
  have h1mw_re : 0 < (1 - w).re := by
    rw [show w = ((r * Real.cos ψ : ℝ) : ℂ) + ((r * Real.sin ψ : ℝ) : ℂ) * Complex.I from
      Real.exp_neg_add_I_mul_eq η ψ]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im]
    have hrc : r * Real.cos ψ ≤ r := mul_le_of_le_one_right hr_pos.le (Real.cos_le_one ψ)
    linarith
  have hconj_w : starRingEnd ℂ w = Complex.exp (-(η : ℂ) - (ψ : ℂ) * Complex.I) := by
    dsimp [w]; rw [← Complex.exp_conj]; congr 1
    simp [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  have hprod_cpow :
      ((Real.exp η / 2 : ℝ) : ℂ) ^ ν * ((1 - w) ^ ν * (1 - starRingEnd ℂ w) ^ ν) =
        (((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ ν) := by
    have hconj1 : 1 - starRingEnd ℂ w = starRingEnd ℂ (1 - w) := by simp
    rw [hconj1, cpow_mul_cpow_conj_of_re_pos h1mw_re ν,
      cpow_ofReal_mul_ofReal (div_pos (Real.exp_pos η) two_pos)
        (sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
          rw [h, Complex.zero_re] at h1mw_re; exact lt_irrefl 0 h1mw_re)) ν,
      ← Real.cosh_sub_cos_eq_exp_mul_norm_sq η ψ]
  have hc_norm := summable_binomTerm_norm ν hr_pos.le hr_lt
  let f : ℕ → ℂ := fun j ↦ binomTerm ν r j * Complex.exp ((j : ℂ) * (ψ : ℂ) * Complex.I)
  let g : ℕ → ℂ := fun k ↦ binomTerm ν r k * Complex.exp (-((k : ℂ) * (ψ : ℂ) * Complex.I))
  have hf_sum : HasSum f ((1 - w) ^ ν) := by
    refine (binomial_one_sub_hasSum_cpow ν hw_norm).congr_fun fun j ↦ ?_
    dsimp only [f, binomTerm, w]
    have hwj : Complex.exp (-(η : ℂ) + (ψ : ℂ) * Complex.I) ^ j =
        (r : ℂ) ^ j * Complex.exp ((j : ℂ) * (ψ : ℂ) * Complex.I) := by
      rw [← Complex.exp_natCast_mul, mul_add, Complex.exp_add, Complex.exp_natCast_mul,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      congr 2; ring
    rw [hwj]; ring
  have hg_sum : HasSum g ((1 - starRingEnd ℂ w) ^ ν) := by
    refine (binomial_one_sub_hasSum_cpow ν
        (by simpa only [Complex.norm_conj] using hw_norm)).congr_fun fun k ↦ ?_
    dsimp only [g, binomTerm]
    have hwj : (starRingEnd ℂ w) ^ k =
        (r : ℂ) ^ k * Complex.exp (-((k : ℂ) * (ψ : ℂ) * Complex.I)) := by
      rw [hconj_w, ← Complex.exp_natCast_mul, sub_eq_add_neg, mul_add, Complex.exp_add,
        Complex.exp_natCast_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      congr 2; ring
    rw [hwj]; ring
  have hnorm_f : Summable (fun j ↦ ‖f j‖) := hc_norm.congr fun j ↦ by
    dsimp only [f]
    rw [← mul_one ‖binomTerm ν r j‖, norm_mul (binomTerm ν r j),
      show (j : ℂ) * (ψ : ℂ) * Complex.I = (((j : ℝ) * ψ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnorm_g : Summable (fun k ↦ ‖g k‖) := hc_norm.congr fun k ↦ by
    dsimp only [g]
    rw [← mul_one ‖binomTerm ν r k‖, norm_mul (binomTerm ν r k),
      show -((k : ℂ) * (ψ : ℂ) * Complex.I) = (((-(k : ℝ) * ψ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hfg_summ : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) :=
    (hnorm_f.mul_of_nonneg hnorm_g (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).of_norm_bounded (fun p ↦ by rw [norm_mul])
  have hfg_sum : HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2)
      ((1 - w) ^ ν * (1 - starRingEnd ℂ w) ^ ν) := hf_sum.mul hg_sum hfg_summ
  have hdiag : ∑' m : ℕ, f m * g m = (Real.neumannFactor 0 : ℂ) *
      (Real.cos (((0 : ℕ) : ℝ) * ψ) : ℂ) * ∑' m : ℕ, doubleBinomTerm ν r 0 m := by
    rw [Real.neumannFactor_zero, Nat.cast_zero, zero_mul, Real.cos_zero]
    simp only [Complex.ofReal_one, one_mul]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f, g]
    rw [← binomTerm_mul ν r 0 m, zero_add]
    rw [mul_assoc (binomTerm ν r m), mul_left_comm (Complex.exp _), ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, mul_one]
  have hpair : ∀ n : ℕ,
      (∑' m : ℕ, f (m + n + 1) * g m) + (∑' m : ℕ, f m * g (m + n + 1)) =
        (Real.neumannFactor (n + 1) : ℂ) * (Real.cos (((n + 1 : ℕ) : ℝ) * ψ) : ℂ) *
          ∑' m : ℕ, doubleBinomTerm ν r (n + 1) m := tsum_doubleBinom_pair ν r ψ
  have hcomb_summ : Summable (fun n : ℕ ↦
      (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) *
        ∑' m : ℕ, doubleBinomTerm ν r n m) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_diagFiber_add (fun p ↦ f p.1 * g p.2) hfg_summ).congr fun n ↦ hpair n
  have htsum_eq : ∑' n : ℕ, (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) *
      ∑' m : ℕ, doubleBinomTerm ν r n m = (1 - w) ^ ν * (1 - starRingEnd ℂ w) ^ ν := by
    rw [hcomb_summ.tsum_eq_zero_add, ← hdiag, ← hfg_sum.tsum_eq,
      tsum_prod_diagFiber (fun p ↦ f p.1 * g p.2) hfg_summ]
    congr 1
    exact tsum_congr fun n ↦ (hpair n).symm
  have hfin := hcomb_summ.hasSum.mul_left (((Real.exp η / 2 : ℝ) : ℂ) ^ ν)
  rw [htsum_eq, hprod_cpow] at hfin
  refine hfin.congr_fun fun n ↦ by ring

private lemma coth_add_one_div_sub_one (η : ℝ) (hη : 0 < η) :
    (Real.coth η + 1) / (Real.coth η - 1) = Real.exp η ^ 2 := by
  have hsh : Real.sinh η ≠ 0 := (Real.sinh_pos_iff.mpr hη).ne'
  have hsub : Real.cosh η - Real.sinh η ≠ 0 := by
    rw [Real.cosh_sub_sinh]; exact (Real.exp_pos (-η)).ne'
  rw [Real.coth_eq_cosh_div_sinh]
  field_simp [hsh, hsub]
  rw [Real.cosh_add_sinh, Real.cosh_sub_sinh, sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

private lemma coth_sub_one_div_add_one (η : ℝ) (hη : 0 < η) :
    (Real.coth η - 1) / (Real.coth η + 1) = Real.exp (-η) ^ 2 := by
  rw [Real.exp_neg, inv_pow, ← coth_add_one_div_sub_one η hη, inv_div]

private lemma coth_add_one_div_two (η : ℝ) (hη : 0 < η) :
    (Real.coth η + 1) / 2 = (Real.exp η / 2) / Real.sinh η := by
  have hsh : Real.sinh η ≠ 0 := (Real.sinh_pos_iff.mpr hη).ne'
  rw [Real.coth_eq_cosh_div_sinh]; field_simp [hsh]; rw [Real.cosh_add_sinh]

private lemma assocLegendreFirst_coth_eq_binomial_sum {ν : ℂ}
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℂ)) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (Real.sinh η : ℂ) ^ ν * ((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1) *
        Complex.assocLegendreFirst ν (n : ℂ) (Real.coth η : ℂ)) =
      ((Real.exp η / 2 : ℝ) : ℂ) ^ ν * ∑' m : ℕ, doubleBinomTerm ν (Real.exp (-η)) n m := by
  have hcoth_pos : 0 < (Real.coth η : ℂ).re := by
    simpa only [Complex.ofReal_re] using Real.coth_pos_of_pos hη
  have hseries := Complex.hasSum_assocLegendreFirst ν (n : ℂ) hcoth_pos
  have hzero_head : ∀ k ∈ range n,
      (((Real.coth η : ℂ) + 1) / ((Real.coth η : ℂ) - 1)) ^ ((n : ℂ) / 2) *
        (((Real.coth η : ℂ) + 1) / 2) ^ ν *
        (((ascPochhammer ℂ k).eval (-ν) * (ascPochhammer ℂ k).eval (-ν - n)) /
          (k ! * Complex.Gamma (1 - (n : ℂ) + k)) *
          (((Real.coth η : ℂ) - 1) / ((Real.coth η : ℂ) + 1)) ^ k) = 0 := by
    intro k hk
    rw [mem_range] at hk
    have hG : Complex.Gamma (1 - (n : ℂ) + k) = 0 := by
      have hk' : 1 - (n : ℂ) + k = -((n - k - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hk', Complex.Gamma_neg_nat_eq_zero]
    simp [hG]
  have hshift := (hasSum_nat_add_iff' n).mpr hseries
  rw [sum_eq_zero hzero_head, sub_zero] at hshift
  have hpoch_ne : (ascPochhammer ℂ n).eval (ν + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hkc⟩
    exact hν k (by push_cast; linear_combination hkc)
  have hterm_scale :=
    hshift.mul_left ((Real.sinh η : ℂ) ^ ν * ((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1)))
  have hcoth1 : (((Real.coth η : ℂ) + 1) / ((Real.coth η : ℂ) - 1)) ^ ((n : ℂ) / 2) =
      (Real.exp η : ℂ) ^ n := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      coth_add_one_div_sub_one η hη, cpow_two_mul_half_nat (Real.exp η) (Real.exp_pos η) n]
  have hcoth2 : (Real.sinh η : ℂ) ^ ν * (((Real.coth η : ℂ) + 1) / 2) ^ ν =
      ((Real.exp η / 2 : ℝ) : ℂ) ^ ν := by
    have h1 : (((Real.coth η : ℂ) + 1) / 2) = (((Real.exp η / 2) / Real.sinh η : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_div, coth_add_one_div_two η hη]
    rw [h1, cpow_ofReal_mul_ofReal (Real.sinh_pos_iff.mpr hη)
        (div_pos (div_pos (Real.exp_pos η) two_pos) (Real.sinh_pos_iff.mpr hη)) ν,
      mul_div_cancel₀ _ (Real.sinh_pos_iff.mpr hη).ne']
  have hcoth3 : (((Real.coth η : ℂ) - 1) / ((Real.coth η : ℂ) + 1)) =
      ((Real.exp (-η) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
      coth_sub_one_div_add_one η hη]
  have hcongr : HasSum (fun m : ℕ ↦
      ((Real.exp η / 2 : ℝ) : ℂ) ^ ν * doubleBinomTerm ν (Real.exp (-η)) n m)
      ((Real.sinh η : ℂ) ^ ν * ((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1) *
        Complex.assocLegendreFirst ν (n : ℂ) (Real.coth η : ℂ))) := by
    rw [← mul_assoc]
    refine hterm_scale.congr_fun fun m ↦ ?_
    dsimp only [doubleBinomTerm]
    have hG : Complex.Gamma (1 - (n : ℂ) + ((n + m : ℕ) : ℂ)) = (m ! : ℂ) := by
      rw [show (1 - (n : ℂ) + ((n + m : ℕ) : ℂ)) = (m : ℂ) + 1 by push_cast; ring,
        Complex.Gamma_nat_eq_factorial]
    have hP : (ascPochhammer ℂ (n + m)).eval (-ν - n) =
        (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ m).eval (-ν) := by
      rw [ascPochhammer_eval_add_nat_aux n m (-ν - n), ascPochhammer_eval_neg_sub_nat ν n,
        show -ν - (n : ℂ) + (n : ℂ) = -ν by ring]
    have hexp_mul : (Real.exp η : ℂ) * (Real.exp (-η) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have hpow_exp : (Real.exp η : ℂ) ^ n * ((Real.exp (-η) ^ 2 : ℝ) : ℂ) ^ (n + m) =
        (Real.exp (-η) : ℂ) ^ (n + 2 * m) := by
      rw [Complex.ofReal_pow, ← pow_mul, show 2 * (n + m) = n + (n + 2 * m) by ring, pow_add,
        ← mul_assoc, ← mul_pow, hexp_mul, one_pow, one_mul]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← pow_add, ← two_mul]; simp
    have hmul : ((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1)) *
        ((-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ m).eval (-ν)) =
        (ascPochhammer ℂ m).eval (-ν) := by
      calc ((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1)) *
            ((-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ m).eval (-ν))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
              ((ascPochhammer ℂ n).eval (ν + 1) / (ascPochhammer ℂ n).eval (ν + 1)) *
              (ascPochhammer ℂ m).eval (-ν) := by ring
        _ = (ascPochhammer ℂ m).eval (-ν) := by rw [hsq, div_self hpoch_ne, one_mul, one_mul]
    calc ((Real.exp η / 2 : ℝ) : ℂ) ^ ν *
          ((ascPochhammer ℂ (n + m)).eval (-ν) / ((n + m)! : ℂ) *
            ((ascPochhammer ℂ m).eval (-ν) / (m ! : ℂ)) * (Real.exp (-η) : ℂ) ^ (n + 2 * m))
        = ((Real.sinh η : ℂ) ^ ν * (((Real.coth η : ℂ) + 1) / 2) ^ ν) *
            ((((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1)) *
              (((-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ m).eval (-ν)) *
                (ascPochhammer ℂ (n + m)).eval (-ν)) /
              (((n + m)! : ℂ) * (m ! : ℂ))) *
              ((Real.exp η : ℂ) ^ n * ((Real.exp (-η) ^ 2 : ℝ) : ℂ) ^ (n + m))) := by
          rw [hcoth2, hpow_exp]
          have hmul' : ((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1)) *
              ((-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ m).eval (-ν) *
                (ascPochhammer ℂ (n + m)).eval (-ν)) =
              (ascPochhammer ℂ m).eval (-ν) * (ascPochhammer ℂ (n + m)).eval (-ν) := by
            rw [← mul_assoc, hmul]
          rw [hmul']; ring
      _ = _ := by rw [← hcoth1, ← hcoth3, ← hP, ← hG]; push_cast; ring_nf
  rw [← hcongr.tsum_eq, tsum_mul_left]

end CohlDominiciHelpers

namespace Complex

/-- **Cohl–Dominici azimuthal Fourier expansion** for complex power kernels
$(\cosh\eta - \cos\psi)^\nu$: for every $\nu \in \mathbb{C} \setminus \{-1, -2, \dots\}$,
$\eta > 0$, and $\psi \in \mathbb{R}$,
$$\sum_{n=0}^{\infty} (\sinh\eta)^\nu \frac{(-1)^n \varepsilon_n \cos(n\psi)}{(\nu + 1)_n}
  P_\nu^n(\coth\eta) = (\cosh\eta - \cos\psi)^\nu.$$ -/
theorem hasSum_cosh_sub_cos_cpow {ν : ℂ} (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℂ))
    {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ (Real.sinh η : ℂ) ^ ν *
        ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
          (ascPochhammer ℂ n).eval (ν + 1) *
          assocLegendreFirst ν (n : ℂ) (Real.coth η : ℂ)))
      (((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ ν) := by
  refine (hasSum_cosh_sub_cos_cpow_binomial ν hη ψ).congr_fun fun n ↦ Eq.symm ?_
  have h := assocLegendreFirst_coth_eq_binomial_sum hν hη n
  calc ((Real.exp η / 2 : ℝ) : ℂ) ^ ν * (Real.neumannFactor n : ℂ) *
        (Real.cos ((n : ℝ) * ψ) : ℂ) * ∑' m : ℕ, doubleBinomTerm ν (Real.exp (-η)) n m
      = (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) *
          (((Real.exp η / 2 : ℝ) : ℂ) ^ ν * ∑' m : ℕ, doubleBinomTerm ν (Real.exp (-η)) n m) := by
        ring
    _ = (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) *
          ((Real.sinh η : ℂ) ^ ν * ((-1 : ℂ) ^ n / (ascPochhammer ℂ n).eval (ν + 1) *
            assocLegendreFirst ν (n : ℂ) (Real.coth η : ℂ))) := by rw [← h]
    _ = _ := by ring

/-- Locally uniform geometric majorant bound for the terms of
`Complex.hasSum_cosh_sub_cos_cpow`: for all `‖ν‖ ≤ R` avoiding `{-1, -2, ...}`, `0 < η`, and
`ψ : ℝ`, the `n`-th series term is dominated independently of `ν` and `ψ` by a constant multiple
of `(Real.exp (-η / 2)) ^ n`. -/
theorem norm_cosh_sub_cos_cpow_term_le {R : ℝ} {ν : ℂ} (hν_norm : ‖ν‖ ≤ R)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℂ)) {η : ℝ} (hη : 0 < η) (ψ : ℝ) (n : ℕ) :
    ‖(Real.sinh η : ℂ) ^ ν * ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) *
        (Real.cos ((n : ℝ) * ψ) : ℂ) / (ascPochhammer ℂ n).eval (ν + 1) *
        assocLegendreFirst ν (n : ℂ) (Real.coth η : ℂ))‖ ≤
      2 * max ((Real.exp η / 2) ^ R) ((Real.exp η / 2) ^ (-R)) *
        (1 - Real.exp (-η / 2)) ^ (-R) * (1 - Real.exp (-η)) ^ (-R) *
        (Real.exp (-η / 2)) ^ n := by
  have hR : 0 ≤ R := (norm_nonneg ν).trans hν_norm
  have hrew : (Real.sinh η : ℂ) ^ ν * ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) *
        (Real.cos ((n : ℝ) * ψ) : ℂ) / (ascPochhammer ℂ n).eval (ν + 1) *
        assocLegendreFirst ν (n : ℂ) (Real.coth η : ℂ)) =
      (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) *
        (((Real.exp η / 2 : ℝ) : ℂ) ^ ν * ∑' m : ℕ, doubleBinomTerm ν (Real.exp (-η)) n m) := by
    rw [← assocLegendreFirst_coth_eq_binomial_sum hν hη n]; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.neumannFactor_pos n)]
  have ha_pos : 0 < Real.exp η / 2 := div_pos (Real.exp_pos η) two_pos
  have hnorm_pref : ‖((Real.exp η / 2 : ℝ) : ℂ) ^ ν‖ ≤
      max ((Real.exp η / 2) ^ R) ((Real.exp η / 2) ^ (-R)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha_pos ν]
    have hre_bd : |ν.re| ≤ R := (Complex.abs_re_le_norm ν).trans hν_norm
    rcases le_or_gt 1 (Real.exp η / 2) with ha1 | ha1
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le ha1 (abs_le.mp hre_bd).2)
    · exact le_max_of_le_right
        (Real.rpow_le_rpow_of_exponent_ge ha_pos ha1.le (abs_le.mp hre_bd).1)
  let s : ℝ := Real.exp (-η / 2)
  let r : ℝ := Real.exp (-η)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_lt : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hs_sq : s ^ 2 = r := by dsimp [s, r]; rw [← Real.exp_natCast_mul]; congr 1; ring
  have hbin_s := hasSum_real_binomial_neg R hs_pos.le hs_lt
  have hbin_r := hasSum_real_binomial_neg R hr_pos.le hr_lt
  have hterm_s : ∀ j : ℕ, (ascPochhammer ℝ j).eval R / (j ! : ℝ) * s ^ j ≤ (1 - s) ^ (-R) :=
    fun j ↦ hbin_s.summable.le_tsum j (fun k _ ↦ by
      have hk := ascPochhammer_eval_nonneg_aux k hR; positivity) |>.trans_eq hbin_s.tsum_eq
  let u : ℕ → ℝ := fun m ↦
    (1 - s) ^ (-R) * s ^ n * ((ascPochhammer ℝ m).eval R / (m ! : ℝ) * r ^ m)
  have hu_summ : Summable u := (hbin_r.summable).mul_left ((1 - s) ^ (-R) * s ^ n)
  have hle_g : ∀ m : ℕ, ‖doubleBinomTerm ν r n m‖ ≤ u m := fun m ↦ by
    dsimp only [doubleBinomTerm, u]
    have hP1 : ‖(ascPochhammer ℂ (n + m)).eval (-ν)‖ ≤ (ascPochhammer ℝ (n + m)).eval R := by
      refine (norm_ascPochhammer_eval_le_aux (n + m) (-ν)).trans ?_
      rw [norm_neg]; exact ascPochhammer_eval_mono_aux (n + m) (norm_nonneg ν) hν_norm
    have hP2 : ‖(ascPochhammer ℂ m).eval (-ν)‖ ≤ (ascPochhammer ℝ m).eval R := by
      refine (norm_ascPochhammer_eval_le_aux m (-ν)).trans ?_
      rw [norm_neg]; exact ascPochhammer_eval_mono_aux m (norm_nonneg ν) hν_norm
    have hr_pow : r ^ (n + 2 * m) = s ^ (n + m) * s ^ n * s ^ (3 * m) := by
      rw [← hs_sq, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have hs3 : s ^ (3 * m) ≤ r ^ m := by
      rw [← hs_sq, ← pow_mul, pow_mul s 3 m, pow_mul s 2 m]
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_pow_of_le_one hs_pos.le hs_lt.le (by norm_num : 2 ≤ 3)) m
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hr_le : r ^ (n + 2 * m) ≤ s ^ (n + m) * s ^ n * r ^ m := by
      rw [hr_pow]; gcongr
    have hR1 : 0 ≤ (ascPochhammer ℝ (n + m)).eval R := ascPochhammer_eval_nonneg_aux (n + m) hR
    have hR2 : 0 ≤ (ascPochhammer ℝ m).eval R := ascPochhammer_eval_nonneg_aux m hR
    calc ‖(ascPochhammer ℂ (n + m)).eval (-ν)‖ / ((n + m)! : ℝ) *
          (‖(ascPochhammer ℂ m).eval (-ν)‖ / (m ! : ℝ)) * r ^ (n + 2 * m)
        ≤ (ascPochhammer ℝ (n + m)).eval R / ((n + m)! : ℝ) *
            ((ascPochhammer ℝ m).eval R / (m ! : ℝ)) * (s ^ (n + m) * s ^ n * r ^ m) := by
          gcongr
      _ = ((ascPochhammer ℝ (n + m)).eval R / ((n + m)! : ℝ) * s ^ (n + m)) * s ^ n *
            ((ascPochhammer ℝ m).eval R / (m ! : ℝ) * r ^ m) := by ring
      _ ≤ (1 - s) ^ (-R) * s ^ n * ((ascPochhammer ℝ m).eval R / (m ! : ℝ) * r ^ m) := by
          have hm1 : 0 ≤ (ascPochhammer ℝ m).eval R / (m ! : ℝ) * r ^ m := by
            have := ascPochhammer_eval_nonneg_aux m hR; positivity
          gcongr; exact hterm_s (n + m)
  have htsum_norm : ‖∑' m : ℕ, doubleBinomTerm ν r n m‖ ≤
      (1 - s) ^ (-R) * s ^ n * (1 - r) ^ (-R) := by
    have hg_norm : Summable (fun m ↦ ‖doubleBinomTerm ν r n m‖) :=
      hu_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_g
    calc ‖∑' m : ℕ, doubleBinomTerm ν r n m‖
        ≤ ∑' m : ℕ, ‖doubleBinomTerm ν r n m‖ := norm_tsum_le_tsum_norm hg_norm
      _ ≤ ∑' m : ℕ, u m := hg_norm.tsum_le_tsum hle_g hu_summ
      _ = (1 - s) ^ (-R) * s ^ n * (1 - r) ^ (-R) := by
          dsimp only [u]; rw [tsum_mul_left, hbin_r.tsum_eq]
  have hmax_nn : 0 ≤ max ((Real.exp η / 2) ^ R) ((Real.exp η / 2) ^ (-R)) :=
    le_max_of_le_left (Real.rpow_nonneg ha_pos.le _)
  have hs_nn : 0 ≤ (1 - s) ^ (-R) * (1 - r) ^ (-R) * s ^ n := by
    have h1 : 0 ≤ 1 - s := by linarith
    have h2 : 0 ≤ 1 - r := by linarith
    positivity
  calc Real.neumannFactor n * |Real.cos ((n : ℝ) * ψ)| *
        (‖((Real.exp η / 2 : ℝ) : ℂ) ^ ν‖ * ‖∑' m : ℕ, doubleBinomTerm ν r n m‖)
      ≤ (2 * 1) * (max ((Real.exp η / 2) ^ R) ((Real.exp η / 2) ^ (-R)) *
          ((1 - s) ^ (-R) * s ^ n * (1 - r) ^ (-R))) := by
        gcongr
        · exact Real.neumannFactor_le_two n
        · exact Real.abs_cos_le_one _
    _ = 2 * max ((Real.exp η / 2) ^ R) ((Real.exp η / 2) ^ (-R)) *
          (1 - Real.exp (-η / 2)) ^ (-R) * (1 - Real.exp (-η)) ^ (-R) *
          (Real.exp (-η / 2)) ^ n := by dsimp [s, r]; ring

/-- Summability of the geometric majorant in `Complex.norm_cosh_sub_cos_cpow_term_le`. -/
theorem summable_cosh_sub_cos_cpow_majorant (R : ℝ) {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ ↦
      2 * max ((Real.exp η / 2) ^ R) ((Real.exp η / 2) ^ (-R)) *
        (1 - Real.exp (-η / 2)) ^ (-R) * (1 - Real.exp (-η)) ^ (-R) *
        (Real.exp (-η / 2)) ^ n) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _

/-- Absolute summability of the Cohl–Dominici azimuthal Fourier series. -/
theorem summable_cosh_sub_cos_cpow_norm {ν : ℂ} (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℂ))
    {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    Summable (fun n : ℕ ↦ ‖(Real.sinh η : ℂ) ^ ν *
      ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
        (ascPochhammer ℂ n).eval (ν + 1) *
        assocLegendreFirst ν (n : ℂ) (Real.coth η : ℂ))‖) :=
  (summable_cosh_sub_cos_cpow_majorant ‖ν‖ hη).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_cosh_sub_cos_cpow_term_le le_rfl hν hη ψ)

/-- Termwise differentiation of the Cohl–Dominici azimuthal Fourier series with respect to the
complex degree `ν` away from the negative integer poles `{-1, -2, ...}`:
$$\sum_{n=0}^{\infty} \frac{\partial}{\partial \nu}\!\left[
    (\sinh\eta)^\nu \frac{(-1)^n \varepsilon_n \cos(n\psi)}{(\nu + 1)_n}
    P_\nu^n(\coth\eta)\right]
  = (\cosh\eta - \cos\psi)^\nu \log(\cosh\eta - \cos\psi).$$ -/
theorem hasSum_deriv_cosh_sub_cos_cpow_degree {ν : ℂ} (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℂ))
    {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ deriv (fun t : ℂ ↦ (Real.sinh η : ℂ) ^ t *
          ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
            (ascPochhammer ℂ n).eval (t + 1) *
            assocLegendreFirst t (n : ℂ) (Real.coth η : ℂ))) ν)
      (((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ ν *
        (Real.log (Real.cosh η - Real.cos ψ) : ℂ)) := by
  let S : Set ℂ := {t : ℂ | ∀ k : ℕ, t ≠ -((k + 1 : ℕ) : ℂ)}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t ht
    let N : ℕ := Nat.ceil ‖t‖ + 1
    let d : Finset ℝ := (range N).image (fun k : ℕ ↦ ‖t - (-((k + 1 : ℕ) : ℂ))‖)
    have hd_pos : ∀ r ∈ d, 0 < r := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (ht k))
    let δ : ℝ := (insert (1 : ℝ) d).min' (Finset.insert_nonempty 1 d)
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem (insert (1 : ℝ) d) (Finset.insert_nonempty 1 d)
      rcases Finset.mem_insert.mp hmem with h1 | hmem'
      · linarith
      · exact hd_pos _ hmem'
    refine ⟨δ, hδ_pos, fun w hw k hwk ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    by_cases hkN : k < N
    · have hmem : ‖t - (-((k + 1 : ℕ) : ℂ))‖ ∈ d :=
        Finset.mem_image.mpr ⟨k, mem_range.mpr hkN, rfl⟩
      have hmin : δ ≤ ‖t - (-((k + 1 : ℕ) : ℂ))‖ :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem hmem)
      rw [← hwk, norm_sub_rev] at hmin; linarith
    · have hk_ge : (N : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hkN
      have hceil : ‖t‖ ≤ Nat.ceil ‖t‖ := Nat.le_ceil ‖t‖
      have hδ_le_one : δ ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self 1 d)
      have hw_norm : ‖w - t‖ < 1 := hw.trans_le hδ_le_one
      have htri : ‖w‖ ≤ ‖t‖ + ‖w - t‖ := by
        simpa [add_sub_cancel] using norm_add_le t (w - t)
      have hlt : ‖w‖ < ((k + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) = (Nat.ceil ‖t‖ : ℝ) + 1 := by push_cast [N]; rfl
        push_cast; linarith
      have hwk_norm : ‖w‖ = ((k + 1 : ℕ) : ℝ) := by rw [hwk, norm_neg, Complex.norm_natCast]
      linarith
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hS_open ν hν
  let U : Set ℂ := Metric.ball ν (min ε 1)
  have hνU : ν ∈ U := Metric.mem_ball_self (lt_min hε_pos one_pos)
  have hU_S : ∀ t ∈ U, ∀ k : ℕ, t ≠ -((k + 1 : ℕ) : ℂ) :=
    fun t ht ↦ hε_sub (Metric.ball_subset_ball (min_le_left ε 1) ht)
  let R : ℝ := ‖ν‖ + 1
  have hU_norm : ∀ t ∈ U, ‖t‖ ≤ R := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at ht
    simpa [add_sub_cancel] using (norm_add_le ν (t - ν)).trans
      (by linarith [ht.trans_le (min_le_right ε 1)])
  let F : ℕ → ℂ → ℂ := fun n t ↦ (Real.sinh η : ℂ) ^ t *
    ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
      (ascPochhammer ℂ n).eval (t + 1) *
      assocLegendreFirst t (n : ℂ) (Real.coth η : ℂ))
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n t ht ↦ by
    have hsh_ne : (Real.sinh η : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hη).ne'
    have hd1 : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.sinh η : ℂ) ^ s) t :=
      differentiableAt_id.const_cpow (Or.inl hsh_ne)
    have hpoch_ne : (ascPochhammer ℂ n).eval (t + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hkc⟩
      exact hU_S t ht k (by push_cast; linear_combination hkc)
    have hd2 : DifferentiableAt ℂ (fun s : ℂ ↦
        (-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
          (ascPochhammer ℂ n).eval (s + 1)) t :=
      (differentiableAt_const _).div
        ((ascPochhammer ℂ n).differentiable.comp (differentiable_id.add_const 1) t) hpoch_ne
    have hcoth_pos : 0 < (Real.coth η : ℂ).re := by
      simpa only [Complex.ofReal_re] using Real.coth_pos_of_pos hη
    have hd3 : DifferentiableAt ℂ
        (fun s : ℂ ↦ assocLegendreFirst s (n : ℂ) (Real.coth η : ℂ)) t :=
      (analyticOnNhd_assocLegendreFirst_degree (n : ℂ) hcoth_pos t
        (Set.mem_univ t)).differentiableAt
    exact (hd1.mul (hd2.mul hd3)).differentiableWithinAt
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤
      2 * max ((Real.exp η / 2) ^ R) ((Real.exp η / 2) ^ (-R)) *
        (1 - Real.exp (-η / 2)) ^ (-R) * (1 - Real.exp (-η)) ^ (-R) *
        (Real.exp (-η / 2)) ^ n :=
    fun n w hw ↦ norm_cosh_sub_cos_cpow_term_le (hU_norm w hw) (hU_S w hw) hη ψ n
  have hsum_deriv := hasSum_deriv_of_summable_norm (summable_cosh_sub_cos_cpow_majorant R hη)
    hF_diff Metric.isOpen_ball hF_le hνU
  have hev : (fun w ↦ ∑' n : ℕ, F n w) =ᶠ[𝓝 ν]
      (fun w ↦ ((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hνU] with w hw
    exact (hasSum_cosh_sub_cos_cpow (hU_S w hw) hη ψ).tsum_eq
  have hpos : 0 < Real.cosh η - Real.cos ψ := Real.cosh_sub_cos_pos hη ψ
  have hpow_deriv : HasDerivAt (fun w : ℂ ↦ ((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ w)
      (((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ ν *
        (Real.log (Real.cosh η - Real.cos ψ) : ℂ)) ν := by
    have hd := (hasDerivAt_id ν).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
    exact hd.congr_deriv (by
      change ((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ ν *
          Complex.log ((Real.cosh η - Real.cos ψ : ℝ) : ℂ) * 1 = _
      rw [mul_one, ← Complex.ofReal_log hpos.le])
  rwa [hev.deriv_eq, hpow_deriv.deriv] at hsum_deriv

end Complex

namespace Real

/-- **Real Cohl–Dominici azimuthal Fourier expansion**: for every $\nu \in \mathbb{R}$ avoiding
$\{-1, -2, \dots\}$, $\eta > 0$, and $\psi \in \mathbb{R}$,
$$\sum_{n=0}^{\infty} (\sinh\eta)^\nu \frac{(-1)^n \varepsilon_n \cos(n\psi)}{(\nu + 1)_n}
  P_\nu^n(\coth\eta) = (\cosh\eta - \cos\psi)^\nu.$$ -/
theorem hasSum_cosh_sub_cos_rpow {ν : ℝ} (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ))
    {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ (sinh η) ^ ν *
        ((-1 : ℝ) ^ n * neumannFactor n * cos ((n : ℝ) * ψ) / (ascPochhammer ℝ n).eval (ν + 1) *
          assocLegendreFirst ν (n : ℝ) (coth η)))
      ((cosh η - cos ψ) ^ ν) := by
  have hνC : ∀ k : ℕ, (ν : ℂ) ≠ -((k + 1 : ℕ) : ℂ) := fun k hk ↦ hν k (by exact_mod_cast hk)
  have hC := Complex.hasSum_re (Complex.hasSum_cosh_sub_cos_cpow hνC hη ψ)
  have hrhs : (((cosh η - cos ψ : ℝ) : ℂ) ^ (ν : ℂ)).re = (cosh η - cos ψ) ^ ν := by
    rw [← Complex.ofReal_cpow (cosh_sub_cos_pos hη ψ).le, Complex.ofReal_re]
  rw [hrhs] at hC
  refine hC.congr_fun fun n ↦ ?_
  have hsh_cpow : (sinh η : ℂ) ^ (ν : ℂ) = (((sinh η) ^ ν : ℝ) : ℂ) :=
    (Complex.ofReal_cpow (sinh_pos_iff.mpr hη).le ν).symm
  have hP : Complex.assocLegendreFirst (ν : ℂ) (n : ℂ) (coth η : ℂ) =
      ((assocLegendreFirst ν (n : ℝ) (coth η) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using
      (ofReal_assocLegendreFirst ν (n : ℝ) (Real.coth_gt_one hη)).symm
  have hpoch : (ascPochhammer ℂ n).eval ((ν : ℂ) + 1) =
      (((ascPochhammer ℝ n).eval (ν + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ascPochhammer_ofReal_eq]
  rw [hsh_cpow, hP, hpoch]
  have hreal : (((sinh η) ^ ν : ℝ) : ℂ) *
      ((-1 : ℂ) ^ n * (neumannFactor n : ℂ) * (cos ((n : ℝ) * ψ) : ℂ) /
        (((ascPochhammer ℝ n).eval (ν + 1) : ℝ) : ℂ) *
        ((assocLegendreFirst ν (n : ℝ) (coth η) : ℝ) : ℂ)) =
      (((sinh η) ^ ν * ((-1 : ℝ) ^ n * neumannFactor n * cos ((n : ℝ) * ψ) /
        (ascPochhammer ℝ n).eval (ν + 1) *
        assocLegendreFirst ν (n : ℝ) (coth η)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.ofReal_re]

/-- Finite azimuthal cosine expansion for positive integer powers $(\cosh\eta - \cos\psi)^p$
with `0 < η`. -/
theorem cosh_sub_cos_pow (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    (cosh η - cos ψ) ^ p = (sinh η) ^ p * ∑ n ∈ range (p + 1),
      neumannFactor n * cos ((n : ℝ) * ψ) *
        ((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ)) *
        assocLegendreFirst (p : ℝ) (n : ℝ) (coth η) := by
  have hν : ∀ k : ℕ, (p : ℝ) ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦ by
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hs := hasSum_cosh_sub_cos_rpow hν hη ψ
  have hzero : ∀ n ∉ range (p + 1),
      (sinh η) ^ (p : ℝ) * ((-1 : ℝ) ^ n * neumannFactor n * cos ((n : ℝ) * ψ) /
        (ascPochhammer ℝ n).eval ((p : ℝ) + 1) *
        assocLegendreFirst (p : ℝ) (n : ℝ) (coth η)) = 0 := by
    intro n hn
    rw [mem_range, not_lt] at hn
    rw [assocLegendreFirst_natCast_eq_zero_of_lt hn (Real.coth_gt_one hη), mul_zero, mul_zero]
  have hsum : ∑' n : ℕ, (sinh η) ^ (p : ℝ) *
      ((-1 : ℝ) ^ n * neumannFactor n * cos ((n : ℝ) * ψ) /
        (ascPochhammer ℝ n).eval ((p : ℝ) + 1) *
        assocLegendreFirst (p : ℝ) (n : ℝ) (coth η)) =
      ∑ n ∈ range (p + 1), (sinh η) ^ (p : ℝ) *
        ((-1 : ℝ) ^ n * neumannFactor n * cos ((n : ℝ) * ψ) /
          (ascPochhammer ℝ n).eval ((p : ℝ) + 1) *
          assocLegendreFirst (p : ℝ) (n : ℝ) (coth η)) := tsum_eq_sum hzero
  rw [hs.tsum_eq, rpow_natCast] at hsum
  simp_rw [rpow_natCast] at hsum
  rw [← mul_sum] at hsum
  rw [hsum]
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  have hnp : n ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have hpoch1 := ascPochhammer_natCast_succ_mul_factorial_real p n
  have hpoch2 := ascPochhammer_neg_natCast_mul_add_real p n hnp
  have hp_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hpn_ne : ((p + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + n).factorial_ne_zero
  have hpoch1_ne : (ascPochhammer ℝ n).eval ((p : ℝ) + 1) ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hpoch1; exact hpn_ne hpoch1.symm
  have hcoeff : (-1 : ℝ) ^ n / (ascPochhammer ℝ n).eval ((p : ℝ) + 1) =
      (ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ) := by
    rw [← hpoch1, hpoch2]; field_simp [hp_ne, hpoch1_ne]
  calc (-1 : ℝ) ^ n * neumannFactor n * cos ((n : ℝ) * ψ) /
        (ascPochhammer ℝ n).eval ((p : ℝ) + 1) * assocLegendreFirst (p : ℝ) (n : ℝ) (coth η)
      = neumannFactor n * cos ((n : ℝ) * ψ) *
          ((-1 : ℝ) ^ n / (ascPochhammer ℝ n).eval ((p : ℝ) + 1)) *
          assocLegendreFirst (p : ℝ) (n : ℝ) (coth η) := by ring
    _ = _ := by rw [hcoeff]

/-- Finite azimuthal cosine expansion for positive integer powers $(z - \cos\psi)^p$ with
`1 < z`. -/
theorem sub_cos_pow (p : ℕ) {z : ℝ} (hz : 1 < z) (ψ : ℝ) :
    (z - cos ψ) ^ p = (z ^ 2 - 1) ^ ((p : ℝ) / 2) * ∑ n ∈ range (p + 1),
      neumannFactor n * cos ((n : ℝ) * ψ) *
        ((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ)) *
        assocLegendreFirst (p : ℝ) (n : ℝ) (z / √(z ^ 2 - 1)) := by
  let η : ℝ := arcosh z
  have hη : 0 < η := arcosh_pos hz
  have hcosh : cosh η = z := cosh_arcosh hz.le
  have hsinh : sinh η = √(z ^ 2 - 1) := sinh_arcosh hz.le
  have hcoth : coth η = z / √(z ^ 2 - 1) := by rw [coth_eq_cosh_div_sinh, hcosh, hsinh]
  have hz2 : 0 < z ^ 2 - 1 := by nlinarith
  have hpow : (sinh η) ^ p = (z ^ 2 - 1) ^ ((p : ℝ) / 2) := by
    rw [hsinh, sqrt_eq_rpow, ← rpow_natCast ((z ^ 2 - 1) ^ (1 / 2 : ℝ)) p, ← rpow_mul hz2.le]
    congr 1; ring
  have h := cosh_sub_cos_pow p hη ψ
  rwa [hcosh, hcoth, hpow] at h

private lemma doubleBinom_nat_term_eq (q : ℕ) (hq : 1 ≤ q) (r : ℝ) (n m : ℕ) :
    ((n + q - 1)! : ℝ) / (((q - 1)! : ℝ) * (n ! : ℝ)) *
        ordinaryHypergeometricCoefficient ((n : ℝ) + q) (q : ℝ) ((n : ℝ) + 1) m * (r ^ 2) ^ m *
        r ^ n =
      (ascPochhammer ℝ (n + m)).eval (q : ℝ) / ((n + m)! : ℝ) *
        ((ascPochhammer ℝ m).eval (q : ℝ) / (m ! : ℝ)) * r ^ (n + 2 * m) := by
  have hq_sub : q - 1 + (n + m) = n + q - 1 + m := by omega
  have hpoch_nm : (ascPochhammer ℝ (n + m)).eval (q : ℝ) * ((q - 1)! : ℝ) =
      (ascPochhammer ℝ m).eval ((n : ℝ) + q) * ((n + q - 1)! : ℝ) := by
    have h1 := ascPochhammer_natCast_succ_mul_factorial_real (q - 1) (n + m)
    have h2 := ascPochhammer_natCast_succ_mul_factorial_real (n + q - 1) m
    rw [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel] at h1
    rw [Nat.cast_sub (by omega : 1 ≤ n + q), Nat.cast_add, Nat.cast_one, sub_add_cancel] at h2
    rw [h1, h2, hq_sub]
  have hfac_nm : ((n + m)! : ℝ) = (ascPochhammer ℝ m).eval ((n : ℝ) + 1) * (n ! : ℝ) :=
    (ascPochhammer_natCast_succ_mul_factorial_real n m).symm
  have hqm1_ne : ((q - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q - 1).factorial_ne_zero
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm_ne : ((n + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + m).factorial_ne_zero
  have hpow_r : (r ^ 2) ^ m * r ^ n = r ^ (n + 2 * m) := by rw [← pow_mul, ← pow_add, add_comm]
  dsimp [ordinaryHypergeometricCoefficient]
  calc ((n + q - 1)! : ℝ) / (((q - 1)! : ℝ) * (n ! : ℝ)) *
        ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval ((n : ℝ) + q) * (ascPochhammer ℝ m).eval (q : ℝ) *
          ((ascPochhammer ℝ m).eval ((n : ℝ) + 1))⁻¹) * (r ^ 2) ^ m * r ^ n
      = ((ascPochhammer ℝ m).eval ((n : ℝ) + q) * ((n + q - 1)! : ℝ)) *
          (ascPochhammer ℝ m).eval (q : ℝ) /
          (((q - 1)! : ℝ) * (m ! : ℝ) * ((ascPochhammer ℝ m).eval ((n : ℝ) + 1) * (n ! : ℝ))) *
          ((r ^ 2) ^ m * r ^ n) := by ring
    _ = ((ascPochhammer ℝ (n + m)).eval (q : ℝ) * ((q - 1)! : ℝ)) *
          (ascPochhammer ℝ m).eval (q : ℝ) /
          (((q - 1)! : ℝ) * (m ! : ℝ) * ((n + m)! : ℝ)) * r ^ (n + 2 * m) := by
        rw [hpoch_nm, hfac_nm, hpow_r]
    _ = (ascPochhammer ℝ (n + m)).eval (q : ℝ) / ((n + m)! : ℝ) *
          ((ascPochhammer ℝ m).eval (q : ℝ) / (m ! : ℝ)) * r ^ (n + 2 * m) := by
        field_simp [hqm1_ne, hm_ne, hnm_ne]

/-- Azimuthal Fourier cosine expansion for negative integer powers $(\cosh\eta - \cos\psi)^{-q}$
with `1 ≤ q` and `0 < η`:
$$\sum_{n=0}^{\infty} \frac{(\sinh\eta)^{-q}}{(q - 1)!} \varepsilon_n \cos(n\psi) (n + q - 1)!\,
    P_{q - 1}^{-n}(\coth\eta) = \frac{1}{(\cosh\eta - \cos\psi)^q}.$$ -/
theorem hasSum_inv_cosh_sub_cos_pow {q : ℕ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ (sinh η) ^ (-(q : ℝ)) / ((q - 1)! : ℝ) *
        (neumannFactor n * cos ((n : ℝ) * ψ) * ((n + q - 1)! : ℝ) *
          assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (coth η)))
      (1 / (cosh η - cos ψ) ^ q) := by
  have hC := Complex.hasSum_re (hasSum_cosh_sub_cos_cpow_binomial (-(q : ℂ)) hη ψ)
  have hrhs : (((cosh η - cos ψ : ℝ) : ℂ) ^ (-(q : ℂ))).re = 1 / (cosh η - cos ψ) ^ q := by
    rw [← Complex.ofReal_natCast q, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (cosh_sub_cos_pos hη ψ).le, Complex.ofReal_re,
      rpow_neg (cosh_sub_cos_pos hη ψ).le, rpow_natCast, one_div]
  rw [hrhs] at hC
  refine hC.congr_fun fun n ↦ ?_
  let r : ℝ := exp (-η)
  have hr_pos : 0 < r := exp_pos (-η)
  have hr_lt : r < 1 := exp_neg_lt_one hη
  have hx_lt : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr_pos.le hr_lt (by norm_num)
  have hc_ne : ∀ k : ℕ, ((n : ℝ) + 1) + k ≠ 0 := fun k ↦ by positivity
  have heuler := ordinaryHypergeometric_euler_transform
    (1 - (q : ℝ)) (1 - (q : ℝ) + n) hc_ne hx_lt
  have heuler_simp :
      ordinaryHypergeometric (1 - (q : ℝ)) (1 - (q : ℝ) + n) ((n : ℝ) + 1) (r ^ 2) =
        (1 - r ^ 2) ^ (2 * (q : ℝ) - 1) *
          ordinaryHypergeometric ((n : ℝ) + q) (q : ℝ) ((n : ℝ) + 1) (r ^ 2) := by
    convert heuler using 2 <;> ring_nf
  have hP_series := hasSum_assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (Real.coth_gt_one hη)
  have hcoth1 : ((coth η + 1) / (coth η - 1)) ^ (-(n : ℝ) / 2) = r ^ n := by
    rw [coth_add_one_div_sub_one η hη, ← rpow_natCast (exp η) 2, ← rpow_mul (exp_pos η).le]
    push_cast
    rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring, rpow_neg (exp_pos η).le,
      rpow_natCast, ← inv_pow, ← exp_neg]
  have hcoth2 : ((coth η + 1) / 2) ^ ((q - 1 : ℕ) : ℝ) =
      ((exp η / 2) / sinh η) ^ ((q : ℝ) - 1) := by
    rw [coth_add_one_div_two η hη, Nat.cast_sub hq, Nat.cast_one]
  have hcoth3 : (coth η - 1) / (coth η + 1) = r ^ 2 := coth_sub_one_div_add_one η hη
  have hP_hg : assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (coth η) =
      r ^ n * ((exp η / 2) / sinh η) ^ ((q : ℝ) - 1) * (n ! : ℝ)⁻¹ *
        ordinaryHypergeometric (1 - (q : ℝ)) (1 - (q : ℝ) + n) ((n : ℝ) + 1) (r ^ 2) := by
    have hhg := hasSum_ordinaryHypergeometric (1 - (q : ℝ)) (1 - (q : ℝ) + n) ((n : ℝ) + 1)
      (z := r ^ 2) (by simpa [Real.norm_eq_abs] using hx_lt)
    have hscaled := hhg.mul_left (r ^ n * ((exp η / 2) / sinh η) ^ ((q : ℝ) - 1) * (n ! : ℝ)⁻¹)
    refine hP_series.unique (hscaled.congr_fun fun m ↦ ?_)
    rw [hcoth1, hcoth2, hcoth3]
    have hG : Gamma (1 - -(n : ℝ) + m) = ((n + m)! : ℝ) := by
      rw [show 1 - -(n : ℝ) + (m : ℝ) = ((n + m : ℕ) : ℝ) + 1 by push_cast; ring,
        Gamma_nat_eq_factorial]
    have hfac : ((n + m)! : ℝ) = (ascPochhammer ℝ m).eval ((n : ℝ) + 1) * (n ! : ℝ) :=
      (ascPochhammer_natCast_succ_mul_factorial_real n m).symm
    have hq1 : -((q - 1 : ℕ) : ℝ) = 1 - (q : ℝ) := by rw [Nat.cast_sub hq, Nat.cast_one]; ring
    have hq2 : -((q - 1 : ℕ) : ℝ) - -(n : ℝ) = 1 - (q : ℝ) + n := by
      rw [Nat.cast_sub hq, Nat.cast_one]; ring
    rw [hG, hfac, hq2, hq1]
    dsimp [ordinaryHypergeometricCoefficient]
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hp_ne : (ascPochhammer ℝ m).eval ((n : ℝ) + 1) ≠ 0 := by
      rw [ascPochhammer_eval_eq_prod_aux]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    field_simp [hn_ne, hm_ne, hp_ne]
  have hsinh_rel : 1 - r ^ 2 = sinh η / (exp η / 2) := by
    have he1 : exp η * exp (-η) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have he2 : exp η * exp (-η) ^ 2 = exp (-η) := by rw [sq, ← mul_assoc, he1, one_mul]
    rw [sinh_eq]; dsimp [r]; field_simp [(exp_pos η).ne']; linear_combination -he2
  have ha_pos : 0 < exp η / 2 := div_pos (exp_pos η) two_pos
  have hb_pos : 0 < sinh η := sinh_pos_iff.mpr hη
  have hpref : (sinh η) ^ (-(q : ℝ)) * ((exp η / 2) / sinh η) ^ ((q : ℝ) - 1) *
      (1 - r ^ 2) ^ (2 * (q : ℝ) - 1) = (exp η / 2) ^ (-(q : ℝ)) := by
    rw [hsinh_rel, div_rpow ha_pos.le hb_pos.le, div_rpow hb_pos.le ha_pos.le]
    have hA : (exp η / 2) ^ ((q : ℝ) - 1) / (exp η / 2) ^ (2 * (q : ℝ) - 1) =
        (exp η / 2) ^ (-(q : ℝ)) := by rw [← rpow_sub ha_pos]; congr 1; ring
    have hB : (sinh η) ^ (-(q : ℝ)) * ((sinh η) ^ (2 * (q : ℝ) - 1) /
        (sinh η) ^ ((q : ℝ) - 1)) = 1 := by
      rw [← rpow_sub hb_pos, ← rpow_add hb_pos,
        show -(q : ℝ) + (2 * (q : ℝ) - 1 - ((q : ℝ) - 1)) = 0 by ring, rpow_zero]
    calc (sinh η) ^ (-(q : ℝ)) * ((exp η / 2) ^ ((q : ℝ) - 1) / (sinh η) ^ ((q : ℝ) - 1)) *
          ((sinh η) ^ (2 * (q : ℝ) - 1) / (exp η / 2) ^ (2 * (q : ℝ) - 1))
        = ((sinh η) ^ (-(q : ℝ)) * ((sinh η) ^ (2 * (q : ℝ) - 1) /
            (sinh η) ^ ((q : ℝ) - 1))) *
          ((exp η / 2) ^ ((q : ℝ) - 1) / (exp η / 2) ^ (2 * (q : ℝ) - 1)) := by ring
      _ = (exp η / 2) ^ (-(q : ℝ)) := by rw [hB, hA, one_mul]
  have hhg_sum : HasSum (fun m : ℕ ↦
      (ascPochhammer ℝ (n + m)).eval (q : ℝ) / ((n + m)! : ℝ) *
        ((ascPochhammer ℝ m).eval (q : ℝ) / (m ! : ℝ)) * r ^ (n + 2 * m))
      (((n + q - 1)! : ℝ) / (((q - 1)! : ℝ) * (n ! : ℝ)) *
        ordinaryHypergeometric ((n : ℝ) + q) (q : ℝ) ((n : ℝ) + 1) (r ^ 2) * r ^ n) := by
    refine (((hasSum_ordinaryHypergeometric ((n : ℝ) + q) (q : ℝ) ((n : ℝ) + 1) (z := r ^ 2)
      (by simpa [Real.norm_eq_abs] using hx_lt)).mul_left _).mul_right _).congr_fun
      fun m ↦ ?_
    rw [← doubleBinom_nat_term_eq q hq r n m]
    ring
  have hsum_cast :
      ∑' m : ℕ, doubleBinomTerm (-(q : ℂ)) r n m =
        (((∑' m : ℕ, (ascPochhammer ℝ (n + m)).eval (q : ℝ) / ((n + m)! : ℝ) *
          ((ascPochhammer ℝ m).eval (q : ℝ) / (m ! : ℝ)) * r ^ (n + 2 * m) : ℝ)) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hhg_sum.summable]
    refine tsum_congr fun m ↦ ?_
    dsimp only [doubleBinomTerm]; simp only [Complex.ofRealCLM_apply, neg_neg]
    rw [← Complex.ofReal_natCast q, ← ascPochhammer_ofReal_eq (n + m) (q : ℝ),
      ← ascPochhammer_ofReal_eq m (q : ℝ)]
    push_cast; rfl
  have hpow_C : ((exp η / 2 : ℝ) : ℂ) ^ (-(q : ℂ)) = (((exp η / 2) ^ (-(q : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast q, ← Complex.ofReal_neg, ← Complex.ofReal_cpow ha_pos.le]
  have hC_term_re :
      (((exp η / 2 : ℝ) : ℂ) ^ (-(q : ℂ)) * (neumannFactor n : ℂ) *
          (cos ((n : ℝ) * ψ) : ℂ) * ∑' m : ℕ, doubleBinomTerm (-(q : ℂ)) r n m).re =
        (exp η / 2) ^ (-(q : ℝ)) * neumannFactor n * cos ((n : ℝ) * ψ) *
          (((n + q - 1)! : ℝ) / (((q - 1)! : ℝ) * (n ! : ℝ)) *
            ordinaryHypergeometric ((n : ℝ) + q) (q : ℝ) ((n : ℝ) + 1) (r ^ 2) * r ^ n) := by
    rw [hsum_cast, hpow_C, hhg_sum.tsum_eq]
    have hmul_cast :
        (((exp η / 2) ^ (-(q : ℝ)) : ℝ) : ℂ) * (neumannFactor n : ℂ) *
            (cos ((n : ℝ) * ψ) : ℂ) *
          ((((n + q - 1)! : ℝ) / (((q - 1)! : ℝ) * (n ! : ℝ)) *
            ordinaryHypergeometric ((n : ℝ) + q) (q : ℝ) ((n : ℝ) + 1) (r ^ 2) * r ^ n : ℝ) :
              ℂ) =
        (((exp η / 2) ^ (-(q : ℝ)) * neumannFactor n * cos ((n : ℝ) * ψ) *
          (((n + q - 1)! : ℝ) / (((q - 1)! : ℝ) * (n ! : ℝ)) *
            ordinaryHypergeometric ((n : ℝ) + q) (q : ℝ) ((n : ℝ) + 1) (r ^ 2) * r ^ n) : ℝ) :
              ℂ) := by push_cast; rfl
    rw [hmul_cast, Complex.ofReal_re]
  rw [hC_term_re, hP_hg, heuler_simp, ← hpref]
  ring

/-- Azimuthal Fourier cosine expansion for negative integer powers $(z - \cos\psi)^{-q}$ with
`1 ≤ q` and `1 < z`:
$$\sum_{n=0}^{\infty} \frac{(z^2 - 1)^{-q/2}}{(q - 1)!} \varepsilon_n \cos(n\psi)
    (n + q - 1)!\,P_{q - 1}^{-n}\!\left(\frac{z}{\sqrt{z^2 - 1}}\right)
  = \frac{1}{(z - \cos\psi)^q}.$$ -/
theorem hasSum_inv_sub_cos_pow {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 1 < z) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ (z ^ 2 - 1) ^ (-(q : ℝ) / 2) / ((q - 1)! : ℝ) *
        (neumannFactor n * cos ((n : ℝ) * ψ) * ((n + q - 1)! : ℝ) *
          assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (z / √(z ^ 2 - 1))))
      (1 / (z - cos ψ) ^ q) := by
  let η : ℝ := arcosh z
  have hη : 0 < η := arcosh_pos hz
  have hcosh : cosh η = z := cosh_arcosh hz.le
  have hsinh : sinh η = √(z ^ 2 - 1) := sinh_arcosh hz.le
  have hcoth : coth η = z / √(z ^ 2 - 1) := by rw [coth_eq_cosh_div_sinh, hcosh, hsinh]
  have hz2 : 0 < z ^ 2 - 1 := by nlinarith
  have hpow : (sinh η) ^ (-(q : ℝ)) = (z ^ 2 - 1) ^ (-(q : ℝ) / 2) := by
    rw [hsinh, sqrt_eq_rpow, ← rpow_mul hz2.le]; congr 1; ring
  have h := hasSum_inv_cosh_sub_cos_pow hq hη ψ
  rwa [hcosh, hcoth, hpow] at h

/-! ### 4. Fourier Cosine Coefficient Uniqueness -/

private def intEquivNatSum : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => (k : ℤ)
    | Sum.inr k => -((k + 1 : ℕ) : ℤ)
  invFun k := if 0 ≤ k then Sum.inl k.natAbs else Sum.inr (k.natAbs - 1)
  left_inv x := by
    rcases x with k | k
    · simp
    · dsimp; split_ifs <;> [omega; rfl]
  right_inv k := by
    dsimp; split_ifs <;> dsimp only <;> omega

private lemma tsum_int_split (F : ℤ → ℂ) (hF : Summable F) :
    ∑' k : ℤ, F k =
      F 0 + ∑' k : ℕ, (F ((k + 1 : ℕ) : ℤ) + F (-((k + 1 : ℕ) : ℤ))) := by
  have hcomp : Summable (fun y : ℕ ⊕ ℕ ↦ F (intEquivNatSum y)) :=
    intEquivNatSum.summable_iff.mpr hF
  have hpos : Summable (fun k : ℕ ↦ F (k : ℤ)) := hcomp.comp_injective Sum.inl_injective
  have hneg : Summable (fun k : ℕ ↦ F (-((k + 1 : ℕ) : ℤ))) :=
    hcomp.comp_injective Sum.inr_injective
  have hsum : HasSum (fun y : ℕ ⊕ ℕ ↦ F (intEquivNatSum y))
      ((∑' k : ℕ, F (k : ℤ)) + ∑' k : ℕ, F (-((k + 1 : ℕ) : ℤ))) :=
    HasSum.sum (f := fun y : ℕ ⊕ ℕ ↦ F (intEquivNatSum y)) hpos.hasSum hneg.hasSum
  have hpos_tail : Summable (fun k : ℕ ↦ F ((k + 1 : ℕ) : ℤ)) :=
    hpos.comp_injective Nat.succ_injective
  rw [← intEquivNatSum.tsum_eq F, hsum.tsum_eq, hpos.tsum_eq_zero_add, add_assoc,
    ← hpos_tail.tsum_add hneg]
  rfl

private lemma fourier_two_pi_pair (ψ : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    let c : ℤ → ℂ := fun m ↦ if m = 0 then (d 0 : ℂ) else ((d m.natAbs / 2 : ℝ) : ℂ)
    AddCircle.fourier (T := 2 * Real.pi) ((k + 1 : ℕ) : ℤ) (ψ : AddCircle (2 * Real.pi)) •
        c ((k + 1 : ℕ) : ℤ) +
      AddCircle.fourier (T := 2 * Real.pi) (-((k + 1 : ℕ) : ℤ)) (ψ : AddCircle (2 * Real.pi)) •
        c (-((k + 1 : ℕ) : ℤ)) =
      ((d (k + 1) * cos (((k + 1 : ℕ) : ℝ) * ψ) : ℝ) : ℂ) := by
  intro c
  dsimp only [c]
  have hkne : (((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  have hkne' : -(((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hkne', Int.natAbs_natCast, Int.natAbs_neg,
    Int.natAbs_natCast, smul_eq_mul, smul_eq_mul, AddCircle.fourier_coe_apply,
    AddCircle.fourier_coe_apply]
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have harg1 : 2 * (Real.pi : ℂ) * Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) * (ψ : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = ((((k + 1 : ℕ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [h2pi]
  have harg2 : 2 * (Real.pi : ℂ) * Complex.I * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (ψ : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = ((-(((k + 1 : ℕ) : ℝ) * ψ) : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [h2pi]
  rw [harg1, harg2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, cos_neg, sin_neg]
  push_cast; ring

/-- **Uniqueness of Fourier cosine coefficients**: if `a, b : ℕ → ℝ` satisfy
`∑' n, |a n| < ∞`, `∑' n, |b n| < ∞`, and
`∑' n, a n * cos (n * ψ) = ∑' n, b n * cos (n * ψ)` for all `ψ : ℝ`, then `a n = b n` for every
`n : ℕ`. -/
theorem eq_of_hasSum_cos_mul {a b : ℕ → ℝ} (ha : Summable (fun n ↦ |a n|))
    (hb : Summable (fun n ↦ |b n|))
    (heq : ∀ ψ : ℝ, (∑' n : ℕ, a n * cos ((n : ℝ) * ψ)) = ∑' n : ℕ, b n * cos ((n : ℝ) * ψ))
    (n : ℕ) : a n = b n := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let d : ℕ → ℝ := fun k ↦ a k - b k
  have hd_abs : Summable (fun k : ℕ ↦ |d k|) :=
    (ha.add hb).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ abs_sub (a k) (b k)
  have hd_cos_summ : ∀ ψ : ℝ, Summable (fun k : ℕ ↦ d k * cos ((k : ℝ) * ψ)) := fun ψ ↦
    hd_abs.of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hd_cos : ∀ ψ : ℝ, ∑' k : ℕ, d k * cos ((k : ℝ) * ψ) = 0 := fun ψ ↦ by
    have hsumm_a : Summable (fun k : ℕ ↦ a k * cos ((k : ℝ) * ψ)) :=
      ha.of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have hsumm_b : Summable (fun k : ℕ ↦ b k * cos ((k : ℝ) * ψ)) :=
      hb.of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have hsub := hsumm_a.tsum_sub hsumm_b
    rw [heq ψ, sub_self] at hsub
    exact Eq.trans (tsum_congr fun k ↦ sub_mul (a k) (b k) (cos ((k : ℝ) * ψ))) hsub
  let c : ℤ → ℂ := fun k ↦ if k = 0 then (d 0 : ℂ) else ((d k.natAbs / 2 : ℝ) : ℂ)
  have hc_pos : Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖) := by
    refine hd_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [c]; rcases k with _ | k
    · simp [Complex.norm_real, Real.norm_eq_abs]
    · have hne : (((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Int.natAbs_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      linarith [abs_nonneg (d (k + 1))]
  have hc_neg : Summable (fun k : ℕ ↦ ‖c (-((k : ℕ) : ℤ))‖) := by
    refine hd_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [c]; rcases k with _ | k
    · simp [Complex.norm_real, Real.norm_eq_abs]
    · have hne : -(((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Int.natAbs_neg, Int.natAbs_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      linarith [abs_nonneg (d (k + 1))]
  have hc_norm : Summable (fun k : ℤ ↦ ‖c k‖) := Summable.of_nat_of_neg hc_pos hc_neg
  have hhas : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ ↦ AddCircle.fourier (T := 2 * Real.pi) k x • c k) (0 : ℂ) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H ψ =>
      let f : ℤ → ℂ := fun k ↦
        AddCircle.fourier (T := 2 * Real.pi) k (ψ : AddCircle (2 * Real.pi)) • c k
      have hf_summ : Summable f := hc_norm.of_norm_bounded fun k ↦ by
        dsimp only [f]; rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
      have hpos_summ_C : Summable (fun k : ℕ ↦ ((d k * cos ((k : ℝ) * ψ) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.summable (hd_cos_summ ψ)
      have hf_sum : ∑' k : ℤ, f k = 0 := by
        rw [tsum_int_split f hf_summ]
        have hf0 : f 0 = ((d 0 * cos (((0 : ℕ) : ℝ) * ψ) : ℝ) : ℂ) := by
          dsimp only [f, c]; simp
        have hsum_tail : ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) =
            ∑' k : ℕ, ((d (k + 1) * cos (((k + 1 : ℕ) : ℝ) * ψ) : ℝ) : ℂ) :=
          tsum_congr fun k ↦ fourier_two_pi_pair ψ d k
        have htsum_C : (∑' k : ℕ, ((d k * cos ((k : ℝ) * ψ) : ℝ) : ℂ)) =
            ((∑' k : ℕ, d k * cos ((k : ℝ) * ψ) : ℝ) : ℂ) := by
          simpa only [Complex.ofRealCLM_apply] using
            (Complex.ofRealCLM.map_tsum (hd_cos_summ ψ)).symm
        rw [hf0, hsum_tail, ← hpos_summ_C.tsum_eq_zero_add, htsum_C, hd_cos ψ,
          Complex.ofReal_zero]
      exact hf_sum ▸ hf_summ.hasSum
  have hcoeff := AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm hhas hc_norm
  have hzero : c (n : ℤ) = 0 := by
    rw [← hcoeff, AddCircle.fourierCoeff_const (0 : ℂ), Pi.single_apply]
    split_ifs <;> rfl
  dsimp only [c] at hzero
  cases n with
  | zero =>
    have hd0 : (d 0 : ℂ) = 0 := by simpa only [Nat.cast_zero, ↓reduceIte] using hzero
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hd0)
  | succ k =>
    have hne : (((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Int.natAbs_natCast] at hzero
    exact sub_eq_zero.mp (by linarith [Complex.ofReal_eq_zero.mp hzero])

end Real

end
