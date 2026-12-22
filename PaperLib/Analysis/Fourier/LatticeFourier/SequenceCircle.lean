/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.CountBasis
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.DiscreteCount
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Lattice Sequence Fourier Transform on Shifted One-Dimensional Lattices

Given an offset `a : ℝ`, step size `h : ℝ`, and sequence `f : ℤ → ℂ`, the lattice sequence
Fourier transform on `a + h ℤ` is the trigonometric series

`latticeSeqFourier a h f t = ∑' k : ℤ, f k * Complex.exp (Complex.I * t * (a + k * h))`.

Factoring out the phase `Complex.exp (Complex.I * t * a)` reduces `latticeSeqFourier a h f` to the
unshifted `(2 * π / h)`-periodic series `latticeSeqFourier 0 h f` with identical pointwise modulus.
Under absolute summability `Summable (fun k ↦ ‖f k‖)`, the series converges uniformly to a
continuous function on `ℝ`, satisfies exact orthogonality and Fourier inversion over
`[-π / h, π / h]` for `0 < h`, and identifies with an element of `L²(AddCircle (2 * π / h))`
via `fourierBasis`.

Because `ℓ^p(ℤ) ⊆ ℓ²(ℤ)` for `1 ≤ p ≤ 2` (`memLp_two_of_memLp_of_one_le_of_le_two`), applying the
Riesz–Thorin interpolation theorem
(`ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm`)
between the trivial `ℓ¹(ℤ) → L^∞` bound and the `ℓ²(ℤ) ≃ L²(AddCircle)` Plancherel isometry yields
both Plancherel's equality and the Hausdorff–Young inequality for `latticeSeqFourier a h f` over
`[-π / h, π / h]`.

## Main definitions

* `PaperLib.MeasureTheory.latticeSeqFourier`: Fourier series of `f : ℤ → ℂ` on `a + h ℤ`.
* `PaperLib.MeasureTheory.seqCircleL2Equiv`: unitary equivalence
  `L²(ℤ) ≃ L²(AddCircle (2 * π / h))` induced by `fourierBasis`.

## Main results

* `PaperLib.MeasureTheory.latticeSeqFourier_def`,
  `PaperLib.MeasureTheory.latticeSeqFourier_zero_fun`,
  `PaperLib.MeasureTheory.latticeSeqFourier_add`, `PaperLib.MeasureTheory.latticeSeqFourier_sub`,
  `PaperLib.MeasureTheory.latticeSeqFourier_neg`, `PaperLib.MeasureTheory.latticeSeqFourier_smul`:
  defining equation and linearity.
* `PaperLib.MeasureTheory.latticeSeqFourier_shift_eq`,
  `PaperLib.MeasureTheory.norm_latticeSeqFourier_shift_eq`,
  `PaperLib.MeasureTheory.latticeSeqFourier_add_period`,
  `PaperLib.MeasureTheory.latticeSeqFourier_zero_periodic`,
  `PaperLib.MeasureTheory.norm_latticeSeqFourier_add_period`: phase factorization, modulus
  invariance, and periodicity with period `2 * π / h`.
* `PaperLib.MeasureTheory.norm_latticeSeqFourier_le_tsum`,
  `PaperLib.MeasureTheory.continuous_latticeSeqFourier`: uniform `ℓ¹` bound and continuity under
  `Summable (fun k ↦ ‖f k‖)`.
* `PaperLib.MeasureTheory.intervalIntegral_cexp_I_mul_add_sub_mul_h`,
  `PaperLib.MeasureTheory.latticeSeqFourier_inversion`,
  `PaperLib.MeasureTheory.latticeSeqFourier_inversion_Icc`: compact orthogonality and Fourier
  inversion on `[-π / h, π / h]`.
* `PaperLib.MeasureTheory.memLp_two_of_memLp_of_one_le_of_le_two`: `ℓ^p(ℤ) ⊆ ℓ²(ℤ)` embedding for
  `1 ≤ p ≤ 2`.
* `PaperLib.MeasureTheory.fourierBasis_repr_seqCircleL2Equiv`,
  `PaperLib.MeasureTheory.integral_haarAddCircle_eq_Icc`,
  `PaperLib.MeasureTheory.eLpNorm_seqCircleL2Equiv_le`: Haar integral reduction and Riesz–Thorin
  Hausdorff–Young inequality for `1 ≤ p ≤ 2`.
* `PaperLib.MeasureTheory.tsum_norm_sq_eq_latticeSeqFourier_integral`,
  `PaperLib.MeasureTheory.tsum_norm_sq_eq_latticeSeqFourier_intervalIntegral`: Plancherel identities
  for `latticeSeqFourier a h f`.
* `PaperLib.MeasureTheory.hausdorffYoung_latticeSeqFourier`,
  `PaperLib.MeasureTheory.hausdorffYoung_latticeSeqFourier_rpow`,
  `PaperLib.MeasureTheory.hausdorffYoung_latticeSeqFourier_intervalIntegral`,
  `PaperLib.MeasureTheory.hausdorffYoung_latticeSeqFourier_rpow_intervalIntegral`: integral and
  norm-power Hausdorff–Young inequalities for `1 < p ≤ 2`.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9781139165372`.
* A. Zygmund and R. Fefferman, *Trigonometric Series*, Cambridge University Press, 2003,
  DOI `10.1017/cbo9781316036587`.
* L. Grafakos, *Classical Fourier Analysis*, Springer, 2014, DOI `10.1007/978-1-4939-1194-3`.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, DOI `10.1002/9781118165621`.
* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate Real

namespace PaperLib.MeasureTheory

/-! ### Lattice sequence Fourier transform and basic properties -/

section Basic

/-- The lattice sequence Fourier transform of `f : ℤ → ℂ` on the shifted lattice `a + h ℤ`,
given at frequency `t : ℝ` by `∑' k : ℤ, f k * exp (I * t * (a + k * h))`. -/
@[expose] def latticeSeqFourier (a h : ℝ) (f : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, f k * Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ))

/-- Defining formula for `latticeSeqFourier`. -/
theorem latticeSeqFourier_def (a h : ℝ) (f : ℤ → ℂ) (t : ℝ) :
    latticeSeqFourier a h f t =
      ∑' k : ℤ, f k * Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) :=
  rfl

private theorem norm_cexp_I_mul_ofReal_mul (t r : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (r : ℂ))‖ = 1 := by
  rw [mul_assoc, ← Complex.ofReal_mul]
  exact Complex.norm_exp_I_mul_ofReal (t * r)

private theorem summable_latticeSeqFourier_term (a h : ℝ) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (t : ℝ) :
    Summable fun k : ℤ ↦
      f k * Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) := by
  refine Summable.of_norm ?_
  simp_rw [norm_mul, norm_cexp_I_mul_ofReal_mul, mul_one]
  exact hf

/-- Evaluating `latticeSeqFourier` on the zero sequence yields `0`. -/
@[simp]
theorem latticeSeqFourier_zero_fun (a h t : ℝ) :
    latticeSeqFourier a h 0 t = 0 := by
  simp [latticeSeqFourier_def]

/-- Additivity of `latticeSeqFourier` for sequences with summable norms. -/
theorem latticeSeqFourier_add (a h : ℝ) {f g : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (hg : Summable fun k : ℤ ↦ ‖g k‖) (t : ℝ) :
    latticeSeqFourier a h (f + g) t =
      latticeSeqFourier a h f t + latticeSeqFourier a h g t := by
  simp only [latticeSeqFourier_def, Pi.add_apply, add_mul]
  exact (summable_latticeSeqFourier_term a h hf t).tsum_add
    (summable_latticeSeqFourier_term a h hg t)

/-- Subtractivity of `latticeSeqFourier` for sequences with summable norms. -/
theorem latticeSeqFourier_sub (a h : ℝ) {f g : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (hg : Summable fun k : ℤ ↦ ‖g k‖) (t : ℝ) :
    latticeSeqFourier a h (f - g) t =
      latticeSeqFourier a h f t - latticeSeqFourier a h g t := by
  simp only [latticeSeqFourier_def, Pi.sub_apply, sub_mul]
  exact (summable_latticeSeqFourier_term a h hf t).tsum_sub
    (summable_latticeSeqFourier_term a h hg t)

/-- Negation invariance of `latticeSeqFourier`. -/
@[simp]
theorem latticeSeqFourier_neg (a h : ℝ) (f : ℤ → ℂ) (t : ℝ) :
    latticeSeqFourier a h (-f) t = -latticeSeqFourier a h f t := by
  simp only [latticeSeqFourier_def, Pi.neg_apply, neg_mul, tsum_neg]

/-- Complex-scalar homogeneity of `latticeSeqFourier`. -/
@[simp]
theorem latticeSeqFourier_smul (a h : ℝ) (c : ℂ) (f : ℤ → ℂ) (t : ℝ) :
    latticeSeqFourier a h (c • f) t = c * latticeSeqFourier a h f t := by
  simp only [latticeSeqFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Factoring out the lattice offset `a` from `latticeSeqFourier a h f`. -/
theorem latticeSeqFourier_shift_eq (a h : ℝ) (f : ℤ → ℂ) (t : ℝ) :
    latticeSeqFourier a h f t =
      Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) * latticeSeqFourier 0 h f t := by
  simp only [latticeSeqFourier_def, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hexp : Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ) =
      Complex.I * (t : ℂ) * (a : ℂ) + Complex.I * (t : ℂ) * (((k : ℝ) * h : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

/-- The pointwise modulus of `latticeSeqFourier a h f t` is independent of the offset `a`. -/
@[simp]
theorem norm_latticeSeqFourier_shift_eq (a h : ℝ) (f : ℤ → ℂ) (t : ℝ) :
    ‖latticeSeqFourier a h f t‖ = ‖latticeSeqFourier 0 h f t‖ := by
  rw [latticeSeqFourier_shift_eq, norm_mul, norm_cexp_I_mul_ofReal_mul, one_mul]

/-- Quasi-periodicity of `latticeSeqFourier a h f` under shifting `t` by `2 * π / h`. -/
theorem latticeSeqFourier_add_period (a : ℝ) {h : ℝ} (hh : h ≠ 0) (f : ℤ → ℂ) (t : ℝ) :
    latticeSeqFourier a h f (t + 2 * Real.pi / h) =
      Complex.exp (Complex.I * ((2 * Real.pi / h : ℝ) : ℂ) * (a : ℂ)) *
        latticeSeqFourier a h f t := by
  simp only [latticeSeqFourier_def]
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hexp : Complex.I * ((t + 2 * Real.pi / h : ℝ) : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ) =
      (Complex.I * ((2 * Real.pi / h : ℝ) : ℂ) * (a : ℂ) +
        Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) +
        (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hh]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ring

/-- For offset `a = 0` and `h ≠ 0`, `latticeSeqFourier 0 h f` is `(2 * π / h)`-periodic. -/
theorem latticeSeqFourier_zero_periodic {h : ℝ} (hh : h ≠ 0) (f : ℤ → ℂ) :
    Function.Periodic (latticeSeqFourier 0 h f) (2 * Real.pi / h) := by
  intro t
  simpa using latticeSeqFourier_add_period 0 hh f t

/-- For any offset `a` and `h ≠ 0`, the modulus `t ↦ ‖latticeSeqFourier a h f t‖` is
`(2 * π / h)`-periodic. -/
theorem norm_latticeSeqFourier_add_period (a : ℝ) {h : ℝ} (hh : h ≠ 0) (f : ℤ → ℂ) (t : ℝ) :
    ‖latticeSeqFourier a h f (t + 2 * Real.pi / h)‖ = ‖latticeSeqFourier a h f t‖ := by
  rw [latticeSeqFourier_add_period a hh, norm_mul, norm_cexp_I_mul_ofReal_mul, one_mul]

/-- Uniform pointwise `ℓ¹` bound for `latticeSeqFourier a h f`. -/
theorem norm_latticeSeqFourier_le_tsum (a h : ℝ) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (t : ℝ) :
    ‖latticeSeqFourier a h f t‖ ≤ ∑' k : ℤ, ‖f k‖ := by
  rw [latticeSeqFourier_def]
  refine (norm_tsum_le_tsum_norm (summable_latticeSeqFourier_term a h hf t).norm).trans_eq ?_
  exact tsum_congr fun k ↦ by rw [norm_mul, norm_cexp_I_mul_ofReal_mul, mul_one]

/-- Continuity of `latticeSeqFourier a h f` on `ℝ` when `Summable (fun k ↦ ‖f k‖)`. -/
theorem continuous_latticeSeqFourier (a h : ℝ) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    Continuous (latticeSeqFourier a h f) := by
  rw [show latticeSeqFourier a h f = fun (t : ℝ) ↦
      ∑' k : ℤ, f k * Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) from
    funext (latticeSeqFourier_def a h f)]
  refine continuous_tsum (fun k ↦ by fun_prop) hf fun k t ↦ ?_
  rw [norm_mul, norm_cexp_I_mul_ofReal_mul, mul_one]

end Basic

/-! ### Orthogonality and Fourier inversion on `[-π / h, π / h]` -/

section OrthogonalityInversion

/-- Compact orthogonality of the shifted lattice exponentials `t ↦ exp (I * t * (a + k * h))`
on the interval `[-π / h, π / h]` for `0 < h`. -/
theorem intervalIntegral_cexp_I_mul_add_sub_mul_h (a : ℝ) {h : ℝ} (hh : 0 < h) (k j : ℤ) :
    ∫ t in (-Real.pi / h)..(Real.pi / h),
        Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * ((a + (j : ℝ) * h : ℝ) : ℂ)) =
      if k = j then (2 * Real.pi / h : ℂ) else 0 := by
  let c : ℂ := Complex.I * ((k - j : ℤ) : ℂ) * (h : ℂ)
  have hintegrand : ∀ t : ℝ,
      Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * ((a + (j : ℝ) * h : ℝ) : ℂ)) =
        Complex.exp (c * (t : ℂ)) := fun t ↦ by
    rw [← Complex.exp_add]
    congr 1
    simp only [c]
    push_cast
    ring
  simp_rw [hintegrand]
  split_ifs with hkj
  · subst hkj
    simp only [c, sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : c ≠ 0 := by
      simp [c, sub_eq_zero, hkj, hh.ne']
    rw [integral_exp_mul_complex hc]
    have htop : c * ((Real.pi / h : ℝ) : ℂ) =
        c * ((-Real.pi / h : ℝ) : ℂ) + ((k - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c]
      push_cast
      field_simp [hh.ne']
      ring
    rw [htop, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- Fourier inversion for `latticeSeqFourier a h f` as an interval integral on
`[-π / h, π / h]`, under `0 < h` and `Summable (fun k ↦ ‖f k‖)`. -/
theorem latticeSeqFourier_inversion (a : ℝ) {h : ℝ} (hh : 0 < h) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (j : ℤ) :
    (h / (2 * Real.pi) : ℂ) * ∫ t in (-Real.pi / h)..(Real.pi / h),
        latticeSeqFourier a h f t *
          Complex.exp (-Complex.I * (t : ℂ) * ((a + (j : ℝ) * h : ℝ) : ℂ)) =
      f j := by
  have hle : -Real.pi / h ≤ Real.pi / h :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hh.le
  let I : Set ℝ := Set.Ioc (-Real.pi / h) (Real.pi / h)
  let F : ℤ → ℝ → ℂ := fun k t ↦
    f k * (Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (t : ℂ) * ((a + (j : ℝ) * h : ℝ) : ℂ)))
  have hF_int : ∀ k : ℤ, Integrable (F k) (volume.restrict I) := fun k ↦
    (by fun_prop : Continuous (F k)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF_norm : ∀ k : ℤ, ∫ t in I, ‖F k t‖ = (2 * Real.pi / h) * ‖f k‖ := fun k ↦ by
    have hn : ∀ t : ℝ, ‖F k t‖ = ‖f k‖ := fun t ↦ by
      have h1 : Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ) +
          (-Complex.I * (t : ℂ) * ((a + (j : ℝ) * h : ℝ) : ℂ)) =
          Complex.I * ((t * ((k - j : ℤ) * h) : ℝ) : ℂ) := by
        push_cast; ring
      simp only [F, norm_mul, ← Complex.exp_add, h1, Complex.norm_exp_I_mul_ofReal, mul_one]
    simp_rw [hn, setIntegral_const, smul_eq_mul, I, Real.volume_real_Ioc_of_le hle]
    ring
  have hsum_norm : Summable fun k : ℤ ↦ ∫ t in I, ‖F k t‖ := by
    simp_rw [hF_norm]
    exact hf.mul_left _
  have hrewrite : ∀ t : ℝ,
      latticeSeqFourier a h f t *
          Complex.exp (-Complex.I * (t : ℂ) * ((a + (j : ℝ) * h : ℝ) : ℂ)) =
        ∑' k : ℤ, F k t := fun t ↦ by
    rw [latticeSeqFourier_def, ← tsum_mul_right]
    exact tsum_congr fun k ↦ mul_assoc _ _ _
  rw [intervalIntegral.integral_of_le hle]
  simp_rw [hrewrite]
  rw [← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  have hterm : ∀ k : ℤ, ∫ t in I, F k t =
      if k = j then f j * (2 * Real.pi / h : ℂ) else 0 := fun k ↦ by
    simp only [F]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
      intervalIntegral_cexp_I_mul_add_sub_mul_h a hh k j]
    split_ifs with hkj
    · subst hkj; rfl
    · simp
  simp_rw [hterm]
  rw [tsum_ite_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hpi, hh']

/-- Fourier inversion for `latticeSeqFourier a h f` as a set integral over
`Set.Icc (-π / h) (π / h)`, under `0 < h` and `Summable (fun k ↦ ‖f k‖)`. -/
theorem latticeSeqFourier_inversion_Icc (a : ℝ) {h : ℝ} (hh : 0 < h) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (j : ℤ) :
    (h / (2 * Real.pi) : ℂ) * ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h),
        latticeSeqFourier a h f t *
          Complex.exp (-Complex.I * (t : ℂ) * ((a + (j : ℝ) * h : ℝ) : ℂ)) =
      f j := by
  have hle : -Real.pi / h ≤ Real.pi / h :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hh.le
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact latticeSeqFourier_inversion a hh hf j

end OrthogonalityInversion

/-! ### Counting-measure `ℓ^p` spaces and `AddCircle` bridge -/

section CircleBridge

private theorem eLpNorm_count_eq_ofReal_tsum {E : Type*} [NormedAddCommGroup E] {f : ℤ → E}
    {p : ℝ} (hp : 0 < p) (hf : Summable fun k : ℤ ↦ ‖f k‖ ^ p) :
    eLpNorm f (ENNReal.ofReal p) Measure.count =
      ENNReal.ofReal ((∑' k : ℤ, ‖f k‖ ^ p) ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_count_eq_tsum hp0 ENNReal.ofReal_ne_top f,
    ENNReal.toReal_ofReal hp.le, TauCeti.tsum_eNorm_rpow_eq_ofReal hp.le hf,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]

/-- On `(ℤ, Measure.count)`, every `L^p` function for `1 ≤ p ≤ 2` belongs to `L²`. -/
theorem memLp_two_of_memLp_of_one_le_of_le_two {E : Type*} [NormedAddCommGroup E]
    {f : ℤ → E} {p : ℝ≥0∞} (_hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hf : MemLp f p Measure.count) :
    MemLp f 2 Measure.count :=
  (memLp_count_iff_memℓp ENNReal.ofNat_ne_top).mpr
    (((memLp_count_iff_memℓp
      (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp₂)).mp hf).of_exponent_ge hp₂)

/-- The unitary linear isometric equivalence
`Lp ℂ 2 (Measure.count : Measure ℤ) ≃ₗᵢ[ℂ] Lp ℂ 2 haarAddCircle` on `AddCircle (2 * π / h)`
induced by `fourierBasis`. -/
def seqCircleL2Equiv {h : ℝ} (hh : 0 < h) :
    Lp ℂ 2 (Measure.count : Measure ℤ) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi / h) ⟨div_pos Real.two_pi_pos hh⟩) :=
  (L2.countHilbertBasis ℂ ℤ).repr.trans
    ((@AddCircle.fourierBasis (2 * Real.pi / h) ⟨div_pos Real.two_pi_pos hh⟩).repr.symm)

/-- The `fourierBasis` coordinates of `seqCircleL2Equiv hh u` equal `u`. -/
@[simp]
theorem fourierBasis_repr_seqCircleL2Equiv {h : ℝ} (hh : 0 < h)
    (u : Lp ℂ 2 (Measure.count : Measure ℤ)) (k : ℤ) :
    (@AddCircle.fourierBasis (2 * Real.pi / h) ⟨div_pos Real.two_pi_pos hh⟩).repr
        (seqCircleL2Equiv hh u) k =
      u k := by
  simp [seqCircleL2Equiv, L2.countHilbertBasis_repr_apply]

/-- Convert an integral with respect to the normalized Haar probability measure on
`AddCircle (2 * π / h)` into `(h / (2 * π)) • ∫ t in Set.Icc (-π / h) (π / h), ...`. -/
theorem integral_haarAddCircle_eq_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (g : AddCircle (2 * Real.pi / h) → E) :
    ∫ x : AddCircle (2 * Real.pi / h), g x
        ∂(@AddCircle.haarAddCircle (2 * Real.pi / h) ⟨div_pos Real.two_pi_pos hh⟩) =
      (h / (2 * Real.pi)) •
        ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h), g (t : AddCircle (2 * Real.pi / h)) := by
  have hT : Fact (0 < 2 * Real.pi / h) := ⟨div_pos Real.two_pi_pos hh⟩
  have hle : -Real.pi / h ≤ Real.pi / h :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hh.le
  have hadd : -Real.pi / h + 2 * Real.pi / h = Real.pi / h := by ring
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi / h) (-Real.pi / h) g,
    hadd, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc, inv_div]

private noncomputable def seqCircleContinuousMap (h : ℝ) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) : C(AddCircle (2 * Real.pi / h), ℂ) where
  toFun x := ∑' k : ℤ, f k * @AddCircle.fourier (2 * Real.pi / h) k x
  continuous_toFun := by
    refine continuous_tsum (fun k ↦ by fun_prop) hf fun k x ↦ ?_
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]

private theorem seqCircleContinuousMap_coe {h : ℝ} (hh : 0 < h) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (t : ℝ) :
    seqCircleContinuousMap h hf (t : AddCircle (2 * Real.pi / h)) =
      latticeSeqFourier 0 h f t := by
  simp only [seqCircleContinuousMap, ContinuousMap.coe_mk, latticeSeqFourier_def, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [AddCircle.fourier_coe_apply]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  push_cast
  field_simp [hpi, hh']

private theorem seqCircleL2Equiv_eq_toLp_of_summable {h : ℝ} (hh : 0 < h)
    [hT : Fact (0 < 2 * Real.pi / h)] {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖)
    (hf₂ : MemLp f 2 Measure.count :=
      memLp_two_of_memLp_of_one_le_of_le_two le_rfl one_le_two
        ((memLp_count_iff_memℓp ENNReal.one_ne_top).mpr (by simpa [Memℓp] using hf))) :
    seqCircleL2Equiv hh (hf₂.toLp f) =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) ℂ
        (seqCircleContinuousMap h hf) := by
  refine (@AddCircle.fourierBasis (2 * Real.pi / h) hT).repr.injective ?_
  refine lp.ext (funext fun k ↦ ?_)
  rw [fourierBasis_repr_seqCircleL2Equiv, AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp]
  have hL : (hf₂.toLp f : ℤ → ℂ) k = f k := Measure.ae_count_iff.mp hf₂.coeFn_toLp k
  rw [hL]
  have hcoeff : AddCircle.fourierCoeff (seqCircleContinuousMap h hf) = f := by
    have heq : (seqCircleContinuousMap h hf : AddCircle (2 * Real.pi / h) → ℂ) =
        fun x ↦ ∑' j : ℤ, @AddCircle.fourier (2 * Real.pi / h) j x • f j := by
      funext x
      simp only [seqCircleContinuousMap, ContinuousMap.coe_mk, smul_eq_mul, mul_comm]
    rw [heq]
    exact AddCircle.fourierCoeff_tsum_fourier_smul hf
  exact (congrFun hcoeff k).symm

private theorem coeFn_seqCircleL2Equiv_of_summable {h : ℝ} (hh : 0 < h)
    [hT : Fact (0 < 2 * Real.pi / h)] {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖)
    (hf₂ : MemLp f 2 Measure.count :=
      memLp_two_of_memLp_of_one_le_of_le_two le_rfl one_le_two
        ((memLp_count_iff_memℓp ENNReal.one_ne_top).mpr (by simpa [Memℓp] using hf))) :
    (seqCircleL2Equiv hh (hf₂.toLp f) : AddCircle (2 * Real.pi / h) → ℂ)
        =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi / h) hT]
      seqCircleContinuousMap h hf := by
  rw [seqCircleL2Equiv_eq_toLp_of_summable hh hf hf₂]
  exact ContinuousMap.coeFn_toLp (@AddCircle.haarAddCircle (2 * Real.pi / h) hT)
    (seqCircleContinuousMap h hf)

/-- **Hausdorff–Young inequality on `ℓ^p(ℤ)` for `1 ≤ p ≤ 2`:** by Riesz–Thorin interpolation
between `ℓ¹(ℤ) → L^∞` and the `ℓ²(ℤ) ≃ L²(AddCircle (2 * π / h))` Plancherel isometry,
`eLpNorm (seqCircleL2Equiv hh (hf₂.toLp f)) p.conjExponent haarAddCircle ≤
eLpNorm f p Measure.count`. -/
theorem eLpNorm_seqCircleL2Equiv_le {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {f : ℤ → ℂ} (hf : MemLp f p Measure.count) :
    eLpNorm (seqCircleL2Equiv hh ((memLp_two_of_memLp_of_one_le_of_le_two hp₁ hp₂ hf).toLp f))
        p.conjExponent
        (@AddCircle.haarAddCircle (2 * Real.pi / h) ⟨div_pos Real.two_pi_pos hh⟩) ≤
      eLpNorm f p Measure.count := by
  have hT : Fact (0 < 2 * Real.pi / h) := ⟨div_pos Real.two_pi_pos hh⟩
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  have hq₂ : 2 ≤ p.conjExponent := by
    rw [ENNReal.conjExponent]
    have hsub : p - 1 ≤ 1 := tsub_le_iff_left.mpr (by rwa [one_add_one_eq_two])
    have hinv : (1 : ℝ≥0∞) ≤ (p - 1)⁻¹ := by simpa using ENNReal.inv_le_inv.mpr hsub
    rw [← one_add_one_eq_two]
    exact add_le_add le_rfl hinv
  let T : Lp ℂ 2 (Measure.count : Measure ℤ) →L[ℂ]
      Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) :=
    (seqCircleL2Equiv hh).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ : ‖T‖ ≤ (1 : ℝ≥0) := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    simp [T]
  have h₀ : ∀ u : Lp ℂ 2 (Measure.count : Measure ℤ), Integrable u Measure.count →
      eLpNorm (T u) ∞ (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) ≤
        (1 : ℝ≥0) * eLpNorm u 1 Measure.count := by
    intro u hu
    have hu₁ : Summable fun k : ℤ ↦ ‖u k‖ := by
      have hm := (memLp_count_iff_memℓp ENNReal.one_ne_top).mp (memLp_one_iff_integrable.mpr hu)
      simpa [Memℓp] using hm
    have hu₂ : MemLp (⇑u) 2 Measure.count := (Lp.memLp u).ae_eq (EventuallyEq.of_eq rfl)
    have htoLp : hu₂.toLp ⇑u = u := Lp.ext hu₂.coeFn_toLp
    have hae : (T u : AddCircle (2 * Real.pi / h) → ℂ) =ᵐ[@AddCircle.haarAddCircle _ hT]
        seqCircleContinuousMap h hu₁ := by
      simpa [T, htoLp] using coeFn_seqCircleL2Equiv_of_summable hh hu₁ hu₂
    rw [ENNReal.coe_one, one_mul, eLpNorm_congr_ae hae,
      eLpNorm_exponent_top (seqCircleContinuousMap h hu₁).continuous.aestronglyMeasurable,
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
      eLpNorm_count_eq_ofReal_tsum zero_lt_one (by simpa using hu₁)]
    simp only [Real.rpow_one, one_div, inv_one]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ‖seqCircleContinuousMap h hu₁ x‖
        ≤ ∑' k : ℤ, ‖u k * @AddCircle.fourier (2 * Real.pi / h) k x‖ :=
          norm_tsum_le_tsum_norm (by
            simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe] using hu₁)
      _ = ∑' k : ℤ, ‖u k‖ :=
          tsum_congr fun k ↦ by rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  let hf₂ := memLp_two_of_memLp_of_one_le_of_le_two hp₁ hp₂ hf
  let g := hf₂.toLp f
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (p := p) T h₀ h₁ hq₂ g
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at hRT
  change eLpNorm (T g) p.conjExponent (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) ≤
    eLpNorm f p Measure.count
  exact hRT.trans_eq (eLpNorm_congr_ae hf₂.coeFn_toLp)

end CircleBridge

/-! ### Plancherel and Hausdorff–Young theorems for `latticeSeqFourier` -/

section PlancherelAndHausdorffYoung

private theorem summable_norm_rpow_of_summable_norm {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) {p : ℝ} (hp : 1 ≤ p) :
    Summable fun k : ℤ ↦ ‖f k‖ ^ p := by
  have hm1 : Memℓp f 1 := by simpa [Memℓp] using hf
  have hmp : Memℓp f (ENNReal.ofReal p) :=
    hm1.of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hpos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
    exact zero_lt_one.trans_le hp
  simpa [ENNReal.toReal_ofReal (zero_le_one.trans hp)] using hmp.summable hpos

private theorem ofReal_conjExponent_eq {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q := by
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.mpr (by
      rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one])
  exact ENNReal.HolderConjugate.conjExponent_eq

/-- **Plancherel identity** for `latticeSeqFourier a h f` over `Set.Icc (-π / h) (π / h)`:
`(h / (2 * π)) * ∫ t in Set.Icc (-π / h) (π / h), ‖latticeSeqFourier a h f t‖ ^ 2 =
∑' k : ℤ, ‖f k‖ ^ 2`. -/
theorem tsum_norm_sq_eq_latticeSeqFourier_integral (a : ℝ) {h : ℝ} (hh : 0 < h)
    {f : ℤ → ℂ} (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    (h / (2 * Real.pi)) *
        ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ 2 =
      ∑' k : ℤ, ‖f k‖ ^ 2 := by
  have hT : Fact (0 < 2 * Real.pi / h) := ⟨div_pos Real.two_pi_pos hh⟩
  have hf1 : MemLp f 1 Measure.count :=
    (memLp_count_iff_memℓp ENNReal.one_ne_top).mpr (by simpa [Memℓp] using hf)
  have hf2 : MemLp f 2 Measure.count := memLp_two_of_memLp_of_one_le_of_le_two le_rfl one_le_two hf1
  let F := seqCircleContinuousMap h hf
  have heq_toLp : seqCircleL2Equiv hh (hf2.toLp f) =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) ℂ F :=
    seqCircleL2Equiv_eq_toLp_of_summable hh hf hf2
  have hnorm_sq : ‖seqCircleL2Equiv hh (hf2.toLp f)‖ ^ 2 = ‖hf2.toLp f‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  have hL : ‖seqCircleL2Equiv hh (hf2.toLp f)‖ ^ 2 =
      (h / (2 * Real.pi)) *
        ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ 2 := by
    rw [heq_toLp, Lp.norm_def]
    have hcongr : eLpNorm
        (ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) ℂ F :
          AddCircle (2 * Real.pi / h) → ℂ)
        2 (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) =
        eLpNorm F 2 (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) :=
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (@AddCircle.haarAddCircle _ hT) F)
    rw [hcongr, (F.memLp (@AddCircle.haarAddCircle (2 * Real.pi / h) hT)
        ℂ).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_two,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ two_ne_zero,
      Real.rpow_one]
    simp_rw [Real.rpow_two]
    rw [integral_haarAddCircle_eq_Icc hh (fun x ↦ ‖F x‖ ^ 2), smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [seqCircleContinuousMap_coe hh, (norm_latticeSeqFourier_shift_eq a h f t).symm]
  have hR : ‖hf2.toLp f‖ ^ 2 = ∑' k : ℤ, ‖f k‖ ^ 2 := by
    have hsum2 : Summable fun k : ℤ ↦ ‖f k‖ ^ (2 : ℝ) :=
      summable_norm_rpow_of_summable_norm hf one_le_two
    rw [Lp.norm_def, eLpNorm_congr_ae hf2.coeFn_toLp,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      eLpNorm_count_eq_ofReal_tsum two_pos hsum2, ENNReal.toReal_ofReal (by positivity),
      ← Real.rpow_two, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel two_ne_zero, Real.rpow_one]
    exact tsum_congr fun k ↦ Real.rpow_two ‖f k‖
  rw [← hL, ← hR, hnorm_sq]

/-- **Plancherel identity** for `latticeSeqFourier a h f` as an interval integral on
`[-π / h, π / h]`. -/
theorem tsum_norm_sq_eq_latticeSeqFourier_intervalIntegral (a : ℝ) {h : ℝ} (hh : 0 < h)
    {f : ℤ → ℂ} (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    (h / (2 * Real.pi)) *
        ∫ t in (-Real.pi / h)..(Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ 2 =
      ∑' k : ℤ, ‖f k‖ ^ 2 := by
  have hle : -Real.pi / h ≤ Real.pi / h :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hh.le
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  exact tsum_norm_sq_eq_latticeSeqFourier_integral a hh hf

/-- **Hausdorff–Young inequality** (`1 / q`, `1 / p` norm-power form) for `latticeSeqFourier a h f`
over `Set.Icc (-π / h) (π / h)`, for Hölder conjugate exponents `1 < p ≤ 2` and `q = p / (p - 1)`.
-/
theorem hausdorffYoung_latticeSeqFourier_rpow (a : ℝ) {h : ℝ} (hh : 0 < h) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2) {f : ℤ → ℂ} (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    ((h / (2 * Real.pi)) *
        ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ q) ^ (1 / q) ≤
      (∑' k : ℤ, ‖f k‖ ^ p) ^ (1 / p) := by
  have hT : Fact (0 < 2 * Real.pi / h) := ⟨div_pos Real.two_pi_pos hh⟩
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp2_enn : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  have hsum_p : Summable fun k : ℤ ↦ ‖f k‖ ^ p :=
    summable_norm_rpow_of_summable_norm hf hpq.lt.le
  have hfp : MemLp f (ENNReal.ofReal p) Measure.count :=
    (memLp_count_iff_memℓp ENNReal.ofReal_ne_top).mpr
      ((memℓp_gen_iff (by simpa [ENNReal.toReal_ofReal hpq.pos.le] using hpq.pos)).mpr
        (by simpa [ENNReal.toReal_ofReal hpq.pos.le] using hsum_p))
  have hhy := eLpNorm_seqCircleL2Equiv_le hh hp1_enn hp2_enn hfp
  rw [ofReal_conjExponent_eq hpq] at hhy
  have hf2 := memLp_two_of_memLp_of_one_le_of_le_two hp1_enn hp2_enn hfp
  let F := seqCircleContinuousMap h hf
  have hcongr_lhs : eLpNorm (seqCircleL2Equiv hh (hf2.toLp f)) (ENNReal.ofReal q)
      (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) =
      eLpNorm F (ENNReal.ofReal q) (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) :=
    eLpNorm_congr_ae (coeFn_seqCircleL2Equiv_of_summable hh hf hf2)
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  rw [hcongr_lhs,
    (F.memLp (@AddCircle.haarAddCircle (2 * Real.pi / h) hT) ℂ).eLpNorm_eq_integral_rpow_norm
      hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpq.symm.pos.le, ← one_div,
    integral_haarAddCircle_eq_Icc hh (fun x ↦ ‖F x‖ ^ q), smul_eq_mul,
    eLpNorm_count_eq_ofReal_tsum hpq.pos hsum_p] at hhy
  have hI_eq : ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h),
        ‖F (t : AddCircle (2 * Real.pi / h))‖ ^ q =
      ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ q := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [seqCircleContinuousMap_coe hh, (norm_latticeSeqFourier_shift_eq a h f t).symm]
  rw [hI_eq] at hhy
  have hR_nn : 0 ≤ (∑' k : ℤ, ‖f k‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).mp hhy

/-- **Hausdorff–Young inequality** for `latticeSeqFourier a h f` over `Set.Icc (-π / h) (π / h)`:
for Hölder conjugate exponents `1 < p ≤ 2` and `q = p / (p - 1)`,
`(h / (2 * π)) * ∫ t in Set.Icc (-π / h) (π / h), ‖latticeSeqFourier a h f t‖ ^ q ≤
(∑' k : ℤ, ‖f k‖ ^ p) ^ (q / p)`. -/
theorem hausdorffYoung_latticeSeqFourier (a : ℝ) {h : ℝ} (hh : 0 < h) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2) {f : ℤ → ℂ} (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    (h / (2 * Real.pi)) *
        ∫ t in Set.Icc (-Real.pi / h) (Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ q ≤
      (∑' k : ℤ, ‖f k‖ ^ p) ^ (q / p) := by
  have hbase := hausdorffYoung_latticeSeqFourier_rpow a hh hpq hp₂ hf
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _) hbase hpq.symm.pos.le
  rw [← Real.rpow_mul (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_eq_div] at hpow
  exact hpow

/-- **Hausdorff–Young inequality** (`1 / q`, `1 / p` norm-power form) for `latticeSeqFourier a h f`
as an interval integral on `[-π / h, π / h]`. -/
theorem hausdorffYoung_latticeSeqFourier_rpow_intervalIntegral (a : ℝ) {h : ℝ} (hh : 0 < h)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    ((h / (2 * Real.pi)) *
        ∫ t in (-Real.pi / h)..(Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ q) ^ (1 / q) ≤
      (∑' k : ℤ, ‖f k‖ ^ p) ^ (1 / p) := by
  have hle : -Real.pi / h ≤ Real.pi / h :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hh.le
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  exact hausdorffYoung_latticeSeqFourier_rpow a hh hpq hp₂ hf

/-- **Hausdorff–Young inequality** for `latticeSeqFourier a h f` as an interval integral on
`[-π / h, π / h]`. -/
theorem hausdorffYoung_latticeSeqFourier_intervalIntegral (a : ℝ) {h : ℝ} (hh : 0 < h)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2) {f : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    (h / (2 * Real.pi)) *
        ∫ t in (-Real.pi / h)..(Real.pi / h), ‖latticeSeqFourier a h f t‖ ^ q ≤
      (∑' k : ℤ, ‖f k‖ ^ p) ^ (q / p) := by
  have hle : -Real.pi / h ≤ Real.pi / h :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hh.le
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  exact hausdorffYoung_latticeSeqFourier a hh hpq hp₂ hf

end PlancherelAndHausdorffYoung

/-! ### Non-vacuity and sharpness witness on `ℤ` -/

section Witness

/-- Concrete two-point witness `f = 1_{0, 1}` on `ℤ` with offset `a = 0` and step `h = 1`:
`latticeSeqFourier 0 1 f t = 1 + exp (I * t)`, which is nonzero (`= 2` at `t = 0`), satisfies exact
Plancherel equality `(1 / (2 * π)) * ∫_{-π}^{π} ‖1 + e^{it}‖² dt = 2 = ∑' k, ‖f k‖²`, and
satisfies strict Hausdorff–Young at conjugate exponents `(p, q) = (4 / 3, 4)` with LHS `6` and
RHS `8`. -/
private theorem exists_twoPoint_latticeSeqFourier_witness :
    ∃ f : ℤ → ℂ,
      (Summable fun k : ℤ ↦ ‖f k‖) ∧
      latticeSeqFourier 0 1 f 0 = 2 ∧
      (1 / (2 * Real.pi)) * ∫ t in Set.Icc (-Real.pi) Real.pi,
          ‖latticeSeqFourier 0 1 f t‖ ^ 2 = 2 ∧
      ∑' k : ℤ, ‖f k‖ ^ 2 = 2 ∧
      (1 / (2 * Real.pi)) * ∫ t in Set.Icc (-Real.pi) Real.pi,
          ‖latticeSeqFourier 0 1 f t‖ ^ (4 : ℝ) = 6 ∧
      (∑' k : ℤ, ‖f k‖ ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3 : ℝ)) = 8 := by
  classical
  let f : ℤ → ℂ := fun k ↦ if k = 0 ∨ k = 1 then 1 else 0
  have hsupp : ∀ k : ℤ, k ∉ ({0, 1} : Finset ℤ) → f k = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [f, hk.1, hk.2]
  have hsum_norm : Summable fun k : ℤ ↦ ‖f k‖ :=
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun k hk ↦ by simp [hsupp k hk]
  have hval : ∀ t : ℝ, latticeSeqFourier 0 1 f t = 1 + Complex.exp (Complex.I * (t : ℂ)) := by
    intro t
    rw [latticeSeqFourier_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      simp [f]
    · intro k hk
      simp [hsupp k hk]
  have hnorm_sq : ∀ t : ℝ, ‖latticeSeqFourier 0 1 f t‖ ^ 2 = 2 + 2 * Real.cos t := by
    intro t
    rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp : Complex.exp (Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, zero_add]
    linarith [Real.cos_sq_add_sin_sq t]
  have hnorm_four : ∀ t : ℝ,
      ‖latticeSeqFourier 0 1 f t‖ ^ (4 : ℝ) =
        4 + 8 * Real.cos t + 4 * Real.cos t ^ 2 := fun t ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hnorm_sq t]
    ring
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hint_cos : ∫ t in (-Real.pi)..Real.pi, Real.cos t = 0 := by simp
  have hint_cos_sq : ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ 2 = Real.pi := by
    simp only [integral_cos_sq, Real.sin_neg, Real.sin_pi]
    ring
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint2 : ∫ t in Set.Icc (-Real.pi) Real.pi, ‖latticeSeqFourier 0 1 f t‖ ^ 2 =
      4 * Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_pi]
    simp_rw [hnorm_sq]
    rw [intervalIntegral.integral_add (intervalIntegrable_const)
        (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_cos]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  have hint4 : ∫ t in Set.Icc (-Real.pi) Real.pi, ‖latticeSeqFourier 0 1 f t‖ ^ (4 : ℝ) =
      12 * Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_pi]
    simp_rw [hnorm_four]
    have hc1 : IntervalIntegrable (fun t ↦ (4 : ℝ) + 8 * Real.cos t) volume (-Real.pi) Real.pi :=
      intervalIntegrable_const.add ((Real.continuous_cos.intervalIntegrable _ _).const_mul 8)
    have hc2 : IntervalIntegrable (fun t ↦ 4 * Real.cos t ^ 2) volume (-Real.pi) Real.pi :=
      ((Real.continuous_cos.pow 2).intervalIntegrable _ _).const_mul 4
    rw [intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_add intervalIntegrable_const
        ((Real.continuous_cos.intervalIntegrable _ _).const_mul 8),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_cos,
      intervalIntegral.integral_const_mul, hint_cos_sq]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  refine ⟨f, hsum_norm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval 0]
    norm_num
  · rw [hint2]
    field_simp [hpi_ne]
    norm_num
  · rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun k hk ↦ by simp [hsupp k hk],
      Finset.sum_pair (by norm_num)]
    simp [f]
    norm_num
  · rw [hint4]
    field_simp [hpi_ne]
    norm_num
  · rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun k hk ↦ by
        simp [hsupp k hk, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)],
      Finset.sum_pair (by norm_num)]
    have hp_val : ‖f 0‖ ^ (4 / 3 : ℝ) + ‖f 1‖ ^ (4 / 3 : ℝ) = (2 : ℝ) := by
      simp [f]
      norm_num
    rw [hp_val, show (4 : ℝ) / (4 / 3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

end Witness

end PaperLib.MeasureTheory
