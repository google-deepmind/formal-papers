module

public import PaperLib.Analysis.Complex.DiskSpace.DiskBMO
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Planar Harmonic Mappings: Stretch Moduli, Decomposition, Schlicht Disks, and Bloch Bounds

This module develops the core local and geometric API for planar harmonic mappings `f : ℂ → ℂ`
on top of `Mathlib`'s harmonic-function theory (`InnerProductSpace.HarmonicAt`,
`InnerProductSpace.HarmonicOnNhd`) and scalar Wirtinger calculus
(`Complex.planarWirtingerDeriv`, `Complex.planarWirtingerDerivBar`, `Complex.complexJacobian`).

## Main declarations

* `Complex.maxDirectionalStretch`, `Complex.minDirectionalStretch`: maximal and minimal directional
  stretch moduli $\Lambda_f(z) = |\partial_z f(z)| + |\partial_{\bar z} f(z)|$ and
  $\lambda_f(z) = \big||\partial_z f(z)| - |\partial_{\bar z} f(z)|\big|$, together with their
  angular and unit-sphere extremal characterizations, pointwise lower stretch bound, and
  evaluations on canonical decompositions $h + \overline{g}$.
* `Complex.harmonicOnNhd_add_conj_of_analyticOnNhd`,
  `Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball`,
  `Complex.eqOn_of_add_conj_eqOn_ball`: canonical decomposition $f = h + \overline{g}$ of a
  complex-valued harmonic mapping on an open ball with normalization $g(c) = 0$ and uniqueness on
  balls.
* `Complex.IsSensePreservingOn`, `Complex.complexJacobian_pos_iff_norm_lt`,
  `Complex.isSensePreservingOn_iff_complexJacobian_pos`,
  `Complex.isSensePreservingOn_add_conj_iff`,
  `Complex.exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero`: sense-preserving harmonic
  mappings and local univalence at points of nonvanishing complex Jacobian.
* `Complex.IsSchlichtDisk`, `Complex.HasSchlichtDisk`: schlicht disks in the image of the unit ball
  `Metric.ball (0 : ℂ) 1` together with congruence, inclusion, and positive/negative witnesses.
* `Complex.IsBlochBoundedBy`: explicit-bound Bloch predicate factored onto
  `Complex.eBlochSeminorm`, `Complex.SatisfiesBlochBound`, and `Complex.blochSeminorm` from
  `PaperLib.Analysis.Complex.DiskSpace.DiskBMO`, with derivative estimates on the unit disk and
  on `Metric.closedBall (0 : ℂ) (1 / 2)`.

## References

* Rahim Kargar, Hesam Mahzoon, *Notes on the starlike log--harmonic mappings of order alpha*,
  arXiv:1711.00896 (2017) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Directional stretch moduli and decomposed Wirtinger formulas -/

section DirectionalStretch

/-- The maximal directional stretch modulus
$\Lambda_f(z) = |\partial_z f(z)| + |\partial_{\bar z} f(z)|$ of `f : ℂ → ℂ` at `z`. -/
@[expose] noncomputable def maxDirectionalStretch (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖

/-- Function-level unfolding of `Complex.maxDirectionalStretch`. -/
lemma maxDirectionalStretch_def (f : ℂ → ℂ) :
    maxDirectionalStretch f =
      fun z ↦ ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := rfl

/-- Pointwise evaluation of `Complex.maxDirectionalStretch`. -/
@[simp, grind =]
lemma maxDirectionalStretch_apply (f : ℂ → ℂ) (z : ℂ) :
    maxDirectionalStretch f z =
      ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := rfl

/-- The maximal directional stretch modulus is nonnegative. -/
lemma maxDirectionalStretch_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ maxDirectionalStretch f z := by
  rw [maxDirectionalStretch_apply]
  positivity

/-- The minimal directional stretch modulus
$\lambda_f(z) = \big||\partial_z f(z)| - |\partial_{\bar z} f(z)|\big|$ of `f : ℂ → ℂ` at `z`. -/
@[expose] noncomputable def minDirectionalStretch (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  |‖planarWirtingerDeriv f z‖ - ‖planarWirtingerDerivBar f z‖|

/-- Function-level unfolding of `Complex.minDirectionalStretch`. -/
lemma minDirectionalStretch_def (f : ℂ → ℂ) :
    minDirectionalStretch f =
      fun z ↦ |‖planarWirtingerDeriv f z‖ - ‖planarWirtingerDerivBar f z‖| := rfl

/-- Pointwise evaluation of `Complex.minDirectionalStretch`. -/
@[simp, grind =]
lemma minDirectionalStretch_apply (f : ℂ → ℂ) (z : ℂ) :
    minDirectionalStretch f z =
      |‖planarWirtingerDeriv f z‖ - ‖planarWirtingerDerivBar f z‖| := rfl

/-- The minimal directional stretch modulus is nonnegative. -/
lemma minDirectionalStretch_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ minDirectionalStretch f z :=
  abs_nonneg _

private lemma norm_exp_neg_two_I_mul (θ : ℝ) :
    ‖Complex.exp (-2 * I * (θ : ℂ))‖ = 1 := by
  have harg : -2 * I * (θ : ℂ) = (((-2 * θ : ℝ) : ℂ) * I) := by push_cast; ring
  rw [harg, norm_exp_ofReal_mul_I]

private lemma exists_mem_Icc_two_pi_exp_neg_two_I_eq (φ : ℝ) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * π), Complex.exp (-2 * I * (θ : ℂ)) = Complex.exp ((φ : ℂ) * I) := by
  let θ := toIcoMod Real.two_pi_pos 0 (-(φ / 2))
  let k : ℤ := -toIcoDiv Real.two_pi_pos 0 (-(φ / 2))
  have hθ_mem : θ ∈ Ico (0 : ℝ) (2 * π) := by
    simpa [θ, zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 (-(φ / 2))
  refine ⟨θ, Ico_subset_Icc_self hθ_mem, ?_⟩
  have hk : θ - -(φ / 2) = (k : ℝ) * (2 * π) := by
    simpa [θ, k, zsmul_eq_mul] using toIcoMod_sub_self Real.two_pi_pos 0 (-(φ / 2))
  have hlin : -2 * θ = φ + ((-2 * k : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linarith
  have harg : -2 * I * (θ : ℂ) = (φ : ℂ) * I + ((-2 * k : ℤ) : ℂ) * (2 * π * I) := by
    have hc : ((-2 * θ : ℝ) : ℂ) = (φ : ℂ) + ((-2 * k : ℤ) : ℂ) * (2 * π) := by
      exact_mod_cast hlin
    calc
      -2 * I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * I := by push_cast; ring
      _ = ((φ : ℂ) + ((-2 * k : ℤ) : ℂ) * (2 * π)) * I := by rw [hc]
      _ = (φ : ℂ) * I + ((-2 * k : ℤ) : ℂ) * (2 * π * I) := by ring
  rw [harg, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma exists_mem_Icc_two_pi_norm_add_eq_add (a b : ℂ) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * π), ‖a + Complex.exp (-2 * I * (θ : ℂ)) * b‖ = ‖a‖ + ‖b‖ := by
  obtain ⟨θ, hθ, hexp⟩ := exists_mem_Icc_two_pi_exp_neg_two_I_eq (arg a - arg b)
  refine ⟨θ, hθ, ?_⟩
  rw [hexp]
  have hb : Complex.exp (((arg a - arg b : ℝ) : ℂ) * I) * b =
      (‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I) := by
    calc
      Complex.exp (((arg a - arg b : ℝ) : ℂ) * I) * b
          = Complex.exp (((arg a - arg b : ℝ) : ℂ) * I) *
              ((‖b‖ : ℂ) * Complex.exp ((arg b : ℂ) * I)) := by rw [norm_mul_exp_arg_mul_I]
      _ = (‖b‖ : ℂ) * (Complex.exp (((arg a - arg b : ℝ) : ℂ) * I) *
              Complex.exp ((arg b : ℂ) * I)) := by ring
      _ = (‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
  rw [hb]
  calc
    ‖a + (‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I)‖
        = ‖(‖a‖ : ℂ) * Complex.exp ((arg a : ℂ) * I) +
            (‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I)‖ := by rw [norm_mul_exp_arg_mul_I]
    _ = ‖((‖a‖ + ‖b‖ : ℝ) : ℂ) * Complex.exp ((arg a : ℂ) * I)‖ := by
          rw [← add_mul, ofReal_add]
    _ = ‖a‖ + ‖b‖ := by
          rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by positivity)]

private lemma exists_mem_Icc_two_pi_norm_add_eq_abs_sub (a b : ℂ) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * π), ‖a + Complex.exp (-2 * I * (θ : ℂ)) * b‖ = |‖a‖ - ‖b‖| := by
  obtain ⟨θ, hθ, hexp⟩ := exists_mem_Icc_two_pi_exp_neg_two_I_eq (arg a - arg b + π)
  refine ⟨θ, hθ, ?_⟩
  rw [hexp]
  have hb : Complex.exp (((arg a - arg b + π : ℝ) : ℂ) * I) * b =
      -((‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I)) := by
    calc
      Complex.exp (((arg a - arg b + π : ℝ) : ℂ) * I) * b
          = Complex.exp (((arg a - arg b + π : ℝ) : ℂ) * I) *
              ((‖b‖ : ℂ) * Complex.exp ((arg b : ℂ) * I)) := by rw [norm_mul_exp_arg_mul_I]
      _ = (‖b‖ : ℂ) * (Complex.exp (((arg a - arg b + π : ℝ) : ℂ) * I) *
              Complex.exp ((arg b : ℂ) * I)) := by ring
      _ = (‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I + (π : ℂ) * I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = -((‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I)) := by
            rw [Complex.exp_add, exp_pi_mul_I]
            ring
  rw [hb, ← sub_eq_add_neg]
  calc
    ‖a - (‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I)‖
        = ‖(‖a‖ : ℂ) * Complex.exp ((arg a : ℂ) * I) -
            (‖b‖ : ℂ) * Complex.exp ((arg a : ℂ) * I)‖ := by rw [norm_mul_exp_arg_mul_I]
    _ = ‖((‖a‖ - ‖b‖ : ℝ) : ℂ) * Complex.exp ((arg a : ℂ) * I)‖ := by
          rw [← sub_mul, ofReal_sub]
    _ = |‖a‖ - ‖b‖| := by
          rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_fderiv_exp_I_eq (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) :
    ‖fderiv ℝ f z (Complex.exp ((θ : ℂ) * I))‖ =
      ‖planarWirtingerDeriv f z +
        Complex.exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar f z‖ := by
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  have hconj : conj (Complex.exp ((θ : ℂ) * I)) = Complex.exp (-((θ : ℂ) * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have hfac : planarWirtingerDeriv f z * Complex.exp ((θ : ℂ) * I) +
      planarWirtingerDerivBar f z * conj (Complex.exp ((θ : ℂ) * I)) =
      Complex.exp ((θ : ℂ) * I) *
        (planarWirtingerDeriv f z +
          Complex.exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar f z) := by
    rw [hconj, mul_add, ← mul_assoc, ← Complex.exp_add]
    have hsum : (θ : ℂ) * I + -2 * I * (θ : ℂ) = -((θ : ℂ) * I) := by ring
    rw [hsum]
    ring
  rw [hfac, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- Angular maximization characterization of `maxDirectionalStretch`:
$\Lambda_f(z)$ is the maximum of $|\partial_z f(z) + e^{-2i\theta}\partial_{\bar z} f(z)|$ over
$\theta \in [0, 2\pi]$. -/
theorem isGreatest_norm_add_exp_mul_planarWirtingerDerivBar (f : ℂ → ℂ) (z : ℂ) :
    IsGreatest
      ((fun θ : ℝ ↦
        ‖planarWirtingerDeriv f z +
          Complex.exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar f z‖) '' Icc 0 (2 * π))
      (maxDirectionalStretch f z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ, hval⟩ := exists_mem_Icc_two_pi_norm_add_eq_add
      (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z)
    exact ⟨θ, hθ, hval⟩
  · rintro _ ⟨θ, _, rfl⟩
    rw [maxDirectionalStretch_apply]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_exp_neg_two_I_mul, one_mul]

/-- Unit-sphere maximization characterization of `maxDirectionalStretch`:
$\Lambda_f(z) = \max_{|\xi| = 1} |Df(z)(\xi)|$. -/
theorem isGreatest_norm_fderiv_sphere_one (f : ℂ → ℂ) (z : ℂ) :
    IsGreatest ((fun ξ : ℂ ↦ ‖fderiv ℝ f z ξ‖) '' sphere (0 : ℂ) 1)
      (maxDirectionalStretch f z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, _, hval⟩ := exists_mem_Icc_two_pi_norm_add_eq_add
      (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z)
    refine ⟨Complex.exp ((θ : ℂ) * I), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_exp_ofReal_mul_I]
    · dsimp only
      rw [norm_fderiv_exp_I_eq, hval, maxDirectionalStretch_apply]
  · rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    rw [mem_sphere_zero_iff_norm] at hξ
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      maxDirectionalStretch_apply]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_conj, hξ, mul_one, mul_one]

/-- Angular minimization characterization of `minDirectionalStretch`:
$\lambda_f(z)$ is the minimum of $|\partial_z f(z) + e^{-2i\theta}\partial_{\bar z} f(z)|$ over
$\theta \in [0, 2\pi]$. -/
theorem isLeast_norm_add_exp_mul_planarWirtingerDerivBar (f : ℂ → ℂ) (z : ℂ) :
    IsLeast
      ((fun θ : ℝ ↦
        ‖planarWirtingerDeriv f z +
          Complex.exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar f z‖) '' Icc 0 (2 * π))
      (minDirectionalStretch f z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ, hval⟩ := exists_mem_Icc_two_pi_norm_add_eq_abs_sub
      (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z)
    exact ⟨θ, hθ, hval⟩
  · rintro _ ⟨θ, _, rfl⟩
    rw [minDirectionalStretch_apply]
    have hrev := abs_norm_sub_norm_le (planarWirtingerDeriv f z)
      (-(Complex.exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar f z))
    simpa only [sub_neg_eq_add, norm_neg, norm_mul, norm_exp_neg_two_I_mul, one_mul] using hrev

/-- Unit-sphere minimization characterization of `minDirectionalStretch`:
$\lambda_f(z) = \min_{|\xi| = 1} |Df(z)(\xi)|$. -/
theorem isLeast_norm_fderiv_sphere_one (f : ℂ → ℂ) (z : ℂ) :
    IsLeast ((fun ξ : ℂ ↦ ‖fderiv ℝ f z ξ‖) '' sphere (0 : ℂ) 1)
      (minDirectionalStretch f z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, _, hval⟩ := exists_mem_Icc_two_pi_norm_add_eq_abs_sub
      (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z)
    refine ⟨Complex.exp ((θ : ℂ) * I), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_exp_ofReal_mul_I]
    · dsimp only
      rw [norm_fderiv_exp_I_eq, hval, minDirectionalStretch_apply]
  · rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    rw [mem_sphere_zero_iff_norm] at hξ
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      minDirectionalStretch_apply]
    have hrev := abs_norm_sub_norm_le (planarWirtingerDeriv f z * ξ)
      (-(planarWirtingerDerivBar f z * conj ξ))
    simpa only [sub_neg_eq_add, norm_neg, norm_mul, norm_conj, hξ, mul_one] using hrev

/-- Lower directional stretch inequality `minDirectionalStretch f z * ‖v‖ ≤ ‖fderiv ℝ f z v‖`. -/
theorem minDirectionalStretch_mul_norm_le_norm_fderiv (f : ℂ → ℂ) (z v : ℂ) :
    minDirectionalStretch f z * ‖v‖ ≤ ‖fderiv ℝ f z v‖ := by
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, minDirectionalStretch_apply]
  have hrev := abs_norm_sub_norm_le (planarWirtingerDeriv f z * v)
    (-(planarWirtingerDerivBar f z * conj v))
  simpa only [sub_neg_eq_add, norm_neg, norm_mul, norm_conj, ← sub_mul, abs_mul,
    abs_of_nonneg (norm_nonneg v)] using hrev

private lemma differentiableAt_real_conj (w : ℂ) : DifferentiableAt ℝ (conj : ℂ → ℂ) w :=
  conjCLE.differentiableAt

private lemma differentiableAt_real_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℝ (fun w ↦ conj (g w)) z :=
  (differentiableAt_real_conj (g z)).comp z (hg.restrictScalars ℝ)

/-- Holomorphic Wirtinger derivative of `h + conj g` at a point where `h` and `g` are
complex-differentiable: `∂_z (h + conj g)(z) = deriv h z`. -/
theorem planarWirtingerDeriv_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDeriv (fun w ↦ h w + conj (g w)) z = deriv h z := by
  rw [planarWirtingerDeriv_add (hh.restrictScalars ℝ) (differentiableAt_real_conj_comp hg),
    planarWirtingerDeriv_of_differentiableAt hh]
  have hcomp : (fun w ↦ conj (g w)) = (conj : ℂ → ℂ) ∘ g := rfl
  rw [hcomp, planarWirtingerDeriv_comp (differentiableAt_real_conj (g z)) (hg.restrictScalars ℝ),
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_of_differentiableAt hg,
    zero_mul, map_zero, mul_zero, add_zero, add_zero]

/-- Antiholomorphic Wirtinger derivative of `h + conj g` at a point where `h` and `g` are
complex-differentiable: `∂_{\bar z} (h + conj g)(z) = conj (deriv g z)`. -/
theorem planarWirtingerDerivBar_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDerivBar (fun w ↦ h w + conj (g w)) z = conj (deriv g z) := by
  rw [planarWirtingerDerivBar_add (hh.restrictScalars ℝ) (differentiableAt_real_conj_comp hg),
    planarWirtingerDerivBar_of_differentiableAt hh, zero_add]
  have hcomp : (fun w ↦ conj (g w)) = (conj : ℂ → ℂ) ∘ g := rfl
  rw [hcomp, planarWirtingerDerivBar_comp (differentiableAt_real_conj (g z)) (hg.restrictScalars ℝ),
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
    planarWirtingerDeriv_of_differentiableAt hg, zero_mul, zero_add, one_mul]

/-- Complex Jacobian of `h + conj g` at a point where `h` and `g` are complex-differentiable:
`J_{h + conj g}(z) = ‖deriv h z‖^2 - ‖deriv g z‖^2`. -/
theorem complexJacobian_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    complexJacobian (fun w ↦ h w + conj (g w)) z = ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := by
  rw [complexJacobian_apply, planarWirtingerDeriv_add_conj hh hg,
    planarWirtingerDerivBar_add_conj hh hg, norm_conj]

/-- Maximal directional stretch modulus of `h + conj g` at a point where `h` and `g` are
complex-differentiable: `Λ_{h + conj g}(z) = ‖deriv h z‖ + ‖deriv g z‖`. -/
theorem maxDirectionalStretch_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    maxDirectionalStretch (fun w ↦ h w + conj (g w)) z = ‖deriv h z‖ + ‖deriv g z‖ := by
  rw [maxDirectionalStretch_apply, planarWirtingerDeriv_add_conj hh hg,
    planarWirtingerDerivBar_add_conj hh hg, norm_conj]

/-- Minimal directional stretch modulus of `h + conj g` at a point where `h` and `g` are
complex-differentiable: `λ_{h + conj g}(z) = |‖deriv h z‖ - ‖deriv g z‖|`. -/
theorem minDirectionalStretch_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    minDirectionalStretch (fun w ↦ h w + conj (g w)) z = |‖deriv h z‖ - ‖deriv g z‖| := by
  rw [minDirectionalStretch_apply, planarWirtingerDeriv_add_conj hh hg,
    planarWirtingerDerivBar_add_conj hh hg, norm_conj]

/-- If `h` and `g` are complex-analytic on neighborhoods of `U`, then `z ↦ h z + conj (g z)` is
harmonic on neighborhoods of `U`. -/
theorem harmonicOnNhd_add_conj_of_analyticOnNhd {h g : ℂ → ℂ} {U : Set ℂ}
    (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U) :
    HarmonicOnNhd (fun z ↦ h z + conj (g z)) U :=
  fun z hz ↦ (hh z hz).harmonicAt.add (hg z hz).harmonicAt_conj

end DirectionalStretch

/-! ### Canonical decomposition on open balls -/

section CanonicalDecomposition

/-- Canonical decomposition on an open ball: every complex-valued harmonic mapping on
`Metric.ball c R` can be written as `f z = h z + conj (g z)` with `h, g` complex-analytic on
`Metric.ball c R` and `g c = 0`. -/
theorem exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : HarmonicOnNhd f (ball c R)) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball c R) ∧ AnalyticOnNhd ℂ g (ball c R) ∧
      g c = 0 ∧ ∀ z ∈ ball c R, f z = h z + conj (g z) := by
  obtain ⟨U, hU_an, hU_re⟩ := (hf.comp_CLM reCLM).exists_analyticOnNhd_ball_re_eq
  obtain ⟨V, hV_an, hV_re⟩ := (hf.comp_CLM imCLM).exists_analyticOnNhd_ball_re_eq
  let a : ℂ := (U c - I * V c) / 2
  let h : ℂ → ℂ := fun z ↦ (U z + I * V z) / 2 + conj a
  let g : ℂ → ℂ := fun z ↦ (U z - I * V z) / 2 - a
  have hre_half (w : ℂ) : (w + conj w) / 2 = (w.re : ℂ) := by
    rw [add_conj, ofReal_mul, ofReal_ofNat]
    ring
  have hdeq : ∀ z ∈ ball c R, f z = h z + conj (g z) := fun z hz ↦ by
    have hUz : (U z).re = (f z).re := hU_re hz
    have hVz : (V z).re = (f z).im := hV_re hz
    have hsum : h z + conj (g z) =
        ((U z + conj (U z)) / 2) + I * ((V z + conj (V z)) / 2) := by
      simp only [h, g, map_sub, map_div₀, map_mul, conj_I, map_ofNat]
      ring
    rw [hsum, hre_half (U z), hre_half (V z), hUz, hVz, mul_comm I, re_add_im]
  exact ⟨h, g,
    ((hU_an.add (analyticOnNhd_const.mul hV_an)).div_const).add analyticOnNhd_const,
    ((hU_an.sub (analyticOnNhd_const.mul hV_an)).div_const).sub analyticOnNhd_const,
    sub_self a, hdeq⟩

/-- Uniqueness of the canonical decomposition on an open ball: if two pairs of complex-analytic
functions `(h₁, g₁)` and `(h₂, g₂)` on `Metric.ball c R` (`0 < R`) satisfy `g₁ c = g₂ c` and
`h₁ z + conj (g₁ z) = h₂ z + conj (g₂ z)` for all `z ∈ Metric.ball c R`, then `h₁` agrees with `h₂`
and `g₁` agrees with `g₂` on `Metric.ball c R`. -/
theorem eqOn_of_add_conj_eqOn_ball {h₁ g₁ h₂ g₂ : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hh₁ : AnalyticOnNhd ℂ h₁ (ball c R)) (hg₁ : AnalyticOnNhd ℂ g₁ (ball c R))
    (hh₂ : AnalyticOnNhd ℂ h₂ (ball c R)) (hg₂ : AnalyticOnNhd ℂ g₂ (ball c R))
    (hg_c : g₁ c = g₂ c)
    (heq : ∀ z ∈ ball c R, h₁ z + conj (g₁ z) = h₂ z + conj (g₂ z)) :
    EqOn h₁ h₂ (ball c R) ∧ EqOn g₁ g₂ (ball c R) := by
  let H : ℂ → ℂ := fun z ↦ h₁ z - h₂ z
  let G : ℂ → ℂ := fun z ↦ g₁ z - g₂ z
  have hH_an : AnalyticOnNhd ℂ H (ball c R) := hh₁.sub hh₂
  have hG_an : AnalyticOnNhd ℂ G (ball c R) := hg₁.sub hg₂
  have hHG : ∀ z ∈ ball c R, H z + conj (G z) = 0 := fun z hz ↦ by
    have h1 := heq z hz
    simp only [H, G, map_sub]
    linear_combination h1
  have hre : ∀ z ∈ ball c R, ((H + G) z).re = 0 := fun z hz ↦ by
    have h0 := congrArg Complex.re (hHG z hz)
    simp only [Pi.add_apply, add_re, conj_re, zero_re] at h0 ⊢
    exact h0
  have him : ∀ z ∈ ball c R, ((H - G) z).im = 0 := fun z hz ↦ by
    have h0 := congrArg Complex.im (hHG z hz)
    simp only [Pi.sub_apply, add_im, sub_im, conj_im, zero_im] at h0 ⊢
    linarith
  obtain ⟨c₁, hc₁⟩ :=
    (hH_an.add hG_an).eq_const_of_re_eq_const hre isOpen_ball (isConnected_ball hR)
  obtain ⟨c₂, hc₂⟩ :=
    (hH_an.sub hG_an).eq_const_of_im_eq_const him isOpen_ball (isConnected_ball hR)
  have hc_mem : c ∈ ball c R := mem_ball_self hR
  have hGc : G c = 0 := sub_eq_zero.mpr hg_c
  have hHc : H c = 0 := by
    have h0 := hHG c hc_mem
    rw [hGc, map_zero, add_zero] at h0
    exact h0
  have hc₁_zero : c₁ = 0 := by
    have h1 := hc₁ c hc_mem
    simp only [Pi.add_apply, hHc, hGc, add_zero] at h1
    exact h1.symm
  have hc₂_zero : c₂ = 0 := by
    have h2 := hc₂ c hc_mem
    simp only [Pi.sub_apply, hHc, hGc, sub_zero] at h2
    exact h2.symm
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 : H z + G z = 0 := by simpa [hc₁_zero] using hc₁ z hz
    have h2 : H z - G z = 0 := by simpa [hc₂_zero] using hc₂ z hz
    exact sub_eq_zero.mp (by linear_combination (h1 + h2) / 2)
  · have h1 : H z + G z = 0 := by simpa [hc₁_zero] using hc₁ z hz
    have h2 : H z - G z = 0 := by simpa [hc₂_zero] using hc₂ z hz
    exact sub_eq_zero.mp (by linear_combination (h1 - h2) / 2)

end CanonicalDecomposition

/-! ### Sense-preserving mappings and local univalence -/

section SensePreserving

/-- A planar map `f : ℂ → ℂ` is *sense-preserving* on `U : Set ℂ` if
`‖∂_{\bar z} f(z)‖ < ‖∂_z f(z)‖` at every `z ∈ U`. -/
@[expose] def IsSensePreservingOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖

/-- Pointwise characterization of `Complex.IsSensePreservingOn`. -/
@[simp, grind =]
lemma isSensePreservingOn_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsSensePreservingOn f U ↔
      ∀ z ∈ U, ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖ := Iff.rfl

/-- Positivity of the complex Jacobian is equivalent to `‖∂_{\bar z} f(z)‖ < ‖∂_z f(z)‖`. -/
theorem complexJacobian_pos_iff_norm_lt (f : ℂ → ℂ) (z : ℂ) :
    0 < complexJacobian f z ↔ ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖ := by
  rw [complexJacobian_apply, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- A planar map is sense-preserving on `U` if and only if its complex Jacobian is strictly
positive on `U`. -/
theorem isSensePreservingOn_iff_complexJacobian_pos {f : ℂ → ℂ} {U : Set ℂ} :
    IsSensePreservingOn f U ↔ ∀ z ∈ U, 0 < complexJacobian f z :=
  forall₂_congr fun z _ ↦ (complexJacobian_pos_iff_norm_lt f z).symm

/-- For complex-differentiable `h, g` on `U`, `h + conj g` is sense-preserving on `U` if and only
if `‖deriv g z‖ < ‖deriv h z‖` for all `z ∈ U`. -/
theorem isSensePreservingOn_add_conj_iff {h g : ℂ → ℂ} {U : Set ℂ}
    (hh : ∀ z ∈ U, DifferentiableAt ℂ h z) (hg : ∀ z ∈ U, DifferentiableAt ℂ g z) :
    IsSensePreservingOn (fun z ↦ h z + conj (g z)) U ↔
      ∀ z ∈ U, ‖deriv g z‖ < ‖deriv h z‖ := by
  refine forall₂_congr fun z hz ↦ ?_
  rw [planarWirtingerDeriv_add_conj (hh z hz) (hg z hz),
    planarWirtingerDerivBar_add_conj (hh z hz) (hg z hz), norm_conj]

/-- Positive witness: the identity map on `ℂ` is sense-preserving on any set `U`. -/
theorem isSensePreservingOn_id (U : Set ℂ) : IsSensePreservingOn id U := by
  intro z _
  simp

/-- Negative witness: complex conjugation is not sense-preserving on any nonempty set `U`. -/
theorem not_isSensePreservingOn_conj {U : Set ℂ} (hU : U.Nonempty) :
    ¬ IsSensePreservingOn conj U := by
  intro h
  obtain ⟨z, hz⟩ := hU
  have hlt := h z hz
  simp only [planarWirtingerDerivBar_conj, planarWirtingerDeriv_conj, norm_one, norm_zero] at hlt
  linarith

private noncomputable def mulLeftRealCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun v := c * v
  map_add' _ _ := mul_add c _ _
  map_smul' r v := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  invFun v := c⁻¹ * v
  left_inv v := inv_mul_cancel_left₀ hc v
  right_inv v := mul_inv_cancel_left₀ hc v
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma mulLeftRealCLE_apply (c : ℂ) (hc : c ≠ 0) (v : ℂ) :
    mulLeftRealCLE c hc v = c * v := rfl

private noncomputable def wirtingerLinearEquiv (a b : ℂ) (hdet : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≠ 0) :
    ℂ ≃L[ℝ] ℂ := by
  have ha : ‖a‖ ^ 2 ≠ ‖b‖ ^ 2 := sub_ne_zero.mp hdet
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := by
      intro hb
      exact ha (by simp [ha0, hb])
    exact conjCLE.trans (mulLeftRealCLE b hb0)
  · have hns : normSq (b / a) ≠ 1 := by
      rw [normSq_eq_norm_sq, norm_div, div_pow]
      have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
      intro h1
      exact ha ((div_eq_one_iff_eq ha_pos.ne').mp h1).symm
    exact (TauCeti.Beltrami.linearEquiv (b / a) hns).trans (mulLeftRealCLE a ha0)

private lemma wirtingerLinearEquiv_apply (a b : ℂ) (hdet : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≠ 0) (v : ℂ) :
    wirtingerLinearEquiv a b hdet v = a * v + b * conj v := by
  unfold wirtingerLinearEquiv
  split_ifs with ha0
  · simp [ha0, mulLeftRealCLE_apply]
  · simp only [ContinuousLinearEquiv.trans_apply, mulLeftRealCLE_apply,
      TauCeti.Beltrami.linearEquiv_apply]
    field_simp [ha0]

/-- Local univalence of planar harmonic mappings: if `f : ℂ → ℂ` is harmonic at `z` and its
complex Jacobian `complexJacobian f z` is nonzero, then `f` is injective on an open neighborhood
of `z`. -/
theorem exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f z) (hJ : complexJacobian f z ≠ 0) :
    ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn f U := by
  have hdet : ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 ≠ 0 := by
    simpa only [complexJacobian_apply] using hJ
  let e : ℂ ≃L[ℝ] ℂ :=
    wirtingerLinearEquiv (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) hdet
  have hfderiv : fderiv ℝ f z = (e : ℂ →L[ℝ] ℂ) := by
    ext v
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      ContinuousLinearEquiv.coe_coe, wirtingerLinearEquiv_apply]
  have hstrict : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) z := by
    rw [← hfderiv]
    exact hf.1.hasStrictFDerivAt_fderiv two_ne_zero
  let φ := hstrict.toOpenPartialHomeomorph f
  refine ⟨φ.source, φ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source,
    φ.open_source, ?_⟩
  simpa only [φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using φ.injOn

end SensePreserving

/-! ### Schlicht disks on the unit ball -/

section SchlichtDisk

/-- `Metric.ball w₀ R` is a *schlicht disk* of `f : ℂ → ℂ` (on the unit ball `Metric.ball 0 1`) if
`0 < R` and there exists a connected open subset `Ω ⊆ Metric.ball (0 : ℂ) 1` on which `f` is
injective with `f '' Ω = Metric.ball w₀ R`. -/
@[expose] def IsSchlichtDisk (f : ℂ → ℂ) (w₀ : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ ∃ Ω ⊆ ball (0 : ℂ) 1, IsOpen Ω ∧ IsConnected Ω ∧ Set.InjOn f Ω ∧ f '' Ω = ball w₀ R

/-- `f : ℂ → ℂ` *has a schlicht disk of radius `R`* if there exists `w₀ : ℂ` such that
`IsSchlichtDisk f w₀ R`. -/
@[expose] def HasSchlichtDisk (f : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ w₀ : ℂ, IsSchlichtDisk f w₀ R

/-- Definitional characterization of `Complex.IsSchlichtDisk`. -/
@[simp, grind =]
lemma isSchlichtDisk_iff {f : ℂ → ℂ} {w₀ : ℂ} {R : ℝ} :
    IsSchlichtDisk f w₀ R ↔
      0 < R ∧ ∃ Ω ⊆ ball (0 : ℂ) 1,
        IsOpen Ω ∧ IsConnected Ω ∧ Set.InjOn f Ω ∧ f '' Ω = ball w₀ R := Iff.rfl

/-- Definitional characterization of `Complex.HasSchlichtDisk`. -/
@[simp, grind =]
lemma hasSchlichtDisk_iff {f : ℂ → ℂ} {R : ℝ} :
    HasSchlichtDisk f R ↔ ∃ w₀ : ℂ, IsSchlichtDisk f w₀ R := Iff.rfl

/-- Passing from a specified schlicht disk `IsSchlichtDisk f w₀ R` to `HasSchlichtDisk f R`. -/
lemma IsSchlichtDisk.hasSchlichtDisk {f : ℂ → ℂ} {w₀ : ℂ} {R : ℝ}
    (h : IsSchlichtDisk f w₀ R) : HasSchlichtDisk f R := ⟨w₀, h⟩

/-- A schlicht disk has strictly positive radius. -/
lemma IsSchlichtDisk.radius_pos {f : ℂ → ℂ} {w₀ : ℂ} {R : ℝ}
    (h : IsSchlichtDisk f w₀ R) : 0 < R := h.1

/-- Existence of a schlicht disk of radius `R` implies `0 < R`. -/
lemma HasSchlichtDisk.radius_pos {f : ℂ → ℂ} {R : ℝ}
    (h : HasSchlichtDisk f R) : 0 < R := h.elim fun _ hw ↦ hw.radius_pos

/-- A schlicht disk `Metric.ball w₀ R` is contained in the image of the unit ball under `f`. -/
lemma IsSchlichtDisk.ball_subset_image {f : ℂ → ℂ} {w₀ : ℂ} {R : ℝ}
    (h : IsSchlichtDisk f w₀ R) : ball w₀ R ⊆ f '' ball (0 : ℂ) 1 := by
  obtain ⟨_, Ω, hΩ_sub, _, _, _, hΩ_img⟩ := h
  rw [← hΩ_img]
  exact image_mono hΩ_sub

/-- `IsSchlichtDisk` depends only on the restriction of `f` to `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlichtDisk.congr_unitBall {f₁ f₂ : ℂ → ℂ} {w₀ : ℂ} {R : ℝ}
    (h : IsSchlichtDisk f₁ w₀ R) (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    IsSchlichtDisk f₂ w₀ R := by
  obtain ⟨hR, Ω, hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ := h
  have heqΩ : EqOn f₁ f₂ Ω := heq.mono hΩ_sub
  refine ⟨hR, Ω, hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj.congr heqΩ, ?_⟩
  rw [← hΩ_img]
  exact image_congr fun z hz ↦ (heqΩ hz).symm

/-- `HasSchlichtDisk` depends only on the restriction of `f` to `Metric.ball (0 : ℂ) 1`. -/
theorem HasSchlichtDisk.congr_unitBall {f₁ f₂ : ℂ → ℂ} {R : ℝ}
    (h : HasSchlichtDisk f₁ R) (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    HasSchlichtDisk f₂ R :=
  let ⟨w₀, hw₀⟩ := h
  ⟨w₀, hw₀.congr_unitBall heq⟩

/-- Positive witness: `Metric.ball (0 : ℂ) 1` is a schlicht disk of the identity map. -/
theorem isSchlichtDisk_id : IsSchlichtDisk id 0 1 :=
  ⟨one_pos, ball (0 : ℂ) 1, Subset.rfl, isOpen_ball, isConnected_ball one_pos,
    Function.injective_id.injOn, image_id _⟩

/-- Positive witness: the identity map has a schlicht disk of radius `1`. -/
theorem hasSchlichtDisk_id : HasSchlichtDisk id 1 :=
  isSchlichtDisk_id.hasSchlichtDisk

/-- Negative witness: a constant function has no schlicht disk at any center and radius. -/
theorem not_isSchlichtDisk_const (c w₀ : ℂ) (R : ℝ) :
    ¬ IsSchlichtDisk (fun _ : ℂ ↦ c) w₀ R := by
  rintro ⟨hR, Ω, _, _, _, _, hΩ_img⟩
  have hmem₁ : w₀ ∈ ball w₀ R := mem_ball_self hR
  have hmem₂ : w₀ + ((R / 2 : ℝ) : ℂ) ∈ ball w₀ R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hR)]
    linarith
  rw [← hΩ_img] at hmem₁ hmem₂
  obtain ⟨_, _, hc₁⟩ := hmem₁
  obtain ⟨_, _, hc₂⟩ := hmem₂
  have heq : (w₀ : ℂ) = w₀ + ((R / 2 : ℝ) : ℂ) := hc₁.symm.trans hc₂
  have hzero : ((R / 2 : ℝ) : ℂ) = 0 := by linear_combination -heq
  have hR0 : R / 2 = 0 := ofReal_eq_zero.mp hzero
  linarith

/-- Negative witness: a constant function has no schlicht disk of any radius. -/
theorem not_hasSchlichtDisk_const (c : ℂ) (R : ℝ) :
    ¬ HasSchlichtDisk (fun _ : ℂ ↦ c) R := fun ⟨w₀, hw₀⟩ ↦
  not_isSchlichtDisk_const c w₀ R hw₀

end SchlichtDisk

/-! ### Explicit Bloch bounds via `Complex.eBlochSeminorm` -/

section BlochSeminorm

open scoped ENNReal

/-- `h : ℂ → ℂ` has Bloch seminorm bounded by `A : ℝ` on the unit ball `Metric.ball (0 : ℂ) 1`
if `0 ≤ A` and `Complex.eBlochSeminorm h ≤ ENNReal.ofReal A` (equivalently,
`(1 - ‖z‖^2) * ‖deriv h z‖ ≤ A` for every `z ∈ Metric.ball (0 : ℂ) 1`). -/
@[expose] def IsBlochBoundedBy (h : ℂ → ℂ) (A : ℝ) : Prop :=
  0 ≤ A ∧ eBlochSeminorm h ≤ ENNReal.ofReal A

/-- Extended-real Bloch seminorm characterization of `Complex.IsBlochBoundedBy`. -/
theorem isBlochBoundedBy_iff_eBlochSeminorm_le {h : ℂ → ℂ} {A : ℝ} :
    IsBlochBoundedBy h A ↔ 0 ≤ A ∧ eBlochSeminorm h ≤ ENNReal.ofReal A :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsBlochBoundedBy`. -/
@[simp, grind =]
lemma isBlochBoundedBy_iff {h : ℂ → ℂ} {A : ℝ} :
    IsBlochBoundedBy h A ↔ ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv h z‖ ≤ A := by
  constructor
  · rintro ⟨hA, hle⟩ z hz
    have hz_le : ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv h z‖) ≤ ENNReal.ofReal A := by
      refine (le_iSup (fun w : ball (0 : ℂ) 1 ↦
        ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv h w‖)) ⟨z, hz⟩).trans ?_
      simpa [eBlochSeminorm_def] using hle
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp hz_le
  · intro hbd
    have h0 := hbd 0 (mem_ball_self one_pos)
    have hA : 0 ≤ A := (norm_nonneg (deriv h 0)).trans (by simpa using h0)
    refine ⟨hA, ?_⟩
    rw [eBlochSeminorm_def]
    exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hbd z.val z.property)

/-- `Complex.IsBlochBoundedBy h A` holds if and only if `Complex.SatisfiesBlochBound h` and
`Complex.blochSeminorm h ≤ A`. -/
theorem isBlochBoundedBy_iff_satisfiesBlochBound_and_blochSeminorm_le {h : ℂ → ℂ} {A : ℝ} :
    IsBlochBoundedBy h A ↔ SatisfiesBlochBound h ∧ blochSeminorm h ≤ A := by
  constructor
  · rintro ⟨hA, hle⟩
    have hlt : eBlochSeminorm h < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
    refine ⟨(eBlochSeminorm_lt_top_iff_satisfiesBlochBound h).mp hlt, ?_⟩
    rw [blochSeminorm_eq_toReal_eBlochSeminorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hA)
  · rintro ⟨hsat, hle⟩
    have hA : 0 ≤ A := (blochSeminorm_nonneg h).trans hle
    refine ⟨hA, ?_⟩
    rw [eBlochSeminorm_eq_ofReal_blochSeminorm hsat]
    exact ENNReal.ofReal_le_ofReal hle

/-- Any `Complex.IsBlochBoundedBy h A` implies `Complex.SatisfiesBlochBound h`. -/
lemma IsBlochBoundedBy.satisfiesBlochBound {h : ℂ → ℂ} {A : ℝ} (hA : IsBlochBoundedBy h A) :
    SatisfiesBlochBound h :=
  (isBlochBoundedBy_iff_satisfiesBlochBound_and_blochSeminorm_le.mp hA).1

/-- `Complex.SatisfiesBlochBound h` holds if and only if `Complex.IsBlochBoundedBy h A` holds
for some `A : ℝ`. -/
theorem satisfiesBlochBound_iff_exists_isBlochBoundedBy {h : ℂ → ℂ} :
    SatisfiesBlochBound h ↔ ∃ A : ℝ, IsBlochBoundedBy h A :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, isBlochBoundedBy_iff.mpr hC⟩, fun ⟨_, hA⟩ ↦ hA.satisfiesBlochBound⟩

/-- Any Bloch bound `A` is nonnegative (evaluating at the origin `0 ∈ Metric.ball (0 : ℂ) 1`). -/
lemma IsBlochBoundedBy.nonneg {h : ℂ → ℂ} {A : ℝ} (hA : IsBlochBoundedBy h A) : 0 ≤ A :=
  hA.1

/-- `IsBlochBoundedBy h A` holds if and only if the Bloch weight image on `Metric.ball (0 : ℂ) 1`
is bounded above and `blochSeminorm h ≤ A`. -/
theorem isBlochBoundedBy_iff_bddAbove_and_blochSeminorm_le {h : ℂ → ℂ} {A : ℝ} :
    IsBlochBoundedBy h A ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv h z‖) '' ball (0 : ℂ) 1) ∧
        blochSeminorm h ≤ A := by
  rw [isBlochBoundedBy_iff_satisfiesBlochBound_and_blochSeminorm_le]
  refine and_congr_left fun _ ↦ ⟨?_, fun ⟨C, hC⟩ ↦ ⟨C, fun z hz ↦ hC ⟨z, hz, rfl⟩⟩⟩
  rintro ⟨C, hC⟩
  exact ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hC z hz⟩

/-- Pointwise derivative growth bound `‖deriv h z‖ ≤ A / (1 - ‖z‖^2)` on `Metric.ball (0 : ℂ) 1`
from `IsBlochBoundedBy h A`. -/
theorem IsBlochBoundedBy.norm_deriv_le {h : ℂ → ℂ} {A : ℝ} (hA : IsBlochBoundedBy h A)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z‖ ≤ A / (1 - ‖z‖ ^ 2) := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [le_div_iff₀ hden, mul_comm]
  exact isBlochBoundedBy_iff.mp hA z hz

/-- Uniform derivative bound `‖deriv h z‖ ≤ 4 * A / 3` on `Metric.closedBall (0 : ℂ) (1 / 2)`
from `IsBlochBoundedBy h A`. -/
theorem IsBlochBoundedBy.norm_deriv_le_four_thirds {h : ℂ → ℂ} {A : ℝ} (hA : IsBlochBoundedBy h A)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1 / 2)) :
    ‖deriv h z‖ ≤ 4 * A / 3 := by
  have hnorm : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz
  have hball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hden : (3 : ℝ) / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hmul : (3 / 4 : ℝ) * ‖deriv h z‖ ≤ A :=
    (mul_le_mul_of_nonneg_right hden (norm_nonneg _)).trans (isBlochBoundedBy_iff.mp hA z hball)
  linarith

/-- Constructing `IsBlochBoundedBy h A` from the pointwise bound
`‖deriv h z‖ ≤ A / (1 - ‖z‖^2)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBlochBoundedBy.of_norm_deriv_le {h : ℂ → ℂ} {A : ℝ}
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≤ A / (1 - ‖z‖ ^ 2)) :
    IsBlochBoundedBy h A := by
  refine isBlochBoundedBy_iff.mpr fun z hz ↦ ?_
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [mul_comm]
  exact (le_div_iff₀ hden).mp (hle z hz)

/-- Positive witness: the identity map satisfies `IsBlochBoundedBy id 1`. -/
theorem isBlochBoundedBy_id : IsBlochBoundedBy id 1 :=
  ⟨zero_le_one, by rw [eBlochSeminorm_id, ENNReal.ofReal_one]⟩

/-- Negative witness: `z ↦ 2 * z` does not satisfy `IsBlochBoundedBy _ 1`. -/
theorem not_isBlochBoundedBy_two_mul_id : ¬ IsBlochBoundedBy (fun z : ℂ ↦ 2 * z) 1 := by
  intro h
  have h0 := isBlochBoundedBy_iff.mp h 0 (mem_ball_self one_pos)
  have hd : deriv (fun z : ℂ ↦ (2 : ℂ) * z) 0 = 2 := by
    have hderiv : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) * z) (2 * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
    rw [hderiv.deriv, mul_one]
  rw [hd] at h0
  norm_num at h0

end BlochSeminorm

end Complex
