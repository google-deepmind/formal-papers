module

public import PaperLib.Analysis.Fourier.CircleHalfSobolev
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Poisson Integral and Classical Dirichlet Problem on the Unit Disk

Classical polar Poisson kernel, Fourier cosine expansion, Poisson integral solution and uniqueness
for the Dirichlet problem on the open unit disk `𝔻 = Metric.ball (0 : ℂ) 1`, harmonic Fourier
series expansion, uniform radial boundary convergence, maximum-principle sup-norm bound, Fourier
coefficient norm bounds, and radial Euler–Fourier coefficients of the Poisson integral, proved
under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.diskPoissonKernel`: the classical polar Poisson kernel
  `P_r(θ) = (1 - r²) / (1 - 2 r cos θ + r²)`.
* `PaperLib.Complex.diskPoissonIntegral`: extension of a boundary function
  `f : AddCircle (2 * Real.pi) → ℝ` to the closed unit disk `𝔻̄` via the Poisson integral on `𝔻`
  and `f` on `∂𝔻`.
* `PaperLib.Complex.radialCosCoeff`, `PaperLib.Complex.radialSinCoeff`: radial Euler–Fourier
  coefficients of `θ ↦ u (r e^{iθ})`.

## Main results

* `PaperLib.Complex.hasSum_diskPoissonKernel`: Fourier cosine expansion of `diskPoissonKernel`.
* `PaperLib.Complex.diskPoissonIntegral_eq_intervalIntegral`,
  `PaperLib.Complex.hasSum_diskPoissonIntegral`,
  `PaperLib.Complex.diskPoissonIntegral_eq_realCosCoeff_zero_add_tsum`: classical integral and
  harmonic Fourier series representations of `diskPoissonIntegral`.
* `PaperLib.Complex.eqOn_diskPoissonIntegral_of_harmonicOnNhd`,
  `PaperLib.Complex.harmonicOnNhd_diskPoissonIntegral`,
  `PaperLib.Complex.continuousOn_diskPoissonIntegral`,
  `PaperLib.Complex.contDiffOn_diskPoissonIntegral`: unique solvability and interior smoothness for
  the classical Dirichlet problem on `𝔻`.
* `PaperLib.Complex.tendstoUniformly_diskPoissonIntegral`,
  `PaperLib.Complex.abs_diskPoissonIntegral_le_norm`: uniform radial boundary convergence as
  `r → 1⁻` and maximum-principle sup-norm bound on `𝔻̄`.
* `PaperLib.Complex.abs_realCosCoeff_le_two_mul_norm`,
  `PaperLib.Complex.abs_realSinCoeff_le_two_mul_norm`,
  `PaperLib.Complex.abs_realCosCoeff_le_two_mul_Lp_norm`,
  `PaperLib.Complex.abs_realSinCoeff_le_two_mul_Lp_norm`: uniform and `L²` Fourier coefficient
  bounds.
* `PaperLib.Complex.radialFourierCoeff_diskPoissonIntegral`: exact formula `A₀(r) = a₀(f)`,
  `Aₙ(r) = rⁿ aₙ(f)`, `Bₙ(r) = rⁿ bₙ(f)` for `r ∈ [0, 1]`.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapter 11,
  ISBN 978-0-07-054234-1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  Chapter 2, ISBN 978-0-8218-4974-3.
* Holger Boche, Volker Pohl, H. Vincent Poor, *Arithmetic Complexity of Solutions of the
  Dirichlet Problem*, arXiv:2601.06954 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory InnerProductSpace Metric
open _root_.AddCircle hiding realCosCoeff realSinCoeff realFourierPartialSum
  realCosCoeff_add realSinCoeff_add realCosCoeff_smul realSinCoeff_smul
open scoped ENNReal NNReal Real

namespace PaperLib

namespace Complex

open PaperLib.AddCircle

local instance instFactTwoPiPosPoisson : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Part 1: Polar Poisson Kernel and Fourier Expansion -/

/-- The classical polar Poisson kernel `P_r(θ) = (1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)`. -/
def diskPoissonKernel (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- For `|r| < 1`, the denominator `1 - 2 r cos θ + r²` of `diskPoissonKernel` is at least
`(1 - |r|)² > 0`. -/
theorem sub_sq_le_diskPoissonKernel_denom (r θ : ℝ) :
    (1 - |r|) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have hrc : r * Real.cos θ ≤ |r| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)
  nlinarith [sq_abs r]

/-- Positivity of the denominator `1 - 2 r cos θ + r²` for `|r| < 1`. -/
theorem diskPoissonKernel_denom_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 :=
  (sq_pos_of_pos (sub_pos.mpr hr)).trans_le (sub_sq_le_diskPoissonKernel_denom r θ)

/-- Nonnegativity of `diskPoissonKernel r θ` for `|r| ≤ 1` (strictly inside `|r| < 1`). -/
theorem diskPoissonKernel_nonneg {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 ≤ diskPoissonKernel r θ :=
  div_nonneg (by nlinarith [sq_abs r, abs_nonneg r]) (diskPoissonKernel_denom_pos hr θ).le

/-- Bridge between Mathlib's `poissonKernel 0 (r e^{iθ}) (e^{iτ})` and `diskPoissonKernel`. -/
theorem poissonKernel_zero_eq_diskPoissonKernel (r θ τ : ℝ) :
    _root_.poissonKernel 0 ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I))
      (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) =
      diskPoissonKernel r (θ - τ) := by
  rw [_root_.poissonKernel_def, sub_zero, sub_zero, diskPoissonKernel]
  have h1 : ‖_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)‖ = 1 :=
    _root_.Complex.norm_exp_ofReal_mul_I τ
  have h2 : ‖(r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs,
      _root_.Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have h3 : ‖_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) -
      (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ ^ 2 =
      1 - 2 * r * Real.cos (θ - τ) + r ^ 2 := by
    rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply]
    simp only [_root_.Complex.sub_re, _root_.Complex.sub_im, _root_.Complex.mul_re,
      _root_.Complex.mul_im, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, _root_.Complex.exp_ofReal_mul_I_re, _root_.Complex.exp_ofReal_mul_I_im,
      Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq τ, Real.sin_sq_add_cos_sq θ]
  rw [h1, one_pow, h2, h3]

/-- Fourier cosine series expansion `P_r(α) = 1 + ∑_{n=1}^∞ 2 r^n cos(n α)` for `0 ≤ r < 1`. -/
theorem hasSum_diskPoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * α))
      (diskPoissonKernel r α - 1) := by
  let w : ℂ := (r : ℂ) * _root_.Complex.exp ((α : ℂ) * _root_.Complex.I)
  have hw_norm : ‖w‖ < 1 := by
    simpa [w, abs_of_nonneg hr0, _root_.Complex.norm_exp_ofReal_mul_I] using hr1
  have hgeo : HasSum (fun n : ℕ ↦ (2 : ℂ) * w ^ (n + 1)) ((2 : ℂ) * w * (1 - w)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one hw_norm).mul_left ((2 : ℂ) * w)).congr_fun fun n ↦ by
      rw [pow_succ]; ring
  have hre := _root_.Complex.reCLM.hasSum hgeo
  have h1w : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw_norm; exact lt_irrefl 1 hw_norm
  have hrhs : ((2 : ℂ) * w * (1 - w)⁻¹).re = diskPoissonKernel r α - 1 := by
    have halg : (2 : ℂ) * w * (1 - w)⁻¹ = (1 + w) / (1 - w) - 1 := by
      rw [div_sub_one h1w, div_eq_mul_inv]; congr 1; ring
    rw [halg, _root_.Complex.sub_re, _root_.Complex.one_re]
    have hpk := poissonKernel_zero_eq_diskPoissonKernel r α 0
    rw [sub_zero, _root_.Complex.ofReal_zero, zero_mul, _root_.Complex.exp_zero] at hpk
    rw [← hpk, _root_.poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
      _root_.herglotzRieszKernel_def, sub_zero, sub_zero]
  rw [_root_.Complex.reCLM_apply, hrhs] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hpow : w ^ (n + 1) =
      ((r ^ (n + 1) : ℝ) : ℂ) * _root_.Complex.exp ((((n +
        1 : ℕ) * α : ℝ) : ℂ) * _root_.Complex.I) := by
    dsimp [w]
    rw [mul_pow, ← Complex.exp_natCast_mul]
    push_cast; ring_nf
  simp only [_root_.Complex.reCLM_apply, hpow]
  rw [← mul_assoc, show (2 : ℂ) * ((r ^ (n + 1) : ℝ) : ℂ) = ((2 * r ^ (n + 1) : ℝ) : ℂ) by
    push_cast; rfl, _root_.Complex.mul_re, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
    zero_mul, sub_zero, _root_.Complex.exp_ofReal_mul_I_re]

/-! ### Part 2: Poisson Integral and the Classical Dirichlet Problem on `𝔻` -/

private lemma arg_coe_exp (θ : ℝ) :
    (_root_.Complex.arg (_root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) :
      AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)) := by
  have h := Real.Angle.arg_toCircle (θ : Real.Angle)
  rwa [Real.Angle.toCircle_coe, Circle.coe_exp] at h

private lemma arg_coe_homeomorphCircle' (θ : AddCircle (2 * Real.pi)) :
    (_root_.Complex.arg ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ) :
      AddCircle (2 * Real.pi)) = θ :=
  Real.Angle.arg_toCircle θ

private lemma continuousOn_comp_arg {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    ContinuousOn (fun z : ℂ ↦ f (_root_.Complex.arg z : AddCircle (2 * Real.pi)))
      (Metric.sphere (0 : ℂ) 1) := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hz; norm_num at hz
  exact (hf.continuousAt.comp (_root_.Complex.continuousAt_arg_coe_angle hz0)).continuousWithinAt

/-- The Poisson integral extension of `f : AddCircle (2 * Real.pi) → ℝ` to the closed unit disk
`𝔻̄ = Metric.closedBall (0 : ℂ) 1`: equal to the Poisson circle average on `𝔻 = {‖z‖ < 1}`, to
`f` on `∂𝔻 = {‖z‖ = 1}`, and `0` outside `𝔻̄`. -/
def diskPoissonIntegral (f : AddCircle (2 * Real.pi) → ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then
    Real.circleAverage
      (fun ζ : ℂ ↦ _root_.poissonKernel 0 z ζ * f (_root_.Complex.arg ζ : AddCircle (2 * Real.pi)))
      0 1
  else if ‖z‖ = 1 then
    f (_root_.Complex.arg z : AddCircle (2 * Real.pi))
  else 0

/-- On the unit circle `∂𝔻`, `diskPoissonIntegral f (e^{iθ}) = f θ`. -/
@[simp] theorem diskPoissonIntegral_exp (f : AddCircle (2 * Real.pi) → ℝ) (θ : ℝ) :
    diskPoissonIntegral f (_root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) =
      f (θ : AddCircle (2 * Real.pi)) := by
  have hn : ‖_root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ = 1 :=
    _root_.Complex.norm_exp_ofReal_mul_I θ
  simp [diskPoissonIntegral, hn, arg_coe_exp]

/-- On `∂𝔻`, `diskPoissonIntegral f (homeomorphCircle' θ) = f θ`. -/
@[simp] theorem diskPoissonIntegral_homeomorphCircle' (f : AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    diskPoissonIntegral f ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ) = f θ := by
  have hn : ‖((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
  simp [diskPoissonIntegral, hn, arg_coe_homeomorphCircle']

/-- Classical polar integral representation of `diskPoissonIntegral`:
`F(r e^{iθ}) = (2π)⁻¹ ∫_{-π}^{π} f(τ) P_r(θ - τ) dτ` for `0 ≤ r < 1` and `θ ∈ ℝ`. -/
theorem diskPoissonIntegral_eq_intervalIntegral (f : AddCircle (2 * Real.pi) → ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    diskPoissonIntegral f ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) =
      (2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi,
        f (τ : AddCircle (2 * Real.pi)) * diskPoissonKernel r (θ - τ) := by
  set z : ℂ := (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)
  have hz : ‖z‖ < 1 := by
    simpa [z, abs_of_nonneg hr0, _root_.Complex.norm_exp_ofReal_mul_I] using hr1
  rw [diskPoissonIntegral, ite_eq_left hz, Real.circleAverage_def, smul_eq_mul]
  congr 1
  have hcongr : (fun τ : ℝ ↦ _root_.poissonKernel 0 z (circleMap 0 1 τ) *
        f (_root_.Complex.arg (circleMap 0 1 τ) : AddCircle (2 * Real.pi))) =
      fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) * diskPoissonKernel r (θ - τ) := by
    ext τ
    have hcm : circleMap 0 1 τ = _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) := by
      simp [circleMap]
    rw [hcm, arg_coe_exp, poissonKernel_zero_eq_diskPoissonKernel, mul_comm]
  rw [hcongr]
  have hper : Function.Periodic
      (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) * diskPoissonKernel r (θ - τ))
      (2 * Real.pi) := fun τ ↦ by
    have h1 : ((τ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (τ : AddCircle (2 * Real.pi)) :=
      AddCircle.coe_add_period (2 * Real.pi) τ
    have h2 : Real.cos (θ - (τ + 2 * Real.pi)) = Real.cos (θ - τ) := by
      rw [show θ - (τ + 2 * Real.pi) = (θ - τ) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
    simp only [h1, diskPoissonKernel, h2]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  exact hshift.symm

private lemma intervalIntegrable_of_integrable_haar {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g (haarAddCircle (T := 2 * Real.pi))) :
    IntervalIntegrable (fun τ : ℝ ↦ g (τ : AddCircle (2 * Real.pi))) volume
      (-Real.pi) Real.pi := by
  have hres : Integrable g (volume (α := AddCircle (2 * Real.pi))) := by
    rw [_root_.AddCircle.volume_eq_smul_haarAddCircle]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hmp := _root_.AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have hint : Integrable (fun τ : ℝ ↦ g (τ : AddCircle (2 * Real.pi)))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have h1 := hmp.integrable_comp_of_integrable hres
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  refine ⟨hint, ?_⟩
  have hemp : Set.Ioc Real.pi (-Real.pi) = ∅ :=
    Set.Ioc_eq_empty (by linarith [Real.pi_pos] : ¬Real.pi < -Real.pi)
  rw [hemp]; exact integrableOn_empty

/-- Harmonic Fourier series expansion of the Poisson integral for integrable `f`:
`F(r e^{iθ}) = a₀(f)/2 + ∑_{n=1}^∞ r^n (aₙ(f) cos(nθ) + bₙ(f) sin(nθ))` for `0 ≤ r < 1`. -/
theorem hasSum_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f (haarAddCircle (T := 2 * Real.pi)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1) *
        (realCosCoeff f (n + 1) * Real.cos ((n + 1 : ℕ) * θ) +
          realSinCoeff f (n + 1) * Real.sin ((n + 1 : ℕ) * θ)))
      (diskPoissonIntegral f ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) -
        realCosCoeff f 0 / 2) := by
  have hf_int : Integrable (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)))
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
    exact (intervalIntegrable_of_integrable_haar hf).1
  have habs_int : Integrable (fun τ : ℝ ↦ |f (τ : AddCircle (2 * Real.pi))|)
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := hf_int.abs
  let term : ℕ → ℝ → ℝ := fun n τ ↦
    f (τ : AddCircle (2 * Real.pi)) * (2 * r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * (θ - τ)))
  have hterm_int : ∀ n : ℕ, Integrable (term n)
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := fun n ↦ by
    refine (hf_int.bdd_mul (c := 2 * r ^ (n + 1)) ?_ (ae_of_all _ fun τ ↦ ?_)).congr
      (ae_of_all _ fun τ ↦ mul_comm _ _)
    · exact (by fun_prop : Continuous fun τ : ℝ ↦
        2 * r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * (θ - τ))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hnorm_sum : Summable fun n : ℕ ↦
      ∫ τ, ‖term n τ‖ ∂(volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    set C := ∫ τ, |f (τ : AddCircle (2 * Real.pi))|
      ∂(volume.restrict (Set.uIoc (-Real.pi) Real.pi))
    have hgeo : Summable fun n : ℕ ↦ (2 * C * r) * r ^ n :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * C * r)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hgeo
    calc ∫ τ, ‖term n τ‖ ∂(volume.restrict (Set.uIoc (-Real.pi) Real.pi))
        ≤ ∫ τ, (2 * r ^ (n + 1)) * |f (τ : AddCircle (2 * Real.pi))|
            ∂(volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
          integral_mono (hterm_int n).norm (habs_int.const_mul _) fun τ ↦ by
            dsimp [term]
            have h2r : |2 * r ^ (n + 1)| = 2 * r ^ (n + 1) := abs_of_nonneg (by positivity)
            rw [abs_mul, abs_mul, h2r, mul_comm |f _|, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (by positivity)
      _ = (2 * C * r) * r ^ n := by rw [integral_const_mul, pow_succ]; ring
  have hsum_int := hasSum_integral_of_summable_integral_norm hterm_int hnorm_sum
  have htsum_eq : (∫ τ, (∑' n : ℕ, term n τ)
        ∂(volume.restrict (Set.uIoc (-Real.pi) Real.pi))) =
      (∫ τ in -Real.pi..Real.pi,
        f (τ : AddCircle (2 * Real.pi)) * diskPoissonKernel r (θ - τ)) -
      (∫ τ in -Real.pi..Real.pi, f (τ : AddCircle (2 * Real.pi))) := by
    have hpt : ∀ τ : ℝ, ∑' n : ℕ, term n τ =
        f (τ : AddCircle (2 * Real.pi)) * diskPoissonKernel r (θ - τ) -
          f (τ : AddCircle (2 * Real.pi)) := fun τ ↦ by
      dsimp [term]
      rw [tsum_mul_left, (hasSum_diskPoissonKernel hr0 hr1 (θ - τ)).tsum_eq]; ring
    have hpk_int : IntervalIntegrable
        (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) * diskPoissonKernel r (θ - τ))
        volume (-Real.pi) Real.pi := by
      have h1 : Integrable (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) * diskPoissonKernel r (θ -
        τ))
          (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
        have hbd : Continuous fun τ : ℝ ↦ diskPoissonKernel r (θ - τ) := by
          unfold diskPoissonKernel
          exact continuous_const.div (by fun_prop) fun τ ↦
            (diskPoissonKernel_denom_pos (by rwa [abs_of_nonneg hr0]) _).ne'
        set M := (1 + r) / (1 - r) ^ 2
        refine (hf_int.bdd_mul (c := M) hbd.aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)).congr
          (ae_of_all _ fun τ ↦ mul_comm _ _)
        have hhr : |r| < 1 := by rwa [abs_of_nonneg hr0]
        rw [Real.norm_eq_abs, abs_of_nonneg (diskPoissonKernel_nonneg hhr _), diskPoissonKernel]
        calc (1 - r ^ 2) / (1 - 2 * r * Real.cos (θ - τ) + r ^ 2)
            ≤ (1 - r ^ 2) / (1 - |r|) ^ 2 :=
              div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos (sub_pos.mpr hhr))
                (sub_sq_le_diskPoissonKernel_denom r _)
          _ ≤ M := by
              rw [abs_of_nonneg hr0]; dsimp [M]
              exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      rw [Set.uIoc_of_le hle] at h1
      refine ⟨h1, ?_⟩
      have hemp : Set.Ioc Real.pi (-Real.pi) = ∅ :=
        Set.Ioc_eq_empty (by linarith [Real.pi_pos] : ¬Real.pi < -Real.pi)
      rw [hemp]; exact integrableOn_empty
    simp_rw [hpt]
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_sub hpk_int (intervalIntegrable_of_integrable_haar hf)]
  have hscaled := hsum_int.mul_left (2 * Real.pi)⁻¹
  have hrhs_eq : (2 * Real.pi)⁻¹ *
      (∫ τ, (∑' n : ℕ, term n τ) ∂(volume.restrict (Set.uIoc (-Real.pi) Real.pi))) =
      diskPoissonIntegral f ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) -
        realCosCoeff f 0 / 2 := by
    rw [htsum_eq, diskPoissonIntegral_eq_intervalIntegral f hr0 hr1 θ,
      realCosCoeff_eq_intervalIntegral]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hrhs_eq] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  have huIoc : Set.uIoc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) Real.pi :=
    Set.uIoc_of_le (by linarith [Real.pi_pos])
  rw [huIoc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hexpand : ∀ τ : ℝ, term n τ =
      (2 * r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * θ)) *
        (f (τ : AddCircle (2 * Real.pi)) * Real.cos ((n + 1 : ℕ) * τ)) +
      (2 * r ^ (n + 1) * Real.sin ((n + 1 : ℕ) * θ)) *
        (f (τ : AddCircle (2 * Real.pi)) * Real.sin ((n + 1 : ℕ) * τ)) := fun τ ↦ by
    dsimp [term]
    rw [show ((n + 1 : ℕ) : ℝ) * (θ - τ) = (n + 1 : ℕ) * θ - (n + 1 : ℕ) * τ by ring,
      Real.cos_sub]; ring
  simp_rw [hexpand]
  have hic : IntervalIntegrable
      (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) * Real.cos ((n + 1 : ℕ) * τ))
      volume (-Real.pi) Real.pi := by
    have hi : Integrable (fun x ↦ f x * realCosMode (n + 1) x) haarAddCircle := by
      simpa [mul_comm] using hf.bdd_mul (c := 1) (continuous_realCosMode _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_realCosMode_le_one _ x)
    simpa only [realCosMode_coe] using intervalIntegrable_of_integrable_haar hi
  have his : IntervalIntegrable
      (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) * Real.sin ((n + 1 : ℕ) * τ))
      volume (-Real.pi) Real.pi := by
    have hi : Integrable (fun x ↦ f x * realSinMode (n + 1) x) haarAddCircle := by
      simpa [mul_comm] using hf.bdd_mul (c := 1) (continuous_realSinMode _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_realSinMode_le_one _ x)
    simpa only [realSinMode_coe] using intervalIntegrable_of_integrable_haar hi
  rw [intervalIntegral.integral_add (hic.const_mul _) (his.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    realCosCoeff_eq_intervalIntegral, realSinCoeff_eq_intervalIntegral]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Equality form of the Poisson integral harmonic series (`a₀/2 + ∑' n, r^{n+1}(aₙ cos + bₙ sin)`)
for `0 ≤ r < 1`. -/
theorem diskPoissonIntegral_eq_realCosCoeff_zero_add_tsum {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f (haarAddCircle (T := 2 * Real.pi)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    diskPoissonIntegral f ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) =
      realCosCoeff f 0 / 2 + ∑' n : ℕ, r ^ (n + 1) *
        (realCosCoeff f (n + 1) * Real.cos ((n + 1 : ℕ) * θ) +
          realSinCoeff f (n + 1) * Real.sin ((n + 1 : ℕ) * θ)) := by
  have h := (hasSum_diskPoissonIntegral hf hr0 hr1 θ).tsum_eq; linarith

/-- Any function harmonic on `𝔻`, continuous on `𝔻̄`, and equal to `f` on `∂𝔻` coincides with
`diskPoissonIntegral f` on all of `𝔻̄` (uniqueness for the classical Dirichlet problem). -/
theorem eqOn_diskPoissonIntegral_of_harmonicOnNhd {f : AddCircle (2 * Real.pi) → ℝ}
    {u : ℂ → ℝ} (hharm : HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hcont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1))
    (hbdry : ∀ θ : ℝ, u (_root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) =
      f (θ : AddCircle (2 * Real.pi))) :
    Set.EqOn u (diskPoissonIntegral f) (Metric.closedBall (0 : ℂ) 1) := by
  have hbdry_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      u ζ = f (_root_.Complex.arg ζ : AddCircle (2 * Real.pi)) := fun ζ hζ ↦ by
    have hζ_eq : _root_.Complex.exp (((_root_.Complex.arg ζ : ℝ) : ℂ) * _root_.Complex.I) = ζ := by
      have := Circle.exp_arg ⟨ζ, hζ⟩
      exact congrArg Subtype.val this
    have hb := hbdry (_root_.Complex.arg ζ)
    rwa [hζ_eq] at hb
  have hhc : HarmonicContOnCl u (Metric.ball (0 : ℂ) 1) :=
    ⟨hharm, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  rcases lt_or_eq_of_le hz with hlt | heq
  · rw [diskPoissonIntegral, ite_eq_left hlt,
      ← hhc.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hlt)]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    rw [abs_one] at hζ
    simp [hbdry_sphere ζ hζ]
  · rw [diskPoissonIntegral, ite_eq_right (by linarith), ite_eq_left heq]
    exact hbdry_sphere z (by rwa [mem_sphere_zero_iff_norm])

/-- For continuous `f`, `diskPoissonIntegral f` solves the classical Dirichlet problem: it is
harmonic on `𝔻` and continuous on `𝔻̄`. -/
theorem harmonicOnNhd_and_continuousOn_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) :
    HarmonicOnNhd (diskPoissonIntegral f) (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn (diskPoissonIntegral f) (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨F, hF_harm, hF_cont, hF_bdry⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (c := (0 : ℂ)) (r := 1) (continuousOn_comp_arg hf)
  have heq : Set.EqOn F (diskPoissonIntegral f) (Metric.closedBall (0 : ℂ) 1) := by
    refine eqOn_diskPoissonIntegral_of_harmonicOnNhd hF_harm hF_cont fun θ ↦ ?_
    have hmem : _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [_root_.Complex.norm_exp_ofReal_mul_I]
    exact (hF_bdry hmem).trans (congrArg f (arg_coe_exp θ))
  refine ⟨fun z hz ↦ ?_, hF_cont.congr fun z hz ↦ (heq hz).symm⟩
  have hev : diskPoissonIntegral f =ᶠ[nhds z] F :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      (heq (ball_subset_closedBall hw)).symm
  exact (harmonicAt_congr_nhds hev).mpr (hF_harm z hz)

/-- For continuous `f`, `diskPoissonIntegral f` is harmonic on the open unit disk `𝔻`. -/
theorem harmonicOnNhd_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    HarmonicOnNhd (diskPoissonIntegral f) (Metric.ball (0 : ℂ) 1) :=
  (harmonicOnNhd_and_continuousOn_diskPoissonIntegral hf).1

/-- For continuous `f`, `diskPoissonIntegral f` is continuous on the closed unit disk `𝔻̄`. -/
theorem continuousOn_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    ContinuousOn (diskPoissonIntegral f) (Metric.closedBall (0 : ℂ) 1) :=
  (harmonicOnNhd_and_continuousOn_diskPoissonIntegral hf).2

/-- For continuous `f`, `diskPoissonIntegral f` is smooth (`C^∞`, and in particular `C¹`) on `𝔻`. -/
theorem contDiffOn_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    (n : WithTop ℕ∞) : ContDiffOn ℝ n (diskPoissonIntegral f) (Metric.ball (0 : ℂ) 1) :=
  (harmonicOnNhd_diskPoissonIntegral hf).analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn

/-- Uniform radial convergence of `diskPoissonIntegral f (r e^{iθ})` to `f θ` as `r → 1⁻`. -/
theorem tendstoUniformly_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) :
    TendstoUniformly
      (fun (r : ℝ) (θ : ℝ) ↦
        diskPoissonIntegral f ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)))
      (fun θ : ℝ ↦ f (θ : AddCircle (2 * Real.pi)))
      (nhdsWithin 1 (Set.Iio 1)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (continuousOn_diskPoissonIntegral hf)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ) < 1 by simp [hδ])] with r hr θ
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr.1.le
  have hr1 : r < 1 := hr.2
  have h1 : _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [_root_.Complex.norm_exp_ofReal_mul_I]
  have h2 : (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) ∈
      Metric.closedBall (0 : ℂ) 1 := by
    simp [abs_of_nonneg hr0, _root_.Complex.norm_exp_ofReal_mul_I, hr1.le]
  have hd : dist (_root_.Complex.exp ((θ : ℂ) * _root_.Complex.I))
      ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) < δ := by
    rw [dist_eq_norm, show _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) -
        (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) =
      ((1 - r : ℝ) : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) by push_cast; ring,
      norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs, _root_.Complex.norm_exp_ofReal_mul_I,
      mul_one, abs_of_pos (sub_pos.mpr hr1)]
    have : 1 - δ < r := (le_max_right _ _).trans_lt hr.1
    linarith
  simpa [diskPoissonIntegral_exp] using hdist _ h1 _ h2 hd

/-- Maximum-principle sup-norm bound on `𝔻̄` for `diskPoissonIntegral f`:
`|diskPoissonIntegral f z| ≤ ‖f‖` for every `f : C(AddCircle (2π), ℝ)` and `z ∈ 𝔻̄`. -/
theorem abs_diskPoissonIntegral_le_norm (f : C(AddCircle (2 * Real.pi), ℝ))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    |diskPoissonIntegral f z| ≤ ‖f‖ := by
  rw [mem_closedBall_zero_iff] at hz
  rcases lt_or_eq_of_le hz with hlt | heq
  · have hpos : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ _root_.poissonKernel 0 z ζ := fun ζ hζ ↦ by
      rw [_root_.poissonKernel_def, sub_zero, sub_zero]
      have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
      exact div_nonneg (by rw [hζ1]; nlinarith [norm_nonneg z]) (sq_nonneg _)
    have hone : Real.circleAverage (fun ζ ↦ _root_.poissonKernel 0 z ζ) 0 1 = 1 := by
      have hhc1 : HarmonicContOnCl (fun _ : ℂ ↦ (1 : ℝ)) (Metric.ball (0 : ℂ) 1) :=
        ⟨harmonicOnNhd_const 1, continuousOn_const⟩
      have h := hhc1.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hlt)
      have hfn : (_root_.poissonKernel 0 z • fun _ : ℂ ↦ (1 : ℝ)) =
          fun ζ ↦ _root_.poissonKernel 0 z ζ := by ext ζ; simp
      rwa [hfn] at h
    rw [diskPoissonIntegral, ite_eq_left hlt,
      Real.circleAverage_def, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hpk_cont : Continuous fun τ : ℝ ↦ _root_.poissonKernel 0 z (circleMap 0 1 τ) := by
      have h1 := (_root_.continuousOn_herglotzRieszKernel_sphere (c := 0) (R := 1)
        (w := z) (by simp [hlt.ne])).comp_continuous
        (by fun_prop : Continuous (circleMap 0 1))
        (fun τ ↦ by simp)
      simpa [Function.comp_def, _root_.poissonKernel_eq_re_herglotzRieszKernel] using
        _root_.Complex.continuous_re.comp h1
    have hf_cont : Continuous fun τ : ℝ ↦
        f (_root_.Complex.arg (circleMap 0 1 τ) : AddCircle (2 * Real.pi)) := by
      have heq' : (fun τ : ℝ ↦ f (_root_.Complex.arg (circleMap 0 1 τ) : AddCircle (2 * Real.pi))) =
          fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) := by
        ext τ; simp [circleMap, arg_coe_exp]
      rw [heq']; exact f.continuous.comp (_root_.AddCircle.continuous_mk' (2 * Real.pi))
    have hle_int : |∫ τ in (0 : ℝ)..2 * Real.pi,
          _root_.poissonKernel 0 z (circleMap 0 1 τ) *
            f (_root_.Complex.arg (circleMap 0 1 τ) : AddCircle (2 * Real.pi))| ≤
        ∫ τ in (0 : ℝ)..2 * Real.pi,
          _root_.poissonKernel 0 z (circleMap 0 1 τ) * ‖f‖ := by
      refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((hpk_cont.mul hf_cont).abs.intervalIntegrable _ _)
          ((hpk_cont.mul continuous_const).intervalIntegrable _ _) fun τ _ ↦ ?_)
      have hnn : 0 ≤ _root_.poissonKernel 0 z (circleMap 0 1 τ) :=
        hpos _ (by simp)
      rw [abs_mul, abs_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
    calc (2 * Real.pi)⁻¹ * |∫ τ in (0 : ℝ)..2 * Real.pi, _|
        ≤ (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..2 * Real.pi,
            _root_.poissonKernel 0 z (circleMap 0 1 τ) * ‖f‖ :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = Real.circleAverage (fun ζ ↦ _root_.poissonKernel 0 z ζ) 0 1 * ‖f‖ := by
          rw [intervalIntegral.integral_mul_const, Real.circleAverage_def, smul_eq_mul, mul_assoc]
      _ = ‖f‖ := by rw [hone, one_mul]
  · rw [diskPoissonIntegral, ite_eq_right (by linarith), ite_eq_left heq]
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _


/-! ### Part 3: Fourier Coefficient Bounds and Radial Coefficients of the Poisson Integral -/

/-- Radial cosine Fourier coefficient `Aₙ(r) = aₙ(θ ↦ u(r e^{iθ}))` of `u : ℂ → ℝ`. -/
def radialCosCoeff (u : ℂ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  realCosCoeff (fun θ : AddCircle (2 * Real.pi) ↦
    u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) n

/-- Radial sine Fourier coefficient `Bₙ(r) = bₙ(θ ↦ u(r e^{iθ}))` of `u : ℂ → ℝ`. -/
def radialSinCoeff (u : ℂ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  realSinCoeff (fun θ : AddCircle (2 * Real.pi) ↦
    u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) n

/-- Characterization of `radialCosCoeff` as `realCosCoeff` along the circle of radius `r`. -/
theorem radialCosCoeff_eq_realCosCoeff (u : ℂ → ℝ) (n : ℕ) (r : ℝ) :
    radialCosCoeff u n r = realCosCoeff (fun θ : AddCircle (2 * Real.pi) ↦
      u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) n := by rfl

/-- Characterization of `radialSinCoeff` as `realSinCoeff` along the circle of radius `r`. -/
theorem radialSinCoeff_eq_realSinCoeff (u : ℂ → ℝ) (n : ℕ) (r : ℝ) :
    radialSinCoeff u n r = realSinCoeff (fun θ : AddCircle (2 * Real.pi) ↦
      u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) n := by rfl

private lemma homeomorphCircle'_coe_exp (τ : ℝ) :
    ((_root_.AddCircle.homeomorphCircle' (τ : AddCircle (2 * Real.pi)) : Circle) : ℂ) =
      _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) := by rfl

/-- Interval-integral formula for `radialCosCoeff u n r`. -/
theorem radialCosCoeff_eq_intervalIntegral (u : ℂ → ℝ) (n : ℕ) (r : ℝ) :
    radialCosCoeff u n r = Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
      u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * Real.cos ((n : ℝ) * τ) :=
  realCosCoeff_eq_intervalIntegral _ n

/-- Interval-integral formula for `radialSinCoeff u n r`. -/
theorem radialSinCoeff_eq_intervalIntegral (u : ℂ → ℝ) (n : ℕ) (r : ℝ) :
    radialSinCoeff u n r = Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
      u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * Real.sin ((n : ℝ) * τ) :=
  realSinCoeff_eq_intervalIntegral _ n

/-- Value of `radialCosCoeff u n r` when `θ ↦ u(r e^{iθ})` is a constant `c`. -/
theorem radialCosCoeff_of_eq_const {u : ℂ → ℝ} {r c : ℝ}
    (h : ∀ τ : ℝ, u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) = c) (n : ℕ) :
    radialCosCoeff u n r = if n = 0 then 2 * c else 0 := by
  have hfn : (fun θ : AddCircle (2 * Real.pi) ↦
      u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) = fun _ ↦ c := by
    ext θ; induction θ using QuotientAddGroup.induction_on with | H τ => exact h τ
  rw [radialCosCoeff, hfn, realCosCoeff_const]

/-- Value of `radialSinCoeff u n r` when `θ ↦ u(r e^{iθ})` is a constant `c`. -/
theorem radialSinCoeff_of_eq_const {u : ℂ → ℝ} {r c : ℝ}
    (h : ∀ τ : ℝ, u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) = c) (n : ℕ) :
    radialSinCoeff u n r = 0 := by
  have hfn : (fun θ : AddCircle (2 * Real.pi) ↦
      u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) = fun _ ↦ c := by
    ext θ; induction θ using QuotientAddGroup.induction_on with | H τ => exact h τ
  rw [radialSinCoeff, hfn, realSinCoeff_const]

/-- At `r = 0`, `radialCosCoeff u n 0` equals `2 * u 0` for `n = 0` and `0` for `n ≥ 1`. -/
theorem radialCosCoeff_zero_right (u : ℂ → ℝ) (n : ℕ) :
    radialCosCoeff u n 0 = if n = 0 then 2 * u 0 else 0 :=
  radialCosCoeff_of_eq_const (fun _ ↦ by simp) n

/-- At `r = 0`, `radialSinCoeff u n 0 = 0` for every `n : ℕ`. -/
@[simp] theorem radialSinCoeff_zero_right (u : ℂ → ℝ) (n : ℕ) : radialSinCoeff u n 0 = 0 :=
  radialSinCoeff_of_eq_const (c := u 0) (fun _ ↦ by simp) n

/-- Congruence of `radialCosCoeff` and `radialSinCoeff` along a circle of radius `r`. -/
theorem radialFourierCoeff_congr {u v : ℂ → ℝ} {r : ℝ}
    (h : ∀ τ : ℝ, u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) =
      v ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) (n : ℕ) :
    radialCosCoeff u n r = radialCosCoeff v n r ∧
      radialSinCoeff u n r = radialSinCoeff v n r := by
  have hfn : (fun θ : AddCircle (2 * Real.pi) ↦
      u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) =
      fun θ ↦ v ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) := by
    ext θ; induction θ using QuotientAddGroup.induction_on with | H τ => exact h τ
  exact ⟨by rw [radialCosCoeff, radialCosCoeff, hfn], by rw [radialSinCoeff, radialSinCoeff, hfn]⟩

/-- Boundary values of `radialCosCoeff` and `radialSinCoeff` at `r = 1`. -/
theorem radialFourierCoeff_one_of_eq {u : ℂ → ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (h : ∀ τ : ℝ, u (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) =
      f (τ : AddCircle (2 * Real.pi))) (n : ℕ) :
    radialCosCoeff u n 1 = realCosCoeff f n ∧ radialSinCoeff u n 1 = realSinCoeff f n := by
  have hfn : (fun θ : AddCircle (2 * Real.pi) ↦
      u (((1 : ℝ) : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) = f := by
    ext θ; induction θ using QuotientAddGroup.induction_on with
    | H τ => rw [_root_.Complex.ofReal_one, one_mul, homeomorphCircle'_coe_exp]; exact h τ
  exact ⟨by rw [radialCosCoeff, hfn], by rw [radialSinCoeff, hfn]⟩

/-- `L¹` bound `|aₙ(f)| ≤ 2 ∫ |f| ∂haarAddCircle` and `|bₙ(f)| ≤ 2 ∫ |f| ∂haarAddCircle`. -/
private lemma abs_realFourierCoeff_le_two_mul_integral_abs {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f (haarAddCircle (T := 2 * Real.pi))) (n : ℕ) :
    |realCosCoeff f n| ≤ 2 * ∫ θ, |f θ| ∂haarAddCircle ∧
      |realSinCoeff f n| ≤ 2 * ∫ θ, |f θ| ∂haarAddCircle := by
  have hbd : ∀ (w : AddCircle (2 * Real.pi) → ℝ), Continuous w → (∀ θ, |w θ| ≤ 1) →
      |2 * ∫ θ, f θ * w θ ∂haarAddCircle| ≤ 2 * ∫ θ, |f θ| ∂haarAddCircle := fun w hw hwb ↦ by
    rw [abs_mul, abs_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) two_pos.le
    have hi : Integrable (fun θ ↦ f θ * w θ) haarAddCircle := by
      simpa [mul_comm] using hf.bdd_mul (c := 1) hw.aestronglyMeasurable
        (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hwb θ)
    exact integral_mono hi.abs hf.abs fun θ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hwb θ)
  refine ⟨?_, ?_⟩
  · rw [realCosCoeff_eq_integral]
    exact hbd _ (continuous_realCosMode n) (abs_realCosMode_le_one n)
  · rw [realSinCoeff_eq_integral]
    exact hbd _ (continuous_realSinMode n) (abs_realSinMode_le_one n)

/-- Uniform-norm bound `|aₙ(f)| ≤ 2 ‖f‖` for `f : C(AddCircle (2π), ℝ)`. -/
theorem abs_realCosCoeff_le_two_mul_norm (f : C(AddCircle (2 * Real.pi), ℝ)) (n : ℕ) :
    |realCosCoeff f n| ≤ 2 * ‖f‖ := by
  have hf : Integrable f (haarAddCircle (T := 2 * Real.pi)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (abs_realFourierCoeff_le_two_mul_integral_abs hf n).1.trans ?_
  gcongr
  exact (integral_mono hf.abs (integrable_const ‖f‖) fun θ ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm θ).trans_eq (by simp)

/-- Uniform-norm bound `|bₙ(f)| ≤ 2 ‖f‖` for `f : C(AddCircle (2π), ℝ)`. -/
theorem abs_realSinCoeff_le_two_mul_norm (f : C(AddCircle (2 * Real.pi), ℝ)) (n : ℕ) :
    |realSinCoeff f n| ≤ 2 * ‖f‖ := by
  have hf : Integrable f (haarAddCircle (T := 2 * Real.pi)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (abs_realFourierCoeff_le_two_mul_integral_abs hf n).2.trans ?_
  gcongr
  exact (integral_mono hf.abs (integrable_const ‖f‖) fun θ ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm θ).trans_eq (by simp)

/-- `L²`-norm bound `|aₙ(f)| ≤ 2 ‖f‖` for `f : Lp ℝ 2 haarAddCircle`. -/
theorem abs_realCosCoeff_le_two_mul_Lp_norm
    (f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) (n : ℕ) :
    |realCosCoeff f n| ≤ 2 * ‖f‖ := by
  have hsq : ∫ θ, (f θ) ^ 2 ∂haarAddCircle = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
  have hp := integral_sq_eq_realCosCoeff_zero_add_tsum (Lp.memLp f)
  rw [hsq] at hp
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rcases n with _ | m
  · have hnn : 0 ≤ (1 / 2 : ℝ) * ∑' k, (realCosCoeff f (k + 1) ^ 2 + realSinCoeff f (k + 1) ^ 2) :=
      mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
    nlinarith
  · have hle : realCosCoeff f (m + 1) ^ 2 + realSinCoeff f (m + 1) ^ 2 ≤
        ∑' k, (realCosCoeff f (k + 1) ^ 2 + realSinCoeff f (k + 1) ^ 2) :=
      (summable_realFourierCoeff_sq (Lp.memLp f)).le_tsum m fun _ _ ↦ by positivity
    nlinarith [sq_nonneg (realCosCoeff f 0), sq_nonneg (realSinCoeff f (m + 1))]

/-- `L²`-norm bound `|bₙ(f)| ≤ 2 ‖f‖` for `f : Lp ℝ 2 haarAddCircle`. -/
theorem abs_realSinCoeff_le_two_mul_Lp_norm
    (f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) (n : ℕ) :
    |realSinCoeff f n| ≤ 2 * ‖f‖ := by
  rcases n with _ | m
  · simp [norm_nonneg]
  · have hsq : ∫ θ, (f θ) ^ 2 ∂haarAddCircle = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
    have hp := integral_sq_eq_realCosCoeff_zero_add_tsum (Lp.memLp f)
    rw [hsq] at hp
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have hle : realCosCoeff f (m + 1) ^ 2 + realSinCoeff f (m + 1) ^ 2 ≤
        ∑' k, (realCosCoeff f (k + 1) ^ 2 + realSinCoeff f (k + 1) ^ 2) :=
      (summable_realFourierCoeff_sq (Lp.memLp f)).le_tsum m fun _ _ ↦ by positivity
    nlinarith [sq_nonneg (realCosCoeff f 0), sq_nonneg (realCosCoeff f (m + 1))]

/-- Radial Fourier coefficients of `diskPoissonIntegral f` for `r ∈ [0, 1]`. -/
theorem radialFourierCoeff_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f (haarAddCircle (T := 2 * Real.pi))) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    radialCosCoeff (diskPoissonIntegral f) 0 r = realCosCoeff f 0 ∧
      ∀ n : ℕ,
        radialCosCoeff (diskPoissonIntegral f) (n + 1) r =
          r ^ (n + 1) * realCosCoeff f (n + 1) ∧
        radialSinCoeff (diskPoissonIntegral f) (n + 1) r =
          r ^ (n + 1) * realSinCoeff f (n + 1) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · simp [radialCosCoeff, radialSinCoeff, diskPoissonIntegral_homeomorphCircle']
  · let g : AddCircle (2 * Real.pi) → ℝ := fun θ ↦
      diskPoissonIntegral f ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))
    let term : ℕ → AddCircle (2 * Real.pi) → ℝ := fun k θ ↦
      r ^ (k + 1) * (realCosCoeff f (k + 1) * realCosMode (k + 1) θ +
        realSinCoeff f (k + 1) * realSinMode (k + 1) θ)
    let S : ℕ → AddCircle (2 * Real.pi) → ℝ := fun N θ ↦
      realCosCoeff f 0 / 2 + ∑ k ∈ Finset.range N, term k θ
    set C := ∫ θ, |f θ| ∂haarAddCircle
    have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
    have hterm_bd : ∀ k θ, |term k θ| ≤ 4 * C * r ^ (k + 1) := fun k θ ↦ by
      obtain ⟨hc, hs⟩ := abs_realFourierCoeff_le_two_mul_integral_abs hf (k + 1)
      dsimp [term]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 _)]
      have h1 : |realCosCoeff f (k + 1) * realCosMode (k + 1) θ +
          realSinCoeff f (k + 1) * realSinMode (k + 1) θ| ≤ 4 * C := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have ha := (mul_le_of_le_one_right (abs_nonneg (realCosCoeff f (k + 1)))
          (abs_realCosMode_le_one (k + 1) θ)).trans hc
        have hb := (mul_le_of_le_one_right (abs_nonneg (realSinCoeff f (k + 1)))
          (abs_realSinMode_le_one (k + 1) θ)).trans hs
        linarith
      nlinarith [pow_nonneg hr.1 (k + 1)]
    have hmaj : Summable fun k : ℕ ↦ 4 * C * r ^ (k + 1) :=
      ((summable_geometric_of_lt_one hr.1 hr1).mul_left (4 * C * r)).congr fun k ↦ by
        rw [pow_succ]; ring
    have hhas : ∀ θ : AddCircle (2 * Real.pi), HasSum (fun k ↦ term k θ)
        (g θ - realCosCoeff f 0 / 2) := fun θ ↦ by
      induction θ using QuotientAddGroup.induction_on with
      | H τ => simpa [term, g, homeomorphCircle'_coe_exp] using
          hasSum_diskPoissonIntegral hf hr.1 hr1 τ
    have hsup : ∀ N θ, |g θ - S N θ| ≤ ∑' k : ℕ, 4 * C * r ^ (k + N + 1) := fun N θ ↦ by
      have hsum_θ : Summable (fun k ↦ term k θ) := (hhas θ).summable
      have hdiff : g θ - S N θ = ∑' k : ℕ, term (k + N) θ := by
        have hsplit := hsum_θ.sum_add_tsum_nat_add N
        rw [(hhas θ).tsum_eq] at hsplit; dsimp [S]; linarith
      rw [hdiff]
      have hsum_sh : Summable (fun k ↦ ‖term (k + N) θ‖) :=
        (summable_nat_add_iff N).mpr hsum_θ.norm
      have hmaj_sh : Summable (fun k ↦ 4 * C * r ^ (k + N + 1)) := by
        simpa [add_assoc] using (summable_nat_add_iff N).mpr hmaj
      have hts : |∑' k : ℕ, term (k + N) θ| ≤ ∑' k : ℕ, ‖term (k + N) θ‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_sh
      exact hts.trans (hsum_sh.tsum_le_tsum
        (fun k ↦ by simpa [Real.norm_eq_abs, add_assoc] using hterm_bd (k + N) θ) hmaj_sh)
    have hS_cont : ∀ N, Continuous (S N) := fun N ↦ by dsimp [S, term]; fun_prop
    have htail0 : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, 4 * C * r ^ (k + N + 1))
        Filter.atTop (nhds 0) := by
      have h' : ∀ N, (∑' k : ℕ, 4 * C * r ^ (k + N + 1)) =
          (∑' k, 4 * C * r ^ (k + 1)) - ∑ k ∈ Finset.range N, 4 * C * r ^ (k + 1) := fun N ↦ by
        have hs := hmaj.sum_add_tsum_nat_add N
        have heq_t : (∑' k, 4 * C * r ^ (k + N + 1)) = ∑' k, 4 * C * r ^ (k + 1 + N) :=
          tsum_congr fun k ↦ by rw [show k + N + 1 = k + 1 + N by omega]
        linarith
      have hsub := (tendsto_const_nhds (x := ∑' k, 4 * C * r ^ (k + 1))).sub
        hmaj.hasSum.tendsto_sum_nat
      rw [sub_self] at hsub
      exact hsub.congr fun N ↦ (h' N).symm
    have hg_cont : Continuous g := by
      refine ((Metric.tendstoUniformly_iff (p := (Filter.atTop : Filter ℕ))).mpr
        fun ε hε ↦ ?_).continuous (Filter.Eventually.of_forall hS_cont).frequently
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail0 ε hε
      filter_upwards [Filter.eventually_ge_atTop N] with K hK θ
      have hnn : 0 ≤ ∑' k : ℕ, 4 * C * r ^ (k + K + 1) :=
        tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hC_nn) (pow_nonneg hr.1 _)
      rw [Real.dist_eq]
      exact (hsup K θ).trans_lt (by simpa [Real.dist_eq, abs_of_nonneg hnn] using hN K hK)
    have hg_int : Integrable g haarAddCircle :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcoeff_lim : ∀ m,
        Filter.Tendsto (fun N ↦ realCosCoeff (S N) m) Filter.atTop (nhds (realCosCoeff g m)) ∧
        Filter.Tendsto (fun N ↦ realSinCoeff (S N) m) Filter.atTop (nhds (realSinCoeff g m)) := by
      intro m
      have htail : Filter.Tendsto (fun N : ℕ ↦ 2 * ∑' k : ℕ, 4 * C * r ^ (k + N + 1))
          Filter.atTop (nhds 0) := by
        simpa using htail0.const_mul 2
      have hbd : ∀ N, |realCosCoeff g m - realCosCoeff (S N) m| ≤
            2 * ∑' k : ℕ, 4 * C * r ^ (k + N + 1) ∧
          |realSinCoeff g m - realSinCoeff (S N) m| ≤
            2 * ∑' k : ℕ, 4 * C * r ^ (k + N + 1) := fun N ↦ by
        have hSi : Integrable (S N) haarAddCircle :=
          (hS_cont N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← realCosCoeff_sub hg_int hSi, ← realSinCoeff_sub hg_int hSi]
        obtain ⟨hc, hs⟩ := abs_realFourierCoeff_le_two_mul_integral_abs (hg_int.sub hSi) m
        have hi_le : (∫ θ, |(g - S N) θ| ∂haarAddCircle) ≤
            ∑' k : ℕ, 4 * C * r ^ (k + N + 1) :=
          (integral_mono (hg_int.sub hSi).abs (integrable_const _) fun θ ↦ hsup N θ).trans_eq
            (by simp)
        exact ⟨hc.trans (mul_le_mul_of_nonneg_left hi_le two_pos.le),
          hs.trans (mul_le_mul_of_nonneg_left hi_le two_pos.le)⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail ε hε
        refine ⟨N, fun K hK ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        have hnn : 0 ≤ ∑' k : ℕ, 4 * C * r ^ (k + K + 1) :=
          tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hC_nn) (pow_nonneg hr.1 _)
        exact (hbd K).1.trans_lt (by simpa [Real.dist_eq, abs_of_nonneg hnn] using hN K hK)
      · rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail ε hε
        refine ⟨N, fun K hK ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        have hnn : 0 ≤ ∑' k : ℕ, 4 * C * r ^ (k + K + 1) :=
          tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hC_nn) (pow_nonneg hr.1 _)
        exact (hbd K).2.trans_lt (by simpa [Real.dist_eq, abs_of_nonneg hnn] using hN K hK)
    have hS_coeff : ∀ N m,
        realCosCoeff (S N) m =
          (if m = 0 then realCosCoeff f 0
            else if m ≤ N then r ^ m * realCosCoeff f m else 0) ∧
        realSinCoeff (S N) m =
          (if m = 0 then 0 else if m ≤ N then r ^ m * realSinCoeff f m else 0) := by
      intro N
      induction N with
      | zero =>
        intro m
        have hS0 : S 0 = fun _ ↦ realCosCoeff f 0 / 2 := by ext θ; simp [S]
        rw [hS0, realCosCoeff_const, realSinCoeff_const]
        rcases m with _ | m
        · simp; ring
        · simp
      | succ N ih =>
        intro m
        have hstep : S (N + 1) = S N +
            ((r ^ (N + 1) * realCosCoeff f (N + 1)) • realCosMode (N + 1) +
              (r ^ (N + 1) * realSinCoeff f (N + 1)) • realSinMode (N + 1)) := by
          ext θ; simp [S, term, Finset.sum_range_succ]; ring
        have hSi : Integrable (S N) haarAddCircle :=
          (hS_cont N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hci := ((memLp_realCosMode 1 (N + 1)).integrable le_rfl).smul
          (r ^ (N + 1) * realCosCoeff f (N + 1))
        have hsi := ((memLp_realSinMode 1 (N + 1)).integrable le_rfl).smul
          (r ^ (N + 1) * realSinCoeff f (N + 1))
        rw [hstep, realCosCoeff_add hSi (hci.add hsi), realCosCoeff_add hci hsi,
          realSinCoeff_add hSi (hci.add hsi), realSinCoeff_add hci hsi,
          realCosCoeff_smul, realCosCoeff_smul, realSinCoeff_smul, realSinCoeff_smul,
          realCosCoeff_realCosMode, realCosCoeff_realSinMode, realSinCoeff_realCosMode,
          realSinCoeff_realSinMode (Nat.succ_pos N), (ih m).1, (ih m).2]
        rcases m with _ | m
        · simp
        · rcases lt_trichotomy (m + 1) (N + 1) with hlt | heq | hgt
          · simp [show m + 1 ≤ N by omega, hlt.le, show N ≠ m by omega]
          · simp [heq]
          · simp [show ¬ m + 1 ≤ N by omega, show ¬ m + 1 ≤ N + 1 by omega,
              show N ≠ m by omega]
    refine ⟨?_, fun n ↦ ⟨?_, ?_⟩⟩
    · refine tendsto_nhds_unique (hcoeff_lim 0).1 ?_
      simp [(hS_coeff _ 0).1]
    · refine tendsto_nhds_unique (hcoeff_lim (n + 1)).1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
      simp [(hS_coeff N (n + 1)).1, hN]
    · refine tendsto_nhds_unique (hcoeff_lim (n + 1)).2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
      simp [(hS_coeff N (n + 1)).2, hN]


end

end Complex

end PaperLib
