module

public import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Bochner's Radial Fourier--Bessel Formula and the Weber--Schafheitlin Power Integral

This module develops Euclidean radial Fourier analysis via Bessel functions of the first kind and
evaluates the convergent and improper Weber--Schafheitlin power integrals of $J_\nu$:

1. **Half-integer identities and ladder derivative (`namespace Real`)**: elementary evaluations
   $\sqrt{x}\,J_{-1/2}(x) = \sqrt{2 / \pi}\,\cos x$ and
   $\sqrt{x}\,J_{1/2}(x) = \sqrt{2 / \pi}\,\sin x$ for $x > 0$, the real-order ladder derivative
   $\frac{d}{dx}\bigl(x^{\nu + 1} J_{\nu + 1}(x)\bigr) = x^{\nu + 1} J_\nu(x)$, and the global
   two-scale bound $|J_\nu(x)| \le C x^\nu (1 + x)^{-\nu - 1/2}$ for $\nu > -1$ and $x > 0$.
2. **Bochner's radial Fourier--Bessel formula (`namespace MeasureTheory`)**: exact evaluation of
   the spherical plane-wave average $\int_{S^{d-1}} e^{i \rho \langle x, u \rangle}\,d\sigma(u)$ on
   any finite-dimensional real inner product space $E$ ($x \ne 0$, $\rho > 0$), together with
   Bochner's radial Fourier--Bessel integral formula and its unitless rescaled form.
3. **Weber--Schafheitlin power integral (`namespace Complex`)**: Lebesgue integrability and exact
   Gamma-ratio evaluation of $\int_0^\infty \rho^\beta J_\nu(\rho)\,d\rho$ on the strip
   $-\nu - 1 < \mathrm{Re}\,\beta < -1 / 2$ ($\nu > -1$), extended by integration by parts to the
   improper integral $\lim_{R \to \infty} \int_0^R \rho^\beta J_\nu(\rho)\,d\rho$ throughout
   $-\nu - 1 < \mathrm{Re}\,\beta < 1 / 2$.

## Main declarations

* `Real.sqrt_mul_besselJ_neg_one_half`, `Real.sqrt_mul_besselJ_one_half`: half-integer evaluations
  of $\sqrt{x}\,J_{\mp 1/2}(x)$ for $x > 0$.
* `Real.hasDerivAt_rpow_mul_besselJ`, `Real.deriv_rpow_mul_besselJ`: upward power-weighted Bessel
  derivative on $(0, \infty)$.
* `Real.exists_abs_besselJ_le_rpow_mul_one_add_rpow`: global two-scale bound on $|J_\nu(x)|$ for
  $\nu > -1$ and $x > 0$.
* `MeasureTheory.integral_toSphere_exp_I_inner`: spherical Fourier--Bessel average on the unit
  sphere of a finite-dimensional real inner product space.
* `MeasureTheory.fourierIntegral_radial_eq_besselJ`,
  `MeasureTheory.fourierIntegral_radial_eq_besselJ_rescaled`: Bochner's radial Fourier--Bessel
  formula and its rescaled form.
* `Complex.integrableOn_cpow_mul_besselJ_Ioi`, `Complex.setIntegral_cpow_mul_besselJ_Ioi`,
  `Complex.tendsto_intervalIntegral_cpow_mul_besselJ`: Lebesgue and improper Weber--Schafheitlin
  power integrals of $J_\nu$.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter IV, Section 3.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, Section 13.24.
* S. G. Samko, A. A. Kilbas, and O. I. Marichev, *Fractional Integrals and Derivatives*, Gordon
  and Breach, 1993, Section 25.
* Nelson Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations*,
  arXiv:2104.01500 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open Complex (I)
open scoped Nat Topology Real ENNReal InnerProductSpace

namespace Real

/-! ### Half-integer Bessel evaluations, upward ladder derivative, and two-scale bound -/

/-- Half-integer Bessel identity $\sqrt{x}\,J_{-1/2}(x) = \sqrt{2 / \pi}\,\cos x$ for $x > 0$. -/
theorem sqrt_mul_besselJ_neg_one_half {x : ℝ} (hx : 0 < x) :
    √x * besselJ (-(1 / 2 : ℝ)) x = √(2 / π) * cos x := by
  have hneg : (-(1 / 2 : ℝ)) = -1 / 2 := by ring
  rw [hneg, besselJ_neg_one_half hx, ← mul_assoc, ← sqrt_mul hx.le]
  congr 2; field_simp [hx.ne', pi_pos.ne']

/-- Half-integer Bessel identity $\sqrt{x}\,J_{1/2}(x) = \sqrt{2 / \pi}\,\sin x$ for $x > 0$. -/
theorem sqrt_mul_besselJ_one_half {x : ℝ} (hx : 0 < x) :
    √x * besselJ (1 / 2 : ℝ) x = √(2 / π) * sin x := by
  rw [besselJ_one_half hx, ← mul_assoc, ← sqrt_mul hx.le]
  congr 2; field_simp [hx.ne', pi_pos.ne']

/-- Upward power-weighted derivative $\frac{d}{dy}\bigl(y^{\nu + 1} J_{\nu + 1}(y)\bigr)\big|_{y=x}
= x^{\nu + 1} J_\nu(x)$ for every real order $\nu$ and $x > 0$. -/
theorem hasDerivAt_rpow_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ (ν + 1) * besselJ (ν + 1) y)
      (x ^ (ν + 1) * besselJ ν x) x := by
  have hrec := two_mul_self_mul_besselJ (ν + 1) x
  have hsub : ν + 1 - 1 = ν := by ring
  have hadd : ν + 1 + 1 = ν + 2 := by ring
  rw [hsub, hadd] at hrec
  have hj2 : besselJ (ν + 2) x = 2 * (ν + 1) / x * besselJ (ν + 1) x - besselJ ν x := by
    have hx' : x * besselJ (ν + 2) x = 2 * (ν + 1) * besselJ (ν + 1) x - x * besselJ ν x := by
      linarith
    calc
      besselJ (ν + 2) x = (x * besselJ (ν + 2) x) / x := by field_simp [hx.ne']
      _ = (2 * (ν + 1) * besselJ (ν + 1) x - x * besselJ ν x) / x := by rw [hx']
      _ = 2 * (ν + 1) / x * besselJ (ν + 1) x - besselJ ν x := by field_simp [hx.ne']
  have hdj : HasDerivAt (besselJ (ν + 1)) (besselJ ν x - (ν + 1) / x * besselJ (ν + 1) x) x :=
    (hasDerivAt_besselJ (ν + 1) hx).congr_deriv (by rw [hadd, hj2]; ring)
  have hdp : HasDerivAt (fun y : ℝ ↦ y ^ (ν + 1)) ((ν + 1) * x ^ ν) x := by
    simpa [add_sub_cancel_right] using hasDerivAt_rpow_const (p := ν + 1) (Or.inl hx.ne')
  refine (hdp.mul hdj).congr_deriv ?_
  rw [rpow_add_one hx.ne' ν]; field_simp [hx.ne']; ring

/-- Derivative formula $\mathrm{deriv}\bigl(y \mapsto y^{\nu + 1} J_{\nu + 1}(y)\bigr)(x) =
x^{\nu + 1} J_\nu(x)$ for $x > 0$. -/
theorem deriv_rpow_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ ↦ y ^ (ν + 1) * besselJ (ν + 1) y) x = x ^ (ν + 1) * besselJ ν x :=
  (hasDerivAt_rpow_mul_besselJ ν hx).deriv

/-- Global two-scale bound on $J_\nu$: for $\nu > -1$, there exists $C > 0$ such that
$|J_\nu(x)| \le C x^\nu (1 + x)^{-\nu - 1/2}$ for all $x > 0$. -/
theorem exists_abs_besselJ_le_rpow_mul_one_add_rpow {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → |besselJ ν x| ≤ C * x ^ ν * (1 + x) ^ (-ν - 1 / 2) := by
  obtain ⟨C, hC, hbound⟩ := PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le hν
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hbound x hx) (rpow_pos_of_pos hx ν).le
  have h2 : x ^ ν * |x ^ (-ν) * besselJ ν x| = |besselJ ν x| := by
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos hx (-ν)), ← mul_assoc, ← rpow_add hx,
      add_neg_cancel, rpow_zero, one_mul]
  linarith

end Real

namespace MeasureTheory

/-! ### Spherical Fourier--Bessel average and Bochner's radial Fourier formula -/

private lemma integrable_even_pow_mul_gaussian (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-t ^ 2)) volume := by
  have hq : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-t ^ 2)) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_rpow hq two_pos).congr_fun
      (fun t _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_two]) measurableSet_Ioi
  have hint_Iio : IntegrableOn (fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-t ^ 2)) (Iio 0) volume := by
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext t; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      measurableEmbedding_neg (f := fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-t ^ 2)) (s := Ioi 0)
    rw [hpre] at hmp
    exact (hmp.mpr hint_Ioi).congr_fun
      (fun t _ ↦ by dsimp only [Function.comp_def]; simp [pow_mul]) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm).union hint_Ioi

private lemma integral_even_pow_mul_gaussian (k : ℕ) :
    ∫ t : ℝ, t ^ (2 * k) * Real.exp (-t ^ 2) = Real.Gamma ((k : ℝ) + 1 / 2) := by
  have hq : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have hpos : ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-t ^ 2) =
      (1 / 2 : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2) := by
    have hcongr : EqOn (fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-t ^ 2))
        (fun t : ℝ ↦ t ^ ((2 * k : ℕ) : ℝ) * Real.exp (-t ^ (2 : ℝ))) (Ioi 0) :=
      fun t _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_rpow_mul_exp_neg_rpow two_pos hq]
    congr 2; push_cast; ring
  have hint := integrable_even_pow_mul_gaussian k
  have hneg : ∫ t in Iic (0 : ℝ), t ^ (2 * k) * Real.exp (-t ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-t ^ 2) := by
    have h1 := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-t ^ 2))
    simp only [neg_zero] at h1
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Iic fun t _ ↦ by simp [pow_mul]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, hneg, hpos]
  ring

private lemma exists_orthonormalBasis_zero_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hd_pos : 0 < d) {v : E} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin d) ℝ E, b ⟨0, hd_pos⟩ = v := by
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let s : Set (Fin d) := {i₀}
  have horth : Orthonormal ℝ (s.domRestrict fun _ : Fin d ↦ v) := by
    rw [orthonormal_iff_ite]; intro x y
    have hxy : x = y := Subtype.ext (x.property.trans y.property.symm)
    subst hxy; simp [hv]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin d) (by simp [hd]) horth
  exact ⟨b, hb i₀ (mem_singleton i₀)⟩

section BochnerRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integral_toSphere_odd_pow_inner_eq_zero (v : E) (k : ℕ) :
    ∫ u : Metric.sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ (2 * k + 1)
      ∂(volume : Measure E).toSphere = 0 := by
  let μ : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun y hy ↦ by simpa using hy
  have hmap : μ.map negS = μ := by
    have h1 := LinearIsometryEquiv.map_toSphere (LinearIsometryEquiv.neg ℝ) (volume : Measure E)
    have h2 : (volume : Measure E).map (LinearIsometryEquiv.neg ℝ) = volume :=
      (LinearIsometryEquiv.measurePreserving (LinearIsometryEquiv.neg ℝ)).map_eq
    simpa [μ, negS, h2] using h1
  have hcont_negS : Continuous negS := continuous_neg.subtype_map fun y hy ↦ by simpa using hy
  have hcont_f : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ (2 * k + 1)) :=
    (continuous_const.inner continuous_subtypeVal).pow (2 * k + 1)
  have heq : ∫ u, ⟪v, (u : E)⟫_ℝ ^ (2 * k + 1) ∂μ = -∫ u, ⟪v, (u : E)⟫_ℝ ^ (2 * k + 1) ∂μ := by
    conv_lhs => rw [← hmap]
    rw [integral_map hcont_negS.aemeasurable hcont_f.aestronglyMeasurable]
    have hodd : ∀ u : Metric.sphere (0 : E) 1,
        ⟪v, (negS u : E)⟫_ℝ ^ (2 * k + 1) = -(⟪v, (u : E)⟫_ℝ ^ (2 * k + 1)) := fun u ↦ by
      change ⟪v, -(u : E)⟫_ℝ ^ (2 * k + 1) = _
      rw [inner_neg_right, Odd.neg_pow ⟨k, rfl⟩]
    simp_rw [hodd, integral_neg]
  linarith

private lemma integral_toSphere_even_pow_inner {v : E} (hv : ‖v‖ = 1) (k : ℕ) :
    ∫ u : Metric.sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ (2 * k)
      ∂(volume : Measure E).toSphere =
      2 * Real.pi ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
        Real.Gamma ((k : ℝ) + (Module.finrank ℝ E : ℝ) / 2) := by
  set d := Module.finrank ℝ E with hd_def
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have : Nontrivial E := ⟨⟨v, 0, hv_ne⟩⟩
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq hd_def.symm hd_pos hv
  let i₀ : Fin d := ⟨0, hd_pos⟩
  change b i₀ = v at hb0
  let e : (Fin d → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume :=
    b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin d))
  let g : Fin d → ℝ → ℝ := fun i t ↦
    if i = i₀ then t ^ (2 * k) * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)
  let F : E → ℝ := fun y ↦ ⟪v, y⟫_ℝ ^ (2 * k) * Real.exp (-‖y‖ ^ 2)
  have hFe : ∀ w : Fin d → ℝ, F (e w) = ∏ i : Fin d, g i (w i) := fun w ↦ by
    have hrepr : b.repr (e w) = WithLp.toLp 2 w := by simp [e]
    have hcoord : ⟪v, e w⟫_ℝ = w i₀ := by rw [← hb0, ← b.repr_apply_apply, hrepr]
    have hnorm : ‖e w‖ ^ 2 = ∑ i : Fin d, (w i) ^ 2 := by
      rw [← b.repr.norm_map (e w), hrepr, EuclideanSpace.norm_sq_eq]; simp
    dsimp only [F]
    rw [hcoord, hnorm, ← Finset.sum_neg_distrib, Real.exp_sum]
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ g i (w i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ Real.exp (-(w i) ^ 2))
        (Finset.mem_univ i₀)]
    simp only [g, ↓reduceIte, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have hg_int : ∀ i : Fin d, Integrable (g i) volume := fun i ↦ by
    dsimp only [g]; split_ifs
    · exact integrable_even_pow_mul_gaussian k
    · simpa using integrable_even_pow_mul_gaussian 0
  have hF_int : Integrable F volume := by
    rw [← he_mp.integrable_comp_emb e.measurableEmbedding]
    have hprod_int : Integrable (fun w : Fin d → ℝ ↦ ∏ i : Fin d, g i (w i)) volume := by
      rw [volume_pi]; exact Integrable.fintype_prod hg_int
    exact hprod_int.congr (Eventually.of_forall fun w ↦ (hFe w).symm)
  have hrect : ∫ y : E, F y =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.pi ^ (((d : ℝ) - 1) / 2) := by
    rw [← he_mp.integral_comp', show (fun w ↦ F (e w)) = fun w ↦ ∏ i, g i (w i) from funext hFe,
      integral_fintype_prod_volume_eq_prod]
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ ∫ t : ℝ, g i t)
      (Finset.mem_univ i₀)]
    have hi₀ : ∫ t : ℝ, g i₀ t = Real.Gamma ((k : ℝ) + 1 / 2) := by
      simpa [g] using integral_even_pow_mul_gaussian k
    have hrest : ∏ i ∈ Finset.univ.erase i₀, ∫ t : ℝ, g i t = Real.pi ^ (((d : ℝ) - 1) / 2) := by
      have heach : ∀ i ∈ Finset.univ.erase i₀, ∫ t : ℝ, g i t = √Real.pi := fun i hi ↦ by
        simpa [g, Finset.ne_of_mem_erase hi] using integral_gaussian (1 : ℝ)
      rw [Finset.prod_congr rfl heach, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le, Nat.cast_sub hd_pos]
      congr 1; ring
    rw [hi₀, hrest]
  have hpolar : ∫ y : E, F y = (1 / 2 * Real.Gamma ((k : ℝ) + (d : ℝ) / 2)) *
      ∫ u : Metric.sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ (2 * k)
        ∂(volume : Measure E).toSphere := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere F hF_int]
    have hslice : EqOn
        (fun r : ℝ ↦ r ^ (d - 1) • ∫ u : Metric.sphere (0 : E) 1, F (r • (u : E))
          ∂(volume : Measure E).toSphere)
        (fun r : ℝ ↦ (r ^ ((2 * k : ℝ) + (d : ℝ) - 1) * Real.exp (-r ^ (2 : ℝ))) *
          ∫ u : Metric.sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ (2 * k)
            ∂(volume : Measure E).toSphere) (Ioi 0) := fun r hr ↦ by
      have hr_pos : 0 < r := hr
      have hFu : ∀ u : Metric.sphere (0 : E) 1,
          F (r • (u : E)) = (r ^ (2 * k) * Real.exp (-r ^ 2)) * ⟪v, (u : E)⟫_ℝ ^ (2 * k) :=
        fun u ↦ by
          dsimp only [F]
          rw [inner_smul_right, mul_pow, norm_smul, Real.norm_of_nonneg hr_pos.le,
            norm_eq_of_mem_sphere u, mul_one]
          ring
      dsimp only [smul_eq_mul]
      simp_rw [hFu, integral_const_mul, ← mul_assoc]
      have hexp : r ^ (d - 1) * r ^ (2 * k) = r ^ ((2 * k : ℝ) + (d : ℝ) - 1) := by
        rw [← pow_add, ← Real.rpow_natCast]; congr 1
        rw [Nat.cast_add, Nat.cast_sub hd_pos, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hexp, Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice, integral_mul_const]
    congr 1
    have hq : -1 < (2 * k : ℝ) + (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [integral_rpow_mul_exp_neg_rpow two_pos hq]; congr 2; ring
  have hGne : Real.Gamma ((k : ℝ) + (d : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      linarith [Nat.cast_pos (α := ℝ).mpr hd_pos, Nat.cast_nonneg (α := ℝ) k])).ne'
  have heq := hpolar.symm.trans hrect
  calc
    ∫ u : Metric.sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ (2 * k) ∂(volume : Measure E).toSphere
        = 2 * ((1 / 2 * Real.Gamma ((k : ℝ) + (d : ℝ) / 2)) *
            ∫ u : Metric.sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ (2 * k)
              ∂(volume : Measure E).toSphere) /
          Real.Gamma ((k : ℝ) + (d : ℝ) / 2) := by field_simp [hGne]
    _ = 2 * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
          Real.Gamma ((k : ℝ) + (d : ℝ) / 2) := by rw [heq]; ring

private lemma factorial_mul_Gamma_add_half (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2) =
      √Real.pi * ((2 * k).factorial : ℝ) / 2 ^ (2 * k) := by
  induction k with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ k ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have h1 : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hassoc : (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) *
        (((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2)) =
        ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1 / 2) *
          ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2)) := by ring
    rw [Nat.factorial_succ, Nat.cast_mul, h1, Real.Gamma_add_one hk_pos.ne',
      hassoc, ih, h2, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; rw [pow_add, pow_add]; field_simp; ring

/-- Spherical plane-wave average on the unit sphere of a finite-dimensional real inner product
space: for $x \ne 0$ and $\rho > 0$,
$\int_{S(0, 1)} e^{i \rho \langle x, u \rangle}\,d\sigma(u) = (2\pi)^{d/2} \rho^{1 - d/2}
\|x\|^{1 - d/2} J_{d/2 - 1}(\rho \|x\|)$ with $d = \mathrm{finrank}_{\mathbb{R}} E$. -/
theorem integral_toSphere_exp_I_inner {x : E} (hx : x ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ u : Metric.sphere (0 : E) 1,
      Complex.exp (Complex.I * ((ρ * ⟪x, (u : E)⟫_ℝ : ℝ) : ℂ))
      ∂(volume : Measure E).toSphere =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ρ ^ (1 - (Module.finrank ℝ E : ℝ) / 2) /
        ‖x‖ ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) *
        Real.besselJ ((Module.finrank ℝ E : ℝ) / 2 - 1) (ρ * ‖x‖) : ℝ) : ℂ) := by
  let μ : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  set d := Module.finrank ℝ E with hd_def
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : E := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hx_pos.ne']
  set a : ℝ := ρ * ‖x‖ with ha_def
  have ha_pos : 0 < a := mul_pos hρ hx_pos
  have hinner : ∀ u : Metric.sphere (0 : E) 1, ρ * ⟪x, (u : E)⟫_ℝ = a * ⟪v, (u : E)⟫_ℝ := fun u ↦ by
    simp only [v, a, inner_smul_left, RCLike.conj_to_real]; field_simp [hx_pos.ne']
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [show μ = (volume : Measure E).toSphere from rfl, TauCeti.toSphere_volume_apply_univ]
    exact ENNReal.ofReal_lt_top⟩
  let term : ℕ → Metric.sphere (0 : E) 1 → ℂ := fun m u ↦
    (I * ((a * ⟪v, (u : E)⟫_ℝ : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)
  have hterm_meas : ∀ m : ℕ, AEStronglyMeasurable (term m) μ :=
    fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)
  have hterm_bound : ∀ m : ℕ, ∀ u : Metric.sphere (0 : E) 1,
      ‖term m u‖ ≤ a ^ m / (m.factorial : ℝ) := fun m u ↦ by
    have hcs : |⟪v, (u : E)⟫_ℝ| ≤ 1 := by
      simpa [hv, norm_eq_of_mem_sphere u] using abs_real_inner_le_norm v (u : E)
    dsimp only [term]
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos, Complex.norm_natCast]
    gcongr; exact mul_le_of_le_one_right ha_pos.le hcs
  have hsum_lint : (∑' m : ℕ, ∫⁻ u, ‖term m u‖ₑ ∂μ) ≠ ⊤ := by
    have hle : (∑' m : ℕ, ∫⁻ u, ‖term m u‖ₑ ∂μ) ≤
        ∑' m : ℕ, ENNReal.ofReal (a ^ m / (m.factorial : ℝ)) * μ univ := by
      gcongr with m
      refine (lintegral_mono fun u ↦ ?_).trans_eq (lintegral_const _)
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hterm_bound m u)
    refine ne_top_of_le_ne_top ?_ hle
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (Real.summable_pow_div_factorial a)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
  have hexp_eq : ∀ u : Metric.sphere (0 : E) 1,
      Complex.exp (I * ((ρ * ⟪x, (u : E)⟫_ℝ : ℝ) : ℂ)) = ∑' m : ℕ, term m u := fun u ↦ by
    rw [hinner u, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp_eq]; rw [integral_tsum hterm_meas hsum_lint]
  have hterm_int : ∀ m : ℕ, ∫ u, term m u ∂μ =
      ((I * (a : ℂ)) ^ m / (m.factorial : ℂ)) * ((∫ u, ⟪v, (u : E)⟫_ℝ ^ m ∂μ : ℝ) : ℂ) :=
    fun m ↦ by
      have hrewrite : ∀ u : Metric.sphere (0 : E) 1,
          term m u = ((I * (a : ℂ)) ^ m / (m.factorial : ℂ)) *
            ((⟪v, (u : E)⟫_ℝ ^ m : ℝ) : ℂ) := fun u ↦ by dsimp only [term]; push_cast; ring
      simp_rw [hrewrite, integral_const_mul]; congr 1; exact integral_ofReal
  simp_rw [hterm_int]
  have htsum_even : HasSum
      (fun k : ℕ ↦ ((I * (a : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ)) *
        ((∫ u, ⟪v, (u : E)⟫_ℝ ^ (2 * k) ∂μ : ℝ) : ℂ))
      ((((2 * Real.pi) ^ ((d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2) /
        ‖x‖ ^ ((d : ℝ) / 2 - 1) * Real.besselJ ((d : ℝ) / 2 - 1) a : ℝ) : ℂ)) := by
    have hmul := Complex.hasSum_ofReal.mpr
      ((Real.hasSum_besselJ ((d : ℝ) / 2 - 1) a).mul_left
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1)))
    convert hmul using 2 with k
    rw [show μ = (volume : Measure E).toSphere from rfl, integral_toSphere_even_pow_inner hv k]
    have hIpow : (I * (a : ℂ)) ^ (2 * k) = (((-1 : ℝ) ^ k * a ^ (2 * k) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul, Complex.I_sq]; push_cast; ring
    rw [hIpow]
    have hcast_eq : ((((-1 : ℝ) ^ k * a ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        (2 * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
          Real.Gamma ((k : ℝ) + (d : ℝ) / 2)) : ℝ) : ℂ) =
        (((-1 : ℝ) ^ k * a ^ (2 * k) : ℝ) : ℂ) / ((2 * k).factorial : ℂ) *
          ((2 * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
            Real.Gamma ((k : ℝ) + (d : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [← hcast_eq]; congr 1
    have hfg := factorial_mul_Gamma_add_half k
    have hspi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hk_fac : ((2 * k).factorial : ℝ) =
        2 ^ (2 * k) * (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2) / √Real.pi := by
      field_simp [hspi_ne] at hfg ⊢; linarith
    have ha_rpow : (a / 2) ^ (2 * (k : ℝ) + ((d : ℝ) / 2 - 1)) =
        a ^ (2 * k) * a ^ ((d : ℝ) / 2 - 1) / (2 ^ (2 * k) * 2 ^ ((d : ℝ) / 2 - 1)) := by
      rw [Real.div_rpow ha_pos.le zero_le_two,
        show (2 : ℝ) * (k : ℝ) + ((d : ℝ) / 2 - 1) = ((2 * k : ℕ) : ℝ) + ((d : ℝ) / 2 - 1) by
          push_cast; ring,
        Real.rpow_add ha_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast]
    have ha_split : a ^ ((d : ℝ) / 2 - 1) = ρ ^ ((d : ℝ) / 2 - 1) * ‖x‖ ^ ((d : ℝ) / 2 - 1) := by
      rw [ha_def, Real.mul_rpow hρ.le hx_pos.le]
    have h2pi : (2 * Real.pi) ^ ((d : ℝ) / 2) =
        2 * 2 ^ ((d : ℝ) / 2 - 1) * Real.pi ^ (((d : ℝ) - 1) / 2) * √Real.pi := by
      rw [Real.mul_rpow zero_le_two Real.pi_pos.le, Real.sqrt_eq_rpow,
        show (2 : ℝ) * 2 ^ ((d : ℝ) / 2 - 1) = 2 ^ (1 + ((d : ℝ) / 2 - 1)) by
          rw [Real.rpow_add two_pos, Real.rpow_one],
        show 1 + ((d : ℝ) / 2 - 1) = (d : ℝ) / 2 by ring,
        mul_assoc, ← Real.rpow_add Real.pi_pos,
        show ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 by ring]
    set Gd := Real.Gamma ((k : ℝ) + (d : ℝ) / 2)
    have hG_arg : Real.Gamma ((k : ℝ) + ((d : ℝ) / 2 - 1) + 1) = Gd :=
      congrArg Real.Gamma (by ring)
    have hrho_inv : ρ ^ (1 - (d : ℝ) / 2) = (ρ ^ ((d : ℝ) / 2 - 1))⁻¹ := by
      rw [← Real.rpow_neg hρ.le]; congr 1; ring
    have hrho_ne : ρ ^ ((d : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2d_ne : (2 : ℝ) ^ ((d : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hx_rpow_ne : ‖x‖ ^ ((d : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hGk_ne : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGd_ne : Gd ≠ 0 := by
      have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
      have hd_pos : 0 < d := Module.finrank_pos
      exact (Real.Gamma_pos_of_pos (by
        linarith [Nat.cast_pos (α := ℝ).mpr hd_pos, Nat.cast_nonneg (α := ℝ) k])).ne'
    rw [ha_rpow, ha_split, hrho_inv, h2pi, hG_arg, hk_fac]
    field_simp [hrho_ne, hspi_ne, h2k_ne, h2d_ne, hx_rpow_ne, hk_ne, hGk_ne, hGd_ne]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ (h : 2 * _ = 2 * _) ↦ by omega
  have hhasSum_all : HasSum
      (fun m : ℕ ↦ ((I * (a : ℂ)) ^ m / (m.factorial : ℂ)) *
        ((∫ u, ⟪v, (u : E)⟫_ℝ ^ m ∂μ : ℝ) : ℂ))
      ((((2 * Real.pi) ^ ((d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2) /
        ‖x‖ ^ ((d : ℝ) / 2 - 1) * Real.besselJ ((d : ℝ) / 2 - 1) a : ℝ) : ℂ)) := by
    refine (hinj.hasSum_iff ?_).mp htsum_even
    intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact False.elim (hm ⟨k, rfl⟩)
    · rw [show μ = (volume : Measure E).toSphere from rfl,
        integral_toSphere_odd_pow_inner_eq_zero v k]; simp
  exact hhasSum_all.tsum_eq

/-- Bochner's radial Fourier--Bessel integral formula on a finite-dimensional real inner product
space $E$ of dimension $d \ge 1$: for an integrable radial profile $\xi \mapsto \phi(\|\xi\|)$ and
$x \ne 0$,
$\int_E \phi(\|\xi\|)\,e^{i \langle x, \xi \rangle}\,d\xi = (2\pi)^{d/2} \|x\|^{1 - d/2}
\int_0^\infty \phi(\rho)\,\rho^{d/2} J_{d/2 - 1}(\rho \|x\|)\,d\rho$. -/
theorem fourierIntegral_radial_eq_besselJ (hE : 1 ≤ Module.finrank ℝ E) {ϕ : ℝ → ℂ}
    (hϕ : Integrable (fun ξ : E ↦ ϕ ‖ξ‖) volume) {x : E} (hx : x ≠ 0) :
    ∫ ξ : E, ϕ ‖ξ‖ * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          ‖x‖ ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) : ℝ) : ℂ) *
        ∫ ρ in Set.Ioi (0 : ℝ),
          ϕ ρ * ((ρ ^ ((Module.finrank ℝ E : ℝ) / 2) *
            Real.besselJ ((Module.finrank ℝ E : ℝ) / 2 - 1) (ρ * ‖x‖) : ℝ) : ℂ) := by
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  set d := Module.finrank ℝ E with hd_def
  let f : E → ℂ := fun ξ ↦ ϕ ‖ξ‖ * Complex.exp (I * (⟪x, ξ⟫_ℝ : ℂ))
  have hf_int : Integrable f volume := by
    have hcont : Continuous (fun ξ : E ↦ Complex.exp (I * (⟪x, ξ⟫_ℝ : ℂ))) := by fun_prop
    refine hϕ.mono (hϕ.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f]; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  change ∫ ξ : E, f ξ = _
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere f hf_int, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  dsimp only [f]
  have hinner_u : ∀ u : Metric.sphere (0 : E) 1,
      ϕ ‖ρ • (u : E)‖ * Complex.exp (I * (⟪x, ρ • (u : E)⟫_ℝ : ℂ)) =
        ϕ ρ * Complex.exp (I * ((ρ * ⟪x, (u : E)⟫_ℝ : ℝ) : ℂ)) := fun u ↦ by
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_eq_of_mem_sphere u, mul_one,
      inner_smul_right, Complex.ofReal_mul]
  simp_rw [hinner_u, integral_const_mul, integral_toSphere_exp_I_inner hx hρ_pos]
  rw [Complex.real_smul]
  have hrpow_comb : (ρ ^ (d - 1) : ℝ) * ρ ^ (1 - (d : ℝ) / 2) = ρ ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ_pos, Nat.cast_sub hE]; congr 1; ring
  have hreal_prod : (ρ ^ (d - 1) : ℝ) *
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1) *
        Real.besselJ ((d : ℝ) / 2 - 1) (ρ * ‖x‖)) =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1)) *
        (ρ ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2 - 1) (ρ * ‖x‖)) := by
    rw [← hrpow_comb]; ring
  have hcast : ((ρ ^ (d - 1) : ℝ) : ℂ) *
      (ϕ ρ * (((2 * Real.pi) ^ ((d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2) /
        ‖x‖ ^ ((d : ℝ) / 2 - 1) * Real.besselJ ((d : ℝ) / 2 - 1) (ρ * ‖x‖) : ℝ) : ℂ)) =
      ϕ ρ * ((((ρ ^ (d - 1) : ℝ) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1) *
          Real.besselJ ((d : ℝ) / 2 - 1) (ρ * ‖x‖)) : ℝ) : ℂ)) := by push_cast; ring
  rw [hcast, hreal_prod]; push_cast; ring

/-- Unitless rescaled form of Bochner's radial Fourier--Bessel formula: substituting
$\rho \mapsto \rho / \|x\|$ yields
$\int_E \phi(\|\xi\|)\,e^{i \langle x, \xi \rangle}\,d\xi = (2\pi)^{d/2} \|x\|^{-d}
\int_0^\infty \phi(\rho / \|x\|)\,\rho^{d/2} J_{d/2 - 1}(\rho)\,d\rho$. -/
theorem fourierIntegral_radial_eq_besselJ_rescaled (hE : 1 ≤ Module.finrank ℝ E) {ϕ : ℝ → ℂ}
    (hϕ : Integrable (fun ξ : E ↦ ϕ ‖ξ‖) volume) {x : E} (hx : x ≠ 0) :
    ∫ ξ : E, ϕ ‖ξ‖ * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          ‖x‖ ^ (Module.finrank ℝ E) : ℝ) : ℂ) *
        ∫ ρ in Set.Ioi (0 : ℝ),
          ϕ (ρ / ‖x‖) * ((ρ ^ ((Module.finrank ℝ E : ℝ) / 2) *
            Real.besselJ ((Module.finrank ℝ E : ℝ) / 2 - 1) ρ : ℝ) : ℂ) := by
  set d := Module.finrank ℝ E with hd_def
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [fourierIntegral_radial_eq_besselJ hE hϕ hx]
  let g : ℝ → ℂ := fun u ↦
    ϕ u * ((u ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2 - 1) (u * ‖x‖) : ℝ) : ℂ)
  have hcomp := integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hx_pos)
  rw [mul_zero, inv_inv] at hcomp
  have hsub : ∫ u in Ioi (0 : ℝ), g u =
      ((‖x‖⁻¹ : ℝ) : ℂ) * ∫ ρ in Ioi (0 : ℝ), g (‖x‖⁻¹ * ρ) := by
    rw [← Complex.real_smul, hcomp, smul_smul, inv_mul_cancel₀ hx_pos.ne', one_smul]
  change (((2 * Real.pi) ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
      (∫ u in Ioi (0 : ℝ), g u) = _
  rw [hsub, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  dsimp only [g]
  have hnorm_pow : ‖x‖ ^ ((d : ℝ) / 2 - 1) * ‖x‖ * ‖x‖ ^ ((d : ℝ) / 2) = ‖x‖ ^ d := by
    rw [← Real.rpow_natCast ‖x‖ d, ← Real.rpow_add_one hx_pos.ne', ← Real.rpow_add hx_pos]
    congr 1; ring
  rw [show ‖x‖⁻¹ * ρ * ‖x‖ = ρ by field_simp [hx_pos.ne'],
    show ‖x‖⁻¹ * ρ = ρ / ‖x‖ by ring, Real.div_rpow hρ_pos.le hx_pos.le]
  have hreal_eq : ((2 * Real.pi) ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1)) * ‖x‖⁻¹ *
      (ρ ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2 - 1) ρ) =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) / ‖x‖ ^ d) *
        (ρ ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2 - 1) ρ) := by
    have h1 : ‖x‖ ^ ((d : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have h2 : ‖x‖ ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [← hnorm_pow]; field_simp [hx_pos.ne', h1, h2]
  have hc1 : (((2 * Real.pi) ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
      ((‖x‖⁻¹ : ℝ) : ℂ) *
      (ϕ (ρ / ‖x‖) * ((ρ ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2) *
        Real.besselJ ((d : ℝ) / 2 - 1) ρ : ℝ) : ℂ)) =
      ϕ (ρ / ‖x‖) * ((((2 * Real.pi) ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2 - 1)) * ‖x‖⁻¹ *
        (ρ ^ ((d : ℝ) / 2) / ‖x‖ ^ ((d : ℝ) / 2) *
          Real.besselJ ((d : ℝ) / 2 - 1) ρ) : ℝ) : ℂ) := by push_cast; ring
  rw [hc1, hreal_eq]; push_cast; ring

end BochnerRadial

end MeasureTheory

namespace Real

/-! ### Weber--Schafheitlin power integral helpers on $(0, \infty)$ -/

private lemma continuousOn_real_besselJ_Ioi (ν : ℝ) : ContinuousOn (Real.besselJ ν) (Ioi 0) :=
  fun _ hρ ↦ (Real.hasDerivAt_besselJ ν hρ).continuousAt.continuousWithinAt

private lemma integrableOn_rpow_mul_abs_besselJ_Ioi {ν q : ℝ} (hν : -1 < ν)
    (hlo : -ν - 1 < q) (hhi : q < -(1 / 2 : ℝ)) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ q * |Real.besselJ ν ρ|) (Ioi 0) volume := by
  obtain ⟨C, _, hbound⟩ := Real.exists_abs_besselJ_le_rpow_mul_one_add_rpow hν
  have ha : 0 < q + ν + 1 := by linarith
  have hb : 0 < -(1 / 2 : ℝ) - q := by linarith
  have hdom : IntegrableOn
      (fun ρ : ℝ ↦ C * (ρ ^ ((q + ν + 1) - 1) * (1 + ρ) ^ (-((q + ν + 1) + (-(1 / 2 : ℝ) - q)))))
      (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow ha hb).const_mul C
  have hcont : ContinuousOn (fun ρ : ℝ ↦ ρ ^ q * |Real.besselJ ν ρ|) (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hρ ↦ Or.inl (mem_Ioi.mp hρ).ne').mul
      (continuousOn_real_besselJ_Ioi ν).abs
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hρ_pos : 0 < ρ := hρ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hρ_pos.le q) (abs_nonneg _))]
  calc
    ρ ^ q * |Real.besselJ ν ρ|
        ≤ ρ ^ q * (C * ρ ^ ν * (1 + ρ) ^ (-ν - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (hbound ρ hρ_pos) (Real.rpow_nonneg hρ_pos.le q)
    _ = C * ((ρ ^ q * ρ ^ ν) * (1 + ρ) ^ (-ν - 1 / 2)) := by ring
    _ = C * (ρ ^ ((q + ν + 1) - 1) * (1 + ρ) ^ (-((q + ν + 1) + (-(1 / 2 : ℝ) - q)))) := by
      congr 1; rw [← Real.rpow_add hρ_pos]; congr 1 <;> congr 1 <;> ring

private lemma real_beta_integral_Ioo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have hscaled := Complex.betaIntegral_scaled (p : ℂ) (q : ℂ) one_pos
  rw [Complex.ofReal_one, Complex.one_cpow, one_mul,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hp) (by simpa using hq),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    at hscaled
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1))
      (fun t : ℝ ↦ ((t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℂ)) (Ioo 0 1) := fun t ht ↦ by
    dsimp only
    rw [show ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      show ((q : ℂ) - 1) = ((q - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
      Complex.ofReal_mul]
  have hof : (∫ t in Ioo (0 : ℝ) 1, ((t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℂ)) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℂ) := integral_ofReal
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, hof] at hscaled
  exact Complex.ofReal_injective (by push_cast; exact hscaled)

private lemma setIntegral_rpow_mul_besselJ_Ioi_of_gt_one {μ γ : ℝ} (hμ : 1 < μ)
    (hlo : -μ - 1 < γ) (hhi : γ < -(3 / 2 : ℝ)) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ γ * Real.besselJ μ ρ =
      2 ^ γ * Real.Gamma ((μ + γ + 1) / 2) / Real.Gamma ((μ - γ + 1) / 2) := by
  set a : ℝ := (μ + γ + 1) / 2
  set b : ℝ := (μ - γ + 1) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_gt_one : 1 < b := by dsimp [b]; linarith
  have hb_pos : 0 < b := zero_lt_one.trans hb_gt_one
  have hab : a + b = μ + 1 := by dsimp [a, b]; ring
  have hGb_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb_pos
  have hratio_le : ∀ k : ℕ, Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ)) ≤
      Real.Gamma a / Real.Gamma (μ + 1) := fun k ↦ by
    have hak_pos : 0 < a + (k : ℝ) := by positivity
    have hbk := real_beta_integral_Ioo hak_pos hb_pos
    have hb0 := real_beta_integral_Ioo ha_pos hb_pos
    rw [show a + (k : ℝ) + b = μ + 1 + (k : ℝ) by linarith] at hbk
    rw [hab] at hb0
    have hle_int : ∫ t in Ioo (0 : ℝ) 1, t ^ (a + (k : ℝ) - 1) * (1 - t) ^ (b - 1) ≤
        ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      refine setIntegral_mono_on
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hak_pos, hb_pos⟩)
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha_pos, hb_pos⟩)
        measurableSet_Ioo fun t ht ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
            (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    rw [hbk, hb0] at hle_int
    exact le_of_mul_le_mul_left
      (by linarith [show Real.Gamma b * (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ))) =
            Real.Gamma (a + (k : ℝ)) * Real.Gamma b / Real.Gamma (μ + 1 + (k : ℝ)) by ring,
          show Real.Gamma b * (Real.Gamma a / Real.Gamma (μ + 1)) =
            Real.Gamma a * Real.Gamma b / Real.Gamma (μ + 1) by ring]) hGb_pos
  have hdamped : ∀ {ε : ℝ}, 0 < ε →
      ∫ ρ in Ioi (0 : ℝ), Real.exp (-ε * ρ ^ 2) * (ρ ^ γ * Real.besselJ μ ρ) =
        (2 ^ γ / Real.Gamma b) * ∫ u in Ioi (0 : ℝ),
          Set.indicator (Ioo 0 (1 / (4 * ε)))
            (fun u : ℝ ↦ u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u)) u := by
    intro ε hε
    set X : ℝ := 1 / (4 * ε) with hX_def
    have hX_pos : 0 < X := by positivity
    let ftermAbs : ℕ → ℝ → ℝ := fun k ρ ↦
      (2 ^ (2 * (k : ℝ) + μ) * (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + μ + 1))⁻¹ *
        (ρ ^ (2 * (k : ℝ) + μ + γ) * Real.exp (-ε * ρ ^ (2 : ℝ)))
    let fterm : ℕ → ℝ → ℝ := fun k ρ ↦ (-1 : ℝ) ^ k * ftermAbs k ρ
    have hftermAbs_int : ∀ k : ℕ, IntegrableOn (ftermAbs k) (Ioi 0) volume := fun k ↦
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) two_pos hε).const_mul _
    have hfterm_int : ∀ k : ℕ, IntegrableOn (fterm k) (Ioi 0) volume :=
      fun k ↦ (hftermAbs_int k).const_mul _
    have hftermAbs_eval : ∀ k : ℕ, ∫ ρ in Ioi (0 : ℝ), ftermAbs k ρ =
        2 ^ (-μ - 1) * ε ^ (-a) *
          (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ))) *
          (X ^ k / (k.factorial : ℝ)) := fun k ↦ by
      have hqk : -1 < 2 * (k : ℝ) + μ + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp only [ftermAbs]
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos hqk hε,
        show (2 * (k : ℝ) + μ + γ + 1) / 2 = a + (k : ℝ) by dsimp [a]; ring,
        show -(2 * (k : ℝ) + μ + γ + 1) / 2 = -a - (k : ℝ) by dsimp [a]; ring,
        show (k : ℝ) + μ + 1 = μ + 1 + (k : ℝ) by ring]
      have h2pow : (2 : ℝ) ^ (2 * (k : ℝ) + μ) * 2 = 2 ^ (μ + 1) * 4 ^ k := by
        rw [Real.rpow_add two_pos,
          show (2 : ℝ) ^ (2 * (k : ℝ)) = (4 : ℝ) ^ k by
            rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, pow_mul]; norm_num,
          Real.rpow_add_one two_pos.ne']; ring
      have heps : ε ^ (-a - (k : ℝ)) = ε ^ (-a) * (ε ^ k)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_neg hε.le (k : ℝ), Real.rpow_natCast]
      have hXk : X ^ k = (4 ^ k * ε ^ k)⁻¹ := by rw [hX_def, one_div, inv_pow, mul_pow]
      have h2m_inv : (2 ^ (μ + 1))⁻¹ = (2 : ℝ) ^ (-μ - 1) := by
        rw [← Real.rpow_neg zero_le_two]; congr 1; ring
      have h2ne : (2 : ℝ) ^ (μ + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have h4ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hene : ε ^ k ≠ 0 := pow_ne_zero _ hε.ne'
      have hkne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hGne : Real.Gamma (μ + 1 + (k : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
      rw [heps, hXk, ← h2m_inv, show (2 : ℝ) ^ (2 * (k : ℝ) + μ) = 2 ^ (μ + 1) * 4 ^ k / 2 by
        linarith]
      field_simp [h2ne, h4ne, hene, hkne, hGne]
    have hfterm_norm_sum : Summable (fun k : ℕ ↦ ∫ ρ in Ioi (0 : ℝ), ‖fterm k ρ‖) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial X).mul_left
          (2 ^ (-μ - 1) * ε ^ (-a) * (Real.Gamma a / Real.Gamma (μ + 1))))
      have hGk_pos : 0 < Real.Gamma ((k : ℝ) + μ + 1) :=
        Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hcongr_norm : EqOn (fun ρ : ℝ ↦ ‖fterm k ρ‖) (ftermAbs k) (Ioi 0) := fun ρ hρ ↦ by
        have hρ_pos : 0 < ρ := hρ
        dsimp only [fterm, ftermAbs]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (mul_pos (inv_pos.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
            (Nat.cast_pos.mpr (Nat.factorial_pos k))) hGk_pos))
            (mul_pos (Real.rpow_pos_of_pos hρ_pos _) (Real.exp_pos _)))]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_norm, hftermAbs_eval k]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hratio_le k)
          (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hε.le _))) (by positivity)
    have hlint_ne_top : (∑' k : ℕ, ∫⁻ ρ in Ioi (0 : ℝ), ‖fterm k ρ‖ₑ) ≠ ⊤ := by
      simp_rw [fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hfterm_int k)).symm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) hfterm_norm_sum]
      exact ENNReal.ofReal_ne_top
    have hsum_pt : EqOn (fun ρ : ℝ ↦ Real.exp (-ε * ρ ^ 2) * (ρ ^ γ * Real.besselJ μ ρ))
        (fun ρ : ℝ ↦ ∑' k : ℕ, fterm k ρ) (Ioi 0) := fun ρ hρ ↦ by
      have hρ_pos : 0 < ρ := hρ
      have hbessel := (Real.hasSum_besselJ μ ρ).mul_left (Real.exp (-ε * ρ ^ 2) * ρ ^ γ)
      dsimp only
      rw [← mul_assoc, ← hbessel.tsum_eq]
      congr 1 with k
      have hrp : ρ ^ (2 * (k : ℝ) + μ + γ) = ρ ^ γ * ρ ^ (2 * (k : ℝ) + μ) := by
        rw [← Real.rpow_add hρ_pos]; congr 1; ring
      dsimp only [fterm, ftermAbs]
      rw [Real.div_rpow hρ_pos.le zero_le_two, Real.rpow_two, hrp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsum_pt,
      integral_tsum (fun k ↦ (hfterm_int k).aestronglyMeasurable) hlint_ne_top]
    have hterm_eval : ∀ k : ℕ, ∫ ρ in Ioi (0 : ℝ), fterm k ρ =
        2 ^ (-μ - 1) * ε ^ (-a) * ((-X) ^ k / (k.factorial : ℝ) *
          (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ)))) := fun k ↦ by
      dsimp only [fterm]
      rw [integral_const_mul, hftermAbs_eval k, neg_eq_neg_one_mul X, mul_pow]
      ring
    simp_rw [hterm_eval]; rw [tsum_mul_left]
    let gtermAbs : ℕ → ℝ → ℝ := fun k t ↦
      (X ^ k / (k.factorial : ℝ)) * (t ^ (a + (k : ℝ) - 1) * (1 - t) ^ (b - 1))
    let gterm : ℕ → ℝ → ℝ := fun k t ↦ (-1 : ℝ) ^ k * gtermAbs k t
    have hgtermAbs_int : ∀ k : ℕ, IntegrableOn (gtermAbs k) (Ioo 0 1) volume := fun k ↦
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, hb_pos⟩).const_mul _
    have hgterm_int : ∀ k : ℕ, IntegrableOn (gterm k) (Ioo 0 1) volume :=
      fun k ↦ (hgtermAbs_int k).const_mul _
    have hgtermAbs_eval : ∀ k : ℕ, ∫ t in Ioo (0 : ℝ) 1, gtermAbs k t =
        Real.Gamma b * (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ))) *
          (X ^ k / (k.factorial : ℝ)) := fun k ↦ by
      dsimp only [gtermAbs]
      rw [integral_const_mul, real_beta_integral_Ioo (by positivity) hb_pos,
        show a + (k : ℝ) + b = μ + 1 + (k : ℝ) by linarith]; ring
    have hgterm_norm_sum : Summable (fun k : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖gterm k t‖) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial X).mul_left
          (Real.Gamma b * (Real.Gamma a / Real.Gamma (μ + 1))))
      have hcongr_gnorm : EqOn (fun t : ℝ ↦ ‖gterm k t‖) (gtermAbs k) (Ioo 0 1) := fun t ht ↦ by
        dsimp only [gterm, gtermAbs]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg ht.1.le _)
              (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)))]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_gnorm, hgtermAbs_eval k]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hratio_le k) hGb_pos.le) (by positivity)
    have hglint_ne_top : (∑' k : ℕ, ∫⁻ t in Ioo (0 : ℝ) 1, ‖gterm k t‖ₑ) ≠ ⊤ := by
      simp_rw [fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hgterm_int k)).symm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) hgterm_norm_sum]
      exact ENNReal.ofReal_ne_top
    have hgsum_pt : EqOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.exp (-X * t))
        (fun t : ℝ ↦ ∑' k : ℕ, gterm k t) (Ioo 0 1) := fun t ht ↦ by
      dsimp only
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only; rw [← tsum_mul_left]
      congr 1 with k
      dsimp only [gterm, gtermAbs]
      rw [show -X * t = (-1 : ℝ) * X * t by ring, mul_pow, mul_pow, ← Real.rpow_natCast t k,
        show (t ^ (a - 1) * (1 - t) ^ (b - 1)) * ((-1 : ℝ) ^ k * X ^ k * t ^ (k : ℝ) /
          (k.factorial : ℝ)) = (-1 : ℝ) ^ k * ((X ^ k / (k.factorial : ℝ)) *
            ((t ^ (a - 1) * t ^ (k : ℝ)) * (1 - t) ^ (b - 1))) by ring,
        ← Real.rpow_add ht.1, show a - 1 + (k : ℝ) = a + (k : ℝ) - 1 by ring]
    have hbeta_series : ∫ t in Ioo (0 : ℝ) 1,
        t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.exp (-X * t) = Real.Gamma b * ∑' k : ℕ,
          (-X) ^ k / (k.factorial : ℝ) *
            (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ))) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hgsum_pt,
        integral_tsum (fun k ↦ (hgterm_int k).aestronglyMeasurable) hglint_ne_top]
      have hgeval : ∀ k : ℕ, ∫ t in Ioo (0 : ℝ) 1, gterm k t =
          Real.Gamma b * ((-X) ^ k / (k.factorial : ℝ) *
            (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ)))) := fun k ↦ by
        dsimp only [gterm]
        rw [integral_const_mul, hgtermAbs_eval k, neg_eq_neg_one_mul X, mul_pow]; ring
      simp_rw [hgeval, tsum_mul_left]
    have hrescale : ∫ t in Ioo (0 : ℝ) 1,
        t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.exp (-X * t) =
        X ^ (-a) * ∫ u in Ioi (0 : ℝ), Set.indicator (Ioo 0 X)
          (fun u : ℝ ↦ u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u)) u := by
      let hfun : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.exp (-X * t)
      have hcomp := intervalIntegral.integral_comp_mul_left
        (a := (0 : ℝ)) (b := X) (f := hfun) (inv_ne_zero hX_pos.ne')
      rw [mul_zero, inv_mul_cancel₀ hX_pos.ne', inv_inv, smul_eq_mul] at hcomp
      have hIoo1 : ∫ t in Ioo (0 : ℝ) 1, hfun t = X⁻¹ * ∫ u in Ioo (0 : ℝ) X, hfun (X⁻¹ * u) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hX_pos.le,
          hcomp, ← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul]
      have hcongr_u : EqOn (fun u : ℝ ↦ hfun (X⁻¹ * u))
          (fun u : ℝ ↦ X ^ (1 - a) *
            (u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u))) (Ioo 0 X) := fun u hu ↦ by
        dsimp only [hfun]
        rw [Real.mul_rpow (inv_nonneg.mpr hX_pos.le) hu.1.le, Real.inv_rpow hX_pos.le,
          ← Real.rpow_neg hX_pos.le, show -(a - 1) = 1 - a by ring,
          show -X * (X⁻¹ * u) = -u by field_simp [hX_pos.ne'],
          show X⁻¹ = 4 * ε by rw [hX_def, one_div, inv_inv]]
        ring
      have hsub_ioo : Ioo (0 : ℝ) X ⊆ Ioi 0 := fun _ hu ↦ hu.1
      have hind_eq : ∫ u in Ioi (0 : ℝ), Set.indicator (Ioo 0 X)
          (fun u : ℝ ↦ u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u)) u =
          ∫ u in Ioo (0 : ℝ) X, u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u) := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_ioo]
      change ∫ t in Ioo (0 : ℝ) 1, hfun t = _
      rw [hIoo1, setIntegral_congr_fun measurableSet_Ioo hcongr_u, integral_const_mul,
        hind_eq, ← mul_assoc]
      congr 1; rw [← Real.rpow_neg_one X, ← Real.rpow_add hX_pos]; congr 1; ring
    have htsum_eq : (∑' k : ℕ, (-X) ^ k / (k.factorial : ℝ) *
        (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ)))) =
        (X ^ (-a) / Real.Gamma b) * ∫ u in Ioi (0 : ℝ), Set.indicator (Ioo 0 X)
          (fun u : ℝ ↦ u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u)) u := by
      have hcomb := hbeta_series.symm.trans hrescale
      have hGb_ne : Real.Gamma b ≠ 0 := hGb_pos.ne'
      calc
        (∑' k : ℕ, (-X) ^ k / (k.factorial : ℝ) *
            (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ))))
          = (Real.Gamma b * ∑' k : ℕ, (-X) ^ k / (k.factorial : ℝ) *
              (Real.Gamma (a + (k : ℝ)) / Real.Gamma (μ + 1 + (k : ℝ)))) / Real.Gamma b := by
            field_simp [hGb_ne]
        _ = _ := by rw [hcomb]; ring
    rw [htsum_eq, ← mul_assoc]; congr 1
    have hX_pow : X ^ (-a) = 2 ^ (2 * a) * ε ^ a := by
      rw [hX_def, one_div, ← Real.rpow_neg_one (4 * ε), ← Real.rpow_mul (by positivity),
        neg_one_mul, neg_neg, Real.mul_rpow (by norm_num) hε.le,
        show (4 : ℝ) ^ a = 2 ^ (2 * a) by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]]
    have h2_comb : (2 : ℝ) ^ (-μ - 1) * 2 ^ (2 * a) = 2 ^ γ := by
      rw [← Real.rpow_add two_pos]; congr 1; dsimp [a]; ring
    have heps_comb : ε ^ (-a) * ε ^ a = 1 := by
      rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    rw [hX_pow, show 2 ^ (-μ - 1) * ε ^ (-a) * (2 ^ (2 * a) * ε ^ a / Real.Gamma b) =
      ((2 ^ (-μ - 1) * 2 ^ (2 * a)) * (ε ^ (-a) * ε ^ a)) / Real.Gamma b by ring,
      h2_comb, heps_comb, mul_one]
  have hlim_lhs : Tendsto
      (fun ε : ℝ ↦ ∫ ρ in Ioi (0 : ℝ), Real.exp (-ε * ρ ^ 2) * (ρ ^ γ * Real.besselJ μ ρ))
      (𝓝[>] 0) (𝓝 (∫ ρ in Ioi (0 : ℝ), ρ ^ γ * Real.besselJ μ ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ρ : ℝ ↦ ρ ^ γ * |Real.besselJ μ ρ|) ?_ ?_
      (integrableOn_rpow_mul_abs_besselJ_Ioi (by linarith) hlo (by linarith)) ?_
    · exact eventually_nhdsWithin_of_forall fun ε _ ↦ ContinuousOn.aestronglyMeasurable
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
          ((continuousOn_id.rpow_const fun _ hρ ↦ Or.inl (mem_Ioi.mp hρ).ne').mul
            (continuousOn_real_besselJ_Ioi μ))) measurableSet_Ioi
    · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hρ _)]
      exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hρ.le _) (abs_nonneg _))
        (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ _
      have hc : Continuous (fun ε : ℝ ↦ Real.exp (-ε * ρ ^ 2)) := by fun_prop
      simpa using ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).mul_const
        (ρ ^ γ * Real.besselJ μ ρ)
  have hlim_rhs_int : Tendsto
      (fun ε : ℝ ↦ ∫ u in Ioi (0 : ℝ), Set.indicator (Ioo 0 (1 / (4 * ε)))
        (fun u : ℝ ↦ u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u)) u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u))) := by
    have hdom_u : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_rpow (by linarith : -1 < a - 1) one_pos).congr_fun
        (fun u _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) ?_ ?_ hdom_u ?_
    · refine eventually_nhdsWithin_of_forall fun ε _ ↦ ?_
      have hcont_ioo : ContinuousOn
          (fun u : ℝ ↦ u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u))
          (Ioo 0 (1 / (4 * ε))) :=
        ((continuousOn_id.rpow_const
          fun _ (hu : _ ∈ Ioo 0 (1 / (4 * ε))) ↦ Or.inl hu.1.ne').mul
          ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
            fun _ _ ↦ Or.inr (by linarith))).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn
      exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hcont_ioo.aestronglyMeasurable measurableSet_Ioo)).restrict
    · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu_pos : 0 < u)
      by_cases hmem : u ∈ Ioo 0 (1 / (4 * ε))
      · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs]
        have hlt := hmem.2; rw [lt_div_iff₀ (by positivity)] at hlt
        have h4eu : 0 < 4 * ε * u := by positivity
        have h1sub_nn : 0 ≤ 1 - 4 * ε * u := by linarith
        have hrpow_le : (1 - 4 * ε * u) ^ (b - 1) ≤ 1 :=
          Real.rpow_le_one h1sub_nn (by linarith) (by linarith)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
          (Real.rpow_nonneg h1sub_nn _)) (Real.exp_pos _).le)]
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hu_pos.le _)) (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu_pos : 0 < u)
      have hc : ContinuousAt (fun ε : ℝ ↦ (1 - 4 * ε * u) ^ (b - 1)) 0 :=
        ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inr (by linarith))
      have hcont_lim : Tendsto
          (fun ε : ℝ ↦ u ^ (a - 1) * (1 - 4 * ε * u) ^ (b - 1) * Real.exp (-u))
          (𝓝[>] 0) (𝓝 (u ^ (a - 1) * Real.exp (-u))) := by
        simpa using (((hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul
          (u ^ (a - 1))).mul_const (Real.exp (-u)))
      refine hcont_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (4 * u))] with ε hε
      have hmem : u ∈ Ioo 0 (1 / (4 * ε)) := by
        refine ⟨hu_pos, ?_⟩
        rw [lt_div_iff₀ (by linarith [hε.1])]
        have hlt := hε.2; rw [lt_div_iff₀ (by positivity)] at hlt; linarith
      rw [Set.indicator_of_mem hmem]
  have hGamma_a : ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) = Real.Gamma a := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun u _ ↦ show u ^ (a - 1) * Real.exp (-u) = u ^ (a - 1) * Real.exp (-u ^ (1 : ℝ)) by
        rw [Real.rpow_one]),
      integral_rpow_mul_exp_neg_rpow one_pos (by linarith : -1 < a - 1)]
    simp
  rw [hGamma_a] at hlim_rhs_int
  have hlim_rhs : Tendsto
      (fun ε : ℝ ↦ ∫ ρ in Ioi (0 : ℝ), Real.exp (-ε * ρ ^ 2) * (ρ ^ γ * Real.besselJ μ ρ))
      (𝓝[>] 0) (𝓝 (2 ^ γ * Real.Gamma a / Real.Gamma b)) := by
    have hmul := hlim_rhs_int.const_mul (2 ^ γ / Real.Gamma b)
    rw [show (2 ^ γ / Real.Gamma b) * Real.Gamma a = 2 ^ γ * Real.Gamma a / Real.Gamma b by ring]
      at hmul
    exact hmul.congr' (eventually_nhdsWithin_of_forall fun _ hε ↦ (hdamped hε).symm)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end Real

namespace Complex

/-! ### Complex Weber--Schafheitlin power integral of $J_\nu$ -/

/-- Lebesgue integrability of $\rho \mapsto \rho^\beta J_\nu(\rho)$ on $(0, \infty)$ when
$-\nu - 1 < \mathrm{Re}\,\beta < -1 / 2$. -/
theorem integrableOn_cpow_mul_besselJ_Ioi {ν : ℝ} {β : ℂ}
    (hlo : -ν - 1 < β.re) (hhi : β.re < -(1 / 2 : ℝ)) :
    IntegrableOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ)) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ)) (Ioi 0) :=
    (ContinuousOn.mul (fun _ hρ ↦ (ContinuousAt.cpow continuous_ofReal.continuousAt
      continuousAt_const (ofReal_mem_slitPlane.mpr hρ)).continuousWithinAt)
      (continuous_ofReal.comp_continuousOn (Real.continuousOn_real_besselJ_Ioi ν)))
  refine Integrable.mono' (Real.integrableOn_rpow_mul_abs_besselJ_Ioi (by linarith) hlo hhi)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hρ, norm_real, Real.norm_eq_abs]

private lemma norm_log_mul_cpow_le {δ : ℝ} (hδ : 0 < δ) {γ₀ γ : ℂ}
    (hγ : γ ∈ Metric.ball γ₀ δ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖Complex.log (ρ : ℂ) * (ρ : ℂ) ^ γ‖ ≤
      δ⁻¹ * (ρ ^ (γ₀.re - 2 * δ) + ρ ^ (γ₀.re + 2 * δ)) := by
  have hγ' : ‖γ - γ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hγ
  have hre_abs : |γ.re - γ₀.re| < δ := by
    simpa [sub_re] using (abs_re_le_norm (γ - γ₀)).trans_lt hγ'
  have hre_lo : γ₀.re - δ ≤ γ.re := by linarith [abs_lt.mp hre_abs]
  have hre_hi : γ.re ≤ γ₀.re + δ := by linarith [abs_lt.mp hre_abs]
  rw [norm_mul, ← ofReal_log hρ.le, norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hρ]
  have hexp_bound : δ * |Real.log ρ| ≤ Real.exp (δ * |Real.log ρ|) := by
    linarith [Real.add_one_le_exp (δ * |Real.log ρ|)]
  rcases le_or_gt 1 ρ with hρ1 | hρ1
  · rw [abs_of_nonneg (Real.log_nonneg hρ1)] at hexp_bound ⊢
    have hlog_le : Real.log ρ ≤ δ⁻¹ * ρ ^ δ := by
      rw [Real.rpow_def_of_pos hρ, mul_comm (Real.log ρ) δ]
      exact (le_inv_mul_iff₀ hδ).mpr hexp_bound
    calc
      Real.log ρ * ρ ^ γ.re ≤ (δ⁻¹ * ρ ^ δ) * ρ ^ (γ₀.re + δ) :=
        mul_le_mul hlog_le (Real.rpow_le_rpow_of_exponent_le hρ1 hre_hi)
          (Real.rpow_nonneg hρ.le _) (by positivity)
      _ = δ⁻¹ * ρ ^ (γ₀.re + 2 * δ) := by rw [mul_assoc, ← Real.rpow_add hρ]; congr 2; ring
      _ ≤ δ⁻¹ * (ρ ^ (γ₀.re - 2 * δ) + ρ ^ (γ₀.re + 2 * δ)) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.rpow_nonneg hρ.le _)) (inv_nonneg.mpr hδ.le)
  · rw [abs_of_nonpos (Real.log_nonpos hρ.le hρ1.le)] at hexp_bound ⊢
    have hlog_le : -Real.log ρ ≤ δ⁻¹ * ρ ^ (-δ) := by
      rw [Real.rpow_def_of_pos hρ, show Real.log ρ * (-δ) = δ * (-Real.log ρ) by ring]
      exact (le_inv_mul_iff₀ hδ).mpr hexp_bound
    calc
      (-Real.log ρ) * ρ ^ γ.re ≤ (δ⁻¹ * ρ ^ (-δ)) * ρ ^ (γ₀.re - δ) :=
        mul_le_mul hlog_le (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hre_lo)
          (Real.rpow_nonneg hρ.le _) (by positivity)
      _ = δ⁻¹ * ρ ^ (γ₀.re - 2 * δ) := by rw [mul_assoc, ← Real.rpow_add hρ]; congr 2; ring
      _ ≤ δ⁻¹ * (ρ ^ (γ₀.re - 2 * δ) + ρ ^ (γ₀.re + 2 * δ)) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.rpow_nonneg hρ.le _)) (inv_nonneg.mpr hδ.le)

private lemma analyticOnNhd_setIntegral_cpow_mul_besselJ {μ : ℝ} (hμ : -1 < μ) :
    AnalyticOnNhd ℂ
      (fun γ : ℂ ↦ ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ γ * (Real.besselJ μ ρ : ℂ))
      {γ : ℂ | -μ - 1 < γ.re ∧ γ.re < -(1 / 2 : ℝ)} := by
  let U : Set ℂ := {γ : ℂ | -μ - 1 < γ.re ∧ γ.re < -(1 / 2 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  refine DifferentiableOn.analyticOnNhd (fun γ₀ hγ₀ ↦ ?_) hU_open
  let δ : ℝ := min (γ₀.re - (-μ - 1)) (-(1 / 2 : ℝ) - γ₀.re) / 4
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (lt_min (sub_pos.mpr hγ₀.1) (sub_pos.mpr hγ₀.2)) (by norm_num)
  have hlo_δ : -μ - 1 < γ₀.re - 2 * δ := by
    have h1 : δ ≤ (γ₀.re - (-μ - 1)) / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hhi_δ : γ₀.re + 2 * δ < -(1 / 2 : ℝ) := by
    have h2 : δ ≤ (-(1 / 2 : ℝ) - γ₀.re) / 4 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball γ₀ δ)
    (F := fun γ ρ ↦ (ρ : ℂ) ^ γ * (Real.besselJ μ ρ : ℂ))
    (F' := fun γ ρ ↦ Complex.log (ρ : ℂ) * (ρ : ℂ) ^ γ * (Real.besselJ μ ρ : ℂ))
    (bound := fun ρ ↦ δ⁻¹ * (ρ ^ (γ₀.re - 2 * δ) * |Real.besselJ μ ρ| +
      ρ ^ (γ₀.re + 2 * δ) * |Real.besselJ μ ρ|))
    (Metric.ball_mem_nhds γ₀ hδ) ?_ (integrableOn_cpow_mul_besselJ_Ioi hγ₀.1 hγ₀.2) ?_ ?_ ?_ ?_
  · exact hhd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [Metric.ball_mem_nhds γ₀ hδ] with γ hγ
    have hγ' : ‖γ - γ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hγ
    have hre : |γ.re - γ₀.re| < δ := by
      simpa [sub_re] using (abs_re_le_norm (γ - γ₀)).trans_lt hγ'
    exact (integrableOn_cpow_mul_besselJ_Ioi
      (by linarith [abs_lt.mp hre]) (by linarith [abs_lt.mp hre])).aestronglyMeasurable
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hlog_c : ContinuousOn (fun ρ : ℝ ↦ Complex.log (ρ : ℂ)) (Ioi 0) :=
      (continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun _ hρ ↦ (mem_Ioi.mp hρ).ne')).congr
        fun _ hρ ↦ (ofReal_log (mem_Ioi.mp hρ).le).symm
    have hcpow_c : ContinuousOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ γ₀) (Ioi 0) := fun _ hρ ↦
      (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (ofReal_mem_slitPlane.mpr hρ)).continuousWithinAt
    exact (hlog_c.mul hcpow_c).mul
      (continuous_ofReal.comp_continuousOn (Real.continuousOn_real_besselJ_Ioi μ))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ γ hγ
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right (norm_log_mul_cpow_le hδ hγ hρ)
      (abs_nonneg (Real.besselJ μ ρ))]
  · exact ((Real.integrableOn_rpow_mul_abs_besselJ_Ioi hμ hlo_δ (by linarith)).add
      (Real.integrableOn_rpow_mul_abs_besselJ_Ioi hμ (by linarith) hhi_δ)).const_mul δ⁻¹
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ γ _
    have hρ_ne : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp hρ).ne'
    have hd_cpow : HasDerivAt (fun z : ℂ ↦ (ρ : ℂ) ^ z)
        (Complex.log (ρ : ℂ) * (ρ : ℂ) ^ γ) γ := by
      have heq : (fun z : ℂ ↦ (ρ : ℂ) ^ z) = fun z : ℂ ↦ exp (Complex.log (ρ : ℂ) * z) :=
        funext fun z ↦ cpow_def_of_ne_zero hρ_ne z
      rw [heq]
      refine (((hasDerivAt_id γ).const_mul (Complex.log (ρ : ℂ))).cexp).congr_deriv ?_
      simp [cpow_def_of_ne_zero hρ_ne γ, mul_comm]
    exact hd_cpow.mul_const (Real.besselJ μ ρ : ℂ)

private lemma analyticOnNhd_weber_rhs (μ : ℝ) :
    AnalyticOnNhd ℂ
      (fun γ : ℂ ↦ (2 : ℂ) ^ γ * Gamma (((μ : ℂ) + γ + 1) / 2) /
        Gamma (((μ : ℂ) - γ + 1) / 2))
      {γ : ℂ | -μ - 1 < γ.re} := by
  refine DifferentiableOn.analyticOnNhd (fun γ hγ ↦ ?_) (isOpen_lt continuous_const continuous_re)
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) γ := by
    rw [show (fun z : ℂ ↦ (2 : ℂ) ^ z) = fun z : ℂ ↦ exp (Complex.log 2 * z) from
      funext fun z ↦ cpow_def_of_ne_zero two_ne_zero z]
    fun_prop
  have hd_G1 : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma (((μ : ℂ) + z + 1) / 2)) γ := by
    refine (differentiableAt_Gamma _ fun m hm ↦ ?_).comp γ (by fun_prop)
    have hre := congrArg re hm
    simp only [add_re, ofReal_re, one_re, div_ofNat_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, show -μ - 1 < γ.re from hγ]
  have hd_G2 : DifferentiableAt ℂ
      ((fun s : ℂ ↦ (Gamma s)⁻¹) ∘ fun z : ℂ ↦ ((μ : ℂ) - z + 1) / 2) γ :=
    DifferentiableAt.comp γ (differentiable_one_div_Gamma _) (by fun_prop)
  simpa only [Pi.mul_def, Function.comp_def, div_eq_mul_inv] using
    ((hd_pow.mul hd_G1).mul hd_G2).differentiableWithinAt

private lemma setIntegral_cpow_mul_besselJ_Ioi_of_gt_one {μ : ℝ} (hμ : 1 < μ) {γ : ℂ}
    (hlo : -μ - 1 < γ.re) (hhi : γ.re < -(3 / 2 : ℝ)) :
    ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ γ * (Real.besselJ μ ρ : ℂ) =
      (2 : ℂ) ^ γ * Gamma (((μ : ℂ) + γ + 1) / 2) / Gamma (((μ : ℂ) - γ + 1) / 2) := by
  let U : Set ℂ := {z : ℂ | -μ - 1 < z.re ∧ z.re < -(3 / 2 : ℝ)}
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx1 : -μ - 1 < x.re := hx.1; have hx2 : x.re < -(3 / 2 : ℝ) := hx.2
    have hy1 : -μ - 1 < y.re := hy.1; have hy2 : y.re < -(3 / 2 : ℝ) := hy.2
    change -μ - 1 < (a • x + b • y).re ∧ (a • x + b • y).re < -(3 / 2 : ℝ)
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy1, hy2]
    · have h1 : 0 < a * (x.re - (-μ - 1)) := mul_pos ha_pos (sub_pos.mpr hx1)
      have h2 : 0 ≤ b * (y.re - (-μ - 1)) := mul_nonneg hb (sub_nonneg.mpr hy1.le)
      have h3 : 0 < a * (-(3 / 2 : ℝ) - x.re) := mul_pos ha_pos (sub_pos.mpr hx2)
      have h4 : 0 ≤ b * (-(3 / 2 : ℝ) - y.re) := mul_nonneg hb (sub_nonneg.mpr hy2.le)
      have hc1 : a * (x.re - (-μ - 1)) + b * (y.re - (-μ - 1)) =
          a * x.re + b * y.re - (-μ - 1) := by
        calc
          a * (x.re - (-μ - 1)) + b * (y.re - (-μ - 1))
              = a * x.re + b * y.re - (a + b) * (-μ - 1) := by ring
          _ = a * x.re + b * y.re - (-μ - 1) := by rw [hab, one_mul]
      have hc2 : a * (-(3 / 2 : ℝ) - x.re) + b * (-(3 / 2 : ℝ) - y.re) =
          -(3 / 2 : ℝ) - (a * x.re + b * y.re) := by
        calc
          a * (-(3 / 2 : ℝ) - x.re) + b * (-(3 / 2 : ℝ) - y.re)
              = (a + b) * (-(3 / 2 : ℝ)) - (a * x.re + b * y.re) := by ring
          _ = -(3 / 2 : ℝ) - (a * x.re + b * y.re) := by rw [hab, one_mul]
      exact ⟨by linarith, by linarith⟩
  have hf_an : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ z * (Real.besselJ μ ρ : ℂ)) U :=
    (analyticOnNhd_setIntegral_cpow_mul_besselJ (by linarith)).mono
      fun _ hz ↦ ⟨hz.1, hz.2.trans (by norm_num)⟩
  have hg_an : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (2 : ℂ) ^ z * Gamma (((μ : ℂ) + z + 1) / 2) /
        Gamma (((μ : ℂ) - z + 1) / 2)) U :=
    (analyticOnNhd_weber_rhs μ).mono fun _ hz ↦ hz.1
  set t₀ : ℝ := (-μ - 1 - 3 / 2) / 2 with ht₀_def
  have ht₀ : (t₀ : ℂ) ∈ U := ⟨by simp [t₀]; linarith, by simp [t₀]; linarith⟩
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (t₀ : ℂ),
      (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ z * (Real.besselJ μ ρ : ℂ)) =
        (2 : ℂ) ^ z * Gamma (((μ : ℂ) + z + 1) / 2) / Gamma (((μ : ℂ) - z + 1) / 2) := by
    have hmap : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] t₀) (𝓝[≠] (t₀ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [eventually_mem_nhdsWithin] with t (ht : t₀ < t)
      exact mt ofReal_inj.mp ht.ne'
    have hev_real : ∀ᶠ t : ℝ in 𝓝[>] t₀,
        (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (t : ℂ) * (Real.besselJ μ ρ : ℂ)) =
          (2 : ℂ) ^ (t : ℂ) * Gamma (((μ : ℂ) + (t : ℂ) + 1) / 2) /
            Gamma (((μ : ℂ) - (t : ℂ) + 1) / 2) := by
      have hmem : Ioo (-μ - 1) (-(3 / 2 : ℝ)) ∈ 𝓝[>] t₀ :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hmem] with t ht
      have hreal := Real.setIntegral_rpow_mul_besselJ_Ioi_of_gt_one hμ ht.1 ht.2
      have hcongr : EqOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ (t : ℂ) * (Real.besselJ μ ρ : ℂ))
          (fun ρ : ℝ ↦ ((ρ ^ t * Real.besselJ μ ρ : ℝ) : ℂ)) (Ioi 0) :=
        fun ρ hρ ↦ by dsimp only; rw [← ofReal_cpow (mem_Ioi.mp hρ).le, ofReal_mul]
      have hof : (∫ ρ in Ioi (0 : ℝ), ((ρ ^ t * Real.besselJ μ ρ : ℝ) : ℂ)) =
          ((∫ ρ in Ioi (0 : ℝ), ρ ^ t * Real.besselJ μ ρ : ℝ) : ℂ) := integral_ofReal
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hof, hreal]
      push_cast
      rw [ofReal_cpow zero_le_two, ← Gamma_ofReal, ← Gamma_ofReal,
        show (((μ + t + 1) / 2 : ℝ) : ℂ) = ((μ : ℂ) + (t : ℂ) + 1) / 2 by push_cast; ring,
        show (((μ - t + 1) / 2 : ℝ) : ℂ) = ((μ : ℂ) - (t : ℂ) + 1) / 2 by push_cast; ring]
      push_cast; rfl
    have : (𝓝[>] t₀).NeBot := nhdsWithin_Ioi_neBot le_rfl
    rw [Filter.Frequently]
    intro hnot
    obtain ⟨t, ht1, ht2⟩ := (hev_real.and (hmap.eventually hnot)).exists
    exact ht2 ht1
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conv.isPreconnected ht₀ hfreq
    ⟨hlo, hhi⟩

private lemma integrableOn_cpow_mul_besselJ_Ioc {ν : ℝ} (hν : -1 < ν) {β : ℂ}
    (hlo : -ν - 1 < β.re) (R : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ)) (Ioc 0 R) volume := by
  obtain ⟨C, hC_pos, hbound⟩ := Real.exists_abs_besselJ_le_rpow_mul_one_add_rpow hν
  let M : ℝ := max 1 ((1 + R) ^ (-ν - 1 / 2))
  have hdom : IntegrableOn (fun ρ : ℝ ↦ (C * M) * ρ ^ (β.re + ν)) (Ioc 0 R) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
      (by linarith : -1 < β.re + ν)).1).const_mul _
  have hcont : ContinuousOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ)) (Ioc 0 R) :=
    ContinuousOn.mono
      (ContinuousOn.mul (fun _ hρ ↦ (ContinuousAt.cpow continuous_ofReal.continuousAt
        continuousAt_const (ofReal_mem_slitPlane.mpr hρ)).continuousWithinAt)
        (continuous_ofReal.comp_continuousOn (Real.continuousOn_real_besselJ_Ioi ν)))
      Ioc_subset_Ioi_self
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
  have h1le : (1 + ρ) ^ (-ν - 1 / 2) ≤ M := by
    rcases le_or_gt 0 (-ν - 1 / 2) with hexp | hexp
    · exact (Real.rpow_le_rpow (by linarith [hρ.1]) (by linarith [hρ.2]) hexp).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hρ.1]) hexp.le).trans
        (le_max_left _ _)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hρ.1, norm_real, Real.norm_eq_abs]
  calc
    ρ ^ β.re * |Real.besselJ ν ρ|
        ≤ ρ ^ β.re * (C * ρ ^ ν * M) :=
      mul_le_mul_of_nonneg_left
        ((hbound ρ hρ.1).trans (mul_le_mul_of_nonneg_left h1le
          (mul_nonneg hC_pos.le (Real.rpow_nonneg hρ.1.le ν))))
        (Real.rpow_nonneg hρ.1.le _)
    _ = (C * M) * (ρ ^ β.re * ρ ^ ν) := by ring
    _ = (C * M) * ρ ^ (β.re + ν) := by rw [← Real.rpow_add hρ.1]

private lemma tendsto_intervalIntegral_nhdsGT_zero {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (Ioc 0 R) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ ρ in ε..R, f ρ) (𝓝[>] 0) (𝓝 (∫ ρ in (0 : ℝ)..R, f ρ)) := by
  rw [intervalIntegral.integral_of_le hR.le]
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ ρ in Ioc 0 R, Set.indicator (Ioc ε R) f ρ)
      (𝓝[>] 0) (𝓝 (∫ ρ in Ioc 0 R, f ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ρ ↦ ‖f ρ‖) ?_ ?_ hf.norm ?_
    · exact eventually_nhdsWithin_of_forall fun _ _ ↦ hf.aestronglyMeasurable.indicator
        measurableSet_Ioc
    · exact eventually_nhdsWithin_of_forall fun _ _ ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun ρ _ ↦ norm_indicator_le_norm_self f ρ
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hρ.1] with ε hε
      rw [Set.indicator_of_mem (⟨hε.2, hρ.2⟩ : ρ ∈ Ioc ε R)]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  have hsub : Ioc ε R ⊆ Ioc 0 R := fun _ hx ↦ ⟨hε.1.trans hx.1, hx.2⟩
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
    intervalIntegral.integral_of_le hε.2.le]

private lemma tendsto_intervalIntegral_cpow_mul_besselJ_shift {ν : ℝ} (hν : -1 < ν) {β : ℂ}
    (hlo : -ν - 1 < β.re) (hhi : β.re < 1 / 2) :
    Tendsto (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ))
      atTop (𝓝 (((ν : ℂ) + 1 - β) *
        ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (β - 1) * (Real.besselJ (ν + 1) ρ : ℂ))) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hlo1 : -(ν + 1) - 1 < (β - 1).re := by simp [sub_re]; linarith
  have hhi1 : (β - 1).re < -(1 / 2 : ℝ) := by simp [sub_re]; linarith
  have hint_shift := integrableOn_cpow_mul_besselJ_Ioi hlo1 hhi1
  have hfin_R : ∀ {R : ℝ}, 0 < R →
      ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ) =
        (R : ℂ) ^ β * (Real.besselJ (ν + 1) R : ℂ) + ((ν : ℂ) + 1 - β) *
          ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) ^ (β - 1) * (Real.besselJ (ν + 1) ρ : ℂ) := fun {R} hR ↦ by
    have hibp : ∀ {ε : ℝ}, 0 < ε → ε < R →
        ∫ ρ in ε..R, (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ) =
          (R : ℂ) ^ β * (Real.besselJ (ν + 1) R : ℂ) -
            (ε : ℂ) ^ β * (Real.besselJ (ν + 1) ε : ℂ) + ((ν : ℂ) + 1 - β) *
              ∫ ρ in ε..R, (ρ : ℂ) ^ (β - 1) * (Real.besselJ (ν + 1) ρ : ℂ) :=
      fun {ε} hε hεR ↦ by
        let c : ℂ := β - ((ν + 1 : ℝ) : ℂ)
        let u : ℝ → ℂ := fun ρ ↦ (ρ : ℂ) ^ c
        let u' : ℝ → ℂ := fun ρ ↦ c * (ρ : ℂ) ^ (c - 1)
        let v : ℝ → ℂ := fun ρ ↦ ((ρ ^ (ν + 1) * Real.besselJ (ν + 1) ρ : ℝ) : ℂ)
        let v' : ℝ → ℂ := fun ρ ↦ ((ρ ^ (ν + 1) * Real.besselJ ν ρ : ℝ) : ℂ)
        have hu_deriv : ∀ ρ ∈ uIcc ε R, HasDerivAt u (u' ρ) ρ := fun ρ hρ ↦ by
          rw [uIcc_of_le hεR.le] at hρ
          have hρ_pos : 0 < ρ := hε.trans_le hρ.1
          have hρ_ne : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ_pos.ne'
          have hev : (fun y : ℝ ↦ exp ((Real.log y : ℂ) * c)) =ᶠ[𝓝 ρ] u := by
            filter_upwards [eventually_gt_nhds hρ_pos] with y hy
            dsimp only [u]
            rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne') c, ofReal_log hy.le]
          have hd0 := ((Real.hasDerivAt_log hρ_pos.ne').ofReal_comp.mul_const c).cexp
          refine (hd0.congr_of_eventuallyEq hev.symm).congr_deriv ?_
          dsimp only [u']
          rw [ofReal_log hρ_pos.le, ← cpow_def_of_ne_zero hρ_ne c, ofReal_inv, ← cpow_neg_one,
            show (ρ : ℂ) ^ c * ((ρ : ℂ) ^ (-1 : ℂ) * c) =
              c * ((ρ : ℂ) ^ c * (ρ : ℂ) ^ (-1 : ℂ)) by ring,
            ← cpow_add _ _ hρ_ne, ← sub_eq_add_neg]
        have hv_deriv : ∀ ρ ∈ uIcc ε R, HasDerivAt v (v' ρ) ρ := fun ρ hρ ↦ by
          rw [uIcc_of_le hεR.le] at hρ
          exact (Real.hasDerivAt_rpow_mul_besselJ ν (hε.trans_le hρ.1)).ofReal_comp
        have hu'_int : IntervalIntegrable u' volume ε R := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hεR.le]
          exact continuousOn_const.mul fun y (hy : y ∈ Icc ε R) ↦ (ContinuousAt.cpow
            continuous_ofReal.continuousAt continuousAt_const
            (ofReal_mem_slitPlane.mpr (hε.trans_le hy.1))).continuousWithinAt
        have hv'_int : IntervalIntegrable v' volume ε R := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hεR.le]
          exact continuous_ofReal.comp_continuousOn
            ((continuousOn_id.rpow_const fun y (hy : y ∈ Icc ε R) ↦
              Or.inl (hε.trans_le hy.1).ne').mul
              ((Real.continuousOn_real_besselJ_Ioi ν).mono fun y (hy : y ∈ Icc ε R) ↦
                hε.trans_le hy.1))
        have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          hu_deriv hv_deriv hu'_int hv'_int
        have huv_eq : ∀ {ρ : ℝ}, 0 < ρ → ∀ w : ℝ,
            (ρ : ℂ) ^ c * ((ρ ^ (ν + 1) * w : ℝ) : ℂ) =
              (ρ : ℂ) ^ β * (w : ℂ) := fun {ρ} hρ w ↦ by
          dsimp only [c]
          rw [ofReal_mul, ← mul_assoc, ofReal_cpow hρ.le,
            ← cpow_add _ _ (ofReal_ne_zero.mpr hρ.ne'), sub_add_cancel]
        have hu'v_eq : EqOn (fun ρ : ℝ ↦ u' ρ * v ρ)
            (fun ρ : ℝ ↦ (β - ((ν + 1 : ℝ) : ℂ)) *
              ((ρ : ℂ) ^ (β - 1) * (Real.besselJ (ν + 1) ρ : ℂ))) (uIoc ε R) := fun ρ hρ ↦ by
          rw [uIoc_of_le hεR.le] at hρ
          have hρ_pos : 0 < ρ := hε.trans hρ.1
          dsimp only [u', v, c]
          rw [ofReal_mul, ofReal_cpow hρ_pos.le,
            show (β - ((ν + 1 : ℝ) : ℂ)) * (ρ : ℂ) ^ (β - ((ν + 1 : ℝ) : ℂ) - 1) *
              ((ρ : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ (ν + 1) ρ : ℂ)) =
              (β - ((ν + 1 : ℝ) : ℂ)) *
                (((ρ : ℂ) ^ (β - ((ν + 1 : ℝ) : ℂ) - 1) * (ρ : ℂ) ^ ((ν + 1 : ℝ) : ℂ)) *
                  (Real.besselJ (ν + 1) ρ : ℂ)) by ring,
            ← cpow_add _ _ (ofReal_ne_zero.mpr hρ_pos.ne'),
            show β - ((ν + 1 : ℝ) : ℂ) - 1 + ((ν + 1 : ℝ) : ℂ) = β - 1 by ring]
        have huv'_eq : EqOn (fun ρ : ℝ ↦ u ρ * v' ρ)
            (fun ρ : ℝ ↦ (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ)) (uIoc ε R) := fun ρ hρ ↦ by
          rw [uIoc_of_le hεR.le] at hρ; exact huv_eq (hε.trans hρ.1) _
        rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun ρ hρ ↦ huv'_eq hρ),
          intervalIntegral.integral_congr_ae (ae_of_all _ fun ρ hρ ↦ hu'v_eq hρ),
          intervalIntegral.integral_const_mul, huv_eq hR, huv_eq hε] at hparts
        rw [hparts]; push_cast; ring
    have hbnd_zero : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ β * (Real.besselJ (ν + 1) ε : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨C, _, hC⟩ := Real.exists_abs_besselJ_le_rpow_mul_one_add_rpow hν1
      refine squeeze_zero_norm' (a := fun ε : ℝ ↦ C * ε ^ (β.re + ν + 1)) ?_ ?_
      · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
        have h1le : (1 + ε) ^ (-(ν + 1) - 1 / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hε, norm_real, Real.norm_eq_abs]
        calc
          ε ^ β.re * |Real.besselJ (ν + 1) ε| ≤ ε ^ β.re * (C * ε ^ (ν + 1) * 1) :=
            mul_le_mul_of_nonneg_left
              ((hC ε hε).trans (mul_le_mul_of_nonneg_left h1le (by positivity)))
              (Real.rpow_nonneg hε.le _)
          _ = C * ε ^ (β.re + ν + 1) := by
            rw [show ε ^ β.re * (C * ε ^ (ν + 1) * 1) = C * (ε ^ β.re * ε ^ (ν + 1)) by ring,
              ← Real.rpow_add hε, add_assoc]
      · have hp : 0 < β.re + ν + 1 := by linarith
        simpa [Real.zero_rpow hp.ne'] using
          ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.const_mul C).mono_left
            nhdsWithin_le_nhds
    have hlim_l := tendsto_intervalIntegral_nhdsGT_zero hR
      (integrableOn_cpow_mul_besselJ_Ioc hν hlo R)
    have hlim_r := tendsto_intervalIntegral_nhdsGT_zero hR
      (hint_shift.mono_set Ioc_subset_Ioi_self)
    have h1 := ((tendsto_const_nhds (x := (R : ℂ) ^ β * (Real.besselJ (ν + 1) R : ℂ))).sub
      hbnd_zero).add (hlim_r.const_mul ((ν : ℂ) + 1 - β))
    rw [sub_zero] at h1
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique hlim_l
      (h1.congr' (eventually_of_mem (Ioo_mem_nhdsGT hR) fun _ hε ↦ (hibp hε.1 hε.2).symm))
  have hbnd_top : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ β * (Real.besselJ (ν + 1) R : ℂ))
      atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (ν + 1)
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ C * R ^ (β.re - 1 / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hR_pos, norm_real, Real.norm_eq_abs]
      calc
        R ^ β.re * |Real.besselJ (ν + 1) R| ≤ R ^ β.re * (C * R ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC R hR) (Real.rpow_nonneg hR_pos.le _)
        _ = C * (R ^ β.re * R ^ (-(1 / 2 : ℝ))) := by ring
        _ = C * R ^ (β.re - 1 / 2) := by rw [← Real.rpow_add hR_pos, ← sub_eq_add_neg]
    · have hp : 0 < 1 / 2 - β.re := by linarith
      have ht : Tendsto (fun R : ℝ ↦ C * R ^ (-(1 / 2 - β.re))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hp).const_mul C
      exact ht.congr fun R ↦ by congr 2; ring
  have hcomb_top := hbnd_top.add
    ((intervalIntegral_tendsto_integral_Ioi 0 hint_shift tendsto_id).const_mul ((ν : ℂ) + 1 - β))
  rw [zero_add] at hcomb_top
  exact hcomb_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ (hfin_R hR).symm)

private lemma weber_rhs_shift (ν : ℝ) (β : ℂ) :
    ((ν : ℂ) + 1 - β) *
      ((2 : ℂ) ^ (β - 1) * Gamma ((((ν + 1 : ℝ) : ℂ) + (β - 1) + 1) / 2) /
        Gamma ((((ν + 1 : ℝ) : ℂ) - (β - 1) + 1) / 2)) =
      (2 : ℂ) ^ β * Gamma (((ν : ℂ) + β + 1) / 2) / Gamma (((ν : ℂ) - β + 1) / 2) := by
  set z : ℂ := ((ν : ℂ) - β + 1) / 2
  have h2pow : (2 : ℂ) * (2 : ℂ) ^ (β - 1) = (2 : ℂ) ^ β := by
    conv_rhs => rw [show β = 1 + (β - 1) by ring, cpow_add _ _ two_ne_zero, cpow_one]
  have hGinv := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z
  rw [show (((ν + 1 : ℝ) : ℂ) - (β - 1) + 1) / 2 = z + 1 by dsimp [z]; push_cast; ring,
    show (((ν + 1 : ℝ) : ℂ) + (β - 1) + 1) / 2 = ((ν : ℂ) + β + 1) / 2 by push_cast; ring,
    show (ν : ℂ) + 1 - β = 2 * z by dsimp [z]; ring,
    div_eq_mul_inv _ (Gamma (z + 1)), div_eq_mul_inv _ (Gamma z)]
  calc
    2 * z * ((2 : ℂ) ^ (β - 1) * Gamma (((ν : ℂ) + β + 1) / 2) * (Gamma (z + 1))⁻¹)
        = (2 * (2 : ℂ) ^ (β - 1)) * Gamma (((ν : ℂ) + β + 1) / 2) * (z * (Gamma (z + 1))⁻¹) := by
          ring
    _ = (2 : ℂ) ^ β * Gamma (((ν : ℂ) + β + 1) / 2) * (Gamma z)⁻¹ := by
        rw [h2pow, ← hGinv]

/-- Improper **Weber--Schafheitlin power integral** of $J_\nu$: for $\nu > -1$ and
$-\nu - 1 < \mathrm{Re}\,\beta < 1 / 2$,
$\lim_{R \to \infty} \int_0^R \rho^\beta J_\nu(\rho)\,d\rho =
2^\beta \frac{\Gamma((\nu + \beta + 1)/2)}{\Gamma((\nu - \beta + 1)/2)}$. -/
theorem tendsto_intervalIntegral_cpow_mul_besselJ {ν : ℝ} (hν : -1 < ν) {β : ℂ}
    (hlo : -ν - 1 < β.re) (hhi : β.re < 1 / 2) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ))
      Filter.atTop
      (nhds ((2 : ℂ) ^ β * Complex.Gamma (((ν : ℂ) + β + 1) / 2) /
        Complex.Gamma (((ν : ℂ) - β + 1) / 2))) := by
  have hshift1 := tendsto_intervalIntegral_cpow_mul_besselJ_shift hν hlo hhi
  have hν1 : -1 < ν + 1 := by linarith
  have hlo1 : -(ν + 1) - 1 < (β - 1).re := by simp [sub_re]; linarith
  have hhi1_half : (β - 1).re < -(1 / 2 : ℝ) := by simp [sub_re]; linarith
  have heq1 : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (β - 1) * (Real.besselJ (ν + 1) ρ : ℂ) =
      (((ν + 1 : ℝ) : ℂ) + 1 - (β - 1)) * ∫ ρ in Ioi (0 : ℝ),
        (ρ : ℂ) ^ ((β - 1) - 1) * (Real.besselJ ((ν + 1) + 1) ρ : ℂ) :=
    tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_cpow_mul_besselJ_Ioi hlo1 hhi1_half) tendsto_id)
      (tendsto_intervalIntegral_cpow_mul_besselJ_shift hν1 hlo1 (hhi1_half.trans (by norm_num)))
  have heval2 := setIntegral_cpow_mul_besselJ_Ioi_of_gt_one
    (by linarith : 1 < (ν + 1) + 1)
    (by simp [sub_re]; linarith : -((ν + 1) + 1) - 1 < ((β - 1) - 1).re)
    (by simp [sub_re]; linarith : ((β - 1) - 1).re < -(3 / 2 : ℝ))
  rw [heq1, heval2, weber_rhs_shift (ν + 1) (β - 1), weber_rhs_shift ν β] at hshift1
  exact hshift1

/-- Lebesgue **Weber--Schafheitlin power integral** of $J_\nu$ on $(0, \infty)$: for $\nu > -1$
and $-\nu - 1 < \mathrm{Re}\,\beta < -1 / 2$,
$\int_0^\infty \rho^\beta J_\nu(\rho)\,d\rho =
2^\beta \frac{\Gamma((\nu + \beta + 1)/2)}{\Gamma((\nu - \beta + 1)/2)}$. -/
theorem setIntegral_cpow_mul_besselJ_Ioi {ν : ℝ} (hν : -1 < ν) {β : ℂ}
    (hlo : -ν - 1 < β.re) (hhi : β.re < -(1 / 2 : ℝ)) :
    ∫ ρ in Set.Ioi (0 : ℝ), (ρ : ℂ) ^ β * (Real.besselJ ν ρ : ℂ) =
      (2 : ℂ) ^ β * Complex.Gamma (((ν : ℂ) + β + 1) / 2) /
        Complex.Gamma (((ν : ℂ) - β + 1) / 2) :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_cpow_mul_besselJ_Ioi hlo hhi)
      tendsto_id)
    (tendsto_intervalIntegral_cpow_mul_besselJ hν hlo (hhi.trans (by norm_num)))

end Complex
