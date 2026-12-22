module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import PaperLib.Analysis.Approximation.LegendreProjection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Legendre Series Convergence, Sturm--Liouville Decay, and Zonal Sobolev RKHS Lower Bounds

Develops classical Legendre Fourier analysis on `[-1, 1]` and applies it to quantitative
separation lower bounds in zonal reproducing kernel Hilbert spaces (RKHS) on the unit sphere
$\mathbb{S}^2$ with spectral weights $(\ell + 1)^{-(s + 2)}$ ($0 < s \le 1$).

## Main declarations

* `SphericalHarmonic.legendreCoeff`, `SphericalHarmonic.legendreCoeff_def`,
  `SphericalHarmonic.legendreBessel_bound`,
  `SphericalHarmonic.summable_legendreCoeff_mul_legendre`,
  `SphericalHarmonic.tsum_legendreCoeff_mul_legendre_eq`.
* `SphericalHarmonic.legendreOperator`, `SphericalHarmonic.mul_add_one_mul_legendreCoeff_eq`,
  `SphericalHarmonic.sq_mul_add_one_mul_legendreCoeff_eq`,
  `SphericalHarmonic.summable_two_mul_add_one_mul_abs_legendreCoeff`.
* `SphericalHarmonic.summable_zonal_rkhs_series`,
  `SphericalHarmonic.zonal_rkhs_lower_bound`,
  `SphericalHarmonic.zonal_rkhs_single_point_series_pos`,
  `SphericalHarmonic.zonal_rkhs_lower_bound_single_point`.

## References

* Xiaohong Lan, Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional Brownian
  Motion*, arXiv:1707.05021 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology ENNReal

namespace SphericalHarmonic

section LegendreFourier

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-- The unnormalized degree-`ℓ` Legendre Fourier coefficient
$\hat{f}(\ell) = \int_{-1}^1 f(x) P_\ell(x)\,dx$ on $[-1, 1]$. -/
def legendreCoeff (f : ℝ → ℝ) (ℓ : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f x * (Polynomial.legendre ℓ).eval x

/-- Unfolding lemma for `SphericalHarmonic.legendreCoeff`. -/
lemma legendreCoeff_def (f : ℝ → ℝ) (ℓ : ℕ) :
    legendreCoeff f ℓ = ∫ x in (-1 : ℝ)..1, f x * (Polynomial.legendre ℓ).eval x :=
  rfl

@[simp] theorem legendreCoeff_zero (ℓ : ℕ) : legendreCoeff (fun _ ↦ 0) ℓ = 0 := by
  simp [legendreCoeff_def]

/-- **Bessel's inequality** for classical Legendre polynomials on `[-1, 1]`: for every function
`f` continuous on `[-1, 1]` and every truncation order `N : ℕ`,
$\sum_{\ell < N} \frac{2\ell + 1}{2} \hat{f}(\ell)^2 \le \int_{-1}^1 f(x)^2\,dx$. -/
theorem legendreBessel_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (N : ℕ) :
    ∑ ℓ ∈ Finset.range N, ((2 * (ℓ : ℝ) + 1) / 2) * (legendreCoeff f ℓ) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, f x ^ 2 := by
  let c (ℓ : ℕ) : ℝ := ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff f ℓ
  let p (x : ℝ) : ℝ := ∑ ℓ ∈ Finset.range N, c ℓ * (Polynomial.legendre ℓ).eval x
  have hp_cont : Continuous p := by
    have h : ∀ s : Finset ℕ, Continuous fun x : ℝ ↦
        ∑ ℓ ∈ s, c ℓ * (Polynomial.legendre ℓ).eval x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (continuous_poly_eval _)).add ih
    exact h (Finset.range N)
  have hf_int : IntervalIntegrable f volume (-1) 1 :=
    hf.intervalIntegrable_of_Icc (by norm_num)
  have hf2_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume (-1) 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hfp_int : IntervalIntegrable (fun x ↦ f x * p x) volume (-1) 1 :=
    hf_int.mul_continuousOn hp_cont.continuousOn
  have hp2_int : IntervalIntegrable (fun x ↦ p x ^ 2) volume (-1) 1 :=
    (hp_cont.pow 2).intervalIntegrable (-1) 1
  have hfp : ∫ x in (-1 : ℝ)..1, f x * p x = ∑ ℓ ∈ Finset.range N, c ℓ * legendreCoeff f ℓ := by
    rw [show (fun x ↦ f x * p x) = fun x ↦ ∑ ℓ ∈ Finset.range N,
          c ℓ * (f x * (Polynomial.legendre ℓ).eval x) by
        ext x; dsimp [p]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum (f := fun ℓ x ↦
        c ℓ * (f x * (Polynomial.legendre ℓ).eval x)) fun ℓ _ ↦
        (hf_int.mul_continuousOn (continuous_poly_eval _).continuousOn).const_mul (c ℓ)]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [intervalIntegral.integral_const_mul, legendreCoeff_def]
  have hp2 : ∫ x in (-1 : ℝ)..1, p x ^ 2 = ∑ ℓ ∈ Finset.range N, c ℓ * legendreCoeff f ℓ := by
    have hinner (ℓ : ℕ) :
        ∫ x in (-1 : ℝ)..1, p x * (Polynomial.legendre ℓ).eval x =
          if ℓ < N then legendreCoeff f ℓ else 0 := by
      rw [show (fun x ↦ p x * (Polynomial.legendre ℓ).eval x) = fun x ↦
            ∑ k ∈ Finset.range N, c k *
              ((Polynomial.legendre k).eval x * (Polynomial.legendre ℓ).eval x) by
          ext x; dsimp [p]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        intervalIntegral.integral_finsetSum (f := fun k x ↦
          c k * ((Polynomial.legendre k).eval x * (Polynomial.legendre ℓ).eval x)) fun k _ ↦
          (continuous_const.mul
            ((continuous_poly_eval _).mul (continuous_poly_eval _))).intervalIntegrable (-1) 1]
      simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
      split_ifs with hℓN
      · rw [Finset.sum_eq_single ℓ (fun _ _ hkℓ ↦ by simp [hkℓ])
          (fun hℓ ↦ absurd (Finset.mem_range.mpr hℓN) hℓ)]
        simp only [↓reduceIte, c]
        have hpos : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
      · exact Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk
          simp [show k ≠ ℓ by omega]
    rw [show (fun x ↦ p x ^ 2) = fun x ↦ ∑ ℓ ∈ Finset.range N,
          c ℓ * (p x * (Polynomial.legendre ℓ).eval x) by
        ext x; rw [sq]; nth_rw 2 [show p x = ∑ ℓ ∈ Finset.range N,
          c ℓ * (Polynomial.legendre ℓ).eval x from rfl]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum (f := fun ℓ x ↦
        c ℓ * (p x * (Polynomial.legendre ℓ).eval x)) fun ℓ _ ↦
        (continuous_const.mul (hp_cont.mul (continuous_poly_eval _))).intervalIntegrable (-1) 1]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [intervalIntegral.integral_const_mul, hinner ℓ]
      simp [Finset.mem_range.mp hℓ]
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, (f x - p x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
  rw [show (fun x ↦ (f x - p x) ^ 2) = fun x ↦ (f x ^ 2 - 2 * (f x * p x)) + p x ^ 2 by
      ext x; ring,
    intervalIntegral.integral_add (hf2_int.sub (hfp_int.const_mul 2)) hp2_int,
    intervalIntegral.integral_sub hf2_int (hfp_int.const_mul 2),
    intervalIntegral.integral_const_mul, hfp, hp2] at hnonneg
  have hsum_eq : ∑ ℓ ∈ Finset.range N, c ℓ * legendreCoeff f ℓ =
      ∑ ℓ ∈ Finset.range N, ((2 * (ℓ : ℝ) + 1) / 2) * (legendreCoeff f ℓ) ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by dsimp [c]; ring
  linarith

/-- Pointwise summability of the Legendre Fourier series on `[-1, 1]` under weighted
$\ell^1$ coefficient decay. -/
theorem summable_legendreCoeff_mul_legendre {f : ℝ → ℝ}
    (hs : Summable (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ|))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun ℓ : ℕ ↦
      ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff f ℓ * (Polynomial.legendre ℓ).eval x) := by
  refine Summable.of_norm_bounded (hs.mul_right (1 / 2)) fun ℓ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (ℓ : ℝ) + 1) / 2)]
  have hP : |(Polynomial.legendre ℓ).eval x| ≤ 1 := Polynomial.abs_legendre_eval_le_one ℓ hx
  calc ((2 * (ℓ : ℝ) + 1) / 2) * |legendreCoeff f ℓ| * |(Polynomial.legendre ℓ).eval x|
      ≤ ((2 * (ℓ : ℝ) + 1) / 2) * |legendreCoeff f ℓ| * 1 := by gcongr
    _ = (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ| * (1 / 2) := by ring

/-- **Pointwise convergence of Legendre series** on `[-1, 1]`: if `f` is continuous on `[-1, 1]`
and $\sum_{\ell=0}^\infty (2\ell + 1) |\hat{f}(\ell)| < \infty$, then the Legendre series
converges to `f(x)` at every point $x \in [-1, 1]$. -/
theorem tsum_legendreCoeff_mul_legendre_eq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hs : Summable (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ|))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑' ℓ : ℕ, ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff f ℓ *
      (Polynomial.legendre ℓ).eval x = f x := by
  let term (ℓ : ℕ) (t : ℝ) : ℝ :=
    ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff f ℓ * (Polynomial.legendre ℓ).eval t
  let S (t : ℝ) : ℝ := ∑' ℓ : ℕ, term ℓ t
  have hbound (ℓ : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      ‖term ℓ t‖ ≤ (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ| * (1 / 2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (ℓ : ℝ) + 1) / 2)]
    have hP : |(Polynomial.legendre ℓ).eval t| ≤ 1 := Polynomial.abs_legendre_eval_le_one ℓ ht
    calc ((2 * (ℓ : ℝ) + 1) / 2) * |legendreCoeff f ℓ| * |(Polynomial.legendre ℓ).eval t|
        ≤ ((2 * (ℓ : ℝ) + 1) / 2) * |legendreCoeff f ℓ| * 1 := by gcongr
      _ = (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ| * (1 / 2) := by ring
  have hS_cont : ContinuousOn S (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun ℓ ↦ (continuous_const.mul (continuous_poly_eval _)).continuousOn)
      (hs.mul_right (1 / 2)) fun ℓ t ht ↦ hbound ℓ ht
  have hS_coeff (k : ℕ) : legendreCoeff S k = legendreCoeff f k := by
    rw [legendreCoeff_def, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
    have hdom (ℓ : ℕ) :
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
          ‖term ℓ t * (Polynomial.legendre k).eval t‖ ≤
            (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ| * (1 / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul]
      calc ‖term ℓ t‖ * ‖(Polynomial.legendre k).eval t‖
          ≤ ((2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ| * (1 / 2)) * 1 := by
            gcongr
            · exact hbound ℓ (Ioo_subset_Icc_self ht)
            · rw [Real.norm_eq_abs]
              exact Polynomial.abs_legendre_eval_le_one k (Ioo_subset_Icc_self ht)
        _ = (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ| * (1 / 2) := mul_one _
    have hint_each (ℓ : ℕ) :
        Integrable (fun t ↦ term ℓ t * (Polynomial.legendre k).eval t)
          (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      ((continuous_const.mul (continuous_poly_eval _)).mul
        (continuous_poly_eval _)).integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
    have hswap := integral_tsum_of_summable_integral_norm hint_each
      (hs.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        fun ℓ ↦ (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrableOn_const (hs := by simp only [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          (hdom ℓ)).trans_eq (by
          simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
            Real.volume_Ioo, smul_eq_mul, Measure.real]
          norm_num; ring))
    have hfun : (fun t ↦ S t * (Polynomial.legendre k).eval t) =
        fun t ↦ ∑' ℓ : ℕ, term ℓ t * (Polynomial.legendre k).eval t := by
      ext t; dsimp [S]; rw [tsum_mul_right]
    rw [hfun, ← hswap]
    have heach (ℓ : ℕ) :
        ∫ t in Set.Ioo (-1 : ℝ) 1, term ℓ t * (Polynomial.legendre k).eval t =
          if ℓ = k then legendreCoeff f k else 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      rw [show (fun t ↦ term ℓ t * (Polynomial.legendre k).eval t) = fun t ↦
            (((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff f ℓ) *
              ((Polynomial.legendre ℓ).eval t * (Polynomial.legendre k).eval t) by
          ext t; dsimp [term]; ring,
        intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
      split_ifs with hℓk
      · subst hℓk
        have hpos : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
      · simp
    simp_rw [heach]
    exact tsum_ite_eq k fun _ ↦ legendreCoeff f k
  let g (t : ℝ) : ℝ := f t - S t
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := hf.sub hS_cont
  have hg_ae : g =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    let gc (t : ℝ) : ℂ := (g t : ℂ)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hgc_meas : AEStronglyMeasurable gc (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hg_cont.aestronglyMeasurable measurableSet_Icc)).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hgc_memLp : MemLp gc 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      (memLp_top_of_bound hgc_meas M
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
          simpa [gc] using hM t (Ioo_subset_Icc_self ht))).mono_exponent le_top
    have hgc_ae := ae_eq_zero_of_forall_integral_assocLegendre_eq_zero 0 hgc_memLp fun n ↦ by
      simp only [Int.natAbs_zero, zero_add, Real.assocLegendre_zero_right]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hre : ∫ t in (-1 : ℝ)..1, g t * (Polynomial.legendre n).eval t = 0 := by
        have hf_n : IntervalIntegrable (fun t ↦ f t * (Polynomial.legendre n).eval t)
            volume (-1) 1 :=
          (hf.intervalIntegrable_of_Icc (by norm_num)).mul_continuousOn
            (continuous_poly_eval _).continuousOn
        have hS_n : IntervalIntegrable (fun t ↦ S t * (Polynomial.legendre n).eval t)
            volume (-1) 1 :=
          (hS_cont.intervalIntegrable_of_Icc (by norm_num)).mul_continuousOn
            (continuous_poly_eval _).continuousOn
        rw [show (fun t ↦ g t * (Polynomial.legendre n).eval t) = fun t ↦
              f t * (Polynomial.legendre n).eval t - S t * (Polynomial.legendre n).eval t by
            ext t; dsimp [g]; ring,
          intervalIntegral.integral_sub hf_n hS_n,
          ← legendreCoeff_def, ← legendreCoeff_def, hS_coeff n, sub_self]
      have hcast : ∫ t in (-1 : ℝ)..1, gc t * (((Polynomial.legendre n).eval t : ℝ) : ℂ) =
          ((∫ t in (-1 : ℝ)..1, g t * (Polynomial.legendre n).eval t : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        congr 1; ext t; dsimp [gc]; push_cast; ring
      rw [hcast, hre, Complex.ofReal_zero]
    filter_upwards [hgc_ae] with t ht
    exact Complex.ofReal_eq_zero.mp ht
  have hg_zero_Ioo : Set.EqOn g 0 (Set.Ioo (-1 : ℝ) 1) := by
    intro t ht
    by_contra hne
    have hcont_at : ContinuousAt g t :=
      (hg_cont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hmem : Set.Ioo (-1 : ℝ) 1 ∩ {s | g s ≠ 0} ∈ nhds t :=
      Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2)
        (hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
    obtain ⟨δ, hδ0, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hsub : volume (Metric.ball t δ) ≤ volume (Set.Ioo (-1 : ℝ) 1 ∩ {s | g s ≠ 0}) :=
      measure_mono hball
    have hzero : volume (Set.Ioo (-1 : ℝ) 1 ∩ {s | g s ≠ 0}) = 0 := by
      have hae0 : ∀ᵐ s ∂volume, s ∈ Set.Ioo (-1 : ℝ) 1 → g s = 0 := by
        rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hg_ae
      have hset : Set.Ioo (-1 : ℝ) 1 ∩ {s | g s ≠ 0} = {a | -1 < a ∧ a < 1 ∧ ¬g a = 0} := by
        ext x; simp [Set.mem_Ioo, and_assoc]
      rw [hset]
      simpa [ae_iff, not_imp] using hae0
    rw [hzero, Real.volume_ball] at hsub
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * δ) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (hpos.trans_le hsub).ne' rfl
  have hg_zero_Icc : Set.EqOn g 0 (Set.Icc (-1 : ℝ) 1) :=
    hg_zero_Ioo.of_subset_closure hg_cont continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
  have hx0 := hg_zero_Icc hx
  dsimp [g, S, term] at hx0
  linarith

end LegendreFourier

section SturmLiouvilleIBP

/-- The Sturm--Liouville Legendre differential operator
$L g(x) = \frac{d}{dx}\bigl((1 - x^2) g'(x)\bigr) = (1 - x^2) g''(x) - 2x g'(x)$. -/
def legendreOperator (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x ^ 2) * deriv (deriv g) x - 2 * x * deriv g x

/-- Unfolding lemma for `SphericalHarmonic.legendreOperator`. -/
lemma legendreOperator_def (g : ℝ → ℝ) :
    legendreOperator g = fun x ↦ (1 - x ^ 2) * deriv (deriv g) x - 2 * x * deriv g x :=
  rfl

@[simp, grind =] lemma legendreOperator_apply (g : ℝ → ℝ) (x : ℝ) :
    legendreOperator g x = (1 - x ^ 2) * deriv (deriv g) x - 2 * x * deriv g x :=
  rfl

/-- Regularity transfer for `legendreOperator`: if `g` is $C^{n+2}$ on `ℝ`, then
`legendreOperator g` is $C^n$ on `ℝ`. -/
theorem contDiff_legendreOperator {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) g) :
    ContDiff ℝ (n : WithTop ℕ∞) (legendreOperator g) := by
  have hf' : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞) + 1) g := by
    convert hg using 2; push_cast; ring
  have h1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (n + 1 : ℕ))).mp hf').2.2
  have h1' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (deriv g) := by
    convert h1 using 2; push_cast; ring
  have h2 : ContDiff ℝ (n : WithTop ℕ∞) (deriv (deriv g)) :=
    ((contDiff_succ_iff_deriv (n := (n : ℕ))).mp h1').2.2
  rw [legendreOperator_def]
  exact ((contDiff_const.sub (contDiff_id.pow 2)).mul h2).sub
    ((contDiff_const.mul contDiff_id).mul (h1.of_le (by exact_mod_cast Nat.le_succ n)))

/-- **Sturm--Liouville integration by parts** for Legendre Fourier coefficients: for any
$C^2$ function $g \colon \mathbb{R} \to \mathbb{R}$ and any $\ell \in \mathbb{N}$,
$\ell(\ell + 1) \hat{g}(\ell) = -\widehat{Lg}(\ell)$. -/
theorem mul_add_one_mul_legendreCoeff_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (ℓ : ℕ) :
    (ℓ : ℝ) * ((ℓ : ℝ) + 1) * legendreCoeff g ℓ =
      -legendreCoeff (legendreOperator g) ℓ := by
  have hf' : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) g := by
    convert hg using 2; norm_num
  have hdg : Differentiable ℝ g := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf').1
  have hg1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf').2.2
  have hg1' : ContDiff ℝ (((0 : ℕ) : WithTop ℕ∞) + 1) (deriv g) := by
    convert hg1 using 2; norm_num
  have hddg : Differentiable ℝ (deriv g) := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hg1').1
  let P := Polynomial.legendre ℓ
  let P' := Polynomial.derivative P
  let P'' := Polynomial.derivative P'
  have hibp1 :
      ∫ x in (-1 : ℝ)..1, g x * ((1 - x ^ 2) * P''.eval x - 2 * x * P'.eval x) =
        -∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * deriv g x) * P'.eval x := by
    have hcont_rhs : Continuous fun x : ℝ ↦ (1 - x ^ 2) * P''.eval x - 2 * x * P'.eval x :=
      ((continuous_const.sub (continuous_pow 2)).mul (continuous_poly_eval P'')).sub
        ((continuous_const.mul continuous_id).mul (continuous_poly_eval P'))
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g) (v := fun x ↦ (1 - x ^ 2) * P'.eval x)
      (u' := deriv g) (v' := fun x ↦ (1 - x ^ 2) * P''.eval x - 2 * x * P'.eval x)
      (fun x _ ↦ (hdg x).hasDerivAt)
      (fun x _ ↦ (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).mul
        (P'.hasDerivAt x)).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, P'']; ring))
      (hg1.continuous.intervalIntegrable (-1) 1)
      (hcont_rhs.intervalIntegrable (-1) 1)
    norm_num at h
    have hswap : ∫ x in (-1 : ℝ)..1, deriv g x * ((1 - x ^ 2) * P'.eval x) =
        ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * deriv g x) * P'.eval x :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    linarith [h, hswap]
  have hibp2 :
      ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * deriv g x) * P'.eval x =
        -∫ x in (-1 : ℝ)..1, legendreOperator g x * P.eval x := by
    have hLg_cont : Continuous (legendreOperator g) :=
      contDiff_zero.mp (contDiff_legendreOperator (n := 0) hg)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x ↦ (1 - x ^ 2) * deriv g x) (v := fun x ↦ P.eval x)
      (u' := legendreOperator g) (v' := fun x ↦ P'.eval x)
      (fun x _ ↦ (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).mul
        ((hddg x).hasDerivAt)).congr_deriv
          (by
            simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, legendreOperator_apply]
            ring))
      (fun x _ ↦ P.hasDerivAt x)
      (hLg_cont.intervalIntegrable (-1) 1)
      ((continuous_poly_eval P').intervalIntegrable (-1) 1)
    norm_num at h
    simp only [← legendreOperator_apply] at h
    linarith
  have hode (x : ℝ) :
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * P.eval x =
        -((1 - x ^ 2) * P''.eval x - 2 * x * P'.eval x) := by
    have h0 := congr_arg (Polynomial.eval x) (Polynomial.legendre_ode ℓ)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h0
    dsimp [P, P', P'']
    linarith
  have hfun_eq : (fun x ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (g x * P.eval x)) =
      fun x ↦ -(g x * ((1 - x ^ 2) * P''.eval x - 2 * x * P'.eval x)) := by
    ext x
    calc (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (g x * P.eval x)
        = g x * (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * P.eval x) := by ring
      _ = g x * (-((1 - x ^ 2) * P''.eval x - 2 * x * P'.eval x)) := by rw [hode x]
      _ = -(g x * ((1 - x ^ 2) * P''.eval x - 2 * x * P'.eval x)) := by ring
  rw [legendreCoeff_def, ← intervalIntegral.integral_const_mul, hfun_eq,
    intervalIntegral.integral_neg, hibp1, hibp2, legendreCoeff_def]
  ring

/-- Iterated Sturm--Liouville identity for $C^4$ functions on `ℝ`:
$(\ell(\ell + 1))^2 \hat{g}(\ell) = \widehat{L^2 g}(\ell)$. -/
theorem sq_mul_add_one_mul_legendreCoeff_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (ℓ : ℕ) :
    ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * legendreCoeff g ℓ =
      legendreCoeff (legendreOperator (legendreOperator g)) ℓ := by
  have hLg : ContDiff ℝ 2 (legendreOperator g) := contDiff_legendreOperator (n := 2) hg
  calc ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * legendreCoeff g ℓ
      = ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * legendreCoeff g ℓ) := by ring
    _ = ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (-legendreCoeff (legendreOperator g) ℓ) := by
        rw [mul_add_one_mul_legendreCoeff_eq (hg.of_le (by norm_num)) ℓ]
    _ = -(((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * legendreCoeff (legendreOperator g) ℓ) := by ring
    _ = -(-legendreCoeff (legendreOperator (legendreOperator g)) ℓ) := by
        rw [mul_add_one_mul_legendreCoeff_eq hLg ℓ]
    _ = legendreCoeff (legendreOperator (legendreOperator g)) ℓ := neg_neg _

/-- Any $C^4$ function on `ℝ` has $\sum_{\ell=0}^\infty (2\ell + 1) |\hat{g}(\ell)| < \infty$. -/
theorem summable_two_mul_add_one_mul_abs_legendreCoeff {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) :
    Summable (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) + 1) * |legendreCoeff g ℓ|) := by
  let L2g := legendreOperator (legendreOperator g)
  have hL2g_cont : Continuous L2g :=
    contDiff_zero.mp (contDiff_legendreOperator (n := 0) (contDiff_legendreOperator (n := 2) hg))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL2g_cont.continuousOn
  let B : ℝ := max M 0
  have hB_nn : 0 ≤ B := le_max_right M 0
  have hL2_bound (ℓ : ℕ) : |legendreCoeff L2g ℓ| ≤ 2 * B := by
    rw [legendreCoeff_def, intervalIntegral.integral_of_le (by norm_num)]
    calc |∫ x in Set.Ioc (-1 : ℝ) 1, L2g x * (Polynomial.legendre ℓ).eval x|
        ≤ ∫ x in Set.Ioc (-1 : ℝ) 1, ‖L2g x * (Polynomial.legendre ℓ).eval x‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc (-1 : ℝ) 1, B := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrableOn_const (hs := by simp) (hC := by simp)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hx
          rw [Real.norm_eq_abs, abs_mul]
          calc |L2g x| * |(Polynomial.legendre ℓ).eval x|
              ≤ B * 1 := by
                gcongr
                · exact (hM x hx_icc).trans (le_max_left M 0)
                · exact Polynomial.abs_legendre_eval_le_one ℓ hx_icc
            _ = B := mul_one B
      _ = 2 * B := by
          simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
            Real.volume_Ioc, smul_eq_mul, Measure.real]
          norm_num
  have hsum_tail : Summable (fun ℓ : ℕ ↦ (16 * B) * ((ℓ : ℝ) + 1) ^ (-3 : ℝ)) := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)
    have h3 : Summable (fun ℓ : ℕ ↦ (((ℓ : ℝ) + 1) ^ (3 : ℝ))⁻¹) := by
      have hshift := (summable_nat_add_iff 1).mpr hbase
      simpa [Nat.cast_add, Nat.cast_one] using hshift
    have hrew : (fun ℓ : ℕ ↦ (16 * B) * ((ℓ : ℝ) + 1) ^ (-3 : ℝ)) =
        fun ℓ : ℕ ↦ (16 * B) * (((ℓ : ℝ) + 1) ^ (3 : ℝ))⁻¹ := by
      ext ℓ
      rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1)]
    rw [hrew]
    exact h3.mul_left (16 * B)
  rw [← summable_nat_add_iff 1] at hsum_tail ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_tail
  let ℓ := k + 1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hsq : ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * |legendreCoeff g ℓ| = |legendreCoeff L2g ℓ| := by
    rw [← abs_of_nonneg (sq_nonneg ((ℓ : ℝ) * ((ℓ : ℝ) + 1))), ← abs_mul,
      sq_mul_add_one_mul_legendreCoeff_eq hg ℓ]
  have habs_le : |legendreCoeff g ℓ| ≤ (2 * B) / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hL2_bound ℓ]
  have hnum : 2 * (ℓ : ℝ) + 1 ≤ 2 * ((ℓ : ℝ) + 1) := by linarith
  have hden : ((ℓ : ℝ) + 1) ^ 4 ≤ 4 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h2 : ((ℓ : ℝ) + 1) ^ 2 ≤ 4 * (ℓ : ℝ) ^ 2 := by nlinarith
    calc ((ℓ : ℝ) + 1) ^ 4 = ((ℓ : ℝ) + 1) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := by ring
      _ ≤ (4 * (ℓ : ℝ) ^ 2) * ((ℓ : ℝ) + 1) ^ 2 := by gcongr
      _ = 4 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 := by ring
  calc (2 * (ℓ : ℝ) + 1) * |legendreCoeff g ℓ|
      ≤ (2 * ((ℓ : ℝ) + 1)) * ((2 * B) / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2) := by gcongr
    _ = (16 * B * ((ℓ : ℝ) + 1)) / (4 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2) := by
        field_simp [hℓ_pos.ne', hℓ1_pos.ne']; ring
    _ ≤ (16 * B * ((ℓ : ℝ) + 1)) / ((ℓ : ℝ) + 1) ^ 4 := by gcongr
    _ = (16 * B) * ((ℓ : ℝ) + 1) ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hℓ1_pos.le,
          show ((ℓ : ℝ) + 1) ^ (3 : ℝ) = ((ℓ : ℝ) + 1) ^ (3 : ℕ) by norm_cast]
        field_simp [hℓ1_pos.ne']

end SturmLiouvilleIBP

section ZonalBump

private def piecewiseUnit (c₀ c₁ : ℝ) (p : Polynomial ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then c₀ else if u ≤ 1 then p.eval u else c₁

private lemma contDiff_natCast_succ {n : ℕ} {f : ℝ → ℝ}
    (hd : Differentiable ℝ f) (h : ContDiff ℝ n (deriv f)) :
    ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) f :=
  contDiff_succ_iff_deriv.mpr ⟨hd, by simp, h⟩

private lemma hasDerivAt_piecewiseUnit {c₀ c₁ : ℝ} {p q : Polynomial ℝ}
    (hp0 : p.eval 0 = c₀) (hp1 : p.eval 1 = c₁)
    (hq0 : q.eval 0 = 0) (hq1 : q.eval 1 = 0)
    (hpq : Polynomial.derivative p = q) (u : ℝ) :
    HasDerivAt (piecewiseUnit c₀ c₁ p) (piecewiseUnit 0 0 q u) u := by
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hval : piecewiseUnit 0 0 q u = 0 := by simp [piecewiseUnit, hu0.le]
    rw [hval]
    refine (hasDerivAt_const u c₀).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu0] with t ht
    simp [piecewiseUnit, ht.le]
  · have hval : piecewiseUnit 0 0 q 0 = 0 := by simp [piecewiseUnit]
    rw [hval, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const 0 (Set.Iic (0 : ℝ)) c₀).congr
        (fun t ht ↦ by simp [piecewiseUnit, show t ≤ 0 from ht]) (by simp [piecewiseUnit])
    · have h0 : HasDerivWithinAt (fun t ↦ p.eval t) 0 (Set.Ici (0 : ℝ)) 0 := by
        have hd := (p.hasDerivAt (0 : ℝ)).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
        rwa [hpq, hq0] at hd
      have hev : piecewiseUnit c₀ c₁ p =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] fun t ↦ p.eval t := by
        filter_upwards [Icc_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with t ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp [piecewiseUnit, hp0]
        · simp [piecewiseUnit, not_le.mpr ht0, ht.2]
      exact h0.congr_of_eventuallyEq hev (by simp [piecewiseUnit, hp0])
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hval : piecewiseUnit 0 0 q u = q.eval u := by
        simp [piecewiseUnit, not_le.mpr hu0, hu1.le]
      rw [hval]
      have hd := p.hasDerivAt u
      rw [hpq] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
      simp [piecewiseUnit, not_le.mpr ht.1, ht.2.le]
    · have hval : piecewiseUnit 0 0 q 1 = 0 := by simp [piecewiseUnit, hq1]
      rw [hval, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have h1 : HasDerivWithinAt (fun t ↦ p.eval t) 0 (Set.Iic (1 : ℝ)) 1 := by
          have hd := (p.hasDerivAt (1 : ℝ)).hasDerivWithinAt (s := Set.Iic (1 : ℝ))
          rwa [hpq, hq1] at hd
        have hev : piecewiseUnit c₀ c₁ p =ᶠ[nhdsWithin (1 : ℝ) (Set.Iic 1)] fun t ↦ p.eval t := by
          filter_upwards [Icc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with t ht
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp [piecewiseUnit, hp0]
          · simp [piecewiseUnit, not_le.mpr ht0, ht.2]
        exact h1.congr_of_eventuallyEq hev (by simp [piecewiseUnit, hp1])
      · refine (hasDerivWithinAt_const 1 (Set.Ici (1 : ℝ)) c₁).congr (fun t ht ↦ ?_)
          (by simp [piecewiseUnit, hp1])
        rcases eq_or_lt_of_le ht with rfl | ht1
        · simp [piecewiseUnit, hp1]
        · simp [piecewiseUnit, not_le.mpr (zero_lt_one.trans ht1), not_le.mpr ht1]
    · have hval : piecewiseUnit 0 0 q u = 0 := by
        simp [piecewiseUnit, not_le.mpr (zero_lt_one.trans hu1), not_le.mpr hu1]
      rw [hval]
      refine (hasDerivAt_const u c₁).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu1] with t ht
      simp [piecewiseUnit, not_le.mpr (zero_lt_one.trans ht), not_le.mpr ht]

private lemma continuous_piecewiseUnit {p : Polynomial ℝ}
    (hp0 : p.eval 0 = 0) (hp1 : p.eval 1 = 0) :
    Continuous (piecewiseUnit 0 0 p) := by
  unfold piecewiseUnit
  refine Continuous.if_le continuous_const
    (Continuous.if_le (continuous_poly_eval p)
      continuous_const continuous_id continuous_const fun u hu ↦ by rw [hu, hp1])
    continuous_id continuous_const fun u hu ↦ by
      rw [hu]; simp [hp0]

private def stepPoly0 : Polynomial ℝ :=
  Polynomial.C 126 * Polynomial.X ^ 5 - Polynomial.C 420 * Polynomial.X ^ 6 +
    Polynomial.C 540 * Polynomial.X ^ 7 - Polynomial.C 315 * Polynomial.X ^ 8 +
    Polynomial.C 70 * Polynomial.X ^ 9

private def stepPoly1 : Polynomial ℝ := Polynomial.derivative stepPoly0

private def stepPoly2 : Polynomial ℝ := Polynomial.derivative stepPoly1

private def stepPoly3 : Polynomial ℝ := Polynomial.derivative stepPoly2

private def stepPoly4 : Polynomial ℝ := Polynomial.derivative stepPoly3

private lemma stepPoly_evals :
    stepPoly0.eval 0 = 0 ∧ stepPoly0.eval 1 = 1 ∧
      stepPoly1.eval 0 = 0 ∧ stepPoly1.eval 1 = 0 ∧
      stepPoly2.eval 0 = 0 ∧ stepPoly2.eval 1 = 0 ∧
      stepPoly3.eval 0 = 0 ∧ stepPoly3.eval 1 = 0 ∧
      stepPoly4.eval 0 = 0 ∧ stepPoly4.eval 1 = 0 := by
  simp only [stepPoly4, stepPoly3, stepPoly2, stepPoly1, stepPoly0,
    Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.cast_ofNat]
  norm_num

private def unitStepC4 : ℝ → ℝ := piecewiseUnit 0 1 stepPoly0

private lemma deriv_unitStepC4_eq : deriv unitStepC4 = piecewiseUnit 0 0 stepPoly1 := by
  ext u
  obtain ⟨h00, h01, h10, h11, _⟩ := stepPoly_evals
  exact (hasDerivAt_piecewiseUnit h00 h01 h10 h11 rfl u).deriv

private lemma deriv_deriv_unitStepC4_eq :
    deriv (deriv unitStepC4) = piecewiseUnit 0 0 stepPoly2 := by
  rw [deriv_unitStepC4_eq]
  ext u
  obtain ⟨_, _, h10, h11, h20, h21, _⟩ := stepPoly_evals
  exact (hasDerivAt_piecewiseUnit h10 h11 h20 h21 rfl u).deriv

private lemma contDiff_unitStepC4 : ContDiff ℝ 4 unitStepC4 := by
  obtain ⟨h00, h01, h10, h11, h20, h21, h30, h31, h40, h41⟩ := stepPoly_evals
  have h4 : ContDiff ℝ ((0 : ℕ) : ℕ∞) (piecewiseUnit 0 0 stepPoly4) :=
    contDiff_zero.mpr (continuous_piecewiseUnit h40 h41)
  have h3 : ContDiff ℝ ((1 : ℕ) : ℕ∞) (piecewiseUnit 0 0 stepPoly3) := by
    refine contDiff_natCast_succ
      (fun u ↦ (hasDerivAt_piecewiseUnit h30 h31 h40 h41 rfl u).differentiableAt) ?_
    rwa [show deriv (piecewiseUnit 0 0 stepPoly3) = piecewiseUnit 0 0 stepPoly4 from
      funext fun u ↦ (hasDerivAt_piecewiseUnit h30 h31 h40 h41 rfl u).deriv]
  have h2 : ContDiff ℝ ((2 : ℕ) : ℕ∞) (piecewiseUnit 0 0 stepPoly2) := by
    refine contDiff_natCast_succ
      (fun u ↦ (hasDerivAt_piecewiseUnit h20 h21 h30 h31 rfl u).differentiableAt) ?_
    rwa [show deriv (piecewiseUnit 0 0 stepPoly2) = piecewiseUnit 0 0 stepPoly3 from
      funext fun u ↦ (hasDerivAt_piecewiseUnit h20 h21 h30 h31 rfl u).deriv]
  have h1 : ContDiff ℝ ((3 : ℕ) : ℕ∞) (piecewiseUnit 0 0 stepPoly1) := by
    refine contDiff_natCast_succ
      (fun u ↦ (hasDerivAt_piecewiseUnit h10 h11 h20 h21 rfl u).differentiableAt) ?_
    rwa [show deriv (piecewiseUnit 0 0 stepPoly1) = piecewiseUnit 0 0 stepPoly2 from
      funext fun u ↦ (hasDerivAt_piecewiseUnit h10 h11 h20 h21 rfl u).deriv]
  have h0 : ContDiff ℝ ((4 : ℕ) : ℕ∞) unitStepC4 := by
    refine contDiff_natCast_succ
      (fun u ↦ (hasDerivAt_piecewiseUnit h00 h01 h10 h11 rfl u).differentiableAt) ?_
    rwa [deriv_unitStepC4_eq]
  simpa using h0

private lemma differentiable_unitStepC4 : Differentiable ℝ unitStepC4 := by
  obtain ⟨h00, h01, h10, h11, _⟩ := stepPoly_evals
  exact fun u ↦ (hasDerivAt_piecewiseUnit h00 h01 h10 h11 rfl u).differentiableAt

private lemma differentiable_deriv_unitStepC4 : Differentiable ℝ (deriv unitStepC4) := by
  rw [deriv_unitStepC4_eq]
  obtain ⟨_, _, h10, h11, h20, h21, _⟩ := stepPoly_evals
  exact fun u ↦ (hasDerivAt_piecewiseUnit h10 h11 h20 h21 rfl u).differentiableAt

private lemma stepPoly1_factor (u : ℝ) :
    stepPoly1.eval u = 630 * u ^ 4 * (1 - u) ^ 4 := by
  simp only [stepPoly1, stepPoly0, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_ofNat]
  ring

private lemma stepPoly2_factor (u : ℝ) :
    stepPoly2.eval u = 2520 * u ^ 3 * (1 - u) ^ 3 * (1 - 2 * u) := by
  simp only [stepPoly2, stepPoly1, stepPoly0, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_ofNat]
  ring

private lemma unitStepC4_bounds (u : ℝ) :
    0 ≤ unitStepC4 u ∧ unitStepC4 u ≤ 1 ∧
      |deriv unitStepC4 u| ≤ 630 ∧ |deriv (deriv unitStepC4) u| ≤ 2520 := by
  have hd1_nonneg (t : ℝ) : 0 ≤ deriv unitStepC4 t := by
    rw [deriv_unitStepC4_eq]; unfold piecewiseUnit
    split_ifs with h0 h1
    · exact le_rfl
    · rw [stepPoly1_factor]; positivity
    · exact le_rfl
  have hmono : Monotone unitStepC4 :=
    monotone_of_deriv_nonneg differentiable_unitStepC4 hd1_nonneg
  have hu0 : unitStepC4 0 = 0 := by simp [unitStepC4, piecewiseUnit]
  have hu1 : unitStepC4 1 = 1 := by simp [unitStepC4, piecewiseUnit, stepPoly_evals.2.1]
  have hlow : 0 ≤ unitStepC4 u := by
    rcases le_total u 0 with h | h
    · simp [unitStepC4, piecewiseUnit, h]
    · rw [← hu0]; exact hmono h
  have hhigh : unitStepC4 u ≤ 1 := by
    rcases le_total u 1 with h | h
    · rw [← hu1]; exact hmono h
    · simp only [unitStepC4, piecewiseUnit, show ¬u ≤ 0 by linarith, ↓reduceIte]
      split_ifs with h1
      · have : u = 1 := le_antisymm h1 h
        subst this
        rw [stepPoly_evals.2.1]
      · exact le_rfl
  have hd1_abs : |deriv unitStepC4 u| ≤ 630 := by
    rw [deriv_unitStepC4_eq]; unfold piecewiseUnit
    split_ifs with h0 h1
    · norm_num
    · rw [stepPoly1_factor, abs_of_nonneg (by positivity)]
      have hu_nn : 0 ≤ u := (not_le.mp h0).le
      have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr h1
      calc 630 * u ^ 4 * (1 - u) ^ 4
          ≤ 630 * 1 ^ 4 * 1 ^ 4 := by gcongr; linarith
        _ = 630 := by norm_num
    · norm_num
  have hd2_abs : |deriv (deriv unitStepC4) u| ≤ 2520 := by
    rw [deriv_deriv_unitStepC4_eq]; unfold piecewiseUnit
    split_ifs with h0 h1
    · norm_num
    · rw [stepPoly2_factor, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2520)]
      have hu_nn : 0 ≤ u := (not_le.mp h0).le
      have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr h1
      have h12u : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc 2520 * |u ^ 3| * |(1 - u) ^ 3| * |1 - 2 * u|
          ≤ 2520 * 1 * 1 * 1 := by
            gcongr
            · rw [abs_of_nonneg (pow_nonneg hu_nn 3)]; exact pow_le_one₀ hu_nn h1
            · rw [abs_of_nonneg (pow_nonneg h1u_nn 3)]; exact pow_le_one₀ h1u_nn (by linarith)
        _ = 2520 := by norm_num
    · norm_num
  exact ⟨hlow, hhigh, hd1_abs, hd2_abs⟩

private def zonalCapBump (δ t : ℝ) : ℝ :=
  unitStepC4 ((t - (1 - δ)) / δ)

private lemma contDiff_zonalCapBump {δ : ℝ} : ContDiff ℝ 4 (zonalCapBump δ) :=
  contDiff_unitStepC4.comp (by fun_prop)

private lemma zonalCapBump_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 1 - δ) :
    zonalCapBump δ t = 0 := by
  have hu : (t - (1 - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp only [zonalCapBump, unitStepC4, piecewiseUnit, hu, ↓reduceIte]

private lemma zonalCapBump_one {δ : ℝ} (hδ : 0 < δ) : zonalCapBump δ 1 = 1 := by
  have hu : (1 - (1 - δ)) / δ = 1 := by
    rw [show (1 : ℝ) - (1 - δ) = δ by ring, div_self hδ.ne']
  rw [zonalCapBump, hu]
  simp [unitStepC4, piecewiseUnit, stepPoly_evals.2.1]

private lemma deriv_zonalCapBump {δ : ℝ} (t : ℝ) :
    deriv (zonalCapBump δ) t = deriv unitStepC4 ((t - (1 - δ)) / δ) * (1 / δ) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - (1 - δ)) / δ) (1 / δ) t := by
    simpa using ((hasDerivAt_id t).sub_const (1 - δ)).div_const δ
  exact ((differentiable_unitStepC4 _).hasDerivAt.comp t hlin).deriv

private lemma deriv_deriv_zonalCapBump {δ : ℝ} (t : ℝ) :
    deriv (deriv (zonalCapBump δ)) t =
      deriv (deriv unitStepC4) ((t - (1 - δ)) / δ) * (1 / δ) ^ 2 := by
  rw [show deriv (zonalCapBump δ) = fun x ↦ deriv unitStepC4 ((x - (1 - δ)) / δ) * (1 / δ) from
    funext deriv_zonalCapBump]
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - (1 - δ)) / δ) (1 / δ) t := by
    simpa using ((hasDerivAt_id t).sub_const (1 - δ)).div_const δ
  have hcomp := ((differentiable_deriv_unitStepC4 _).hasDerivAt.comp t hlin).mul_const (1 / δ)
  simpa [sq, mul_assoc] using hcomp.deriv

private lemma legendreOperator_zonalCapBump_eq_zero_of_lt {δ t : ℝ} (hδ : 0 < δ) (ht : t < 1 - δ) :
    legendreOperator (zonalCapBump δ) t = 0 := by
  have hev : zonalCapBump δ =ᶠ[nhds t] 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact zonalCapBump_eq_zero_of_le hδ hs.le
  have hd1 : deriv (zonalCapBump δ) =ᶠ[nhds t] 0 :=
    (hev.deriv).trans (Eventually.of_forall fun _ ↦ deriv_const _ _)
  have hd2 : deriv (deriv (zonalCapBump δ)) =ᶠ[nhds t] 0 :=
    (hd1.deriv).trans (Eventually.of_forall fun _ ↦ deriv_const _ _)
  simp [legendreOperator_apply, hd1.eq_of_nhds, hd2.eq_of_nhds]

private lemma legendreOperator_zonalCapBump_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 1 - δ) :
    legendreOperator (zonalCapBump δ) t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact legendreOperator_zonalCapBump_eq_zero_of_lt hδ hlt
  · have hcont : Continuous (legendreOperator (zonalCapBump δ)) :=
      contDiff_zero.mp (contDiff_legendreOperator (n := 0)
        (contDiff_zonalCapBump.of_le (by norm_num)))
    have ht0 : Tendsto (fun k : ℕ ↦ (1 - δ) - 1 / ((k : ℝ) + 1)) atTop (nhds (1 - δ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h1
    have hev : ∀ k : ℕ, legendreOperator (zonalCapBump δ) ((1 - δ) - 1 / ((k : ℝ) + 1)) = 0 :=
      fun k ↦ legendreOperator_zonalCapBump_eq_zero_of_lt hδ (sub_lt_self _ (by positivity))
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp ht0)
      (by simp only [Function.comp_def, hev]; exact tendsto_const_nhds)

private lemma integral_zonalCapBump_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∫ t in (-1 : ℝ)..1, (zonalCapBump δ t) ^ 2 ≤ δ := by
  have hcont : Continuous fun t ↦ (zonalCapBump δ t) ^ 2 :=
    (contDiff_zonalCapBump.continuous).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) (1 - δ)) (hcont.intervalIntegrable (1 - δ) 1)]
  have hleft : ∫ t in (-1 : ℝ)..(1 - δ), (zonalCapBump δ t) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [zonalCapBump_eq_zero_of_le hδ0 ht.2, sq, zero_mul]
  have hright : ∫ t in (1 - δ)..1, (zonalCapBump δ t) ^ 2 ≤ δ := by
    calc ∫ t in (1 - δ)..1, (zonalCapBump δ t) ^ 2
        ≤ ∫ _ in (1 - δ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcont.intervalIntegrable (1 - δ) 1) intervalIntegrable_const fun t _ ↦ ?_
          obtain ⟨h0, h1, _⟩ := unitStepC4_bounds ((t - (1 - δ)) / δ)
          dsimp [zonalCapBump]
          rw [← sq_abs, abs_of_nonneg h0]
          exact pow_le_one₀ h0 h1
      _ = δ := by simp
  linarith

private lemma integral_legendreOperator_zonalCapBump_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∫ t in (-1 : ℝ)..1, (legendreOperator (zonalCapBump δ) t) ^ 2 ≤ 6300 ^ 2 / δ := by
  have hLg_cont : Continuous (legendreOperator (zonalCapBump δ)) :=
    contDiff_zero.mp (contDiff_legendreOperator (n := 0)
      (contDiff_zonalCapBump.of_le (by norm_num)))
  have hcont : Continuous fun t ↦ (legendreOperator (zonalCapBump δ) t) ^ 2 := hLg_cont.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) (1 - δ)) (hcont.intervalIntegrable (1 - δ) 1)]
  have hleft : ∫ t in (-1 : ℝ)..(1 - δ), (legendreOperator (zonalCapBump δ) t) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [legendreOperator_zonalCapBump_eq_zero_of_le hδ0 ht.2, sq, zero_mul]
  have hright : ∫ t in (1 - δ)..1, (legendreOperator (zonalCapBump δ) t) ^ 2 ≤ 6300 ^ 2 / δ := by
    calc ∫ t in (1 - δ)..1, (legendreOperator (zonalCapBump δ) t) ^ 2
        ≤ ∫ _ in (1 - δ)..1, (6300 / δ) ^ 2 := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcont.intervalIntegrable (1 - δ) 1) intervalIntegrable_const fun t ht ↦ ?_
          obtain ⟨_, _, hd1, hd2⟩ := unitStepC4_bounds ((t - (1 - δ)) / δ)
          have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hδ2]
          have h1t_le : 1 - t ^ 2 ≤ 2 * δ := by nlinarith [ht.1, ht.2, hδ2]
          have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hδ2], ht.2⟩
          have hd1_t : |deriv (zonalCapBump δ) t| ≤ 630 / δ := by
            rw [deriv_zonalCapBump, abs_mul, abs_of_pos (one_div_pos.mpr hδ0)]
            calc |deriv unitStepC4 ((t - (1 - δ)) / δ)| * (1 / δ)
                ≤ 630 * (1 / δ) := by gcongr
              _ = 630 / δ := by ring
          have hd2_t : |deriv (deriv (zonalCapBump δ)) t| ≤ 2520 / δ ^ 2 := by
            rw [deriv_deriv_zonalCapBump, abs_mul, abs_of_pos (sq_pos_of_pos (one_div_pos.mpr hδ0))]
            calc |deriv (deriv unitStepC4) ((t - (1 - δ)) / δ)| * (1 / δ) ^ 2
                ≤ 2520 * (1 / δ) ^ 2 := by gcongr
              _ = 2520 / δ ^ 2 := by ring
          have hLg_abs : |legendreOperator (zonalCapBump δ) t| ≤ 6300 / δ := by
            rw [legendreOperator_apply]
            calc |(1 - t ^ 2) * deriv (deriv (zonalCapBump δ)) t -
                    2 * t * deriv (zonalCapBump δ) t|
                ≤ |(1 - t ^ 2) * deriv (deriv (zonalCapBump δ)) t| +
                    |2 * t * deriv (zonalCapBump δ) t| := abs_sub _ _
              _ = (1 - t ^ 2) * |deriv (deriv (zonalCapBump δ)) t| +
                    2 * |t| * |deriv (zonalCapBump δ) t| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg h1t]
                  norm_num
              _ ≤ (2 * δ) * (2520 / δ ^ 2) + 2 * 1 * (630 / δ) := by gcongr
              _ = 6300 / δ := by field_simp [hδ0.ne']; ring
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hLg_abs 2
      _ = 6300 ^ 2 / δ := by
          simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]
          field_simp [hδ0.ne']
  linarith

end ZonalBump

section ZonalRKHS

private lemma sum_norm_sphericalHarmonic_sq (ℓ : ℕ) (θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) π) :
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖sphericalHarmonic ℓ m θ φ‖ ^ 2 =
      (2 * (ℓ : ℝ) + 1) / (4 * π) := by
  have hadd := congr_arg Complex.re (legendre_sphericalCos ℓ θ θ hφ hφ)
  rw [sphericalCos_self, Polynomial.legendre_eval_one, Complex.ofReal_one, Complex.one_re,
    Complex.re_ofReal_mul, Complex.re_sum] at hadd
  have hterm (m : ℤ) :
      (sphericalHarmonic ℓ m θ φ * star (sphericalHarmonic ℓ m θ φ)).re =
        ‖sphericalHarmonic ℓ m θ φ‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hterm] at hadd
  have hpos : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hpi : (4 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpos, hpi] at hadd ⊢
  linarith

/-- Summability of the weighted zonal RKHS energy series for any $s > 0$ and any finite
configuration of spherical nodes and weights. -/
theorem summable_zonal_rkhs_series {s : ℝ} (hs0 : 0 < s) (n : ℕ) (θ₀ φ₀ : ℝ)
    (hφ₀ : φ₀ ∈ Set.Icc (0 : ℝ) π) (θ φ : Fin n → ℝ)
    (hφ : ∀ j : Fin n, φ j ∈ Set.Icc (0 : ℝ) π) (γ : Fin n → ℝ) :
    Summable (fun ℓ : ℕ ↦ (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        ‖sphericalHarmonic ℓ m θ₀ φ₀ -
          ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2) := by
  let M : ℝ := (n + 1 : ℝ) * (1 + ∑ j : Fin n, (γ j) ^ 2) / (2 * π)
  have hM_nn : 0 ≤ M := by positivity
  have hdom : Summable (fun ℓ : ℕ ↦ M * ((ℓ : ℝ) + 1) ^ (-(s + 1))) := by
    have hs1 : 1 < s + 1 := by linarith
    have hbase0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (s + 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hs1
    have hbase : Summable (fun ℓ : ℕ ↦ (((ℓ : ℝ) + 1) ^ (s + 1))⁻¹) := by
      have hshift := (summable_nat_add_iff 1).mpr hbase0
      simpa [Nat.cast_add, Nat.cast_one] using hshift
    have hrew : (fun ℓ : ℕ ↦ M * ((ℓ : ℝ) + 1) ^ (-(s + 1))) =
        fun ℓ : ℕ ↦ M * (((ℓ : ℝ) + 1) ^ (s + 1))⁻¹ := by
      ext ℓ
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1)]
    rw [hrew]
    exact hbase.mul_left M
  refine Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun ℓ ↦ ?_) hdom
  have hpt (m : ℤ) :
      ‖sphericalHarmonic ℓ m θ₀ φ₀ -
          ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2 ≤
        (1 + ∑ j : Fin n, (γ j) ^ 2) * (‖sphericalHarmonic ℓ m θ₀ φ₀‖ ^ 2 +
          ∑ j : Fin n, ‖sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2) := by
    let u : Option (Fin n) → ℝ
      | none => 1
      | some j => |γ j|
    let v : Option (Fin n) → ℝ
      | none => ‖sphericalHarmonic ℓ m θ₀ φ₀‖
      | some j => ‖sphericalHarmonic ℓ m (θ j) (φ j)‖
    have htri :
        ‖sphericalHarmonic ℓ m θ₀ φ₀ -
            ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ≤
          ∑ i : Option (Fin n), u i * v i := by
      rw [Fintype.sum_option]
      dsimp [u, v]
      rw [one_mul]
      calc ‖sphericalHarmonic ℓ m θ₀ φ₀ -
              ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖
          ≤ ‖sphericalHarmonic ℓ m θ₀ φ₀‖ +
              ‖∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ := norm_sub_le _ _
        _ ≤ ‖sphericalHarmonic ℓ m θ₀ φ₀‖ +
              ∑ j : Fin n, ‖(γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ := by
            gcongr; exact norm_sum_le _ _
        _ = ‖sphericalHarmonic ℓ m θ₀ φ₀‖ +
              ∑ j : Fin n, |γ j| * ‖sphericalHarmonic ℓ m (θ j) (φ j)‖ := by
            simp [Complex.norm_real]
    calc ‖sphericalHarmonic ℓ m θ₀ φ₀ -
            ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2
        ≤ (∑ i : Option (Fin n), u i * v i) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i : Option (Fin n), u i ^ 2) * (∑ i : Option (Fin n), v i ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      _ = (1 + ∑ j : Fin n, (γ j) ^ 2) * (‖sphericalHarmonic ℓ m θ₀ φ₀‖ ^ 2 +
            ∑ j : Fin n, ‖sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2) := by
          rw [Fintype.sum_option, Fintype.sum_option]
          dsimp [u, v]
          simp only [one_pow, sq_abs]
  have hsum_m :
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖sphericalHarmonic ℓ m θ₀ φ₀ -
            ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2 ≤
        (1 + ∑ j : Fin n, (γ j) ^ 2) * ((n + 1 : ℝ) * ((2 * (ℓ : ℝ) + 1) / (4 * π))) := by
    calc ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            ‖sphericalHarmonic ℓ m θ₀ φ₀ -
              ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2
        ≤ ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            (1 + ∑ j : Fin n, (γ j) ^ 2) * (‖sphericalHarmonic ℓ m θ₀ φ₀‖ ^ 2 +
              ∑ j : Fin n, ‖sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ hpt m
      _ = (1 + ∑ j : Fin n, (γ j) ^ 2) *
            ((∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖sphericalHarmonic ℓ m θ₀ φ₀‖ ^ 2) +
              ∑ j : Fin n, ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
                ‖sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
      _ = (1 + ∑ j : Fin n, (γ j) ^ 2) * ((n + 1 : ℝ) * ((2 * (ℓ : ℝ) + 1) / (4 * π))) := by
          rw [sum_norm_sphericalHarmonic_sq ℓ θ₀ hφ₀]
          simp_rw [sum_norm_sphericalHarmonic_sq ℓ _ (hφ _)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have h2ℓ1 : 2 * (ℓ : ℝ) + 1 ≤ 2 * ((ℓ : ℝ) + 1) := by linarith
  calc (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
          ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            ‖sphericalHarmonic ℓ m θ₀ φ₀ -
              ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2
      ≤ (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
          ((1 + ∑ j : Fin n, (γ j) ^ 2) * ((n + 1 : ℝ) * ((2 * (ℓ : ℝ) + 1) / (4 * π)))) := by
        gcongr
    _ ≤ (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
          ((1 + ∑ j : Fin n, (γ j) ^ 2) * ((n + 1 : ℝ) * ((2 * ((ℓ : ℝ) + 1)) / (4 * π)))) := by
        gcongr
    _ = M * (((ℓ : ℝ) + 1) ^ (-(s + 2)) * ((ℓ : ℝ) + 1)) := by
        dsimp [M]; field_simp [Real.pi_ne_zero]; ring
    _ = M * ((ℓ : ℝ) + 1) ^ (-(s + 1)) := by
        congr 1
        have h1 : (ℓ : ℝ) + 1 = ((ℓ : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
        nth_rw 2 [h1]
        rw [← Real.rpow_add hℓ1_pos]
        congr 1; ring

/-- **Zonal Sobolev RKHS quantitative separation lower bound**: for every smoothness
exponent $s \in (0, 1]$, there exists $C > 0$ such that for every target point $(\theta_0, \phi_0)$,
any nodes $\{(\theta_j, \phi_j)\}_{j < n}$ at spherical distance at least $\varepsilon \in [0, \pi]$
from $(\theta_0, \phi_0)$ (i.e.
$\cos\gamma(\theta_0, \phi_0; \theta_j, \phi_j) \le \cos\varepsilon$),
and any real coefficients $\gamma_j$,
$C \varepsilon^s \le \sum_{\ell=0}^\infty (\ell + 1)^{-(s+2)} \sum_{m=-\ell}^\ell
\bigl\|Y_\ell^m(\theta_0, \phi_0) - \sum_j \gamma_j Y_\ell^m(\theta_j, \phi_j)\bigr\|^2$. -/
theorem zonal_rkhs_lower_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (θ₀ φ₀ : ℝ), φ₀ ∈ Set.Icc (0 : ℝ) π →
      ∀ (θ φ : Fin n → ℝ), (∀ j : Fin n, φ j ∈ Set.Icc (0 : ℝ) π) →
      ∀ (γ : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε → ε ≤ π →
      (∀ j : Fin n, sphericalCos θ₀ φ₀ (θ j) (φ j) ≤ Real.cos ε) →
      C * ε ^ s ≤ ∑' ℓ : ℕ, (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖sphericalHarmonic ℓ m θ₀ φ₀ -
            ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)‖ ^ 2 := by
  let K : ℝ := 2 * π * ((1 + π) ^ 3 / 2 + 2 * 6300 ^ 2 * π ^ 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨1 / K, one_div_pos.mpr hK_pos, fun n θ₀ φ₀ hφ₀ θ φ hφ γ ε hε0 hεπ hsep ↦ ?_⟩
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · rw [Real.zero_rpow hs0.ne', mul_zero]
    exact tsum_nonneg fun ℓ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let δ : ℝ := 1 - Real.cos ε
  have hδ0 : 0 < δ := by
    have hcos_lt : Real.cos ε < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hεπ hε_pos
    rw [Real.cos_zero] at hcos_lt
    dsimp [δ]; linarith
  have hδ2 : δ ≤ 2 := by
    dsimp [δ]; linarith [Real.neg_one_le_cos ε]
  have hδ_half : δ = 2 * Real.sin (ε / 2) ^ 2 := by
    have h2 : Real.cos ε = 2 * Real.cos (ε / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (ε / 2)
    have hsc := Real.sin_sq_add_cos_sq (ε / 2)
    dsimp [δ]; linarith
  have hδ_upper : δ ≤ (1 / 2) * ε ^ 2 := by
    have hsin : Real.sin (ε / 2) ≤ ε / 2 := Real.sin_le (by linarith)
    have hsin_nn : 0 ≤ Real.sin (ε / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    calc δ = 2 * Real.sin (ε / 2) ^ 2 := hδ_half
      _ ≤ 2 * (ε / 2) ^ 2 := by gcongr
      _ = (1 / 2) * ε ^ 2 := by ring
  have hδ_lower : (2 / π ^ 2) * ε ^ 2 ≤ δ := by
    have hsin : (2 / π) * (ε / 2) ≤ Real.sin (ε / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hsin_eq : ε / π ≤ Real.sin (ε / 2) := by
      convert hsin using 1; field_simp [Real.pi_ne_zero]
    calc (2 / π ^ 2) * ε ^ 2 = 2 * (ε / π) ^ 2 := by ring
      _ ≤ 2 * Real.sin (ε / 2) ^ 2 := by gcongr
      _ = δ := hδ_half.symm
  let g : ℝ → ℝ := zonalCapBump δ
  let Lg : ℝ → ℝ := legendreOperator g
  have hg_cd4 : ContDiff ℝ 4 g := contDiff_zonalCapBump
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := hg_cd4.continuous.continuousOn
  have hg_sum : Summable (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) + 1) * |legendreCoeff g ℓ|) :=
    summable_two_mul_add_one_mul_abs_legendreCoeff hg_cd4
  have hg_one : g (sphericalCos θ₀ φ₀ θ₀ φ₀) = 1 := by
    rw [sphericalCos_self]; exact zonalCapBump_one hδ0
  have hg_nodes (j : Fin n) : g (sphericalCos θ₀ φ₀ (θ j) (φ j)) = 0 :=
    zonalCapBump_eq_zero_of_le hδ0 (by dsimp [δ]; linarith [hsep j])
  let Pdiff (ℓ : ℕ) : ℝ :=
    (Polynomial.legendre ℓ).eval (sphericalCos θ₀ φ₀ θ₀ φ₀) -
      ∑ j : Fin n, γ j * (Polynomial.legendre ℓ).eval (sphericalCos θ₀ φ₀ (θ j) (φ j))
  have h0_sum : Summable (fun ℓ : ℕ ↦ ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ *
      (Polynomial.legendre ℓ).eval (sphericalCos θ₀ φ₀ θ₀ φ₀)) :=
    summable_legendreCoeff_mul_legendre hg_sum (sphericalCos_mem_Icc θ₀ φ₀ θ₀ φ₀)
  have hj_sum (j : Fin n) : Summable (fun ℓ : ℕ ↦ γ j * (((2 * (ℓ : ℝ) + 1) / 2) *
      legendreCoeff g ℓ * (Polynomial.legendre ℓ).eval (sphericalCos θ₀ φ₀ (θ j) (φ j)))) :=
    (summable_legendreCoeff_mul_legendre hg_sum (sphericalCos_mem_Icc θ₀ φ₀ (θ j) (φ j))).mul_left _
  have hrew : (fun ℓ : ℕ ↦ ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ * Pdiff ℓ) =
      fun ℓ : ℕ ↦ (((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ *
        (Polynomial.legendre ℓ).eval (sphericalCos θ₀ φ₀ θ₀ φ₀)) -
        ∑ j : Fin n, γ j * (((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ *
          (Polynomial.legendre ℓ).eval (sphericalCos θ₀ φ₀ (θ j) (φ j))) := by
    ext ℓ; dsimp [Pdiff]; rw [mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hPdiff_sum :
      Summable (fun ℓ : ℕ ↦ ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ * Pdiff ℓ) := by
    rw [hrew]
    exact h0_sum.sub (summable_sum fun j _ ↦ hj_sum j)
  have h1_real :
      ∑' ℓ : ℕ, ((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ * Pdiff ℓ = 1 := by
    have h0 := tsum_legendreCoeff_mul_legendre_eq hg_cont hg_sum (sphericalCos_mem_Icc θ₀ φ₀ θ₀ φ₀)
    have hj (j : Fin n) :=
      tsum_legendreCoeff_mul_legendre_eq hg_cont hg_sum (sphericalCos_mem_Icc θ₀ φ₀ (θ j) (φ j))
    rw [hrew, h0_sum.tsum_sub (summable_sum fun j _ ↦ hj_sum j),
      Summable.tsum_finsetSum (fun j _ ↦ hj_sum j)]
    simp_rw [tsum_mul_left, h0, hj, hg_one, hg_nodes]
    simp
  let a (ℓ : ℕ) (m : ℤ) : ℂ :=
    ((2 * π * legendreCoeff g ℓ : ℝ) : ℂ) * star (sphericalHarmonic ℓ m θ₀ φ₀)
  let b (ℓ : ℕ) (m : ℤ) : ℂ :=
    sphericalHarmonic ℓ m θ₀ φ₀ - ∑ j : Fin n, (γ j : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j)
  let termC (ℓ : ℕ) : ℂ := ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), a ℓ m * b ℓ m
  have htermC_eq (ℓ : ℕ) :
      termC ℓ = ((((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ * Pdiff ℓ : ℝ) : ℂ) := by
    have hadd0 := legendre_sphericalCos ℓ θ₀ θ₀ hφ₀ hφ₀
    have haddj (j : Fin n) :
        (((Polynomial.legendre ℓ).eval (sphericalCos θ₀ φ₀ (θ j) (φ j)) : ℝ) : ℂ) =
          ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
              sphericalHarmonic ℓ m (θ j) (φ j) * star (sphericalHarmonic ℓ m θ₀ φ₀) := by
      rw [sphericalCos_comm]
      exact legendre_sphericalCos ℓ (θ j) θ₀ (hφ j) hφ₀
    have hPdiff_C : (Pdiff ℓ : ℂ) = ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), star (sphericalHarmonic ℓ m θ₀ φ₀) * b ℓ m := by
      dsimp [Pdiff, b]
      rw [Complex.ofReal_sub, Complex.ofReal_sum, hadd0]
      simp_rw [Complex.ofReal_mul, haddj]
      have hsum_j :
          ∑ j : Fin n, ((γ j : ℝ) : ℂ) *
            (((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
                sphericalHarmonic ℓ m (θ j) (φ j) * star (sphericalHarmonic ℓ m θ₀ φ₀)) =
          ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
              star (sphericalHarmonic ℓ m θ₀ φ₀) *
                ∑ j : Fin n, ((γ j : ℝ) : ℂ) * sphericalHarmonic ℓ m (θ j) (φ j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_j, ← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Complex.star_def]
      ring
    have hpos : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    have hscale :
        (((2 * (ℓ : ℝ) + 1) / 2 : ℝ) : ℂ) * ((legendreCoeff g ℓ : ℝ) : ℂ) *
          ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) = ((2 * π * legendreCoeff g ℓ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      field_simp [hpos]
      ring
    dsimp [termC, a]
    calc ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            ((2 * π * legendreCoeff g ℓ : ℝ) : ℂ) * star (sphericalHarmonic ℓ m θ₀ φ₀) * b ℓ m
        = ((2 * π * legendreCoeff g ℓ : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), star (sphericalHarmonic ℓ m θ₀ φ₀) * b ℓ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (((2 * (ℓ : ℝ) + 1) / 2 : ℝ) : ℂ) * ((legendreCoeff g ℓ : ℝ) : ℂ) *
            ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), star (sphericalHarmonic ℓ m θ₀ φ₀) * b ℓ m := by
          rw [hscale]
      _ = ((((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ * Pdiff ℓ : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul, hPdiff_C]
          ring
  have htermC_fun : termC = fun (ℓ : ℕ) ↦
      ((((2 * (ℓ : ℝ) + 1) / 2) * legendreCoeff g ℓ * Pdiff ℓ : ℝ) : ℂ) :=
    funext htermC_eq
  have htermC_sum : Summable termC := by
    rw [htermC_fun]
    exact Complex.summable_ofReal.mpr hPdiff_sum
  have htermC_tsum : ∑' ℓ : ℕ, termC ℓ = 1 := by
    rw [htermC_fun, ← Complex.ofReal_tsum, h1_real, Complex.ofReal_one]
  let E_inf : ℝ := ∑' ℓ : ℕ, (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖b ℓ m‖ ^ 2
  have hE_sum : Summable (fun ℓ : ℕ ↦ (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖b ℓ m‖ ^ 2) :=
    summable_zonal_rkhs_series hs0 n θ₀ φ₀ hφ₀ θ φ hφ γ
  let c (ℓ : ℕ) : ℝ := ((2 * (ℓ : ℝ) + 1) / 2) * (legendreCoeff g ℓ) ^ 2
  have hc_nn (ℓ : ℕ) : 0 ≤ c ℓ := by dsimp [c]; positivity
  let L : ℕ := Nat.floor (1 / ε)
  have hL_le : (L : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hL_gt : 1 / ε < (L : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε)
  have hlow_bound :
      ∑ ℓ ∈ Finset.range (L + 1), ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ ≤
        ((1 + π) ^ 3 / 2) * ε ^ (-s) := by
    have hL1_le : (L : ℝ) + 1 ≤ (1 + π) / ε := by
      have h1_le : 1 ≤ π / ε := (one_le_div hε_pos).mpr hεπ
      calc (L : ℝ) + 1 ≤ 1 / ε + π / ε := by linarith
        _ = (1 + π) / ε := by ring
    have hstep1 :
        ∑ ℓ ∈ Finset.range (L + 1), ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ ≤
          ((L : ℝ) + 1) ^ (s + 2) * ∑ ℓ ∈ Finset.range (L + 1), c ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓ_le : (ℓ : ℝ) + 1 ≤ (L : ℝ) + 1 := by
        have := Finset.mem_range.mp hℓ
        exact_mod_cast Nat.succ_le_of_lt this
      have hpow : ((ℓ : ℝ) + 1) ^ (s + 2) ≤ ((L : ℝ) + 1) ^ (s + 2) :=
        Real.rpow_le_rpow (by positivity) hℓ_le (by positivity)
      exact mul_le_mul_of_nonneg_right hpow (hc_nn ℓ)
    have hbes : ∑ ℓ ∈ Finset.range (L + 1), c ℓ ≤ δ :=
      (legendreBessel_bound hg_cont (L + 1)).trans (integral_zonalCapBump_sq_le hδ0 hδ2)
    have h1π_ge1 : 1 ≤ 1 + π := by linarith [Real.pi_pos]
    have hpow_s2 : ((1 + π) / ε) ^ (s + 2) ≤ (1 + π) ^ 3 * ε ^ (-(s + 2)) := by
      rw [Real.div_rpow (by positivity) hε_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hε_pos.le, mul_comm]
      have h1 : (1 + π) ^ (s + 2) ≤ (1 + π) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1π_ge1 (by linarith)
      norm_cast at h1
      calc ε ^ (-(s + 2)) * (1 + π) ^ (s + 2)
          ≤ ε ^ (-(s + 2)) * (1 + π) ^ 3 := by gcongr
        _ = (1 + π) ^ 3 * ε ^ (-(s + 2)) := by ring
    have hL1_pow : ((L : ℝ) + 1) ^ (s + 2) ≤ ((1 + π) / ε) ^ (s + 2) :=
      Real.rpow_le_rpow (by positivity) hL1_le (by positivity)
    calc ∑ ℓ ∈ Finset.range (L + 1), ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ
        ≤ ((L : ℝ) + 1) ^ (s + 2) * ∑ ℓ ∈ Finset.range (L + 1), c ℓ := hstep1
      _ ≤ ((1 + π) / ε) ^ (s + 2) * δ := by gcongr
      _ ≤ ((1 + π) ^ 3 * ε ^ (-(s + 2))) * ((1 / 2) * ε ^ 2) := by gcongr
      _ = ((1 + π) ^ 3 / 2) * (ε ^ (-(s + 2)) * ε ^ (2 : ℝ)) := by norm_cast; ring
      _ = ((1 + π) ^ 3 / 2) * ε ^ (-s) := by
          rw [← Real.rpow_add hε_pos]
          congr 2; ring
  have hhigh_bound (M_hi : ℕ) :
      ∑ ℓ ∈ Finset.Ico (L + 1) M_hi, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ ≤
        (2 * 6300 ^ 2 * π ^ 2) * ε ^ (-s) := by
    have hterm_hi (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico (L + 1) M_hi) :
        ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ ≤
          4 * ε ^ (2 - s) * (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * c ℓ) := by
      have hℓ_ge : L + 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
      have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      have hℓ1_ge : 1 / ε ≤ (ℓ : ℝ) + 1 :=
        hL_gt.le.trans (by exact_mod_cast (by omega : L + 1 ≤ ℓ + 1))
      have hs2_neg : s - 2 < 0 := by linarith
      have hrpow_le : ((ℓ : ℝ) + 1) ^ (s - 2) ≤ ε ^ (2 - s) := by
        calc ((ℓ : ℝ) + 1) ^ (s - 2)
            ≤ (1 / ε) ^ (s - 2) :=
              Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hε_pos) hℓ1_ge hs2_neg.le
          _ = ε ^ (-(s - 2)) := by
              rw [one_div, Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le]
          _ = ε ^ (2 - s) := by congr 1; ring
      have hsq_le : ((ℓ : ℝ) + 1) ^ 2 ≤ 4 * (ℓ : ℝ) ^ 2 := by nlinarith
      have hpoly_le : ((ℓ : ℝ) + 1) ^ 4 ≤ 4 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 := by
        calc ((ℓ : ℝ) + 1) ^ 4 = ((ℓ : ℝ) + 1) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := by ring
          _ ≤ (4 * (ℓ : ℝ) ^ 2) * ((ℓ : ℝ) + 1) ^ 2 := by gcongr
          _ = 4 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 := by ring
      have hsplit : ((ℓ : ℝ) + 1) ^ (s + 2) = ((ℓ : ℝ) + 1) ^ (s - 2) * ((ℓ : ℝ) + 1) ^ 4 := by
        rw [show ((ℓ : ℝ) + 1) ^ 4 = ((ℓ : ℝ) + 1) ^ (4 : ℝ) by norm_cast,
          ← Real.rpow_add hℓ1_pos]
        congr 1; ring
      calc ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ
          = (((ℓ : ℝ) + 1) ^ (s - 2) * ((ℓ : ℝ) + 1) ^ 4) * c ℓ := by rw [hsplit]
        _ ≤ (ε ^ (2 - s) * (4 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2)) * c ℓ := by gcongr
        _ = 4 * ε ^ (2 - s) * (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * c ℓ) := by ring
    have hLg_cont : ContinuousOn Lg (Set.Icc (-1 : ℝ) 1) :=
      (contDiff_zero.mp (contDiff_legendreOperator (n := 0)
        (hg_cd4.of_le (by norm_num)))).continuousOn
    have hbes_hi :
        ∑ ℓ ∈ Finset.Ico (L + 1) M_hi, ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * c ℓ ≤
          6300 ^ 2 / δ := by
      have heq_Lg (ℓ : ℕ) :
          ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * c ℓ =
            ((2 * (ℓ : ℝ) + 1) / 2) * (legendreCoeff Lg ℓ) ^ 2 := by
        dsimp [c, Lg]
        have hsl := mul_add_one_mul_legendreCoeff_eq (hg_cd4.of_le (by norm_num)) ℓ
        calc ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * (((2 * (ℓ : ℝ) + 1) / 2) * (legendreCoeff g ℓ) ^ 2)
            = ((2 * (ℓ : ℝ) + 1) / 2) * (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * legendreCoeff g ℓ) ^ 2 := by
              ring
          _ = ((2 * (ℓ : ℝ) + 1) / 2) * (-legendreCoeff (legendreOperator g) ℓ) ^ 2 := by
              rw [hsl]
          _ = ((2 * (ℓ : ℝ) + 1) / 2) * (legendreCoeff (legendreOperator g) ℓ) ^ 2 := by ring
      simp_rw [heq_Lg]
      have hsub_rng : Finset.Ico (L + 1) M_hi ⊆ Finset.range M_hi :=
        fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ by positivity).trans
        ((legendreBessel_bound hLg_cont M_hi).trans
          (integral_legendreOperator_zonalCapBump_sq_le hδ0 hδ2))
    have hinv_δ : 6300 ^ 2 / δ ≤ (6300 ^ 2 * π ^ 2 / 2) * ε ^ (-2 : ℝ) := by
      have hden_pos : 0 < (2 / π ^ 2) * ε ^ 2 := by positivity
      calc 6300 ^ 2 / δ
          ≤ 6300 ^ 2 / ((2 / π ^ 2) * ε ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hδ_lower
        _ = (6300 ^ 2 * π ^ 2 / 2) * (ε ^ (2 : ℝ))⁻¹ := by
            norm_cast; field_simp [Real.pi_ne_zero, hε_pos.ne']
        _ = (6300 ^ 2 * π ^ 2 / 2) * ε ^ (-2 : ℝ) := by rw [← Real.rpow_neg hε_pos.le]
    calc ∑ ℓ ∈ Finset.Ico (L + 1) M_hi, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ
        ≤ ∑ ℓ ∈ Finset.Ico (L + 1) M_hi,
            4 * ε ^ (2 - s) * (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * c ℓ) :=
          Finset.sum_le_sum hterm_hi
      _ = 4 * ε ^ (2 - s) * ∑ ℓ ∈ Finset.Ico (L + 1) M_hi, ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 * c ℓ := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * ε ^ (2 - s) * (6300 ^ 2 / δ) := by gcongr
      _ ≤ 4 * ε ^ (2 - s) * ((6300 ^ 2 * π ^ 2 / 2) * ε ^ (-2 : ℝ)) := by gcongr
      _ = (2 * 6300 ^ 2 * π ^ 2) * (ε ^ (2 - s) * ε ^ (-2 : ℝ)) := by ring
      _ = (2 * 6300 ^ 2 * π ^ 2) * ε ^ (-s) := by
          rw [← Real.rpow_add hε_pos]
          congr 2; ring
  have hpartial_le (N : ℕ) :
      ‖∑ ℓ ∈ Finset.range N, termC ℓ‖ ^ 2 ≤ (K * ε ^ (-s)) * E_inf := by
    let S := (Finset.range N).sigma (fun ℓ ↦ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ))
    let u : (Σ _ : ℕ, ℤ) → ℝ := fun p ↦ ((p.1 : ℝ) + 1) ^ ((s + 2) / 2) * ‖a p.1 p.2‖
    let v : (Σ _ : ℕ, ℤ) → ℝ := fun p ↦ ((p.1 : ℝ) + 1) ^ (-((s + 2) / 2)) * ‖b p.1 p.2‖
    have htri : ‖∑ ℓ ∈ Finset.range N, termC ℓ‖ ≤ ∑ p ∈ S, u p * v p := by
      calc ‖∑ ℓ ∈ Finset.range N, termC ℓ‖
          ≤ ∑ ℓ ∈ Finset.range N, ‖termC ℓ‖ := norm_sum_le _ _
        _ ≤ ∑ ℓ ∈ Finset.range N, ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖a ℓ m * b ℓ m‖ :=
            Finset.sum_le_sum fun ℓ _ ↦ norm_sum_le _ _
        _ = ∑ p ∈ S, u p * v p := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp [u, v]
            have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
            rw [norm_mul,
              show ((ℓ : ℝ) + 1) ^ ((s + 2) / 2) * ‖a ℓ m‖ *
                  (((ℓ : ℝ) + 1) ^ (-((s + 2) / 2)) * ‖b ℓ m‖) =
                (((ℓ : ℝ) + 1) ^ ((s + 2) / 2) * ((ℓ : ℝ) + 1) ^ (-((s + 2) / 2))) *
                  (‖a ℓ m‖ * ‖b ℓ m‖) by ring,
              ← Real.rpow_add hℓ1_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
    have hu_sq :
        ∑ p ∈ S, u p ^ 2 =
          2 * π * ∑ ℓ ∈ Finset.range N, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ := by
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
      have ha_sum :
          ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖a ℓ m‖ ^ 2 = 2 * π * c ℓ := by
        have ha_m (m : ℤ) :
            ‖a ℓ m‖ ^ 2 = (2 * π * legendreCoeff g ℓ) ^ 2 * ‖sphericalHarmonic ℓ m θ₀ φ₀‖ ^ 2 := by
          dsimp [a]
          rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [ha_m, ← Finset.mul_sum, sum_norm_sphericalHarmonic_sq ℓ θ₀ hφ₀]
        dsimp [c]
        field_simp [Real.pi_ne_zero]; ring
      calc ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), u ⟨ℓ, m⟩ ^ 2
          = ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ((ℓ : ℝ) + 1) ^ (s + 2) * ‖a ℓ m‖ ^ 2 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp [u]
            rw [mul_pow, ← Real.rpow_natCast (((ℓ : ℝ) + 1) ^ ((s + 2) / 2)) 2,
              ← Real.rpow_mul hℓ1_pos.le]
            congr 2; norm_num
        _ = ((ℓ : ℝ) + 1) ^ (s + 2) * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖a ℓ m‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = 2 * π * (((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ) := by rw [ha_sum]; ring
    have hv_sq : ∑ p ∈ S, v p ^ 2 ≤ E_inf := by
      have hv_eq :
          ∑ p ∈ S, v p ^ 2 =
            ∑ ℓ ∈ Finset.range N, (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
              ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖b ℓ m‖ ^ 2 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
        calc ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), v ⟨ℓ, m⟩ ^ 2
            = ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ((ℓ : ℝ) + 1) ^ (-(s + 2)) * ‖b ℓ m‖ ^ 2 := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              dsimp [v]
              rw [mul_pow, ← Real.rpow_natCast (((ℓ : ℝ) + 1) ^ (-((s + 2) / 2))) 2,
                ← Real.rpow_mul hℓ1_pos.le]
              congr 2; norm_num
          _ = ((ℓ : ℝ) + 1) ^ (-(s + 2)) * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖b ℓ m‖ ^ 2 := by
              rw [← Finset.mul_sum]
      rw [hv_eq]
      exact hE_sum.sum_le_tsum (Finset.range N) fun ℓ _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hW_le : ∑ p ∈ S, u p ^ 2 ≤ K * ε ^ (-s) := by
      rw [hu_sq]
      let M_hi := max N (L + 1)
      have hsplit :
          ∑ ℓ ∈ Finset.range N, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ ≤
            (∑ ℓ ∈ Finset.range (L + 1), ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ) +
              ∑ ℓ ∈ Finset.Ico (L + 1) M_hi, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ := by
        calc ∑ ℓ ∈ Finset.range N, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ
            ≤ ∑ ℓ ∈ Finset.range M_hi, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.le_max_left N (L + 1))) fun _ _ _ ↦ by positivity
          _ = (∑ ℓ ∈ Finset.range (L + 1), ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ) +
                ∑ ℓ ∈ Finset.Ico (L + 1) M_hi, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ :=
              (Finset.sum_range_add_sum_Ico _ (Nat.le_max_right N (L + 1))).symm
      calc 2 * π * ∑ ℓ ∈ Finset.range N, ((ℓ : ℝ) + 1) ^ (s + 2) * c ℓ
          ≤ 2 * π * (((1 + π) ^ 3 / 2) * ε ^ (-s) + (2 * 6300 ^ 2 * π ^ 2) * ε ^ (-s)) := by
            gcongr
            exact hsplit.trans (add_le_add hlow_bound (hhigh_bound M_hi))
        _ = K * ε ^ (-s) := by dsimp [K]; ring
    calc ‖∑ ℓ ∈ Finset.range N, termC ℓ‖ ^ 2
        ≤ (∑ p ∈ S, u p * v p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ p ∈ S, u p ^ 2) * (∑ p ∈ S, v p ^ 2) := hcs
      _ ≤ (K * ε ^ (-s)) * E_inf := by gcongr
  have htend : Tendsto (fun N : ℕ ↦ ‖∑ ℓ ∈ Finset.range N, termC ℓ‖ ^ 2) atTop (nhds 1) := by
    have h1 := ((Summable.hasSum htermC_sum).tendsto_sum_nat.norm.pow 2)
    simpa [htermC_tsum] using h1
  have h1_le : 1 ≤ (K * ε ^ (-s)) * E_inf :=
    le_of_tendsto' htend hpartial_le
  have hscale_pos : 0 < (1 / K) * ε ^ s := by positivity
  calc (1 / K) * ε ^ s = ((1 / K) * ε ^ s) * 1 := by ring
    _ ≤ ((1 / K) * ε ^ s) * ((K * ε ^ (-s)) * E_inf) :=
        mul_le_mul_of_nonneg_left h1_le hscale_pos.le
    _ = ((1 / K) * K) * (ε ^ s * ε ^ (-s)) * E_inf := by ring
    _ = E_inf := by
        rw [one_div_mul_cancel hK_pos.ne', ← Real.rpow_add hε_pos, add_neg_cancel, Real.rpow_zero]
        ring

/-- Strict positivity of the single-point zonal RKHS kernel norm squared at `(0, 0)` for any
$s > 0$. -/
theorem zonal_rkhs_single_point_series_pos {s : ℝ} (hs0 : 0 < s) :
    0 < ∑' ℓ : ℕ, (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖sphericalHarmonic ℓ m 0 0‖ ^ 2 := by
  have hsum := summable_zonal_rkhs_series hs0 0 0 0 ⟨le_rfl, Real.pi_pos.le⟩
    (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hsum
  have hterm0 :
      0 < (((0 : ℕ) : ℝ) + 1) ^ (-(s + 2)) *
        ∑ m ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ), ‖sphericalHarmonic 0 m 0 0‖ ^ 2 := by
    rw [sum_norm_sphericalHarmonic_sq 0 0 ⟨le_rfl, Real.pi_pos.le⟩]
    positivity
  exact hterm0.trans_le (hsum.le_tsum 0 fun _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Empty-constraint (`n = 0`) base-case witness for `zonal_rkhs_lower_bound` at `(0, 0)` with
separation $\varepsilon = \pi$. -/
theorem zonal_rkhs_lower_bound_single_point {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      C * π ^ s ≤ ∑' ℓ : ℕ, (((ℓ : ℝ) + 1) ^ (-(s + 2))) *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ‖sphericalHarmonic ℓ m 0 0‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := zonal_rkhs_lower_bound hs0 hs1
  refine ⟨C, hC0, ?_⟩
  have h0 := hC 0 0 0 ⟨le_rfl, Real.pi_pos.le⟩
    (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    Real.pi_pos.le le_rfl (fun j ↦ j.elim0)
  simpa using h0

end ZonalRKHS
end SphericalHarmonic
end
