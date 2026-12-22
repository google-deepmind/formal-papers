module

public import PaperLib.Analysis.Fourier.LowerHarmonics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sharp Higher-Order Periodic Wirtinger Inequalities and Zero-Mean Sobolev Bounds

This module proves the sharp order-`N` periodic Wirtinger inequality and its equality
characterization for closed absolutely continuous curves on `[a, b]` into finite-dimensional
real inner product spaces under `FourierSeries.IsOrthogonalToLowerHarmonics`, specializes to
`C¹` `2π`-periodic scalar functions (orders `N`, `1`, and `2`), establishes Banach-valued
zero-mean `L¹` and `L²` pointwise Sobolev bounds on `[a, b]` and `[0, 2π]`, and provides
explicit extremal and sharpness witnesses `θ ↦ cos (2θ)` and `θ ↦ cos θ`.

All results are proved under standard Lean axioms.

## Main declarations

* `FourierSeries.fourierCoeffOn_cos_mul_smul_add_sin_mul_smul`,
  `FourierSeries.exists_cos_mul_smul_add_sin_mul_smul`: Fourier-support characterization of pure
  `N`-th trigonometric harmonics on `[a, b]`.
* `FourierSeries.mul_integral_norm_sq_le_of_isOrthogonalToLowerHarmonics`,
  `FourierSeries.mul_integral_norm_sq_eq_iff_of_isOrthogonalToLowerHarmonics`: sharp order-`N`
  periodic Wirtinger inequality and equality characterization on `[a, b]` for finite-dimensional
  real inner product spaces.
* `FourierSeries.mul_integral_sq_le_integral_deriv_sq_two_pi`,
  `FourierSeries.mul_integral_sq_eq_integral_deriv_sq_two_pi_iff`,
  `FourierSeries.integral_sq_le_integral_deriv_sq_two_pi`,
  `FourierSeries.integral_sq_eq_integral_deriv_sq_two_pi_iff`,
  `FourierSeries.four_mul_integral_sq_le_integral_deriv_sq_two_pi`,
  `FourierSeries.four_mul_integral_sq_eq_integral_deriv_sq_two_pi_iff`: `C¹` `2π`-periodic
  scalar specializations and equality characterizations at general order `N` and at `N = 1, 2`.
* `FourierSeries.norm_le_integral_norm_deriv_of_integral_eq_zero`,
  `FourierSeries.norm_sq_le_mul_integral_norm_deriv_sq_of_integral_eq_zero`,
  `FourierSeries.sq_le_two_pi_mul_integral_deriv_sq`,
  `FourierSeries.abs_le_sqrt_two_pi_mul_integral_deriv_sq`: Banach-valued zero-mean pointwise
  `L¹` and `L²` Sobolev inequalities on `[a, b]` and uniform bounds for `2π`-periodic scalar
  functions.
* `FourierSeries.isOrthogonalToLowerHarmonics_two_two_pi_cos_two_mul`,
  `FourierSeries.four_mul_integral_cos_two_mul_sq_eq_integral_deriv_sq`,
  `FourierSeries.not_isOrthogonalToLowerHarmonics_two_two_pi_cos`,
  `FourierSeries.not_four_mul_integral_cos_sq_le_integral_deriv_sq`,
  `FourierSeries.exists_isOrthogonalToLowerHarmonics_two_and_eq`,
  `FourierSeries.exists_periodic_integral_eq_zero_and_not_four_mul_integral_sq_le`: explicit
  second-harmonic extremal witness and first-harmonic sharpness counterexample.

## References

* Yunlong Yang, Yanwen Zhao, Jianbo Fang, Yanlong Zhang, *On length-preserving and
  area-preserving inverse curvature flow of planar curves with singularities*, arXiv:2404.11872
  (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Complex intervalIntegral TauCeti
open scoped ContDiff Real Interval RealInnerProductSpace

namespace FourierSeries

/-! ### 1. Sharp Higher-Order Periodic Wirtinger Inequality -/

section HigherWirtingerComplex

variable {a b : ℝ}

private theorem fourier_natCast_coe_apply {T : ℝ} (N : ℕ) (t : ℝ) :
    AddCircle.fourier (N : ℤ) (t : AddCircle T) =
      Real.cos (2 * π * N * t / T) + Real.sin (2 * π * N * t / T) * I := by
  have harg : 2 * (π : ℂ) * I * ((N : ℤ) : ℂ) * t / (T : ℂ) =
      ((2 * π * N * t / T : ℝ) : ℂ) * I := by push_cast; ring
  rw [AddCircle.fourier_coe_apply, harg, Complex.exp_mul_I]
  simp

private theorem fourier_neg_natCast_coe_apply {T : ℝ} (N : ℕ) (t : ℝ) :
    AddCircle.fourier (-(N : ℤ)) (t : AddCircle T) =
      Real.cos (2 * π * N * t / T) - Real.sin (2 * π * N * t / T) * I := by
  have harg : 2 * (π : ℂ) * I * ((-(N : ℤ) : ℤ) : ℂ) * t / (T : ℂ) =
      ((-(2 * π * N * t / T) : ℝ) : ℂ) * I := by push_cast; ring
  rw [AddCircle.fourier_coe_apply, harg, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

/-- An `N`-th harmonic on `[a, b]` has vanishing Fourier coefficients outside `{N, -N}`. -/
theorem fourierCoeffOn_cos_mul_smul_add_sin_mul_smul (hab : a < b) (N : ℕ) (u v : ℂ) {n : ℤ}
    (hn₁ : n ≠ (N : ℤ)) (hn₂ : n ≠ -(N : ℤ)) :
    AddCircle.fourierCoeffOn hab (fun t ↦ Real.cos (2 * π * N * t / (b - a)) • u +
      Real.sin (2 * π * N * t / (b - a)) • v) n = 0 := by
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  let G : C(AddCircle (b - a), ℂ) :=
    ((u - I * v) / 2) • AddCircle.fourier (N : ℤ) +
      ((u + I * v) / 2) • AddCircle.fourier (-(N : ℤ))
  have hG : AddCircle.liftIoc (b - a) a (fun t ↦ Real.cos (2 * π * N * t / (b - a)) • u +
      Real.sin (2 * π * N * t / (b - a)) • v) = G := by
    funext x
    obtain ⟨t, ht, rfl⟩ : x ∈ ((↑) : ℝ → AddCircle (b - a)) '' Ioc a (a + (b - a)) := by
      rw [AddCircle.coe_image_Ioc_eq]; trivial
    rw [AddCircle.liftIoc_coe_apply ht]
    simp only [G, add_apply, smul_apply,
      fourier_natCast_coe_apply, fourier_neg_natCast_coe_apply, real_smul, smul_eq_mul]
    linear_combination ((Real.sin (2 * π * N * t / (b - a)) : ℂ) * v) * I_sq
  have hint (k : ℤ) :
      Integrable (AddCircle.fourier k : AddCircle (b - a) → ℂ) AddCircle.haarAddCircle :=
    (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change AddCircle.fourierCoeff (AddCircle.liftIoc (b - a) a _) n = 0
  rw [hG, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
    AddCircle.fourierCoeff_add ((hint (N : ℤ)).smul _) ((hint (-(N : ℤ))).smul _)]
  simp [AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier, hn₁, hn₂]

/-- A continuous closed curve on `[a, b]` whose Fourier coefficients vanish outside `{N, -N}`
agrees at every point of `[a, b]` with an `N`-th harmonic. -/
theorem exists_cos_mul_smul_add_sin_mul_smul (hab : a < b) {N : ℕ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (hgab : g a = g b)
    (h : ∀ n : ℤ, n ≠ (N : ℤ) → n ≠ -(N : ℤ) → AddCircle.fourierCoeffOn hab g n = 0) :
    ∃ u v : ℂ, ∀ t ∈ Icc a b, g t = Real.cos (2 * π * N * t / (b - a)) • u +
      Real.sin (2 * π * N * t / (b - a)) • v := by
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  let G : C(AddCircle (b - a), ℂ) := ⟨AddCircle.liftIoc (b - a) a g,
    AddCircle.liftIoc_continuous (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])⟩
  have hc (n : ℤ) : AddCircle.fourierCoeff G n = AddCircle.fourierCoeffOn hab g n := rfl
  have hab' : ((b : ℝ) : AddCircle (b - a)) = (a : ℝ) := by
    simpa using AddCircle.coe_add_period (b - a) a
  have hGg (t : ℝ) (ht : t ∈ Icc a b) : g t = G t := by
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [hgab, ← hab']; exact (AddCircle.liftIoc_coe_apply (by simp [hab])).symm
    · exact (AddCircle.liftIoc_coe_apply (by simp [hlt, ht.2])).symm
  rcases eq_or_ne N 0 with rfl | hN0
  · have hsupp (n : ℤ) (hn : n ∉ ({0} : Finset ℤ)) : AddCircle.fourierCoeff G n = 0 := by
      simp only [Finset.mem_singleton] at hn
      rw [hc, h n hn (by simpa using hn)]
    have hrepr (x : AddCircle (b - a)) : G x = AddCircle.fourierCoeffOn hab g 0 := by
      have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
        (s := ({0} : Finset ℤ))
        (f := fun n ↦ AddCircle.fourierCoeff G n • AddCircle.fourier n x) fun n hn ↦ by
          simp [hsupp n hn]
      rw [(AddCircle.hasSum_fourier_series_apply_of_summable
        (summable_of_ne_finset_zero hsupp) x).unique hs]
      simp [hc]
    refine ⟨AddCircle.fourierCoeffOn hab g 0, 0, fun t ht ↦ ?_⟩
    rw [hGg t ht, hrepr]
    simp
  · have hne : (N : ℤ) ≠ -(N : ℤ) := by omega
    have hsupp (n : ℤ) (hn : n ∉ ({(N : ℤ), -(N : ℤ)} : Finset ℤ)) :
        AddCircle.fourierCoeff G n = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [hc, h n hn.1 hn.2]
    have hrepr (x : AddCircle (b - a)) :
        G x = AddCircle.fourierCoeffOn hab g (N : ℤ) * AddCircle.fourier (N : ℤ) x +
          AddCircle.fourierCoeffOn hab g (-(N : ℤ)) * AddCircle.fourier (-(N : ℤ)) x := by
      have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
        (s := ({(N : ℤ), -(N : ℤ)} : Finset ℤ))
        (f := fun n ↦ AddCircle.fourierCoeff G n • AddCircle.fourier n x) fun n hn ↦ by
          simp [hsupp n hn]
      rw [(AddCircle.hasSum_fourier_series_apply_of_summable
        (summable_of_ne_finset_zero hsupp) x).unique hs, Finset.sum_pair hne]
      rfl
    refine ⟨AddCircle.fourierCoeffOn hab g (N : ℤ) + AddCircle.fourierCoeffOn hab g (-(N : ℤ)),
      I * (AddCircle.fourierCoeffOn hab g (N : ℤ) - AddCircle.fourierCoeffOn hab g (-(N : ℤ))),
      fun t ht ↦ ?_⟩
    rw [hGg t ht, hrepr, fourier_natCast_coe_apply, fourier_neg_natCast_coe_apply,
      real_smul, real_smul]
    ring

private theorem mul_integral_norm_sq_le_and_eq_iff_complex (hab : a < b) {N : ℕ}
    {g g' : ℝ → ℂ} (hg : AbsolutelyContinuousOnInterval g a b)
    (hgg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t) (hgab : g a = g b)
    (hg' : MemLp g' 2 (volume.restrict (Ioc a b)))
    (horth : IsOrthogonalToLowerHarmonics a b N g) :
    ((N : ℝ) ^ 2 * ∫ x in a..b, ‖g x‖ ^ 2 ≤
        ((b - a) / (2 * π)) ^ 2 * ∫ x in a..b, ‖g' x‖ ^ 2) ∧
      ((N : ℝ) ^ 2 * ∫ x in a..b, ‖g x‖ ^ 2 =
          ((b - a) / (2 * π)) ^ 2 * ∫ x in a..b, ‖g' x‖ ^ 2 ↔
        ∃ u v : ℂ, ∀ t ∈ Icc a b, g t =
          Real.cos (2 * π * N * t / (b - a)) • u +
            Real.sin (2 * π * N * t / (b - a)) • v) := by
  set c := AddCircle.fourierCoeffOn hab g
  set K := ((b - a) / (2 * π)) ^ 2
  have hinv : 0 < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 hab)
  have hgc : ContinuousOn g (Icc a b) := by simpa only [uIcc_of_le hab.le] using hg.continuousOn
  have hgL2 : MemLp g 2 (volume.restrict (Ioc a b)) :=
    hgc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have hlow : ∀ n : ℤ, n.natAbs < N → c n = 0 :=
    (isOrthogonalToLowerHarmonics_iff_fourierCoeffOn_eq_zero hab
      hg.continuousOn.intervalIntegrable).1 horth
  have hP : HasSum (fun n : ℤ ↦ ‖c n‖ ^ 2) ((b - a)⁻¹ * ∫ x in a..b, ‖g x‖ ^ 2) := by
    simpa only [smul_eq_mul] using AddCircle.hasSum_sq_fourierCoeffOn hab hgL2
  have hE : HasSum (fun n : ℤ ↦ K * ((2 * π * (n : ℝ) / (b - a)) ^ 2 * ‖c n‖ ^ 2))
      ((b - a)⁻¹ * (K * ∫ x in a..b, ‖g' x‖ ^ 2)) := by
    convert (hasSum_sq_frequency_mul_sq_fourierCoeffOn hab hg hgg' hgab hg').mul_left K using 1
    ring
  have hK (n : ℤ) : K * (2 * π * (n : ℝ) / (b - a)) ^ 2 = (n : ℝ) ^ 2 := by
    simp only [K]; field_simp
  let _ : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  obtain ⟨G, hGc⟩ := exists_Lp_fourierCoeff_eq_fourierCoeffOn hab hgL2
  have hGnorm :
      (∫ t, ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle) = (b - a)⁻¹ * ∫ x in a..b, ‖g x‖ ^ 2 :=
    calc (∫ t, ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle) = ∑' n : ℤ, ‖AddCircle.fourierCoeff G n‖ ^ 2 :=
          (AddCircle.tsum_sq_fourierCoeff G).symm
      _ = ∑' n : ℤ, ‖c n‖ ^ 2 := tsum_congr fun n ↦ by rw [hGc]
      _ = (b - a)⁻¹ * ∫ x in a..b, ‖g x‖ ^ 2 := hP.tsum_eq
  have hGenergy : HasSum (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff G n‖ ^ 2)
      ((b - a)⁻¹ * (K * ∫ x in a..b, ‖g' x‖ ^ 2)) := by
    convert hE using 1; funext n; rw [hGc, ← mul_assoc, hK]
  have hGlow : ∀ n : ℤ, n.natAbs < N → AddCircle.fourierCoeff G n = 0 := fun n hn ↦ by
    rw [hGc]; exact hlow n hn
  have hle' : (b - a)⁻¹ * ((N : ℝ) ^ 2 * ∫ x in a..b, ‖g x‖ ^ 2) ≤
      (b - a)⁻¹ * (K * ∫ x in a..b, ‖g' x‖ ^ 2) := by
    rw [show (b - a)⁻¹ * ((N : ℝ) ^ 2 * ∫ x in a..b, ‖g x‖ ^ 2) =
      (N : ℝ) ^ 2 * ((b - a)⁻¹ * ∫ x in a..b, ‖g x‖ ^ 2) by ring,
      ← hGnorm, ← hGenergy.tsum_eq]
    exact mul_integral_norm_sq_le_tsum_frequency_sq_fourierCoeff G hGlow hGenergy.summable
  refine ⟨le_of_mul_le_mul_left hle' hinv, ?_⟩
  constructor
  · intro heq
    have heq' : (N : ℝ) ^ 2 * (∫ t, ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∑' n : ℤ, (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff G n‖ ^ 2 := by
      rw [hGnorm, hGenergy.tsum_eq, ← heq]; ring
    refine exists_cos_mul_smul_add_sin_mul_smul hab hgc hgab fun n hn₁ hn₂ ↦ ?_
    exact (hGc n).symm.trans
      (fourierCoeff_eq_zero_of_mul_integral_norm_sq_eq_tsum_frequency_sq G hGlow
        hGenergy.summable heq' hn₁ hn₂)
  · rintro ⟨u, v, huv⟩
    have hae : g =ᵐ[volume.restrict (Ioc a b)] fun t ↦
        Real.cos (2 * π * N * t / (b - a)) • u + Real.sin (2 * π * N * t / (b - a)) • v :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ huv t (Ioc_subset_Icc_self ht)
    have hc_zero (n : ℤ) (hn₁ : n ≠ (N : ℤ)) (hn₂ : n ≠ -(N : ℤ)) : c n = 0 := by
      dsimp only [c]
      rw [congrFun (AddCircle.fourierCoeffOn_congr_ae hab hae) n]
      exact fourierCoeffOn_cos_mul_smul_add_sin_mul_smul hab N u v hn₁ hn₂
    apply mul_left_cancel₀ hinv.ne'
    have hPN : HasSum (fun n : ℤ ↦ (N : ℝ) ^ 2 * ‖c n‖ ^ 2)
        ((b - a)⁻¹ * ((N : ℝ) ^ 2 * ∫ x in a..b, ‖g x‖ ^ 2)) := by
      convert hP.mul_left ((N : ℝ) ^ 2) using 1; ring
    refine hPN.unique ?_
    convert hE using 1; funext n; rw [← mul_assoc, hK]
    by_cases hn₁ : n = (N : ℤ)
    · subst hn₁; simp
    by_cases hn₂ : n = -(N : ℤ)
    · subst hn₂; simp
    simp [hc_zero n hn₁ hn₂]

end HigherWirtingerComplex

section HigherWirtingerVector

variable {a b : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem integral_inner_sq_le_and_eq_iff_of_isOrthogonalToLowerHarmonics (hab : a < b)
    {N : ℕ} {f f' : ℝ → V} (hf : AbsolutelyContinuousOnInterval f a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t) (hfab : f a = f b)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    (horth : IsOrthogonalToLowerHarmonics a b N f) (w : V) :
    ((N : ℝ) ^ 2 * ∫ x in a..b, ⟪w, f x⟫ ^ 2 ≤
        ((b - a) / (2 * π)) ^ 2 * ∫ x in a..b, ⟪w, f' x⟫ ^ 2) ∧
      ((N : ℝ) ^ 2 * ∫ x in a..b, ⟪w, f x⟫ ^ 2 =
          ((b - a) / (2 * π)) ^ 2 * ∫ x in a..b, ⟪w, f' x⟫ ^ 2 ↔
        ∃ u v : ℝ, ∀ t ∈ Icc a b, ⟪w, f t⟫ =
          Real.cos (2 * π * N * t / (b - a)) * u +
            Real.sin (2 * π * N * t / (b - a)) * v) := by
  let L : V →L[ℝ] ℂ := ofRealCLM.comp (innerSL ℝ w)
  have hL (v : V) : L v = (⟪w, v⟫ : ℂ) := rfl
  have horthL : IsOrthogonalToLowerHarmonics a b N (fun x ↦ L (f x)) :=
    horth.comp_continuousLinearMap L hf.continuousOn.intervalIntegrable
  have h := mul_integral_norm_sq_le_and_eq_iff_complex hab
    (g := fun x ↦ L (f x)) (g' := fun x ↦ L (f' x))
    (L.lipschitzWith.comp_absolutelyContinuousOnInterval hf)
    (by filter_upwards [hff'] with t ht hmem using L.hasFDerivAt.comp_hasDerivAt t (ht hmem))
    (by rw [hfab]) (L.comp_memLp' hf') horthL
  simp_rw [hL, norm_real, Real.norm_eq_abs, sq_abs] at h
  refine ⟨h.1, h.2.trans ⟨fun ⟨u, v, huv⟩ ↦ ⟨u.re, v.re, fun t ht ↦ ?_⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨u, v, fun t ht ↦ ?_⟩⟩⟩
  · simpa only [add_re, real_smul, re_ofReal_mul, ofReal_re] using congrArg re (huv t ht)
  · rw [huv t ht]; simp only [ofReal_add, ofReal_mul, real_smul]

private theorem integral_norm_sq_eq_sum_onb (hab : a < b) {f f' : ℝ → V}
    (hfc : ContinuousOn f [[a, b]]) (hf' : MemLp f' 2 (volume.restrict (Ioc a b))) :
    (∫ x in a..b, ‖f x‖ ^ 2) = ∑ i, ∫ x in a..b, ⟪stdOrthonormalBasis ℝ V i, f x⟫ ^ 2 ∧
      (∫ x in a..b, ‖f' x‖ ^ 2) = ∑ i, ∫ x in a..b, ⟪stdOrthonormalBasis ℝ V i, f' x⟫ ^ 2 := by
  set e := stdOrthonormalBasis ℝ V
  have hint₁ (i) : IntervalIntegrable (fun x ↦ ⟪e i, f x⟫ ^ 2) volume a b :=
    ((continuousOn_const.inner hfc).pow 2).intervalIntegrable
  have hint₂ (i) : IntervalIntegrable (fun x ↦ ⟪e i, f' x⟫ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
      ((innerSL ℝ (e i)).comp_memLp' hf').integrable_sq
  simp_rw [← e.sum_sq_inner_right]
  exact ⟨intervalIntegral.integral_finsetSum fun i _ ↦ hint₁ i,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint₂ i⟩

/-- **Sharp higher-order periodic Wirtinger inequality.** Let `f : ℝ → V` be absolutely
continuous on `[a, b]` (`a < b`) with `f a = f b`, valued in a finite-dimensional real inner
product space, with square-integrable almost-everywhere derivative `f'`. If `f` is orthogonal to
all lower harmonics of order `< N`, then
`N² ∫ x in a..b, ‖f x‖² ≤ ((b - a) / (2π))² ∫ x in a..b, ‖f' x‖²`. -/
theorem mul_integral_norm_sq_le_of_isOrthogonalToLowerHarmonics (hab : a < b) {N : ℕ}
    {f f' : ℝ → V} (hf : AbsolutelyContinuousOnInterval f a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t) (hfab : f a = f b)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    (horth : IsOrthogonalToLowerHarmonics a b N f) :
    (N : ℝ) ^ 2 * ∫ x in a..b, ‖f x‖ ^ 2 ≤
      ((b - a) / (2 * π)) ^ 2 * ∫ x in a..b, ‖f' x‖ ^ 2 := by
  obtain ⟨h₁, h₂⟩ := integral_norm_sq_eq_sum_onb hab hf.continuousOn hf'
  rw [h₁, h₂, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    (integral_inner_sq_le_and_eq_iff_of_isOrthogonalToLowerHarmonics
      hab hf hff' hfab hf' horth _).1

/-- **Equality in the higher-order periodic Wirtinger inequality.** Under the hypotheses of
`FourierSeries.mul_integral_norm_sq_le_of_isOrthogonalToLowerHarmonics`, equality holds if and
only if `f` agrees on `[a, b]` with a pure `N`-th harmonic
`t ↦ cos (2π N t / (b - a)) • u + sin (2π N t / (b - a)) • v`. -/
theorem mul_integral_norm_sq_eq_iff_of_isOrthogonalToLowerHarmonics (hab : a < b) {N : ℕ}
    {f f' : ℝ → V} (hf : AbsolutelyContinuousOnInterval f a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t) (hfab : f a = f b)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    (horth : IsOrthogonalToLowerHarmonics a b N f) :
    ((N : ℝ) ^ 2 * ∫ x in a..b, ‖f x‖ ^ 2 =
        ((b - a) / (2 * π)) ^ 2 * ∫ x in a..b, ‖f' x‖ ^ 2) ↔
      ∃ u v : V, ∀ t ∈ Icc a b, f t =
        Real.cos (2 * π * N * t / (b - a)) • u + Real.sin (2 * π * N * t / (b - a)) • v := by
  set e := stdOrthonormalBasis ℝ V
  have hc := integral_inner_sq_le_and_eq_iff_of_isOrthogonalToLowerHarmonics
    hab hf hff' hfab hf' horth
  obtain ⟨h₁, h₂⟩ := integral_norm_sq_eq_sum_onb hab hf.continuousOn hf'
  rw [h₁, h₂, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_eq_sum_iff_of_le fun i _ ↦ (hc (e i)).1]
  simp_rw [(hc _).2, Finset.mem_univ, true_imp_iff]
  constructor
  · intro h
    choose u v huv using h
    refine ⟨∑ i, u i • e i, ∑ i, v i • e i, fun t ht ↦ ?_⟩
    rw [← e.sum_repr' (f t), Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [huv i t ht, add_smul, smul_smul, smul_smul]
  · rintro ⟨u, v, huv⟩ i
    refine ⟨⟪e i, u⟫, ⟪e i, v⟫, fun t ht ↦ ?_⟩
    rw [huv t ht, inner_add_right, real_inner_smul_right, real_inner_smul_right]

end HigherWirtingerVector

section ScalarTwoPi

private theorem mul_integral_sq_le_and_eq_iff_two_pi {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (horth : IsOrthogonalToLowerHarmonics 0 (2 * π) N f) :
    ((N : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2) ∧
      (((N : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 =
          ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2) ↔
        ∃ aₙ bₙ : ℝ, ∀ θ : ℝ, f θ = aₙ * Real.cos (N * θ) + bₙ * Real.sin (N * θ)) := by
  have hab : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hac : AbsolutelyContinuousOnInterval f 0 (2 * π) :=
    hf.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : ∀ᵐ t, t ∈ uIoc 0 (2 * π) → HasDerivAt f (deriv f t) t :=
    Filter.Eventually.of_forall fun t _ ↦ (hf.differentiable one_ne_zero t).hasDerivAt
  have hfab : f 0 = f (2 * π) := by simpa using (hper 0).symm
  have hdf_mem : MemLp (deriv f) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    (hf.continuous_deriv le_rfl).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have hconst : ((2 * π - 0) / (2 * π)) ^ 2 = 1 := by
    have := Real.two_pi_pos.ne'; field_simp; ring
  have harg (t : ℝ) : 2 * π * N * t / (2 * π - 0) = N * t := by
    have := Real.two_pi_pos.ne'; field_simp; ring
  have hle := mul_integral_norm_sq_le_of_isOrthogonalToLowerHarmonics hab hac hderiv hfab
    hdf_mem horth
  have heq := mul_integral_norm_sq_eq_iff_of_isOrthogonalToLowerHarmonics hab hac hderiv hfab
    hdf_mem horth
  simp only [Real.norm_eq_abs, sq_abs, hconst, one_mul, harg, smul_eq_mul] at hle heq
  refine ⟨hle, heq.trans ⟨fun ⟨u, v, huv⟩ ↦ ⟨u, v, fun θ ↦ ?_⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨u, v, fun t _ ↦ by rw [huv t]; ring⟩⟩⟩
  have hper_rhs : Function.Periodic
      (fun s : ℝ ↦ u * Real.cos (N * s) + v * Real.sin (N * s)) (2 * π) := fun s ↦ by
    dsimp only
    have hNs : (N : ℝ) * (s + 2 * π) = N * s + N * (2 * π) := by ring
    rw [hNs, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  obtain ⟨r, hr, hθr⟩ := (hper.sub hper_rhs).exists_mem_Ico₀ hab θ
  have hr0 : f r - (u * Real.cos (N * r) + v * Real.sin (N * r)) = 0 := by
    rw [huv r (Ico_subset_Icc_self hr)]; ring
  exact sub_eq_zero.mp (hθr.trans hr0)

/-- Order-`N` periodic Wirtinger inequality for `C¹` `2π`-periodic real-valued functions. -/
theorem mul_integral_sq_le_integral_deriv_sq_two_pi {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (horth : IsOrthogonalToLowerHarmonics 0 (2 * π) N f) :
    (N : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2 :=
  (mul_integral_sq_le_and_eq_iff_two_pi hf hper horth).1

/-- Equality characterization for `FourierSeries.mul_integral_sq_le_integral_deriv_sq_two_pi`:
equality holds if and only if `f θ = a_N * cos (N * θ) + b_N * sin (N * θ)` for all `θ : ℝ`. -/
theorem mul_integral_sq_eq_integral_deriv_sq_two_pi_iff {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (horth : IsOrthogonalToLowerHarmonics 0 (2 * π) N f) :
    ((N : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 =
        ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2) ↔
      ∃ aₙ bₙ : ℝ, ∀ θ : ℝ, f θ = aₙ * Real.cos (N * θ) + bₙ * Real.sin (N * θ) :=
  (mul_integral_sq_le_and_eq_iff_two_pi hf hper horth).2

/-- **First-order periodic Wirtinger inequality on `[0, 2π]`.** For a `C¹` `2π`-periodic scalar
function of mean zero, `∫₀^{2π} f(θ)² dθ ≤ ∫₀^{2π} f'(θ)² dθ`. -/
theorem integral_sq_le_integral_deriv_sq_two_pi {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (hmean : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2 := by
  simpa using mul_integral_sq_le_integral_deriv_sq_two_pi hf hper
    (isOrthogonalToLowerHarmonics_one_iff.mpr hmean)

/-- **Equality in the first-order periodic Wirtinger inequality on `[0, 2π]`.** Equality holds
if and only if `f θ = a₁ * cos θ + b₁ * sin θ` for all `θ : ℝ`. -/
theorem integral_sq_eq_integral_deriv_sq_two_pi_iff {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (hmean : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    (∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 = ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2) ↔
      ∃ a₁ b₁ : ℝ, ∀ θ : ℝ, f θ = a₁ * Real.cos θ + b₁ * Real.sin θ := by
  simpa using mul_integral_sq_eq_integral_deriv_sq_two_pi_iff hf hper
    (isOrthogonalToLowerHarmonics_one_iff.mpr hmean)

/-- **Second-order periodic Wirtinger inequality on `[0, 2π]`.** For a `C¹` `2π`-periodic
scalar function orthogonal to constants and first harmonics,
`4 * ∫₀^{2π} f(θ)² dθ ≤ ∫₀^{2π} f'(θ)² dθ`. -/
theorem four_mul_integral_sq_le_integral_deriv_sq_two_pi {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (horth : IsOrthogonalToLowerHarmonics 0 (2 * π) 2 f) :
    4 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2 := by
  have h := mul_integral_sq_le_integral_deriv_sq_two_pi hf hper horth; norm_num at h; exact h

/-- **Equality in the second-order periodic Wirtinger inequality on `[0, 2π]`.** Equality holds
if and only if `f θ = a₂ * cos (2θ) + b₂ * sin (2θ)` for all `θ : ℝ`. -/
theorem four_mul_integral_sq_eq_integral_deriv_sq_two_pi_iff {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (horth : IsOrthogonalToLowerHarmonics 0 (2 * π) 2 f) :
    (4 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 = ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2) ↔
      ∃ a₂ b₂ : ℝ, ∀ θ : ℝ, f θ = a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ) := by
  have h := mul_integral_sq_eq_integral_deriv_sq_two_pi_iff hf hper horth; norm_num at h; exact h

end ScalarTwoPi

/-! ### 2. Periodic Zero-Mean `L^∞` Sobolev Bounds -/

section ZeroMeanSobolev

private theorem sq_integral_le_sub_mul_integral_sq {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : Continuous g) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, (g x) ^ 2 := by
  set I₁ : ℝ := ∫ x in a..b, g x
  set I₂ : ℝ := ∫ x in a..b, (g x) ^ 2
  set m : ℝ := I₁ / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hnonneg : 0 ≤ ∫ x in a..b, (g x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg (g x - m)
  have hexp : (∫ x in a..b, (g x - m) ^ 2) = I₂ - 2 * m * I₁ + (b - a) * m ^ 2 := by
    simp_rw [show ∀ x : ℝ, (g x - m) ^ 2 = (g x) ^ 2 - 2 * m * g x + m ^ 2 from fun _ ↦ by ring]
    have hi2 : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    have hi1 : IntervalIntegrable (fun x ↦ 2 * m * g x) volume a b :=
      (hg.const_mul (2 * m)).intervalIntegrable a b
    rw [intervalIntegral.integral_add (hi2.sub hi1) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hexp] at hnonneg
  have hmul : 0 ≤ (b - a) * (I₂ - 2 * m * I₁ + (b - a) * m ^ 2) := mul_nonneg hba.le hnonneg
  have halg : (b - a) * (I₂ - 2 * m * I₁ + (b - a) * m ^ 2) = (b - a) * I₂ - I₁ ^ 2 := by
    simp only [m]; have := hba.ne'; field_simp; ring
  linarith

/-- **Zero-mean `L¹` Sobolev bound on `[a, b]`.** If `f : ℝ → E` is `C¹` into a Banach space `E`
and has zero integral over `a..b` (`a < b`), then `‖f t‖ ≤ ∫ x in a..b, ‖deriv f x‖` for every
`t ∈ [a, b]`. -/
theorem norm_le_integral_norm_deriv_of_integral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hmean : ∫ x in a..b, f x = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖f t‖ ≤ ∫ x in a..b, ‖deriv f x‖ := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hdf : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x ↦ (hf.differentiable one_ne_zero x).hasDerivAt
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcont_ndf : Continuous (fun x ↦ ‖deriv f x‖) := hcont_df.norm
  have hrepr : (b - a) • f t = ∫ x in a..b, (f t - f x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.continuous.intervalIntegrable a b), hmean, sub_zero, intervalIntegral.integral_const]
  have hpt : ∀ x ∈ Icc a b, ‖f t - f x‖ ≤ ∫ s in a..b, ‖deriv f s‖ := by
    intro x hx
    rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hdf s) (hcont_df.intervalIntegrable x t)).symm]
    rcases le_total x t with hxt | htx
    · exact (intervalIntegral.norm_integral_le_integral_norm hxt).trans
        (intervalIntegral.integral_mono_interval hx.1 hxt ht.2
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hcont_ndf.intervalIntegrable a b))
    · rw [intervalIntegral.integral_symm, norm_neg]
      exact (intervalIntegral.norm_integral_le_integral_norm htx).trans
        (intervalIntegral.integral_mono_interval ht.1 htx hx.2
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hcont_ndf.intervalIntegrable a b))
  have hmul : (b - a) * ‖f t‖ ≤ (b - a) * ∫ s in a..b, ‖deriv f s‖ :=
    calc (b - a) * ‖f t‖ = ‖(b - a) • f t‖ := by rw [norm_smul, Real.norm_of_nonneg hba.le]
      _ = ‖∫ x in a..b, (f t - f x)‖ := by rw [hrepr]
      _ ≤ ∫ x in a..b, ‖f t - f x‖ := intervalIntegral.norm_integral_le_integral_norm hab.le
      _ ≤ ∫ _ in a..b, (∫ s in a..b, ‖deriv f s‖) :=
          intervalIntegral.integral_mono_on hab.le
            (((continuous_const.sub hf.continuous).norm).intervalIntegrable a b)
            intervalIntegrable_const hpt
      _ = (b - a) * ∫ s in a..b, ‖deriv f s‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  exact le_of_mul_le_mul_left hmul hba

/-- **Zero-mean `L^∞`–`L²` Sobolev bound on `[a, b]`.** If `f : ℝ → E` is `C¹` into a Banach
space `E` and has zero integral over `a..b` (`a < b`), then
`‖f t‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖deriv f x‖ ^ 2` for every `t ∈ [a, b]`. -/
theorem norm_sq_le_mul_integral_norm_deriv_sq_of_integral_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hmean : ∫ x in a..b, f x = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖f t‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖deriv f x‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_integral_norm_deriv_of_integral_eq_zero hab hf hmean ht) 2).trans
    (sq_integral_le_sub_mul_integral_sq hab (hf.continuous_deriv le_rfl).norm)

/-- **Uniform squared pointwise Sobolev bound for zero-mean `2π`-periodic `C¹` scalar
functions.** For every `θ : ℝ`, `(f θ)² ≤ 2π ∫₀^{2π} (deriv f s)² ds`. -/
theorem sq_le_two_pi_mul_integral_deriv_sq {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (hmean : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) (θ : ℝ) :
    (f θ) ^ 2 ≤ 2 * π * ∫ s in (0 : ℝ)..(2 * π), (deriv f s) ^ 2 := by
  obtain ⟨r, hr, hθr⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  rw [hθr]
  simpa only [Real.norm_eq_abs, sq_abs, sub_zero] using
    norm_sq_le_mul_integral_norm_deriv_sq_of_integral_eq_zero Real.two_pi_pos hf hmean
      (Ico_subset_Icc_self hr)

/-- **Uniform pointwise Sobolev bound for zero-mean `2π`-periodic `C¹` scalar functions.**
For every `θ : ℝ`, `|f θ| ≤ √(2π ∫₀^{2π} (deriv f s)² ds)`. -/
theorem abs_le_sqrt_two_pi_mul_integral_deriv_sq {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (hmean : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) (θ : ℝ) :
    |f θ| ≤ Real.sqrt (2 * π * ∫ s in (0 : ℝ)..(2 * π), (deriv f s) ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_two_pi_mul_integral_deriv_sq hf hper hmean θ)

end ZeroMeanSobolev

/-! ### 3. Extremal and Sharpness Witnesses -/

section SharpnessWitnesses

private theorem integral_cos_nat_mul_two_pi_aux {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos (k * θ) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hd (θ : ℝ) : HasDerivAt (fun s ↦ Real.sin (k * s) / k) (Real.cos (k * θ)) θ := by
    convert (((hasDerivAt_id' θ).const_mul (k : ℝ)).sin).div_const (k : ℝ) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin : Real.sin (k * (2 * π)) = 0 := by
    have h := Real.sin_add_nat_mul_two_pi 0 k
    rwa [zero_add, Real.sin_zero] at h
  simp [hsin]

private theorem periodic_cos_two_mul :
    Function.Periodic (fun θ : ℝ ↦ Real.cos (2 * θ)) (2 * π) :=
  fun θ ↦ by
    dsimp only
    rw [show 2 * (θ + 2 * π) = 2 * θ + (2 : ℕ) * (2 * π) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]

/-- **Positive witness:** `θ ↦ cos (2θ)` satisfies `IsOrthogonalToLowerHarmonics 0 (2π) 2`. -/
theorem isOrthogonalToLowerHarmonics_two_two_pi_cos_two_mul :
    IsOrthogonalToLowerHarmonics 0 (2 * π) 2 (fun θ ↦ Real.cos (2 * θ)) := by
  simpa using isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi (N := 2) (m := 2) le_rfl

/-- **Extremal witness:** `θ ↦ cos (2θ)` attains equality in the second-order periodic Wirtinger
inequality `4 ∫₀^{2π} f² = ∫₀^{2π} (f')²`. -/
theorem four_mul_integral_cos_two_mul_sq_eq_integral_deriv_sq :
    4 * ∫ θ in (0 : ℝ)..(2 * π), (Real.cos (2 * θ)) ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * π), (deriv (fun s ↦ Real.cos (2 * s)) θ) ^ 2 :=
  (four_mul_integral_sq_eq_integral_deriv_sq_two_pi_iff (by fun_prop) periodic_cos_two_mul
    isOrthogonalToLowerHarmonics_two_two_pi_cos_two_mul).2 ⟨1, 0, fun _ ↦ by ring⟩

private theorem integral_cos_sq_two_pi : ∫ θ in (0 : ℝ)..(2 * π), (Real.cos θ) ^ 2 = π := by
  have hpt (θ : ℝ) : (Real.cos θ) ^ 2 = (1 + Real.cos ((2 : ℕ) * θ)) / 2 := by
    push_cast; linarith [Real.cos_two_mul θ]
  simp_rw [hpt]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_nat_mul_two_pi_aux (by decide), intervalIntegral.integral_const,
    smul_eq_mul]
  ring

private theorem integral_sin_sq_two_pi : ∫ θ in (0 : ℝ)..(2 * π), (Real.sin θ) ^ 2 = π := by
  simp_rw [Real.sin_sq]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_sq_two_pi, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ = 0 := by
  simpa using integral_cos_nat_mul_two_pi_aux (k := 1) (by decide)

/-- **Negative witness:** `θ ↦ cos θ` is *not* orthogonal to lower harmonics of order `< 2` on
`[0, 2π]`. -/
theorem not_isOrthogonalToLowerHarmonics_two_two_pi_cos :
    ¬ IsOrthogonalToLowerHarmonics 0 (2 * π) 2 Real.cos := by
  simpa using not_isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi (N := 2) (m := 1) (by decide)

/-- **Sharpness witness:** `θ ↦ cos θ` is smooth, `2π`-periodic, and mean-zero on `[0, 2π]`, yet
strictly violates `4 * ∫₀^{2π} f² ≤ ∫₀^{2π} (f')²` (showing that orthogonality to first
harmonics cannot be dropped). -/
theorem not_four_mul_integral_cos_sq_le_integral_deriv_sq :
    ¬ (4 * ∫ θ in (0 : ℝ)..(2 * π), (Real.cos θ) ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * π), (deriv Real.cos θ) ^ 2) := by
  simp_rw [Real.deriv_cos, neg_sq]
  rw [integral_cos_sq_two_pi, integral_sin_sq_two_pi]
  linarith [Real.pi_pos]

/-- Non-vacuity witness: there exists a nonzero smooth `2π`-periodic scalar function satisfying
`IsOrthogonalToLowerHarmonics 0 (2π) 2` and attaining equality in the second-order Wirtinger
inequality. -/
theorem exists_isOrthogonalToLowerHarmonics_two_and_eq :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * π) ∧ f 0 ≠ 0 ∧
      IsOrthogonalToLowerHarmonics 0 (2 * π) 2 f ∧
      4 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 = ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2 :=
  ⟨fun θ ↦ Real.cos (2 * θ), by fun_prop, periodic_cos_two_mul, by norm_num,
    isOrthogonalToLowerHarmonics_two_two_pi_cos_two_mul,
    four_mul_integral_cos_two_mul_sq_eq_integral_deriv_sq⟩

/-- Sharpness witness: there exists a smooth `2π`-periodic zero-mean scalar function failing
`IsOrthogonalToLowerHarmonics 0 (2π) 2` and violating `4 * ∫₀^{2π} f² ≤ ∫₀^{2π} (f')²`. -/
theorem exists_periodic_integral_eq_zero_and_not_four_mul_integral_sq_le :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * π) ∧
      (∫ θ in (0 : ℝ)..(2 * π), f θ = 0) ∧ ¬ IsOrthogonalToLowerHarmonics 0 (2 * π) 2 f ∧
      ¬ (4 * ∫ θ in (0 : ℝ)..(2 * π), (f θ) ^ 2 ≤
          ∫ θ in (0 : ℝ)..(2 * π), (deriv f θ) ^ 2) :=
  ⟨Real.cos, Real.contDiff_cos, Real.cos_periodic, integral_cos_two_pi,
    not_isOrthogonalToLowerHarmonics_two_two_pi_cos,
    not_four_mul_integral_cos_sq_le_integral_deriv_sq⟩

end SharpnessWitnesses

end FourierSeries
