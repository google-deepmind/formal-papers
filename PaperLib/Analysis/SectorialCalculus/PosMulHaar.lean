module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Multiplicative Haar Measure on $(0, \infty)$, Schur's Test, and Holomorphic Disc Mean Values

This module develops three reusable analytic tools for sectorial functional calculus and
quadratic-estimate arguments on $(0, \infty)$ and in the complex plane:

1. **Multiplicative Haar measure `posMulHaar` on $(0, \infty)$**: defined as the density measure
   `(volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)`, with $\sigma$-finite
   structure, scale and inversion invariance, dyadic block decomposition, and exact evaluation of
   the two-sided power kernel $\min(u^\delta, u^{-\delta})$.
2. **Schur's test for multiplicative convolution kernels**: an $L^2(\mathrm{d}t/t)$ bound for
   integral operators with multiplicative kernel $k(t / s)$, specialized to the two-sided power
   kernel $\min((t / s)^\delta, (s / t)^\delta)$.
3. **Banach-space holomorphic disc mean-value property and $L^2$ disc bound**: for holomorphic
   functions `h : ℂ → X` into an arbitrary complex Banach space `X`, expressing `h c` as the area
   average over `Metric.ball c r` and deducing the pointwise-to-$L^2$ disc inequality.

## Main declarations

- **Multiplicative Haar measure (`MeasureTheory`)**: `posMulHaar`, `posMulHaar_def`,
  `lintegral_posMulHaar`, `setLIntegral_posMulHaar`, `posMulHaar_apply`, `ae_pos_posMulHaar`,
  `isSigmaFinite_posMulHaar`, `lintegral_posMulHaar_mul_left`, `lintegral_posMulHaar_mul_right`,
  `lintegral_posMulHaar_inv`, `lintegral_posMulHaar_Ioi_eq_setLIntegral`,
  `lintegral_posMulHaar_twoSidedPower`, `lintegral_posMulHaar_Ioc_pow_two_eq`,
  `posMulHaar_Ioc_one_two`.
- **Schur's test (`MeasureTheory`)**: `lintegral_sq_le_of_le_mulConv`,
  `rpow_half_lintegral_sq_le_of_le_twoSidedPowerConv`.
- **Holomorphic disc mean-value and $L^2$ bound (`Complex`)**: `DiffContOnCl.disc_meanValue_eq`,
  `DifferentiableOn.disc_meanValue_eq`,
  `DiffContOnCl.norm_sq_le_inv_pi_mul_sq_lintegral_ball`,
  `DifferentiableOn.norm_sq_le_inv_pi_mul_sq_lintegral_ball`,
  `disc_meanValue_add_one_witness`.
-/

public section

open Filter Set Real
open scoped ENNReal Topology

/-! ### Multiplicative Haar measure on $(0, \infty)$ -/

namespace MeasureTheory

/-- The multiplicative Haar measure $\mathrm{d}t / t$ on $(0, \infty)$, represented as a measure
on `ℝ` supported on `Set.Ioi 0`. -/
noncomputable def posMulHaar : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)

/-- Definitional unfolding of `posMulHaar`. -/
theorem posMulHaar_def :
    posMulHaar = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal t⁻¹) := by
  rw [posMulHaar]

/-- Lebesgue integral against `posMulHaar` written as a weighted Lebesgue integral on `(0, ∞)`. -/
theorem lintegral_posMulHaar (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂posMulHaar = ∫⁻ t in Set.Ioi (0 : ℝ), f t * ENNReal.ofReal t⁻¹ ∂volume := by
  have hmeas : Measurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) := by fun_prop
  rw [posMulHaar_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [Pi.mul_apply, mul_comm]

/-- Set Lebesgue integral against `posMulHaar` on a measurable set `s`. -/
theorem setLIntegral_posMulHaar {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in s, f t ∂posMulHaar =
      ∫⁻ t in s ∩ Set.Ioi (0 : ℝ), f t * ENNReal.ofReal t⁻¹ ∂volume := by
  have hmeas : Measurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) := by fun_prop
  rw [posMulHaar_def,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hmeas
      _ hs (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_restrict hs]
  simp_rw [Pi.mul_apply, mul_comm]

/-- Evaluation of `posMulHaar` on a measurable set `s`. -/
@[simp]
theorem posMulHaar_apply {s : Set ℝ} (hs : MeasurableSet s) :
    posMulHaar s = ∫⁻ t in s ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ ∂volume := by
  rw [posMulHaar_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- Almost every point with respect to `posMulHaar` is strictly positive. -/
theorem ae_pos_posMulHaar : ∀ᵐ t ∂posMulHaar, 0 < t := by
  rw [posMulHaar_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The multiplicative Haar measure `posMulHaar` is $\sigma$-finite. -/
instance isSigmaFinite_posMulHaar : SigmaFinite posMulHaar := by
  rw [posMulHaar_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- Left multiplicative invariance of `posMulHaar` for positive dilations `t ↦ c * t`. -/
theorem lintegral_posMulHaar_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f (c * t) ∂posMulHaar = ∫⁻ t, f t ∂posMulHaar := by
  rw [lintegral_posMulHaar, lintegral_posMulHaar]
  have himg : (fun t : ℝ ↦ c * t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos hc ht
    · intro hy
      exact ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, mul_inv_cancel_left₀ hc.ne' y⟩
  conv_rhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt)
    ((mul_right_injective₀ hc.ne').injOn)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [abs_of_pos hc, mul_left_comm, ← ENNReal.ofReal_mul hc.le, mul_inv,
    mul_inv_cancel_left₀ hc.ne']

/-- Right multiplicative invariance of `posMulHaar` for positive dilations `t ↦ t * c`. -/
theorem lintegral_posMulHaar_mul_right {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f (t * c) ∂posMulHaar = ∫⁻ t, f t ∂posMulHaar := by
  simp_rw [mul_comm _ c]
  exact lintegral_posMulHaar_mul_left hc f

/-- Inversion invariance of `posMulHaar` under `t ↦ t⁻¹`. -/
theorem lintegral_posMulHaar_inv (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t⁻¹ ∂posMulHaar = ∫⁻ t, f t ∂posMulHaar := by
  rw [lintegral_posMulHaar, lintegral_posMulHaar]
  have himg : (fun t : ℝ ↦ t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, hty⟩ ↦ hty ▸ inv_pos.mpr ht, fun hy ↦ ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩⟩
  conv_rhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t ht ↦ (hasDerivAt_inv (Set.mem_Ioi.mp ht).ne').hasDerivWithinAt)
    inv_injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht_pos)), inv_inv, mul_left_comm,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg t))]
  congr 2
  field_simp [ht_pos.ne']

/-- On `(ε, ∞)` with `0 ≤ ε`, integrating against `posMulHaar` equals the weighted Lebesgue
integral against `t⁻¹`. -/
theorem lintegral_posMulHaar_Ioi_eq_setLIntegral {ε : ℝ} (hε : 0 ≤ ε) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioi ε, f t ∂posMulHaar = ∫⁻ t in Set.Ioi ε, f t * ENNReal.ofReal t⁻¹ ∂volume := by
  rw [setLIntegral_posMulHaar measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hε)]

/-- Exact multiplicative Haar integral of the two-sided power kernel $\min(u^\delta, u^{-\delta})$
for $\delta > 0$. -/
theorem lintegral_posMulHaar_twoSidedPower {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ u, ENNReal.ofReal (min (u ^ δ) (u ^ (-δ))) ∂posMulHaar = ENNReal.ofReal (2 / δ) := by
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (min (u ^ δ) (u ^ (-δ)))
  have hhalf : ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u ∂posMulHaar = ENNReal.ofReal (1 / δ) := by
    rw [setLIntegral_posMulHaar measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    have hcongr : ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u * ENNReal.ofReal u⁻¹ ∂volume =
        ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (δ - 1)) ∂volume := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu0 : 0 < u := hu.1
      have hle : u ^ δ ≤ u ^ (-δ) := by
        have h1 : u ^ δ ≤ 1 := Real.rpow_le_one hu0.le hu.2.le hδ.le
        have h2 : 1 ≤ u ^ (-δ) := by
          rw [Real.rpow_neg hu0.le]
          exact one_le_inv₀ (Real.rpow_pos_of_pos hu0 δ) |>.mpr h1
        exact h1.trans h2
      dsimp only [g]
      rw [min_eq_left hle, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le δ),
        ← Real.rpow_neg_one u, ← Real.rpow_add hu0, sub_eq_add_neg]
    rw [hcongr]
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (δ - 1)) (Set.Ioc (0 : ℝ) 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun u : ℝ ↦ u ^ (δ - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact Real.rpow_nonneg hu.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    simp [sub_add_cancel, Real.zero_rpow hδ.ne']
  have hgt : ∫⁻ u in Set.Ioi (1 : ℝ), g u ∂posMulHaar =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u ∂posMulHaar := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_posMulHaar_inv]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_posMulHaar] with u hu
    by_cases h1 : 1 < u⁻¹
    · have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu, (one_lt_inv₀ hu).mp h1⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hu_mem]
      dsimp only [g]
      rw [Real.inv_rpow hu.le, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le,
        ← Real.rpow_neg hu.le, neg_neg, min_comm]
    · have hu_not : u ∉ Set.Ioo (0 : ℝ) 1 := fun hmem ↦ h1 ((one_lt_inv₀ hu).mpr hmem.2)
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hu_not]
  have hsplit : ∫⁻ u, g u ∂posMulHaar =
      (∫⁻ u in Set.Ioo (0 : ℝ) 1, g u ∂posMulHaar) + ∫⁻ u in Set.Ioi (1 : ℝ), g u ∂posMulHaar := by
    have hae : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) =ᵐ[posMulHaar] Set.univ := by
      rw [ae_eq_univ]
      have hcompl : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ))ᶜ ⊆ Set.Iic (0 : ℝ) ∪ {1} := by
        intro u hu
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, not_or, not_and,
          not_lt] at hu
        by_cases h0 : u ≤ 0
        · exact Or.inl h0
        · push Not at h0
          exact Or.inr (le_antisymm hu.2 (hu.1 h0))
      refine measure_mono_null hcompl (measure_union_null ?_ ?_)
      · rw [posMulHaar_apply measurableSet_Iic]
        have hempty : Set.Iic (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = ∅ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
            iff_false, not_and]; exact fun h ↦ not_lt.mpr h
        rw [hempty, setLIntegral_empty]
      · rw [posMulHaar_apply (measurableSet_singleton 1)]
        exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left (by simp))
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2
    rw [← setLIntegral_univ, ← setLIntegral_congr hae,
      lintegral_union measurableSet_Ioi hdisj]
  rw [hsplit, hgt, hhalf, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma lintegral_posMulHaar_Ioc_zpow (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ t in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), f t ∂posMulHaar =
      ∫⁻ t in Set.Ioc (1 : ℝ) 2, f ((2 : ℝ) ^ k * t) ∂posMulHaar := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_posMulHaar_mul_left hpos]
  congr 1
  ext t
  have hmem : (2 : ℝ) ^ k * t ∈ Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ↔
      t ∈ Set.Ioc (1 : ℝ) 2 := by
    simp only [Set.mem_Ioc, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(lt_mul_iff_one_lt_right hpos).mp h1, (mul_le_mul_iff_right₀ hpos).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(lt_mul_iff_one_lt_right hpos).mpr h1, (mul_le_mul_iff_right₀ hpos).mpr h2⟩
  by_cases ht : t ∈ Set.Ioc (1 : ℝ) 2
  · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]

/-- Dyadic decomposition of a symmetric power-of-two interval under `posMulHaar`. -/
theorem lintegral_posMulHaar_Ioc_pow_two_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f) (N : ℕ) :
    ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) ((2 : ℝ) ^ ((N : ℤ) + 1)), f t ∂posMulHaar =
      ∫⁻ t in Set.Ioc (1 : ℝ) 2, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        f ((2 : ℝ) ^ k * t) ∂posMulHaar := by
  rw [lintegral_finsetSum _ (f := fun k t ↦ f ((2 : ℝ) ^ k * t)) fun k _ ↦
    hf.comp (measurable_const_mul ((2 : ℝ) ^ k))]
  induction N with
  | zero =>
    simp
  | succ N ih =>
    set a : ℤ := -((N + 1 : ℕ) : ℤ)
    set b : ℤ := ((N + 1 : ℕ) : ℤ)
    have hpow : ∀ m n : ℤ, m ≤ n → (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := fun _ _ h ↦
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
    have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (-(N : ℤ)) := hpow _ _ (by omega)
    have h2 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ b := hpow _ _ (by omega)
    have h3 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (b + 1) := hpow _ _ (by omega)
    have hb_eq : (N : ℤ) + 1 = b := by omega
    rw [← Set.Ioc_union_Ioc_eq_Ioc (h1.trans h2) h3,
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
      ← Set.Ioc_union_Ioc_eq_Ioc h1 h2,
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
      ← hb_eq, ih, hb_eq, lintegral_posMulHaar_Ioc_zpow f b]
    have ha1 : a + 1 = -(N : ℤ) := by omega
    rw [← ha1, lintegral_posMulHaar_Ioc_zpow f a, ha1]
    have hIcc : Finset.Icc a b = insert a (insert b (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ac_rfl

/-- Non-vacuity witness: the multiplicative Haar measure of `(1, 2]` equals `Real.log 2`. -/
theorem posMulHaar_Ioc_one_two :
    posMulHaar (Set.Ioc (1 : ℝ) 2) = ENNReal.ofReal (Real.log 2) := by
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) :=
    fun _ ht ↦ lt_trans zero_lt_one ht.1
  rw [posMulHaar_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc (1 : ℝ) 2) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      linarith [ht.1]) continuousOn_id
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 : ℝ) 2)] (fun t : ℝ ↦ t⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (lt_trans zero_lt_one ht.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    integral_inv_of_pos zero_lt_one two_pos, div_one]

/-! ### Schur's test for multiplicative convolution kernels -/

/-- **Schur's test on `posMulHaar`**: if a nonnegative function `u` is pointwise bounded on
`(0, ∞)` by the multiplicative convolution `∫⁻ s, k (t / s) * v s ∂posMulHaar` with kernel
`L¹`-norm bounded by `C`, then `∫⁻ t, u t ^ 2 ∂posMulHaar ≤ C ^ 2 * ∫⁻ s, v s ^ 2 ∂posMulHaar`. -/
theorem lintegral_sq_le_of_le_mulConv {k : ℝ → ℝ≥0∞} {u v : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hk : Measurable k) (hv : AEMeasurable v posMulHaar)
    (hC : ∫⁻ r, k r ∂posMulHaar ≤ C)
    (hbound : ∀ t > 0, u t ≤ ∫⁻ s, k (t / s) * v s ∂posMulHaar) :
    ∫⁻ t, u t ^ 2 ∂posMulHaar ≤ C ^ 2 * ∫⁻ s, v s ^ 2 ∂posMulHaar := by
  have hrow : ∀ t > 0, ∫⁻ s, k (t / s) ∂posMulHaar ≤ C := fun t ht ↦ by
    calc ∫⁻ s, k (t / s) ∂posMulHaar
        = ∫⁻ s, k (t * s⁻¹) ∂posMulHaar := by simp_rw [div_eq_mul_inv]
      _ = ∫⁻ s, k (t * s) ∂posMulHaar := lintegral_posMulHaar_inv (fun s ↦ k (t * s))
      _ = ∫⁻ s, k s ∂posMulHaar := lintegral_posMulHaar_mul_left ht k
      _ ≤ C := hC
  have hcol : ∀ s > 0, ∫⁻ t, k (t / s) ∂posMulHaar ≤ C := fun s hs ↦ by
    calc ∫⁻ t, k (t / s) ∂posMulHaar
        = ∫⁻ t, k (t * s⁻¹) ∂posMulHaar := by simp_rw [div_eq_mul_inv]
      _ = ∫⁻ t, k t ∂posMulHaar := lintegral_posMulHaar_mul_right (inv_pos.mpr hs) k
      _ ≤ C := hC
  have hpt : ∀ t > 0, u t ^ 2 ≤ C * ∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar := by
    intro t ht
    have hf1 : AEMeasurable (fun s ↦ k (t / s) ^ (1 / 2 : ℝ)) posMulHaar :=
      ((hk.comp (measurable_const.div measurable_id)).pow_const (1 / 2 : ℝ)).aemeasurable
    have hf2 : AEMeasurable (fun s ↦ k (t / s) ^ (1 / 2 : ℝ) * v s) posMulHaar :=
      hf1.mul hv
    have hsplit : ∀ s, k (t / s) * v s =
        k (t / s) ^ (1 / 2 : ℝ) * (k (t / s) ^ (1 / 2 : ℝ) * v s) := fun s ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ)
        (by positivity) (by positivity)]
      norm_num
    have hcs : ∫⁻ s, k (t / s) * v s ∂posMulHaar ≤
        (∫⁻ s, k (t / s) ∂posMulHaar) ^ (1 / 2 : ℝ) *
          (∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) := by
      have h1 : ∀ s, (k (t / s) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = k (t / s) := fun s ↦ by
        rw [← ENNReal.rpow_mul]
        norm_num
      have h2 : ∀ s, (k (t / s) ^ (1 / 2 : ℝ) * v s) ^ (2 : ℝ) = k (t / s) * v s ^ 2 := fun s ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), h1 s, ENNReal.rpow_two]
      calc ∫⁻ s, k (t / s) * v s ∂posMulHaar
          = ∫⁻ s, k (t / s) ^ (1 / 2 : ℝ) * (k (t / s) ^ (1 / 2 : ℝ) * v s) ∂posMulHaar :=
            lintegral_congr hsplit
        _ ≤ (∫⁻ s, (k (t / s) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂posMulHaar) ^ (1 / 2 : ℝ) *
              (∫⁻ s, (k (t / s) ^ (1 / 2 : ℝ) * v s) ^ (2 : ℝ) ∂posMulHaar) ^ (1 / 2 : ℝ) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq posMulHaar Real.HolderConjugate.two_two hf1 hf2
        _ = (∫⁻ s, k (t / s) ∂posMulHaar) ^ (1 / 2 : ℝ) *
              (∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) := by
            simp_rw [h1, h2]
    have hsq := (hbound t ht).trans hcs
    calc u t ^ 2
        = u t ^ (2 : ℝ) := (ENNReal.rpow_two (u t)).symm
      _ ≤ ((∫⁻ s, k (t / s) ∂posMulHaar) ^ (1 / 2 : ℝ) *
            (∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq (by positivity)
      _ = (∫⁻ s, k (t / s) ∂posMulHaar) * ∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
      _ ≤ C * ∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar := by
          gcongr
          exact hrow t ht
  have hmeas_prod :
      AEMeasurable (Function.uncurry fun t s ↦ k (t / s) * v s ^ 2)
        (posMulHaar.prod posMulHaar) := by
    have hk_prod : Measurable (fun p : ℝ × ℝ ↦ k (p.1 / p.2)) :=
      hk.comp (measurable_fst.div measurable_snd)
    have hv_prod : AEMeasurable (fun p : ℝ × ℝ ↦ v p.2 ^ 2) (posMulHaar.prod posMulHaar) :=
      (hv.pow_const 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hk_prod.aemeasurable.mul hv_prod
  calc ∫⁻ t, u t ^ 2 ∂posMulHaar
      ≤ ∫⁻ t, C * ∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar ∂posMulHaar := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos_posMulHaar] with t ht
        exact hpt t ht
    _ = C * ∫⁻ t, ∫⁻ s, k (t / s) * v s ^ 2 ∂posMulHaar ∂posMulHaar := by
        refine lintegral_const_mul'' C ?_
        exact hmeas_prod.lintegral_prod_right'
    _ = C * ∫⁻ s, ∫⁻ t, k (t / s) * v s ^ 2 ∂posMulHaar ∂posMulHaar := by
        rw [lintegral_lintegral_swap hmeas_prod]
    _ = C * ∫⁻ s, (∫⁻ t, k (t / s) ∂posMulHaar) * v s ^ 2 ∂posMulHaar := by
        congr 1
        refine lintegral_congr fun s ↦ ?_
        exact lintegral_mul_const _ (hk.comp (measurable_id.div_const s))
    _ ≤ C * ∫⁻ s, C * v s ^ 2 ∂posMulHaar := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
        filter_upwards [ae_pos_posMulHaar] with s hs
        gcongr
        exact hcol s hs
    _ = C * (C * ∫⁻ s, v s ^ 2 ∂posMulHaar) := by
        rw [lintegral_const_mul'' C (hv.pow_const 2)]
    _ = C ^ 2 * ∫⁻ s, v s ^ 2 ∂posMulHaar := by
        rw [← mul_assoc, pow_two]

/-- Two-sided power-kernel Schur test on `posMulHaar` in $L^2$-norm form. -/
theorem rpow_half_lintegral_sq_le_of_le_twoSidedPowerConv {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {u v : ℝ → ℝ≥0∞} (hv : AEMeasurable v posMulHaar)
    (hbound : ∀ t > 0, u t ≤ ENNReal.ofReal M *
      ∫⁻ s, ENNReal.ofReal (min ((t / s) ^ δ) ((s / t) ^ δ)) * v s ∂posMulHaar) :
    (∫⁻ t, u t ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (M * (2 / δ)) * (∫⁻ s, v s ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) := by
  let k : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal M * ENNReal.ofReal (min (r ^ δ) (r ^ (-δ)))
  have hk : Measurable k :=
    measurable_const.mul
      (((measurable_id.pow_const δ).min (measurable_id.pow_const (-δ))).ennreal_ofReal)
  have hC : ∫⁻ r, k r ∂posMulHaar ≤ ENNReal.ofReal (M * (2 / δ)) := by
    dsimp only [k]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_posMulHaar_twoSidedPower hδ, ← ENNReal.ofReal_mul hM]
  have hbound' : ∀ t > 0, u t ≤ ∫⁻ s, k (t / s) * v s ∂posMulHaar := by
    intro t ht
    refine (hbound t ht).trans_eq ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_posMulHaar] with s hs
    have hst : (s / t) ^ δ = (t / s) ^ (-δ) := by
      rw [← inv_div t s, Real.inv_rpow (div_nonneg ht.le hs.le),
        Real.rpow_neg (div_nonneg ht.le hs.le)]
    dsimp only [k]
    rw [hst, mul_assoc]
  have hsq := lintegral_sq_le_of_le_mulConv hk hv hC hbound'
  calc (∫⁻ t, u t ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ)
      ≤ ((ENNReal.ofReal (M * (2 / δ))) ^ 2 * ∫⁻ s, v s ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by positivity)
    _ = ((ENNReal.ofReal (M * (2 / δ))) ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ s, v s ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (M * (2 / δ)) * (∫⁻ s, v s ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num

end MeasureTheory

/-! ### Banach-space holomorphic disc mean-value property and $L^2$ disc bound -/

namespace Complex

open MeasureTheory

section DiscMeanValue

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Banach-space holomorphic disc mean-value property**: if `h : ℂ → X` is complex differentiable
on `Metric.ball c r` and continuous on its closure, then `h c` equals the area average of `h` over
`Metric.ball c r`. -/
theorem DiffContOnCl.disc_meanValue_eq {h : ℂ → X} {c : ℂ} {r : ℝ}
    (hh : DiffContOnCl ℂ h (Metric.ball c r)) (hr : 0 < r) :
    h c = (Real.pi * r ^ 2)⁻¹ • ∫ z in Metric.ball c r, h z := by
  have hcl_eq : closure (Metric.ball c r) = Metric.closedBall c r := closure_ball c hr.ne'
  have hcont_cl : ContinuousOn h (Metric.closedBall c r) := hcl_eq ▸ hh.continuousOn
  have hcircle : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (circleMap c ρ θ) = (2 * Real.pi) • h c := by
    intro ρ hρ
    have hdiff_cl : DiffContOnCl ℂ h (Metric.ball c |ρ|) := by
      rw [abs_of_pos hρ.1]
      refine ⟨hh.differentiableOn.mono (Metric.ball_subset_ball hρ.2.le), ?_⟩
      rw [closure_ball c hρ.1.ne']
      exact hcont_cl.mono (Metric.closedBall_subset_closedBall hρ.2.le)
    have havg : Real.circleAverage h c ρ = h c := hdiff_cl.circleAverage
    have hper : Function.Periodic (fun θ : ℝ ↦ h (circleMap c ρ θ)) (2 * Real.pi) := by
      intro θ
      dsimp only
      congr 1
      simp only [circleMap, add_right_inj, mul_eq_mul_left_iff]
      left
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hshift : ∫ θ in (-Real.pi)..Real.pi, h (circleMap c ρ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap c ρ θ) := by
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using h1
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hshift]
    rw [Real.circleAverage_def] at havg
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap c ρ θ)
        = (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
            h (circleMap c ρ θ)) := by rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
      _ = (2 * Real.pi) • h c := by rw [havg]
  let F : ℂ → X := (Metric.ball (0 : ℂ) r).indicator (fun z ↦ h (c + z))
  have hshift_ball : ∫ z in Metric.ball c r, h z = ∫ z, F z := by
    rw [← integral_indicator measurableSet_ball]
    symm
    rw [← MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun z : ℂ ↦ (Metric.ball c r).indicator h z) c]
    congr 1
    ext z
    dsimp only [F]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · have hcz : c + z ∈ Metric.ball c r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hcz]
    · have hcz : c + z ∉ Metric.ball c r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hcz]
  set Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hQ_sub : Q ⊆ polarCoord.target := Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hT_meas : MeasurableSet polarCoord.target := measurableSet_Ioi.prod measurableSet_Ioo
  have hpolar_eq : ∫ z in Metric.ball c r, h z =
      ∫ p in Q, p.1 • h (c + Complex.polarCoord.symm p) := by
    rw [hshift_ball, ← Complex.integral_comp_polarCoord_symm F,
      ← integral_indicator hT_meas, ← integral_indicator hQ_meas]
    congr 1
    ext p
    by_cases hpQ : p ∈ Q
    · have hpT : p ∈ polarCoord.target := hQ_sub hpQ
      have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hpQ.1.1]
        exact hpQ.1.2
      rw [Set.indicator_of_mem hpT, Set.indicator_of_mem hpQ]
      dsimp only [F]
      rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hpQ]
      by_cases hpT : p ∈ polarCoord.target
      · rw [Set.indicator_of_mem hpT]
        have hge : r ≤ p.1 := by
          by_contra hlt
          exact hpQ ⟨⟨hpT.1, not_le.mp hlt⟩, hpT.2⟩
        have hnot : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hpT.1]
          exact not_lt.mpr hge
        dsimp only [F]
        rw [Set.indicator_of_notMem hnot, smul_zero]
      · rw [Set.indicator_of_notMem hpT]
  have hcont_Q : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • h (c + Complex.polarCoord.symm p))
      (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hpc : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      have hEq : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
          fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
        funext Complex.polarCoord_symm_apply
      rw [hEq]
      fun_prop
    have hh_comp : ContinuousOn (fun p : ℝ × ℝ ↦ h (c + Complex.polarCoord.symm p))
        (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      refine hcont_cl.comp (continuousOn_const.add hpc.continuousOn) fun p hp ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
        abs_of_nonneg hp.1.1]
      exact hp.1.2
    exact continuousOn_fst.smul hh_comp
  have hint_Q : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • h (c + Complex.polarCoord.symm p)) Q :=
    (hcont_Q.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hmap_eq : ∀ ρ θ : ℝ, c + Complex.polarCoord.symm (ρ, θ) = circleMap c ρ θ := by
    intro ρ θ
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
  have hball_int : ∫ z in Metric.ball c r, h z = (Real.pi * r ^ 2) • h c := by
    rw [hpolar_eq, hvol, setIntegral_prod _ (by simpa [hvol] using hint_Q)]
    have hinner : ∫ ρ in Set.Ioo (0 : ℝ) r,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • h (c + Complex.polarCoord.symm (ρ, θ)) =
        ∫ ρ in Set.Ioo (0 : ℝ) r, (ρ * (2 * Real.pi)) • h c := by
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
      have heq_θ : ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • h (c + Complex.polarCoord.symm (ρ, θ)) =
          ρ • ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (circleMap c ρ θ) := by
        rw [integral_smul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        rw [hmap_eq]
      rw [heq_θ, hcircle ρ hρ, smul_smul]
    rw [hinner, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
    have hftc : ∫ ρ in (0 : ℝ)..r, ρ = r ^ 2 / 2 := by simp
    rw [hftc]
    congr 1
    ring
  rw [hball_int, smul_smul, inv_mul_cancel₀ (by positivity : (Real.pi * r ^ 2 : ℝ) ≠ 0), one_smul]

/-- **Banach-space holomorphic disc mean-value property** for a function differentiable on a set
`U` containing `Metric.closedBall c r`. -/
theorem DifferentiableOn.disc_meanValue_eq {U : Set ℂ} {h : ℂ → X} (hh : DifferentiableOn ℂ h U)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ U) :
    h c = (Real.pi * r ^ 2)⁻¹ • ∫ z in Metric.ball c r, h z :=
  DiffContOnCl.disc_meanValue_eq
    (DiffContOnCl.mk (hh.mono (Metric.ball_subset_closedBall.trans hsub))
      (hh.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub))) hr

/-- **$L^2$ disc mean-value bound** for Banach-valued functions holomorphic on `Metric.ball c r`
and continuous on its closure. -/
theorem DiffContOnCl.norm_sq_le_inv_pi_mul_sq_lintegral_ball {h : ℂ → X} {c : ℂ} {r : ℝ}
    (hh : DiffContOnCl ℂ h (Metric.ball c r)) (hr : 0 < r) :
    ENNReal.ofReal (‖h c‖ ^ 2) ≤
      ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) *
        ∫⁻ z in Metric.ball c r, ENNReal.ofReal (‖h z‖ ^ 2) ∂volume := by
  have hcl_eq : closure (Metric.ball c r) = Metric.closedBall c r := closure_ball c hr.ne'
  have hcont_cl : ContinuousOn h (Metric.closedBall c r) := hcl_eq ▸ hh.continuousOn
  have hint_norm : IntegrableOn (fun z : ℂ ↦ ‖h z‖) (Metric.ball c r) volume :=
    (hcont_cl.norm.integrableOn_compact (isCompact_closedBall c r)).mono_set
      Metric.ball_subset_closedBall
  have hint_sq : IntegrableOn (fun z : ℂ ↦ ‖h z‖ ^ 2) (Metric.ball c r) volume :=
    ((hcont_cl.norm.pow 2).integrableOn_compact (isCompact_closedBall c r)).mono_set
      Metric.ball_subset_closedBall
  have hvol_lt : volume (Metric.ball c r) < ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
  have hvol_real : (volume : Measure ℂ).real (Metric.ball c r) = Real.pi * r ^ 2 := by
    simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr.le, mul_comm]
  have hpi_pos : 0 < Real.pi * r ^ 2 := by positivity
  have hmv := DiffContOnCl.disc_meanValue_eq hh hr
  have hnorm_le : Real.pi * r ^ 2 * ‖h c‖ ≤ ∫ z in Metric.ball c r, ‖h z‖ := by
    calc Real.pi * r ^ 2 * ‖h c‖
        = Real.pi * r ^ 2 * ‖(Real.pi * r ^ 2)⁻¹ • ∫ z in Metric.ball c r, h z‖ := by rw [← hmv]
      _ = ‖∫ z in Metric.ball c r, h z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpi_pos),
            ← mul_assoc, mul_inv_cancel₀ hpi_pos.ne', one_mul]
      _ ≤ ∫ z in Metric.ball c r, ‖h z‖ := norm_integral_le_integral_norm _
  have hquad : ∫ z in Metric.ball c r, (2 * ‖h c‖ * ‖h z‖ - ‖h c‖ ^ 2) ≤
      ∫ z in Metric.ball c r, ‖h z‖ ^ 2 := by
    have hint_lhs : IntegrableOn (fun z : ℂ ↦ 2 * ‖h c‖ * ‖h z‖ - ‖h c‖ ^ 2)
        (Metric.ball c r) volume :=
      (hint_norm.const_mul (2 * ‖h c‖)).sub (integrableOn_const (hs := hvol_lt.ne))
    refine setIntegral_mono_on hint_lhs hint_sq measurableSet_ball fun z _ ↦ ?_
    nlinarith [sq_nonneg (‖h z‖ - ‖h c‖)]
  have hquad_eval : ∫ z in Metric.ball c r, (2 * ‖h c‖ * ‖h z‖ - ‖h c‖ ^ 2) =
      2 * ‖h c‖ * (∫ z in Metric.ball c r, ‖h z‖) - (Real.pi * r ^ 2) * ‖h c‖ ^ 2 := by
    rw [integral_sub (hint_norm.const_mul (2 * ‖h c‖)) (integrableOn_const (hs := hvol_lt.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul, hvol_real]
  have hreal_bound : ‖h c‖ ^ 2 ≤ (Real.pi * r ^ 2)⁻¹ * ∫ z in Metric.ball c r, ‖h z‖ ^ 2 := by
    have hmul : Real.pi * r ^ 2 * ‖h c‖ ^ 2 ≤ ∫ z in Metric.ball c r, ‖h z‖ ^ 2 := by
      nlinarith [hnorm_le, hquad, hquad_eval, norm_nonneg (h c)]
    calc ‖h c‖ ^ 2
        = (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * ‖h c‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpi_pos.ne', one_mul]
      _ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ z in Metric.ball c r, ‖h z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpi_pos.le)
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball c r)] (fun z : ℂ ↦ ‖h z‖ ^ 2) :=
    ae_of_all _ fun _ ↦ sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq hnn,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpi_pos.le)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- **$L^2$ disc mean-value bound** for Banach-valued functions holomorphic on a set `U` containing
`Metric.closedBall c r`. -/
theorem DifferentiableOn.norm_sq_le_inv_pi_mul_sq_lintegral_ball {U : Set ℂ} {h : ℂ → X}
    (hh : DifferentiableOn ℂ h U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ U) :
    ENNReal.ofReal (‖h c‖ ^ 2) ≤
      ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) *
        ∫⁻ z in Metric.ball c r, ENNReal.ofReal (‖h z‖ ^ 2) ∂volume :=
  DiffContOnCl.norm_sq_le_inv_pi_mul_sq_lintegral_ball
    (DiffContOnCl.mk (hh.mono (Metric.ball_subset_closedBall.trans hsub))
      (hh.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub))) hr

end DiscMeanValue

/-- Nontrivial holomorphic disc witness on `ℂ` for `h z = z + 1` at `c = 0`, `r = 1`. -/
theorem disc_meanValue_add_one_witness :
    (1 : ℂ) = (Real.pi * (1 : ℝ) ^ 2)⁻¹ • ∫ z in Metric.ball (0 : ℂ) 1, (z + 1) := by
  have hh : DifferentiableOn ℂ (fun z : ℂ ↦ z + 1) Set.univ :=
    (differentiable_id.add (differentiable_const 1)).differentiableOn
  simpa using DifferentiableOn.disc_meanValue_eq hh (c := 0) (r := 1) zero_lt_one
    (Set.subset_univ _)

end Complex
