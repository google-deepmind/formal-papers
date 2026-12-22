module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted $L^1([-1, 1])$ Hardy Inequality, Trigonometric Substitution, and Clamping

Develops the weighted $L^1([-1, 1])$ Hardy inequality, general $L^1(w^{\alpha,\beta})$ and
$L^1(\varphi w^{\alpha,\beta})$ trigonometric substitution formulas, and interior clamping
estimates on $[-1 + \delta, 1 - \delta]$ for functions in `MemWeightedSobolev`:

## Main declarations

* `Polynomial.weightedL1Norm_le_of_acOnOpenUnitInterval_zero`: weighted $L^1([-1, 1])$ Hardy
  inequality for `h ∈ AC(-1, 1)` with `h 0 = 0` and `deriv h ∈ L¹(φ w^{α,β})`.
* `Polynomial.weightedL1Norm_jacobiWeight_eq_integral_trig_of_memWeightedL1`,
  `Polynomial.weightedL1Norm_jacobiPhi_mul_jacobiWeight_eq_integral_trig_of_memWeightedL1`:
  trigonometric change-of-variables identities on `[-1, 1] ↔ [-π, π]` for general weighted $L^1$
  functions.
* `Polynomial.clampUnit`, `Polynomial.clampUnit_def`, `Polynomial.clampUnit_apply`,
  `Polynomial.clampUnit_mem_Icc`, `Polynomial.clampedCos_primitive_and_norm`,
  `Polynomial.clamped_tail_bound`: interior clamping map, primitive/AC identities, and
  $O(\delta^{1/2})$ clamping tail bound.
* `Polynomial.weightedL1Norm_le_of_acOnOpenUnitInterval_zero_witness_id`: non-degenerate witness at
  `α = β = 0`, `h(t) = t`.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* Z. Ditzian and V. Totik, *Moduli of Smoothness*, Springer, 1987.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Weighted Hardy inequality on `(-1, 1)` -/

private lemma integral_split_symm {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x in (-1 : ℝ)..1, f x =
      (∫ x in (-1 : ℝ)..(-a), f x) + (∫ x in (-a)..a, f x) + ∫ x in a..1, f x := by
  have h1 : IntervalIntegrable f volume (-1) (-a) := hf.mono_set (by
    rw [uIcc_of_le (by linarith : (-1 : ℝ) ≤ -a), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by linarith))
  have h2 : IntervalIntegrable f volume (-a) a := hf.mono_set (by
    rw [uIcc_of_le (by linarith : -a ≤ a), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by linarith) (by linarith))
  have h3 : IntervalIntegrable f volume a 1 := hf.mono_set (by
    rw [uIcc_of_le ha1, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma hardy_on_Ico_right {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) {g : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) (deriv g)) :
    ∫ x in a..1, |(g x - g a) * jacobiWeight γ δ x| ≤
      (max 1 ((2 : ℝ) ^ δ) / (γ + 1) * (min 1 ((2 : ℝ) ^ (δ + 1 / 2)))⁻¹) *
        (1 - a) ^ (1 / 2 : ℝ) *
        ∫ s in a..1, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| := by
  set Cpos : ℝ := max 1 ((2 : ℝ) ^ δ)
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set cpos : ℝ := min 1 ((2 : ℝ) ^ (δ + 1 / 2))
  have hcpos : 0 < cpos := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  set C : ℝ := Cpos / (γ + 1) * cpos⁻¹
  have hγ1_pos : 0 < γ + 1 := by linarith
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  set I1 : ℝ := ∫ s in a..1, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)|
  have hg'_a1 : IntervalIntegrable
      (fun s ↦ |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)|) volume a 1 :=
    hg'.intervalIntegrable_abs.mono_set (by
      rw [uIcc_of_le ha1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hsub_mem : MemWeightedL1 (jacobiWeight γ δ) (fun x ↦ g x - g a) := by
    refine memWeightedL1_of_ac_deriv hγ hδ (hgAC.sub (.const (g a))) (hg'.congr_ae ?_)
    refine (ae_restrict_iff' (μ := volume) measurableSet_Ioc).mpr ?_
    have hdiff := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hgAC.ae_differentiableAt
    filter_upwards [hdiff, ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 1)} = 0)] with t htd ht1 hm
    exact ((htd ⟨hm.1, lt_of_le_of_ne hm.2 ht1⟩).hasDerivAt.sub_const (g a)).deriv.symm
  have hsub_int : IntervalIntegrable (fun x ↦ |(g x - g a) * jacobiWeight γ δ x|) volume a 1 :=
    hsub_mem.intervalIntegrable_abs.mono_set (by
      rw [uIcc_of_le ha1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have h_unif : ∀ b ∈ Ioo a 1,
      ∫ x in a..b, |(g x - g a) * jacobiWeight γ δ x| ≤ C * (1 - a) ^ (1 / 2 : ℝ) * I1 := by
    intro b hb
    have hint_dg := hgAC.intervalIntegrable_deriv (by linarith) hb.1.le hb.2
    have hint_pow : IntervalIntegrable (fun x ↦ Cpos * (1 - x) ^ γ) volume a b :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x hx ↦ Or.inl (by dsimp; linarith [hx.2, hb.2]))).intervalIntegrable_of_Icc hb.1.le
    let K : ℝ → ℝ → ℝ := fun x s ↦ if s ≤ x then (Cpos * (1 - x) ^ γ) * |deriv g s| else 0
    have h_prod : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp hint_pow
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp hint_dg.abs
      have hK : IntegrableOn (Function.uncurry K) (Ioc a b ×ˢ Ioc a b) volume := by
        have hK_eq : Function.uncurry K = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p ↦ (Cpos * (1 - p.1) ^ γ) * |deriv g p.2|) := by
          ext ⟨x, s⟩; simp [K, indicator]
        have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ (Cpos * (1 - p.1) ^ γ) * |deriv g p.2|)
            (Ioc a b ×ˢ Ioc a b) volume := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact h1.mul_prod h2
        rw [hK_eq]
        exact hprod.indicator (measurableSet_le measurable_snd measurable_fst)
      simpa [IntegrableOn, Measure.prod_restrict, ← Measure.volume_eq_prod] using hK
    have hL_row : ∀ x ∈ Ioc a b,
        (Cpos * (1 - x) ^ γ) * ∫ s in a..x, |deriv g s| = ∫ s in Ioc a b, K x s := fun x hx ↦ by
      rw [intervalIntegral.integral_of_le hx.1.le, ← integral_const_mul,
        show Ioc a x = Ioc a b ∩ Iic x from by
          ext s; exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩, fun ⟨⟨ha, _⟩, hx'⟩ ↦ ⟨ha, hx'⟩⟩,
        ← setIntegral_indicator measurableSet_Iic]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [K, indicator]
    have hR_col : ∀ s ∈ Ioc a b,
        ∫ x in Ioc a b, K x s = |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ) := fun s hs ↦ by
      have hset : (Ioc a b ∩ Ici s : Set ℝ) =ᵐ[volume] Ioc s b := by
        have hsub1 : Ioc s b ⊆ Ioc a b ∩ Ici s := fun x hx ↦ ⟨⟨hs.1.trans hx.1, hx.2⟩, hx.1.le⟩
        have hsub2 : Ioc a b ∩ Ici s ⊆ Icc s b := fun x ⟨⟨_, hxb⟩, hxs⟩ ↦ ⟨hxs, hxb⟩
        exact ae_eq_set.mpr ⟨measure_mono_null (sdiff_subset_sdiff_left hsub2) (by
          rw [show Icc s b \ Ioc s b = {s} from by
            ext x; simp only [Set.mem_sdiff, mem_Icc, mem_Ioc, mem_singleton_iff]
            exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ le_antisymm (not_lt.mp fun h ↦ hn ⟨h, h2⟩) h1,
              fun h ↦ by subst h; exact ⟨⟨le_rfl, hs.2⟩, fun h' ↦ h'.1.ne rfl⟩⟩]; simp),
          measure_mono_null (sdiff_subset_sdiff_right hsub1) (by simp)⟩
      rw [show ∫ x in Ioc a b, K x s = ∫ x in Ioc a b, (Ici s).indicator
          (fun x ↦ (Cpos * (1 - x) ^ γ) * |deriv g s|) x from
            setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp [K, indicator],
        setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset, integral_mul_const,
        mul_comm, intervalIntegral.integral_of_le hs.2]
    have hmain : ∫ x in a..b, |(g x - g a) * jacobiWeight γ δ x| ≤
        ∫ x in Ioc a b, ∫ s in Ioc a b, K x s := by
      have hint_g : IntegrableOn (fun x ↦ |(g x - g a) * jacobiWeight γ δ x|) (Ioc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp (hsub_int.mono_set (by
          rw [uIcc_of_le hb.1.le, uIcc_of_le ha1.le]; exact Icc_subset_Icc le_rfl hb.2.le))
      rw [intervalIntegral.integral_of_le hb.1.le]
      refine setIntegral_mono_on hint_g h_prod.integral_prod_left measurableSet_Ioc fun x hx ↦ ?_
      have hxb : x < 1 := hx.2.trans_lt hb.2
      have hgx : |g x - g a| ≤ ∫ s in a..x, |deriv g s| := by
        rw [← hgAC.integral_deriv_eq_sub (by linarith) hx.1.le hxb]
        exact intervalIntegral.abs_integral_le_integral_abs hx.1.le
      have hw_nn := jacobiWeight_nonneg γ δ (Ioo_subset_Icc_self ⟨by linarith [hx.1], hxb⟩)
      have h1x_le : (1 + x) ^ δ ≤ Cpos := by
        dsimp [Cpos]; rcases le_or_gt 0 δ with hδ0 | hδ0
        · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hxb]) hδ0).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) hδ0.le).trans
            (le_max_left _ _)
      have hw_le : jacobiWeight γ δ x ≤ Cpos * (1 - x) ^ γ := by
        rw [jacobiWeight_def, mul_comm]
        exact mul_le_mul_of_nonneg_right h1x_le (Real.rpow_nonneg (sub_nonneg.mpr hxb.le) _)
      rw [abs_mul, abs_of_nonneg hw_nn, ← hL_row x hx]
      exact (mul_le_mul hgx hw_le hw_nn (intervalIntegral.integral_nonneg hx.1.le
        fun _ _ ↦ abs_nonneg _)).trans_eq (by ring)
    have hint_rhs : IntegrableOn (fun s ↦ C * (1 - a) ^ (1 / 2 : ℝ) *
        |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)|) (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp ((hg'_a1.mono_set (by
        rw [uIcc_of_le hb.1.le, uIcc_of_le ha1.le]; exact Icc_subset_Icc le_rfl hb.2.le)).const_mul
        (C * (1 - a) ^ (1 / 2 : ℝ)))
    have hR_le : ∫ s in Ioc a b, ∫ x in Ioc a b, K x s ≤
        ∫ s in Ioc a b, C * (1 - a) ^ (1 / 2 : ℝ) *
          |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| := by
      refine setIntegral_mono_on h_prod.integral_prod_right hint_rhs measurableSet_Ioc fun s hs ↦ ?_
      rw [hR_col s hs]
      have hs11 : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans_lt hb.2⟩
      have h1s : 0 < 1 - s := sub_pos.mpr hs11.2
      have hpow_int : ∫ x in s..b, (Cpos * (1 - x) ^ γ) ≤ Cpos / (γ + 1) * (1 - s) ^ (γ + 1) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ γ) 1,
          _root_.integral_rpow (Or.inl hγ)]
        have hbb := Real.rpow_nonneg (sub_nonneg.mpr hb.2.le) (γ + 1)
        have hcoef := div_nonneg hCpos.le hγ1_pos.le
        rw [show Cpos * (((1 - s) ^ (γ + 1) - (1 - b) ^ (γ + 1)) / (γ + 1)) =
          Cpos / (γ + 1) * ((1 - s) ^ (γ + 1) - (1 - b) ^ (γ + 1)) by ring]; nlinarith
      have h1s_half : (1 - s) ^ (γ + 1) ≤ (1 - a) ^ (1 / 2 : ℝ) * (1 - s) ^ (γ + 1 / 2) := by
        rw [show (1 - s) ^ (γ + 1) = (1 - s) ^ (1 / 2 : ℝ) * (1 - s) ^ (γ + 1 / 2) by
          rw [← Real.rpow_add h1s]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1s.le (by linarith [hs.1])
          (by norm_num)) (Real.rpow_nonneg h1s.le _)
      have hcpos_le : cpos ≤ (1 + s) ^ (δ + 1 / 2) := by
        dsimp [cpos]; rcases le_or_gt 0 (δ + 1 / 2) with hδ0 | hδ0
        · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [hs.1]) hδ0)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) (by linarith [hs11.2]) hδ0.le)
      have hphi_w' : (1 - s) ^ (γ + 1 / 2) ≤ cpos⁻¹ * (jacobiPhi s * jacobiWeight γ δ s) := by
        rw [← Real.rpow_one (jacobiPhi s), jacobiPhi_rpow_mul_jacobiWeight γ δ 1 hs11,
          jacobiWeight_def]
        exact (le_inv_mul_iff₀ hcpos).mpr (by
          rw [mul_comm cpos]; exact mul_le_mul_of_nonneg_left hcpos_le (Real.rpow_nonneg h1s.le _))
      have hw_pos := mul_pos (jacobiPhi_pos hs11) (jacobiWeight_pos γ δ hs11)
      calc |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ)
          ≤ |deriv g s| * (Cpos / (γ + 1) * (1 - s) ^ (γ + 1)) :=
            mul_le_mul_of_nonneg_left hpow_int (abs_nonneg _)
        _ ≤ |deriv g s| * (Cpos / (γ + 1) *
              ((1 - a) ^ (1 / 2 : ℝ) * (cpos⁻¹ * (jacobiPhi s * jacobiWeight γ δ s)))) := by
            gcongr; exact h1s_half.trans (mul_le_mul_of_nonneg_left hphi_w'
              (Real.rpow_nonneg (sub_nonneg.mpr ha1.le) _))
        _ = C * (1 - a) ^ (1 / 2 : ℝ) * |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| := by
            rw [abs_mul, abs_of_pos hw_pos]; dsimp [C]; ring
    have hsub := intervalIntegral.integral_mono_interval le_rfl hb.1.le hb.2.le
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hg'_a1
    rw [integral_const_mul] at hR_le
    rw [intervalIntegral.integral_of_le hb.1.le] at hsub
    exact (hmain.trans_eq (integral_integral_swap h_prod)).trans (hR_le.trans
      (mul_le_mul_of_nonneg_left hsub
        (mul_nonneg hC_nn (Real.rpow_nonneg (sub_nonneg.mpr ha1.le) _))))
  have hcont_prim : ContinuousOn (fun b : ℝ ↦ ∫ x in a..b, |(g x - g a) * jacobiWeight γ δ x|)
      (Icc a 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hsub_int
      (by rw [uIcc_of_le ha1.le]; exact left_mem_Icc.mpr ha1.le)
    rwa [uIcc_of_le ha1.le] at h1
  have hmem_nhds : Ioo a 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by rw [mem_Ioi]; exact ha1)))
      self_mem_nhdsWithin
  exact le_of_tendsto ((hcont_prim 1 ⟨ha1.le, le_rfl⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hmem_nhds fun t ht ↦
      ⟨ht.1.le, ht.2.le⟩)))) (eventually_of_mem hmem_nhds h_unif)

private lemma hardy_symm_tail {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) {h : ℝ → ℝ} (hhAC : ACOnOpenUnitInterval h)
    (hh' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h)) :
    (∫ x in (-1 : ℝ)..(-a), |(h x - h (-a)) * jacobiWeight α β x|) +
      (∫ x in a..1, |(h x - h a) * jacobiWeight α β x|) ≤
      max (max 1 ((2 : ℝ) ^ β) / (α + 1) * (min 1 ((2 : ℝ) ^ (β + 1 / 2)))⁻¹)
          (max 1 ((2 : ℝ) ^ α) / (β + 1) * (min 1 ((2 : ℝ) ^ (α + 1 / 2)))⁻¹) *
        (1 - a) ^ (1 / 2 : ℝ) *
        ((∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)|) +
          ∫ s in a..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)|) := by
  set C_R : ℝ := max 1 ((2 : ℝ) ^ β) / (α + 1) * (min 1 ((2 : ℝ) ^ (β + 1 / 2)))⁻¹
  set C_L : ℝ := max 1 ((2 : ℝ) ^ α) / (β + 1) * (min 1 ((2 : ℝ) ^ (α + 1 / 2)))⁻¹
  have h_right := hardy_on_Ico_right hα hβ ha0 ha1 hhAC hh'
  have hjac : ∀ t : ℝ, jacobiWeight α β (-t) = jacobiWeight β α t := fun t ↦ by
    rw [jacobiWeight_def, jacobiWeight_def, show 1 - -t = 1 + t by ring,
      show 1 + -t = 1 - t by ring, mul_comm]
  have hae_diff : ∀ᵐ t : ℝ ∂volume, -t ∈ Ioo (-1 : ℝ) 1 → DifferentiableAt ℝ h (-t) := by
    have ha := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hhAC.ae_differentiableAt
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)
      ).quasiMeasurePreserving.tendsto_ae.eventually ha
  have hh_rev' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight β α t)
      (deriv (fun t ↦ h (-t))) := by
    have hh'_ii := (memWeightedL1_iff _ _).mp hh'
    have hneg_int : IntervalIntegrable
        (fun t ↦ -(deriv h (-t) * (jacobiPhi (-t) * jacobiWeight α β (-t)))) volume (-1) 1 := by
      simpa only [neg_neg, Pi.neg_def] using ((IntervalIntegrable.iff_comp_neg).mp hh'_ii).symm.neg
    rw [memWeightedL1_iff]; refine hneg_int.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num)]
    filter_upwards [hae_diff, ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 1)} = 0)]
      with t htd ht1 hm
    have hd := (htd ⟨by linarith [lt_of_le_of_ne hm.2 ht1], by linarith [hm.1]⟩).hasDerivAt.comp t
      (hasDerivAt_neg t)
    change _ = deriv (h ∘ Neg.neg) t * _
    rw [hd.deriv, jacobiPhi_neg, hjac]; ring
  have h_left_rev := hardy_on_Ico_right hβ hα ha0 ha1 hhAC.comp_neg hh_rev'
  have h_left_eq1 : ∫ x in a..1, |(h (-x) - h (-a)) * jacobiWeight β α x| =
      ∫ x in (-1 : ℝ)..(-a), |(h x - h (-a)) * jacobiWeight α β x| := by
    rw [← intervalIntegral.integral_comp_neg (a := a) (b := 1)
      (fun x ↦ |(h x - h (-a)) * jacobiWeight α β x|)]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [hjac]
  have h_left_eq2 : ∫ s in a..1, |deriv (fun t ↦ h (-t)) s * (jacobiPhi s * jacobiWeight β α s)| =
      ∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)| := by
    rw [← intervalIntegral.integral_comp_neg (a := a) (b := 1)
      (fun s ↦ |deriv h s * (jacobiPhi s * jacobiWeight α β s)|)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_diff, ae_iff.mpr (by simp : volume {s : ℝ | ¬ (s ≠ 1)} = 0)]
      with s htd hs1 hs
    rw [uIoc_of_le ha1.le] at hs
    have hd := (htd ⟨by linarith [lt_of_le_of_ne hs.2 hs1], by linarith [hs.1]⟩).hasDerivAt.comp s
      (hasDerivAt_neg s)
    change |deriv (h ∘ Neg.neg) s * _| = _
    rw [hd.deriv, jacobiPhi_neg, hjac, mul_neg, mul_one, neg_mul, abs_neg]
  rw [h_left_eq1, h_left_eq2] at h_left_rev
  have hIL : 0 ≤ ∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  have hIR : 0 ≤ ∫ s in a..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)| :=
    intervalIntegral.integral_nonneg ha1.le fun _ _ ↦ abs_nonneg _
  have hsq_nn : 0 ≤ (1 - a) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr ha1.le) _
  calc (∫ x in (-1 : ℝ)..(-a), |(h x - h (-a)) * jacobiWeight α β x|) +
        (∫ x in a..1, |(h x - h a) * jacobiWeight α β x|)
      ≤ C_L * (1 - a) ^ (1 / 2 : ℝ) *
          (∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)|) +
        C_R * (1 - a) ^ (1 / 2 : ℝ) *
          (∫ s in a..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)|) :=
        add_le_add h_left_rev h_right
    _ ≤ max C_R C_L * (1 - a) ^ (1 / 2 : ℝ) *
          (∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)|) +
        max C_R C_L * (1 - a) ^ (1 / 2 : ℝ) *
          (∫ s in a..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)|) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq_nn) hIL)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_nn) hIR)
    _ = _ := by ring

/-- **Weighted Hardy inequality** on `(-1, 1)`: for `-1 < α` and `-1 < β`, there exists `C > 0`
depending only on `α, β` such that every locally absolutely continuous function `h` on `(-1, 1)`
with `h 0 = 0` and `deriv h ∈ L¹(φ w^{α,β})` satisfies `h ∈ L¹(w^{α,β})` and
`weightedL1Norm (jacobiWeight α β) h ≤ C * weightedL1Norm (φ w^{α,β}) (deriv h)`. -/
theorem weightedL1Norm_le_of_acOnOpenUnitInterval_zero
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ {h : ℝ → ℝ}, ACOnOpenUnitInterval h → h 0 = 0 →
      MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) →
      MemWeightedL1 (jacobiWeight α β) h ∧
        weightedL1Norm (jacobiWeight α β) h ≤
          C * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
  set C_R : ℝ := max 1 ((2 : ℝ) ^ β) / (α + 1) * (min 1 ((2 : ℝ) ^ (β + 1 / 2)))⁻¹
  set C_L : ℝ := max 1 ((2 : ℝ) ^ α) / (β + 1) * (min 1 ((2 : ℝ) ^ (α + 1 / 2)))⁻¹
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  refine ⟨max C_R C_L, lt_max_of_lt_left (by positivity), fun {h} hhAC hh0 hh' ↦ ?_⟩
  have hh_mem := memWeightedL1_of_ac_deriv hα hβ hhAC hh'
  refine ⟨hh_mem, ?_⟩
  have htail := hardy_symm_tail hα hβ le_rfl one_pos hhAC hh'
  simp only [neg_zero, hh0, sub_zero, Real.one_rpow, mul_one] at htail
  have hsp1 := integral_split_symm hh_mem.intervalIntegrable_abs le_rfl zero_le_one
  have hsp2 := integral_split_symm hh'.intervalIntegrable_abs le_rfl zero_le_one
  simp only [neg_zero, intervalIntegral.integral_same, add_zero] at hsp1 hsp2
  simpa only [weightedL1Norm_def, hsp1, hsp2] using htail

/-! ### Section 2: General trigonometric change-of-variables and clamping -/

private lemma intervalIntegral_neg_one_one_eq_zero_pi' (g : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, g x = ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
    Real.continuous_cos.continuousOn (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
  simp only [Real.cos_zero, Real.cos_pi, Function.comp_apply, smul_eq_mul, neg_mul] at hsub
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  simpa [mul_comm] using (neg_inj.mp hsub).symm

private lemma ae_jacobiWeight_cos_mul_abs_sin_Ioo' (α β : ℝ) :
    (fun θ ↦ |jacobiWeight α β (Real.cos θ) * Real.sin θ|) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun θ ↦ 2 ^ (α + β + 1) * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun θ hθ ↦ ?_
  have h1 : 0 < |Real.sin (θ / 2)| := abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])).ne'
  have h2 : 0 < |Real.cos (θ / 2)| := abs_pos.mpr (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have hs : 1 - Real.cos θ = 2 * |Real.sin (θ / 2)| ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    rw [sq_abs]; linarith
  have hc : 1 + Real.cos θ = 2 * |Real.cos (θ / 2)| ^ 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    rw [sq_abs]; linarith
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
  have hw_nn : 0 ≤ (1 - Real.cos θ) ^ α * (1 + Real.cos θ) ^ β :=
    mul_nonneg (Real.rpow_nonneg (by rw [hs]; positivity) _)
      (Real.rpow_nonneg (by rw [hc]; positivity) _)
  rw [abs_mul, jacobiWeight_def, abs_of_nonneg hw_nn, hs, hc,
    Real.mul_rpow two_pos.le (sq_nonneg _), Real.mul_rpow two_pos.le (sq_nonneg _),
    ← Real.rpow_natCast |Real.sin (θ / 2)| 2, ← Real.rpow_natCast |Real.cos (θ / 2)| 2,
    ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le, hsin_eq, abs_mul, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num, jacobiTrigWeight_apply]
  have h2a : (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 = (2 : ℝ) ^ (α + β + 1) := by
    rw [show (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 = (2 : ℝ) ^ α * (2 : ℝ) ^ β * (2 : ℝ) ^ (1 : ℝ) by
      norm_num, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  have hsa : |Real.sin (θ / 2)| ^ ((2 : ℝ) * α) * |Real.sin (θ / 2)| =
      |Real.sin (θ / 2)| ^ (2 * α + 1) := by
    nth_rw 2 [← Real.rpow_one |Real.sin (θ / 2)|]; rw [← Real.rpow_add h1]
  have hca : |Real.cos (θ / 2)| ^ ((2 : ℝ) * β) * |Real.cos (θ / 2)| =
      |Real.cos (θ / 2)| ^ (2 * β + 1) := by
    nth_rw 2 [← Real.rpow_one |Real.cos (θ / 2)|]; rw [← Real.rpow_add h2]
  calc (2 : ℝ) ^ α * |Real.sin (θ / 2)| ^ ((2 : ℝ) * α) *
        ((2 : ℝ) ^ β * |Real.cos (θ / 2)| ^ ((2 : ℝ) * β)) *
        (2 * |Real.sin (θ / 2)| * |Real.cos (θ / 2)|)
      = ((2 : ℝ) ^ α * (2 : ℝ) ^ β * 2) *
          (|Real.sin (θ / 2)| ^ ((2 : ℝ) * α) * |Real.sin (θ / 2)|) *
          (|Real.cos (θ / 2)| ^ ((2 : ℝ) * β) * |Real.cos (θ / 2)|) := by ring
    _ = _ := by rw [h2a, hsa, hca, mul_assoc]

/-- Trigonometric change-of-variables identity for any `F ∈ L¹(w^{α,β})`. -/
theorem weightedL1Norm_jacobiWeight_eq_integral_trig_of_memWeightedL1 {α β : ℝ}
    {F : ℝ → ℝ} (hF : MemWeightedL1 (jacobiWeight α β) F) :
    IntervalIntegrable (fun θ ↦ |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ)
      volume (-Real.pi) Real.pi ∧
    weightedL1Norm (jacobiWeight α β) F =
      2 ^ (α + β) * ∫ θ in (-Real.pi)..Real.pi,
        |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  have htrig_int : IntervalIntegrable
      (fun θ ↦ (-Real.sin θ) • |F (Real.cos θ) * jacobiWeight α β (Real.cos θ)|)
      volume 0 Real.pi := by
    refine (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos (a := (0 : ℝ))
      (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := fun x ↦ |F x * jacobiWeight α β x|) Real.continuous_cos.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
        rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)).mpr ?_
    simpa only [Real.cos_zero, Real.cos_pi] using hF.intervalIntegrable_abs.symm
  have h0_int : IntervalIntegrable
      (fun θ ↦ |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ)
      volume 0 Real.pi := by
    have htrig_abs : IntervalIntegrable (fun θ ↦ 2 ^ (α + β + 1) *
        (|F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ)) volume 0 Real.pi := by
      refine htrig_int.abs.congr_ae ?_
      rw [EventuallyEq, uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ae_restrict_iff' measurableSet_Ioo]
      have hae := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
        (ae_jacobiWeight_cos_mul_abs_sin_Ioo' α β)
      refine hae.mono fun θ hθ_eq hθ_mem ↦ ?_
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1.le hθ_mem.2.le
      have hθ' := hθ_eq hθ_mem
      dsimp only at hθ'
      rw [smul_eq_mul, abs_mul, abs_neg, abs_abs, abs_of_nonneg hsn, abs_mul,
        show Real.sin θ * (|F (Real.cos θ)| * |jacobiWeight α β (Real.cos θ)|) =
          |F (Real.cos θ)| * |jacobiWeight α β (Real.cos θ) * Real.sin θ| by
          rw [abs_mul, abs_of_nonneg hsn]; ring, hθ']; ring
    exact (htrig_abs.const_mul (2 ^ (α + β + 1))⁻¹).congr fun θ _ ↦ by
      rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos two_pos _).ne']
  have heven : ∀ θ : ℝ,
      |F (Real.cos (-θ))| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) (-θ) =
        |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := fun θ ↦ by
    rw [Real.cos_neg, jacobiTrigWeight_neg]
  have heven' : (fun x ↦ |F (Real.cos (-x))| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) (-x)) =
      fun x ↦ |F (Real.cos x)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) x := _root_.funext heven
  have hneg_int : IntervalIntegrable
      (fun θ ↦ |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ)
      volume (-Real.pi) 0 := by
    simpa only [neg_zero, heven'] using ((IntervalIntegrable.iff_comp_neg).mp h0_int).symm
  have hleft_eq :
      ∫ θ in (-Real.pi)..0, |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ =
        ∫ θ in (0 : ℝ)..Real.pi, |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
    simpa only [neg_zero, heven] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ))
      (b := Real.pi) fun θ ↦ |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ).symm
  refine ⟨hneg_int.trans h0_int, ?_⟩
  rw [weightedL1Norm_def, intervalIntegral_neg_one_one_eq_zero_pi',
    ← intervalIntegral.integral_add_adjacent_intervals hneg_int h0_int, hleft_eq,
    ← two_mul (∫ θ in (0 : ℝ)..Real.pi,
      |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ)]
  have h0pi_eq : ∫ θ in (0 : ℝ)..Real.pi, |F (Real.cos θ) * jacobiWeight α β (Real.cos θ)| *
      Real.sin θ =
      2 ^ (α + β + 1) * ∫ θ in (0 : ℝ)..Real.pi,
        |F (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hae := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
      (ae_jacobiWeight_cos_mul_abs_sin_Ioo' α β)
    refine setIntegral_congr_ae measurableSet_Ioo (hae.mono fun θ hθ_eq hθ_mem ↦ ?_)
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1.le hθ_mem.2.le
    have hθ' := hθ_eq hθ_mem
    dsimp only at hθ'
    rw [abs_mul, mul_assoc, ← abs_of_nonneg hsn, ← abs_mul (jacobiWeight α β (Real.cos θ)),
      hθ']; ring
  have h2pow : (2 : ℝ) ^ (α + β + 1) = 2 ^ (α + β) * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  rw [h0pi_eq, h2pow, mul_assoc]

/-- Trigonometric change-of-variables identity for any `G ∈ L¹(φ w^{α,β})`. -/
theorem weightedL1Norm_jacobiPhi_mul_jacobiWeight_eq_integral_trig_of_memWeightedL1 {α β : ℝ}
    {G : ℝ → ℝ} (hG : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) G) :
    IntervalIntegrable
      (fun θ ↦ |G (Real.cos θ) * Real.sin θ| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ)
      volume (-Real.pi) Real.pi ∧
    weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) G =
      2 ^ (α + β) * ∫ θ in (-Real.pi)..Real.pi,
        |G (Real.cos θ) * Real.sin θ| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  have hF : MemWeightedL1 (jacobiWeight α β) (fun t ↦ G t * jacobiPhi t) := by
    rw [memWeightedL1_iff]; exact ((memWeightedL1_iff _ _).mp hG).congr fun t _ ↦ by ring
  obtain ⟨hint, heq⟩ := weightedL1Norm_jacobiWeight_eq_integral_trig_of_memWeightedL1 hF
  have h_con : ∀ θ : ℝ, |G (Real.cos θ) * jacobiPhi (Real.cos θ)| =
      |G (Real.cos θ) * Real.sin θ| := fun θ ↦ by
    rw [jacobiPhi_cos, abs_mul, abs_abs, ← abs_mul]
  refine ⟨hint.congr fun θ _ ↦ by rw [h_con θ], ?_⟩
  have hnorm_eq : weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) G =
      weightedL1Norm (jacobiWeight α β) (fun t ↦ G t * jacobiPhi t) := by
    simp only [weightedL1Norm_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_assoc]
  rw [hnorm_eq, heq]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [h_con θ]

/-- Clamping map onto `[-1 + δ, 1 - δ]`. -/
def clampUnit (δ t : ℝ) : ℝ := max (-1 + δ) (min (1 - δ) t)

/-- Definitional unfolding of `Polynomial.clampUnit`. -/
theorem clampUnit_def (δ : ℝ) : clampUnit δ = fun t ↦ max (-1 + δ) (min (1 - δ) t) := rfl

/-- Pointwise evaluation formula for `Polynomial.clampUnit`. -/
@[simp, grind =] theorem clampUnit_apply (δ t : ℝ) :
    clampUnit δ t = max (-1 + δ) (min (1 - δ) t) := rfl

/-- Range containment `clampUnit δ t ∈ [-1 + δ, 1 - δ]` for `δ ≤ 1`. -/
theorem clampUnit_mem_Icc {δ t : ℝ} (hδ : δ ≤ 1) :
    clampUnit δ t ∈ Icc (-1 + δ) (1 - δ) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma integral_indicator_Ioo_deriv {h : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval h)
    {c d : ℝ} (hc : -1 < c) (hcd : c < d) (hd : d < 1) :
    IntervalIntegrable ((Ioo c d).indicator (deriv h)) volume (-1) 1 ∧
    ∀ a b : ℝ, a ≤ b →
      ∫ t in a..b, (Ioo c d).indicator (deriv h) t =
        h (max c (min d b)) - h (max c (min d a)) := by
  have hint_ind : Integrable ((Ioo c d).indicator (deriv h)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp
      (hgAC.intervalIntegrable_deriv hc hcd.le hd)).mono_set Ioo_subset_Ioc_self
  refine ⟨hint_ind.intervalIntegrable, fun a b hab ↦ ?_⟩
  by_cases hnon : min b d ≤ max a c
  · have hemp : Ioc a b ∩ Ioo c d = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hta, htb⟩, ⟨htc, htd⟩⟩
      rcases min_le_iff.mp hnon with h | h <;> rcases le_max_iff.mp h with h' | h' <;> linarith
    have heq : max c (min d b) = max c (min d a) := by
      rcases eq_or_lt_of_le hab with rfl | _
      · rfl
      · rcases le_or_gt b c with hbc | hbc
        · rw [max_eq_left ((min_le_right _ _).trans hbc),
            max_eq_left ((min_le_right _ _).trans (hab.trans hbc))]
        · have hda : d ≤ a := by
            rcases min_le_iff.mp hnon with hb_le | hd_le
            · rcases le_max_iff.mp hb_le with hba | hbc' <;> exfalso <;> linarith
            · rcases le_max_iff.mp hd_le with hda' | hdc
              · exact hda'
              · exfalso; linarith
          rw [min_eq_left (hda.trans hab), min_eq_left hda]
    rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioo, hemp,
      setIntegral_empty, heq, sub_self]
  · push Not at hnon
    set a' : ℝ := max a c; set b' : ℝ := min b d
    have ha'_eq : max c (min d a) = a' := by
      rw [min_eq_right (by linarith [le_max_left a c, min_le_right b d] : a ≤ d), max_comm]
    have hb'_eq : max c (min d b) = b' := by
      rw [min_comm, max_eq_right (le_min (by linarith [le_max_right a c, min_le_left b d]) hcd.le)]
    have hint_sub : Ioc a b ∩ Ioo c d =ᵐ[volume] Ioc a' b' := by
      have h1 : Ioo a' b' ⊆ Ioc a b ∩ Ioo c d := fun t ht ↦
        ⟨⟨(le_max_left a c).trans_lt ht.1, ht.2.le.trans (min_le_left b d)⟩,
         ⟨(le_max_right a c).trans_lt ht.1, ht.2.trans_le (min_le_right b d)⟩⟩
      have h2 : Ioc a b ∩ Ioo c d ⊆ Ioc a' b' := fun t ⟨⟨hta, htb⟩, ⟨htc, htd⟩⟩ ↦
        ⟨max_lt hta htc, le_min htb htd.le⟩
      have hnull : volume (Ioc a' b' \ (Ioc a b ∩ Ioo c d)) = 0 :=
        measure_mono_null (sdiff_subset_sdiff_right h1) (by
          rw [show Ioc a' b' \ Ioo a' b' = {b'} from by
            ext t; simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_singleton_iff]
            exact ⟨fun ⟨⟨_, htb⟩, hnot⟩ ↦ by_contra fun hne ↦
              hnot ⟨‹_›, lt_of_le_of_ne htb hne⟩, fun h ↦ by subst h; exact ⟨⟨hnon, le_rfl⟩,
              fun h' ↦ h'.2.ne rfl⟩⟩]; simp)
      exact ae_eq_set.mpr ⟨measure_mono_null (sdiff_subset_sdiff_left h2) (by simp), hnull⟩
    rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioo,
      setIntegral_congr_set hint_sub, ← intervalIntegral.integral_of_le hnon.le, ha'_eq, hb'_eq]
    exact hgAC.integral_deriv_eq_sub (hc.trans_le (le_max_right _ _)) hnon.le
      ((min_le_right _ _).trans_lt hd)

/-- Trigonometric primitive, absolute continuity, support, and weighted $L^1$ norm bound for the
clamped function `u ↦ h (clampUnit δ (Real.cos u))`. -/
theorem clampedCos_primitive_and_norm {α β : ℝ} {h : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval h)
    (hh' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    let H : ℝ → ℝ := fun u ↦ h (clampUnit δ (Real.cos u))
    let D : ℝ → ℝ := fun u ↦ -(Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos u) * Real.sin u
    Continuous H ∧ (∀ u, H (-u) = H u) ∧ Function.Periodic H (2 * Real.pi) ∧
    (∀ u, D (-u) = -D u) ∧ Function.Periodic D (2 * Real.pi) ∧
    (∀ a b : ℝ, IntervalIntegrable D volume a b) ∧
    (∀ y : ℝ, H y - H 0 = ∫ u in (0 : ℝ)..y, D u) ∧
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval H a b) ∧
    (∀ u : ℝ, D u ≠ 0 → Real.cos u ∈ Ioo (-1 + δ) (1 - δ)) ∧
    2 ^ (α + β) * ∫ u in (-Real.pi)..Real.pi,
      |D u| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) u ≤
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
  intro H D
  have hcont_H : Continuous H :=
    (hgAC.continuousOn.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_continuous
      ((continuous_const.max (continuous_const.min continuous_id)).comp Real.continuous_cos)
      fun u ↦ clampUnit_mem_Icc (by linarith)
  have hH_even : ∀ u, H (-u) = H u := fun u ↦ by simp [H, Real.cos_neg]
  have hH_per : Function.Periodic H (2 * Real.pi) := fun u ↦ by simp [H, Real.cos_add_two_pi]
  have hD_odd : ∀ u, D (-u) = -D u := fun u ↦ by dsimp [D]; rw [Real.cos_neg, Real.sin_neg]; ring
  have hD_per : Function.Periodic D (2 * Real.pi) := fun u ↦ by
    dsimp [D]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨hint_ind, hint_val⟩ := integral_indicator_Ioo_deriv hgAC
    (by linarith : -1 < -1 + δ) (by linarith : -1 + δ < 1 - δ) (by linarith : 1 - δ < 1)
  have hD_int_0pi : IntervalIntegrable D volume 0 Real.pi := by
    have hsm := (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos (a := (0 : ℝ))
      (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := (Ioo (-1 + δ) (1 - δ)).indicator (deriv h)) Real.continuous_cos.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
        rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)).mpr
      (by simpa only [Real.cos_zero, Real.cos_pi] using hint_ind.symm)
    exact hsm.congr fun x _ ↦ by dsimp [D]; ring
  have hD_int_neg : IntervalIntegrable D volume (-Real.pi) 0 := by
    have h1 :=
      ((IntervalIntegrable.iff_comp_neg (f := D) (a := 0) (b := Real.pi)).mp hD_int_0pi).neg.symm
    rw [neg_zero] at h1
    exact h1.congr fun u _ ↦ by change -D (-u) = D u; rw [hD_odd, neg_neg]
  have hD_int_all : ∀ a b : ℝ, IntervalIntegrable D volume a b :=
    hD_per.intervalIntegrable Real.two_pi_pos.ne' (by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; exact hD_int_neg.trans hD_int_0pi)
  have hftc_0pi : ∀ y ∈ Icc (0 : ℝ) Real.pi, H y - H 0 = ∫ u in (0 : ℝ)..y, D u := fun y hy ↦ by
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (a := (0 : ℝ)) (b := y) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := (Ioo (-1 + δ) (1 - δ)).indicator (deriv h)) Real.continuous_cos.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
        rw [min_eq_left hy.1, max_eq_right hy.1] at hθ
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.le.trans hy.2))
    simp only [Real.cos_zero, Function.comp_apply, smul_eq_mul, neg_mul] at hsub
    rw [show ∫ u in (0 : ℝ)..y, D u = ∫ x in (0 : ℝ)..y,
        -(Real.sin x * (Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos x)) from
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [D]; ring, hsub,
      intervalIntegral.integral_symm (Real.cos y) 1, hint_val (Real.cos y) 1 (Real.cos_le_one y)]
    simp [H, clampUnit, Real.cos_zero]
  have hftc_negpi_pi : ∀ y ∈ Icc (-Real.pi) Real.pi, H y - H 0 = ∫ u in (0 : ℝ)..y, D u :=
    fun y hy ↦ by
      rcases le_total 0 y with hy0 | hy0
      · exact hftc_0pi y ⟨hy0, hy.2⟩
      · have h1 := hftc_0pi (-y) ⟨by linarith, by linarith [hy.1]⟩
        have h2 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -y) D
        rw [neg_zero, neg_neg, intervalIntegral.integral_symm 0 y] at h2
        have hneg : ∫ x in (0 : ℝ)..(-y), D (-x) = -∫ x in (0 : ℝ)..(-y), D x := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun u _ ↦ hD_odd u
        rw [hH_even y] at h1; linarith
  have hper_zero : ∫ u in (-Real.pi)..Real.pi, D u = 0 := by
    have h1 := hftc_negpi_pi (-Real.pi) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have h2 := hftc_negpi_pi Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hper_eq : H (-Real.pi) = H Real.pi := by
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using (hH_per (-Real.pi)).symm
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hD_int_all (-Real.pi) 0)
      (hD_int_all 0 Real.pi)
    have hsym := intervalIntegral.integral_symm (-Real.pi) 0 (f := D) (μ := volume)
    linarith
  have hftc_all : ∀ y : ℝ, H y - H 0 = ∫ u in (0 : ℝ)..y, D u := fun y ↦ by
    set k : ℤ := ⌊(y + Real.pi) / (2 * Real.pi)⌋
    set y₀ : ℝ := y - (k : ℝ) * (2 * Real.pi)
    have hy₀_mem : y₀ ∈ Icc (-Real.pi) Real.pi := by
      have hk1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((y + Real.pi) / (2 * Real.pi)))
      have hk2 := (div_lt_iff₀ Real.two_pi_pos).mp
        (Int.lt_floor_add_one ((y + Real.pi) / (2 * Real.pi)))
      exact ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
    have hHy : H y = H y₀ := (hH_per.sub_int_mul_eq k (x := y)).symm
    have h_int_shift : ∫ u in (0 : ℝ)..y, D u = ∫ u in (0 : ℝ)..y₀, D u := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (hD_int_all 0 y₀)
        (hD_int_all y₀ y)).symm
      have hlen : ∫ u in y₀..y, D u = 0 := by
        have hy_eq : y = y₀ + k • (2 * Real.pi) := by dsimp [y₀]; rw [zsmul_eq_mul]; ring
        rw [hy_eq, hD_per.intervalIntegral_add_zsmul_eq k y₀ hD_int_all]
        have hp := hD_per.intervalIntegral_add_eq y₀ (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
        rw [hp, hper_zero, smul_zero]
      linarith
    rw [hHy, h_int_shift, hftc_negpi_pi y₀ hy₀_mem]
  have hH_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval H a b := fun a b ↦ by
    have h_eq : H = fun y ↦ H a + ∫ u in a..y, D u := by
      ext y; have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hD_int_all 0 a) (hD_int_all a y)
      linarith [hftc_all a, hftc_all y]
    rw [h_eq]
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simp
      ).comp_absolutelyContinuousOnInterval
      ((hD_int_all a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine ⟨hcont_H, hH_even, hH_per, hD_odd, hD_per, hD_int_all, hftc_all, hH_ac, ?_, ?_⟩
  · intro u hne; dsimp [D] at hne; by_contra hnot
    simp [Set.indicator_of_notMem hnot] at hne
  · let G : ℝ → ℝ := (Ioo (-1 + δ) (1 - δ)).indicator (deriv h)
    have hG_mem : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) G := by
      rw [memWeightedL1_iff, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have h1 : IntegrableOn (fun t ↦ deriv h t * (jacobiPhi t * jacobiWeight α β t))
          (Ioc (-1 : ℝ) 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
          ((memWeightedL1_iff _ _).mp hh')
      have hG_eq : (fun t ↦ G t * (jacobiPhi t * jacobiWeight α β t)) =
          (Ioo (-1 + δ) (1 - δ)).indicator
            (fun t ↦ deriv h t * (jacobiPhi t * jacobiWeight α β t)) := by
        ext t; simp [G, Set.indicator_mul_left]
      rw [hG_eq]
      exact h1.indicator measurableSet_Ioo
    have hG_trig :=
      (weightedL1Norm_jacobiPhi_mul_jacobiWeight_eq_integral_trig_of_memWeightedL1 hG_mem).2
    have hnorm_G : weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) G ≤
        weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
      rw [weightedL1Norm_def, weightedL1Norm_def]
      refine intervalIntegral.integral_mono_on (by norm_num) hG_mem.intervalIntegrable_abs
        hh'.intervalIntegrable_abs fun t _ ↦ ?_
      dsimp [G]; by_cases ht : t ∈ Ioo (-1 + δ) (1 - δ)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, zero_mul, abs_zero]; exact abs_nonneg _
    calc 2 ^ (α + β) * ∫ u in (-Real.pi)..Real.pi,
          |D u| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) u
        = 2 ^ (α + β) * ∫ u in (-Real.pi)..Real.pi,
            |G (Real.cos u) * Real.sin u| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) u := by
          congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by
            dsimp [D, G]; rw [neg_mul, abs_neg]
      _ = weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) G := hG_trig.symm
      _ ≤ weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := hnorm_G

/-- Weighted $L^1(w^{\alpha,\beta})$ clamping tail estimate: for `h ∈ W_1^1(w^{α,β})` and
`0 < δ ≤ 1 / 4`, `‖h - h ∘ clampUnit δ‖_{L¹(w^{α,β})} ≤ C(α, β) * √δ * ‖h'‖_{L¹(φ w^{α,β})}`. -/
theorem clamped_tail_bound {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {h : ℝ → ℝ} (hh_sob : MemWeightedSobolev (jacobiWeight α β) 1 1 h) :
    let h_cl : ℝ → ℝ := fun t ↦ h (clampUnit δ t)
    MemWeightedL1 (jacobiWeight α β) h_cl ∧
    MemWeightedL1 (jacobiWeight α β) (fun t ↦ h t - h_cl t) ∧
    weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - h_cl t) ≤
      max (max 1 ((2 : ℝ) ^ β) / (α + 1) * (min 1 ((2 : ℝ) ^ (β + 1 / 2)))⁻¹)
          (max 1 ((2 : ℝ) ^ α) / (β + 1) * (min 1 ((2 : ℝ) ^ (α + 1 / 2)))⁻¹) *
        δ ^ (1 / 2 : ℝ) *
        weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
  intro h_cl
  rw [memWeightedSobolev_one_iff] at hh_sob
  rcases hh_sob with ⟨hh_Lp, hh_AC, hh'_Lp⟩
  have hh_L1 : MemWeightedL1 (jacobiWeight α β) h :=
    (memWeightedL1_iff_memWeightedLp_one _ _).mpr hh_Lp
  have hh' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) :=
    (memWeightedL1_iff_memWeightedLp_one _ _).mpr hh'_Lp
  have hcl_mem : MemWeightedL1 (jacobiWeight α β) h_cl :=
    memWeightedL1_jacobiWeight_of_continuousOn hα hβ
      ((hh_AC.continuousOn.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun t ↦ clampUnit_mem_Icc (by linarith)).continuousOn
  have hsub_mem : MemWeightedL1 (jacobiWeight α β) (fun t ↦ h t - h_cl t) := hh_L1.sub hcl_mem
  refine ⟨hcl_mem, hsub_mem, ?_⟩
  set C := max (max 1 ((2 : ℝ) ^ β) / (α + 1) * (min 1 ((2 : ℝ) ^ (β + 1 / 2)))⁻¹)
               (max 1 ((2 : ℝ) ^ α) / (β + 1) * (min 1 ((2 : ℝ) ^ (α + 1 / 2)))⁻¹)
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hC_nn : 0 ≤ C := by positivity
  have htail := hardy_symm_tail hα hβ (a := 1 - δ) (by linarith) (by linarith) hh_AC hh'
  rw [show 1 - (1 - δ) = δ by ring, show -(1 - δ) = -1 + δ by ring] at htail
  have h_left_eq : ∫ x in (-1 : ℝ)..(-1 + δ), |(h x - h (-1 + δ)) * jacobiWeight α β x| =
      ∫ x in (-1 : ℝ)..(-1 + δ), |(h x - h_cl x) * jacobiWeight α β x| := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le (by linarith : -1 ≤ -1 + δ)]
    exact Eventually.of_forall fun x hx ↦ by
      simp [h_cl, clampUnit, max_eq_left (min_le_of_right_le hx.2)]
  have h_right_eq : ∫ x in (1 - δ)..1, |(h x - h (1 - δ)) * jacobiWeight α β x| =
      ∫ x in (1 - δ)..1, |(h x - h_cl x) * jacobiWeight α β x| := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le (by linarith : 1 - δ ≤ 1)]
    exact Eventually.of_forall fun x hx ↦ by
      simp [h_cl, clampUnit, min_eq_left hx.1.le, max_eq_right (by linarith : -1 + δ ≤ 1 - δ)]
  have h_mid : ∫ x in (-1 + δ)..(1 - δ), |(h x - h_cl x) * jacobiWeight α β x| = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
      rw [uIoc_of_le (by linarith : -1 + δ ≤ 1 - δ)]
      exact Eventually.of_forall fun x hx ↦ by
        simp [h_cl, clampUnit, min_eq_right hx.2, max_eq_right hx.1.le]),
      intervalIntegral.integral_zero]
  have h_split1 := integral_split_symm hsub_mem.intervalIntegrable_abs (a := 1 - δ) (by linarith)
    (by linarith)
  have h_split2 := integral_split_symm hh'.intervalIntegrable_abs (a := 1 - δ) (by linarith)
    (by linarith)
  rw [show -(1 - δ) = -1 + δ by ring] at h_split1 h_split2
  have hIM : 0 ≤ ∫ s in (-1 + δ)..(1 - δ), |deriv h s * (jacobiPhi s * jacobiWeight α β s)| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  rw [weightedL1Norm_def, h_split1, h_mid, add_zero, ← h_left_eq, ← h_right_eq]
  refine htail.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_nn (Real.rpow_nonneg hδ0.le _)))
  rw [weightedL1Norm_def, h_split2]; linarith

/-! ### Non-degenerate concrete witness -/

/-- Non-degenerate concrete witness of the weighted Hardy hypothesis and inequality at
`α = 0, β = 0`, `h(t) = t`. -/
theorem weightedL1Norm_le_of_acOnOpenUnitInterval_zero_witness_id :
    let h : ℝ → ℝ := fun t ↦ t
    ACOnOpenUnitInterval h ∧ h 0 = 0 ∧
      MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv h) ∧
      weightedL1Norm (jacobiWeight 0 0) h = 1 ∧
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv h) = Real.pi / 2 := by
  intro h
  have hw_zero : ∀ t : ℝ, jacobiWeight 0 0 t = 1 := fun t ↦ by simp [jacobiWeight_def]
  have hAC : ACOnOpenUnitInterval h :=
    ContDiffOn.acOnOpenUnitInterval (contDiffOn_id : ContDiffOn ℝ 1 h (Ioo (-1 : ℝ) 1))
  have hderiv : deriv h = fun _ ↦ (1 : ℝ) := by ext t; simp [h]
  have hmem : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv h) := by
    rw [hderiv, memWeightedL1_iff]
    have hw_cont : Continuous (jacobiWeight 0 0) := by
      rw [show jacobiWeight 0 0 = fun _ ↦ (1 : ℝ) from _root_.funext hw_zero]
      exact continuous_const
    exact (continuous_const.mul (continuous_jacobiPhi.mul hw_cont)).intervalIntegrable (-1) 1
  have hn1 : weightedL1Norm (jacobiWeight 0 0) h = 1 := by
    rw [weightedL1Norm_def]
    have heq : ∫ t in (-1 : ℝ)..1, |h t * jacobiWeight 0 0 t| = ∫ t in (-1 : ℝ)..1, |t| := by
      refine intervalIntegral.integral_congr fun t _ ↦ by simp [h, hw_zero]
    rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-1) 0) (continuous_abs.intervalIntegrable 0 1)]
    have hL : ∫ t in (-1 : ℝ)..0, |t| = 1 / 2 := by
      have heq' : ∫ t in (-1 : ℝ)..0, |t| = ∫ t in (-1 : ℝ)..0, -t := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le (by norm_num)]
        exact Eventually.of_forall fun t ht ↦ abs_of_nonpos ht.2
      rw [heq', intervalIntegral.integral_neg, integral_id]; norm_num
    have hR : ∫ t in (0 : ℝ)..1, |t| = 1 / 2 := by
      have heq' : ∫ t in (0 : ℝ)..1, |t| = ∫ t in (0 : ℝ)..1, t := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le (by norm_num)]
        exact Eventually.of_forall fun t ht ↦ abs_of_nonneg ht.1.le
      rw [heq', integral_id]; norm_num
    linarith
  have hn2 : weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv h) = Real.pi / 2 := by
    rw [weightedL1Norm_def, hderiv]
    have heq : ∫ t in (-1 : ℝ)..1, |1 * (jacobiPhi t * jacobiWeight 0 0 t)| =
        ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ by
        rw [one_mul, hw_zero, mul_one, jacobiPhi_def, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [heq]
    have hsub := intervalIntegral_neg_one_one_eq_zero_pi' (fun t ↦ Real.sqrt (1 - t ^ 2))
    have hsin : ∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (1 - Real.cos θ ^ 2) * Real.sin θ =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le Real.pi_pos.le]
      refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2), sq]
    rw [hsub, hsin, integral_sin_sq]; simp
  exact ⟨hAC, rfl, hmem, hn1, hn2⟩

end Polynomial
end
