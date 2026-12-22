module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Hardy
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted $L^p([-1, 1])$ Hardy Inequality, Sobolev Derivative Embeddings, and Clamping

Establishes weighted $L^p([-1, 1])$ Hardy inequalities, weighted Sobolev derivative
embeddings, trigonometric $L^p$ change-of-variables identities, and interior clamping tail
estimates for Jacobi weights $w^{\alpha,\beta}(t) = (1 - t)^\alpha (1 + t)^\beta$ satisfying
$1 \le p$, $-1 < p\alpha$, and $-1 < p\beta$.

## Main declarations

* `Polynomial.memWeightedLp_of_ac_deriv`: weighted $L^p(w^{\gamma,\delta})$ integrability from
  `ACOnOpenUnitInterval g` and `deriv g ∈ L^p(φ w^{\gamma,\delta})`.
* `Polynomial.MemWeightedSobolev.memWeightedLp_iteratedDeriv_of_le`,
  `Polynomial.MemWeightedSobolev.deriv_lp`, `Polynomial.MemWeightedSobolev.deriv_jacobiWeight_lp`:
  intermediate derivative integrability and weighted Sobolev embeddings
  `W_{r+1}^p(w^{α,β}) → W_r^p(φ w^{α,β}) = W_r^p(w^{α+1/2, β+1/2})`.
* `Polynomial.weightedLpNorm_le_of_acOnOpenUnitInterval_zero`: weighted $L^p([-1, 1])$ Hardy
  inequality when `h 0 = 0`.
* `Polynomial.weightedLpNorm_jacobiWeight_rpow_eq_integral_trig`,
  `Polynomial.weightedLpNorm_jacobiPhi_mul_jacobiWeight_rpow_eq_integral_trig`,
  `Polynomial.clampedCos_primitive_and_lp_norm`, `Polynomial.clamped_tail_bound_lp`:
  trigonometric $L^p$ substitutions and $O(\delta^{1/2})$ interior clamping tail bounds.
* `Polynomial.weightedLpNorm_le_of_acOnOpenUnitInterval_zero_witness_l2`: concrete witness at
  `p = 2`, `α = β = 0`, `h(t) = t`.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* Z. Ditzian and V. Totik, *Moduli of Smoothness*, Springer, 1987.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Nat Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Weighted $L^p$ right-tail estimate and integrability on `(-1, 1)` -/

private lemma integral_split_symm_lp {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x in (-1 : ℝ)..1, f x =
      (∫ x in (-1 : ℝ)..(-a), f x) + (∫ x in (-a)..a, f x) + ∫ x in a..1, f x := by
  have hsub : ∀ {u v : ℝ}, -1 ≤ u → u ≤ v → v ≤ 1 → IntervalIntegrable f volume u v :=
    fun hu huv hv ↦ hf.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hu hv)
  have h1 := hsub le_rfl (by linarith : (-1 : ℝ) ≤ -a) (by linarith)
  have h2 := hsub (by linarith) (neg_le_self ha0) ha1
  have h3 := hsub (by linarith) ha1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma jacobiWeight_neg_swap (γ δ t : ℝ) :
    jacobiWeight γ δ (-t) = jacobiWeight δ γ t := by
  rw [jacobiWeight_def, jacobiWeight_def, show 1 - -t = 1 + t by ring,
    show 1 + -t = 1 - t by ring, mul_comm]

private lemma memWeightedLp_jacobiWeight_of_continuousOn {γ δ p : ℝ} (hp : 1 ≤ p)
    (hγ : -1 < p * γ) (hδ : -1 < p * δ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MemWeightedLp (jacobiWeight γ δ) p f := by
  have hp0 : 0 < p := by linarith
  have hm : AEStronglyMeasurable (fun t ↦ f t * jacobiWeight γ δ t)
      (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ((hf.mono Ioo_subset_Icc_self).mul (continuousOn_jacobiWeight γ δ)).aestronglyMeasurable
      measurableSet_Ioo
  refine ⟨hp, hm, ?_⟩
  have hcont_pow : ContinuousOn (fun t ↦ |f t| ^ p) (Icc (-1 : ℝ) 1) :=
    hf.abs.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hi := intervalIntegrable_jacobiWeight_mul hγ hδ hcont_pow
  refine hi.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num)]
  refine Eventually.of_forall fun t ht ↦ ?_
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  have hw_nn : 0 ≤ jacobiWeight γ δ t := jacobiWeight_nonneg γ δ (Ioc_subset_Icc_self ht)
  rw [abs_mul, abs_of_nonneg hw_nn, Real.mul_rpow (abs_nonneg _) hw_nn, jacobiWeight_def,
    Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _), ← Real.rpow_mul h1,
    ← Real.rpow_mul h2]
  rw [mul_comm γ p, mul_comm δ p]
  ring

private lemma add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow two_pos.le (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

private lemma memLp_of_integrableOn_rpow {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    {p : ℝ} (hp : 0 < p) (hm : AEStronglyMeasurable f (volume.restrict s))
    (hint : IntegrableOn (fun x ↦ |f x| ^ p) s volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict s) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le]
  have hf0 := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_def] at hf0
  have heq : ∫⁻ x in s, ‖|f x| ^ p‖ₑ = ∫⁻ x in s, ‖f x‖ₑ ^ p :=
    setLIntegral_congr_fun hs fun x _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.eNorm_eq_ofReal_abs]
  rwa [heq] at hf0

/-- Explicit weighted Hardy constant on `[0, 1)` for `1 ≤ p`, `-1 < p * γ`. -/
private def hardyRightConst (γ δ p : ℝ) : ℝ :=
  if p = 1 then
    max 1 ((2 : ℝ) ^ δ) / (γ + 1) * (min 1 ((2 : ℝ) ^ (δ + 1 / 2)))⁻¹
  else
    let Cpos : ℝ := max 1 ((2 : ℝ) ^ (p * δ))
    let cpos : ℝ := min 1 ((2 : ℝ) ^ (p * (δ + 1 / 2)))
    let K : ℝ := Cpos * (2 * (p - 1) / (p * γ + 1)) ^ (p - 1) * (2 / (p * γ + 1)) * cpos⁻¹
    K ^ (1 / p)

private lemma hardyRightConst_pos {γ δ p : ℝ} (hp : 1 ≤ p) (hγ : -1 < p * γ) :
    0 < hardyRightConst γ δ p := by
  dsimp [hardyRightConst]
  split_ifs with hp1
  · subst hp1
    have hγ' : 0 < γ + 1 := by linarith
    have h1 : 0 < max 1 ((2 : ℝ) ^ δ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : 0 < min 1 ((2 : ℝ) ^ (δ + 1 / 2)) := lt_min one_pos (by positivity)
    positivity
  · have hpm1 : 0 < p - 1 := sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm hp1))
    have hpγ : 0 < p * γ + 1 := by linarith
    have h1 : 0 < max 1 ((2 : ℝ) ^ (p * δ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : 0 < min 1 ((2 : ℝ) ^ (p * (δ + 1 / 2))) := lt_min one_pos (by positivity)
    exact Real.rpow_pos_of_pos (by positivity) _

/-- Uniform weighted $L^p$ tail estimate on `(a, b]` for `1 < p` and `0 ≤ a < b < 1`. -/
private lemma hardy_rpow_tail_Ioc_ab {γ δ p : ℝ} (hp : 1 < p) (hγ : -1 < p * γ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    {g : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) p (deriv g)) :
    ∫ x in a..b, |(g x - g a) * jacobiWeight γ δ x| ^ p ≤
      hardyRightConst γ δ p ^ p * (1 - a) ^ (p / 2) *
        ∫ s in a..1, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ^ p := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  have hpγ : 0 < p * γ + 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq0 : 0 < q := hpq.symm.pos
  set α₀ : ℝ := (1 - 1 / p) + (p * γ + 1) / (2 * p)
  have hα₀q_sub : α₀ * q - 1 = (p * γ + 1) / (2 * (p - 1)) := by
    dsimp [α₀, q]; field_simp [hp0.ne', hpm1.ne']; ring
  have hα₀q_gt : 1 < α₀ * q := by
    have : 0 < (p * γ + 1) / (2 * (p - 1)) := by positivity
    linarith
  have hα₀p_eq : α₀ * p = (p - 1) + (p * γ + 1) / 2 := by
    dsimp [α₀]; field_simp [hp0.ne']
  set Cpos : ℝ := max 1 ((2 : ℝ) ^ (p * δ))
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set cpos : ℝ := min 1 ((2 : ℝ) ^ (p * (δ + 1 / 2)))
  have hcpos : 0 < cpos := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  set M_q : ℝ := (2 * (p - 1) / (p * γ + 1)) ^ (p - 1)
  have hMq_nn : 0 ≤ M_q := by positivity
  set Kconst : ℝ := Cpos * M_q * (2 / (p * γ + 1)) * cpos⁻¹
  have hKconst_pos : 0 < Kconst := by positivity
  have hC_rpow : hardyRightConst γ δ p ^ p = Kconst := by
    have hne : p ≠ 1 := hp.ne'
    dsimp only [hardyRightConst]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    change (Kconst ^ (1 / p)) ^ p = Kconst
    rw [one_div]
    exact Real.rpow_inv_rpow hKconst_pos.le hp0.ne'
  rw [hC_rpow]
  have hg'_a1 : IntervalIntegrable
      (fun s ↦ |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ^ p) volume a 1 :=
    hg'.2.2.mono_set (by
      rw [uIcc_of_le (hab.trans hb1).le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hg'_ab : IntegrableOn
      (fun s ↦ |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ^ p) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (hg'_a1.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le (hab.trans hb1).le]
      exact Icc_subset_Icc le_rfl hb1.le))
  have hsub_Ioo : Icc a b ⊆ Ioo (-1 : ℝ) 1 :=
    fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt hb1⟩
  have hcont_w_inv : ContinuousOn (fun s ↦ (jacobiPhi s * jacobiWeight γ δ s)⁻¹) (Icc a b) :=
    ContinuousOn.inv₀
      (continuous_jacobiPhi.continuousOn.mul ((continuousOn_jacobiWeight γ δ).mono hsub_Ioo))
      fun s hs ↦ (mul_pos (jacobiPhi_pos (hsub_Ioo hs)) (jacobiWeight_pos γ δ (hsub_Ioo hs))).ne'
  have hmeas_dg : AEStronglyMeasurable (deriv g) (volume.restrict (Ioc a b)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (hgAC.intervalIntegrable_deriv (by linarith) hab.le hb1)).aestronglyMeasurable
  obtain ⟨M_inv, hM_inv⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_w_inv
  have hM_inv_nn : 0 ≤ M_inv := (norm_nonneg _).trans (hM_inv a (left_mem_Icc.mpr hab.le))
  have hdg_p_int : IntegrableOn (fun s ↦ |deriv g s| ^ p) (Ioc a b) volume := by
    refine (hg'_ab.const_mul (M_inv ^ p)).mono'
      ((hmeas_dg.norm.aemeasurable.pow_const p).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have hw_pos : 0 < jacobiPhi s * jacobiWeight γ δ s :=
      mul_pos (jacobiPhi_pos (hsub_Ioo hs_Icc)) (jacobiWeight_pos γ δ (hsub_Ioo hs_Icc))
    have hbd : (jacobiPhi s * jacobiWeight γ δ s)⁻¹ ≤ M_inv := by
      have h1 := hM_inv s hs_Icc
      rwa [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)] at h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hmul : |deriv g s| ≤ M_inv * |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| := by
      rw [abs_mul, abs_of_pos hw_pos, mul_comm |deriv g s|, ← mul_assoc]
      exact le_mul_of_one_le_left (abs_nonneg _)
        (by rw [← inv_mul_cancel₀ hw_pos.ne']; exact mul_le_mul_of_nonneg_right hbd hw_pos.le)
    exact (Real.rpow_le_rpow (abs_nonneg _) hmul hp0.le).trans_eq
      (Real.mul_rpow hM_inv_nn (abs_nonneg _))
  have hcont_1s_p : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (α₀ * p)) (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_pos.mpr (hs.2.trans_lt hb1)).ne'
  obtain ⟨M_s, hM_s⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_1s_p
  have hweighted_dg_int : IntegrableOn (fun s ↦ (1 - s) ^ (α₀ * p) * |deriv g s| ^ p)
      (Ioc a b) volume := by
    refine (hdg_p_int.const_mul M_s).mono'
      (((hcont_1s_p.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        hdg_p_int.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    have h1s_nn : 0 ≤ (1 - s) ^ (α₀ * p) :=
      Real.rpow_nonneg (sub_nonneg.mpr (hs.2.trans_lt hb1).le) _
    rw [Real.norm_of_nonneg (mul_nonneg h1s_nn (Real.rpow_nonneg (abs_nonneg _) _))]
    have hbd := hM_s s (Ioc_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_of_nonneg h1s_nn] at hbd
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (abs_nonneg _) _)
  -- Fubini kernel `K x s` on `(a, b] × (a, b]`
  set β_x : ℝ := (p * γ - 1) / 2
  have hβ_x_gt : -1 < β_x := by dsimp [β_x]; linarith
  have hβ_x_add : β_x + 1 = (p * γ + 1) / 2 := by dsimp [β_x]; ring
  have hcont_xpow : ContinuousOn (fun x : ℝ ↦ Cpos * M_q * (1 - x) ^ β_x) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun x hx ↦ Or.inl (sub_pos.mpr (hx.2.trans_lt hb1)).ne')
  have hint_xpow : IntegrableOn (fun x : ℝ ↦ Cpos * M_q * (1 - x) ^ β_x) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (hcont_xpow.intervalIntegrable_of_Icc hab.le)
  let K : ℝ → ℝ → ℝ := fun x s ↦
    if s ≤ x then (Cpos * M_q * (1 - x) ^ β_x) * ((1 - s) ^ (α₀ * p) * |deriv g s| ^ p) else 0
  have h_prod : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have hK : IntegrableOn (Function.uncurry K) (Ioc a b ×ˢ Ioc a b) volume := by
      have hK_eq : Function.uncurry K = Set.indicator {r : ℝ × ℝ | r.2 ≤ r.1}
          (fun r ↦ (Cpos * M_q * (1 - r.1) ^ β_x) *
            ((1 - r.2) ^ (α₀ * p) * |deriv g r.2| ^ p)) := by
        ext ⟨x, s⟩; simp [K, indicator]
      have hprod : IntegrableOn
          (fun r : ℝ × ℝ ↦ (Cpos * M_q * (1 - r.1) ^ β_x) *
            ((1 - r.2) ^ (α₀ * p) * |deriv g r.2| ^ p))
          (Ioc a b ×ˢ Ioc a b) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hint_xpow.mul_prod hweighted_dg_int
      rw [hK_eq]
      exact hprod.indicator (measurableSet_le measurable_snd measurable_fst)
    simpa [IntegrableOn, Measure.prod_restrict, ← Measure.volume_eq_prod] using hK
  have hL_row : ∀ x ∈ Ioc a b,
      (Cpos * M_q * (1 - x) ^ β_x) * ∫ s in Ioc a x, (1 - s) ^ (α₀ * p) * |deriv g s| ^ p =
        ∫ s in Ioc a b, K x s := fun x hx ↦ by
    rw [← integral_const_mul,
      show Ioc a x = Ioc a b ∩ Iic x from by
        ext s; exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩, fun ⟨⟨ha, _⟩, hx'⟩ ↦ ⟨ha, hx'⟩⟩,
      ← setIntegral_indicator measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [K, indicator]
  have hR_col : ∀ s ∈ Ioc a b,
      ∫ x in Ioc a b, K x s =
        ((1 - s) ^ (α₀ * p) * |deriv g s| ^ p) *
          ∫ x in s..b, (Cpos * M_q * (1 - x) ^ β_x) := fun s hs ↦ by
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
        (fun x ↦ (Cpos * M_q * (1 - x) ^ β_x) * ((1 - s) ^ (α₀ * p) * |deriv g s| ^ p)) x from
          setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp [K, indicator],
      setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset, integral_mul_const,
      mul_comm, intervalIntegral.integral_of_le hs.2]
  have hmain : ∫ x in a..b, |(g x - g a) * jacobiWeight γ δ x| ^ p ≤
      ∫ x in Ioc a b, ∫ s in Ioc a b, K x s := by
    have hcont_g : ContinuousOn (fun x ↦ |(g x - g a) * jacobiWeight γ δ x| ^ p) (Icc a b) :=
      ((((hgAC.continuousOn.mono hsub_Ioo).sub continuousOn_const).mul
        ((continuousOn_jacobiWeight γ δ).mono hsub_Ioo)).abs).rpow_const fun _ _ ↦ Or.inr hp0.le
    have hint_g : IntegrableOn (fun x ↦ |(g x - g a) * jacobiWeight γ δ x| ^ p) (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
        (hcont_g.intervalIntegrable_of_Icc hab.le)
    rw [intervalIntegral.integral_of_le hab.le]
    refine setIntegral_mono_on hint_g h_prod.integral_prod_left measurableSet_Ioc fun x hx ↦ ?_
    have hxb : x < 1 := hx.2.trans_lt hb1
    have h1x : 0 < 1 - x := sub_pos.mpr hxb
    have hsub_ax : Ioc a x ⊆ Ioc a b := Ioc_subset_Ioc_right hx.2
    let f1 : ℝ → ℝ := fun s ↦ (1 - s) ^ α₀ * deriv g s
    let f2 : ℝ → ℝ := fun s ↦ (1 - s) ^ (-α₀)
    have hf1_eq_pt : ∀ s ∈ Ioc a x, |f1 s| ^ p = (1 - s) ^ (α₀ * p) * |deriv g s| ^ p := by
      intro s hs
      have h1s : 0 < 1 - s := sub_pos.mpr ((hs.2.trans hx.2).trans_lt hb1)
      dsimp only [f1]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1s _),
        Real.mul_rpow (Real.rpow_nonneg h1s.le _) (abs_nonneg _), ← Real.rpow_mul h1s.le]
    have hf1_memLp : MemLp f1 (ENNReal.ofReal p) (volume.restrict (Ioc a x)) :=
      memLp_of_integrableOn_rpow measurableSet_Ioc hp0
        ((((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (sub_pos.mpr ((hs.2.trans hx.2).trans_lt hb1)).ne').aestronglyMeasurable
            measurableSet_Ioc).mul (hmeas_dg.mono_set hsub_ax))
        ((hweighted_dg_int.mono_set hsub_ax).congr_fun (fun s hs ↦ (hf1_eq_pt s hs).symm)
          measurableSet_Ioc)
    have hf2_cont : ContinuousOn f2 (Icc a x) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (sub_pos.mpr ((hs.2.trans hx.2).trans_lt hb1)).ne'
    have hf2_memLp : MemLp f2 (ENNReal.ofReal q) (volume.restrict (Ioc a x)) :=
      memLp_of_integrableOn_rpow measurableSet_Ioc hq0
        ((hf2_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mp
          ((hf2_cont.abs.rpow_const fun _ _ ↦ Or.inr hq0.le).intervalIntegrable_of_Icc hx.1.le))
    have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hf1_memLp hf2_memLp
    have hlhs_eq : ∫ s in a..x, |deriv g s| = ∫ s in Ioc a x, ‖f1 s‖ * ‖f2 s‖ := by
      rw [intervalIntegral.integral_of_le hx.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have h1s : 0 < 1 - s := sub_pos.mpr ((hs.2.trans hx.2).trans_lt hb1)
      dsimp only [f1, f2]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos h1s _), abs_of_pos (Real.rpow_pos_of_pos h1s _)]
      calc |deriv g s| = ((1 - s) ^ α₀ * (1 - s) ^ (-α₀)) * |deriv g s| := by
            rw [← Real.rpow_add h1s, add_neg_cancel, Real.rpow_zero, one_mul]
        _ = (1 - s) ^ α₀ * |deriv g s| * (1 - s) ^ (-α₀) := by ring
    have hf1_eq : ∫ s in Ioc a x, ‖f1 s‖ ^ p =
        ∫ s in Ioc a x, (1 - s) ^ (α₀ * p) * |deriv g s| ^ p :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [Real.norm_eq_abs, hf1_eq_pt s hs]
    have hf2_eq : ∫ s in Ioc a x, ‖f2 s‖ ^ q = ∫ s in a..x, (1 - s) ^ (-α₀ * q) := by
      rw [intervalIntegral.integral_of_le hx.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have h1s : 0 < 1 - s := sub_pos.mpr ((hs.2.trans hx.2).trans_lt hb1)
      dsimp only [f2]
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h1s _), ← Real.rpow_mul h1s.le]
    have hq_int_le : ∫ s in a..x, (1 - s) ^ (-α₀ * q) ≤
        (2 * (p - 1) / (p * γ + 1)) * (1 - x) ^ (1 - α₀ * q) := by
      have hne : -α₀ * q ≠ -1 := by linarith
      have h0_nmem : (0 : ℝ) ∉ uIcc (1 - x) (1 - a) := by
        rw [uIcc_of_le (by linarith [hx.1] : 1 - x ≤ 1 - a)]
        intro h0; linarith [h0.1]
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α₀ * q)) 1,
        _root_.integral_rpow (Or.inr ⟨hne, h0_nmem⟩)]
      have h1a_nn : 0 ≤ (1 - a) ^ (1 - α₀ * q) := Real.rpow_nonneg (by linarith [hx.1]) _
      rw [show -α₀ * q + 1 = 1 - α₀ * q by ring]
      have hfrac : ((1 - a) ^ (1 - α₀ * q) - (1 - x) ^ (1 - α₀ * q)) / (1 - α₀ * q) =
          (2 * (p - 1) / (p * γ + 1)) * ((1 - x) ^ (1 - α₀ * q) - (1 - a) ^ (1 - α₀ * q)) := by
        have h1 : (1 : ℝ) - α₀ * q = -((p * γ + 1) / (2 * (p - 1))) := by linarith [hα₀q_sub]
        rw [h1]; field_simp [hpγ.ne', hpm1.ne']; ring
      rw [hfrac]
      have hcoef : 0 ≤ 2 * (p - 1) / (p * γ + 1) := by positivity
      nlinarith
    have hgx_p : |g x - g a| ^ p ≤
        (M_q * (1 - x) ^ (-(p * γ + 1) / 2)) *
          ∫ s in Ioc a x, (1 - s) ^ (α₀ * p) * |deriv g s| ^ p := by
      have hgx : |g x - g a| ≤ ∫ s in a..x, |deriv g s| := by
        rw [← hgAC.integral_deriv_eq_sub (by linarith) hx.1.le hxb]
        exact intervalIntegral.abs_integral_le_integral_abs hx.1.le
      have hI1_nn : 0 ≤ ∫ s in Ioc a x, (1 - s) ^ (α₀ * p) * |deriv g s| ^ p :=
        setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ((hs.2.trans hx.2).trans_lt hb1).le) _)
            (Real.rpow_nonneg (abs_nonneg _) _)
      have hI2_nn : 0 ≤ ∫ s in a..x, (1 - s) ^ (-α₀ * q) :=
        intervalIntegral.integral_nonneg hx.1.le fun s hs ↦
          Real.rpow_nonneg (sub_nonneg.mpr ((hs.2.trans hx.2).trans_lt hb1).le) _
      have hstep : |g x - g a| ^ p ≤
          (∫ s in a..x, (1 - s) ^ (-α₀ * q)) ^ (p - 1) *
            ∫ s in Ioc a x, (1 - s) ^ (α₀ * p) * |deriv g s| ^ p := by
        have h1 : |g x - g a| ≤
            (∫ s in Ioc a x, (1 - s) ^ (α₀ * p) * |deriv g s| ^ p) ^ (1 / p) *
              (∫ s in a..x, (1 - s) ^ (-α₀ * q)) ^ (1 / q) := by
          rw [hlhs_eq] at hgx; rw [hf1_eq, hf2_eq] at hholder; exact hgx.trans hholder
        refine (Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le).trans_eq ?_
        rw [Real.mul_rpow (Real.rpow_nonneg hI1_nn _) (Real.rpow_nonneg hI2_nn _), one_div,
          Real.rpow_inv_rpow hI1_nn hp0.ne', ← Real.rpow_mul hI2_nn,
          show (1 / q) * p = p / q by ring, hpq.div_conj_eq_sub_one, mul_comm]
      have hq_pow : (∫ s in a..x, (1 - s) ^ (-α₀ * q)) ^ (p - 1) ≤
          M_q * (1 - x) ^ (-(p * γ + 1) / 2) := by
        have hexp_q : (1 - α₀ * q) * (p - 1) = -(p * γ + 1) / 2 := by
          have h1 : (1 : ℝ) - α₀ * q = -((p * γ + 1) / (2 * (p - 1))) := by linarith [hα₀q_sub]
          rw [h1]; field_simp [hpm1.ne']
        refine (Real.rpow_le_rpow hI2_nn hq_int_le hpm1.le).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h1x.le _), ← Real.rpow_mul h1x.le,
          hexp_q]
      exact hstep.trans (mul_le_mul_of_nonneg_right hq_pow hI1_nn)
    have hw_nn := jacobiWeight_nonneg γ δ (Ioo_subset_Icc_self ⟨by linarith [hx.1], hxb⟩)
    have h1x_le : (1 + x) ^ (p * δ) ≤ Cpos := by
      dsimp [Cpos]
      rcases le_or_gt 0 (p * δ) with hδ0 | hδ0
      · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hxb]) hδ0).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) hδ0.le).trans
          (le_max_left _ _)
    have hw_p_le : jacobiWeight γ δ x ^ p ≤ Cpos * (1 - x) ^ (p * γ) := by
      rw [jacobiWeight_def,
        Real.mul_rpow (Real.rpow_nonneg h1x.le _) (Real.rpow_nonneg (by linarith [hx.1]) _),
        ← Real.rpow_mul h1x.le, ← Real.rpow_mul (by linarith [hx.1]),
        mul_comm γ p, mul_comm δ p, mul_comm]
      exact mul_le_mul_of_nonneg_right h1x_le (Real.rpow_nonneg h1x.le _)
    have hexp_x : (1 - x) ^ (p * γ) * (1 - x) ^ (-(p * γ + 1) / 2) = (1 - x) ^ β_x := by
      rw [← Real.rpow_add h1x]; congr 1; dsimp [β_x]; ring
    rw [abs_mul, abs_of_nonneg hw_nn, Real.mul_rpow (abs_nonneg _) hw_nn, ← hL_row x hx]
    refine (mul_le_mul hgx_p hw_p_le (Real.rpow_nonneg hw_nn _)
      ((Real.rpow_nonneg (abs_nonneg _) _).trans hgx_p)).trans_eq ?_
    rw [← hexp_x]; ring
  have hint_rhs : IntegrableOn (fun s ↦ Kconst * (1 - a) ^ (p / 2) *
      |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ^ p) (Ioc a b) volume :=
    hg'_ab.const_mul (Kconst * (1 - a) ^ (p / 2))
  have hR_le : ∫ s in Ioc a b, ∫ x in Ioc a b, K x s ≤
      ∫ s in Ioc a b, Kconst * (1 - a) ^ (p / 2) *
        |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ^ p := by
    refine setIntegral_mono_on h_prod.integral_prod_right hint_rhs measurableSet_Ioc fun s hs ↦ ?_
    rw [hR_col s hs]
    have hs11 : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans_lt hb1⟩
    have h1s : 0 < 1 - s := sub_pos.mpr hs11.2
    have hpow_int : ∫ x in s..b, (Cpos * M_q * (1 - x) ^ β_x) ≤
        Cpos * M_q * (2 / (p * γ + 1)) * (1 - s) ^ ((p * γ + 1) / 2) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ β_x) 1,
        _root_.integral_rpow (Or.inl hβ_x_gt), hβ_x_add]
      have hbb := Real.rpow_nonneg (sub_nonneg.mpr hb1.le) ((p * γ + 1) / 2)
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sub_le_self _ hbb) (by positivity)) (by positivity)).trans_eq ?_
      field_simp [hpγ.ne']
    have hexp_s : (1 - s) ^ (α₀ * p) * (1 - s) ^ ((p * γ + 1) / 2) = (1 - s) ^ (p * γ + p) := by
      rw [← Real.rpow_add h1s, hα₀p_eq]; congr 1; ring
    have h1s_half : (1 - s) ^ (p * γ + p) ≤
        (1 - a) ^ (p / 2) * (1 - s) ^ (p * (γ + 1 / 2)) := by
      rw [show (1 - s) ^ (p * γ + p) =
          (1 - s) ^ (p / 2) * (1 - s) ^ (p * (γ + 1 / 2)) by
        rw [← Real.rpow_add h1s]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h1s.le (by linarith [hs.1]) (by positivity))
        (Real.rpow_nonneg h1s.le _)
    have hcpos_le : cpos ≤ (1 + s) ^ (p * (δ + 1 / 2)) := by
      dsimp [cpos]
      rcases le_or_gt 0 (p * (δ + 1 / 2)) with hδ0 | hδ0
      · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [hs.1]) hδ0)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) (by linarith [hs11.2]) hδ0.le)
    have hphi_w' : (1 - s) ^ (p * (γ + 1 / 2)) ≤
        cpos⁻¹ * (jacobiPhi s * jacobiWeight γ δ s) ^ p := by
      rw [← Real.rpow_one (jacobiPhi s), jacobiPhi_rpow_mul_jacobiWeight γ δ 1 hs11,
        jacobiWeight_def,
        Real.mul_rpow (Real.rpow_nonneg h1s.le _) (Real.rpow_nonneg (by linarith [hs.1]) _),
        ← Real.rpow_mul h1s.le, ← Real.rpow_mul (by linarith [hs.1]),
        mul_comm (γ + 1 / 2) p, mul_comm (δ + 1 / 2) p]
      exact (le_inv_mul_iff₀ hcpos).mpr (by
        rw [mul_comm cpos]
        exact mul_le_mul_of_nonneg_left hcpos_le (Real.rpow_nonneg h1s.le _))
    have hw_pos := mul_pos (jacobiPhi_pos hs11) (jacobiWeight_pos γ δ hs11)
    refine (mul_le_mul_of_nonneg_left hpow_int
      (mul_nonneg (Real.rpow_nonneg h1s.le _) (Real.rpow_nonneg (abs_nonneg _) _))).trans ?_
    have hsub_s : (1 - s) ^ (p * γ + p) ≤
        (1 - a) ^ (p / 2) * (cpos⁻¹ * (jacobiPhi s * jacobiWeight γ δ s) ^ p) :=
      h1s_half.trans
        (mul_le_mul_of_nonneg_left hphi_w' (Real.rpow_nonneg (by linarith [hab, hb1]) _))
    rw [show ((1 - s) ^ (α₀ * p) * |deriv g s| ^ p) *
          (Cpos * M_q * (2 / (p * γ + 1)) * (1 - s) ^ ((p * γ + 1) / 2)) =
        (Cpos * M_q * (2 / (p * γ + 1))) * (1 - s) ^ (p * γ + p) * |deriv g s| ^ p by
      rw [← hexp_s]; ring]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_s (by positivity))
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq ?_
    rw [abs_mul, abs_of_pos hw_pos, Real.mul_rpow (abs_nonneg _) hw_pos.le]
    dsimp [Kconst]; ring
  have hsub := intervalIntegral.integral_mono_interval le_rfl hab.le hb1.le
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hg'_a1
  rw [integral_const_mul] at hR_le
  rw [intervalIntegral.integral_of_le hab.le] at hsub
  exact (hmain.trans_eq (integral_integral_swap h_prod)).trans (hR_le.trans
    (mul_le_mul_of_nonneg_left hsub
      (mul_nonneg hKconst_pos.le (Real.rpow_nonneg (by linarith [hab, hb1]) _))))

private lemma memWeightedLp_Ioo_zero_one_of_ac {γ δ p : ℝ} (hp : 1 < p) (hγ : -1 < p * γ)
    (hδ : -1 < p * δ) {g : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) p (deriv g)) :
    IntegrableOn (fun t ↦ |g t * jacobiWeight γ δ t| ^ p) (Ioo (0 : ℝ) 1) volume := by
  have hp0 : 0 < p := by linarith
  have hmeas_gw : AEStronglyMeasurable (fun t ↦ |g t * jacobiWeight γ δ t| ^ p)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((hgAC.continuousOn.mono (Ioo_subset_Ioo_left (by norm_num))).mul
      ((continuousOn_jacobiWeight γ δ).mono
        (Ioo_subset_Ioo_left (by norm_num)))).abs).rpow_const
      fun _ _ ↦ Or.inr hp0.le).aestronglyMeasurable measurableSet_Ioo
  have hconst_mem := memWeightedLp_jacobiWeight_of_continuousOn hp.le hγ hδ
    (f := fun _ ↦ g 0) continuousOn_const
  set I0 : ℝ := ∫ x in (-1 : ℝ)..1, |g 0 * jacobiWeight γ δ x| ^ p
  set I1 : ℝ := ∫ s in (0 : ℝ)..1, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ^ p
  set M : ℝ := 2 ^ p * (I0 + hardyRightConst γ δ p ^ p * I1)
  have h_unif : ∀ b ∈ Ioo (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..b, |g x * jacobiWeight γ δ x| ^ p ≤ M := fun b hb ↦ by
    have hsub01 : Icc (0 : ℝ) b ⊆ Ioo (-1 : ℝ) 1 :=
      fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_lt hb.2⟩
    have hint_g : IntervalIntegrable (fun x ↦ |g x * jacobiWeight γ δ x| ^ p) volume 0 b :=
      ((((hgAC.continuousOn.mono hsub01).mul ((continuousOn_jacobiWeight γ δ).mono hsub01)).abs
        ).rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hb.1.le
    have hint_g0 : IntervalIntegrable (fun x ↦ |g 0 * jacobiWeight γ δ x| ^ p) volume 0 b :=
      hconst_mem.2.2.mono_set (by
        rw [uIcc_of_le hb.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc (by norm_num) hb.2.le)
    have hint_sub : IntervalIntegrable
        (fun x ↦ |(g x - g 0) * jacobiWeight γ δ x| ^ p) volume 0 b :=
      (((((hgAC.continuousOn.mono hsub01).sub continuousOn_const).mul
        ((continuousOn_jacobiWeight γ δ).mono hsub01)).abs).rpow_const
        fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hb.1.le
    have hpt : ∀ x ∈ Icc (0 : ℝ) b,
        |g x * jacobiWeight γ δ x| ^ p ≤
          2 ^ p * (|g 0 * jacobiWeight γ δ x| ^ p +
            |(g x - g 0) * jacobiWeight γ δ x| ^ p) := fun x _ ↦ by
      have htri : |g x * jacobiWeight γ δ x| ≤
          |g 0 * jacobiWeight γ δ x| + |(g x - g 0) * jacobiWeight γ δ x| := by
        simpa [sub_mul, add_sub_cancel] using
          abs_add_le (g 0 * jacobiWeight γ δ x) ((g x - g 0) * jacobiWeight γ δ x)
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
        (add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hp0.le)
    have hI0_le : ∫ x in (0 : ℝ)..b, |g 0 * jacobiWeight γ δ x| ^ p ≤ I0 :=
      intervalIntegral.integral_mono_interval (by norm_num) hb.1.le hb.2.le
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hconst_mem.2.2
    have htail := hardy_rpow_tail_Ioc_ab hp hγ le_rfl hb.1 hb.2 hgAC hg'
    simp only [sub_zero, Real.one_rpow, mul_one] at htail
    have hmono := intervalIntegral.integral_mono_on hb.1.le hint_g
      ((hint_g0.add hint_sub).const_mul (2 ^ p)) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_g0 hint_sub]
      at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hI0_le htail)
      (Real.rpow_nonneg two_pos.le _))
  let bseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, bseq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [bseq]
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith⟩
  have hb_mono : Monotone bseq := fun m n hmn ↦ by
    dsimp [bseq]
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith
  have hcover : Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Ioc (0 : ℝ) (bseq n) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
    refine mem_iUnion.mpr ⟨n, hx.1, ?_⟩
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp [bseq]; linarith
  refine ⟨hmeas_gw, ?_⟩
  rw [hasFiniteIntegral_def]
  have h_iSup : ∫⁻ t in Ioo (0 : ℝ) 1, ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ ≤
      ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ := by
    have h1 := lintegral_mono_set (μ := volume)
      (f := fun t ↦ ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ) hcover
    have h_eq : (∫⁻ t in ⋃ n : ℕ, Ioc (0 : ℝ) (bseq n), ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ) =
        ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ := by
      simp_rw [← lintegral_indicator measurableSet_Ioc,
        ← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc)]
      have hind_eq : Set.indicator (⋃ n : ℕ, Ioc (0 : ℝ) (bseq n))
          (fun t ↦ ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ) =
          fun t ↦ ⨆ n : ℕ, Set.indicator (Ioc (0 : ℝ) (bseq n))
            (fun t ↦ ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ) t := by
        ext t; by_cases ht : t ∈ ⋃ n : ℕ, Ioc (0 : ℝ) (bseq n)
        · obtain ⟨m, hm⟩ := mem_iUnion.mp ht; rw [Set.indicator_of_mem ht]
          exact le_antisymm (le_iSup_of_le m (by rw [Set.indicator_of_mem hm]))
            (iSup_le fun k ↦ Set.indicator_le_self _ _ _)
        · rw [Set.indicator_of_notMem ht]
          exact (iSup_eq_bot.mpr fun k ↦ by
            rw [Set.indicator_of_notMem fun hmk ↦ ht (mem_iUnion.mpr ⟨k, hmk⟩)]; rfl).symm
      rw [hind_eq, lintegral_iSup']
      · exact fun n ↦ (aemeasurable_indicator_iff measurableSet_Ioc).mpr
          (hmeas_gw.mono_set (Ioc_subset_Ioo_right (hb_mem n).2)).eNorm
      · refine Eventually.of_forall fun t m n hmn ↦ ?_; dsimp only
        by_cases hm : t ∈ Ioc (0 : ℝ) (bseq m)
        · have hn : t ∈ Ioc (0 : ℝ) (bseq n) := ⟨hm.1, hm.2.trans (hb_mono hmn)⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
        · rw [Set.indicator_of_notMem hm]; exact zero_le
    exact h1.trans_eq h_eq
  have h_bd : ∀ n : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ ≤ ENNReal.ofReal M :=
    fun n ↦ by
      have hb := hb_mem n
      have hsub01 : Icc (0 : ℝ) (bseq n) ⊆ Ioo (-1 : ℝ) 1 :=
        fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_lt hb.2⟩
      have hint_bn : IntegrableOn (fun x ↦ |g x * jacobiWeight γ δ x| ^ p)
          (Ioc 0 (bseq n)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp
          (((((hgAC.continuousOn.mono hsub01).mul ((continuousOn_jacobiWeight γ δ).mono hsub01)
            ).abs).rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hb.1.le)
      have hl1 : ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖|g t * jacobiWeight γ δ t| ^ p‖ₑ =
          ∫⁻ t in Ioc (0 : ℝ) (bseq n), ENNReal.ofReal (|g t * jacobiWeight γ δ t| ^ p) :=
        setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [hl1, ← ofReal_integral_eq_lintegral_ofReal hint_bn
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← intervalIntegral.integral_of_le hb.1.le]
      exact ENNReal.ofReal_le_ofReal (h_unif _ hb)
  exact (h_iSup.trans (iSup_le h_bd)).trans_lt ENNReal.ofReal_lt_top

private lemma memWeightedLp_comp_neg_deriv {γ δ p : ℝ} {g : ℝ → ℝ}
    (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) p (deriv g)) :
    MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight δ γ t) p (deriv (fun t ↦ g (-t))) := by
  have hae_diff : ∀ᵐ t : ℝ ∂volume, -t ∈ Ioo (-1 : ℝ) 1 → DifferentiableAt ℝ g (-t) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)
      ).quasiMeasurePreserving.tendsto_ae.eventually
      ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hgAC.ae_differentiableAt)
  have hae_eq : (fun t ↦ -(deriv g (-t) * (jacobiPhi (-t) * jacobiWeight γ δ (-t)))) =ᵐ[
      volume.restrict (Ioc (-1 : ℝ) 1)]
      fun t ↦ deriv (fun u ↦ g (-u)) t * (jacobiPhi t * jacobiWeight δ γ t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_diff, ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 1)} = 0)]
      with t htd ht1 hm
    have hd := (htd ⟨by linarith [lt_of_le_of_ne hm.2 ht1], by linarith [hm.1]⟩).hasDerivAt.comp t
      (hasDerivAt_neg t)
    change _ = deriv (g ∘ Neg.neg) t * _
    rw [hd.deriv, jacobiPhi_neg, jacobiWeight_neg_swap]; ring
  have hneg_pre : Neg.neg ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hm_neg : AEStronglyMeasurable
      (fun t ↦ -(deriv g (-t) * (jacobiPhi (-t) * jacobiWeight γ δ (-t))))
      (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hm0 : AEStronglyMeasurable
        (fun t ↦ deriv g t * (jacobiPhi t * jacobiWeight γ δ t))
        (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hg'.2.1
    have hcomp := hm0.comp_quasiMeasurePreserving
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (Ioo (-1 : ℝ) 1)).quasiMeasurePreserving
    rw [hneg_pre] at hcomp; exact hcomp.neg
  refine ⟨hg'.1, hm_neg.congr hae_eq, ?_⟩
  have h1 := ((IntervalIntegrable.iff_comp_neg).mp hg'.2.2).symm
  simp only [neg_neg] at h1
  refine (h1.congr fun t _ ↦ (by rw [abs_neg] :
    |deriv g (-t) * (jacobiPhi (-t) * jacobiWeight γ δ (-t))| ^ p =
      |-(deriv g (-t) * (jacobiPhi (-t) * jacobiWeight γ δ (-t)))| ^ p)).congr_ae ?_
  rw [EventuallyEq, uIoc_of_le (by norm_num)]
  filter_upwards [hae_eq] with t ht; rw [ht]

/-- If `g` is locally absolutely continuous on `(-1, 1)` and `g' ∈ L^p(φ w^{γ,δ})`
for `1 ≤ p`, `-1 < p * γ`, `-1 < p * δ`, then `g ∈ L^p(w^{γ,δ})`. -/
theorem memWeightedLp_of_ac_deriv {γ δ p : ℝ} (hp : 1 ≤ p) (hγ : -1 < p * γ) (hδ : -1 < p * δ)
    {g : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) p (deriv g)) :
    MemWeightedLp (jacobiWeight γ δ) p g := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [one_mul] at hγ hδ
    exact (memWeightedL1_of_ac_deriv hγ hδ hgAC
      ((memWeightedL1_iff_memWeightedLp_one _ _).mpr hg')).memWeightedLp_one
  · have hmeas : AEStronglyMeasurable (fun t ↦ g t * jacobiWeight γ δ t)
        (volume.restrict (Ioc (-1 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hgAC.continuousOn.mul (continuousOn_jacobiWeight γ δ)).aestronglyMeasurable
        measurableSet_Ioo
    refine ⟨hp, hmeas, ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num), IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hpos := memWeightedLp_Ioo_zero_one_of_ac hp_gt hγ hδ hgAC hg'
    have hneg : IntegrableOn (fun t ↦ |g t * jacobiWeight γ δ t| ^ p) (Ioo (-1 : ℝ) 0) volume := by
      have hrev := memWeightedLp_Ioo_zero_one_of_ac hp_gt hδ hγ hgAC.comp_neg
        (memWeightedLp_comp_neg_deriv hgAC hg')
      have hpre : (Homeomorph.neg ℝ) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
        ext x; change -x ∈ Ioo (-1 : ℝ) 0 ↔ x ∈ Ioo (0 : ℝ) 1; simp [mem_Ioo]; constructor <;> grind
      have hrev' : IntegrableOn (fun t ↦ (fun x ↦ |g x * jacobiWeight γ δ x| ^ p) (-t))
          ((Homeomorph.neg ℝ) ⁻¹' Ioo (-1 : ℝ) 0) volume := by
        rw [hpre]; simpa [jacobiWeight_neg_swap] using hrev
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mp hrev'
    refine (hneg.union hpos).congr_set_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 0)} = 0)] with t ht
    rw [mem_union, mem_Ioo, mem_Ioo, mem_Ioo]; constructor <;> grind

/-! ### Section 2: Weighted $L^p$ Sobolev derivative embeddings -/

private lemma contDiffOn_iteratedDeriv_Ioo_lp {f : ℝ → ℝ} :
    ∀ k r : ℕ, k ≤ r → ContDiffOn ℝ r f (Ioo (-1 : ℝ) 1) →
      ContDiffOn ℝ (r - k : ℕ) (iteratedDeriv k f) (Ioo (-1 : ℝ) 1)
  | 0, r, _, hf => by simpa using hf
  | k + 1, r, hkr, hf => by
    have h1 : ContDiffOn ℝ (r - 1 : ℕ) (deriv f) (Ioo (-1 : ℝ) 1) := by
      have hle : ((r - 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (r : WithTop ℕ∞) := by
        norm_cast; omega
      exact hf.deriv_of_isOpen isOpen_Ioo hle
    have hrec := contDiffOn_iteratedDeriv_Ioo_lp (f := deriv f) k (r - 1) (by omega) h1
    rw [← iteratedDeriv_succ'] at hrec
    rwa [show r - (k + 1) = (r - 1) - k by omega]

private lemma memWeightedSobolev_memWeightedLp_iteratedDeriv_aux {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev (jacobiWeight α β) p r f) :
    ∀ d k : ℕ, 1 ≤ k → k + d = r →
      MemWeightedLp (fun t ↦ jacobiPhi t ^ k * jacobiWeight α β t) p (iteratedDeriv k f)
  | 0, k, _, hkr => by subst hkr; exact hf.memWeightedLp_iteratedDeriv
  | d + 1, k, hk, hkr => by
      have ih := memWeightedSobolev_memWeightedLp_iteratedDeriv_aux hp hα hβ hf d (k + 1)
        (Nat.le_succ_of_le hk) (by omega)
      have hAC_k : ACOnOpenUnitInterval (iteratedDeriv k f) := by
        by_cases hlast : k = r - 1
        · rw [hlast]; exact hf.acOnOpenUnitInterval
        · have hcd := contDiffOn_iteratedDeriv_Ioo_lp k (r - 1) (by have := hf.1; omega)
            hf.contDiffOn
          have h1 : (1 : WithTop ℕ∞) ≤ ((r - 1 - k : ℕ) : WithTop ℕ∞) := by
            have := hf.1; exact_mod_cast (by omega : 1 ≤ r - 1 - k)
          exact ContDiffOn.acOnOpenUnitInterval (hcd.of_le h1)
      have hp0 : 0 ≤ p := by linarith
      have hk_nn : (0 : ℝ) ≤ p * ((k : ℝ) / 2) := by positivity
      have hγ : -1 < p * (α + (k : ℝ) / 2) := by linarith
      have hδ : -1 < p * (β + (k : ℝ) / 2) := by linarith
      have hw1 : (fun t ↦ jacobiPhi t ^ (k + 1) * jacobiWeight α β t) =ᵐ[
          volume.restrict (Ioc (-1 : ℝ) 1)]
          fun t ↦ jacobiPhi t * jacobiWeight (α + (k : ℝ) / 2) (β + (k : ℝ) / 2) t := by
        filter_upwards [ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β k] with t ht
        rw [← ht, pow_succ', mul_assoc]
      have ih_deriv : MemWeightedLp
          (fun t ↦ jacobiPhi t * jacobiWeight (α + (k : ℝ) / 2) (β + (k : ℝ) / 2) t) p
          (deriv (iteratedDeriv k f)) := by
        have h1 := ih.congr_weight_ae hw1; rwa [iteratedDeriv_succ] at h1
      exact (memWeightedLp_of_ac_deriv hp hγ hδ hAC_k ih_deriv).congr_weight_ae
        (ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β k).symm

/-- For `f ∈ W_r^p(w^{α,β})` with `1 ≤ p`, `-1 < p * α`, `-1 < p * β`, every intermediate
derivative `f^{(k)}` (`1 ≤ k ≤ r`) belongs to `L^p(φ^k w^{α,β})`. -/
theorem MemWeightedSobolev.memWeightedLp_iteratedDeriv_of_le {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) {f : ℝ → ℝ}
    (hf : MemWeightedSobolev (jacobiWeight α β) p r f) :
    MemWeightedLp (fun t ↦ jacobiPhi t ^ k * jacobiWeight α β t) p (iteratedDeriv k f) :=
  memWeightedSobolev_memWeightedLp_iteratedDeriv_aux hp hα hβ hf (r - k) k hk (by omega)

/-- Derivative embedding $W_{r+1}^p(w^{\alpha,\beta}) \to W_r^p(\varphi w^{\alpha,\beta})$
for `1 ≤ p`, `-1 < p * α`, `-1 < p * β`, `1 ≤ r`. -/
theorem MemWeightedSobolev.deriv_lp {α β p : ℝ} (hp : 1 ≤ p) (hα : -1 < p * α) (hβ : -1 < p * β)
    {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hf : MemWeightedSobolev (jacobiWeight α β) p (r + 1) f) :
    MemWeightedSobolev (fun t ↦ jacobiPhi t * jacobiWeight α β t) p r (_root_.deriv f) := by
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · have h1 := hf.memWeightedLp_iteratedDeriv_of_le hp hα hβ le_rfl (by omega : 1 ≤ r + 1)
    simpa [iteratedDeriv_one] using h1
  · have hcd := contDiffOn_iteratedDeriv_Ioo_lp 1 (r + 1 - 1) (by omega) hf.contDiffOn
    rw [show r + 1 - 1 - 1 = r - 1 by omega, iteratedDeriv_one] at hcd; exact hcd
  · have hAC := hf.acOnOpenUnitInterval
    have hid : iteratedDeriv (r - 1) (_root_.deriv f) = iteratedDeriv ((r + 1) - 1) f := by
      rw [Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.sub_add_cancel hr]
    rwa [hid]
  · have heq_w : (fun t ↦ jacobiPhi t ^ r * (jacobiPhi t * jacobiWeight α β t)) =
        fun t ↦ jacobiPhi t ^ (r + 1) * jacobiWeight α β t := by ext t; ring
    rw [← iteratedDeriv_succ', heq_w]; exact hf.memWeightedLp_iteratedDeriv

/-- Jacobi-weight shifted derivative embedding
$W_{r+1}^p(w^{\alpha,\beta}) \to W_r^p(w^{\alpha+1/2, \beta+1/2})$ for `1 ≤ p`,
`-1 < p * α`, `-1 < p * β`, `1 ≤ r`. -/
theorem MemWeightedSobolev.deriv_jacobiWeight_lp {α β p : ℝ} (hp : 1 ≤ p) (hα : -1 < p * α)
    (hβ : -1 < p * β) {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hf : MemWeightedSobolev (jacobiWeight α β) p (r + 1) f) :
    MemWeightedSobolev (jacobiWeight (α + 1 / 2) (β + 1 / 2)) p r (_root_.deriv f) :=
  (hf.deriv_lp hp hα hβ hr).congr_weight_ae (by
    have h := ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1
    simp only [pow_one, Nat.cast_one] at h; exact h)

/-! ### Section 3: Weighted $L^p$ Hardy inequality on `(-1, 1)` -/

private lemma hardy_rpow_on_Ico_right {γ δ p : ℝ} (hp : 1 < p) (hγ : -1 < p * γ) (hδ : -1 < p * δ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {g : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) p (deriv g)) :
    ∫ x in a..1, |(g x - g a) * jacobiWeight γ δ x| ^ p ≤
      hardyRightConst γ δ p ^ p * (1 - a) ^ (p / 2) *
        ∫ s in a..1, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ^ p := by
  have hsub_mem : MemWeightedLp (jacobiWeight γ δ) p (fun x ↦ g x - g a) := by
    refine memWeightedLp_of_ac_deriv hp.le hγ hδ (hgAC.sub (.const (g a))) (hg'.congr_ae ?_)
    refine (ae_restrict_iff' (μ := volume) measurableSet_Ioc).mpr ?_
    have hdiff := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hgAC.ae_differentiableAt
    filter_upwards [hdiff, ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 1)} = 0)] with t htd ht1 hm
    exact ((htd ⟨hm.1, lt_of_le_of_ne hm.2 ht1⟩).hasDerivAt.sub_const (g a)).deriv.symm
  have hsub_int : IntervalIntegrable
      (fun x ↦ |(g x - g a) * jacobiWeight γ δ x| ^ p) volume a 1 :=
    hsub_mem.2.2.mono_set (by
      rw [uIcc_of_le ha1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hcont_prim : ContinuousOn
      (fun b : ℝ ↦ ∫ x in a..b, |(g x - g a) * jacobiWeight γ δ x| ^ p) (Icc a 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hsub_int
      (by rw [uIcc_of_le ha1.le]; exact left_mem_Icc.mpr ha1.le)
    rwa [uIcc_of_le ha1.le] at h1
  have hmem_nhds : Ioo a 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by rw [mem_Ioi]; exact ha1)))
      self_mem_nhdsWithin
  exact le_of_tendsto ((hcont_prim 1 ⟨ha1.le, le_rfl⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hmem_nhds fun t ht ↦
      ⟨ht.1.le, ht.2.le⟩))))
    (eventually_of_mem hmem_nhds fun b hb ↦ hardy_rpow_tail_Ioc_ab hp hγ ha0 hb.1 hb.2 hgAC hg')

private lemma hardy_symm_tail_rpow {α β p : ℝ} (hp : 1 < p) (hα : -1 < p * α) (hβ : -1 < p * β)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {h : ℝ → ℝ} (hhAC : ACOnOpenUnitInterval h)
    (hh' : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h)) :
    (∫ x in (-1 : ℝ)..(-a), |(h x - h (-a)) * jacobiWeight α β x| ^ p) +
      (∫ x in a..1, |(h x - h a) * jacobiWeight α β x| ^ p) ≤
      (max (hardyRightConst α β p) (hardyRightConst β α p)) ^ p * (1 - a) ^ (p / 2) *
        ((∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p) +
          ∫ s in a..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p) := by
  have hp0 : 0 < p := by linarith
  set C_R : ℝ := hardyRightConst α β p
  set C_L : ℝ := hardyRightConst β α p
  have hCR_pos : 0 < C_R := hardyRightConst_pos hp.le hα
  have hCL_pos : 0 < C_L := hardyRightConst_pos hp.le hβ
  have h_right := hardy_rpow_on_Ico_right hp hα hβ ha0 ha1 hhAC hh'
  have hh_rev' := memWeightedLp_comp_neg_deriv hhAC hh'
  have h_left_rev := hardy_rpow_on_Ico_right hp hβ hα ha0 ha1 hhAC.comp_neg hh_rev'
  have hae_diff : ∀ᵐ t : ℝ ∂volume, -t ∈ Ioo (-1 : ℝ) 1 → DifferentiableAt ℝ h (-t) := by
    have ha := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hhAC.ae_differentiableAt
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)
      ).quasiMeasurePreserving.tendsto_ae.eventually ha
  have h_left_eq1 : ∫ x in a..1, |(h (-x) - h (-a)) * jacobiWeight β α x| ^ p =
      ∫ x in (-1 : ℝ)..(-a), |(h x - h (-a)) * jacobiWeight α β x| ^ p := by
    rw [← intervalIntegral.integral_comp_neg (a := a) (b := 1)
      (fun x ↦ |(h x - h (-a)) * jacobiWeight α β x| ^ p)]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [jacobiWeight_neg_swap]
  have h_left_eq2 : ∫ s in a..1, |deriv (fun t ↦ h (-t)) s *
      (jacobiPhi s * jacobiWeight β α s)| ^ p =
      ∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p := by
    rw [← intervalIntegral.integral_comp_neg (a := a) (b := 1)
      (fun s ↦ |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_diff, ae_iff.mpr (by simp : volume {s : ℝ | ¬ (s ≠ 1)} = 0)]
      with s htd hs1 hs
    rw [uIoc_of_le ha1.le] at hs
    have hd := (htd ⟨by linarith [lt_of_le_of_ne hs.2 hs1], by linarith [hs.1]⟩).hasDerivAt.comp s
      (hasDerivAt_neg s)
    change |deriv (h ∘ Neg.neg) s * _| ^ p = _
    rw [hd.deriv, jacobiPhi_neg, jacobiWeight_neg_swap, mul_neg, mul_one, neg_mul, abs_neg]
  rw [h_left_eq1, h_left_eq2] at h_left_rev
  have hIL : 0 ≤ ∫ s in (-1 : ℝ)..(-a), |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIR : 0 ≤ ∫ s in a..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p :=
    intervalIntegral.integral_nonneg ha1.le fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsq_nn : 0 ≤ (1 - a) ^ (p / 2) := Real.rpow_nonneg (sub_nonneg.mpr ha1.le) _
  have hCL_le : C_L ^ p ≤ (max C_R C_L) ^ p :=
    Real.rpow_le_rpow hCL_pos.le (le_max_right _ _) hp0.le
  have hCR_le : C_R ^ p ≤ (max C_R C_L) ^ p :=
    Real.rpow_le_rpow hCR_pos.le (le_max_left _ _) hp0.le
  refine (add_le_add h_left_rev h_right).trans ((add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL_le hsq_nn) hIL)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR_le hsq_nn) hIR)).trans_eq
    (by ring))

/-- **Weighted $L^p([-1, 1])$ Hardy inequality** on `(-1, 1)`: for `1 ≤ p`, `-1 < p * α`,
`-1 < p * β`, there exists `C > 0` depending only on `α, β, p` such that every locally absolutely
continuous function `h` on `(-1, 1)` with `h 0 = 0` and `deriv h ∈ L^p(φ w^{α,β})` satisfies
`h ∈ L^p(w^{α,β})` and
`weightedLpNorm (jacobiWeight α β) p h ≤ C * weightedLpNorm (φ w^{α,β}) p (deriv h)`. -/
theorem weightedLpNorm_le_of_acOnOpenUnitInterval_zero
    {α β p : ℝ} (hp : 1 ≤ p) (hα : -1 < p * α) (hβ : -1 < p * β) :
    ∃ C > 0, ∀ {h : ℝ → ℝ}, ACOnOpenUnitInterval h → h 0 = 0 →
      MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) →
      MemWeightedLp (jacobiWeight α β) p h ∧
        weightedLpNorm (jacobiWeight α β) p h ≤
          C * weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [one_mul] at hα hβ
    obtain ⟨C, hC, hbd⟩ := weightedL1Norm_le_of_acOnOpenUnitInterval_zero hα hβ
    refine ⟨C, hC, fun {h} hhAC hh0 hh' ↦ ?_⟩
    obtain ⟨hm, hle⟩ := hbd hhAC hh0 ((memWeightedL1_iff_memWeightedLp_one _ _).mpr hh')
    exact ⟨hm.memWeightedLp_one, by simpa only [weightedLpNorm_one] using hle⟩
  · have hp0 : 0 < p := by linarith
    set C : ℝ := max (hardyRightConst α β p) (hardyRightConst β α p)
    have hC : 0 < C := lt_max_of_lt_left (hardyRightConst_pos hp hα)
    refine ⟨C, hC, fun {h} hhAC hh0 hh' ↦ ?_⟩
    have hh_mem := memWeightedLp_of_ac_deriv hp hα hβ hhAC hh'
    refine ⟨hh_mem, ?_⟩
    have htail := hardy_symm_tail_rpow hp_gt hα hβ le_rfl one_pos hhAC hh'
    simp only [neg_zero, hh0, sub_zero, Real.one_rpow, mul_one] at htail
    have hsp1 := integral_split_symm_lp hh_mem.2.2 le_rfl zero_le_one
    have hsp2 := integral_split_symm_lp hh'.2.2 le_rfl zero_le_one
    simp only [neg_zero, intervalIntegral.integral_same, add_zero] at hsp1 hsp2
    have hpow : ∫ x in (-1 : ℝ)..1, |h x * jacobiWeight α β x| ^ p ≤
        C ^ p * ∫ s in (-1 : ℝ)..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p := by
      simpa only [hsp1, hsp2] using htail
    rw [weightedLpNorm_def, weightedLpNorm_def]
    refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hpow (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _),
      one_div, Real.rpow_rpow_inv hC.le hp0.ne']

/-! ### Section 4: General $L^p$ trigonometric change-of-variables and clamping -/

/-- Trigonometric change-of-variables identity for any `F ∈ L^p(w^{α,β})` (`1 ≤ p`). -/
theorem weightedLpNorm_jacobiWeight_rpow_eq_integral_trig {α β p : ℝ} (hp : 1 ≤ p)
    {F : ℝ → ℝ} (hF : MemWeightedLp (jacobiWeight α β) p F) :
    IntervalIntegrable
      (fun θ ↦ |F (Real.cos θ)| ^ p * jacobiTrigWeight (2 * p * α + 1) (2 * p * β + 1) θ)
      volume (-Real.pi) Real.pi ∧
    weightedLpNorm (jacobiWeight α β) p F ^ p =
      2 ^ (p * α + p * β) * ∫ θ in (-Real.pi)..Real.pi,
        |F (Real.cos θ)| ^ p * jacobiTrigWeight (2 * p * α + 1) (2 * p * β + 1) θ := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ t ∈ Ioc (-1 : ℝ) 1,
      |F t * jacobiWeight α β t| ^ p = |F t| ^ p * jacobiWeight (p * α) (p * β) t := fun t ht ↦ by
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h2 : 0 ≤ 1 + t := by linarith [ht.1]
    have hw_nn : 0 ≤ jacobiWeight α β t := jacobiWeight_nonneg α β (Ioc_subset_Icc_self ht)
    rw [abs_mul, abs_of_nonneg hw_nn, Real.mul_rpow (abs_nonneg _) hw_nn, jacobiWeight_def,
      jacobiWeight_def, Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _),
      ← Real.rpow_mul h1, ← Real.rpow_mul h2, mul_comm α p, mul_comm β p]
  have hFp_mem : MemWeightedL1 (jacobiWeight (p * α) (p * β)) (fun t ↦ |F t| ^ p) :=
    (memWeightedL1_iff _ _).mpr (hF.2.2.congr_ae (by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num)]
      exact Eventually.of_forall hpt))
  obtain ⟨hint, heq⟩ := weightedL1Norm_jacobiWeight_eq_integral_trig_of_memWeightedL1 hFp_mem
  have habs_p : ∀ θ : ℝ, |(|F (Real.cos θ)| ^ p)| = |F (Real.cos θ)| ^ p := fun θ ↦
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have htrig_mul : 2 * (p * α) + 1 = 2 * p * α + 1 ∧ 2 * (p * β) + 1 = 2 * p * β + 1 :=
    ⟨by ring, by ring⟩
  refine ⟨hint.congr fun θ _ ↦ by rw [habs_p θ, htrig_mul.1, htrig_mul.2], ?_⟩
  have hI_nn : 0 ≤ ∫ t in (-1 : ℝ)..1, |F t * jacobiWeight α β t| ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hnorm_eq : weightedLpNorm (jacobiWeight α β) p F ^ p =
      weightedL1Norm (jacobiWeight (p * α) (p * β)) (fun t ↦ |F t| ^ p) := by
    rw [weightedLpNorm_def, one_div, Real.rpow_inv_rpow hI_nn hp0.ne', weightedL1Norm_def]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le (by norm_num)]
    exact Eventually.of_forall fun t ht ↦ by
      rw [hpt t ht, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (jacobiWeight_nonneg (p * α) (p * β) (Ioc_subset_Icc_self ht)))]
  rw [hnorm_eq, heq, htrig_mul.1, htrig_mul.2]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [habs_p θ]

/-- Trigonometric change-of-variables identity for any `G ∈ L^p(φ w^{α,β})` (`1 ≤ p`). -/
theorem weightedLpNorm_jacobiPhi_mul_jacobiWeight_rpow_eq_integral_trig {α β p : ℝ} (hp : 1 ≤ p)
    {G : ℝ → ℝ} (hG : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight α β t) p G) :
    IntervalIntegrable
      (fun θ ↦ |G (Real.cos θ) * Real.sin θ| ^ p *
        jacobiTrigWeight (2 * p * α + 1) (2 * p * β + 1) θ)
      volume (-Real.pi) Real.pi ∧
    weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p G ^ p =
      2 ^ (p * α + p * β) * ∫ θ in (-Real.pi)..Real.pi,
        |G (Real.cos θ) * Real.sin θ| ^ p *
          jacobiTrigWeight (2 * p * α + 1) (2 * p * β + 1) θ := by
  have hF : MemWeightedLp (jacobiWeight α β) p (fun t ↦ G t * jacobiPhi t) := by
    refine ⟨hG.1, ?_, ?_⟩
    · exact hG.2.1.congr (Eventually.of_forall fun t ↦ by ring)
    · exact hG.2.2.congr fun t _ ↦ by rw [mul_assoc]
  obtain ⟨hint, heq⟩ := weightedLpNorm_jacobiWeight_rpow_eq_integral_trig hp hF
  have h_con : ∀ θ : ℝ, |G (Real.cos θ) * jacobiPhi (Real.cos θ)| =
      |G (Real.cos θ) * Real.sin θ| := fun θ ↦ by
    rw [jacobiPhi_cos, abs_mul, abs_abs, ← abs_mul]
  refine ⟨hint.congr fun θ _ ↦ by rw [h_con θ], ?_⟩
  have hnorm_eq : weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p G =
      weightedLpNorm (jacobiWeight α β) p (fun t ↦ G t * jacobiPhi t) := by
    simp only [weightedLpNorm_def]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_assoc]
  rw [hnorm_eq, heq]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [h_con θ]

private lemma clamped_ac_and_l1_deriv {h : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval h)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let h_ext : ℝ → ℝ := fun t ↦ h (clampUnit η t)
    ACOnOpenUnitInterval h_ext ∧
    MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv h_ext) := by
  intro h_ext
  let c : ℝ := -1 + η; let d : ℝ := 1 - η
  have hc : -1 < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hd : d < 1 := by dsimp [d]; linarith
  have hint_g : Integrable ((Ioo c d).indicator (deriv h)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp
      (hgAC.intervalIntegrable_deriv hc hcd.le hd)).mono_set Ioo_subset_Ioc_self
  have h_prim : ∀ a b : ℝ, a ≤ b →
      ∫ t in a..b, (Ioo c d).indicator (deriv h) t = h_ext b - h_ext a := fun a b hab ↦ by
    by_cases hnon : min b d ≤ max a c
    · have hemp : Ioc a b ∩ Ioo c d = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hta, htb⟩, ⟨htc, htd⟩⟩
        rcases min_le_iff.mp hnon with h1 | h1 <;>
          rcases le_max_iff.mp h1 with h2 | h2 <;> linarith
      have heq : clampUnit η b = clampUnit η a := by
        simp only [clampUnit_apply]
        rcases eq_or_lt_of_le hab with rfl | _
        · rfl
        · rcases le_or_gt b c with hbc | hbc
          · rw [max_eq_left ((min_le_right _ _).trans hbc),
              max_eq_left ((min_le_right _ _).trans (hab.trans hbc))]
          · have hda : d ≤ a := by
              rcases min_le_iff.mp hnon with h1 | h1
              · rcases le_max_iff.mp h1 with h2 | h2 <;> exfalso <;> linarith
              · rcases le_max_iff.mp h1 with h2 | h2
                · exact h2
                · exfalso; linarith
            rw [min_eq_left (hda.trans hab), min_eq_left hda]
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioo, hemp,
        setIntegral_empty]
      change (0 : ℝ) = h (clampUnit η b) - h (clampUnit η a); rw [heq, sub_self]
    · push Not at hnon
      set a' : ℝ := max a c; set b' : ℝ := min b d
      have ha'_eq : clampUnit η a = a' := by
        rw [clampUnit_apply,
          min_eq_right (by linarith [le_max_left a c, min_le_right b d] : a ≤ d), max_comm]
      have hb'_eq : clampUnit η b = b' := by
        rw [clampUnit_apply, min_comm, max_eq_right
          (le_min (by linarith [le_max_right a c, min_le_left b d]) hcd.le)]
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
                hnot ⟨‹_›, lt_of_le_of_ne htb hne⟩, fun h1 ↦ by
                  subst h1; exact ⟨⟨hnon, le_rfl⟩, fun h' ↦ h'.2.ne rfl⟩⟩]; simp)
        exact ae_eq_set.mpr ⟨measure_mono_null (sdiff_subset_sdiff_left h2) (by simp), hnull⟩
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioo,
        setIntegral_congr_set hint_sub, ← intervalIntegral.integral_of_le hnon.le]
      change ∫ x in a'..b', deriv h x = h (clampUnit η b) - h (clampUnit η a)
      rw [ha'_eq, hb'_eq]
      exact hgAC.integral_deriv_eq_sub (hc.trans_le (le_max_right _ _)) hnon.le
        ((min_le_right _ _).trans_lt hd)
  have hAC : ACOnOpenUnitInterval h_ext := fun a b _ hab _ ↦ by
    have h_eq : EqOn h_ext (fun y ↦ h_ext a + ∫ t in a..y, (Ioo c d).indicator (deriv h) t)
        (uIcc a b) := fun y hy ↦ by rw [uIcc_of_le hab] at hy; linarith [h_prim a y hy.1]
    exact ((LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simp
      ).comp_absolutelyContinuousOnInterval
      (hint_g.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc)).congr (fun y hy ↦ (h_eq hy).symm)
  have h_ae : deriv h_ext =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] (Ioo c d).indicator (deriv h) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ c)} = 0),
      ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ d)} = 0)] with t htc htd _
    by_cases h1 : t ∈ Ioo c d
    · rw [Set.indicator_of_mem h1]
      have hev : h_ext =ᶠ[𝓝 t] h :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h1) fun s hs ↦ by
          dsimp only [h_ext]; rw [clampUnit_apply, min_eq_right hs.2.le, max_eq_right hs.1.le]
      exact hev.deriv_eq
    · rw [Set.indicator_of_notMem h1]
      rcases lt_or_gt_of_ne htc with hlt | hgt
      · have hev : h_ext =ᶠ[𝓝 t] fun _ ↦ h c :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs ↦ by
            dsimp only [h_ext]; rw [clampUnit_apply, max_eq_left (min_le_of_right_le (le_of_lt hs))]
        rw [hev.deriv_eq, deriv_const]
      · have hgt_d : d < t := lt_of_le_of_ne (not_lt.mp fun hd' ↦ h1 ⟨hgt, hd'⟩) htd.symm
        have hev : h_ext =ᶠ[𝓝 t] fun _ ↦ h d :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt_d) fun s hs ↦ by
            dsimp only [h_ext]; rw [clampUnit_apply, min_eq_left (le_of_lt hs), max_eq_right hcd.le]
        rw [hev.deriv_eq, deriv_const]
  have hmem : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t)
      ((Ioo c d).indicator (deriv h)) := by
    rw [memWeightedL1_iff_integrableOn]
    have hmeas : AEStronglyMeasurable
        (fun t ↦ (Ioo c d).indicator (deriv h) t * (jacobiPhi t * jacobiWeight 0 0 t))
        (volume.restrict (Ioc (-1 : ℝ) 1)) := by
      have hw : (fun t ↦ (Ioo c d).indicator (deriv h) t * (jacobiPhi t * jacobiWeight 0 0 t)) =
          fun t ↦ (Ioo c d).indicator (deriv h) t * jacobiPhi t := by
        ext t; simp [jacobiWeight_def]
      rw [hw]
      exact (hint_g.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        continuous_jacobiPhi.aestronglyMeasurable
    refine hint_g.abs.integrableOn.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hphi_le : jacobiPhi t ≤ 1 := by
      rw [jacobiPhi_def]; exact Real.sqrt_le_one.mpr (by nlinarith [ht.1, ht.2])
    rw [Real.norm_eq_abs, abs_mul, abs_mul, jacobiWeight_def, Real.rpow_zero, Real.rpow_zero,
      mul_one, abs_one, mul_one, abs_of_nonneg (jacobiPhi_nonneg t)]
    exact mul_le_of_le_one_right (abs_nonneg _) hphi_le
  exact ⟨hAC, hmem.congr_ae h_ae.symm⟩

/-- Trigonometric primitive, absolute continuity, support, and weighted $L^p$ norm bound for the
clamped function `u ↦ h (clampUnit δ (Real.cos u))` when `1 ≤ p` and `h' ∈ L^p(φ w^{α,β})`. -/
theorem clampedCos_primitive_and_lp_norm {α β p : ℝ} (hp : 1 ≤ p)
    {h : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval h)
    (hh' : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    let H : ℝ → ℝ := fun u ↦ h (clampUnit δ (Real.cos u))
    let D : ℝ → ℝ :=
      fun u ↦ -(Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos u) * Real.sin u
    Continuous H ∧ (∀ u, H (-u) = H u) ∧ Function.Periodic H (2 * Real.pi) ∧
    (∀ u, D (-u) = -D u) ∧ Function.Periodic D (2 * Real.pi) ∧
    (∀ a b : ℝ, IntervalIntegrable D volume a b) ∧
    (∀ a b : ℝ, IntervalIntegrable (fun u ↦ |D u| ^ p) volume a b) ∧
    (∀ y : ℝ, H y - H 0 = ∫ u in (0 : ℝ)..y, D u) ∧
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval H a b) ∧
    (∀ u : ℝ, D u ≠ 0 → Real.cos u ∈ Ioo (-1 + δ) (1 - δ)) ∧
    2 ^ (p * α + p * β) * ∫ u in (-Real.pi)..Real.pi,
      |D u| ^ p * jacobiTrigWeight (2 * p * α + 1) (2 * p * β + 1) u ≤
      weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) ^ p := by
  intro H D
  have hp0 : 0 < p := by linarith
  let c : ℝ := -1 + δ; let d : ℝ := 1 - δ
  have hc : -1 < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hd : d < 1 := by dsimp [d]; linarith
  let G : ℝ → ℝ := (Ioo c d).indicator (deriv h)
  have hG_lp : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight α β t) p G := by
    refine ⟨hp, ?_, ?_⟩
    · have hG_eq : (fun t ↦ G t * (jacobiPhi t * jacobiWeight α β t)) =
          (Ioo c d).indicator (fun t ↦ deriv h t * (jacobiPhi t * jacobiWeight α β t)) := by
        ext t; simp [G, Set.indicator_mul_left]
      rw [hG_eq]; exact hh'.2.1.indicator measurableSet_Ioo
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hG_eq : (fun t ↦ |G t * (jacobiPhi t * jacobiWeight α β t)| ^ p) =
          (Ioo c d).indicator (fun t ↦ |deriv h t * (jacobiPhi t * jacobiWeight α β t)| ^ p) := by
        ext t; by_cases ht : t ∈ Ioo c d
        · simp [G, Set.indicator_of_mem ht]
        · simp [G, Set.indicator_of_notMem ht, Real.zero_rpow hp0.ne']
      rw [hG_eq]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hh'.2.2).indicator
        measurableSet_Ioo
  have hsub_cd : Icc c d ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont_inv : ContinuousOn (fun t ↦ (jacobiPhi t * jacobiWeight α β t)⁻¹) (Icc c d) :=
    ContinuousOn.inv₀
      (continuous_jacobiPhi.continuousOn.mul ((continuousOn_jacobiWeight α β).mono hsub_cd))
      fun t ht ↦ (mul_pos (jacobiPhi_pos (hsub_cd ht)) (jacobiWeight_pos α β (hsub_cd ht))).ne'
  obtain ⟨M_inv, hM_inv⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_inv
  have hM_inv_nn : 0 ≤ M_inv := (norm_nonneg _).trans (hM_inv c (left_mem_Icc.mpr hcd.le))
  have hGp_int : IntervalIntegrable (fun t ↦ |G t| ^ p) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have h1 : IntegrableOn (fun t ↦ |G t * (jacobiPhi t * jacobiWeight α β t)| ^ p)
        (Ioc (-1 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hG_lp.2.2
    have hmeas_G : AEStronglyMeasurable G (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp
          (hgAC.intervalIntegrable_deriv hc hcd.le hd)).mono_set Ioo_subset_Ioc_self)
        ).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine (h1.const_mul (M_inv ^ p)).mono'
      (hmeas_G.norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t _ ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases ht : t ∈ Ioo c d
    · have ht_Icc : t ∈ Icc c d := Ioo_subset_Icc_self ht
      have hw_pos : 0 < jacobiPhi t * jacobiWeight α β t :=
        mul_pos (jacobiPhi_pos (hsub_cd ht_Icc)) (jacobiWeight_pos α β (hsub_cd ht_Icc))
      have hbd := hM_inv t ht_Icc
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)] at hbd
      have hmul : |G t| ≤ M_inv * |G t * (jacobiPhi t * jacobiWeight α β t)| := by
        rw [abs_mul, abs_of_pos hw_pos, mul_comm |G t|, ← mul_assoc]
        exact le_mul_of_one_le_left (abs_nonneg _)
          (by rw [← inv_mul_cancel₀ hw_pos.ne']; exact mul_le_mul_of_nonneg_right hbd hw_pos.le)
      exact (Real.rpow_le_rpow (abs_nonneg _) hmul hp0.le).trans_eq
        (Real.mul_rpow hM_inv_nn (abs_nonneg _))
    · simp [G, Set.indicator_of_notMem ht, Real.zero_rpow hp0.ne']
  let h_ext : ℝ → ℝ := fun t ↦ h (clampUnit (δ / 2) t)
  have h_ext_eq_h : ∀ t ∈ Ioo (-1 + δ / 2) (1 - δ / 2), h_ext t = h t := fun t ht ↦ by
    dsimp only [h_ext]; rw [clampUnit_apply, min_eq_right ht.2.le, max_eq_right ht.1.le]
  obtain ⟨h_ext_AC, h_ext_deriv_mem⟩ :=
    clamped_ac_and_l1_deriv hgAC (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  have hcl_l1 := clampedCos_primitive_and_norm (α := 0) (β := 0) h_ext_AC h_ext_deriv_mem hδ0 hδ1
  have hH_eq : (fun u ↦ h_ext (clampUnit δ (Real.cos u))) = H := by
    ext u; have hmem := clampUnit_mem_Icc (t := Real.cos u) (by linarith : δ ≤ 1)
    exact h_ext_eq_h _ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hD_eq : (fun u ↦ -(Ioo (-1 + δ) (1 - δ)).indicator (deriv h_ext) (Real.cos u) * Real.sin u) =
      D := by
    ext u; dsimp [D]
    by_cases hu : Real.cos u ∈ Ioo (-1 + δ) (1 - δ)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      have hev : h_ext =ᶠ[𝓝 (Real.cos u)] h :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
          (⟨by linarith [hu.1], by linarith [hu.2]⟩ : Real.cos u ∈ Ioo (-1 + δ / 2) (1 - δ / 2)))
          h_ext_eq_h
      rw [hev.deriv_eq]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
  rw [hH_eq, hD_eq] at hcl_l1
  rcases hcl_l1 with ⟨hcont_H, hH_even, hH_per, hD_odd, hD_per, hD_int_all, hftc_all, hH_ac,
    hD_supp, _⟩
  have hDp_per : Function.Periodic (fun u ↦ |D u| ^ p) (2 * Real.pi) := fun u ↦ by
    dsimp only; rw [hD_per u]
  have hDp_int_0pi : IntervalIntegrable (fun u ↦ |D u| ^ p) volume 0 Real.pi := by
    have hsm := (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos (a := (0 : ℝ))
      (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := fun t ↦ |G t| ^ p) Real.continuous_cos.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
        rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)).mpr
      (by simpa only [Real.cos_zero, Real.cos_pi] using hGp_int.symm)
    have hsm_abs : IntervalIntegrable (fun θ ↦ |G (Real.cos θ)| ^ p * Real.sin θ)
        volume 0 Real.pi := by
      refine hsm.abs.congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_pos.le]
      refine Eventually.of_forall fun θ hθ ↦ ?_
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
      simp only [Function.comp_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg hsn,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
    refine hsm_abs.mono_fun ?_ ?_
    · have hmeas_D := ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
        (hD_int_all 0 Real.pi)).aestronglyMeasurable
      rw [uIoc_of_le Real.pi_pos.le]
      exact (hmeas_D.norm.aemeasurable.pow_const p).aestronglyMeasurable
    · change ∀ᵐ θ ∂(volume.restrict (uIoc (0 : ℝ) Real.pi)),
        ‖|D θ| ^ p‖ ≤ ‖|G (Real.cos θ)| ^ p * Real.sin θ‖
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_pos.le]
      refine Eventually.of_forall fun θ hθ ↦ ?_
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hsn)]
      dsimp [D, G]
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hsn, Real.mul_rpow (abs_nonneg _) hsn]
      exact mul_le_mul_of_nonneg_left
        (by simpa using Real.rpow_le_rpow_of_exponent_ge' hsn (Real.sin_le_one θ) zero_le_one hp)
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hDp_int_neg : IntervalIntegrable (fun u ↦ |D u| ^ p) volume (-Real.pi) 0 := by
    have h1 := ((IntervalIntegrable.iff_comp_neg (f := fun u ↦ |D u| ^ p)
      (a := 0) (b := Real.pi)).mp hDp_int_0pi).symm
    rw [neg_zero] at h1
    exact h1.congr fun u _ ↦ by rw [hD_odd u, abs_neg]
  have hDp_int_all : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ |D u| ^ p) volume a b :=
    hDp_per.intervalIntegrable Real.two_pi_pos.ne' (by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; exact hDp_int_neg.trans hDp_int_0pi)
  have hG_trig :=
    (weightedLpNorm_jacobiPhi_mul_jacobiWeight_rpow_eq_integral_trig hp hG_lp).2
  have hnorm_G : weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p G ^ p ≤
      weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) ^ p := by
    have hIG : 0 ≤ ∫ t in (-1 : ℝ)..1, |G t * (jacobiPhi t * jacobiWeight α β t)| ^ p :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hIh : 0 ≤ ∫ t in (-1 : ℝ)..1, |deriv h t * (jacobiPhi t * jacobiWeight α β t)| ^ p :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [weightedLpNorm_def, weightedLpNorm_def, one_div,
      Real.rpow_inv_rpow hIG hp0.ne', Real.rpow_inv_rpow hIh hp0.ne']
    refine intervalIntegral.integral_mono_on (by norm_num) hG_lp.2.2 hh'.2.2 fun t _ ↦ ?_
    dsimp [G]
    by_cases ht : t ∈ Ioo c d
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, zero_mul, abs_zero, Real.zero_rpow hp0.ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨hcont_H, hH_even, hH_per, hD_odd, hD_per, hD_int_all, hDp_int_all, hftc_all, hH_ac,
    hD_supp, ?_⟩
  rw [show ∫ u in (-Real.pi)..Real.pi,
      |D u| ^ p * jacobiTrigWeight (2 * p * α + 1) (2 * p * β + 1) u =
      ∫ u in (-Real.pi)..Real.pi, |G (Real.cos u) * Real.sin u| ^ p *
        jacobiTrigWeight (2 * p * α + 1) (2 * p * β + 1) u from
    intervalIntegral.integral_congr fun u _ ↦ by dsimp [D, G, c, d]; rw [neg_mul, abs_neg],
    ← hG_trig]
  exact hnorm_G

/-- Weighted $L^p(w^{\alpha,\beta})$ clamping tail estimate: for `1 ≤ p`, `-1 < p * α`,
`-1 < p * β`, `0 < δ ≤ 1 / 4`, and `h ∈ W_1^p(w^{α,β})`, there exists `C > 0` depending only on
`α, β, p` such that `h ∘ clampUnit δ` and `h - h ∘ clampUnit δ` belong to `L^p(w^{α,β})` and
`‖h - h ∘ clampUnit δ‖_{L^p(w^{α,β})} ≤ C * δ^(1/2) * ‖h'‖_{L^p(φ w^{α,β})}`. -/
theorem clamped_tail_bound_lp {α β p : ℝ} (hp : 1 ≤ p) (hα : -1 < p * α) (hβ : -1 < p * β) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
      ∀ {h : ℝ → ℝ}, MemWeightedSobolev (jacobiWeight α β) p 1 h →
        let h_cl : ℝ → ℝ := fun t ↦ h (clampUnit δ t)
        MemWeightedLp (jacobiWeight α β) p h_cl ∧
        MemWeightedLp (jacobiWeight α β) p (fun t ↦ h t - h_cl t) ∧
        weightedLpNorm (jacobiWeight α β) p (fun t ↦ h t - h_cl t) ≤
          C * δ ^ (1 / 2 : ℝ) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [one_mul] at hα hβ
    set C1 : ℝ :=
      max (max 1 ((2 : ℝ) ^ β) / (α + 1) * (min 1 ((2 : ℝ) ^ (β + 1 / 2)))⁻¹)
          (max 1 ((2 : ℝ) ^ α) / (β + 1) * (min 1 ((2 : ℝ) ^ (α + 1 / 2)))⁻¹)
    have hα1 : 0 < α + 1 := by linarith
    have hC1 : 0 < C1 := lt_max_of_lt_left (by positivity)
    refine ⟨C1, hC1, fun {δ} hδ0 hδ1 {h} hh_sob ↦ ?_⟩
    obtain ⟨hcl, hsub, hbd⟩ := clamped_tail_bound hα hβ hδ0 hδ1 hh_sob
    exact ⟨hcl.memWeightedLp_one, hsub.memWeightedLp_one,
      by simpa only [weightedLpNorm_one] using hbd⟩
  · have hp0 : 0 < p := by linarith
    set C : ℝ := max (hardyRightConst α β p) (hardyRightConst β α p)
    have hC : 0 < C := lt_max_of_lt_left (hardyRightConst_pos hp hα)
    refine ⟨C, hC, fun {δ} hδ0 hδ1 {h} hh_sob ↦ ?_⟩
    intro h_cl
    rw [memWeightedSobolev_one_iff] at hh_sob
    rcases hh_sob with ⟨hh_Lp, hh_AC, hh'_Lp⟩
    have hcl_mem : MemWeightedLp (jacobiWeight α β) p h_cl :=
      memWeightedLp_jacobiWeight_of_continuousOn hp hα hβ
        ((hh_AC.continuousOn.mono fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_continuous
          (continuous_const.max (continuous_const.min continuous_id))
          fun t ↦ clampUnit_mem_Icc (by linarith)).continuousOn
    have hsub_mem : MemWeightedLp (jacobiWeight α β) p (fun t ↦ h t - h_cl t) := hh_Lp.sub hcl_mem
    refine ⟨hcl_mem, hsub_mem, ?_⟩
    have htail := hardy_symm_tail_rpow hp_gt hα hβ (a := 1 - δ) (by linarith) (by linarith)
      hh_AC hh'_Lp
    rw [show 1 - (1 - δ) = δ by ring, show -(1 - δ) = -1 + δ by ring] at htail
    have h_left_eq : ∫ x in (-1 : ℝ)..(-1 + δ), |(h x - h (-1 + δ)) * jacobiWeight α β x| ^ p =
        ∫ x in (-1 : ℝ)..(-1 + δ), |(h x - h_cl x) * jacobiWeight α β x| ^ p := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (by linarith : -1 ≤ -1 + δ)]
      exact Eventually.of_forall fun x hx ↦ by
        dsimp only [h_cl]; rw [clampUnit_apply, max_eq_left (min_le_of_right_le hx.2)]
    have h_right_eq : ∫ x in (1 - δ)..1, |(h x - h (1 - δ)) * jacobiWeight α β x| ^ p =
        ∫ x in (1 - δ)..1, |(h x - h_cl x) * jacobiWeight α β x| ^ p := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (by linarith : 1 - δ ≤ 1)]
      exact Eventually.of_forall fun x hx ↦ by
        dsimp only [h_cl]
        rw [clampUnit_apply, min_eq_left hx.1.le, max_eq_right (by linarith : -1 + δ ≤ 1 - δ)]
    have h_mid : ∫ x in (-1 + δ)..(1 - δ), |(h x - h_cl x) * jacobiWeight α β x| ^ p = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
        rw [uIoc_of_le (by linarith : -1 + δ ≤ 1 - δ)]
        exact Eventually.of_forall fun x hx ↦ by
          dsimp only [h_cl]
          rw [clampUnit_apply, min_eq_right hx.2, max_eq_right hx.1.le, sub_self, zero_mul,
            abs_zero, Real.zero_rpow hp0.ne']),
        intervalIntegral.integral_zero]
    have h_split1 := integral_split_symm_lp hsub_mem.2.2 (a := 1 - δ) (by linarith) (by linarith)
    have h_split2 := integral_split_symm_lp hh'_Lp.2.2 (a := 1 - δ) (by linarith) (by linarith)
    rw [show -(1 - δ) = -1 + δ by ring] at h_split1 h_split2
    have hIM : 0 ≤ ∫ s in (-1 + δ)..(1 - δ),
        |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow : ∫ x in (-1 : ℝ)..1, |(h x - h_cl x) * jacobiWeight α β x| ^ p ≤
        C ^ p * δ ^ (p / 2) *
          ∫ s in (-1 : ℝ)..1, |deriv h s * (jacobiPhi s * jacobiWeight α β s)| ^ p := by
      rw [h_split1, h_mid, add_zero, ← h_left_eq, ← h_right_eq]
      refine htail.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hδ0.le _)))
      rw [h_split2]; linarith
    rw [weightedLpNorm_def, weightedLpNorm_def]
    have hhalf_eq : (p / 2) * p⁻¹ = (1 / 2 : ℝ) := by field_simp [hp0.ne']
    refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hpow (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv hC.le hp0.ne', ← Real.rpow_mul hδ0.le, hhalf_eq]

/-! ### Section 5: Non-degenerate concrete $L^2$ witness -/

/-- Non-degenerate concrete witness of the weighted $L^p$ Hardy hypothesis and exact norms at
`p = 2`, `α = 0`, `β = 0`, `h(t) = t`. -/
theorem weightedLpNorm_le_of_acOnOpenUnitInterval_zero_witness_l2 :
    let h : ℝ → ℝ := fun t ↦ t
    ACOnOpenUnitInterval h ∧ h 0 = 0 ∧
      MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 2 (deriv h) ∧
      weightedLpNorm (jacobiWeight 0 0) 2 h = Real.sqrt (2 / 3) ∧
      weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 2 (deriv h) =
        Real.sqrt (4 / 3) := by
  intro h
  have hw_zero : ∀ t : ℝ, jacobiWeight 0 0 t = 1 := fun t ↦ by simp [jacobiWeight_def]
  have hAC : ACOnOpenUnitInterval h :=
    ContDiffOn.acOnOpenUnitInterval (contDiffOn_id : ContDiffOn ℝ 1 h (Ioo (-1 : ℝ) 1))
  have hderiv : deriv h = fun _ ↦ (1 : ℝ) := by ext t; simp [h]
  have hmem : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 2 (deriv h) := by
    have hcont : Continuous (fun t ↦ (1 : ℝ) * (jacobiPhi t * jacobiWeight 0 0 t)) := by
      have hw_cont : Continuous (jacobiWeight 0 0) := by
        rw [show jacobiWeight 0 0 = fun _ ↦ (1 : ℝ) from _root_.funext hw_zero]
        exact continuous_const
      exact continuous_const.mul (continuous_jacobiPhi.mul hw_cont)
    rw [hderiv, memWeightedLp_iff]
    exact ⟨by norm_num, hcont.aestronglyMeasurable,
      (hcont.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable (-1) 1⟩
  have hn1 : weightedLpNorm (jacobiWeight 0 0) 2 h = Real.sqrt (2 / 3) := by
    rw [weightedLpNorm_def, Real.sqrt_eq_rpow]
    congr 1
    have heq : ∫ t in (-1 : ℝ)..1, |h t * jacobiWeight 0 0 t| ^ (2 : ℝ) =
        ∫ t in (-1 : ℝ)..1, t ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [h, hw_zero]
    rw [heq, integral_pow]; norm_num
  have hn2 : weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 2 (deriv h) =
      Real.sqrt (4 / 3) := by
    rw [weightedLpNorm_def, hderiv, Real.sqrt_eq_rpow]
    congr 1
    have heq : ∫ t in (-1 : ℝ)..1, |1 * (jacobiPhi t * jacobiWeight 0 0 t)| ^ (2 : ℝ) =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [one_mul, hw_zero, mul_one, abs_of_nonneg (jacobiPhi_nonneg t), Real.rpow_two,
        jacobiPhi_sq ht]
    rw [heq, intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable (-1) 1),
      intervalIntegral.integral_const, integral_pow]
    norm_num
  exact ⟨hAC, rfl, hmem, hn1, hn2⟩

end Polynomial
end
